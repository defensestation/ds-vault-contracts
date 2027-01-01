// Use a trusted copy of this standalone script. Never load code from the trees being checked.
import {createHash} from 'node:crypto';
import {lstatSync, mkdtempSync, readFileSync, readdirSync, realpathSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {execFileSync} from 'node:child_process';
import {basename, dirname, join, resolve, sep} from 'node:path';

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
function tree(root, skipLake = false) {
  const entries = [];
  function visit(path, relative) {
    const info = lstatSync(path);
    if (info.isFile() && relative) {
      entries.push([relative, sha256(readFileSync(path))]);
    } else if (info.isDirectory()) {
      for (const name of readdirSync(path).sort()) {
        if (name === '.DS_Store' && lstatSync(join(path, name)).isFile()) continue;
        if (skipLake && !relative && name === '.lake' && lstatSync(join(path, name)).isDirectory()) continue;
        visit(join(path, name), relative ? relative + '/' + name : name);
      }
    } else throw new Error('Expected a regular file or directory: ' + path);
  }
  visit(root, '');
  if (!entries.length) throw new Error('Empty tree: ' + root);
  return sha256(JSON.stringify(entries));
}

// Detached signatures cover the exact lock bytes, release identifier and signer role.
// Select keys locally. No file in the candidate supplies a trust policy.
function statement(pin, id, role) {
  if (!/^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/.test(id) || !['publisher', 'reviewer'].includes(role))
    throw new Error('Invalid release identifier or role');
  return Buffer.from('DS Vault release 1\n' + role + '\n' + id + '\n' + pin);
}

function readFixed(file, length) {
  const info = lstatSync(file);
  if (!info.isFile() || info.size !== length) throw new Error('Invalid release file: ' + file);
  const bytes = readFileSync(file);
  if (bytes.length !== length) throw new Error('Release file changed: ' + file);
  return bytes;
}

function verifySignature(message, keyFile, sigFile, role) {
  // DER SubjectPublicKeyInfo for ML-DSA-87, followed by exactly 2592 public key bytes.
  const prefix = Buffer.from('30820a32300b060960864801650304031303820a2100', 'hex');
  const key = readFixed(keyFile, prefix.length + 2592);
  if (!key.subarray(0, prefix.length).equals(prefix)) throw new Error('Expected ML-DSA-87 public key');
  const signature = readFixed(sigFile, 4627);
  const dir = mkdtempSync(join(tmpdir(), 'ds-vault-verify-'));
  try {
    writeFileSync(join(dir, 'key.der'), key);
    writeFileSync(join(dir, 'message'), message);
    writeFileSync(join(dir, 'signature'), signature);
    execFileSync('openssl', ['pkeyutl', '-verify', '-pubin', '-keyform', 'DER',
      '-inkey', 'key.der', '-rawin', '-in', 'message', '-sigfile', 'signature'],
      {cwd: dir, stdio: 'pipe'});
  } catch (err) {
    throw new Error('Could not verify ' + role + ' signature: ' + err.message);
  } finally {
    rmSync(dir, {recursive: true, force: true});
  }
  return key;
}

function main() {
  const [action, file, contracts, skill, ...extra] = process.argv.slice(2);
  const local = ['create', 'check'].includes(action);
  if (!skill || !(local && !extra.length || action === 'statement' && extra.length === 2 ||
      action === 'verify' && [3, 5].includes(extra.length)))
    throw new Error('Usage: node pin.mjs create|check LOCK CONTRACTS SKILL_FOLDER\n' +
      '  statement LOCK CONTRACTS SKILL_FOLDER ID publisher|reviewer\n' +
      '  verify LOCK CONTRACTS SKILL_FOLDER ID PUBLISHER.der PUBLISHER.sig [REVIEWER.der REVIEWER.sig]');
  const roots = {format: join(contracts, 'format'), conformance: join(contracts, 'conformance'),
    proofs: join(contracts, 'proofs'), skill};
  if (action === 'verify' && lstatSync(join(roots.proofs, '.lake'), {throwIfNoEntry: false}))
    throw new Error('Verify a clean extraction without the unmeasured proofs/.lake cache');
  const dest = resolve(realpathSync(dirname(file)), basename(file));
  const hashes = {};
  for (const [name, root] of Object.entries(roots)) {
    if (dest.startsWith(realpathSync(root) + sep)) throw new Error('Keep the pin outside the measured folders');
    hashes[name] = tree(root, name === 'proofs');
  }
  if (action !== 'check') {
    if (tree(join(skill, 'format')) !== hashes.format) throw new Error('Skill format differs from contracts');
    for (const part of ['scripts', 'reference', 'fixtures']) {
      const copy = part === 'scripts' ? join(skill, part) : join(skill, 'conformance', part);
      if (tree(copy) !== tree(join(roots.conformance, part))) throw new Error('Skill differs in ' + part);
    }
    if (!readFileSync(join(skill, 'conformance/interop.md')).equals(readFileSync(join(roots.conformance, 'interop.md'))))
      throw new Error('Skill differs in interop.md');
  }
  const pin = JSON.stringify({schema: 1, formatVersion: 1, sha256: hashes}, null, 2) + '\n';
  if (action === 'create') writeFileSync(file, pin, {flag: 'wx'});
  else if (!readFixed(file, Buffer.byteLength(pin)).equals(Buffer.from(pin)))
    throw new Error('DS Vault files differ from the selected pin');
  const [id, publisher, signature, reviewer, review] = extra;
  if (action === 'statement') return process.stdout.write(statement(pin, id, publisher));
  if (action === 'verify') {
    const key = verifySignature(statement(pin, id, 'publisher'), publisher, signature, 'publisher');
    if (extra.length === 5) {
      const second = verifySignature(statement(pin, id, 'reviewer'), reviewer, review, 'reviewer');
      if (key.equals(second)) throw new Error('Reviewer must use a distinct key');
    }
    console.log('Verified ' + id + ' against the selected publisher' +
      (extra.length === 5 ? ' and reviewer' : '') + ' trust policy. Snapshot SHA-256 ' + sha256(pin));
  } else console.log('Local snapshot SHA-256 ' + sha256(pin) + ' (publisher unverified)');
}
try { main(); } catch (e) { console.error(e.message); process.exitCode = 1; }
