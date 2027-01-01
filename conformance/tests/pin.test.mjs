import test from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync, spawnSync} from 'node:child_process';
import {dirname, join} from 'node:path';
import {tmpdir} from 'node:os';
import {fileURLToPath} from 'node:url';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync} from 'node:fs';

const tool = fileURLToPath(new URL('../../pin.mjs', import.meta.url));
function setup(t) {
  const dir = mkdtempSync(join(tmpdir(), 'ds-pin-'));
  t.after(() => rmSync(dir, {force: true, recursive: true}));
  const put = (name, value) => {
    mkdirSync(dirname(join(dir, name)), {recursive: true});
    writeFileSync(join(dir, name), value);
  };
  for (const name of ['format/rule', 'conformance/scripts/test', 'conformance/fixtures/source',
                      'conformance/reference/check', 'conformance/interop.md']) {
    put(name, name);
    put('skill/' + name.replace('conformance/scripts/', 'scripts/'), name);
  }
  put('proofs/check.lean', 'proof');
  put('skill/SKILL.md', 'guide');
  const run = (action = 'check', lock = 'vault.lock', ...extra) =>
    spawnSync(process.execPath, [tool, action, lock, '.', 'skill', ...extra], {cwd: dir, encoding: 'utf8'});
  return {dir, put, run};
}

test('pin is reproducible, excludes Lean build output and cannot overwrite an existing pin', t => {
  const {dir, put, run} = setup(t);
  const made = run('create');
  assert.equal(made.status, 0, made.stderr);
  put('proofs/.lake/build/output', 'build');
  assert.equal(run().stdout, made.stdout);
  assert.equal(run('create', 'other.lock').stdout, made.stdout);
  const lock = join(dir, 'vault.lock');
  const original = readFileSync(lock);
  put('proofs/new.lean', 'another proof');
  assert.match(run('create').stderr, /EEXIST/);
  assert.deepEqual(readFileSync(lock), original);
  assert.equal(run().status, 1);
  assert.equal(run('create', 'format/new.lock').status, 1);
});

test('detect changes in every component and refuse mismatched skill copies', t => {
  const {dir, put, run} = setup(t);
  assert.equal(run('create').status, 0);
  for (const name of ['format/rule', 'proofs/check.lean', 'skill/SKILL.md', 'conformance/scripts/test']) {
    const original = readFileSync(join(dir, name));
    put(name, 'changed');
    assert.equal(run().status, 1);
    put(name, original);
  }
  put('skill/scripts/test', 'changed');
  assert.match(run('create', 'other.lock').stderr, /differs in scripts/);
  rmSync(join(dir, 'skill/scripts/test'));
  assert.equal(run().status, 1);
  symlinkSync(join(dir, 'conformance/scripts/test'), join(dir, 'skill/scripts/test'));
  assert.equal(run().status, 1);
});

test('publisher is mandatory, reviewer is a separate local choice, both bind the exact release', t => {
  const {dir, put, run} = setup(t);
  const ssl = (...args) => execFileSync('openssl', args, {cwd: dir});
  for (const name of ['pub', 'review']) {
    ssl('genpkey', '-algorithm', 'ML-DSA-87', '-out', name + '.pem');
    ssl('pkey', '-in', name + '.pem', '-pubout', '-outform', 'DER', '-out', name + '.der');
  }
  assert.equal(run('create').status, 0);
  const id = 'v1-test.1';
  function sign(role, key, out) {
    const result = run('statement', 'vault.lock', id, role);
    assert.equal(result.status, 0, result.stderr);
    assert.equal(result.stdout, 'DS Vault release 1\n' + role + '\n' + id + '\n' +
      readFileSync(join(dir, 'vault.lock'), 'utf8'));
    put('message', result.stdout);
    ssl('pkeyutl', '-sign', '-inkey', key + '.pem', '-rawin', '-in', 'message', '-out', out);
  }
  sign('publisher', 'pub', 'pub.sig');
  sign('reviewer', 'review', 'review.sig');
  sign('reviewer', 'pub', 'self.sig');
  const verify = (...args) => run('verify', 'vault.lock', id, ...args);
  const pub = ['pub.der', 'pub.sig'], review = ['review.der', 'review.sig'];
  assert.match(run().stdout, /publisher unverified/);
  assert.equal(verify(...pub).status, 0);
  assert.equal(verify(...pub, ...review).status, 0);
  put('proofs/.lake/build/output', 'unmeasured');
  assert.match(verify(...pub).stderr, /clean extraction/);
  rmSync(join(dir, 'proofs/.lake'), {recursive: true});
  assert.equal(verify().status, 1);
  assert.equal(verify(...review).status, 1);
  assert.equal(verify('review.der', 'pub.sig').status, 1);
  assert.equal(verify('pub.der', 'missing.sig', ...review).status, 1);
  assert.equal(verify(...pub, 'review.der').status, 1);
  assert.equal(verify(...pub, 'review.der', 'pub.sig').status, 1);
  assert.match(verify(...pub, 'pub.der', 'self.sig').stderr, /distinct key/);
  assert.equal(run('verify', 'vault.lock', 'another', ...pub).status, 1);
  assert.equal(run('statement', 'vault.lock', 'bad\nid', 'publisher').status, 1);
  put('proofs/check.lean', 'changed');
  assert.equal(verify(...pub).status, 1);
  assert.equal(run('create', 'replacement.lock').status, 0);
  assert.equal(run('verify', 'replacement.lock', id, ...pub).status, 1);
  put('proofs/check.lean', 'proof');
  const sig = readFileSync(join(dir, 'pub.sig'));
  sig[0] ^= 1;
  put('pub.sig', sig);
  assert.equal(verify(...pub, ...review).status, 1);
});
