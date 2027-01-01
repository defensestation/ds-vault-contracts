import {test} from 'node:test';
import assert from 'node:assert/strict';
import {copyFileSync, cpSync, mkdtempSync, rmSync} from 'node:fs';
import {execFileSync, spawnSync} from 'node:child_process';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

const here = fileURLToPath(new URL('.', import.meta.url));
const driver = join(here, '../scripts/test-interop.mjs');

test('reject missing or repeated app commands', () => {
  for (const args of [['--', 'a'], ['--', 'a', '--', 'a'], ['--', 'a', '--']]) {
    assert.equal(spawnSync(process.execPath, [driver, ...args]).status, 2);
  }
});

test('driver regression using signed snapshots and scripted responses', async t => {
  const cwd = mkdtempSync(join(tmpdir(), 'interop-replay-'));
  t.after(() => rmSync(cwd, {recursive: true, force: true}));
  cpSync(join(here, '../fixtures'), cwd, {recursive: true});
  copyFileSync(join(here, 'replay_test.go'), join(cwd, 'replay_test.go'));
  const binary = join(cwd, 'replay');
  execFileSync('go', ['test', '-c', '-o', binary], {cwd});
  function run(fault, roles = 'ABC') {
    const args = [...roles].flatMap(r => ['--', process.execPath, join(here, 'replay-app.mjs'), r, binary]);
    return spawnSync(process.execPath, [driver, ...args], {
      encoding: 'utf8', env: {...process.env, INTEROP_FAULT: fault}, timeout: 120000
    });
  }
  for (const roles of ['ABC', 'AB']) await t.test(roles + ' command routing and recovery', () => {
    const r = run('', roles);
    assert.equal(r.status, 0, r.stderr + r.stdout);
    assert.match(r.stdout, /16 passed, 0 failed/);
  });
  for (const [fault, why] of [
    ['rewrite', /unrelated item rewritten/], ['fork', /did not converge/],
    ['signer', /wrong device signed/], ['value', /stale or incorrect/],
    ['digest', /wrong accepted tip/], ['blocked', /old device still authorized/]
  ]) await t.test('reject ' + fault, () => {
    const r = run(fault);
    assert.equal(r.status, 1, r.stdout);
    assert.match(r.stderr, why);
    assert.match(r.stdout, /RESULT  NOT PASSED/);
  });
});
