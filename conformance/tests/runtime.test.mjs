import {test} from 'node:test';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdtempSync, writeFileSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {checkRuntime} from '../scripts/check-runtime.mjs';

const digest = data => createHash('sha256').update(data).digest('hex');
const build = Buffer.from('synthetic build');
const controls = ['isolation', 'lifetime', 'constantTime', 'memory', 'dumps', 'hardware'];
function sample(bits) {
  const target = JSON.stringify({platform: 'Test 1', holdsRoot: !!(bits & 1),
    memory: !!(bits & 2), dumps: !!(bits & 4), hardware: !!(bits & 8)});
  const report = {targetSha256: digest(target), buildSha256: digest(build)};
  const statuses = [bits & 1 ? 'pass' : 'outside', 'pass', 'pass',
    ...[2, 4, 8].map(mask => bits & mask ? 'pass' : 'unavailable')];
  controls.forEach((name, i) => { report[name] = {status: statuses[i], evidence: 'test-' + i}; });
  return {target, report};
}

test('every platform profile accepts only its required findings, including callers', () => {
  for (let bits = 0; bits < 16; bits++) {
    const {target, report} = sample(bits);
    const check = r => checkRuntime(target, r, digest(build));
    check(report);
    for (const name of controls) {
      const finding = report[name];
      for (const status of ['pass', 'outside', 'unavailable', 'failed', 'unknown', null]) {
        if (status === finding.status) continue;
        assert.throws(() => check({...report, [name]: {...finding, status}}), /Unexpected finding/);
      }
      const missing = {...report};
      delete missing[name];
      assert.throws(() => check(missing), /fields/);
      for (const evidence of ['', ' ', null, '../dump', 'a\nb', 'a'.repeat(129)]) {
        assert.throws(() => check({...report, [name]: {...finding, evidence}}), /evidence/);
      }
    }
  }
});

test('unknown capability, bad types, omissions and extra fields fail closed', () => {
  const {target, report} = sample(15);
  for (const change of [{hardware: null}, {holdsRoot: 0}, {dumps: undefined},
    {memory: 'false'}, {platform: ' '}, {waive: true}]) {
    const bytes = JSON.stringify({...JSON.parse(target), ...change});
    assert.throws(() => checkRuntime(bytes, {...report, targetSha256: digest(bytes)}, digest(build)));
  }
  assert.throws(() => checkRuntime(target, {...report, waive: true}, digest(build)));
  assert.throws(() => checkRuntime(target, {...report, memory: {...report.memory, skip: true}}, digest(build)));
});

test('CLI binds exact target and build bytes and does not echo malformed report contents', t => {
  const dir = mkdtempSync(join(tmpdir(), 'runtime-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const {target, report} = sample(9);
  const script = fileURLToPath(new URL('../scripts/check-runtime.mjs', import.meta.url));
  const run = () => spawnSync(process.execPath, [script, 'target', 'report', 'build'], {cwd: dir, encoding: 'utf8'});
  const save = (key, value) => writeFileSync(join(dir, key), value);
  save('target', target);
  save('report', JSON.stringify(report));
  save('build', build);
  assert.equal(run().status, 0);
  save('target', target + '\n');
  assert.equal(run().status, 1);
  save('target', target);
  save('build', 'other');
  assert.equal(run().status, 1);
  save('report', 'private-marker');
  const result = run();
  assert.equal(result.status, 1);
  assert.doesNotMatch(result.stderr + result.stdout, /private-marker/);
});
