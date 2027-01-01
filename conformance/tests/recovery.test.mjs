// Run the same recovery read as a new device, with no cached tip or extra keys.
import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {readVault, un, readFile} from '../reference/reader.mjs';

const f = JSON.parse(readFileSync(new URL('../../format/format.json', import.meta.url)));
const source = {vault: un(f.vault), root: un(f.root), tip: un(f.register).subarray(8), store: f.store};
const recover = (store, extra) => readVault({...source, store, extra, recovery: true});
const current = readVault(source);
const hex = d => d.toString('hex');
const files = [...current.items.values()].flatMap(item => item.get(9) ?? []);
const file = files.find(file => file[4].length > 1);
const book = current.cover.get(3).find(locker => locker.has(4)).get(3)[0];

test('every file piece must verify before recovery, even when ordinary inventory still opens', () => {
  for (const digest of files.flatMap(f => f[4])) {
    const store = {...source.store};
    const address = hex(digest), copy = un(store[address]);
    delete store[address];
    assert.equal(readVault({...source, store}).items.size, current.items.size);
    assert.throws(() => recover(store), /missing box/);
    copy[copy.length - 1] ^= 1;
    store[address] = copy.toString('base64');
    assert.throws(() => recover(store), /digest/);
  }
});

test('a matching backup allows retry without changing the tip or losing the file', () => {
  const address = hex(file[4][1]), store = {...source.store};
  delete store[address];
  assert.throws(() => recover(store), /missing box/);
  store[address] = source.store[address];
  assert.deepEqual(recover(store).record, current.record);
  assert.deepEqual(readFile(file, source.vault, store), readFile(file, source.vault, source.store));
});

test('a missing activity page or directly linked closed book blocks recovery', () => {
  for (const d of [current.cover.get(6)[0][2], book]) {
    const store = {...source.store};
    delete store[hex(d)];
    assert.throws(() => recover(store), /missing box/);
  }
});

test('an unopened extra lock is reported separately and its hidden items are checked on opening', () => {
  const extra = un(f.extraSecret), all = recover(source.store, extra);
  const hidden = [...all.entries].find(([id]) => !current.entries.has(id))[1];
  const store = {...source.store};
  delete store[hex(hidden.get(5)[0])];
  assert.deepEqual(recover(store).closed, current.closed);
  assert.equal(current.closed.length, 1);
  assert.throws(() => recover(store, extra), /missing box/);
});
