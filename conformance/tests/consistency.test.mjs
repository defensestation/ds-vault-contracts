// Regression checks for agreement between the written v1 rules and the reference reader.
// These deliberately exercise structure separately from the signed fixture corpus.
import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {encode, parse, shape, req, num, un, unseal, readInventory, recordOf, follow} from '../reference/reader.mjs';
import {checkCover, checkFolders, checkTrash, checkApprovalNumbers} from '../reference/vault.mjs';
import {openRequest} from '../reference/validation.mjs';

const data = JSON.parse(readFileSync(new URL('../../format/format.json', import.meta.url)));
const input = {root: un(data.root), vault: un(data.vault), store: data.store, tip: un(data.register).subarray(8),
  accepted: {tip: un(data.accepted), record: un(data.acceptedRecord)}};
const at = follow(input);
const id = n => Buffer.alloc(32, n);
const link = [Buffer.alloc(48), 1n];

test('a wrong key gives the same error on every Node and OpenSSL build', () => {
  assert.throws(() => unseal(id(1), 'box', id(2), Buffer.alloc(0), Buffer.alloc(48)), {message: 'Unable to authenticate data'});
});

test('integer extension keys above the JavaScript safe range round trip without merging', () => {
  const raw = Buffer.from('a401011b0020000000000000021b0020000000000001031bffffffffffffffff04', 'hex');
  const v = shape(parse(raw), {1: req(num)}, 'test');
  assert.equal(v.size, 4);
  assert.equal(v.get(9007199254740993n), 3n);
  assert.deepEqual(encode(v), raw);
  assert.throws(() => encode(new Map([[1, 1n], [1n, 2n]])), /key order/);
  assert.throws(() => encode(new Map([[2 ** 53, 1n]])), /inexact/);
  for (const n of [-1n, 1n << 64n]) assert.throws(() => encode(n), /out of range/);
});

test('record storage preserves preference order and counts each valid provider only once', () => {
  const read = policy => recordOf(encode(parse(at.raw).set(14, policy)));
  assert.deepEqual(read([2n, [id(3), id(2)]]).get(14)[1], [id(3), id(2)]);
  for (const p of [[1n, []], [0n, [id(1)]], [2n, [id(1)]], [1n, [id(1), id(1)]],
                   [1n, [Buffer.alloc(31)]], [1n, [id(1)], 0n]]) {
    assert.throws(() => read(p), /storage policy/);
  }
});

test('owner records validate role assignments and disjoint sorted device lists at entry points', () => {
  const read = (field, v) => recordOf(encode(parse(at.raw).set(field, v)));
  assert.throws(() => read(17, []), /approver roles/);
  assert.throws(() => read(13, [id(2), id(1)]), /not sorted/);
  assert.throws(() => read(12, [id(1), id(1)]), /not sorted/);
  assert.throws(() => read(11, [id(1)]), /ID size/);
  assert.throws(() => read(18, [parse(at.raw).get(12)[0]]), /overlapping/);
  const trusted = parse(un(data.business.record));
  const [person, key] = trusted.get(8)[1][0];
  assert.throws(() => recordOf(encode(new Map(trusted).set(18, [person]))), /trusted person/);
  assert.throws(() => recordOf(encode(new Map(trusted).set(17, [[1n, key]]))), /both roles/);
});

test('an unchanged accepted tip can recover its head, and refuses missing or inconsistent evidence', () => {
  const accepted = {tip: input.tip, record: at.raw};
  const expected = readInventory(input);
  assert.deepEqual(readInventory({...input, accepted}), expected);
  const store = {...data.store};
  delete store[at.digest.toString('hex')];
  assert.throws(() => readInventory({...input, accepted, store}), /missing box/);
  assert.deepEqual(readInventory({...input, accepted: {...accepted, head: at.head}, store}), expected);
  const head = encode(parse(at.head).set(2, 0n));
  assert.throws(() => readInventory({...input, accepted: {...accepted, head}}), /head differs/);
});

test('an exposed locker requires a slot and each activity head names a device and a page', () => {
  const locker = new Map([[1, id(1)], [2, 'name'], [3, link]]);
  const cover = new Map([[1, 1n], [3, [locker]], [4, link], [5, link], [6, []], [7, 1n]]);
  checkCover(cover, 1n);
  locker.set(5, true);
  assert.throws(() => checkCover(cover, 1n), /without a key slot/);
  locker.set(4, Buffer.alloc(80));
  checkCover(cover, 1n);
  for (const ref of [[id(1), 1n], [id(1), 0n, link[0]], [id(1), 1n, id(1)]]) {
    assert.throws(() => checkCover(cover.set(6, [ref]), 1n), /activity head/);
  }
});

test('folders require names and sorted unique item IDs, with valid parents', () => {
  const f = new Map([[1, id(1)], [3, 'Folder'], [4, [id(1), id(2)]]]);
  checkFolders([f]);
  for (const ids of [[id(2), id(1)], [id(1), id(1)], [Buffer.alloc(16)]]) {
    assert.throws(() => checkFolders([new Map(f).set(4, ids)]), /folder/);
  }
  assert.throws(() => checkFolders([new Map(f).set(2, id(2))]), /folder tree/);
  f.delete(3);
  assert.throws(() => checkFolders([f]), /missing field 3/);
});

test('approval and receipt numbers are strictly increasing, below next and never reused', () => {
  const rows = ns => ns.map(n => new Map([[1, BigInt(n)]]));
  const check = (a, r) => checkApprovalNumbers(new Map([[5, rows(a)], [6, rows(r)], [9, 12n]]));
  check([2, 10], [1, 3]);
  for (const [a,r] of [[[1,1], []], [[2,1], []], [[], [3,2]], [[3], [3]], [[], [12]], [[13], []]]) {
    assert.throws(() => check(a, r), /approval number/);
  }
});

test('trash matches its retired item and hides the metadata of a locked locker', () => {
  const entry = new Map([[1, id(1)], [2, ''], [3, 1n], [4, []], [5, link]]);
  const row = new Map([[1, id(1)], [2, id(2)], [3, entry], [4, 1n]]);
  const cover = new Map([[3, [new Map([[1, id(2)], [4, Buffer.alloc(80)]])]]]);
  const control = new Map([[7, [id(1)]], [8, [row]]]);
  const check = () => checkTrash(control, cover);
  check();
  entry.set(2, 'hidden');
  assert.throws(check, /metadata/);
  entry.set(2, '').set(4, ['example.test']);
  assert.throws(check, /metadata/);
  entry.set(4, []).set(1, id(3));
  assert.throws(check, /identity/);
  entry.set(1, id(1));
  control.set(7, []);
  assert.throws(check, /identity/);
});

test('saved questions use only the fields and lengths for the requested operation', () => {
  const empty = Buffer.alloc(0);
  const check = (op, context, wrapped) => openRequest(new Map([[3, encode([op, id(1), context, wrapped])], [5, 1n], [6, 2n]]));
  check('get', empty, empty);
  check('decrypt', Buffer.alloc(1024), Buffer.alloc(136));
  assert.throws(() => check('decrypt', empty, empty), /wrapped key/);
  assert.throws(() => check('data-key', Buffer.alloc(1025), empty), /context/);
  assert.throws(() => check('sign', id(2), id(1)), /wrapped key/);
  assert.throws(() => check('login', id(2), empty), /context/);
});
