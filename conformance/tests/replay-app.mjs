// Scripted responses for testing the driver only. All roles share one replay.
// No real app should read another device's state or simulate an enrollment.
import {existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {join, dirname, basename} from 'node:path';

const q = JSON.parse(readFileSync(0, 'utf8')), fault = process.env.INTEROP_FAULT;
const role = process.argv[2], id = basename(dirname(q.state));
if (q.interop !== 1 || (id[0] !== role && !(role === 'A' && id[0] === 'C'))) throw Error('routing');
const path = join(dirname(q.storage), 'replay.json');
const sim = existsSync(path) ? JSON.parse(readFileSync(path)) : {N: 0};

function commit() {
  sim.N++;
  const out = execFileSync(process.argv[3], [], {input: JSON.stringify(sim), maxBuffer: 20000000, encoding: 'utf8'});
  const {store, ...snapshot} = JSON.parse(out.split('\n')[0]);
  const dir = join(q.storage, 'vaults-1', snapshot.register);
  for (const [name, value] of Object.entries(store)) {
    const folder = join(dir, 'boxes', name.slice(0, 2));
    mkdirSync(folder, {recursive: true});
    writeFileSync(join(folder, name), Buffer.from(value, 'base64'));
  }
  const reg = Buffer.alloc(64);
  reg.writeBigUInt64BE(BigInt(sim.N));
  Buffer.from(snapshot.tip, 'base64').copy(reg, 8);
  writeFileSync(join(dir, 'register'), reg);
  Object.assign(sim, snapshot);
  return {vault: sim.vault, halves: sim.halves, keys: [{publicKey: 'synthetic'}]};
}

const results = q.steps.map(s => {
  const ok = {ok: true, state: 'open', saving: true, items: ['bank', 'orders']};
  if (id[1] === '1' && sim.N >= 7) {
    return fault === 'blocked' ? ok : {ok: false, saving: false, state: 'locked'};
  }
  switch (s.do) {
    case 'create': case 'restore': return {...ok, ...commit()};
    case 'join': return {...ok, message: 'join'};
    case 'add-device': return {...ok, message: 'plan'};
    case 'continue':
      if (s.message === 'plan') return {...ok, message: 'approval'};
      if (s.message === 'approval') { commit(); return {...ok, message: 'paired'}; }
      if (s.message === 'paired') return {...ok, done: true};
      throw Error('message');
    case 'add': sim.Password = s.password; commit(); return ok;
    case 'add-secret': sim.Value = s.value; commit(); return ok;
    case 'edit': sim.Updated = s.set.password; commit(); return ok;
    case 'sync': {
      const final = sim.N === 9 && q.steps.length === 2;
      return {...ok, tip: final && fault === 'fork' ? 'wrong' : sim.tip,
        recordDigest: fault === 'digest' ? 'wrong' : sim.recordDigest};
    }
    case 'show': return {...ok, password: fault === 'value' ? sim.Password : sim.Updated};
    case 'show-secret': return {...ok, value: sim.Value};
    case 'unlock': case 'finish': return ok;
    default: throw Error('unknown step');
  }
});
writeFileSync(path, JSON.stringify(sim));
console.log(JSON.stringify({results}));
