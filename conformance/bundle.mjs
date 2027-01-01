// Regenerate the published test manifest only after reviewing the changes.
import {readFileSync, writeFileSync} from 'node:fs';
import {checksums} from './scripts/common.mjs';
import {fileURLToPath} from 'node:url';

const manifest = new URL('./scripts/checksums.txt', import.meta.url);
const content = checksums(fileURLToPath(new URL('../format/format.json', import.meta.url)));
const args = process.argv.slice(2);
if (args.length === 1 && args[0] === '--write') writeFileSync(manifest, content);
else if (args.length) throw new Error('usage: node conformance/bundle.mjs [--write]');
if (readFileSync(manifest, 'utf8') !== content) throw new Error('Test files differ from the published manifest');
console.log('DS Vault v1 test checksums match');
