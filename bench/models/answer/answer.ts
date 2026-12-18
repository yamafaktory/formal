import { readFileSync, writeFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [file, fn, spread, inputs, answers, name] = process.argv.slice(2);
const run = (await import(pathToFileURL(file).href))[fn];
const given: unknown[] = JSON.parse(readFileSync(inputs, 'utf8'))[name];
const args = (value: unknown[], count: number): unknown[] =>
  count > 2 ? [value[0], ...args(value[1] as unknown[], count - 1)] : value;
const found = given.map(value => (spread === '0' ? run(value) : run(...args(value as unknown[], Number(spread)))));
writeFileSync(answers, JSON.stringify({ [name]: found }));
