#!/usr/bin/env node
/**
 * Differential conformance tester (Gap 1: Node.js runtime <-> Lean TSCore semantics)
 * across all 5 auto-validated LemmaScript examples.
 */

import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import path from "node:path";
import vm from "node:vm";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..");
const tscEvalBin = path.join(repoRoot, ".lake", "build", "bin", "tsc-eval");
const examplesDir = path.resolve(repoRoot, "..", "LemmaScript", "examples");

function loadTsFn(filePath, fnName) {
  let src = readFileSync(filePath, "utf8");
  src = src
    .replace(/export\s+function/g, "function")
    .replace(/:\s*number\[\]/g, "")
    .replace(/:\s*number/g, "")
    .replace(/:\s*boolean/g, "");
  const sandbox = { Math };
  vm.createContext(sandbox);
  vm.runInContext(src, sandbox, { filename: filePath });
  return sandbox[fnName];
}

function runLean(args) {
  const res = spawnSync(tscEvalBin, args, { encoding: "utf8" });
  if (res.status !== 0) throw new Error(`tsc-eval failed: ${res.stderr}`);
  return res.stdout.trim();
}

function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const rng = mulberry32(20261127);
const randInt = (lo, hi) => lo + Math.floor(rng() * (hi - lo + 1));

const fns = {
  clamp: loadTsFn(path.join(examplesDir, "clamp.ts"), "clamp"),
  linearSearch: loadTsFn(path.join(examplesDir, "linearSearch.ts"), "linearSearch"),
  maxElement: loadTsFn(path.join(examplesDir, "maxElement.ts"), "maxElement"),
  isSorted: loadTsFn(path.join(examplesDir, "isSorted.ts"), "isSorted"),
  binarySearch: loadTsFn(path.join(examplesDir, "binarySearch.ts"), "binarySearch"),
};

let passed = 0;
let failed = 0;
function check(label, jsVal, leanArgs) {
  const jsOut = `OK:${jsVal}`;
  const leanOut = runLean(leanArgs);
  if (jsOut !== leanOut) {
    console.error(`MISMATCH ${label}: Node=${jsOut}, Lean=${leanOut}`);
    failed++;
  } else {
    passed++;
  }
}

// 1. clamp (50 cases)
for (let i = 0; i < 50; i++) {
  const lo = randInt(-500, 500);
  const hi = lo + randInt(0, 300);
  const x = randInt(-800, 800);
  check(`clamp(${x},${lo},${hi})`, fns.clamp(x, lo, hi), ["clamp", `${x}`, `${lo}`, `${hi}`]);
}

// 2. linearSearch (50 cases)
for (let i = 0; i < 50; i++) {
  const len = randInt(0, 20);
  const arr = Array.from({ length: len }, () => randInt(-20, 20));
  const target = len > 0 && rng() < 0.6 ? arr[randInt(0, len - 1)] : randInt(-25, 25);
  check(`linearSearch([${arr}],${target})`, fns.linearSearch(arr, target), ["linearSearch", arr.join(","), `${target}`]);
}

// 3. maxElement (50 cases, nonempty per requires)
for (let i = 0; i < 50; i++) {
  const len = randInt(1, 20);
  const arr = Array.from({ length: len }, () => randInt(-100, 100));
  check(`maxElement([${arr}])`, fns.maxElement(arr), ["maxElement", arr.join(",")]);
}

// 4. isSorted (50 cases, nonempty per requires, mix sorted & unsorted)
for (let i = 0; i < 50; i++) {
  const len = randInt(1, 20);
  const arr = Array.from({ length: len }, () => randInt(-20, 20));
  if (i % 2 === 0) arr.sort((a, b) => a - b);
  check(`isSorted([${arr}])`, fns.isSorted(arr), ["isSorted", arr.join(",")]);
}

// 5. binarySearch (50 cases, sorted per requires)
for (let i = 0; i < 50; i++) {
  const len = randInt(0, 25);
  const arr = Array.from({ length: len }, () => randInt(-40, 40)).sort((a, b) => a - b);
  const target = len > 0 && rng() < 0.6 ? arr[randInt(0, len - 1)] : randInt(-50, 50);
  check(`binarySearch([${arr}],${target})`, fns.binarySearch(arr, target), ["binarySearch", arr.join(","), `${target}`]);
}

console.log(`Differential testing (5 examples): ${passed} passed, ${failed} failed.`);
if (failed > 0) process.exit(1);
