#!/usr/bin/env node
/**
 * Differential conformance tester (Gap 1: Node.js runtime <-> Lean TSCore semantics)
 * across all validated LemmaScript functions + the live-alias counterexample.
 * Set LEMMASCRIPT_DIR to override the default ../LemmaScript checkout path.
 */

import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import path from "node:path";
import vm from "node:vm";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..");
const tscEvalBin = path.join(repoRoot, ".lake", "build", "bin", "tsc-eval");
const lsDir = process.env.LEMMASCRIPT_DIR
  ? path.resolve(process.env.LEMMASCRIPT_DIR)
  : path.resolve(repoRoot, "..", "LemmaScript");
const examplesDir = path.join(lsDir, "examples");

function loadTsFn(filePath, fnName) {
  let src = readFileSync(filePath, "utf8");
  src = src
    .replace(/export\s+function/g, "function")
    .replace(/(\w+)\?:/g, "$1:")
    .replace(/:\s*\(number\s*\|\s*undefined\)\[\]/g, "")
    .replace(/:\s*number\s*\|\s*null\s*\|\s*undefined/g, "")
    .replace(/:\s*number\s*\|\s*null/g, "")
    .replace(/:\s*number\s*\|\s*undefined/g, "")
    .replace(/:\s*number\[\]\[\]/g, "")
    .replace(/:\s*number\[\]/g, "")
    .replace(/:\s*Item\[\]/g, "")
    .replace(/:\s*Box/g, "")
    .replace(/:\s*number/g, "")
    .replace(/:\s*boolean/g, "")
    .replace(/^type\s+.*$/gm, "")
    .replace(/^export\s+interface\s+.*$/gm, "")
    .replace(/^interface\s+.*$/gm, "")
    .replace(/\]!/g, "]");
  const sandbox = { Math };
  vm.createContext(sandbox);
  vm.runInContext(src, sandbox, { filename: filePath });
  return sandbox[fnName];
}

function runLean(args) {
  const res = spawnSync(tscEvalBin, args, { encoding: "utf8" });
  if (res.status !== 0) throw new Error(`tsc-eval failed for ${args}: ${res.stderr}`);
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
  arraySum: loadTsFn(path.join(examplesDir, "arraySum.ts"), "arraySum"),
  linearSearch: loadTsFn(path.join(examplesDir, "linearSearch.ts"), "linearSearch"),
  maxElement: loadTsFn(path.join(examplesDir, "maxElement.ts"), "maxElement"),
  isSorted: loadTsFn(path.join(examplesDir, "isSorted.ts"), "isSorted"),
  binarySearch: loadTsFn(path.join(examplesDir, "binarySearch.ts"), "binarySearch"),
  arrayContains: loadTsFn(path.join(examplesDir, "arrayContains.ts"), "arrayContains"),
  countOdds: loadTsFn(path.join(examplesDir, "forContinue.ts"), "countOdds"),
  countKeep: loadTsFn(path.join(examplesDir, "forContinue.ts"), "countKeep"),
  classifyNullish: loadTsFn(path.join(examplesDir, "nullish.ts"), "classifyNullish"),
  defaultNullish: loadTsFn(path.join(examplesDir, "nullish.ts"), "defaultNullish"),
  incrementNullish: loadTsFn(path.join(examplesDir, "nullish.ts"), "incrementNullish"),
  reassignInIf: loadTsFn(path.join(examplesDir, "optionReassign.ts"), "reassignInIf"),
  reassignAfterEarlyReturn: loadTsFn(path.join(examplesDir, "optionReassign.ts"), "reassignAfterEarlyReturn"),
  swap: loadTsFn(path.join(examplesDir, "swap.ts"), "swap"),
  liveAliasSwap: (arr, i, j) => {
    let result = arr;
    result[i] = result[j];
    result[j] = arr[i];
    return result;
  },
};

function formatJsVal(v) {
  if (Array.isArray(v)) return `OK:[${v.join(",")}]`;
  if (v === null) return "OK:null";
  if (v === undefined) return "OK:undefined";
  return `OK:${v}`;
}

let passed = 0;
let failed = 0;
function check(label, jsVal, leanArgs) {
  const jsOut = formatJsVal(jsVal);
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

// 3. maxElement (50 cases)
for (let i = 0; i < 50; i++) {
  const len = randInt(1, 20);
  const arr = Array.from({ length: len }, () => randInt(-100, 100));
  check(`maxElement([${arr}])`, fns.maxElement(arr), ["maxElement", arr.join(",")]);
}

// 4. isSorted (50 cases)
for (let i = 0; i < 50; i++) {
  const len = randInt(1, 20);
  const arr = Array.from({ length: len }, () => randInt(-20, 20));
  if (i % 2 === 0) arr.sort((a, b) => a - b);
  check(`isSorted([${arr}])`, fns.isSorted(arr), ["isSorted", arr.join(",")]);
}

// 5. binarySearch (50 cases)
for (let i = 0; i < 50; i++) {
  const len = randInt(0, 25);
  const arr = Array.from({ length: len }, () => randInt(-40, 40)).sort((a, b) => a - b);
  const target = len > 0 && rng() < 0.6 ? arr[randInt(0, len - 1)] : randInt(-50, 50);
  check(`binarySearch([${arr}],${target})`, fns.binarySearch(arr, target), ["binarySearch", arr.join(","), `${target}`]);
}

// 6. arrayContains (50 cases — Frontier 1A: for..of)
for (let i = 0; i < 50; i++) {
  const len = randInt(0, 20);
  const arr = Array.from({ length: len }, () => randInt(-20, 20));
  const target = len > 0 && rng() < 0.6 ? arr[randInt(0, len - 1)] : randInt(-25, 25);
  check(`arrayContains([${arr}],${target})`, fns.arrayContains(arr, target), ["arrayContains", arr.join(","), `${target}`]);
}

// 7. countOdds (50 cases — Frontier 1B: C-style for + continue + negative % Int.tmod)
for (let i = 0; i < 50; i++) {
  const len = randInt(0, 25);
  const arr = Array.from({ length: len }, () => randInt(-30, 30));
  check(`countOdds([${arr}])`, fns.countOdds(arr), ["countOdds", arr.join(",")]);
}

// 8–10. Nullish suite (Frontier 2: null ≠ undefined, 0 ?? fallback === 0, narrowing)
const nullishInputs = [null, undefined, 0, -1, 1, -42, 99, ...Array.from({ length: 13 }, () => randInt(-100, 100))];
for (const v of nullishInputs) {
  const arg = v === null ? "null" : v === undefined ? "undefined" : `${v}`;
  check(`classifyNullish(${arg})`, fns.classifyNullish(v), ["classifyNullish", arg]);
  const fb = randInt(-50, 50);
  check(`defaultNullish(${arg},${fb})`, fns.defaultNullish(v, fb), ["defaultNullish", arg, `${fb}`]);
  check(`incrementNullish(${arg})`, fns.incrementNullish(v), ["incrementNullish", arg]);
}

// 11. swap (50 cases — Frontier 3: mutable heap-aliased arrays, including i === j)
for (let k = 0; k < 50; k++) {
  const len = randInt(1, 15);
  const arr = Array.from({ length: len }, () => randInt(-50, 50));
  const i = randInt(0, len - 1);
  const j = k % 5 === 0 ? i : randInt(0, len - 1);
  check(`swap([${arr}],${i},${j})`, fns.swap([...arr], i, j), ["swap", arr.join(","), `${i}`, `${j}`]);
}

// 12. liveAliasSwap (10 cases — confirms Node.js AND TSCore agree on live aliasing!)
for (let k = 0; k < 10; k++) {
  const arr = k === 0 ? [10, 20] : Array.from({ length: randInt(2, 8) }, () => randInt(-20, 20));
  const i = k === 0 ? 0 : randInt(0, arr.length - 1);
  const j = k === 0 ? 1 : randInt(0, arr.length - 1);
  check(`liveAliasSwap([${arr}],${i},${j})`, fns.liveAliasSwap([...arr], i, j), ["liveAliasSwap", arr.join(","), `${i}`, `${j}`]);
}

// 1b. arraySum (50 cases)
for (let i = 0; i < 50; i++) {
  const len = randInt(0, 20);
  const arr = Array.from({ length: len }, () => randInt(-100, 100));
  check(`arraySum([${arr}])`, fns.arraySum(arr), ["arraySum", arr.join(",")]);
}

// 10b. optionReassign (PR #408: undefined, 0, 1, random ints)
for (const v of [undefined, 0, 1, -5, 42]) {
  const arg = v === undefined ? "undefined" : `${v}`;
  check(`reassignInIf(${arg})`, fns.reassignInIf(v), ["reassignInIf", arg]);
  check(`reassignAfterEarlyReturn(${arg})`, fns.reassignAfterEarlyReturn(v), ["reassignAfterEarlyReturn", arg]);
}

// 7b. countKeep (50 cases — REAL BUG #1 FIX: for + switch + continue + early return + fallthrough)
const kinds = ["keep", "skip", "stop"];
for (let i = 0; i < 50; i++) {
  const len = randInt(0, 15);
  const codes = Array.from({ length: len }, () => randInt(0, i % 2 === 0 ? 1 : 2));
  const items = codes.map((c) => ({ kind: kinds[c] }));
  check(`countKeep([${codes}])`, fns.countKeep(items), ["countKeep", codes.join(",")]);
}

// 7c. switchEmptyArm (3 cases — REAL BUG #2 FIX: empty switch case before non-empty default)
for (const [tag, code] of [["a", 0], ["b", 1], ["c", 2]]) {
  const jsRes = (() => { let x = 0; switch (tag) { case "a": break; default: x = 1; break; } return x; })();
  check(`switchEmptyArm("${tag}")`, jsRes, ["switchEmptyArm", `${code}`]);
}

// 7d. floorDiv (12 cases across all 4 sign quadrants — REAL BUG #3 FIX: Math.floor(a / b) → Int.fdiv)
for (const [a, b] of [[7, 2], [-7, 2], [7, -2], [-7, -2], [6, -2], [-6, -2], [0, -2], [1, -3], [-1, -3], [15, -4], [-15, 4], [-15, -4]]) {
  check(`floorDiv(${a},${b})`, Math.floor(a / b), ["floorDiv", `${a}`, `${b}`]);
}

// 7e. switchGuardedBreak (4 cases — REAL BUG #4 FIX: guarded break inside switch in loop, Dafny + Lean)
for (const [tag, code] of [["a", 0], ["b", 1]]) {
  for (const flag of [true, false]) {
    const jsRes = (() => {
      let count = 0;
      let i = 0;
      while (i < 2) {
        switch (tag) {
          case "a": if (flag) break; count += 10; break;
          case "b": break;
        }
        count += 1;
        i += 1;
      }
      return count;
    })();
    check(`switchGuardedBreak("${tag}",${flag})`, jsRes, ["switchGuardedBreak", `${code}`, `${flag}`]);
  }
}

console.log(`Differential testing (18 validated functions + liveAliasSwap): ${passed} passed, ${failed} failed.`);
if (failed > 0) process.exit(1);
