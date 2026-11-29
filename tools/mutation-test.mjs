#!/usr/bin/env node
/**
 * Mutation test for lemmascript-validate (runs all mutations in parallel):
 *
 * Injects realistic unsound translator bugs into the generated Velvet methods
 * in `Generated/*Valid.lean` across 11 modules (including all hard frontiers)
 * and verifies that the Lean 4 translation-validation proofs (`*_sim`) REJECT
 * every single mutated translation.
 *
 * Also checks three cases where Velvet's own `prove_correct` STILL PASSES on the
 * buggy translation (`clamp` -> `return lo`, `swap` live-alias, and `optionReassign`
 * pre-PR-#408), demonstrating why translation validation is necessary to remove
 * `lsc`'s body lowering from the TCB!
 */

import { spawn, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const MAX_CONCURRENCY = Math.max(1, Math.min(4, availableParallelism()));

async function mapLimit(items, limit, fn) {
  const results = new Array(items.length);
  let nextIdx = 0;
  async function worker() {
    while (true) {
      const i = nextIdx++;
      if (i >= items.length) return;
      results[i] = await fn(items[i], i);
    }
  }
  await Promise.all(Array.from({ length: Math.min(limit, items.length) }, () => worker()));
  return results;
}

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..");

/** Parse section offsets (`/-! ## 1.`, `## 2.`, `## 3.`, `## 4.`, `end Generated.`)
 *  so stripping never touches comments outside Section 1 or fails silently. */
function findSections(src, label) {
  const idx1 = src.indexOf("/-! ## 1.");
  const idx2 = src.indexOf("/-! ## 2.");
  const idx3 = src.indexOf("/-! ## 3.");
  const idx4 = src.indexOf("/-! ## 4.");
  const idxEnd = src.lastIndexOf("end Generated.");
  if (idx1 < 0 || idx2 <= idx1 || idx3 <= idx2 || idx4 <= idx3 || idxEnd <= idx4) {
    throw new Error(
      `Missing expected section headers in ${label} (##1=${idx1}, ##2=${idx2}, ##3=${idx3}, ##4=${idx4}, end=${idxEnd})`
    );
  }
  return { idx1, idx2, idx3, idx4, idxEnd };
}

/** Keep everything through `*_sim` (dropping `prove_correct` inside Section 1,
 *  plus Section 4+ soundness/refutation theorems) so we isolate whether `*_sim`
 *  itself catches the translator bug! */
function isolateSimOnly(src, label) {
  const { idx1, idx2, idx4, idxEnd } = findSections(src, label);
  const sec1 = src.slice(idx1, idx2);
  const proveMatch = sec1.match(/^prove_correct\b/m);
  if (!proveMatch || proveMatch.index === undefined) {
    throw new Error(`No top-level \`prove_correct\` found in Section 1 of ${label}`);
  }
  const sec1NoProof = sec1.slice(0, proveMatch.index);
  const prefix = src.slice(0, idx1) + sec1NoProof;
  const simStartLine = prefix.split("\n").length;
  const text = prefix + src.slice(idx2, idx4) + src.slice(idxEnd);
  const sec3Offset = text.indexOf("/-! ## 3.");
  const sec3StartLine = text.slice(0, sec3Offset).split("\n").length;
  return { text, simStartLine, sec3StartLine };
}

/** Keep only Section 1 (Velvet method + `prove_correct`) to test whether Velvet's
 *  own verifier still accepts a mutated translation. */
function isolateVelvetOnly(src, label) {
  const { idx2, idxEnd } = findSections(src, label);
  return src.slice(0, idx2) + src.slice(idxEnd);
}

const SYNTAX_OR_ENV_RE =
  /unterminated comment|unexpected token|expected token|unexpected end of input|invalid syntax|unknown module prefix|bad import|unknown identifier|unknown constant|unknown tactic/i;

const RESOURCE_LIMIT_RE =
  /deterministic timeout|maximum recursion depth has been reached|maxHeartbeats|maxRecDepth|out of memory|stack overflow|deep recursion was detected/i;

/** Classify a Lean run on `simOnly` text: distinguish genuine `*_sim` proof
 *  rejections (errors strictly inside Section 3 with no syntax, resource-limit,
 *  or wall-clock timeout faults) from broken harnesses, syntax errors,
 *  elaboration errors in Section 1/2, or timeouts. */
function classifySimResult(res, filePath, sec3StartLine) {
  if (res.timedOut) {
    return { kind: "timeout", detail: "Lean timed out before completing *_sim check" };
  }
  if (res.status === 0) {
    return { kind: "escaped", detail: "Lean exited 0 (proof accepted mutated translation)" };
  }
  const combined = `${res.stdout}\n${res.stderr}`;
  const limitHit = combined.match(RESOURCE_LIMIT_RE);
  if (limitHit) {
    return { kind: "resource_limit", detail: `Lean hit internal resource limit (${limitHit[0]}): ${combined.trim().split("\n")[0]}` };
  }
  const syntaxHit = combined.match(SYNTAX_OR_ENV_RE);
  if (syntaxHit) {
    return { kind: "syntax_error", detail: `Lean reported syntax/env error (${syntaxHit[0]}): ${combined.trim().split("\n")[0]}` };
  }
  const escapedPath = filePath.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const errLines = [...combined.matchAll(new RegExp(`${escapedPath}:(\\d+):\\d+:\\s*error:(.*)`, "g"))].map((m) => ({
    line: Number(m[1]),
    msg: m[2].trim(),
  }));
  if (errLines.length === 0) {
    return { kind: "unknown_failure", detail: `Non-zero exit (${res.status}) without Lean error diagnostics: ${combined.trim().slice(0, 200)}` };
  }
  const preSimErr = errLines.find((e) => e.line < sec3StartLine);
  if (preSimErr) {
    return {
      kind: "pre_sim_error",
      detail: `Error at line ${preSimErr.line} (before Section 3 at line ${sec3StartLine}): ${preSimErr.msg}`,
    };
  }
  return { kind: "proof_rejected", detail: `line ${errLines[0].line}: ${errLines[0].msg}` };
}

function runLeanAsync(leanBin, file, leanPath) {
  return new Promise((resolve) => {
    const child = spawn(leanBin, [file], {
      cwd: repoRoot,
      env: { ...process.env, LEAN_PATH: leanPath },
      stdio: ["ignore", "pipe", "pipe"],
    });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (d) => (stdout += d));
    child.stderr.on("data", (d) => (stderr += d));
    let timedOut = false;
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill("SIGKILL");
      resolve({ status: -1, timedOut: true, stdout, stderr: stderr + "\n[timeout]" });
    }, 90000);
    child.on("close", (code) => {
      clearTimeout(timer);
      if (!timedOut) resolve({ status: code ?? 1, timedOut: false, stdout, stderr });
    });
  });
}

const mutations = [
  // ── Original 5 examples ──
  {
    name: "clamp: translator emits `return lo` (passes Velvet prove_correct, caught by clamp_sim!)",
    file: "Generated/ClampValid.lean",
    checkVelvetStillPasses: true,
    find: /method clamp[\s\S]*?return result/,
    replace: `method clamp (x : Int) (lo : Int) (hi : Int) returns (res : Int)
  requires require_1: (lo ≤ hi : Prop)
  ensures ensures_1: (res ≥ lo : Prop)
  ensures ensures_2: (res ≤ hi : Prop)
  do
    return lo`,
  },
  {
    name: "clamp: translator drops upper-bound clamp (`if result > hi` -> `if result > hi + 1`)",
    file: "Generated/ClampValid.lean",
    find: "if result > hi then",
    replace: "if result > hi + 1 then",
  },
  {
    name: "linearSearch: translator forgets `break` after finding target",
    file: "Generated/LinearSearchValid.lean",
    find: "result := i\n        break",
    replace: "result := i",
  },
  {
    name: "maxElement: translator reads `arr[1]!` instead of `arr[0]!`",
    file: "Generated/MaxElementValid.lean",
    find: "let mut max : Int := arr[0]!",
    replace: "let mut max : Int := arr[1]!",
  },
  {
    name: "isSorted: translator flips `>` to `≥` in disorder check",
    file: "Generated/IsSortedValid.lean",
    find: "if arr[i]! > arr[i + 1]! then",
    replace: "if arr[i]! ≥ arr[i + 1]! then",
  },
  {
    name: "binarySearch: translator emits `lo := mid + 2` instead of `mid + 1`",
    file: "Generated/BinarySearchValid.lean",
    find: "lo := mid + 1",
    replace: "lo := mid + 2",
  },

  // ── Frontier 1A: for..of (`arrayContains`) ──
  {
    name: "arrayContains (for..of): off-by-one `_rangeStop0 := arr.size - 1`",
    file: "Generated/ArrayContainsValid.lean",
    find: "let _rangeStop0 : Nat := arr.size",
    replace: "let _rangeStop0 : Nat := arr.size - 1",
  },
  {
    name: "arrayContains (for..of): wrong comparison `if x = target + 1`",
    file: "Generated/ArrayContainsValid.lean",
    find: "if x = target then",
    replace: "if x = target + 1 then",
  },

  // ── Frontier 1B: C-style `for` + `continue` + `%` (`countOdds`) ──
  {
    name: "countOdds (for+continue): translator forgets duplicated `i := i + 1` in continue branch!",
    file: "Generated/CountOddsValid.lean",
    find: "if Int.tmod xs[i]! 2 = 0 then\n        i := i + 1",
    replace: "if Int.tmod xs[i]! 2 = 0 then\n        pure ()",
  },
  {
    name: "countOdds (for+continue): translator increments `n := n + 2` instead of `n + 1`",
    file: "Generated/CountOddsValid.lean",
    find: "n := n + 1",
    replace: "n := n + 2",
  },

  // ── Frontier 2: Nullish & Pure mirrors (`nullish`) ──
  {
    name: "nullish (classifyNullish): translator conflates `undefined` with `null` (returns 1 for both)",
    file: "Generated/NullishValid.lean",
    find: "if _h1 : ((value).isUndefined) = true then\n      2",
    replace: "if _h1 : ((value).isUndefined) = true then\n      1",
  },
  {
    name: "nullish (incrementNullish): translator emits `+ 2` instead of `+ 1` inside narrowed branch",
    file: "Generated/NullishValid.lean",
    find: "result := Nullish.value (((value).get (by grind)) + 1)",
    replace: "result := Nullish.value (((value).get (by grind)) + 2)",
  },

  // ── Frontier 3: Mutable arrays & aliasing (`swap`) ──
  {
    name: "swap (heap mutation): translator writes `tmp` into `i` instead of `result[j]!`",
    file: "Generated/SwapValid.lean",
    find: "result := result.set! i result[j]!",
    replace: "result := result.set! i tmp",
  },
  {
    name: "swap (live-alias bug!): translator reads `arr[i]!` after mutating alias `result` (passes Velvet, caught by swap_sim!)",
    file: "Generated/SwapValid.lean",
    checkVelvetStillPasses: true,
    find: /method swap[\s\S]*?return result/,
    replace: `method swap (arr : Array Int) (i : Nat) (j : Nat) returns (res : Array Int)
  requires require_1: (i < arr.size : Prop)
  requires require_2: (j < arr.size : Prop)
  ensures ensures_1: (res.size = arr.size : Prop)
  ensures ensures_2: (res[i]! = arr[j]! : Prop)
  ensures ensures_3: (res[j]! = arr[i]! : Prop)
  do
    let mut result : Array Int := arr
    result := result.set! i result[j]!
    result := result.set! j arr[i]!
    return result`,
    alsoReplace: {
      find: /def swapAST : Stmt :=[\s\S]*?\(\.ret \(\.var "result"\)\)\)\)\)\)/,
      replace: `def swapAST : Stmt :=
  (.seq (.letDecl "result" (.var "arr"))
    (.seq (.arrSet "result" (.var "i") (.arrIdx (.var "result") (.var "j")))
      (.seq (.arrSet "result" (.var "j") (.arrIdx (.var "arr") (.var "i")))
        (.ret (.var "result")))))`,
    },
  },
  // ── Real LemmaScript Regression: PR #408 (`optionReassign`) ──
  {
    name: "optionReassign (PR #408 pre-fix bug!): stale `_x_val` binder (Velvet proves FALSE `res = 1`, caught by reassignInIf_sim!)",
    file: "Generated/OptionReassignValid.lean",
    checkVelvetStillPasses: true,
    find: /method reassignInIf[\s\S]*?return 0/,
    replace: `method reassignInIf (input : Option Int) returns (res : Int)
  requires require_1: ((match input with | .some _value => _value == 1 | .none => false) : Prop)
  ensures ensures_1: (res = 1 : Prop)
  do
    let mut x : Option Int := input
    if _h0 : x.isSome = true then
      let _x_val := x.get _h0
      x := some 5
      return _x_val
    return 0`,
  },

  // ── Auto-generated `arraySum` ──
  {
    name: "arraySum: translator skips element (`sum := sum + arr[i]!` -> `sum := sum + 1`)",
    file: "Generated/ArraySumValid.lean",
    find: "sum := sum + arr[i]!",
    replace: "sum := sum + 1",
  },
];

// Contract-translation mutations: Velvet `prove_correct` AND `*_sim` both pass,
// so ONLY independent contract refinement inside Section 4 (`*_ts_sound`) can catch them!
const contractMutations = [
  {
    name: "clamp (contract weakening): translator drops ensures to `True` (passes Velvet + clamp_sim, caught by clamp_ts_sound!)",
    file: "Generated/ClampValid.lean",
    find: "  ensures ensures_1: (res ≥ lo : Prop)\n  ensures ensures_2: (res ≤ hi : Prop)",
    replace: "  ensures ensures_1: (True : Prop)",
  },
  {
    name: "clamp (contract strengthening): translator strengthens requires to `False` (passes Velvet + clamp_sim, caught by clamp_ts_sound!)",
    file: "Generated/ClampValid.lean",
    find: "  requires require_1: (lo ≤ hi : Prop)",
    replace: "  requires require_1: (False : Prop)",
  },
];

const envRes = spawnSync("lake", ["env", "printenv", "LEAN_PATH"], { cwd: repoRoot, encoding: "utf8" });
if (envRes.status !== 0) throw new Error(`lake env failed: ${envRes.stderr}`);
const leanPath = envRes.stdout.trim();
const leanBin = spawnSync("lake", ["env", "which", "lean"], { cwd: repoRoot, encoding: "utf8" }).stdout.trim();

const workDir = mkdtempSync(path.join(tmpdir(), "ls-validate-mut-"));

try {
  // 1. Verify EVERY unmodified control module passes `isolateSimOnly` cleanly.
  const uniqueFiles = [...new Set(mutations.map((m) => m.file))];
  const controlResults = await mapLimit(uniqueFiles, MAX_CONCURRENCY, async (file, idx) => {
    const orig = readFileSync(path.join(repoRoot, file), "utf8");
    const { text } = isolateSimOnly(orig, `${file} (control)`);
    const cf = path.join(workDir, `control_${idx}.lean`);
    writeFileSync(cf, text, "utf8");
    const res = await runLeanAsync(leanBin, cf, leanPath);
    return { file, res };
  });
  const failedControls = controlResults.filter((c) => c.res.status !== 0);
  if (failedControls.length > 0) {
    for (const c of failedControls) {
      console.error(`CONTROL FAILED | ${c.file}\n${c.res.stdout}\n${c.res.stderr}`);
    }
    throw new Error(`${failedControls.length}/${uniqueFiles.length} unmodified control(s) failed isolateSimOnly`);
  }
  console.log(`Controls: ${uniqueFiles.length}/${uniqueFiles.length} unmodified modules passed *_sim cleanly.\n`);

  // 2. Run all mutated translations and verify each is rejected by `*_sim` itself
  //    (not by a syntax error, pre-Section-3 elaboration error, or timeout).
  const results = await mapLimit(mutations, MAX_CONCURRENCY, async (m, idx) => {
    const orig = readFileSync(path.join(repoRoot, m.file), "utf8");
    let mutatedFull = orig.replace(m.find, m.replace);
    if (mutatedFull === orig) {
      throw new Error(`Mutation pattern did not match in ${m.file}: ${m.name}`);
    }
    if (m.alsoReplace) {
      const before = mutatedFull;
      mutatedFull = mutatedFull.replace(m.alsoReplace.find, m.alsoReplace.replace);
      if (mutatedFull === before) {
        throw new Error(`Secondary pattern did not match in ${m.file}: ${m.name}`);
      }
    }
    if (m.checkVelvetStillPasses) {
      const velvetOnly = isolateVelvetOnly(mutatedFull, m.name);
      const vf = path.join(workDir, `velvet_${idx}.lean`);
      writeFileSync(vf, velvetOnly, "utf8");
      const vres = await runLeanAsync(leanBin, vf, leanPath);
      if (vres.status !== 0) {
        throw new Error(`Expected Velvet prove_correct to pass on ${m.name}:\n${vres.stdout}\n${vres.stderr}`);
      }
    }
    const { text, sec3StartLine } = isolateSimOnly(mutatedFull, m.name);
    const sf = path.join(workDir, `sim_${idx}.lean`);
    writeFileSync(sf, text, "utf8");
    const res = await runLeanAsync(leanBin, sf, leanPath);
    const cls = classifySimResult(res, sf, sec3StartLine);
    return { name: m.name, ...cls };
  });

  // 3. Run contract-translation mutations (must pass BOTH Velvet prove_correct AND *_sim,
  //    then be rejected strictly inside Section 4 `*_ts_sound`!).
  const contractResults = await mapLimit(contractMutations, MAX_CONCURRENCY, async (m, idx) => {
    const orig = readFileSync(path.join(repoRoot, m.file), "utf8");
    const mutatedFull = orig.replace(m.find, m.replace);
    if (mutatedFull === orig) {
      throw new Error(`Contract mutation pattern did not match in ${m.file}: ${m.name}`);
    }
    const velvetOnly = isolateVelvetOnly(mutatedFull, m.name);
    const vf = path.join(workDir, `cvelvet_${idx}.lean`);
    writeFileSync(vf, velvetOnly, "utf8");
    const vres = await runLeanAsync(leanBin, vf, leanPath);
    if (vres.status !== 0) {
      throw new Error(`Expected Velvet prove_correct to pass on ${m.name}:\n${vres.stdout}\n${vres.stderr}`);
    }
    const { text: simOnly } = isolateSimOnly(mutatedFull, m.name);
    const sf = path.join(workDir, `csim_${idx}.lean`);
    writeFileSync(sf, simOnly, "utf8");
    const sres = await runLeanAsync(leanBin, sf, leanPath);
    if (sres.status !== 0) {
      throw new Error(`Expected *_sim alone to pass on ${m.name}:\n${sres.stdout}\n${sres.stderr}`);
    }
    const { idx4 } = findSections(mutatedFull, m.name);
    const sec4StartLine = mutatedFull.slice(0, idx4).split("\n").length;
    const ff = path.join(workDir, `cfull_${idx}.lean`);
    writeFileSync(ff, mutatedFull, "utf8");
    const res = await runLeanAsync(leanBin, ff, leanPath);
    const cls = classifySimResult(res, ff, sec4StartLine);
    return { name: m.name, ...cls };
  });

  const allResults = [...results, ...contractResults];
  const totalCount = mutations.length + contractMutations.length;
  let caught = 0;
  let escaped = 0;
  let invalid = 0;
  for (const r of allResults) {
    if (r.kind === "proof_rejected") {
      console.log(`CAUGHT  | ${r.name}`);
      caught++;
    } else if (r.kind === "escaped") {
      console.error(`ESCAPED | ${r.name}`);
      escaped++;
    } else {
      console.error(`INVALID (${r.kind}) | ${r.name}\n        ${r.detail}`);
      invalid++;
    }
  }
  console.log(
    `\nMutation test summary: ${caught}/${totalCount} caught by proof rejection (${results.filter(r => r.kind === "proof_rejected").length}/${mutations.length} *_sim + ${contractResults.filter(r => r.kind === "proof_rejected").length}/${contractMutations.length} contract *_ts_sound), ${escaped} escaped, ${invalid} invalid (syntax/resource-limit/pre-sim/timeout).`
  );
  if (escaped > 0 || invalid > 0) process.exit(1);
} finally {
  rmSync(workDir, { recursive: true, force: true });
}
