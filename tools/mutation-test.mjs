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
 * `lsc` from the TCB!
 */

import { spawn, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..");

/** Keep everything through `*_sim` (dropping `prove_correct`, `*_ts_sound`, and Section 5)
 *  so we isolate whether `*_sim` itself catches the translator bug! */
function isolateSimOnly(src) {
  return src
    .replace(/prove_correct[\s\S]*?(?=\/-! ## 2\.)/g, "")
    .replace(/\/-! ## 4\. End-to-End Soundness Theorem[\s\S]*?(?=end Generated\.)/, "");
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
    const timer = setTimeout(() => {
      child.kill("SIGKILL");
      resolve({ status: -1, stdout, stderr: stderr + "\n[timeout]" });
    }, 30000);
    child.on("close", (code) => {
      clearTimeout(timer);
      resolve({ status: code ?? 1, stdout, stderr });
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

const envRes = spawnSync("lake", ["env", "printenv", "LEAN_PATH"], { cwd: repoRoot, encoding: "utf8" });
if (envRes.status !== 0) throw new Error(`lake env failed: ${envRes.stderr}`);
const leanPath = envRes.stdout.trim();
const leanBin = spawnSync("lake", ["env", "which", "lean"], { cwd: repoRoot, encoding: "utf8" }).stdout.trim();

const workDir = mkdtempSync(path.join(tmpdir(), "ls-validate-mut-"));

try {
  const results = await Promise.all(
    mutations.map(async (m, idx) => {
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
        const velvetOnly = mutatedFull.replace(/\/-! ## 2\.[\s\S]*?(?=end Generated\.)/, "");
        const vf = path.join(workDir, `velvet_${idx}.lean`);
        writeFileSync(vf, velvetOnly, "utf8");
        const vres = await runLeanAsync(leanBin, vf, leanPath);
        if (vres.status !== 0) {
          throw new Error(`Expected Velvet prove_correct to pass on ${m.name}:\n${vres.stdout}\n${vres.stderr}`);
        }
      }
      const simOnly = isolateSimOnly(mutatedFull);
      const sf = path.join(workDir, `sim_${idx}.lean`);
      writeFileSync(sf, simOnly, "utf8");
      const res = await runLeanAsync(leanBin, sf, leanPath);
      return { name: m.name, caught: res.status !== 0 };
    })
  );

  let caught = 0;
  let escaped = 0;
  for (const r of results) {
    if (r.caught) {
      console.log(`CAUGHT  | ${r.name}`);
      caught++;
    } else {
      console.error(`ESCAPED | ${r.name}`);
      escaped++;
    }
  }
  console.log(`\nMutation test summary: ${caught}/${mutations.length} unsound translations caught by *_sim, ${escaped} escaped.`);
  if (escaped > 0) process.exit(1);
} finally {
  rmSync(workDir, { recursive: true, force: true });
}
