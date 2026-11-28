#!/usr/bin/env node
/**
 * Mutation test for lemmascript-validate (runs all mutations in parallel):
 *
 * Injects realistic unsound translator bugs into the generated Velvet methods
 * in `Generated/*Valid.lean` and verifies that the Lean 4 translation-validation
 * proof (`*_sim`) REJECTS every single mutated translation.
 *
 * For mutation #1 (`clamp` -> `return lo`), we also verify that Velvet's own
 * `prove_correct clamp` STILL SUCCEEDS on the buggy translation, demonstrating
 * why translation validation is necessary to remove `lsc` from the TCB!
 */

import { spawn, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..");

/** Keep everything through `*_sim` (dropping `prove_correct` and `*_ts_sound`)
 *  so we isolate whether `*_sim` itself catches the translator bug! */
function isolateSimOnly(src) {
  return src
    .replace(/prove_correct[\s\S]*?(?=\/-! ## 2\.)/, "")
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
      const mutatedFull = orig.replace(m.find, m.replace);
      if (mutatedFull === orig) {
        throw new Error(`Mutation pattern did not match in ${m.file}: ${m.name}`);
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
