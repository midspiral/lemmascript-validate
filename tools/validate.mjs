#!/usr/bin/env node
/**
 * validate.mjs — End-to-end LemmaScript translation validator CLI.
 *
 * Runs the full pipeline on LemmaScript's Lean/Velvet backend:
 *   1. Auto-generates Lean 4 certificates from ../LemmaScript/examples/*.ts
 *   2. Checks all `*_sim` and `*_ts_sound` theorems with Lean 4 (`lake build`)
 *   3. Audits `#print axioms` on every `*_ts_sound` theorem (ensures zero `sorryAx` / custom axioms)
 *   4. Prints a per-function certification summary.
 *
 * Usage:
 *   node tools/validate.mjs
 */

import { spawnSync } from "node:child_process";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..");

const certifiedTheorems = [
  { mod: "Clamp", fn: "clamp", thm: "Generated.Clamp.clamp_ts_sound", kind: "auto-gen" },
  { mod: "ArraySum", fn: "arraySum", thm: "Generated.ArraySum.arraySum_ts_sound", kind: "auto-gen" },
  { mod: "LinearSearch", fn: "linearSearch", thm: "Generated.LinearSearch.linearSearch_ts_sound", kind: "auto-gen" },
  { mod: "MaxElement", fn: "maxElement", thm: "Generated.MaxElement.maxElement_ts_sound", kind: "auto-gen" },
  { mod: "IsSorted", fn: "isSorted", thm: "Generated.IsSorted.isSorted_ts_sound", kind: "auto-gen" },
  { mod: "BinarySearch", fn: "binarySearch", thm: "Generated.BinarySearch.binarySearch_ts_sound", kind: "auto-gen" },
  { mod: "ArrayContains", fn: "arrayContains", thm: "Generated.ArrayContains.arrayContains_ts_sound", kind: "for..of" },
  { mod: "CountOdds", fn: "countOdds", thm: "Generated.CountOdds.countOdds_ts_sound", kind: "for+continue" },
  { mod: "CountKeep", fn: "countKeep", thm: "Generated.CountKeep.countKeep_ts_sound", kind: "loop-ret fix" },
  { mod: "SwitchEmptyArm", fn: "switchEmptyArm", thm: "Generated.SwitchEmptyArm.switchEmptyArm_ts_sound", kind: "switch fix" },
  { mod: "FloorDiv", fn: "floorDiv", thm: "Generated.FloorDiv.floorDiv_ts_sound", kind: "fdiv fix" },
  { mod: "SwitchGuardedBreak", fn: "switchGuardedBreak", thm: "Generated.SwitchGuardedBreak.switchGuardedBreak_ts_sound", kind: "switch break" },
  { mod: "Nullish", fn: "classifyNullish", thm: "Generated.Nullish.classifyNullish_ts_sound", kind: "nullish/pure" },
  { mod: "Nullish", fn: "defaultNullish", thm: "Generated.Nullish.defaultNullish_ts_sound", kind: "nullish ??" },
  { mod: "Nullish", fn: "incrementNullish", thm: "Generated.Nullish.incrementNullish_ts_sound", kind: "narrowing" },
  { mod: "OptionReassign", fn: "reassignInIf", thm: "Generated.OptionReassign.reassignInIf_ts_sound", kind: "PR #408 fix" },
  { mod: "OptionReassign", fn: "reassignAfterEarlyReturn", thm: "Generated.OptionReassign.reassignAfterEarlyReturn_ts_sound", kind: "PR #408 fix" },
  { mod: "Swap", fn: "swap", thm: "Generated.Swap.swap_ts_sound", kind: "heap/alias" },
];

const negativeTheorems = [
  { label: "REAL BUG #1 FOUND: `countKeep` pre-fix stale `_loopRet` (Velvet passed, returns 0 vs JS 2!)", thm: "Generated.CountKeep.countKeep_preFix_not_sim" },
  { label: "REAL BUG #2 FOUND: `switchEmptyArm` pre-fix dropped empty case (Velvet passed, returns 1 vs JS 0!)", thm: "Generated.SwitchEmptyArm.switchEmptyArm_preFix_not_sim" },
  { label: "REAL BUG #3 FOUND: `floorDiv` pre-fix `Int.ediv` (Velvet passed `7/-2 = -3` vs JS `-4`!)", thm: "Generated.FloorDiv.floorDiv_preFix_not_sim" },
  { label: "REAL BUG #4 FOUND (Dafny+Lean): `switchGuardedBreak` pre-fix `break` escapes switch into loop (0 vs JS 2!)", thm: "Generated.SwitchGuardedBreak.switchGuardedBreak_preFix_not_sim" },
  { label: "PR #408 pre-fix stale `someMatch` binder (Velvet proves false `res = 1`)", thm: "Generated.OptionReassign.reassignInIf_prePR408_not_sim" },
  { label: "Live-alias array mutation (Velvet proves pure `swap`)", thm: "Generated.Swap.liveAliasSwap_not_sim" },
];

console.log("1/3 Regenerating certificates from ../LemmaScript/examples/*.ts ...");
const gen = spawnSync("node", [path.join(__dirname, "gen-valid.mjs")], { cwd: repoRoot, stdio: "inherit" });
if (gen.status !== 0) process.exit(gen.status ?? 1);

console.log("\n2/3 Checking all certificates in Lean 4 (lake build) ...");
const build = spawnSync("lake", ["build", "LemmaScriptValidate", "Generated", "tsc-eval"], { cwd: repoRoot, stdio: "inherit" });
if (build.status !== 0) process.exit(build.status ?? 1);

console.log("\n3/3 Auditing kernel axioms (#print axioms) ...");
const allThms = [...certifiedTheorems.map((t) => t.thm), ...negativeTheorems.map((t) => t.thm)];
const leanInput = "import Generated\n" + allThms.map((t) => `#print axioms ${t}`).join("\n") + "\n";
const audit = spawnSync("lake", ["env", "lean", "--stdin"], { cwd: repoRoot, input: leanInput, encoding: "utf8" });
if (audit.status !== 0) {
  console.error(audit.stdout);
  console.error(audit.stderr);
  process.exit(1);
}

const allowedAxioms = new Set(["propext", "Classical.choice", "Quot.sound"]);
const axiomMap = new Map();
for (const mNone of audit.stdout.matchAll(/'([^']+)' does not depend on any axioms/g)) {
  axiomMap.set(mNone[1], []);
}
for (const m of audit.stdout.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)) {
  const axioms = m[2].split(",").map((s) => s.trim()).filter(Boolean);
  axiomMap.set(m[1], axioms);
  const bad = axioms.filter((a) => !allowedAxioms.has(a));
  if (bad.length > 0) {
    throw new Error(`Disallowed axiom(s) in ${m[1]}: ${bad.join(", ")}`);
  }
}

console.log("\n── Certified LemmaScript Functions (lsc removed from TCB) ──────────────────");
for (const t of certifiedTheorems) {
  const ax = axiomMap.get(t.thm);
  if (!ax) throw new Error(`Missing axiom audit output for ${t.thm}`);
  console.log(`  VALIDATED | ${t.fn.padEnd(25)} | ${t.kind.padEnd(13)} | axioms: ${ax.length} (clean)`);
}

console.log("\n── Formal Unsoundness Rejections (Velvet passed, validator proved ¬Sim) ───");
for (const n of negativeTheorems) {
  const ax = axiomMap.get(n.thm);
  if (!ax) throw new Error(`Missing axiom audit output for ${n.thm}`);
  console.log(`  REJECTED  | ${n.label}`);
}

console.log(`\nSummary: ${certifiedTheorems.length} LemmaScript functions certified, ${negativeTheorems.length} unsound lowerings formally refuted, 0 sorry/custom axioms.`);
