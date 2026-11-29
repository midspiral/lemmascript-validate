#!/usr/bin/env node
/**
 * validate.mjs — End-to-end LemmaScript translation validator CLI.
 *
 * Runs the full pipeline on LemmaScript's Lean/Velvet backend:
 *   1. Auto-generates 6 Lean 4 certificates live from $LEMMASCRIPT_DIR/examples/*.ts
 *   2. Verifies the 9 hand-authored upstream-backed certificates' embedded Velvet
 *      definitions (methods, pure mirrors, and types) match $LEMMASCRIPT_DIR/examples/*
 *      verbatim — failing loudly on any upstream drift!
 *   3. Checks all 15 modules (18 certified functions + 6 refutations) with Lean 4 (`lake build`)
 *   4. Audits `#print axioms` on every theorem (ensures zero `sorryAx` / custom axioms)
 *   5. Prints a per-function table clearly distinguishing `live-gen`, `live-synced`, and
 *      standalone `snapshot` (PR-regression) certificates.
 *
 * Usage:
 *   node tools/validate.mjs
 *   LEMMASCRIPT_DIR=/path/to/LemmaScript node tools/validate.mjs
 */

import { spawnSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, "..");
const lsDir = process.env.LEMMASCRIPT_DIR
  ? path.resolve(process.env.LEMMASCRIPT_DIR)
  : path.resolve(repoRoot, "..", "LemmaScript");
const lsExamplesDir = path.join(lsDir, "examples");

const certifiedTheorems = [
  // ── 6 functions regenerated live from $LEMMASCRIPT_DIR/examples/*.{ts,def.lean,proof.lean} ──
  { mod: "Clamp", fn: "clamp", thm: "Generated.Clamp.clamp_ts_sound", source: "live-gen", kind: "core" },
  { mod: "ArraySum", fn: "arraySum", thm: "Generated.ArraySum.arraySum_ts_sound", source: "live-gen", kind: "core" },
  { mod: "LinearSearch", fn: "linearSearch", thm: "Generated.LinearSearch.linearSearch_ts_sound", source: "live-gen", kind: "core" },
  { mod: "MaxElement", fn: "maxElement", thm: "Generated.MaxElement.maxElement_ts_sound", source: "live-gen", kind: "core" },
  { mod: "IsSorted", fn: "isSorted", thm: "Generated.IsSorted.isSorted_ts_sound", source: "live-gen", kind: "core" },
  { mod: "BinarySearch", fn: "binarySearch", thm: "Generated.BinarySearch.binarySearch_ts_sound", source: "live-gen", kind: "core" },
  // ── 9 hand-authored certificates verified verbatim against $LEMMASCRIPT_DIR/examples/* ──
  { mod: "ArrayContains", fn: "arrayContains", thm: "Generated.ArrayContains.arrayContains_ts_sound", source: "live-synced", kind: "for..of" },
  { mod: "CountOdds", fn: "countOdds", thm: "Generated.CountOdds.countOdds_ts_sound", source: "live-synced", kind: "for+continue" },
  { mod: "CountKeep", fn: "countKeep", thm: "Generated.CountKeep.countKeep_ts_sound", source: "live-synced", kind: "PR #411 fix" },
  { mod: "Nullish", fn: "classifyNullish", thm: "Generated.Nullish.classifyNullish_ts_sound", source: "live-synced", kind: "nullish/pure" },
  { mod: "Nullish", fn: "defaultNullish", thm: "Generated.Nullish.defaultNullish_ts_sound", source: "live-synced", kind: "nullish ??" },
  { mod: "Nullish", fn: "incrementNullish", thm: "Generated.Nullish.incrementNullish_ts_sound", source: "live-synced", kind: "narrowing" },
  { mod: "OptionReassign", fn: "reassignInIf", thm: "Generated.OptionReassign.reassignInIf_ts_sound", source: "live-synced", kind: "PR #408 fix" },
  { mod: "OptionReassign", fn: "reassignAfterEarlyReturn", thm: "Generated.OptionReassign.reassignAfterEarlyReturn_ts_sound", source: "live-synced", kind: "PR #408 fix" },
  { mod: "Swap", fn: "swap", thm: "Generated.Swap.swap_ts_sound", source: "live-synced", kind: "heap/alias" },
  // ── 3 standalone minimal PR-regression snapshots (no file in LemmaScript/examples/) ──
  { mod: "SwitchEmptyArm", fn: "switchEmptyArm", thm: "Generated.SwitchEmptyArm.switchEmptyArm_ts_sound", source: "snapshot", kind: "PR #412" },
  { mod: "FloorDiv", fn: "floorDiv", thm: "Generated.FloorDiv.floorDiv_ts_sound", source: "snapshot", kind: "PR #413" },
  { mod: "SwitchGuardedBreak", fn: "switchGuardedBreak", thm: "Generated.SwitchGuardedBreak.switchGuardedBreak_ts_sound", source: "snapshot", kind: "PR #414" },
];

/** Exact upstream declarations embedded in Section 1 of each `live-synced` certificate. */
const upstreamArtifactChecks = [
  { validFile: "Generated/ArrayContainsValid.lean", upstreamFile: "arrayContains.def.lean", decls: [["method", "arrayContains"]] },
  { validFile: "Generated/CountOddsValid.lean", upstreamFile: "forContinue.def.lean", decls: [["method", "countOdds"]] },
  { validFile: "Generated/CountKeepValid.lean", upstreamFile: "forContinue.def.lean", decls: [["method", "countKeep"]] },
  { validFile: "Generated/CountKeepValid.lean", upstreamFile: "forContinue.types.lean", decls: [["inductive", "Kind"], ["structure", "Item"]] },
  {
    validFile: "Generated/NullishValid.lean",
    upstreamFile: "nullish.def.lean",
    decls: [["method", "classifyNullish"], ["method", "defaultNullish"], ["method", "incrementNullish"]],
  },
  {
    validFile: "Generated/NullishValid.lean",
    upstreamFile: "nullish.types.lean",
    decls: [["def", "classifyNullish"], ["def", "defaultNullish"]],
  },
  {
    validFile: "Generated/OptionReassignValid.lean",
    upstreamFile: "optionReassign.def.lean",
    decls: [["method", "reassignInIf"], ["method", "reassignAfterEarlyReturn"]],
  },
  { validFile: "Generated/SwapValid.lean", upstreamFile: "swap.def.lean", decls: [["method", "swap"]] },
];

function extractSection1(src, fileLabel) {
  const idx1 = src.indexOf("/-! ## 1.");
  const idx2 = src.indexOf("/-! ## 2.");
  if (idx1 < 0 || idx2 <= idx1) {
    throw new Error(`Missing Section 1/2 markers in ${fileLabel}`);
  }
  return src.slice(idx1, idx2);
}

function extractDecl(src, kw, name) {
  const re = new RegExp(
    `^${kw}\\s+${name}\\b[\\s\\S]*?(?=\\n(?:method |prove_correct |set_option |/-!|end |namespace |def |inductive |structure |theorem )|(?![\\s\\S]))`,
    "m"
  );
  const m = src.match(re);
  return m ? m[0].trim() : null;
}

function verifyUpstreamArtifacts() {
  let checked = 0;
  for (const entry of upstreamArtifactChecks) {
    const valPath = path.join(repoRoot, entry.validFile);
    const upPath = path.join(lsExamplesDir, entry.upstreamFile);
    if (!existsSync(upPath)) {
      throw new Error(`Missing upstream LemmaScript artifact: ${upPath}`);
    }
    const sec1 = extractSection1(readFileSync(valPath, "utf8"), entry.validFile);
    const upSrc = readFileSync(upPath, "utf8");
    for (const [kw, name] of entry.decls) {
      const embedded = extractDecl(sec1, kw, name);
      const upstream = extractDecl(upSrc, kw, name);
      if (!embedded) {
        throw new Error(`Could not find \`${kw} ${name}\` in Section 1 of ${entry.validFile}`);
      }
      if (!upstream) {
        throw new Error(`Could not find \`${kw} ${name}\` in upstream ${upPath}`);
      }
      if (kw === "method" && (!embedded.includes("\n  do\n") || !upstream.includes("\n  do\n"))) {
        throw new Error(`Extracted \`method ${name}\` appears truncated (missing body)`);
      }
      if (embedded !== upstream) {
        throw new Error(
          `Upstream artifact mismatch for \`${kw} ${name}\`!\n` +
          `  Certificate: ${entry.validFile}\n` +
          `  Upstream:    ${upPath}\n` +
          `  Embedded definition in Section 1 has drifted from the selected LemmaScript revision.`
        );
      }
      checked++;
    }
  }
  return checked;
}

const negativeTheorems = [
  { label: "REAL BUG #1 FOUND: `countKeep` pre-fix stale `_loopRet` (Velvet passed, returns 0 vs JS 2!)", thm: "Generated.CountKeep.countKeep_preFix_not_sim" },
  { label: "REAL BUG #2 FOUND: `switchEmptyArm` pre-fix dropped empty case (Velvet passed, returns 1 vs JS 0!)", thm: "Generated.SwitchEmptyArm.switchEmptyArm_preFix_not_sim" },
  { label: "REAL BUG #3 FOUND: `floorDiv` pre-fix `Int.ediv` (Velvet passed `7/-2 = -3` vs JS `-4`!)", thm: "Generated.FloorDiv.floorDiv_preFix_not_sim" },
  { label: "REAL BUG #4 FOUND (Dafny+Lean): `switchGuardedBreak` pre-fix `break` escapes switch into loop (0 vs JS 2!)", thm: "Generated.SwitchGuardedBreak.switchGuardedBreak_preFix_not_sim" },
  { label: "PR #408 pre-fix stale `someMatch` binder (Velvet proves false `res = 1`)", thm: "Generated.OptionReassign.reassignInIf_prePR408_not_sim" },
  { label: "Live-alias array mutation (Velvet proves pure `swap`)", thm: "Generated.Swap.liveAliasSwap_not_sim" },
];

console.log(`1/4 Regenerating live-gen certificates from ${lsExamplesDir}/*.ts ...`);
const gen = spawnSync("node", [path.join(__dirname, "gen-valid.mjs")], { cwd: repoRoot, stdio: "inherit" });
if (gen.status !== 0) process.exit(gen.status ?? 1);

console.log(`\n2/4 Verifying live-synced certificates match ${lsExamplesDir}/*.{def,types}.lean verbatim ...`);
const verifiedDecls = verifyUpstreamArtifacts();
console.log(`Verified ${verifiedDecls} upstream declarations across 9 live-synced functions (0 drift).`);

console.log("\n3/4 Checking all certificates in Lean 4 (lake build) ...");
const build = spawnSync("lake", ["build", "LemmaScriptValidate", "Generated", "tsc-eval"], { cwd: repoRoot, stdio: "inherit" });
if (build.status !== 0) process.exit(build.status ?? 1);

console.log("\n4/4 Auditing kernel axioms (#print axioms) ...");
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

console.log("\n── Certified LemmaScript Functions (live-gen: body + contracts validated; others: body validated) ──");
for (const t of certifiedTheorems) {
  const ax = axiomMap.get(t.thm);
  if (!ax) throw new Error(`Missing axiom audit output for ${t.thm}`);
  console.log(`  VALIDATED | ${t.fn.padEnd(25)} | ${t.source.padEnd(11)} | ${t.kind.padEnd(12)} | axioms: ${ax.length} (clean)`);
}

console.log("\n── Formal Unsoundness Rejections (Velvet passed, validator proved ¬Sim) ─────────────────");
for (const n of negativeTheorems) {
  const ax = axiomMap.get(n.thm);
  if (!ax) throw new Error(`Missing axiom audit output for ${n.thm}`);
  console.log(`  REJECTED  | ${n.label}`);
}

const liveGenCount = certifiedTheorems.filter((t) => t.source === "live-gen").length;
const liveSyncedCount = certifiedTheorems.filter((t) => t.source === "live-synced").length;
const snapshotCount = certifiedTheorems.filter((t) => t.source === "snapshot").length;
console.log(
  `\nSummary: ${certifiedTheorems.length} certified (${liveGenCount} live-gen + ${liveSyncedCount} live-synced against upstream LemmaScript + ${snapshotCount} standalone PR-regression snapshots), ${negativeTheorems.length} unsound lowerings formally refuted, 0 sorry/custom axioms.`
);
