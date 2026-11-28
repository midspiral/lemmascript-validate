# lemmascript-validate: Translation Validation for LemmaScript

Automated translation validation for [LemmaScript](https://github.com/midspiral/LemmaScript)'s Lean 4 ([Velvet 2](https://github.com/verse-lab/velvet)) backend, inspired by Parthasarathy et al. (2024), *"Towards Trustworthy Automated Program Verifiers: Formally Validating Translations into an Intermediate Verification Language"*.

Removes LemmaScript's TypeScript lowering & Velvet code generator (`lsc`) from the trusted computing base by automatically generating Lean 4 forward-simulation proofs linking a deep-embedded TypeScript core AST (`TSCore`) directly to Velvet's verified `<fn>.spec` theorems.

- **[REPORT.md](REPORT.md)** — Methodology, TCB analysis, the real `countKeep` soundness bug discovered & fixed in LemmaScript, and stress-test results.
- **[TUTORIAL.md](TUTORIAL.md)** — Walkthrough of the Lean 4 implementation and generated proofs.

## Architecture

```text
  LemmaScript/examples/<fn>.ts
        │
        ├──(Node.js runtime)◄── differential conformance (tools/diff-test.mjs)
        │
        ├──(tools/gen-valid.mjs: thin TS parser + hint extractor)
        │        │
        │        ▼
        │   TSCore AST + hints ──► Generated/<Fn>Valid.lean
        │                                  ▲
        │  (UNTRUSTED lsc lowering)        │  automated Lean 4 tactic (ts_leaf)
        ▼                                  │  checks forward simulation `<fn>_sim`
  <fn>.def.lean + <fn>.proof.lean ─────────┘
        │
        └──(<fn>.spec + <fn>_sim via Sim.sound_of_triple)──► <fn>_ts_sound
```

## Components

| Path | Description |
|---|---|
| `LemmaScriptValidate/Sim.lean` | Generic 3-outcome forward simulation (`Sim`, `BSim`, `Sim.comp`, `Sim.bprop`, `Sim.cons`, `Sim.whileLoopTotal`, `Sim.forInRange`, `Sim.sound_of_triple`, `combine_nonlocal`). |
| `LemmaScriptValidate/TSCore.lean` | Deep-embedded `TSCore` AST + executable fuel-indexed evaluator `evalStmt` with reference heap (`State := Env × Heap`, `Val.arrRef`), 3-valued `Nullish`, `for..of`, C-style `for` + `continue`, JS `%` (`Int.tmod`), and `Math.floor(a / b)` (`Int.fdiv`). |
| `LemmaScriptValidate/SimRules.lean` | Syntax-directed simulation rules for continuing statements (`tsStmtSim`, including heap-mutating `ts_arrSet_nat` and `ts_dite_cont`), `for..of` (`ts_forOf_range`), C-style `for` + `continue`-inversion (`ts_forLoop_while_total`, `tsForBodySim`), loop bodies (`tsLoopBodySim`), and early-return function bodies (`tsFuncSim`). |
| `LemmaScriptValidate/Tactic.lean` | Automated Lean 4 tactics (`ts_eval`, `ts_rel`, `ts_leaf`) discharging expression, heap-lookup, bounds, and state-relation obligations. |
| `Generated/*Valid.lean` | 11 Lean 4 validation modules covering 14 LemmaScript functions (`clamp`, `arraySum`, `linearSearch`, `maxElement`, `isSorted`, `binarySearch`, `arrayContains`, `countOdds`, `classifyNullish`, `defaultNullish`, `incrementNullish`, `reassignInIf`, `reassignAfterEarlyReturn`, `swap`) plus formal refutations of the pre-PR-#408 stale-binder bug and live-alias mutation. |
| `tools/validate.mjs` | One-command LemmaScript validator CLI: regenerates certificates, runs `lake build`, audits `#print axioms`, and prints a per-function certification table. |
| `tools/gen-valid.mjs` | Parses `../LemmaScript/examples/*.ts` + `.{types,spec,def,proof}.lean` and emits `Generated/*Valid.lean`. |
| `tools/diff-test.mjs` | Differential conformance harness comparing Node.js execution against `tsc-eval` (`TSCore.evalStmt`). |
| `tools/mutation-test.mjs` | Injects 16 unsound translator bugs (including LemmaScript's real pre-PR-#408 regression) and confirms Lean 4 `*_sim` rejects every single one. |

## Usage

```bash
# Run the full LemmaScript validation + axiom audit pipeline
node tools/validate.mjs

# Ground TSCore against Node.js (differential testing)
node tools/diff-test.mjs

# Verify unsound translations are caught (mutation testing)
node tools/mutation-test.mjs
```
