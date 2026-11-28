# lemmascript-validate

Automated translation validation for [LemmaScript](../LemmaScript)'s Lean 4 ([Velvet 2](../velvet)) backend, inspired by Parthasarathy et al. (2024), *"Towards Trustworthy Automated Program Verifiers: Formally Validating Translations into an Intermediate Verification Language"*.

Removes LemmaScript's TypeScript lowering & Velvet code generator (`lsc`) from the trusted computing base by automatically generating Lean 4 forward-simulation proofs linking a deep-embedded TypeScript core AST (`TSCore`) directly to Velvet's verified `<fn>.spec` theorems.

For a full walkthrough of the methodology, Lean 4 implementation, and generated proofs, see **[TUTORIAL.md](TUTORIAL.md)**.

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
| `Generated/*Valid.lean` | 9 Lean 4 validation modules covering 11 LemmaScript functions (`clamp`, `linearSearch`, `maxElement`, `isSorted`, `binarySearch`, `arrayContains`, `countOdds`, `classifyNullish`, `defaultNullish`, `incrementNullish`, `swap`) plus the formal negative theorem `liveAliasSwap_not_sim`. |
| `tools/gen-valid.mjs` | Parses `../LemmaScript/examples/*.ts` + `.{types,spec,def,proof}.lean` and emits `Generated/*Valid.lean`. |
| `tools/diff-test.mjs` | Differential conformance harness comparing Node.js execution against `tsc-eval` (`TSCore.evalStmt`) — 470/470 cases passing. |
| `tools/mutation-test.mjs` | Injects 14 synthetic unsound translator bugs across all 9 modules and confirms Lean 4 `*_sim` rejects 14/14 (including 2 where Velvet's `prove_correct` still passes!). |

## Usage

```bash
# 1. Regenerate validation certificates from ../LemmaScript/examples/*.ts
node tools/gen-valid.mjs

# 2. Check all generated proofs in Lean 4 + build tsc-eval
lake build LemmaScriptValidate Generated tsc-eval

# 3. Ground TSCore against Node.js (differential testing)
node tools/diff-test.mjs

# 4. Verify translator bugs are caught (mutation testing)
node tools/mutation-test.mjs
```
