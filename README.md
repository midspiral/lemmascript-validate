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
| `LemmaScriptValidate/Sim.lean` | Generic 3-outcome forward simulation (`Sim`, `BSim`, `Sim.comp`, `Sim.bprop`, `Sim.cons`, `Sim.whileLoopTotal`, `Sim.sound_of_triple`, `combine_nonlocal`). |
| `LemmaScriptValidate/TSCore.lean` | Deep-embedded `TSCore` AST + executable fuel-indexed evaluator `evalStmt` (explicit `fail` on out-of-bounds array indexing & division by zero; `Int.fdiv` for `Math.floor`). |
| `LemmaScriptValidate/SimRules.lean` | Syntax-directed simulation rules for continuing statements (`tsStmtSim`), loop bodies with `break`/`yield` (`tsLoopBodySim`), function tails (`tsFuncSim`), and computable jump-freedom checkers (`hasNoJump`, `hasNoRet`). |
| `LemmaScriptValidate/Tactic.lean` | Automated Lean 4 tactics (`ts_eval`, `ts_rel`, `ts_leaf`) discharging expression, bounds, and state-relation obligations. |
| `tools/gen-valid.mjs` | Parses `../LemmaScript/examples/*.ts` + `.{types,spec,def,proof}.lean` and emits `Generated/*Valid.lean`. |
| `tools/diff-test.mjs` | Differential conformance harness comparing Node.js execution against `tsc-eval` (`TSCore.evalStmt`). |
| `tools/mutation-test.mjs` | Injects unsound translator bugs into `Generated/*Valid.lean` and confirms Lean 4 rejects every mutation. |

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
