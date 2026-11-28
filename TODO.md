# Roadmap & Future Work (`lemmascript-validate`)

Concrete next steps for shrinking the TCB, scaling automated certificate generation, and continuing soundness bug-hunting in [LemmaScript](https://github.com/midspiral/LemmaScript) (both Lean/Velvet and Dafny backends).

---

## 1. Shrink the Remaining TCB

- [ ] **Independent contract translation (`//@ requires` / `//@ ensures`):** Parse annotations directly from `.ts` into `TSCore` predicates and prove `pre_ts → pre_velvet` and `post_velvet → post_ts`, removing `lsc`'s spec lowering from the TCB (currently weakening an `ensures` clause to `True` in `.def.lean` is not caught by body simulation alone).
- [ ] **Strict TypeScript type-checking in `tools/gen-valid.mjs`:** Upgrade from syntax-only `ts.createSourceFile` to `ts.createProgram` + `ts.getPreEmitDiagnostics` so malformed TypeScript is rejected before `TSCore` AST emission.

## 2. Scale Auto-Generation (`live-gen` Coverage)

- [ ] **Auto-generate the 9 `live-synced` frontier functions:** Teach `tools/gen-valid.mjs` to emit simulation proofs automatically for:
  - `for..of` (`arrayContains`)
  - C-style `for` + `continue` + `%` (`countOdds`)
  - Loop early-`return` via `Option T` (`countKeep`)
  - 3-valued `Nullish`, `??`, narrowing, and `Pure.*` mirrors (`classifyNullish`, `defaultNullish`, `incrementNullish`)
  - Narrowed-optional reassignment (`reassignInIf`, `reassignAfterEarlyReturn`)
  - Heap-mutating `arr[i] = v` (`swap`)
  - `switch` with empty arms and guarded `break`
- [ ] **Deterministic `congr_target` tactics:** Replace remaining `grind` calls in `congr_target` proofs with explicit `split`/`by_cases`/`simp`/`omega` so both valid builds and mutation rejections stay fast and never approach heartbeat limits.

## 3. Next Bug-Hunting Frontiers in LemmaScript (Lean & Dafny)

See [BUG_HUNT.md](BUG_HUNT.md) for the workflow and PR review checklist.

- [ ] **`continue` inside `switch` inside a loop:** Dual of BUG-04 (`#414`), plus labeled `break`/`continue` and early `return` inside nested loops.
- [ ] **Reference aliasing & mutable data structures:** Passing aliased arrays/records/`Map`s into helpers or mutating through two aliases (turning the `liveAliasSwap` boundary into a systematic alias-soundness audit of `lsc`).
- [ ] **Spec-lowering soundness:** `forall`/`exists` bounds, `==>` with optional/nullish narrowing in `ensures`/`invariant`, and `\result` substitution when `lsc` rewrites `ensures` for `Option`/`Nullish`.
- [ ] **Arithmetic & coercion boundaries:** `Nat` subtraction underflow under `//@ type x nat`, `Math.ceil`/`Math.trunc`/bitwise shifts (`>>`, `>>>`, `<<`), and negative/zero edge cases.
- [ ] **Evaluation order & side effects:** Short-circuiting `&&`/`||`/`??`/`?.` and nested calls inside array indices or record spreads.

## 4. Automated Cross-Backend Bug Hunter (JS vs. Dafny vs. Lean)

- [ ] **Property-based differential soundness fuzzer:** Generate short LemmaScript programs (nested `switch`/`while`/`if`/`Option`/`Nullish`/arithmetic), run them in Node.js for ground-truth outputs, synthesize negated postconditions (`\result !== jsOutput`), and flag any program where either `dafny verify` or Velvet `prove_correct` succeeds on the false postcondition.

## 5. Deeper `TSCore` Semantics & Termination

- [ ] **Language coverage:** Extend `TSCore` and `tools/diff-test.mjs` to strings, records, discriminated unions, `Map`/`Set`, and multi-function call graphs (including recursive helper calls).
- [ ] **Total correctness (termination):** Validate `//@ decreases` termination measures so `TSCore` is also proved to terminate, not only to be crash-free and postcondition-sound when it returns.
