# Roadmap & Future Work (`lemmascript-validate`)

Concrete next steps for **formal, for-all-inputs Lean 4 translation validation** of [LemmaScript](https://github.com/midspiral/LemmaScript) (following Parthasarathy et al., PLDI 2024).

> **Scope note:** Counterexample-driven runtime transfer checking (comparing compiled Dafny models against Node.js executions to catch JS precision, NaN, bitwise, closure, aliasing, and mutation mismatches) is handled by the complementary sibling project [midspiral/lemmascript-crosscheck](https://github.com/midspiral/lemmascript-crosscheck). This roadmap stays focused on formal translation validation, shrinking the TCB, and formal `¬Sim` refutations in Lean 4.

---

## 1. Shrink the Remaining TCB

- [x] **Independent contract translation (`//@ requires` / `//@ ensures`) for `live-gen` modules:** `tools/gen-valid.mjs` now parses `//@ requires`/`//@ ensures` directly from `.ts` (zero `.def.lean` scraping) and proves `P_src → P_velvet` and `Q_velvet → Q_src` inside `*_ts_sound` (mutation-tested with `ensures := True` and `requires := False`). Next: extend to the remaining 9 `live-synced` modules as they become `live-gen`.
- [ ] **Strict TypeScript type-checking in `tools/gen-valid.mjs`:** Upgrade from syntax-only `ts.createSourceFile` to `ts.createProgram` + `ts.getPreEmitDiagnostics` so ill-typed TypeScript is rejected before `TSCore` AST emission.

## 2. Scale Auto-Generation (`live-gen` Coverage)

- [ ] **Promote the 9 `live-synced` frontier functions to `live-gen` (body + contract validation):** Teach `tools/gen-valid.mjs` to emit simulation and contract-refinement proofs automatically for:
  - `for..of` (`arrayContains`)
  - C-style `for` + `continue` + `%` (`countOdds`)
  - Loop early-`return` via `Option T` (`countKeep`)
  - 3-valued `Nullish`, `??`, narrowing, and `Pure.*` mirrors (`classifyNullish`, `defaultNullish`, `incrementNullish`)
  - Narrowed-optional reassignment (`reassignInIf`, `reassignAfterEarlyReturn`)
  - Heap-mutating `arr[i] = v` (`swap`)
  - `switch` with empty arms and guarded `break`
- [ ] **Deterministic `congr_target` tactics:** Replace remaining `grind` calls in `congr_target` proofs with explicit `split`/`by_cases`/`simp`/`omega` so both valid builds and mutation rejections stay fast and never approach heartbeat limits.

## 3. Total Correctness (Termination) & Deeper `TSCore` Semantics

- [ ] **Total correctness (termination validation):** Extend `TSCore.lean` and `Sim.lean` so `*_ts_sound` proves `TSCore` **terminates** (matching Velvet's `velvet.semantics.termination "total"` and validating `//@ decreases` measures), rather than only crash-freedom and postcondition soundness when returning.
- [ ] **Formal `¬Sim` refutations for filed Lean soundness bugs:** Extend `TSCore` where needed (e.g., negative/out-of-bounds array indexing returning `undefined` rather than clamping via `Int.toNat`) to add formal `¬ tsFuncSim` modules in `Examples/` for BUG-10 (`#426`), BUG-06 (`#422`), BUG-07 (`#423`), and BUG-08 (`#424`).
- [ ] **Broader `TSCore` language coverage:** Extend `TSCore` and `tools/diff-test.mjs` to strings, records, discriminated unions, `Map`/`Set`, and multi-function call graphs (including recursive helper calls).

## 4. Filed Soundness Issues & Remaining Formal Audit Frontiers

See [LOG.md](LOG.md) for full counterexamples and [BUG_HUNT.md](BUG_HUNT.md) for the workflow and PR review checklist.

### Filed Upstream Issues (Ready for PRs Once Pending LemmaScript PR Merges)
- [ ] **BUG-06** ([midspiral/LemmaScript#422](https://github.com/midspiral/LemmaScript/issues/422), Dafny & Lean): `ruleNullishIndex` / `ruleOptChainIndex` on `(T | undefined)[]` arrays.
- [ ] **BUG-07** ([midspiral/LemmaScript#423](https://github.com/midspiral/LemmaScript/issues/423), Dafny & Lean): `for..in` on arrays iterates element values instead of string index keys.
- [ ] **BUG-08** ([midspiral/LemmaScript#424](https://github.com/midspiral/LemmaScript/issues/424), Dafny & Lean): `Object.values(map)` / `Object.entries(map)` unwraps to `Map` iteration instead of `[]`.
- [ ] **BUG-09** ([midspiral/LemmaScript#425](https://github.com/midspiral/LemmaScript/issues/425), Dafny): Bitwise `<<`, `>>`, `&`, `|` omit JS 32-bit `ToInt32` wraparound and `& 31` shift-count masking.
- [ ] **BUG-10** ([midspiral/LemmaScript#426](https://github.com/midspiral/LemmaScript/issues/426), Lean): Array indexing and `.with`/`.includes`/`.indexOf` clamp negative `Int` indices to `0` via `Int.toNat`.
- [ ] **Secondary findings to triage / file:**
  - `null < 5` / `null <= 0` in `Nullish<T>` and `T | null` relational ops (`transform.ts:905-913,962-985`, reachable in specs & non-strict TS).
  - `for..of` with nested `continue` emits `_x_idx := _x_idx + 1` to immutable `let _x_idx` on Lean (`transform.ts:2513-2514`).
  - `eliminateReturnInLoops` misses `for..of` (`forin`) and nested `while`/`if`/`match` on Lean (`transform.ts:2218`).

### Open Formal Audit Frontiers (Lean Backend & Spec Lowering)
- [ ] **Spec-lowering soundness:** `forall`/`exists` bounds, `==>` with optional/nullish narrowing in `ensures`/`invariant`, and `\result` substitution when `lsc` rewrites `ensures` for `Option`/`Nullish`.
- [ ] **`continue` inside `switch` inside a loop:** Dual of BUG-04 (`#414`), plus labeled `break`/`continue` and early `return` inside nested loops.
- [ ] **Lean arithmetic & coercion boundaries:** `Nat` subtraction underflow under `//@ type x nat`, `Math.ceil`/`Math.trunc`/negative modulo `%`, and `Int`/`Nat` coercions.
- [ ] **Evaluation order & short-circuiting:** Short-circuiting `&&`/`||`/`??`/`?.` and nested calls inside array indices or record spreads.
