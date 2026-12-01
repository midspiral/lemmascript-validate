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
- [ ] **Formal `¬Sim` refutations for Lean soundness bugs:** Extend `TSCore` where needed (e.g., negative/out-of-bounds array indexing returning `undefined` rather than clamping via `Int.toNat`) to add formal `¬ tsFuncSim` modules in `Examples/` for deferred Lean issues BUG-10 (`#426`), BUG-13 (`#429`), BUG-07 (`#423`), and BUG-08 (`#424`).
- [ ] **Broader `TSCore` language coverage:** Extend `TSCore` and `tools/diff-test.mjs` to strings, records, discriminated unions, `Map`/`Set`, and multi-function call graphs (including recursive helper calls).

## 4. Filed Soundness Issues & Remaining Formal Audit Frontiers

See [LOG.md](LOG.md) for full counterexamples and [BUG_HUNT.md](BUG_HUNT.md) for the workflow and PR review checklist.

### Upstream Issues Status (11 Core Fixes Merged via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) `970f735`; 6 Focused PR Tracks Remaining)

#### Merged on `main` ([PR #448](https://github.com/midspiral/LemmaScript/pull/448) `970f735`)
- [x] **BUG-06** ([midspiral/LemmaScript#422](https://github.com/midspiral/LemmaScript/issues/422), Dafny & Lean): `ruleNullishIndex` / `ruleOptChainIndex` on `(T | undefined)[]` arrays.
- [x] **BUG-11** ([midspiral/LemmaScript#427](https://github.com/midspiral/LemmaScript/issues/427), Dafny & Lean): `nat`-typed arithmetic (`0 - x`) bypasses `JSRem` (Euclidean `%`) and Lean `Math.floor` `Int.fdiv`.
- [x] **BUG-12** ([midspiral/LemmaScript#428](https://github.com/midspiral/LemmaScript/issues/428), Lean): JS bitwise XOR `^` silently emits Lean exponentiation `^`.
- [x] **BUG-14** ([midspiral/LemmaScript#430](https://github.com/midspiral/LemmaScript/issues/430), Dafny): `String.prototype.split(sep, limit)` silently drops `limit`, violating `StringSplit` `>= 1` axiom.
- [x] **BUG-16** ([midspiral/LemmaScript#432](https://github.com/midspiral/LemmaScript/issues/432), Lean): `JSString.indexOf` (empty needle) and `JSString.slice` (negative indices via `.toNat`) disagree with JS.
- [x] **BUG-17** ([midspiral/LemmaScript#433](https://github.com/midspiral/LemmaScript/issues/433), Dafny & Lean): `ruleDiscriminantChain` merges consecutive non-terminating discriminant `if`s into mutually exclusive `tagMatch`.
- [x] **BUG-18** ([midspiral/LemmaScript#434](https://github.com/midspiral/LemmaScript/issues/434), Dafny & Lean): Primitive type aliases (`boolean`/`string`) stay `user` and constant-fold truthiness to `true`.
- [x] **BUG-19** ([midspiral/LemmaScript#435](https://github.com/midspiral/LemmaScript/issues/435), Dafny / Lean pure): `x === undefined` on unconstrained generic `T` constant-folds to `false`.
- [x] **BUG-21** ([midspiral/LemmaScript#437](https://github.com/midspiral/LemmaScript/issues/437), Dafny & Lean): Field compound assignment (`b.x %= 3`) synthesizes unknown-typed `var` `"b.x"`, bypassing `JSRem`.
- [x] **BUG-22** ([midspiral/LemmaScript#438](https://github.com/midspiral/LemmaScript/issues/438), Dafny & Lean): `ruleImplOptional` treats bare optional premise `x ==> B` on `boolean`/`number`/`string | undefined` as `x !== undefined`.
- [x] **BUG-24** ([midspiral/LemmaScript#440](https://github.com/midspiral/LemmaScript/issues/440), Dafny & Lean): `Map<K, V | undefined>.get(k)` and `peephole.ts` map-get rules conflate `m.has(k)` with `m.get(k) !== undefined`.

#### Deferred Open Issues (Individual Focused PRs)
- [ ] **BUG-07 / BUG-08 / `#447`** ([midspiral/LemmaScript#423](https://github.com/midspiral/LemmaScript/issues/423), [#424](https://github.com/midspiral/LemmaScript/issues/424), [#447](https://github.com/midspiral/LemmaScript/issues/447), Dafny & Lean): `for..in` on arrays, `Object.values`/`Object.entries` on `Map`, and `for..in`/`Object.entries` on `Record<number, V>` binding integer instead of string keys.
- [ ] **BUG-09** ([midspiral/LemmaScript#425](https://github.com/midspiral/LemmaScript/issues/425), Dafny): Bitwise `<<`, `>>`, `&`, `|` omit JS 32-bit `ToInt32` wraparound and `& 31` shift-count masking.
- [ ] **BUG-10 / BUG-13** ([midspiral/LemmaScript#426](https://github.com/midspiral/LemmaScript/issues/426), [#429](https://github.com/midspiral/LemmaScript/issues/429), Lean): Array `.toNat` negative-index clamping and uncoerced `Nat` subtraction on `.length`/`.size` (reference branch `lean-checked-bounds`).
- [ ] **BUG-15** ([midspiral/LemmaScript#431](https://github.com/midspiral/LemmaScript/issues/431), Dafny & Lean): Mutating collection calls in expression position and optional chaining drop receiver mutation.
- [ ] **BUG-20** ([midspiral/LemmaScript#436](https://github.com/midspiral/LemmaScript/issues/436), Dafny & Lean): Default parameter values and destructuring defaults are silently dropped.
- [ ] **BUG-23** ([midspiral/LemmaScript#439](https://github.com/midspiral/LemmaScript/issues/439), Dafny & Lean): `for..of` disagrees with JS on in-loop collection reassignment and growth.
- [ ] **Secondary findings to triage / file:**
  - `null < 5` / `null <= 0` in `Nullish<T>` and `T | null` relational ops (`transform.ts:905-913,962-985`, reachable in specs & non-strict TS).
  - `for..of` with nested `continue` emits `_x_idx := _x_idx + 1` to immutable `let _x_idx` on Lean (`transform.ts:2513-2514`).
  - `eliminateReturnInLoops` misses `for..of` (`forin`) and nested `while`/`if`/`match` on Lean (`transform.ts:2218`).

### Open Formal Audit Frontiers (Lean Backend & Spec Lowering)
- [ ] **Remaining spec-lowering soundness:** `forall`/`exists` bounds, `old(...)`, and `\result` substitution when `lsc` rewrites `ensures` for `Option`/`Nullish`.
- [ ] **Labeled `break`/`continue` and nested-loop early `return`** (`eliminateReturnInLoops`).
- [ ] **Evaluation order & short-circuiting:** Short-circuiting `&&`/`||`/`??`/`?.` and nested calls inside array indices or record spreads.
