# Roadmap & Future Work (`lemmascript-validate`)

Concrete next steps for shrinking the TCB, scaling automated certificate generation, and continuing soundness bug-hunting in [LemmaScript](https://github.com/midspiral/LemmaScript) (both Lean/Velvet and Dafny backends).

---

## 1. Shrink the Remaining TCB

- [x] **Independent contract translation (`//@ requires` / `//@ ensures`) for `live-gen` modules:** `tools/gen-valid.mjs` now parses `//@ requires`/`//@ ensures` directly from `.ts` (zero `.def.lean` scraping) and proves `P_src → P_velvet` and `Q_velvet → Q_src` inside `*_ts_sound` (mutation-tested with `ensures := True` and `requires := False`). Next: extend to the remaining `live-synced` modules as they become `live-gen`.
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

## 3. Filed Soundness Issues & Next Bug-Hunting Frontiers in LemmaScript

See [LOG.md](LOG.md) for full counterexamples and [BUG_HUNT.md](BUG_HUNT.md) for the workflow and PR review checklist.

### Filed Upstream Issues (Ready for PRs + Formal `¬Sim` Modules)
- [ ] **BUG-06** ([midspiral/LemmaScript#422](https://github.com/midspiral/LemmaScript/issues/422), Dafny & Lean): `ruleNullishIndex` / `ruleOptChainIndex` on `(T | undefined)[]` arrays.
- [ ] **BUG-07** ([midspiral/LemmaScript#423](https://github.com/midspiral/LemmaScript/issues/423), Dafny & Lean): `for..in` on arrays iterates element values instead of string index keys.
- [ ] **BUG-08** ([midspiral/LemmaScript#424](https://github.com/midspiral/LemmaScript/issues/424), Dafny & Lean): `Object.values(map)` / `Object.entries(map)` unwraps to `Map` iteration instead of `[]`.
- [ ] **BUG-09** ([midspiral/LemmaScript#425](https://github.com/midspiral/LemmaScript/issues/425), Dafny): Bitwise `<<`, `>>`, `&`, `|` omit JS 32-bit `ToInt32` wraparound and `& 31` shift-count masking.
- [ ] **BUG-10** ([midspiral/LemmaScript#426](https://github.com/midspiral/LemmaScript/issues/426), Lean): Array indexing and `.with`/`.includes`/`.indexOf` clamp negative `Int` indices to `0` via `Int.toNat`.
- [ ] **Secondary findings to triage / file:**
  - `null < 5` / `null <= 0` in `Nullish<T>` and `T | null` relational ops (`transform.ts:905-913,962-985`, reachable in specs & non-strict TS).
  - `for..of` with nested `continue` emits `_x_idx := _x_idx + 1` to immutable `let _x_idx` on Lean (`transform.ts:2513-2514`).
  - `eliminateReturnInLoops` misses `for..of` (`forin`) and nested `while`/`if`/`match` on Lean (`transform.ts:2218`).

### Open Frontiers to Audit Next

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
