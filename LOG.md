# LemmaScript Soundness Bug Log

Tracks soundness bugs found in `LemmaScript` (`lsc`) during translation validation, their minimal JS-vs-Lean/Dafny counterexamples, formal `¬Sim` refutations in `lemmascript-validate`, and upstream PRs.

## Summary

| ID | Pass / Location | Backend | Bug | Formal `¬Sim` Refutation | Upstream Issue / PR | Status |
|---|---|---|---|---|---|---|
| **BUG-01** | `eliminateReturnInLoops` (`tools/src/transform.ts`) | Lean | Pre-loop snapshot of fallthrough `return` loses loop updates and swallows post-loop statements (`countKeep([keep, keep])`: JS `2`, Lean `0`) | [`CountKeepValid.lean`](Generated/CountKeepValid.lean) (`countKeep_preFix_not_sim`) | [midspiral/LemmaScript#411](https://github.com/midspiral/LemmaScript/pull/411) | **Merged** (`ea8c58a`) |
| **BUG-02** | `matchToIfChains` (`tools/src/transform.ts:2267`) & `lean-emit.ts` | Lean | Empty `case` arm (`armBody.length === 0`) is skipped and falls into non-empty `default:` / final exhaustive arm (`switchEmptyArm("a")`: JS `0`, Lean `1`) | [`SwitchEmptyArmValid.lean`](Generated/SwitchEmptyArmValid.lean) (`switchEmptyArm_preFix_not_sim`) | [midspiral/LemmaScript#412](https://github.com/midspiral/LemmaScript/pull/412) | **Merged** (`80c2051`) |
| **BUG-03** | `Math.floor(a / b)` (`tools/src/transform.ts:1354-1378` & `lean-emit.ts:509`) | Lean | Lowers to Lean `/` (`Int.ediv`, Euclidean) instead of `Int.fdiv` (floor): `Math.floor(7 / -2)` is `-4` in JS vs `-3` in Lean | [`FloorDivValid.lean`](Generated/FloorDivValid.lean) (`floorDiv_preFix_not_sim`) | [midspiral/LemmaScript#413](https://github.com/midspiral/LemmaScript/pull/413) | **Merged** (`2eea33c`) |
| **BUG-04** | `extract.ts:1878-2006` (`switch` guarded `break` elimination) | **Dafny & Lean** | `stripExitBreaks` only stripped top-level `break` in a `switch` clause; a guarded `if (flag) break;` inside a loop survived into `match`/`if` and broke out of the **enclosing `while` loop** (`switchGuardedBreak("a", true)`: JS `2`, Dafny & Velvet both proved `0`!) | [`SwitchGuardedBreakValid.lean`](Generated/SwitchGuardedBreakValid.lean) (`switchGuardedBreak_preFix_not_sim`) + `dafny verify` | [midspiral/LemmaScript#414](https://github.com/midspiral/LemmaScript/pull/414) | **Merged** (`39698e2`) |
| **BUG-05** | `matchToIfChains` (`tools/src/transform.ts:2297`, `ir.ts:98`) | Lean | Inferred union decl from first constructor name (`declWithVariant`) instead of scrutinee's resolved type; when two unions `A` and `B` share a variant `"skip"`, emits `t = A.skip` for `t : B` (flagged in PR #412 review) | N/A (ill-typed Lean) | [midspiral/LemmaScript#416](https://github.com/midspiral/LemmaScript/pull/416) | **Merged** |
| **BUG-06** | `ruleNullishIndex` (`tools/src/narrow.ts:392-398`) | **Dafny & Lean** | `arr[i] ?? fallback` on `(T \| undefined)[]` lowers to `(0 <= i < arr.length) ? arr[i] : fallback` without unwrapping optional elements (`([undefined], 0, 99)`: JS `99`, Dafny & Lean prove `undefined`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#422](https://github.com/midspiral/LemmaScript/issues/422) | **Issue filed** |
| **BUG-07** | `Node.isForInStatement` (`tools/src/extract.ts:1834-1854`) | **Dafny & Lean** | `for (const k in arr)` on an array lowers to `for..of`, iterating element values instead of string index keys (`["foo", "bar"]`: JS `"01"`, Dafny & Lean prove `"foobar"`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#423](https://github.com/midspiral/LemmaScript/issues/423) | **Issue filed** |
| **BUG-08** | `Node.isForOfStatement` (`tools/src/extract.ts:1734-1749`) | **Dafny & Lean** | `Object.values(map)` / `Object.entries(map)` unwraps to bare `Map` iteration; in JS `Object.values(new Map(...))` is `[]` (`Map([["a", 10]])`: JS `0`, Dafny & Lean prove `10`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#424](https://github.com/midspiral/LemmaScript/issues/424) | **Issue filed** |
| **BUG-09** | Bitwise `<<`, `>>`, `&`, `\|` (`tools/src/dafny-emit.ts:627-656`) | Dafny | Lowers to unbounded `int` arithmetic without JS 32-bit `ToInt32` wraparound or `& 31` shift-count masking (`1 << 31`: JS `-2147483648` vs Dafny `2147483648`; `1 << 32`: JS `1` vs Dafny `4294967296`; `8 >> 32`: JS `8` vs Dafny `0`; `2147483648 \| 0`: JS `-2147483648` vs Dafny `2147483648`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#425](https://github.com/midspiral/LemmaScript/issues/425) | **Issue filed** |
| **BUG-10** | Array `.toNat` indexing (`transform.ts:1257,1422`, `lean-emit.ts:281,284`) | Lean | Signed `Int` indices wrapped in `Int.toNat` silently clamp negative indices to `0` (`[10,20,30].with(-1, 99)`: JS `[10,20,99]` vs Velvet `[99,20,30]`; `includes(10, -1)`: JS `false` vs Velvet `true`; `arr[-1]`: JS `undefined` vs Velvet `10`) | Confirmed via `tsc --strict` + Node.js + Velvet `prove_correct` | [midspiral/LemmaScript#426](https://github.com/midspiral/LemmaScript/issues/426) | **Issue filed** |

> **Historical / already-fixed bugs also modeled in `lemmascript-validate`:**
> - **Stale narrowed `someMatch` binder on reassignment** ([midspiral/LemmaScript#408](https://github.com/midspiral/LemmaScript/pull/408), merged upstream before this effort): pre-fix `reassignInIf` formally refuted by `reassignInIf_prePR408_not_sim` and post-fix certified by `reassignInIf_sim` in [`OptionReassignValid.lean`](Generated/OptionReassignValid.lean).
> - **Soundness boundary — aliased array mutation (value-type lowering)**: `liveAliasSwap` formally refuted by `liveAliasSwap_not_sim` in [`SwapValid.lean`](Generated/SwapValid.lean) (known design boundary when two mutable references alias the same heap array).

---

## BUG-01: Stale pre-loop snapshot in `eliminateReturnInLoops`

- **Location:** `LemmaScript/tools/src/transform.ts` (`eliminateReturnInLoops`), observed live on `LemmaScript/examples/forContinue.ts` (`countKeep`) → `examples/forContinue.def.lean`.
- **Backend:** Lean (Velvet).
- **Upstream PR:** [midspiral/LemmaScript#411](https://github.com/midspiral/LemmaScript/pull/411) (`loop-fix` branch).
- **What went wrong:**
  - Velvet rejects `return` inside loops, so `eliminateReturnInLoops` hoisted `let mut _loopRet : Int := count` *before* the loop using the trailing `return count` expression, and emitted `return _loopRet` unconditionally after the loop.
  - Any variable mutated by the loop (such as `count`) was evaluated once *before* the loop; on normal loop exit (`[keep, keep]`), JavaScript returns `2` while the generated Lean method returned `0`.
  - Any statements between the loop and the trailing `return` were also swallowed.
  - Because `0` satisfied the stated weak postcondition `0 ≤ res ≤ items.length`, Velvet's `prove_correct` passed—and even certified the false postcondition `all-keep → res = 0`.
- **Formal refutation & certification:**
  - Refutation: `Generated.CountKeep.countKeep_preFix_not_sim` in [`Generated/CountKeepValid.lean`](Generated/CountKeepValid.lean).
  - Certification of fix: `Generated.CountKeep.countKeep_sim` + `countKeep_ts_sound` in [`Generated/CountKeepValid.lean`](Generated/CountKeepValid.lean).
- **Fix (PR #411):**
  - Hoist `let mut _loopRet : Option T := none` (both `_loopRet` and `_loopRet_val` allocated via `freshName` to avoid shadowing user identifiers, and avoiding `Inhabited T` requirements on generic return types).
  - Rewrite in-loop `return e` to `_loopRet := some e; break`.
  - Guard injected postcondition invariants with `∀ (_hN : (_loopRet.isSome) = true), P[((_loopRet).get (by grind)) / \result]`.
  - After the loop, match on `_loopRet` so early returns yield the saved value while normal exits / ordinary `break`s execute the remaining statements with the live post-loop state.
  - Parenthesize `if` / `let` / `match` arguments in Lean `app` emission (`lean-emit.ts`), freshen emitted proof hypothesis binders (`h_*` and `_hN`) via `freshName`, update `examples/forContinue.def.lean`, and add regression tests in `tools/tests/loop-early-return-lean.test.ts`.

---

## BUG-02: Dropped empty `case` arm in `matchToIfChains`

- **Location:** `LemmaScript/tools/src/transform.ts:2267` (`matchToIfChains`) & `LemmaScript/tools/src/lean-emit.ts:767` (`emitStmt` `"if"`).
- **Backend:** Lean (Velvet).
- **Upstream PR:** [midspiral/LemmaScript#412](https://github.com/midspiral/LemmaScript/pull/412) (`fix-match-empty-arm` branch).
- **What went wrong:**
  - When lowering a statement `match` / `switch` on a user union to an `if`-chain, `matchToIfChains` unconditionally skipped empty arms:
    ```ts
    if (armBody.length === 0) continue; // empty arm (no-op) — let it fall through to `else`
    ```
  - This is only valid when `elseBranch` is empty (`[]`). Whenever there is a non-empty `default:` branch—or an exhaustive `switch` whose last arm is non-empty—skipping `case "a": break;` drops the `if x = .a then pure ()` guard, causing `"a"` to fall into `elseBranch` and execute the `default` / final arm!
  - In addition, `lean-emit.ts` emitted an empty string (invalid Lean syntax) for an `if` statement whose `then` block was empty (`[]`).
- **Minimal counterexample:**
  ```ts
  type Tag = "a" | "b" | "c";
  export function switchEmptyArm(t: Tag): number {
    let x = 0;
    switch (t) {
      case "a": break;        // empty arm — dropped!
      default: x = 1; break;
    }
    return x;
  }
  ```
  - **JavaScript:** `switchEmptyArm("a") === 0`.
  - **Generated Lean (pre-fix):** `case "a"` is dropped, leaving unconditional `x := 1`, so Velvet proves the false postcondition `res = 1` for all `t`.
- **Formal refutation & certification:**
  - Refutation: `Generated.SwitchEmptyArm.switchEmptyArm_preFix_not_sim` in [`Generated/SwitchEmptyArmValid.lean`](Generated/SwitchEmptyArmValid.lean).
  - Certification of fix: `Generated.SwitchEmptyArm.switchEmptyArm_sim` + `switchEmptyArm_ts_sound` in [`Generated/SwitchEmptyArmValid.lean`](Generated/SwitchEmptyArmValid.lean).
- **Fix (`fix-match-empty-arm`):**
  - Only skip an empty arm in `matchToIfChains` when `elseBranch.length === 0`.
  - Emit `pure ()` for empty `if` / `else if` / `else` blocks in `lean-emit.ts`.
  - Add regression tests in `tools/tests/match-empty-arm-lean.test.ts`.

---

## BUG-03: `Math.floor(a / b)` lowers to Euclidean `/` (`Int.ediv`) instead of `Int.fdiv`

- **Location:** `LemmaScript/tools/src/transform.ts:1354-1378` & `LemmaScript/tools/src/lean-emit.ts:509`.
- **Backend:** Lean (Velvet).
- **Upstream PR:** [midspiral/LemmaScript#413](https://github.com/midspiral/LemmaScript/pull/413) (`fix-floor-div` branch).
- **What went wrong:**
  - The comment in `transform.ts` assumed Lean's `Int` `/` operator is floor division (`native Int/Nat / floors on Lean`), and emitted `{ kind: "binop", op: "/", left: l, right: r }`.
  - In Lean 4, `Int.div` (`/`) is **Euclidean division** (`Int.ediv`, where the remainder is always non-negative `0 ≤ r < |b|`), which differs from floor division (`Int.fdiv`) whenever the divisor `b` is negative and `b ∤ a`.
  - Note: Dafny already lowered to `JSFloorDiv(a, b)` (sound across all 4 sign quadrants).
- **Minimal counterexample:**
  - `Math.floor(7 / -2)`: **JavaScript** `-4`, **Lean** `(7 : Int) / (-2) = -3` (Velvet's `prove_correct` certifies the false postcondition `a = 7 ∧ b = -2 → res = -3`).
  - `Math.floor(-7 / -2)`: **JavaScript** `3`, **Lean** `(-7 : Int) / (-2) = 4`.
- **Formal refutation & certification:**
  - Refutation: `Generated.FloorDiv.floorDiv_preFix_not_sim` in [`Generated/FloorDivValid.lean`](Generated/FloorDivValid.lean).
  - Certification of fix: `Generated.FloorDiv.floorDiv_sim` + `floorDiv_ts_sound` in [`Generated/FloorDivValid.lean`](Generated/FloorDivValid.lean).
- **Fix (`fix-floor-div`):**
  - Keep native `/` on Lean only when the divisor is statically non-negative (`Nat` or positive numeric literal, where `Int.ediv = Int.fdiv`, preserving zero churn on existing examples like `binarySearch` and `spec`).
  - For signed/negative divisors, emit `JSFloorDiv` → `Int.fdiv` in `lean-emit.ts` (mirroring `JSRem` → `Int.tmod` and `JSTruncDiv` → `Int.tdiv`).
  - Add regression tests in `tools/tests/floor-div-lean.test.ts`.

---

## BUG-04: Guarded `break` inside `switch` breaks out of enclosing loop (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/extract.ts:1887` (`Node.isSwitchStatement` → `stripExitBreaks`).
- **Backend:** **Both Dafny and Lean.**
- **Upstream PR:** [midspiral/LemmaScript#414](https://github.com/midspiral/LemmaScript/pull/414) (**Merged**; single-pass lowering at `39698e2`).
- **What went wrong:**
  - `extract.ts:1887` stripped switch exit `break`s via `b.filter(st => st.kind !== "break")`, which only removes *top-level* `break` statements in a clause.
  - A nested `break` inside an `if` branch (`if (flag) break;`) was left intact in the `switch` → `match` arm.
  - In Dafny (and Lean), `match` is not a `break` target, so the surviving `break` **escapes to the enclosing `while` / `for` loop**, silently changing control flow!
- **Minimal counterexample (confirmed via BOTH `dafny verify` and Velvet):**
  ```ts
  type Tag = "a" | "b";
  export function switchGuardedBreak(t: Tag, flag: boolean): number {
    //@ verify
    //@ ensures t === "a" && flag ==> \result === 0
    let count = 0;
    let i = 0;
    while (i < 2) {
      //@ invariant 0 <= i && i <= 2
      //@ invariant t === "a" && flag ==> count === 0
      //@ decreases 2 - i
      switch (t) {
        case "a":
          if (flag) break; // JS: exits switch; Dafny/Lean: exits while loop!
          count = count + 10;
          break;
        case "b":
          break;
      }
      count = count + 1;
      i = i + 1;
    }
    return count;
  }
  ```
  - **JavaScript:** `switchGuardedBreak("a", true) === 2`.
  - **Dafny:** `dafny verify` reports `1 verified, 0 errors` on the false postcondition `t == a && flag ==> res == 0`!
  - **Velvet (Lean):** `prove_correct` certifies the same false postcondition.
- **Formal refutation & certification:**
  - Refutation: `Generated.SwitchGuardedBreak.switchGuardedBreak_preFix_not_sim` in [`Generated/SwitchGuardedBreakValid.lean`](Generated/SwitchGuardedBreakValid.lean).
  - Certification of fix: `Generated.SwitchGuardedBreak.switchGuardedBreak_sim` + `switchGuardedBreak_ts_sound` in [`Generated/SwitchGuardedBreakValid.lean`](Generated/SwitchGuardedBreakValid.lean).
- **Fix (`fix-switch-guarded-break`):**
  - Replace `stripExitBreaks` in `extract.ts` with `eliminateSwitchBreaks` (direct structured `if/else` for simple single-branch guards) plus a linear `rewriteWithBreakFlag` fallback (fresh `_switchBroken` flag when a dual-fallthrough `if` has subsequent statements), keeping direct `if/else` lowering on single-branch guards even inside flag-mode clauses so TypeScript narrowing (e.g. `if (v === undefined) break; n = v + 1;`) stays in scope.
  - Add regression tests for both Dafny (`dafny verify` positive + negative + 10-guard linearity + narrowing preservation) and Lean in `tools/tests/switch-guarded-break.test.ts`.

---

## BUG-05: `matchToIfChains` guesses union declaration from first constructor name

- **Location:** `LemmaScript/tools/src/transform.ts:2297` (`matchToIfChains`) & `tools/src/ir.ts:98` (`Stmt` `"match"`).
- **Backend:** Lean (Velvet).
- **Upstream PR:** [midspiral/LemmaScript#416](https://github.com/midspiral/LemmaScript/pull/416) (**Merged**; flagged in [PR #412](https://github.com/midspiral/LemmaScript/pull/412) merge review).
- **What went wrong:**
  - `matchToIfChains` looked up the union declaration via `declWithVariant(_typeDecls, firstCtor)`. When two unions `A` and `B` share a variant name (e.g. `"skip"`), a `switch` on `t : B` could emit `if t = A.skip`; similarly, a user union `type Mode = "some" | "none"` hijacked unrelated `Option` matches (`if (x !== undefined)`).
- **Fix (`fix-match-union-type`):**
  - Record `unionType?: string` on statement `match` nodes in `ir.ts`, populated from the scrutinee's resolved union type in `emitMatchStmt` and `emitSwitchStmt`, and require `s.unionType` (removing the `declWithVariant` fallback) in `matchToIfChains`.
  - Add regression tests for shared string unions, shared discriminated unions, and `Mode = "some" | "none"` alongside optional parameters in `tools/tests/match-union-type-lean.test.ts`.

---

## BUG-06: `ruleNullishIndex` skips unwrapping when array element type is optional/nullish (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/narrow.ts:392-398` (`ruleNullishIndex`) & `406-414` (`ruleOptChainIndex`).
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue:** [midspiral/LemmaScript#422](https://github.com/midspiral/LemmaScript/issues/422).
- **What went wrong:**
  - `ruleNullishIndex` fires before `ruleNullish` whenever the LHS of `??` is an array index (`arr[i] ?? fallback`), rewriting it unconditionally to `(0 <= i && i < arr.length) ? arr[i] : fallback` without checking if `arr[i]` is already `optional`/`nullish`.
  - On `arr: (number | undefined)[] = [undefined]`, `i = 0`, `fallback: number | undefined = 99`, **JavaScript returns `99`** while **Dafny (`dafny verify` passed) and Lean prove `res === undefined` (`Option.None`)**.
  - Similarly, `ruleOptChainIndex` fails to unwrap `Option<T>` on `(T | undefined)[]` for `arr[i]?.x`.

---

## BUG-07: `for..in` on arrays iterates element values instead of string index keys (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/extract.ts:1834-1854` (`Node.isForInStatement`), `resolve.ts:2562-2567`, `transform.ts:2507`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue:** [midspiral/LemmaScript#423](https://github.com/midspiral/LemmaScript/issues/423).
- **What went wrong:**
  - `extract.ts` lowers `for (const k in x)` identically to `for (const k of x)` (`kind: "forof"`).
  - For `arr: string[] = ["foo", "bar"]`, **JavaScript iterates index keys `"0"`, `"1"`** (returning `"01"`), while **Dafny (`dafny verify` passed) and Lean iterate element values** and prove `res === "foobar"`.

---

## BUG-08: `Object.values(map)` and `Object.entries(map)` unwrap to `Map` iteration (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/extract.ts:1734-1749` (`Node.isForOfStatement`).
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue:** [midspiral/LemmaScript#424](https://github.com/midspiral/LemmaScript/issues/424).
- **What went wrong:**
  - `extract.ts` syntactically unwraps `Object.values(expr)` and `Object.entries(expr)` to bare `expr` before type checking.
  - For a JavaScript `Map<K, V>`, `Object.values(new Map([["a", 10]]))` returns `[]` (entries are not own enumerable properties), so **JavaScript sums to `0`** while **Dafny (`dafny verify` passed) and Lean iterate the map and prove `res === 10`**.

---

## BUG-09: Dafny bitwise `<<`, `>>`, `&`, `|` omit JS 32-bit `ToInt32` wraparound and shift-count masking (**Dafny**)

- **Location:** `LemmaScript/tools/src/dafny-emit.ts:627-656` & `1124-1146` (`Pow2`, `BitAnd`, `BitOr`).
- **Backend:** Dafny.
- **Upstream Issue:** [midspiral/LemmaScript#425](https://github.com/midspiral/LemmaScript/issues/425).
- **What went wrong:**
  - `x << n` lowers to `x * 2^n`, `x >> n` to `x / 2^n`, and `x | y` / `x & y` to unbounded `BitOr`/`BitAnd`, ignoring both ECMAScript's 32-bit signed `ToInt32` reduction and `& 31` shift-count masking.
  - Confirmed via Node.js vs `dafny verify` (`0 errors`):
    - `1 << 31`: JS `-2147483648` vs Dafny `2147483648`
    - `1 << 32`: JS `1` vs Dafny `4294967296`
    - `8 >> 32`: JS `8` vs Dafny `0`
    - `2147483648 | 0`: JS `-2147483648` vs Dafny `2147483648`

---

## BUG-10: Lean array indexing and `.with`/`.includes`/`.indexOf` clamp negative `Int` indices to `0` via `Int.toNat` (**Lean**)

- **Location:** `LemmaScript/tools/src/transform.ts:1257,1419-1423`, `builtins.ts:67-70,115-116`, `extract.ts:1400`, `lean-emit.ts:281,284`.
- **Backend:** Lean (Velvet).
- **Upstream Issue:** [midspiral/LemmaScript#426](https://github.com/midspiral/LemmaScript/issues/426).
- **What went wrong:**
  - Signed `Int` index arguments on Lean are wrapped in `.toNat`, where `(-1 : Int).toNat = 0`, silently erasing negative signs before bounds checks or JS relative-index normalization.
  - Confirmed via Node.js vs Velvet `prove_correct` (all 3 false postconditions proved):
    - `[10, 20, 30].with(-1, 99)`: JS `[10, 20, 99]` vs Velvet `[99, 20, 30]`
    - `[10, 20, 30].includes(10, -1)`: JS `false` vs Velvet `true`
    - `[10, 20][-1]` (and `arr[-1] = 99`): JS `undefined` (leaves `arr[0] === 10`) vs Velvet `10` (overwrites `arr[0] = 99`) with zero bounds error.
