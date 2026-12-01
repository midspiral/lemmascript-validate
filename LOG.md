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
| **BUG-06** | `ruleNullishIndex` (`tools/src/narrow.ts:392-398`) | **Dafny & Lean** | `arr[i] ?? fallback` on `(T \| undefined)[]` lowers to `(0 <= i < arr.length) ? arr[i] : fallback` without unwrapping optional elements (`([undefined], 0, 99)`: JS `99`, Dafny & Lean prove `undefined`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#422](https://github.com/midspiral/LemmaScript/issues/422) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-07** | `Node.isForInStatement` (`tools/src/extract.ts:1834-1854`) | **Dafny & Lean** | `for (const k in arr)` on an array lowers to `for..of`, iterating element values instead of string index keys (`["foo", "bar"]`: JS `"01"`, Dafny & Lean prove `"foobar"`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#423](https://github.com/midspiral/LemmaScript/issues/423) (see also [#447](https://github.com/midspiral/LemmaScript/issues/447)) | **Open (deferred)** |
| **BUG-08** | `Node.isForOfStatement` (`tools/src/extract.ts:1734-1749`) | **Dafny & Lean** | `Object.values(map)` / `Object.entries(map)` unwraps to bare `Map` iteration; in JS `Object.values(new Map(...))` is `[]` (`Map([["a", 10]])`: JS `0`, Dafny & Lean prove `10`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#424](https://github.com/midspiral/LemmaScript/issues/424) (see also [#447](https://github.com/midspiral/LemmaScript/issues/447)) | **Open (deferred)** |
| **BUG-09** | Bitwise `<<`, `>>`, `&`, `\|` (`tools/src/dafny-emit.ts:627-656`) | Dafny | Lowers to unbounded `int` arithmetic without JS 32-bit `ToInt32` wraparound or `& 31` shift-count masking (`1 << 31`: JS `-2147483648` vs Dafny `2147483648`; `1 << 32`: JS `1` vs Dafny `4294967296`; `8 >> 32`: JS `8` vs Dafny `0`; `2147483648 \| 0`: JS `-2147483648` vs Dafny `2147483648`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#425](https://github.com/midspiral/LemmaScript/issues/425) | **Open (deferred)** |
| **BUG-10** | Array `.toNat` indexing (`transform.ts:1257,1422`, `lean-emit.ts:281,284`) | Lean | Signed `Int` indices wrapped in `Int.toNat` silently clamp negative indices to `0` (`[10,20,30].with(-1, 99)`: JS `[10,20,99]` vs Velvet `[99,20,30]`; `includes(10, -1)`: JS `false` vs Velvet `true`; `arr[-1]`: JS `undefined` vs Velvet `10`) | Confirmed via `tsc --strict` + Node.js + Velvet `prove_correct` | [midspiral/LemmaScript#426](https://github.com/midspiral/LemmaScript/issues/426) | **Open (deferred)** |
| **BUG-11** | Arithmetic `nat` typing (`resolve.ts:1442-1444`, `transform.ts:1143,1372`) | **Dafny & Lean** | `0 - x` / `arr.length - n` stays `nat`, bypassing `JSRem` (`(0 - 1) % 3`: JS `-1`, Dafny & Velvet prove `2`) and bypassing Lean's `Int.fdiv` fix (`Math.floor(7 / (0 - 2))`: JS `-4`, Velvet proves `-3`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#427](https://github.com/midspiral/LemmaScript/issues/427) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-12** | Bitwise XOR `^` (`extract.ts:530`, `lean-emit.ts:474`) | Lean | JS bitwise XOR `^` passes through verbatim as Lean exponentiation `^` (`HPow`): `2 ^ 3` is `1` in JS vs `8` proved in Velvet | Confirmed via `tsc --strict` + Node.js + Velvet `prove_correct` | [midspiral/LemmaScript#428](https://github.com/midspiral/LemmaScript/issues/428) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-13** | Uncoerced `Nat` subtraction (`resolve.ts:1163,1442`, `lean-emit.ts:474`) | Lean | `arr.length - 1 < 0` elaborates as truncating `Nat.sub`, saturating at `0` (`isEmptyViaSub([])`: JS `true`, Velvet proves `false` for all arrays) | Confirmed via `tsc --strict` + Node.js + Velvet `prove_correct` | [midspiral/LemmaScript#429](https://github.com/midspiral/LemmaScript/issues/429) | **Open (deferred)** |
| **BUG-14** | `String.prototype.split(sep, limit)` (`dafny-emit.ts:496,1444`) | Dafny | Drops 2nd `limit` arg while `StringSplit` axiom asserts `\|result\| >= 1` (`"a,b".split(",", 0).length`: JS `0`, Dafny proves `>= 1`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#430](https://github.com/midspiral/LemmaScript/issues/430) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-15** | Mutating collection calls in expr / `?.` (`transform.ts:2847-2926`, `narrow.ts:440`) | **Dafny & Lean** | `s.add(1).has(1)` (Dafny & Lean) and `s?.add(1)` (Dafny) drop receiver write-back (`setAddInExpr()`: JS `true` vs Dafny/Velvet `false`; `optChainAddBug(true)`: JS `1` vs Dafny `0`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#431](https://github.com/midspiral/LemmaScript/issues/431) | **Open (deferred)** |
| **BUG-16** | `JSString.indexOf` & `JSString.slice` (`LemmaScript/JSString.lean:15-27,42-47`) | Lean | `"".indexOf("")`: JS `0` vs Velvet `-1` (and unsound `indexOf_lt_length`); `s.slice(0, -1)`: `.toNat` clamps negative indices to `0` (`"hello"`: JS `"hell"` vs Velvet `""`) | Confirmed via `tsc --strict` + Node.js + Velvet `prove_correct` | [midspiral/LemmaScript#432](https://github.com/midspiral/LemmaScript/issues/432) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-17** | `ruleDiscriminantChain` (`narrow.ts:723-764`) | **Dafny & Lean** | Merges consecutive non-terminating discriminant `if`s into one mutually exclusive `tagMatch`, skipping the second `if`'s `else` (`badChain({ kind: "a" })`: JS `3`, Dafny & Velvet prove `1`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#433](https://github.com/midspiral/LemmaScript/issues/433) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-18** | Primitive type aliases (`resolve.ts:653,690`, `transform.ts:446,725`) | **Dafny & Lean** | `type Flag = boolean` / `type Label = string` stay `ty.kind === "user"`, folding `if (flag)` → `if (true)` and `!flag` → `false` (`checkFlag(false)`: JS `2`, Dafny & Velvet prove `1`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#434](https://github.com/midspiral/LemmaScript/issues/434) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-19** | Generic `T === undefined` folding (`transform.ts:991-1000`) | **Dafny** (Lean emits `false`) | `x === undefined` on unconstrained generic `T` constant-folds to `false` (`isUndef<number \| undefined>(undefined)`: JS `true`, Dafny proves `false`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` | [midspiral/LemmaScript#435](https://github.com/midspiral/LemmaScript/issues/435) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-20** | Default params & destructuring defaults (`extract.ts:1542-1602,2164-2202`) | **Dafny & Lean** | Silently drops `function f(x = 10)` and `const { limit = 10 } = c` defaults (`defaultParamBug()`: JS `10` vs Dafny/Velvet `0`; `readLimit({})`: JS `10` vs Dafny/Velvet `undefined`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#436](https://github.com/midspiral/LemmaScript/issues/436) | **Open (deferred)** |
| **BUG-21** | Field compound assignment (`extract.ts:1406-1414`, `transform.ts:1143`) | **Dafny & Lean** | `b.x %= 3` synthesizes raw `var` `"b.x"` typed `unknown`, bypassing `JSRem` (`b = { x: -7 }; b.x %= 3`: JS `-1`, Dafny & Velvet prove `2`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#437](https://github.com/midspiral/LemmaScript/issues/437) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-22** | `ruleImplOptional` (`narrow.ts:334-359`) | **Dafny & Lean** | Treats bare optional premise `enabled ==> B` on `boolean \| undefined` as `enabled !== undefined`, ignoring `canBeFalsy` (`checkLimit(false, -1)`: JS `0`, Dafny & Velvet prove `1`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#438](https://github.com/midspiral/LemmaScript/issues/438) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |
| **BUG-23** | `for..of` reassignment & growth (`transform.ts:2464-2531`, `lean-emit.ts:849-864`) | **Dafny & Lean** | Reassigning `arr` inside `for..of` redirects iteration (`sumAfterReassign()`: JS `3` vs Dafny/Velvet `101`); Lean `_rangeStop0` misses `arr.push` (JS `2` vs Velvet `1`) and Dafny `SetToSeq` misses `s.add` (JS `2` vs Dafny `1`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#439](https://github.com/midspiral/LemmaScript/issues/439) | **Open (deferred)** |
| **BUG-24** | `Map<K, V \| undefined>.get` & `peephole.ts:51-190` (`builtins.ts:134-136`) | **Dafny & Lean** | Models `m.get(k)` as `Option<Option<V>>` and rewrites `match v` to `if k in m`, treating `m.set("a", undefined)` as `v !== undefined` (`mapUndefinedValue()`: JS `2`, Dafny & Velvet prove `1`) | Confirmed via `tsc --strict` + Node.js + `dafny verify` + Velvet `prove_correct` | [midspiral/LemmaScript#440](https://github.com/midspiral/LemmaScript/issues/440) / [PR #448](https://github.com/midspiral/LemmaScript/pull/448) | **Merged** (`970f735`) |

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
- **Upstream Issue / PR:** [midspiral/LemmaScript#422](https://github.com/midspiral/LemmaScript/issues/422) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `ruleNullishIndex` fires before `ruleNullish` whenever the LHS of `??` is an array index (`arr[i] ?? fallback`), rewriting it unconditionally to `(0 <= i && i < arr.length) ? arr[i] : fallback` without checking if `arr[i]` is already `optional`/`nullish`.
  - On `arr: (number | undefined)[] = [undefined]`, `i = 0`, `fallback: number | undefined = 99`, **JavaScript returns `99`** while **Dafny (`dafny verify` passed) and Lean prove `res === undefined` (`Option.None`)**.
  - Similarly, `ruleOptChainIndex` fails to unwrap `Option<T>` on `(T | undefined)[]` for `arr[i]?.x`.

---

## BUG-07: `for..in` on arrays iterates element values instead of string index keys (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/extract.ts:1834-1854` (`Node.isForInStatement`), `resolve.ts:2562-2567`, `transform.ts:2507`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue:** [midspiral/LemmaScript#423](https://github.com/midspiral/LemmaScript/issues/423) (deferred alongside [#424](https://github.com/midspiral/LemmaScript/issues/424) / [#447](https://github.com/midspiral/LemmaScript/issues/447)).
- **What went wrong:**
  - `extract.ts` lowers `for (const k in x)` identically to `for (const k of x)` (`kind: "forof"`).
  - For `arr: string[] = ["foo", "bar"]`, **JavaScript iterates index keys `"0"`, `"1"`** (returning `"01"`), while **Dafny (`dafny verify` passed) and Lean iterate element values** and prove `res === "foobar"`.

---

## BUG-08: `Object.values(map)` and `Object.entries(map)` unwrap to `Map` iteration (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/extract.ts:1734-1749` (`Node.isForOfStatement`).
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue:** [midspiral/LemmaScript#424](https://github.com/midspiral/LemmaScript/issues/424) (deferred alongside [#423](https://github.com/midspiral/LemmaScript/issues/423) / [#447](https://github.com/midspiral/LemmaScript/issues/447)).
- **What went wrong:**
  - `extract.ts` syntactically unwraps `Object.values(expr)` and `Object.entries(expr)` to bare `expr` before type checking.
  - For a JavaScript `Map<K, V>`, `Object.values(new Map([["a", 10]]))` returns `[]` (entries are not own enumerable properties), so **JavaScript sums to `0`** while **Dafny (`dafny verify` passed) and Lean iterate the map and prove `res === 10`**.

---

## BUG-09: Dafny bitwise `<<`, `>>`, `&`, `|` omit JS 32-bit `ToInt32` wraparound and shift-count masking (**Dafny**)

- **Location:** `LemmaScript/tools/src/dafny-emit.ts:627-656` & `1124-1146` (`Pow2`, `BitAnd`, `BitOr`).
- **Backend:** Dafny.
- **Upstream Issue:** [midspiral/LemmaScript#425](https://github.com/midspiral/LemmaScript/issues/425) (deferred).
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
- **Upstream Issue:** [midspiral/LemmaScript#426](https://github.com/midspiral/LemmaScript/issues/426) (deferred alongside [#429](https://github.com/midspiral/LemmaScript/issues/429); reference branch `lean-checked-bounds`).
- **What went wrong:**
  - Signed `Int` index arguments on Lean are wrapped in `.toNat`, where `(-1 : Int).toNat = 0`, silently erasing negative signs before bounds checks or JS relative-index normalization.
  - Confirmed via Node.js vs Velvet `prove_correct` (all 3 false postconditions proved):
    - `[10, 20, 30].with(-1, 99)`: JS `[10, 20, 99]` vs Velvet `[99, 20, 30]`
    - `[10, 20, 30].includes(10, -1)`: JS `false` vs Velvet `true`
    - `[10, 20][-1]` (and `arr[-1] = 99`): JS `undefined` (leaves `arr[0] === 10`) vs Velvet `10` (overwrites `arr[0] = 99`) with zero bounds error.

---

## BUG-11: `nat`-typed arithmetic expressions bypass `JSRem` (Euclidean `%`) and Lean `Math.floor` `Int.fdiv` (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/resolve.ts:1442-1444`, `transform.ts:1143-1145, 1372-1377`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue / PR:** [midspiral/LemmaScript#427](https://github.com/midspiral/LemmaScript/issues/427) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `resolve.ts:1442-1444` propagates `left.ty` (`nat`) for `+`, `-`, `*`, `%`, so `0 - x` and `arr.length - n` remain typed `nat` even when negative.
  - `transform.ts:1143` only lowers `%` to `JSRem` when `e.left.ty.kind === "int"`, leaking raw Euclidean `%`: `(0 - 1) % 3` is `-1` in JS, while Dafny (`3 verified, 0 errors`) and Velvet (`prove_correct`) both prove `2`.
  - On Lean, `transform.ts:1372-1377` (PR #413) checks `isNat(arg.right.ty)`, so `Math.floor(7 / (0 - 2))` emits Euclidean `/` and Velvet proves `-3` vs JS `-4`.

---

## BUG-12: JS bitwise XOR `^` silently emits Lean exponentiation `^` (**Lean**)

- **Location:** `LemmaScript/tools/src/extract.ts:530`, `transform.ts:1176-1181`, `lean-emit.ts:474`.
- **Backend:** Lean (Velvet).
- **Upstream Issue / PR:** [midspiral/LemmaScript#428](https://github.com/midspiral/LemmaScript/issues/428) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `^` passes through unlowered to Lean `HPow` (`2 ^ 3`): JS returns `1`, Velvet `prove_correct` proves `8`.

---

## BUG-13: Uncoerced `Nat` subtraction on `.length`/`.size` saturates at `0` in Lean (**Lean**)

- **Location:** `LemmaScript/tools/src/resolve.ts:1163-1168, 1442-1444`, `transform.ts:1176-1181`, `lean-emit.ts:474`.
- **Backend:** Lean (Velvet).
- **Upstream Issue:** [midspiral/LemmaScript#429](https://github.com/midspiral/LemmaScript/issues/429) (deferred alongside [#426](https://github.com/midspiral/LemmaScript/issues/426)).
- **What went wrong:**
  - `arr.length - 1 < 0` has no enclosing `Int` type to trigger coercion, so Lean elaborates `arr.size - 1` as truncating `Nat.sub`: JS returns `true` for `[]`, Velvet `prove_correct` proves `false` for all arrays.

---

## BUG-14: Dafny `String.prototype.split(sep, limit)` silently drops `limit` (**Dafny**)

- **Location:** `LemmaScript/tools/src/dafny-emit.ts:496, 1444-1448`.
- **Backend:** Dafny.
- **Upstream Issue / PR:** [midspiral/LemmaScript#430](https://github.com/midspiral/LemmaScript/issues/430) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `dafny-emit.ts:496` emits `StringSplit(obj, args[0])` without checking `args.length === 1`, while `STRING_SPLIT` is an `{:axiom}` asserting `|StringSplit(s, d)| >= 1`.
  - `"a,b".split(",", 0).length` is `0` in JS, while `dafny verify` (`3 verified, 0 errors`) proves `>= 1`.

---

## BUG-15: Mutating collection calls in expression position and optional chaining drop receiver mutation (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/transform.ts:2847-2926, 1414-1469`, `narrow.ts:440-461`.
- **Backend:** **Both Dafny and Lean** (expression position); **Dafny** (optional chaining).
- **Upstream Issue:** [midspiral/LemmaScript#431](https://github.com/midspiral/LemmaScript/issues/431) (deferred).
- **What went wrong:**
  - `transform.ts:2850` only writes back receiver updates for direct top-level `expr` statements.
  - `if (s.add(1).has(1)) return s.has(1)` returns `true` in JS, while Dafny (`1 verified, 0 errors`) and Velvet (`prove_correct`) both prove `false`.
  - `s?.add(1)` lowers via `ruleOptChain` to a `someMatch` without write-back: JS returns `s.size === 1`, while Dafny (`1 verified, 0 errors`) proves `0`.

---

## BUG-16: Lean `JSString.indexOf` and `JSString.slice` disagree with JS on empty needle and negative indices (**Lean**)

- **Location:** `LemmaScript/LemmaScript/JSString.lean:15-27, 42-47`.
- **Backend:** Lean (Velvet).
- **Upstream Issue / PR:** [midspiral/LemmaScript#432](https://github.com/midspiral/LemmaScript/issues/432) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `JSString.indexOf "" ""` hits `go [] _ _ => -1` (and `indexOf_lt_length` proves an unsound `< s.length` bound): JS returns `0`, Velvet `prove_correct` proves `-1`.
  - `JSString.slice` clamps negative `start`/`stop` via `.toNat` to `0`: `"hello".slice(0, -1)` is `"hell"` in JS, Velvet `prove_correct` proves `""` for all strings.

---

## BUG-17: `ruleDiscriminantChain` merges consecutive non-terminating discriminant `if`s into mutually exclusive `tagMatch` (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/narrow.ts:723-764`, `transform.ts:3054-3078`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue / PR:** [midspiral/LemmaScript#433](https://github.com/midspiral/LemmaScript/issues/433) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `ruleDiscriminantChain` folds sequential top-level `if (x.kind === "a") { r = 1; }` + `if (x.kind === "b") { r = 2; } else { r = 3; }` into one `tagMatch`, skipping the second `if`'s `else`.
  - On `{ kind: "a" }`, JS returns `3`, while Dafny (`1 verified, 0 errors`) and Velvet (`prove_correct`) both prove `1`.

---

## BUG-18: Primitive type aliases (`boolean`/`string`) keep `ty.kind === "user"` and constant-fold truthiness to `true` (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/resolve.ts:653-661, 690-700`, `transform.ts:446-447, 725-728`, `condition-facts.ts:191-192`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue / PR:** [midspiral/LemmaScript#434](https://github.com/midspiral/LemmaScript/issues/434) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `type Flag = boolean` and `type Label = string` stay `{ kind: "user", name }`, which `asCondition` and `!` constant-fold to `true`/`false`.
  - `checkFlag(false)` returns `2` in JS, while Dafny (`1 verified, 0 errors`) and Velvet (`prove_correct`) emit `if true then 1 else 2` and prove `1`.

---

## BUG-19: Null/undefined comparisons on unconstrained generic type parameter `T` constant-fold to `false` (**Dafny**, Lean emits `false`)

- **Location:** `LemmaScript/tools/src/transform.ts:991-1000`.
- **Backend:** **Dafny** (verified); **Lean** emits `def Pure.isUndef (x : T) : Bool := false`.
- **Upstream Issue / PR:** [midspiral/LemmaScript#435](https://github.com/midspiral/LemmaScript/issues/435) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `transform.ts:996` constant-folds `x === undefined` to `false` without excluding generic type parameters `T` that can be instantiated with `number | undefined`.
  - `genericUndefBug(undefined)` returns `true` in JS, while Dafny (`2 verified, 0 errors`) proves `false`.

---

## BUG-20: Default parameter values and destructuring defaults are silently dropped (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/extract.ts:1542-1602, 2164-2202`, `resolve.ts:2420`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue:** [midspiral/LemmaScript#436](https://github.com/midspiral/LemmaScript/issues/436) (deferred).
- **What went wrong:**
  - Default initializers on function params (`x: number | undefined = 10`) and destructuring (`const { limit = 10 } = c`) are ignored by `extract.ts`, and `resolve.ts:2420` silently upgrades destructured non-optional targets to `Option<T>`.
  - `defaultParamBug()` returns `10` in JS vs `0` proved in Dafny (`1 verified, 0 errors`) and Velvet (`prove_correct`).
  - `readLimit({})` returns `10` in JS vs `undefined` (`None`) proved in Dafny (`2 verified, 0 errors`) and Velvet (`prove_correct`).

---

## BUG-21: Field compound assignment (`b.x %= 3`) synthesizes unknown-typed `var` `"b.x"`, bypassing `JSRem` (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/extract.ts:1406-1414`, `transform.ts:1143-1145`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue / PR:** [midspiral/LemmaScript#437](https://github.com/midspiral/LemmaScript/issues/437) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `desugarStmtExpr` creates `{ kind: "var", name: "b.x" }` instead of a `field` AST node, so `resolve.ts` types it `unknown`, bypassing `JSRem` and emitting raw Euclidean `b.x % 3`.
  - `let b = { x: -7 }; b.x %= 3;` returns `-1` in JS, while Dafny (`1 verified, 0 errors`) and Velvet (`prove_correct`) both prove `2`.

---

## BUG-22: `ruleImplOptional` treats bare optional premise `x ==> B` on `boolean`/`number`/`string | undefined` as `x !== undefined` (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/narrow.ts:334-359`, `condition-facts.ts:191-198`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue / PR:** [midspiral/LemmaScript#438](https://github.com/midspiral/LemmaScript/issues/438) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `ruleImplOptional` lowers `enabled ==> limit > 0` to `match enabled { Some(_) => limit > 0, None => true }` without checking `canBeFalsy`, treating `Some(false)` / `Some(0)` / `Some("")` as truthy.
  - On `(false, -1)`, `false ==> (-1 > 0)` is true, yet `checkLimit(false, -1)` returns `0` in JS while Dafny (`2 verified, 0 errors`) and Velvet (`prove_correct`) both prove `1`.

---

## BUG-23: `for..of` lowering disagrees with JS on in-loop collection reassignment and growth (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/transform.ts:2464-2531`, `lean-emit.ts:849-864`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue:** [midspiral/LemmaScript#439](https://github.com/midspiral/LemmaScript/issues/439) (deferred).
- **What went wrong:**
  - Array `for..of` reads directly from `arr[_x_idx]` without snapshotting the initial reference: reassigning `arr = [100, 100]` yields `3` in JS, while Dafny (`1 verified, 0 errors`) and Velvet (`prove_correct`) both prove `101`.
  - Conversely, Lean's `_rangeStop0 := arr.size` misses `arr.push(20)` (JS `2` vs Velvet `1`), and Dafny's `SetToSeq` misses `s.add(2)` (JS `2` vs Dafny `3 verified, 0 errors` proving `1`).

---

## BUG-24: `Map<K, V | undefined>.get(k)` and `peephole.ts` map-get rules conflate `m.has(k)` with `m.get(k) !== undefined` (**Dafny & Lean**)

- **Location:** `LemmaScript/tools/src/builtins.ts:134-136`, `peephole.ts:51-63, 97-115, 146-159, 171-190`.
- **Backend:** **Both Dafny and Lean.**
- **Upstream Issue / PR:** [midspiral/LemmaScript#440](https://github.com/midspiral/LemmaScript/issues/440) — **Merged** on `main` via [PR #448](https://github.com/midspiral/LemmaScript/pull/448) (`970f735`).
- **What went wrong:**
  - `Map<K, V | undefined>.get(k)` wraps into `Option<Option<V>>`, and `peephole.ts` rewrites `let v = m.get(k); match v` into `if k in m`.
  - After `m.set("a", undefined)`, JS evaluates `m.get("a") !== undefined` as `false` (returning `2`), while Dafny (`1 verified, 0 errors`) and Velvet (`prove_correct`) both prove `1`.
