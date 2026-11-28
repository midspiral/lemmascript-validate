# LemmaScript Soundness Bug Log

Tracks soundness bugs found in `LemmaScript` (`lsc`) during translation validation, their minimal JS-vs-Lean/Dafny counterexamples, formal `¬Sim` refutations in `lemmascript-validate`, and upstream PRs.

## Summary

| ID | Pass / Location | Backend | Bug | Formal `¬Sim` Refutation | Upstream PR | Status |
|---|---|---|---|---|---|---|
| **BUG-01** | `eliminateReturnInLoops` (`tools/src/transform.ts`) | Lean | Pre-loop snapshot of fallthrough `return` loses loop updates and swallows post-loop statements (`countKeep([keep, keep])`: JS `2`, Lean `0`) | [`CountKeepValid.lean`](Generated/CountKeepValid.lean) (`countKeep_preFix_not_sim`) | [midspiral/LemmaScript#411](https://github.com/midspiral/LemmaScript/pull/411) | **Merged** (`ea8c58a`) |
| **BUG-02** | `matchToIfChains` (`tools/src/transform.ts:2267`) & `lean-emit.ts` | Lean | Empty `case` arm (`armBody.length === 0`) is skipped and falls into non-empty `default:` / final exhaustive arm (`switchEmptyArm("a")`: JS `0`, Lean `1`) | [`SwitchEmptyArmValid.lean`](Generated/SwitchEmptyArmValid.lean) (`switchEmptyArm_preFix_not_sim`) | [midspiral/LemmaScript#412](https://github.com/midspiral/LemmaScript/pull/412) | **Merged** (`80c2051`) |
| **BUG-03** | `Math.floor(a / b)` (`tools/src/transform.ts:1354-1378` & `lean-emit.ts:509`) | Lean | Lowers to Lean `/` (`Int.ediv`, Euclidean) instead of `Int.fdiv` (floor): `Math.floor(7 / -2)` is `-4` in JS vs `-3` in Lean | [`FloorDivValid.lean`](Generated/FloorDivValid.lean) (`floorDiv_preFix_not_sim`) | [midspiral/LemmaScript#413](https://github.com/midspiral/LemmaScript/pull/413) | **Merged** (`2eea33c`) |
| **BUG-04** | `extract.ts:1878-1990` (`switch` guarded `break` elimination) | **Dafny & Lean** | `stripExitBreaks` only stripped top-level `break` in a `switch` clause; a guarded `if (flag) break;` inside a loop survived into `match`/`if` and broke out of the **enclosing `while` loop** (`switchGuardedBreak("a", true)`: JS `2`, Dafny & Velvet both proved `0`!) | [`SwitchGuardedBreakValid.lean`](Generated/SwitchGuardedBreakValid.lean) (`switchGuardedBreak_preFix_not_sim`) + `dafny verify` | [midspiral/LemmaScript#414](https://github.com/midspiral/LemmaScript/pull/414) | PR open (linear break-flag fallback added) |
| **BUG-05** | `matchToIfChains` (`tools/src/transform.ts:2297`, `ir.ts:98`) | Lean | Inferred union decl from first constructor name (`declWithVariant`) instead of scrutinee's resolved type; when two unions `A` and `B` share a variant `"skip"`, emits `t = A.skip` for `t : B` (flagged in PR #412 review) | N/A (ill-typed Lean) | [midspiral/LemmaScript#416](https://github.com/midspiral/LemmaScript/pull/416) | PR open |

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
- **Upstream PR:** [midspiral/LemmaScript#414](https://github.com/midspiral/LemmaScript/pull/414) (`fix-switch-guarded-break` branch, updated at `b1ab2be`).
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
- **Upstream PR:** [midspiral/LemmaScript#416](https://github.com/midspiral/LemmaScript/pull/416) (`fix-match-union-type` branch, updated at `dc2c0b4`; flagged in [PR #412](https://github.com/midspiral/LemmaScript/pull/412) merge review).
- **What went wrong:**
  - `matchToIfChains` looked up the union declaration via `declWithVariant(_typeDecls, firstCtor)`. When two unions `A` and `B` share a variant name (e.g. `"skip"`), a `switch` on `t : B` could emit `if t = A.skip`; similarly, a user union `type Mode = "some" | "none"` hijacked unrelated `Option` matches (`if (x !== undefined)`).
- **Fix (`fix-match-union-type`):**
  - Record `unionType?: string` on statement `match` nodes in `ir.ts`, populated from the scrutinee's resolved union type in `emitMatchStmt` and `emitSwitchStmt`, and require `s.unionType` (removing the `declWithVariant` fallback) in `matchToIfChains`.
  - Add regression tests for shared string unions, shared discriminated unions, and `Mode = "some" | "none"` alongside optional parameters in `tools/tests/match-union-type-lean.test.ts`.
