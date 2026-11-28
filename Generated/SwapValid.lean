/-
  STRESS TEST — Frontier 3: Mutable arrays, in-place heap mutation, and reference aliasing!
  Source: ../LemmaScript/examples/swap.ts
  Target: ../LemmaScript/examples/swap.def.lean

  Demonstrates BOTH sides of reference aliasing vs Velvet's pure value semantics:
  1. `swap_sim` + `swap_ts_sound`: `swap.ts` aliases `let result = arr` and mutates `result`
     in place, which is SOUND under Velvet's pure `Array.set!` because `arr` is dead after mutation.
  2. `liveAliasSwapPure` + `liveAliasSwap_not_sim`: if `arr` is read AFTER mutating `result`
     (`result[i] = result[j]; result[j] = arr[i];`), Velvet's `prove_correct` STILL PASSES
     (pure value semantics sees unmutated `arr[i]`), while our heap-aware `Sim` FORMALLY
     PROVES THE TRANSLATION UNSOUND (`¬ ∀ arr i j, tsFuncSim ...`)!
-/
import Velvet
import LemmaScriptValidate

namespace Generated.Swap

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim Velvet definition from LemmaScript (`swap.def.lean`) + proof -/

set_option velvet.semantics.termination "total"

method swap (arr : Array Int) (i : Nat) (j : Nat) returns (res : Array Int)
  requires require_1: (i < arr.size : Prop)
  requires require_2: (j < arr.size : Prop)
  ensures ensures_1: (res.size = arr.size : Prop)
  ensures ensures_2: (res[i]! = arr[j]! : Prop)
  ensures ensures_3: (res[j]! = arr[i]! : Prop)
  do
    let mut result : Array Int := arr
    let tmp := result[i]!
    result := result.set! i result[j]!
    result := result.set! j tmp
    return result

prove_correct swap by
  velvet_vcgen [swap] with finish

/-! ## 2. Deep-embedded TSCore AST (directly from `swap.ts`, with real reference heap!) -/

def swapAST : Stmt :=
  (.seq (.letDecl "result" (.var "arr"))
    (.seq (.letDecl "tmp" (.arrIdx (.var "result") (.var "i")))
      (.seq (.arrSet "result" (.var "i") (.arrIdx (.var "result") (.var "j")))
        (.seq (.arrSet "result" (.var "j") (.var "tmp"))
          (.ret (.var "result"))))))

/-! ## 3. Translation Validation Certificate (Dead-Alias Heap Mutation ↔ Pure Value `Array.set!`) -/

abbrev R_in (arr : Array Int) (i j : Nat) (st : State) (_ : Unit) : Prop :=
  st.env.get? "arr" = some (.arrRef 0) ∧
  st.heap[0]? = some arr ∧
  st.env.get? "i" = some (.int ↑i) ∧
  st.env.get? "j" = some (.int ↑j) ∧
  i < arr.size ∧
  j < arr.size

abbrev R_1 (i j : Nat) (st : State) (result : Array Int) : Prop :=
  st.env.get? "result" = some (.arrRef 0) ∧
  st.heap[0]? = some result ∧
  st.env.get? "i" = some (.int ↑i) ∧
  st.env.get? "j" = some (.int ↑j) ∧
  i < result.size ∧
  j < result.size

abbrev R_2 (i j : Nat) (st : State) (s : Array Int × Int) : Prop :=
  st.env.get? "result" = some (.arrRef 0) ∧
  st.heap[0]? = some s.1 ∧
  st.env.get? "tmp" = some (.int s.2) ∧
  st.env.get? "i" = some (.int ↑i) ∧
  st.env.get? "j" = some (.int ↑j) ∧
  i < s.1.size ∧
  j < s.1.size

theorem swap_sim (arr : Array Int) (i j : Nat) :
    tsFuncSim (R_in arr i j) (fun vh r => vh.1 = .arrRef 0 ∧ vh.2[0]? = some r)
      swapAST (fun _ => swap arr i j) := by
  have h_1 : tsStmtSim (R_in arr i j) (R_1 i j)
      (.letDecl "result" (.var "arr")) (fun _ => pure arr) := by
    apply ts_letDecl; ts_leaf
  have h_2 : tsStmtSim (R_1 i j) (R_2 i j)
      (.letDecl "tmp" (.arrIdx (.var "result") (.var "i")))
      (fun result => pure (result, result[i]!)) := by
    apply ts_letDecl; ts_leaf
  have h_3 : tsStmtSim (R_2 i j) (R_2 i j)
      (.arrSet "result" (.var "i") (.arrIdx (.var "result") (.var "j")))
      (fun s => pure (s.1.set! i s.1[j]!, s.2)) := by
    apply ts_arrSet_nat
    rintro st ⟨res, tmp⟩ ⟨hres, hheap, htmp, hi, hj, hilt, hjlt⟩
    refine ⟨0, res, i, res[j]!, hres, hheap, by simp [evalExpr, hi], ?_, hilt, ?_⟩
    · exact evalExpr_arrIdx_nat (by simp [evalExpr, hres]) hheap (by simp [evalExpr, hj]) hjlt
    · refine ⟨hres, State.setArr_heap_getElem?_self_of_some hheap, htmp, hi, hj, ?_, ?_⟩ <;>
        simp [Array.set!_eq_setIfInBounds, hilt, hjlt]
  have h_4 : tsStmtSim (R_2 i j) (R_2 i j)
      (.arrSet "result" (.var "j") (.var "tmp"))
      (fun s => pure (s.1.set! j s.2, s.2)) := by
    apply ts_arrSet_nat
    rintro st ⟨res, tmp⟩ ⟨hres, hheap, htmp, hi, hj, hilt, hjlt⟩
    refine ⟨0, res, j, tmp, hres, hheap, by simp [evalExpr, hj], by simp [evalExpr, htmp], hjlt, ?_⟩
    refine ⟨hres, State.setArr_heap_getElem?_self_of_some hheap, htmp, hi, hj, ?_, ?_⟩ <;>
      simp [Array.set!_eq_setIfInBounds, hilt, hjlt]
  have h_ret : tsFuncSim (R_2 i j) (fun vh r => vh.1 = .arrRef 0 ∧ vh.2[0]? = some r)
      (.ret (.var "result")) (fun s => pure s.1) := by
    apply ts_ret; ts_leaf
  have h_chain := ts_seq_func (hnj := rfl) h_4 h_ret
  have h_chain := ts_seq_func (hnj := rfl) h_3 h_chain
  have h_chain := ts_seq_func (hnj := rfl) h_2 h_chain
  have h_chain := ts_seq_func (hnj := rfl) h_1 h_chain
  refine Sim.congr_target ?_ h_chain
  intro _
  simp [swap, bind, Option.bind, pure]

/-! ## 4. End-to-End Soundness Theorem on TSCore (with Heap Postconditions!) -/

theorem swap_ts_sound (arr : Array Int) (i j : Nat)
    (hreq_1 : i < arr.size) (hreq_2 : j < arr.size) :
    ¬ FuncFail swapAST { env := [("arr", .arrRef 0), ("i", .int ↑i), ("j", .int ↑j)], heap := #[arr] } ∧
    ∀ vh, FuncRet swapAST { env := [("arr", .arrRef 0), ("i", .int ↑i), ("j", .int ↑j)], heap := #[arr] } vh →
      ∃ res : Array Int, vh.1 = .arrRef 0 ∧ vh.2[0]? = some res ∧
        (res.size = arr.size) ∧
        (res[i]! = arr[j]!) ∧
        (res[j]! = arr[i]!) := by
  have hvelvet := swap.spec arr i j
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("arr", .arrRef 0), ("i", .int ↑i), ("j", .int ↑j)], heap := #[arr] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (swap_sim arr i j)
    (by simp [Named.mk_eq]; exact ⟨hreq_1, hreq_2⟩)
    (by simp [R_in, Env.get?]; exact ⟨hreq_1, hreq_2⟩)
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hloc, hslot⟩
  have ⟨he1, hrest⟩ := prop_meet_elim hpost
  have ⟨he2, he3⟩ := prop_meet_elim hrest
  simp [Named.mk_eq] at he1 he2 he3
  exact ⟨res, hloc, hslot, he1, he2, he3⟩

/-! ## 5. Formal Negative Theorem: Live-Alias Unsoundness!

Suppose a TypeScript program mutates `result` (an alias of `arr`) and then reads `arr[i]`:
```ts
let result = arr;
result[i] = result[j];
result[j] = arr[i];   // BUG in JS: `arr[i]` was already overwritten with `arr[j]`!
return result;
```
Under Velvet's pure value semantics, `arr` is immutable, so `prove_correct liveAliasSwapPure`
SUCCEEDS (falsely certifying the swap specification!).
Under `TSCore`'s heap semantics, we formally prove `liveAliasSwap_not_sim`: NO simulation
certificate can exist! -/

method liveAliasSwapPure (arr : Array Int) (i : Nat) (j : Nat) returns (res : Array Int)
  requires require_1: (i < arr.size : Prop)
  requires require_2: (j < arr.size : Prop)
  ensures ensures_1: (res.size = arr.size : Prop)
  ensures ensures_2: (res[i]! = arr[j]! : Prop)
  ensures ensures_3: (res[j]! = arr[i]! : Prop)
  do
    let mut result : Array Int := arr
    result := result.set! i result[j]!
    result := result.set! j arr[i]!
    return result

-- Velvet's verifier CERTIFIES `liveAliasSwapPure` under pure value semantics!
prove_correct liveAliasSwapPure by
  velvet_vcgen [liveAliasSwapPure] with finish

def liveAliasSwapAST : Stmt :=
  (.seq (.letDecl "result" (.var "arr"))
    (.seq (.arrSet "result" (.var "i") (.arrIdx (.var "result") (.var "j")))
      (.seq (.arrSet "result" (.var "j") (.arrIdx (.var "arr") (.var "i")))
        (.ret (.var "result")))))

/-- Formal proof that a pure-value translation of a live-aliased array mutation is UNSOUND
and cannot satisfy `tsFuncSim`! -/
theorem liveAliasSwap_not_sim :
    ¬ (∀ arr i j,
      tsFuncSim (R_in arr i j) (fun vh r => vh.1 = .arrRef 0 ∧ vh.2[0]? = some r)
        liveAliasSwapAST (fun _ => liveAliasSwapPure arr i j)) := by
  intro hsim
  let arr : Array Int := #[10, 20]
  let st₀ : State := { env := [("arr", .arrRef 0), ("i", .int 0), ("j", .int 1)], heap := #[arr] }
  have hrel : R_in arr 0 1 st₀ () := by decide
  have hret : FuncRet liveAliasSwapAST st₀ (.arrRef 0, #[#[20, 20]]) := by
    refine ⟨[("result", .arrRef 0), ("arr", .arrRef 0), ("i", .int 0), ("j", .int 1)], 10, ?_⟩
    rfl
  rcases (hsim arr 0 1 st₀ () hrel).1 (.arrRef 0, #[#[20, 20]]) hret with ⟨res, hvelvet, _, hslot⟩
  have hres_val : res = #[20, 10] := by
    have hv : liveAliasSwapPure arr 0 1 = some #[20, 10] := by rfl
    rw [hv] at hvelvet
    exact (Option.some.inj hvelvet).symm
  subst hres_val
  -- hslot says `#[#[20, 20]][0]? = some #[20, 10]`, i.e. `#[20, 20] = #[20, 10]`!
  simp at hslot

end Generated.Swap
