/-
  STRESS TEST — Frontier 1A: `for..of` lowering to Velvet `forIn [:_rangeStop0]`.
  Source: ../LemmaScript/examples/arrayContains.ts
  Target: ../LemmaScript/examples/arrayContains.def.lean + .proof.lean
-/
import Velvet
import LemmaScriptValidate

namespace Generated.ArrayContains

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim Velvet definitions & proof from LemmaScript -/

set_option velvet.semantics.termination "total"

method arrayContains (arr : Array Int) (target : Int) returns (res : Bool)
  ensures ensures_1: (res = true → ∃ k : Nat, k < arr.size ∧ arr[k]! = target : Prop)
  ensures ensures_2: (res = false → ∀ k : Nat, k < arr.size → arr[k]! ≠ target : Prop)
  do
    let mut found : Bool := false
    let _rangeStop0 : Nat := arr.size
    for _x_idx in [:_rangeStop0]
      invariant invariant_1: (_x_idx ≤ arr.size : Prop)
      invariant invariant_2: (found = false → ∀ k : Nat, k < _x_idx → arr[k]! ≠ target : Prop)
      invariant invariant_3: (found = true → ∃ k : Nat, k < arr.size ∧ arr[k]! = target : Prop)
      done_with (let _x_idx : Nat := _rangeStop0; (_x_idx ≤ arr.size : Prop) ∧ (found = false → ∀ k : Nat, k < _x_idx → arr[k]! ≠ target : Prop) ∧ (found = true → ∃ k : Nat, k < arr.size ∧ arr[k]! = target : Prop))
    do
      let _x_idx : Nat := _x_idx
      let x := arr[_x_idx]!
      if x = target then
        found := true
        break
    return found

prove_correct arrayContains by
  velvet_vcgen [arrayContains] with finish

/-! ## 2. Deep-embedded TSCore AST (directly from `arrayContains.ts`) -/

def arrayContainsAST : Stmt :=
  (.seq (.letDecl "found" (.boolLit false))
    (.seq
      (.forOf "x" (.var "arr")
        (.ite (.binop .eq (.var "x") (.var "target"))
          (.seq (.assign "found" (.boolLit true)) .breakStmt)
          .skip))
      (.ret (.var "found"))))

/-! ## 3. Translation Validation Certificate (`for..of` ↔ Velvet `forIn [:arr.size]`) -/

abbrev R_in (arr : Array Int) (target : Int) (st : State) (_ : Unit) : Prop :=
  st.env.get? "arr" = some (.arrRef 0) ∧
  st.heap[0]? = some arr ∧
  st.env.get? "target" = some (.int target)

abbrev R_loop (arr : Array Int) (target : Int) (st : State) (found : Bool) : Prop :=
  st.env.get? "arr" = some (.arrRef 0) ∧
  st.heap[0]? = some arr ∧
  st.env.get? "target" = some (.int target) ∧
  st.env.get? "found" = some (.bool found)

theorem arrayContains_sim (arr : Array Int) (target : Int) :
    tsFuncSim (R_in arr target) (fun vh r => vh.1 = .bool r)
      arrayContainsAST (fun _ => arrayContains arr target) := by
  have h_pre : tsStmtSim (R_in arr target) (R_loop arr target)
      (.letDecl "found" (.boolLit false)) (fun _ => pure false) := by
    apply ts_letDecl; ts_leaf
  have h_for := ts_forOf_range
    (loc := 0) (xs := arr)
    (elemVar := "x") (arrE := .var "arr")
    (body := .ite (.binop .eq (.var "x") (.var "target"))
      (.seq (.assign "found" (.boolLit true)) .breakStmt) .skip)
    (R_in := R_loop arr target)
    (R_inv := fun _ => R_loop arr target)
    (R_done := R_loop arr target)
    (body_tgt := fun k found =>
      if arr[k]! = target then pure (.done true) else pure (.yield found))
    (inv_v := fun _ _ _ _ => True)
    (done_v := fun _ _ => True)
    (by intro st s h; exact ⟨by simp [evalExpr, h.1], h.2.1, h⟩)
    (by intro _ st _ _ h; exact h.2.1)
    (by
      intro k _
      apply ts_ite_step (c_tgt := fun _ => arr[k]! = target)
      · intro st s ⟨st₀, hr, hst⟩
        subst hst
        have hx : evalExpr (st₀.setEnv "x" (.int arr[k]!)) (.var "x") = some (.int arr[k]!) := by
          simp [evalExpr]
        have ht : evalExpr (st₀.setEnv "x" (.int arr[k]!)) (.var "target") = some (.int target) := by
          simp [evalExpr, hr.2.2.1]
        exact evalExpr_eq_int hx ht
      · have ha : tsStmtSim
            (fun st s => (∃ st₀, R_loop arr target st₀ s ∧ st = st₀.setEnv "x" (.int arr[k]!)) ∧ arr[k]! = target)
            (R_loop arr target)
            (.assign "found" (.boolLit true)) (fun _ => pure true) := by
          apply ts_assign
          · intro st s ⟨⟨st₀, hr, hst⟩, _⟩; subst hst; simp [Env.has, hr.2.2.2]
          · intro st s ⟨⟨st₀, hr, hst⟩, _⟩; subst hst; refine ⟨.bool true, rfl, ?_⟩; simp_all [R_loop]
        have hb : tsLoopBodySim (R_loop arr target) (R_loop arr target) (R_loop arr target)
            .breakStmt (fun s => pure (.done s)) := by
          apply ts_break_step; ts_leaf
        exact ts_seq_step (hnj := rfl) ha hb
      · apply ts_skip_step
        intro st s ⟨⟨st₀, hr, hst⟩, _⟩
        subst hst
        simp_all [R_loop])
    (by intro st s h; exact h)
  have h_ret : tsFuncSim (R_loop arr target) (fun vh r => vh.1 = .bool r)
      (.ret (.var "found")) (fun s => pure s) := by
    apply ts_ret; ts_leaf
  have h_chain := ts_seq_func (hnj := rfl) h_for h_ret
  have h_chain := ts_seq_func (hnj := rfl) h_pre h_chain
  refine Sim.congr_target ?_ h_chain
  intro _
  unfold arrayContains Loop.Gadget.forInPureWithInvAndDone
  simp only [bind, Option.bind, pure]

/-! ## 4. End-to-End Soundness Theorem on TSCore -/

theorem arrayContains_ts_sound (arr : Array Int) (target : Int) :
    ¬ FuncFail arrayContainsAST { env := [("arr", .arrRef 0), ("target", .int target)], heap := #[arr] } ∧
    ∀ vh, FuncRet arrayContainsAST { env := [("arr", .arrRef 0), ("target", .int target)], heap := #[arr] } vh →
      ∃ res : Bool, vh.1 = .bool res ∧
        (res = true → ∃ k : Nat, k < arr.size ∧ arr[k]! = target) ∧
        (res = false → ∀ k : Nat, k < arr.size → arr[k]! ≠ target) := by
  have hvelvet := arrayContains.spec arr target
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("arr", .arrRef 0), ("target", .int target)], heap := #[arr] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (arrayContains_sim arr target)
    (by trivial)
    (by simp [R_in, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have ⟨he1, he2⟩ := prop_meet_elim hpost
  simp [Named.mk_eq] at he1 he2
  exact ⟨res, hveq, he1, he2⟩

end Generated.ArrayContains
