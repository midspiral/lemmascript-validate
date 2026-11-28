/-
  REAL LEMMASCRIPT REGRESSION DEMO — PR #408 (`optionReassign.ts`):
  "fix: defer `someMatch` to `checkedUnwrap` when the scrutinee is reassigned"

  Source: ../LemmaScript/examples/optionReassign.ts
  Target: ../LemmaScript/examples/optionReassign.def.lean + .proof.lean

  Demonstrates BOTH sides of a real LemmaScript narrowing regression:
  1. Post-fix (PR #408 HEAD): `reassignInIf` and `reassignAfterEarlyReturn` validate
     cleanly against `TSCore`, proving `reassignInIf_ts_sound` & `reassignAfterEarlyReturn_ts_sound`.
  2. Pre-fix (stale `someMatch` binder): before PR #408, binding `let _x_val := x.get h`
     and returning `_x_val` after `x := some 5` allowed Velvet's `prove_correct` to
     CERTIFY THE FALSE POSTCONDITION `ensures res = 1` (while JS returns `5`!).
     `reassignInIf_prePR408_not_sim` formally proves in Lean 4 that translation validation
     REJECTS the pre-PR-#408 lowering!
-/
import Velvet
import LemmaScriptValidate

namespace Generated.OptionReassign

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim Velvet definitions & proofs from LemmaScript (post-PR #408) -/

set_option velvet.semantics.termination "total"

method reassignInIf (input : Option Int) returns (res : Int)
  requires require_1: ((match input with | .some _value => _value == 1 | .none => false) : Prop)
  ensures ensures_1: (res = 5 : Prop)
  do
    let mut x : Option Int := input
    if _h0 : ((match x with | .some _ => true | .none => false)) = true then
      x := some 5
      return ((x).get (by grind))
    return 0

method reassignAfterEarlyReturn (input : Option Int) returns (res : Int)
  requires require_1: ((match input with | .some _value => _value == 1 | .none => false) : Prop)
  ensures ensures_1: (res = 5 : Prop)
  do
    let mut x : Option Int := input
    if _h1 : ((match x with | .some _ => false | .none => true)) = true then
      return 0
    else
      x := some 5
      return ((x).get (by grind))

prove_correct reassignInIf by
  velvet_vcgen [reassignInIf] with finish

prove_correct reassignAfterEarlyReturn by
  velvet_vcgen [reassignAfterEarlyReturn] with finish

/-! ## 2. Deep-embedded TSCore ASTs (directly from `optionReassign.ts`) -/

def optToTSVal : Option Int → Val
  | .none => .undefined
  | .some n => .int n

def reassignInIfAST : Stmt :=
  (.seq (.letDecl "x" (.var "input"))
    (.seq
      (.ite (.binop .neq (.var "x") .undefLit)
        (.seq (.assign "x" (.intLit 5)) (.ret (.var "x")))
        .skip)
      (.ret (.intLit 0))))

def reassignAfterEarlyReturnAST : Stmt :=
  (.seq (.letDecl "x" (.var "input"))
    (.seq
      (.ite (.binop .eq (.var "x") .undefLit)
        (.ret (.intLit 0))
        .skip)
      (.seq (.assign "x" (.intLit 5)) (.ret (.var "x")))))

/-! ## 3. Translation Validation Certificates (Post-PR #408) -/

abbrev R_in (input : Option Int) (st : State) (_ : Unit) : Prop :=
  st.env.get? "input" = some (optToTSVal input)

abbrev R_mid (input : Option Int) (st : State) (x : Option Int) : Prop :=
  st.env.get? "input" = some (optToTSVal input) ∧
  st.env.get? "x" = some (optToTSVal x)

abbrev R_assigned (st : State) (v : Int) : Prop :=
  st.env.get? "x" = some (.int v)

theorem reassignInIf_sim (input : Option Int) :
    tsFuncSim (R_in input) (fun vh r => vh.1 = .int r)
      reassignInIfAST (fun _ => reassignInIf input) := by
  have h_1 : tsStmtSim (R_in input) (R_mid input)
      (.letDecl "x" (.var "input")) (fun _ => pure input) := by
    apply ts_letDecl; ts_leaf
  have h_tail : tsFuncSim (R_mid input) (fun vh r => vh.1 = .int r)
      (.seq
        (.ite (.binop .neq (.var "x") .undefLit)
          (.seq (.assign "x" (.intLit 5)) (.ret (.var "x")))
          .skip)
        (.ret (.intLit 0)))
      (fun x =>
        if _h0 : (match x with | .some _ => true | .none => false) = true then
          pure (5 : Int)
        else
          pure (0 : Int)) := by
    apply ts_seq_ite_skip_func
      (c_tgt := fun (x : Option Int) => (match x with | .some _ => true | .none => false) = true)
    · intro st x ⟨_, hx⟩
      cases x <;> simp [evalExpr, optToTSVal, hx]
    · intro x _
      have ha : tsStmtSim (fun st (_ : Unit) => R_mid input st x) R_assigned
          (.assign "x" (.intLit 5)) (fun _ => pure (5 : Int)) := by
        apply ts_assign
        · intro st _ ⟨_, hx⟩; simp [Env.has, hx]
        · intro st _ _; refine ⟨.int 5, rfl, ?_⟩; simp [R_assigned]
      have hr : tsFuncSim R_assigned (fun vh r => vh.1 = .int r)
          (.ret (.var "x")) (fun v => pure v) := by
        apply ts_ret; ts_leaf
      exact ts_seq_func (hnj := rfl) ha hr
    · intro _ _; apply ts_ret; ts_leaf
    · intro st st' hc
      rcases stmtEval_seq_elim hc with ⟨_, _, h2⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases stmtEval_ret_iff.mp h2 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
      · cases hne
      · cases hne
      · cases hne
      · cases hne
  have h_chain := ts_seq_func (hnj := rfl) h_1 h_tail
  refine Sim.congr_target ?_ h_chain
  intro _
  cases input <;> simp [reassignInIf, bind, Option.bind, pure]

theorem reassignAfterEarlyReturn_sim (input : Option Int) :
    tsFuncSim (R_in input) (fun vh r => vh.1 = .int r)
      reassignAfterEarlyReturnAST (fun _ => reassignAfterEarlyReturn input) := by
  have h_1 : tsStmtSim (R_in input) (R_mid input)
      (.letDecl "x" (.var "input")) (fun _ => pure input) := by
    apply ts_letDecl; ts_leaf
  have h_tail : tsFuncSim (R_mid input) (fun vh r => vh.1 = .int r)
      (.seq
        (.ite (.binop .eq (.var "x") .undefLit) (.ret (.intLit 0)) .skip)
        (.seq (.assign "x" (.intLit 5)) (.ret (.var "x"))))
      (fun x =>
        if _h1 : (match x with | .some _ => false | .none => true) = true then
          pure (0 : Int)
        else
          pure (5 : Int)) := by
    apply ts_seq_ite_skip_func
      (c_tgt := fun (x : Option Int) => (match x with | .some _ => false | .none => true) = true)
    · intro st x ⟨_, hx⟩
      cases x <;> simp [evalExpr, optToTSVal, hx]
    · intro _ _; apply ts_ret; ts_leaf
    · intro x _
      have ha : tsStmtSim (fun st (_ : Unit) => R_mid input st x) R_assigned
          (.assign "x" (.intLit 5)) (fun _ => pure (5 : Int)) := by
        apply ts_assign
        · intro st _ ⟨_, hx⟩; simp [Env.has, hx]
        · intro st _ _; refine ⟨.int 5, rfl, ?_⟩; simp [R_assigned]
      have hr : tsFuncSim R_assigned (fun vh r => vh.1 = .int r)
          (.ret (.var "x")) (fun v => pure v) := by
        apply ts_ret; ts_leaf
      exact ts_seq_func (hnj := rfl) ha hr
    · intro st st' hc
      rcases stmtEval_ret_iff.mp hc with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
  have h_chain := ts_seq_func (hnj := rfl) h_1 h_tail
  refine Sim.congr_target ?_ h_chain
  intro _
  cases input <;> simp [reassignAfterEarlyReturn, bind, Option.bind, pure]

/-! ## 4. End-to-End Soundness Theorems on TSCore -/

theorem reassignInIf_ts_sound (input : Option Int)
    (hreq_1 : match input with | .some _value => _value == 1 | .none => false) :
    ¬ FuncFail reassignInIfAST { env := [("input", optToTSVal input)], heap := #[] } ∧
    ∀ vh, FuncRet reassignInIfAST { env := [("input", optToTSVal input)], heap := #[] } vh →
      ∃ res : Int, vh.1 = .int res ∧ res = 5 := by
  have hvelvet := reassignInIf.spec input
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("input", optToTSVal input)], heap := #[] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (reassignInIf_sim input)
    (by simpa [Named.mk_eq] using hreq_1)
    (by simp [R_in, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have he1 := hpost
  simp [Named.mk_eq] at he1
  exact ⟨res, hveq, he1⟩

theorem reassignAfterEarlyReturn_ts_sound (input : Option Int)
    (hreq_1 : match input with | .some _value => _value == 1 | .none => false) :
    ¬ FuncFail reassignAfterEarlyReturnAST { env := [("input", optToTSVal input)], heap := #[] } ∧
    ∀ vh, FuncRet reassignAfterEarlyReturnAST { env := [("input", optToTSVal input)], heap := #[] } vh →
      ∃ res : Int, vh.1 = .int res ∧ res = 5 := by
  have hvelvet := reassignAfterEarlyReturn.spec input
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("input", optToTSVal input)], heap := #[] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (reassignAfterEarlyReturn_sim input)
    (by simpa [Named.mk_eq] using hreq_1)
    (by simp [R_in, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have he1 := hpost
  simp [Named.mk_eq] at he1
  exact ⟨res, hveq, he1⟩

/-! ## 5. Formal Refutation of the Pre-PR-#408 Stale-Binder Bug

Before PR #408, `someMatch` bound an immutable snapshot `let _x_val := x.get _h0`,
so returning `x` after `x := some 5` read the stale `_x_val` (`1`) instead of `5`!
Below:
1. Velvet's `prove_correct reassignInIf_prePR408` CERTIFIES the FALSE spec `ensures res = 1`!
2. `reassignInIf_prePR408_not_sim` FORMALLY PROVES that translation validation REJECTS it! -/

method reassignInIf_prePR408 (input : Option Int) returns (res : Int)
  requires require_1: ((match input with | .some _value => _value == 1 | .none => false) : Prop)
  ensures ensures_1: (res = 1 : Prop)
  do
    let mut x : Option Int := input
    if _h0 : x.isSome = true then
      let _x_val := x.get _h0
      x := some 5
      return _x_val
    return 0

-- Velvet CERTIFIES the FALSE postcondition `res = 1` (at runtime JS returns `5`!)
prove_correct reassignInIf_prePR408 by
  velvet_vcgen [reassignInIf_prePR408] with finish

/-- Formal proof that the pre-PR-#408 stale-binder lowering is UNSOUND and cannot
satisfy `tsFuncSim`! -/
theorem reassignInIf_prePR408_not_sim :
    ¬ (∀ input,
      tsFuncSim (R_in input) (fun vh r => vh.1 = .int r)
        reassignInIfAST (fun _ => reassignInIf_prePR408 input)) := by
  intro hsim
  let st₀ : State := { env := [("input", .int 1)], heap := #[] }
  have hrel : R_in (some 1) st₀ () := by rfl
  have hret : FuncRet reassignInIfAST st₀ (.int 5, #[]) := by
    refine ⟨[("x", .int 5), ("x", .int 1), ("input", .int 1)], 10, ?_⟩
    rfl
  rcases (hsim (some 1) st₀ () hrel).1 (.int 5, #[]) hret with ⟨res, hvelvet, hveq⟩
  have hres : res = 1 := by
    have hv : reassignInIf_prePR408 (some 1) = some 1 := by rfl
    rw [hv] at hvelvet
    exact (Option.some.inj hvelvet).symm
  subst hres
  cases hveq

end Generated.OptionReassign
