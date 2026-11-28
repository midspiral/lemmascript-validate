/-
  STRESS TEST — Frontier 2: Three-valued `Nullish`, narrowing (`&&`, `!==`, `Nullish.get (by grind)`),
  early `return`, nullish coalescing `??`, and `Pure.*` function mirrors.
  Source: `classifyNullish`, `defaultNullish`, `incrementNullish` in ../LemmaScript/examples/nullish.ts
  Target: ../LemmaScript/examples/nullish.{types,def,proof}.lean
-/
import Velvet
import LemmaScriptValidate

namespace Generated.Nullish

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim Velvet definitions & proofs from LemmaScript -/

namespace Pure

def classifyNullish (value : Nullish Int) : Int :=
  if _h0 : ((value).isNull) = true then
    1
  else
    if _h1 : ((value).isUndefined) = true then
      2
    else
      ((value).get (by grind)) + 10

def defaultNullish (value : Nullish Int) (fallback : Int) : Int :=
  match value with
  | .value _oc0_val =>
    _oc0_val
  | .null =>
    fallback
  | .undefined =>
    fallback

end Pure

set_option velvet.semantics.termination "total"

method classifyNullish (value : Nullish Int) returns (res : Int)
  ensures ensures_1: ((value).isNull → res = 1 : Prop)
  ensures ensures_2: ((value).isUndefined → res = 2 : Prop)
  ensures ensures_3: (∀ (_h0 : ((value).isValue) = true), res = ((value).get (by grind)) + 10 : Prop)
  do
    return Pure.classifyNullish value

method defaultNullish (value : Nullish Int) (fallback : Int) returns (res : Int)
  ensures ensures_1: (¬((value).isValue) → res = fallback : Prop)
  ensures ensures_2: (∀ (_h1 : ((value).isValue) = true), res = ((value).get (by grind)) : Prop)
  do
    return Pure.defaultNullish value fallback

method incrementNullish (value : Nullish Int) returns (res : Nullish Int)
  ensures ensures_1: ((value).isNull → (res).isNull : Prop)
  ensures ensures_2: ((value).isUndefined → (res).isUndefined : Prop)
  ensures ensures_3: (∀ (_h2 : ((value).isValue) = true), (match res with | .value _value => _value == (((value).get (by grind)) + 1) | .null => false | .undefined => false) : Prop)
  do
    let mut result : Nullish Int := value
    if _h3 : !((value).isNull) && !((value).isUndefined) then
      result := Nullish.value (((value).get (by grind)) + 1)
    return result

prove_correct classifyNullish by
  velvet_vcgen [classifyNullish] with
    (expose_names; tactic =>
      cases value <;>
        simp_all [Pure.classifyNullish, Nullish.isNull, Nullish.isUndefined,
          Nullish.isValue, Nullish.get])

prove_correct defaultNullish by
  velvet_vcgen [defaultNullish] with
    (expose_names; tactic =>
      cases value <;>
        simp_all [Pure.defaultNullish, Nullish.isValue, Nullish.get])

prove_correct incrementNullish by
  velvet_vcgen [incrementNullish] with
    (expose_names; tactic =>
      cases value <;>
        simp_all [Nullish.isNull, Nullish.isUndefined, Nullish.isValue, Nullish.get] <;>
        simp [Nullish.isNull, Nullish.isUndefined] at *)

/-! ## 2. Deep-embedded TSCore ASTs (directly from `nullish.ts`) -/

def classifyNullishAST : Stmt :=
  (.seq (.ite (.binop .eq (.var "value") .nullLit) (.ret (.intLit 1)) .skip)
    (.seq (.ite (.binop .eq (.var "value") .undefLit) (.ret (.intLit 2)) .skip)
      (.ret (.binop .add (.var "value") (.intLit 10)))))

def defaultNullishAST : Stmt :=
  (.ret (.binop .nullishCoalesce (.var "value") (.var "fallback")))

def incrementNullishAST : Stmt :=
  (.seq (.letDecl "result" (.var "value"))
    (.seq
      (.ite (.binop .and (.binop .neq (.var "value") .nullLit) (.binop .neq (.var "value") .undefLit))
        (.assign "result" (.binop .add (.var "value") (.intLit 1)))
        .skip)
      (.ret (.var "result"))))

/-! ## 3. Translation Validation Certificates -/

abbrev R_val (value : Nullish Int) (st : State) (_ : Unit) : Prop :=
  st.env.get? "value" = some value.toTSVal

theorem classifyNullish_sim (value : Nullish Int) :
    tsFuncSim (R_val value) (fun vh r => vh.1 = .int r)
      classifyNullishAST (fun _ => classifyNullish value) := by
  have h_sim : tsFuncSim (R_val value) (fun vh r => vh.1 = .int r)
      classifyNullishAST
      (fun _ =>
        if _h0 : value.isNull = true then pure (1 : Int)
        else if _h1 : value.isUndefined = true then pure (2 : Int)
        else pure (value.get (by grind) + 10)) := by
    apply ts_seq_ite_skip_func (c_tgt := fun _ => value.isNull = true)
    · intro st _ h; simpa [Bool.decide_eq_true] using evalExpr_eq_null (e := .var "value") h
    · intro _ _; apply ts_ret; ts_leaf
    · intro _ hnotNull
      apply ts_seq_ite_skip_func (c_tgt := fun _ => value.isUndefined = true)
      · intro st _ h; simpa [Bool.decide_eq_true] using evalExpr_eq_undef (e := .var "value") h
      · intro _ _; apply ts_ret; ts_leaf
      · intro _ hnotUndef
        apply ts_ret
        intro st _ h
        have hv : value.isValue = true := by
          apply Nullish.isValue_of_ne <;> cases value <;> simp_all [Nullish.isNull, Nullish.isUndefined]
        refine ⟨.int (value.get hv + 10), ?_, rfl⟩
        exact evalExpr_add (evalExpr_nullish_get (e := .var "value") h hv) (evalExpr_intLit st 10)
      · intro st st' hc
        rcases stmtEval_ret_iff.mp hc with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
    · intro st st' hc
      rcases stmtEval_ret_iff.mp hc with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
  refine Sim.congr_target ?_ h_sim
  intro _
  cases value <;> simp [classifyNullish, Pure.classifyNullish, Nullish.isNull, Nullish.isUndefined, Nullish.get, pure]

abbrev R_def (value : Nullish Int) (fallback : Int) (st : State) (_ : Unit) : Prop :=
  st.env.get? "value" = some value.toTSVal ∧
  st.env.get? "fallback" = some (.int fallback)

theorem defaultNullish_sim (value : Nullish Int) (fallback : Int) :
    tsFuncSim (R_def value fallback) (fun vh r => vh.1 = .int r)
      defaultNullishAST (fun _ => defaultNullish value fallback) := by
  have h_sim : tsFuncSim (R_def value fallback) (fun vh r => vh.1 = .int r)
      defaultNullishAST (fun _ => pure (Pure.defaultNullish value fallback)) := by
    apply ts_ret
    intro st _ ⟨hv, hfb⟩
    refine ⟨.int (Pure.defaultNullish value fallback), ?_, rfl⟩
    unfold Pure.defaultNullish
    cases value <;> simp [evalExpr, hv, hfb]
  refine Sim.congr_target ?_ h_sim
  intro _
  simp [defaultNullish, pure]

abbrev R_inc_mid (value : Nullish Int) (st : State) (res : Nullish Int) : Prop :=
  st.env.get? "value" = some value.toTSVal ∧
  st.env.get? "result" = some res.toTSVal

theorem incrementNullish_sim (value : Nullish Int) :
    tsFuncSim (R_val value) (fun vh r => vh.1 = r.toTSVal)
      incrementNullishAST (fun _ => incrementNullish value) := by
  have h_1 : tsStmtSim (R_val value) (R_inc_mid value)
      (.letDecl "result" (.var "value")) (fun _ => pure value) := by
    apply ts_letDecl; ts_leaf
  have h_2 : tsStmtSim (R_inc_mid value) (R_inc_mid value)
      (.ite (.binop .and (.binop .neq (.var "value") .nullLit) (.binop .neq (.var "value") .undefLit))
        (.assign "result" (.binop .add (.var "value") (.intLit 1)))
        .skip)
      (fun res =>
        if _h3 : (!value.isNull && !value.isUndefined) = true then
          pure (Nullish.value (value.get (by grind) + 1))
        else
          pure res) := by
    apply ts_dite_cont (c_tgt := fun _ => (!value.isNull && !value.isUndefined) = true)
    · intro st _ ⟨hv, _⟩
      have h1 := evalExpr_neq_null (e := .var "value") hv
      have h2 := evalExpr_neq_undef (e := .var "value") hv
      simpa [Bool.decide_eq_true] using evalExpr_and_bool h1 h2
    · intro res hcond
      apply ts_assign
      · intro st _ ⟨_, hres⟩; simp [Env.has, hres]
      · intro st _ ⟨hv, _⟩
        have hval : value.isValue = true := by grind
        refine ⟨.int (value.get hval + 1), ?_, ?_⟩
        · exact evalExpr_add (evalExpr_nullish_get (e := .var "value") hv hval) (evalExpr_intLit st 1)
        · simp [R_inc_mid, hv]
    · intro res _
      intro st _ hrel
      exact ⟨fun _ hc => by cases stmtEval_skip_iff.mp hc; exact ⟨res, rfl, hrel⟩,
             fun hf => nomatch stmtEval_skip_iff.mp hf⟩
  have h_ret : tsFuncSim (R_inc_mid value) (fun vh r => vh.1 = r.toTSVal)
      (.ret (.var "result")) (fun res => pure res) := by
    apply ts_ret; ts_leaf
  have h_chain := ts_seq_func (hnj := rfl) h_2 h_ret
  have h_chain := ts_seq_func (hnj := rfl) h_1 h_chain
  refine Sim.congr_target ?_ h_chain
  intro _
  cases value <;> simp [incrementNullish, Nullish.isNull, Nullish.isUndefined, Nullish.get, bind, Option.bind, pure]

/-! ## 4. End-to-End Soundness Theorems on TSCore -/

theorem classifyNullish_ts_sound (value : Nullish Int) :
    ¬ FuncFail classifyNullishAST { env := [("value", value.toTSVal)], heap := #[] } ∧
    ∀ vh, FuncRet classifyNullishAST { env := [("value", value.toTSVal)], heap := #[] } vh →
      ∃ res : Int, vh.1 = .int res ∧
        (value.isNull → res = 1) ∧
        (value.isUndefined → res = 2) ∧
        (∀ (_h0 : value.isValue = true), res = value.get (by grind) + 10) := by
  have hvelvet := classifyNullish.spec value
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("value", value.toTSVal)], heap := #[] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (classifyNullish_sim value)
    (by trivial)
    (by simp [R_val, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have ⟨he1, hrest⟩ := prop_meet_elim hpost
  have ⟨he2, he3⟩ := prop_meet_elim hrest
  simp only [Named.mk_eq] at he1 he2 he3
  exact ⟨res, hveq, by simpa using he1, by simpa using he2, by simpa using he3⟩

theorem defaultNullish_ts_sound (value : Nullish Int) (fallback : Int) :
    ¬ FuncFail defaultNullishAST { env := [("value", value.toTSVal), ("fallback", .int fallback)], heap := #[] } ∧
    ∀ vh, FuncRet defaultNullishAST { env := [("value", value.toTSVal), ("fallback", .int fallback)], heap := #[] } vh →
      ∃ res : Int, vh.1 = .int res ∧
        (¬ value.isValue → res = fallback) ∧
        (∀ (_h1 : value.isValue = true), res = value.get (by grind)) := by
  have hvelvet := defaultNullish.spec value fallback
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("value", value.toTSVal), ("fallback", .int fallback)], heap := #[] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (defaultNullish_sim value fallback)
    (by trivial)
    (by simp [R_def, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have ⟨he1, he2⟩ := prop_meet_elim hpost
  simp only [Named.mk_eq] at he1 he2
  exact ⟨res, hveq, by simpa using he1, by simpa using he2⟩

theorem incrementNullish_ts_sound (value : Nullish Int) :
    ¬ FuncFail incrementNullishAST { env := [("value", value.toTSVal)], heap := #[] } ∧
    ∀ vh, FuncRet incrementNullishAST { env := [("value", value.toTSVal)], heap := #[] } vh →
      ∃ res : Nullish Int, vh.1 = res.toTSVal ∧
        (value.isNull → res.isNull) ∧
        (value.isUndefined → res.isUndefined) ∧
        (∀ (_h2 : value.isValue = true),
          match res with | .value v => v == value.get (by grind) + 1 | .null => false | .undefined => false) := by
  have hvelvet := incrementNullish.spec value
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("value", value.toTSVal)], heap := #[] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (incrementNullish_sim value)
    (by trivial)
    (by simp [R_val, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have ⟨he1, hrest⟩ := prop_meet_elim hpost
  have ⟨he2, he3⟩ := prop_meet_elim hrest
  simp only [Named.mk_eq] at he1 he2 he3
  exact ⟨res, hveq, by simpa using he1, by simpa using he2, by simpa using he3⟩

end Generated.Nullish
