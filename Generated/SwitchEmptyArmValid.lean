/-
  REAL LEMMASCRIPT BUG (BUG-02) DISCOVERED & FIXED — `switchEmptyArm`:
  `matchToIfChains` in `LemmaScript/tools/src/transform.ts`

  Source TypeScript:
    type Tag = "a" | "b" | "c";
    export function switchEmptyArm(t: Tag): number {
      let x = 0;
      switch (t) {
        case "a": break;        // empty no-op arm
        default: x = 1; break;
      }
      return x;
    }

  Demonstrates BOTH:
  1. Pre-fix bug (`switchEmptyArm_preFix`): `matchToIfChains` skipped every arm with
     `armBody.length === 0` unconditionally (`if (armBody.length === 0) continue`),
     dropping `case "a": break;` and falling into `default: x = 1;`. Velvet's
     `prove_correct` PROVES THE FALSE POSTCONDITION `res = 1` (even for `t = Tag.a`,
     where JavaScript returns `0`!). `switchEmptyArm_preFix_not_sim` formally refutes
     the buggy lowering in Lean 4.
  2. Post-fix (`switchEmptyArm`): `matchToIfChains` only skips empty arms when
     `elseBranch.length === 0`, and `lean-emit.ts` emits `pure ()` for empty `if`
     branches (`if t = Tag.a then pure () else x := 1`). `switchEmptyArm_sim` +
     `switchEmptyArm_ts_sound` formally certify the fixed lowering against `TSCore`!
-/
import Velvet
import LemmaScriptValidate

namespace Generated.SwitchEmptyArm

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim fixed Velvet definition & proof -/

inductive Tag where
  | a : Tag
  | b : Tag
  | c : Tag
deriving Repr, Inhabited, DecidableEq

set_option velvet.semantics.termination "total"

method switchEmptyArm (t : Tag) returns (res : Int)
  ensures ensures_1: (t = Tag.a → res = 0 : Prop)
  ensures ensures_2: (t ≠ Tag.a → res = 1 : Prop)
  do
    let mut x : Int := 0
    if t = Tag.a then
      pure ()
    else
      x := 1
    return x

prove_correct switchEmptyArm by
  velvet_vcgen [switchEmptyArm] with finish

/-! ## 2. Deep-embedded TSCore AST -/

def Tag.code : Tag → Int
  | .a => 0
  | .b => 1
  | .c => 2

def switchEmptyArmAST : Stmt :=
  (.seq (.letDecl "x" (.intLit 0))
    (.seq
      (.ite (.binop .eq (.var "t") (.intLit 0))
        .skip
        (.assign "x" (.intLit 1)))
      (.ret (.var "x"))))

/-! ## 3. Translation Validation Certificate (Fixed `matchToIfChains` Lowering) -/

abbrev R_in (t : Tag) (st : State) (_ : Unit) : Prop :=
  st.env.get? "t" = some (.int t.code)

theorem switchEmptyArm_sim (t : Tag) :
    tsFuncSim (R_in t) (fun vh r => vh.1 = .int r)
      switchEmptyArmAST (fun _ => switchEmptyArm t) := by
  intro st₀ _ ht
  let st1 := st₀.setEnv "x" (.int 0)
  have hx_init : ∀ r, StmtEval (.letDecl "x" (.intLit 0)) st₀ r → r = .cont st1 := by
    intro r hr; rcases stmtEval_letDecl_iff.mp hr with ⟨v, hv, heq⟩ | ⟨hnone, _⟩
    · cases Option.some.inj hv; exact heq
    · simp [evalExpr] at hnone
  have ht1 : st1.env.get? "t" = some (.int t.code) := by simp [st1, ht]
  have hcond : evalExpr st1 (.binop .eq (.var "t") (.intLit 0)) = some (.bool (decide (t.code = 0))) :=
    evalExpr_eq_int ht1 (evalExpr_intLit st1 0)
  cases t with
  | a =>
    simp only [Tag.code, decide_true] at hcond
    have hite : ∀ r, StmtEval (.ite (.binop .eq (.var "t") (.intLit 0)) .skip (.assign "x" (.intLit 1))) st1 r →
        r = .cont st1 := by
      intro r hr
      rcases stmtEval_ite_elim hr with ⟨_, ht_br⟩ | ⟨hf_br, _⟩ | ⟨hnb, _⟩
      · exact stmtEval_skip_iff.mp ht_br
      · rw [hcond] at hf_br; cases hf_br
      · exact False.elim (hnb true hcond)
    have hval : switchEmptyArm Tag.a = some 0 := rfl
    rw [hval]
    constructor
    · intro ⟨v, h'⟩ ⟨env', hret⟩
      rcases stmtEval_seq_elim hret with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
      · cases hx_init _ h1
        rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
        · cases hite _ h3
          rcases stmtEval_ret_iff.mp h4 with ⟨v', hv', heq⟩ | ⟨_, hne⟩
          · simp [evalExpr, st1] at hv'; subst hv'
            exact ⟨0, rfl, (ExecRes.ret.inj heq).1⟩
          · cases hne
        · cases hite _ h3
        · cases hite _ h3
        · cases hite _ h3
        · cases hite _ h3
      · cases hx_init _ h1
      · cases hx_init _ h1
      · cases hx_init _ h1
      · cases hx_init _ h1
    · intro hfail
      exfalso
      rcases hfail with hf | ⟨_, hc⟩ | ⟨_, hcl⟩ | ⟨_, hb⟩
      · rcases stmtEval_seq_elim hf with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hx_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hite _ h3
            rcases stmtEval_ret_iff.mp h4 with ⟨_, _, hne⟩ | ⟨hnone, _⟩
            · cases hne
            · simp [evalExpr, st1] at hnone
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
      · rcases stmtEval_seq_elim hc with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hx_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hite _ h3; rcases stmtEval_ret_iff.mp h4 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
      · rcases stmtEval_seq_elim hcl with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hx_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hite _ h3; rcases stmtEval_ret_iff.mp h4 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
      · rcases stmtEval_seq_elim hb with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hx_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hite _ h3; rcases stmtEval_ret_iff.mp h4 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
  | b | c =>
    simp only [Tag.code, Int.reduceEq, decide_false] at hcond
    let st2 := st1.setEnv "x" (.int 1)
    have hite : ∀ r, StmtEval (.ite (.binop .eq (.var "t") (.intLit 0)) .skip (.assign "x" (.intLit 1))) st1 r →
        r = .cont st2 := by
      intro r hr
      rcases stmtEval_ite_elim hr with ⟨ht_br, _⟩ | ⟨_, hf_br⟩ | ⟨hnb, _⟩
      · rw [hcond] at ht_br; cases ht_br
      · rcases stmtEval_assign_iff.mp hf_br with ⟨_, v, hv, heq⟩ | ⟨hbad, _⟩
        · cases Option.some.inj hv; exact heq
        · rcases hbad with hh | hnone
          · simp [Env.has, st1] at hh
          · simp [evalExpr] at hnone
      · exact False.elim (hnb false hcond)
    first
      | (have hval : switchEmptyArm Tag.b = some 1 := rfl; rw [hval])
      | (have hval : switchEmptyArm Tag.c = some 1 := rfl; rw [hval])
    constructor
    · intro ⟨v, h'⟩ ⟨env', hret⟩
      rcases stmtEval_seq_elim hret with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
      · cases hx_init _ h1
        rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
        · cases hite _ h3
          rcases stmtEval_ret_iff.mp h4 with ⟨v', hv', heq⟩ | ⟨_, hne⟩
          · simp [evalExpr, st2] at hv'; subst hv'
            exact ⟨1, rfl, (ExecRes.ret.inj heq).1⟩
          · cases hne
        · cases hite _ h3
        · cases hite _ h3
        · cases hite _ h3
        · cases hite _ h3
      · cases hx_init _ h1
      · cases hx_init _ h1
      · cases hx_init _ h1
      · cases hx_init _ h1
    · intro hfail
      exfalso
      rcases hfail with hf | ⟨_, hc⟩ | ⟨_, hcl⟩ | ⟨_, hb⟩
      · rcases stmtEval_seq_elim hf with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hx_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hite _ h3
            rcases stmtEval_ret_iff.mp h4 with ⟨_, _, hne⟩ | ⟨hnone, _⟩
            · cases hne
            · simp [evalExpr, st2] at hnone
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
      · rcases stmtEval_seq_elim hc with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hx_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hite _ h3; rcases stmtEval_ret_iff.mp h4 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
      · rcases stmtEval_seq_elim hcl with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hx_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hite _ h3; rcases stmtEval_ret_iff.mp h4 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
      · rcases stmtEval_seq_elim hb with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hx_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hite _ h3; rcases stmtEval_ret_iff.mp h4 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
          · cases hite _ h3
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1
        · cases hx_init _ h1

/-! ## 4. End-to-End Soundness Theorem on TSCore (Fixed `switchEmptyArm`) -/

theorem switchEmptyArm_ts_sound (t : Tag) :
    ¬ FuncFail switchEmptyArmAST { env := [("t", .int t.code)] } ∧
    ∀ vh, FuncRet switchEmptyArmAST { env := [("t", .int t.code)] } vh →
      ∃ res : Int, vh.1 = .int res ∧
        (t = Tag.a → res = 0) ∧ (t ≠ Tag.a → res = 1) := by
  have hvelvet := switchEmptyArm.spec t
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("t", .int t.code)] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (switchEmptyArm_sim t)
    (by trivial)
    (by simp [R_in, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have ⟨he1, he2⟩ := prop_meet_elim hpost
  simp [Named.mk_eq] at he1 he2
  exact ⟨res, hveq, he1, he2⟩

/-! ## 5. Formal Refutation of LemmaScript's Pre-Fix `matchToIfChains` Bug (BUG-02)!

Pre-fix `matchToIfChains` dropped `case "a": break;` (`armBody.length === 0`),
lowering the whole `switch` to unconditional `x := 1`. Velvet's `prove_correct`
CERTIFIES THE FALSE POSTCONDITION `res = 1` for every `t` (even `Tag.a`, where JS
returns `0`)! `switchEmptyArm_preFix_not_sim` formally proves NO simulation exists. -/

method switchEmptyArm_preFix (t : Tag) returns (res : Int)
  ensures ensures_1: (res = 1 : Prop)
  do
    let mut x : Int := 0
    x := 1
    return x

-- Velvet's verifier CERTIFIES THE FALSE POSTCONDITION `res = 1`!
prove_correct switchEmptyArm_preFix by
  velvet_vcgen [switchEmptyArm_preFix] with finish

/-- Formal proof that LemmaScript's pre-fix `matchToIfChains` lowering of
`switchEmptyArm` is UNSOUND and cannot satisfy `tsFuncSim`! -/
theorem switchEmptyArm_preFix_not_sim :
    ¬ (∀ t,
      tsFuncSim (R_in t) (fun vh r => vh.1 = .int r)
        switchEmptyArmAST (fun _ => switchEmptyArm_preFix t)) := by
  intro hsim
  let st₀ : State := { env := [("t", .int 0)] }
  have hrel : R_in Tag.a st₀ () := by simp [R_in, Tag.code, Env.get?, st₀]
  have hret : FuncRet switchEmptyArmAST st₀ (.int 0, #[]) := by
    refine ⟨[("x", .int 0), ("t", .int 0)], 10, ?_⟩
    rfl
  rcases (hsim Tag.a st₀ () hrel).1 (.int 0, #[]) hret with ⟨res, hvelvet, hveq⟩
  have hpost := triple_option_some (switchEmptyArm_preFix.spec Tag.a) trivial hvelvet
  have h1 : res = 1 := by simpa [Named.mk_eq] using hpost
  subst h1
  cases hveq

end Generated.SwitchEmptyArm
