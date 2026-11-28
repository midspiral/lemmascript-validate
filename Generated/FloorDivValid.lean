/-
  REAL LEMMASCRIPT BUG (BUG-03) DISCOVERED & FIXED — `floorDiv`:
  `Math.floor(a / b)` on Lean in `LemmaScript/tools/src/transform.ts`

  Source TypeScript:
    export function floorDiv(a: number, b: number): number {
      //@ verify
      //@ requires b !== 0
      return Math.floor(a / b);
    }

  Demonstrates BOTH:
  1. Pre-fix bug (`floorDiv_preFix`): `transform.ts` assumed Lean's `/` on `Int`
     is floor division and emitted `return a / b` (`Int.ediv`, Euclidean division).
     For `a = 7, b = -2`, Lean computes `(7 : Int) / (-2) = -3` and Velvet's
     `prove_correct` CERTIFIES THE FALSE POSTCONDITION `a = 7 ∧ b = -2 → res = -3`
     (while JavaScript `Math.floor(7 / -2)` returns `-4`!).
     `floorDiv_preFix_not_sim` formally refutes the buggy lowering in Lean 4.
  2. Post-fix (`floorDiv`): `transform.ts` emits `JSFloorDiv` → `Int.fdiv a b` on
     Lean whenever the divisor is not statically non-negative (`Nat` or positive
     literal). `floorDiv_sim` + `floorDiv_ts_sound` formally certify the fixed
     lowering against `TSCore` for ALL `a : Int`, `b ≠ 0`!
-/
import Velvet
import LemmaScriptValidate

namespace Generated.FloorDiv

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim fixed Velvet definition & proof -/

set_option velvet.semantics.termination "total"

method floorDiv (a : Int) (b : Int) returns (res : Int)
  requires require_1: (b ≠ 0 : Prop)
  ensures ensures_1: (res = Int.fdiv a b : Prop)
  do
    return Int.fdiv a b

prove_correct floorDiv by
  velvet_vcgen [floorDiv] with finish

/-! ## 2. Deep-embedded TSCore AST -/

def floorDivAST : Stmt :=
  (.ret (.binop .floorDiv (.var "a") (.var "b")))

/-! ## 3. Translation Validation Certificate (Fixed `Int.fdiv` Lowering) -/

abbrev R_in (a b : Int) (st : State) (_ : Unit) : Prop :=
  st.env.get? "a" = some (.int a) ∧
  st.env.get? "b" = some (.int b)

theorem floorDiv_sim (a b : Int) (hb : b ≠ 0) :
    tsFuncSim (R_in a b) (fun vh r => vh.1 = .int r)
      floorDivAST (fun _ => floorDiv a b) := by
  intro st₀ _ ⟨ha, hb_env⟩
  have hne : (b == 0) = false := beq_false_of_ne hb
  have hev : evalExpr st₀ (.binop .floorDiv (.var "a") (.var "b")) = some (.int (Int.fdiv a b)) := by
    simp [evalExpr, ha, hb_env, hne]
  have hval : floorDiv a b = some (Int.fdiv a b) := rfl
  rw [hval]
  constructor
  · intro ⟨v, h'⟩ ⟨env', hret⟩
    rcases stmtEval_ret_iff.mp hret with ⟨v', hv', heq⟩ | ⟨_, hne_r⟩
    · rw [hev] at hv'; cases Option.some.inj hv'
      exact ⟨Int.fdiv a b, rfl, (ExecRes.ret.inj heq).1⟩
    · cases hne_r
  · intro hfail
    exfalso
    rcases hfail with hf | ⟨_, hc⟩ | ⟨_, hcl⟩ | ⟨_, hbk⟩
    · rcases stmtEval_ret_iff.mp hf with ⟨_, _, hne_r⟩ | ⟨hnone, _⟩
      · cases hne_r
      · rw [hev] at hnone; cases hnone
    · rcases stmtEval_ret_iff.mp hc with ⟨_, _, hne_r⟩ | ⟨_, hne_r⟩ <;> cases hne_r
    · rcases stmtEval_ret_iff.mp hcl with ⟨_, _, hne_r⟩ | ⟨_, hne_r⟩ <;> cases hne_r
    · rcases stmtEval_ret_iff.mp hbk with ⟨_, _, hne_r⟩ | ⟨_, hne_r⟩ <;> cases hne_r

/-! ## 4. End-to-End Soundness Theorem on TSCore (Fixed `floorDiv`) -/

theorem floorDiv_ts_sound (a b : Int) (hb : b ≠ 0) :
    ¬ FuncFail floorDivAST { env := [("a", .int a), ("b", .int b)] } ∧
    ∀ vh, FuncRet floorDivAST { env := [("a", .int a), ("b", .int b)] } vh →
      ∃ res : Int, vh.1 = .int res ∧ res = Int.fdiv a b := by
  have hvelvet := floorDiv.spec a b
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("a", .int a), ("b", .int b)] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (floorDiv_sim a b hb)
    (by simp [Named.mk_eq, hb])
    (by simp [R_in, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have he1 : res = Int.fdiv a b := by simpa [Named.mk_eq] using hpost
  exact ⟨res, hveq, he1⟩

/-! ## 5. Formal Refutation of LemmaScript's Pre-Fix `Math.floor(a / b)` Bug (BUG-03)!

Pre-fix lowering emitted Lean's native `/` (`Int.ediv`). For `a = 7, b = -2`,
Velvet's `prove_correct` CERTIFIES THE FALSE POSTCONDITION `res = -3` (while
JavaScript `Math.floor(7 / -2)` returns `-4`)! -/

method floorDiv_preFix (a : Int) (b : Int) returns (res : Int)
  requires require_1: (b ≠ 0 : Prop)
  ensures ensures_1: (a = 7 ∧ b = -2 → res = -3 : Prop)
  do
    return a / b

-- Velvet's verifier CERTIFIES THE FALSE POSTCONDITION `a = 7 ∧ b = -2 → res = -3`!
prove_correct floorDiv_preFix by
  velvet_vcgen [floorDiv_preFix]
  rintro ⟨rfl, rfl⟩
  decide

/-- Formal proof that LemmaScript's pre-fix `a / b` (`Int.ediv`) lowering of
`Math.floor(a / b)` is UNSOUND and cannot satisfy `tsFuncSim`! -/
theorem floorDiv_preFix_not_sim :
    ¬ (∀ a b, b ≠ 0 →
      tsFuncSim (R_in a b) (fun vh r => vh.1 = .int r)
        floorDivAST (fun _ => floorDiv_preFix a b)) := by
  intro hsim
  let st₀ : State := { env := [("a", .int 7), ("b", .int (-2))] }
  have hrel : R_in 7 (-2) st₀ () := by simp [R_in, Env.get?, st₀]
  have hret : FuncRet floorDivAST st₀ (.int (-4), #[]) := by
    refine ⟨[("a", .int 7), ("b", .int (-2))], 5, ?_⟩
    rfl
  rcases (hsim 7 (-2) (by decide) st₀ () hrel).1 (.int (-4), #[]) hret with ⟨res, hvelvet, hveq⟩
  have hpost := triple_option_some (floorDiv_preFix.spec 7 (-2)) (by simp [Named.mk_eq]) hvelvet
  have h3 : res = -3 := by simpa [Named.mk_eq] using hpost
  subst h3
  cases hveq

end Generated.FloorDiv
