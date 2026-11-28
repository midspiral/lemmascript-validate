/-
  REAL LEMMASCRIPT BUG (BUG-04) DISCOVERED & FIXED — `switchGuardedBreak`:
  `extract.ts:1887` (`Node.isSwitchStatement` → `stripExitBreaks`) — affects BOTH Dafny & Lean!

  Source TypeScript:
    type Tag = "a" | "b";
    export function switchGuardedBreak(t: Tag, flag: boolean): number {
      let count = 0;
      let i = 0;
      while (i < 2) {
        switch (t) {
          case "a":
            if (flag) break; // exits SWITCH, not while!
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

  Demonstrates BOTH:
  1. Pre-fix bug (`switchGuardedBreak_preFix`): `extract.ts` stripped only top-level
     `break`s, leaving `if flag then break` inside the lowered `switch`, which escaped
     and broke out of the enclosing `while` loop! Both Dafny (`1 verified, 0 errors`)
     and Velvet (`prove_correct`) CERTIFY THE FALSE POSTCONDITION
     `t = Tag.a ∧ flag = true → res = 0` (while JavaScript returns `2`!).
     `switchGuardedBreak_preFix_not_sim` formally refutes the buggy lowering in Lean 4.
  2. Post-fix (`switchGuardedBreak`): `extract.ts` rewrites switch-targeted `break`s
     inside `if` branches into structured `if/else` (`if flag then pure () else count := count + 10`),
     so no `break` escapes to the enclosing loop. `switchGuardedBreak_sim` +
     `switchGuardedBreak_ts_sound` formally certify the fixed lowering against `TSCore`!
-/
import Velvet
import LemmaScriptValidate

namespace Generated.SwitchGuardedBreak

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim fixed Velvet definition & proof -/

inductive Tag where
  | a : Tag
  | b : Tag
deriving Repr, Inhabited, DecidableEq

set_option velvet.semantics.termination "total"

method switchGuardedBreak (t : Tag) (flag : Bool) returns (res : Int)
  ensures ensures_1: (t = Tag.a ∧ flag = true → res = 2 : Prop)
  ensures ensures_2: (t = Tag.a ∧ flag = false → res = 22 : Prop)
  ensures ensures_3: (t = Tag.b → res = 2 : Prop)
  do
    let mut count : Int := 0
    let mut i : Int := 0
    while i < 2
      invariant invariant_1: (0 ≤ i : Prop)
      invariant invariant_2: (i ≤ 2 : Prop)
      invariant invariant_3: (t = Tag.a ∧ flag = true → count = i : Prop)
      invariant invariant_4: (t = Tag.a ∧ flag = false → count = 11 * i : Prop)
      invariant invariant_5: (t = Tag.b → count = i : Prop)
      decreasing (2 - i).toNat
    do
      if t = Tag.a then
        if flag then
          pure ()
        else
          count := count + 10
      count := count + 1
      i := i + 1
    return count

prove_correct switchGuardedBreak by
  velvet_vcgen [switchGuardedBreak] with finish

/-! ## 2. Deep-embedded TSCore AST -/

def Tag.code : Tag → Int
  | .a => 0
  | .b => 1

def switchGuardedBreakAST : Stmt :=
  (.seq (.letDecl "count" (.intLit 0))
    (.seq (.letDecl "i" (.intLit 0))
      (.seq
        (.whileLoop (.binop .lt (.var "i") (.intLit 2))
          (.seq
            (.ite (.binop .eq (.var "t") (.intLit 0))
              (.ite (.var "flag")
                .skip
                (.assign "count" (.binop .add (.var "count") (.intLit 10))))
              .skip)
            (.seq
              (.assign "count" (.binop .add (.var "count") (.intLit 1)))
              (.assign "i" (.binop .add (.var "i") (.intLit 1))))))
        (.ret (.var "count")))))

/-! ## 3. Translation Validation Certificate (Fixed Switch-Break Lowering) -/

abbrev R_in (t : Tag) (flag : Bool) (st : State) (_ : Unit) : Prop :=
  st.env.get? "t" = some (.int t.code) ∧
  st.env.get? "flag" = some (.bool flag)

abbrev R_inv (t : Tag) (flag : Bool) (st : State) (s : Int × Int) : Prop :=
  st.env.get? "t" = some (.int t.code) ∧
  st.env.get? "flag" = some (.bool flag) ∧
  st.env.get? "count" = some (.int s.1) ∧
  st.env.get? "i" = some (.int s.2)

private def stepVal (t : Tag) (flag : Bool) : Int :=
  if t = Tag.a then (if flag then 1 else 11) else 1

private def targetLoopStep (t : Tag) (flag : Bool) (_ : Unit) (s : Int × Int) :
    Option (ForInStep (Int × Int)) :=
  if s.2 < 2 then
    pure (.yield (s.1 + stepVal t flag, s.2 + 1))
  else
    pure (.done s)

private theorem eval_body_step (t : Tag) (flag : Bool) (st : State) (cnt i : Int)
    (ht : st.env.get? "t" = some (.int t.code))
    (hfl : st.env.get? "flag" = some (.bool flag))
    (hcnt : st.env.get? "count" = some (.int cnt))
    (hi : st.env.get? "i" = some (.int i)) :
    let body : Stmt := (.seq
      (.ite (.binop .eq (.var "t") (.intLit 0))
        (.ite (.var "flag")
          .skip
          (.assign "count" (.binop .add (.var "count") (.intLit 10))))
        .skip)
      (.seq
        (.assign "count" (.binop .add (.var "count") (.intLit 1)))
        (.assign "i" (.binop .add (.var "i") (.intLit 1)))))
    ∀ r, StmtEval body st r →
      ∃ st', r = .cont st' ∧ R_inv t flag st' (cnt + stepVal t flag, i + 1) := by
  intro body r hr
  have hcond_t : evalExpr st (.binop .eq (.var "t") (.intLit 0)) = some (.bool (decide (t.code = 0))) :=
    evalExpr_eq_int ht (evalExpr_intLit st 0)
  have hsw : ∀ r1, StmtEval (.ite (.binop .eq (.var "t") (.intLit 0))
      (.ite (.var "flag") .skip (.assign "count" (.binop .add (.var "count") (.intLit 10)))) .skip) st r1 →
      ∃ st1, r1 = .cont st1 ∧
        st1.env.get? "t" = some (.int t.code) ∧
        st1.env.get? "flag" = some (.bool flag) ∧
        st1.env.get? "count" = some (.int (if t = Tag.a ∧ !flag then cnt + 10 else cnt)) ∧
        st1.env.get? "i" = some (.int i) := by
    intro r1 hr1
    cases t with
    | a =>
      simp only [Tag.code, decide_true] at hcond_t
      rcases stmtEval_ite_elim hr1 with ⟨_, ht1⟩ | ⟨hf1, _⟩ | ⟨hnb, _⟩
      · cases flag with
        | true =>
          rcases stmtEval_ite_elim ht1 with ⟨_, ht2⟩ | ⟨hf2, _⟩ | ⟨hnb2, _⟩
          · cases stmtEval_skip_iff.mp ht2
            exact ⟨st, rfl, ht, hfl, by simpa using hcnt, hi⟩
          · rw [evalExpr_var, hfl] at hf2; cases hf2
          · exact False.elim (hnb2 true (by rw [evalExpr_var, hfl]))
        | false =>
          rcases stmtEval_ite_elim ht1 with ⟨ht2, _⟩ | ⟨_, hf2⟩ | ⟨hnb2, _⟩
          · rw [evalExpr_var, hfl] at ht2; cases ht2
          · rcases stmtEval_assign_iff.mp hf2 with ⟨_, v, hv, heq⟩ | ⟨hbad, _⟩
            · have hv_ev : evalExpr st (.binop .add (.var "count") (.intLit 10)) = some (.int (cnt + 10)) :=
                evalExpr_add (e1 := .var "count") (e2 := .intLit 10) hcnt rfl
              rw [hv_ev] at hv; cases Option.some.inj hv
              refine ⟨st.setEnv "count" (.int (cnt + 10)), heq, ?_, ?_, ?_, ?_⟩
              · simp [ht]
              · simp [hfl]
              · simp
              · simp [hi]
            · rcases hbad with hh | hnone
              · simp [Env.has, hcnt] at hh
              · have hv_ev : evalExpr st (.binop .add (.var "count") (.intLit 10)) = some (.int (cnt + 10)) :=
                  evalExpr_add (e1 := .var "count") (e2 := .intLit 10) hcnt rfl
                rw [hv_ev] at hnone; cases hnone
          · exact False.elim (hnb2 false (by rw [evalExpr_var, hfl]))
      · rw [hcond_t] at hf1; cases hf1
      · exact False.elim (hnb true hcond_t)
    | b =>
      simp only [Tag.code, Int.reduceEq, decide_false] at hcond_t
      rcases stmtEval_ite_elim hr1 with ⟨ht1, _⟩ | ⟨_, hf1⟩ | ⟨hnb, _⟩
      · rw [hcond_t] at ht1; cases ht1
      · cases stmtEval_skip_iff.mp hf1
        exact ⟨st, rfl, ht, hfl, by simpa using hcnt, hi⟩
      · exact False.elim (hnb false hcond_t)
  rcases stmtEval_seq_elim hr with ⟨st1, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
  · rcases hsw _ h1 with ⟨st1', hEq, ht1, hfl1, hcnt1, hi1⟩
    cases hEq
    rcases stmtEval_seq_elim h2 with ⟨st2, ha, hb⟩ | ⟨_, ha, _⟩ | ⟨_, ha, _⟩ | ⟨_, _, ha, _⟩ | ⟨ha, _⟩
    · rcases stmtEval_assign_iff.mp ha with ⟨_, v, hv, heq_a⟩ | ⟨hbad, _⟩
      · have hv_ev := evalExpr_add (e1 := .var "count") (e2 := .intLit 1) hcnt1 rfl
        rw [hv_ev] at hv; cases Option.some.inj hv; cases heq_a
        let st2' := st1.setEnv "count" (.int ((if t = Tag.a ∧ !flag then cnt + 10 else cnt) + 1))
        have hi2 : st2'.env.get? "i" = some (.int i) := by simp [st2', hi1]
        rcases stmtEval_assign_iff.mp hb with ⟨_, v2, hv2, heq_b⟩ | ⟨hbad2, _⟩
        · have hv2_ev := evalExpr_add (e1 := .var "i") (e2 := .intLit 1) hi2 rfl
          rw [hv2_ev] at hv2; cases Option.some.inj hv2
          have hstep_eq : (if t = Tag.a ∧ !flag then cnt + 10 else cnt) + 1 = cnt + stepVal t flag := by
            cases t <;> cases flag <;> simp [stepVal] <;> omega
          refine ⟨st2'.setEnv "i" (.int (i + 1)), heq_b, ?_, ?_, ?_, ?_⟩
          · simp [st2', ht1]
          · simp [st2', hfl1]
          · simp [st2']; simpa using hstep_eq
          · simp
        · rcases hbad2 with hh | hnone
          · simp [Env.has, hi1] at hh
          · have hv2_ev := evalExpr_add (e1 := .var "i") (e2 := .intLit 1) hi2 rfl
            rw [hv2_ev] at hnone; cases hnone
      · rcases hbad with hh | hnone
        · simp [Env.has, hcnt1] at hh
        · have hv_ev := evalExpr_add (e1 := .var "count") (e2 := .intLit 1) hcnt1 rfl
          rw [hv_ev] at hnone; cases hnone
    · rcases stmtEval_assign_iff.mp ha with ⟨_, _, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
    · rcases stmtEval_assign_iff.mp ha with ⟨_, _, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
    · rcases stmtEval_assign_iff.mp ha with ⟨_, _, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
    · rcases stmtEval_assign_iff.mp ha with ⟨_, _, _, hne⟩ | ⟨hbad, _⟩
      · cases hne
      · rcases hbad with hh | hnone
        · simp [Env.has, hcnt1] at hh
        · have hv_ev := evalExpr_add (e1 := .var "count") (e2 := .intLit 1) hcnt1 rfl
          rw [hv_ev] at hnone; cases hnone
  · rcases hsw _ h1 with ⟨_, hEq, _⟩; cases hEq
  · rcases hsw _ h1 with ⟨_, hEq, _⟩; cases hEq
  · rcases hsw _ h1 with ⟨_, hEq, _⟩; cases hEq
  · rcases hsw _ h1 with ⟨_, hEq, _⟩; cases hEq

theorem switchGuardedBreak_sim (t : Tag) (flag : Bool) :
    tsFuncSim (R_in t flag) (fun vh r => vh.1 = .int r)
      switchGuardedBreakAST (fun _ => switchGuardedBreak t flag) := by
  let body : Stmt := (.seq
    (.ite (.binop .eq (.var "t") (.intLit 0))
      (.ite (.var "flag")
        .skip
        (.assign "count" (.binop .add (.var "count") (.intLit 10))))
      .skip)
    (.seq
      (.assign "count" (.binop .add (.var "count") (.intLit 1)))
      (.assign "i" (.binop .add (.var "i") (.intLit 1)))))
  have hloop : Sim (R_inv t flag) (R_inv t flag)
      (StmtCont (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body))
      (fun st => StmtFail (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st ∨
        (∃ v st', StmtEval (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st (.ret v st')) ∨
        (∃ st', StmtEval (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st (.contLoop st')) ∨
        (∃ st', StmtEval (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st (.brk st')))
      (fun s => Loop.Gadget.whileLoopTotal s (targetLoopStep t flag)
        (fun _ => True) (fun _ => True) (fun _ => ⟨`m, none, 0⟩)) := by
    have hstep : Sim (R_inv t flag) (fun (x : State ⊕ State) (y : ForInStep (Int × Int)) =>
        match x, y with
        | .inl st', .yield s' => R_inv t flag st' s'
        | .inr st', .done s' => R_inv t flag st' s'
        | _, _ => False)
        (fun st res => match res with
          | .inl st' => evalExpr st (.binop .lt (.var "i") (.intLit 2)) = some (.bool true) ∧ StmtCont body st st'
          | .inr st' => evalExpr st (.binop .lt (.var "i") (.intLit 2)) = some (.bool false) ∧ st' = st)
        (fun st => (∀ b, evalExpr st (.binop .lt (.var "i") (.intLit 2)) ≠ some (.bool b)) ∨
          (evalExpr st (.binop .lt (.var "i") (.intLit 2)) = some (.bool true) ∧
            (StmtFail body st ∨ (∃ v st', StmtEval body st (.ret v st')) ∨
             (∃ st', StmtEval body st (.contLoop st')) ∨ (∃ st', StmtEval body st (.brk st')))))
        (targetLoopStep t flag ()) := by
      intro st ⟨cnt, i⟩ ⟨ht, hfl, hcnt, hi⟩
      have hcond : evalExpr st (.binop .lt (.var "i") (.intLit 2)) = some (.bool (decide (i < 2))) := by
        simp [evalExpr, hi]
      unfold targetLoopStep
      by_cases hlt : i < 2
      · simp only [hlt, decide_true] at hcond
        simp only [hlt, ↓reduceIte]
        constructor
        · rintro (st' | st') hsucc
          · rcases eval_body_step t flag st cnt i ht hfl hcnt hi _ hsucc.2 with ⟨st'', heq, hrel'⟩
            cases heq
            exact ⟨.yield (cnt + stepVal t flag, i + 1), rfl, hrel'⟩
          · rw [hcond] at hsucc; cases hsucc.1
        · intro hfail
          rcases hfail with hnb | ⟨_, hf | ⟨_, _, hret⟩ | ⟨_, hcl⟩ | ⟨_, hbk⟩⟩
          · exact False.elim (hnb true hcond)
          · rcases eval_body_step t flag st cnt i ht hfl hcnt hi _ hf with ⟨_, hne, _⟩; cases hne
          · rcases eval_body_step t flag st cnt i ht hfl hcnt hi _ hret with ⟨_, hne, _⟩; cases hne
          · rcases eval_body_step t flag st cnt i ht hfl hcnt hi _ hcl with ⟨_, hne, _⟩; cases hne
          · rcases eval_body_step t flag st cnt i ht hfl hcnt hi _ hbk with ⟨_, hne, _⟩; cases hne
      · simp only [hlt, decide_false] at hcond
        simp only [hlt, ↓reduceIte]
        constructor
        · rintro (st' | st') hsucc
          · rw [hcond] at hsucc; cases hsucc.1
          · rw [hsucc.2]; exact ⟨.done (cnt, i), rfl, ⟨ht, hfl, hcnt, hi⟩⟩
        · intro hfail
          rcases hfail with hnb | ⟨ht_c, _⟩
          · exact False.elim (hnb false hcond)
          · rw [hcond] at ht_c; cases ht_c
    have hwl := Sim.whileLoopTotal
      (R_inv := R_inv t flag) (R_done := R_inv t flag)
      (StepYield := fun st st' => evalExpr st (.binop .lt (.var "i") (.intLit 2)) = some (.bool true) ∧ StmtCont body st st')
      (StepDone := fun st st' => evalExpr st (.binop .lt (.var "i") (.intLit 2)) = some (.bool false) ∧ st' = st)
      (StepFail := fun st => (∀ b, evalExpr st (.binop .lt (.var "i") (.intLit 2)) ≠ some (.bool b)) ∨
        (evalExpr st (.binop .lt (.var "i") (.intLit 2)) = some (.bool true) ∧
          (StmtFail body st ∨ (∃ v st', StmtEval body st (.ret v st')) ∨
           (∃ st', StmtEval body st (.contLoop st')) ∨ (∃ st', StmtEval body st (.brk st')))))
      (LoopSucc := fun n st st' => evalStmt n (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st = some (.cont st'))
      (LoopFail := fun n st =>
        evalStmt n (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st = some .fail ∨
        (∃ v st', evalStmt n (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st = some (.ret v st')) ∨
        (∃ st', evalStmt n (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st = some (.contLoop st')) ∨
        (∃ st', evalStmt n (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st = some (.brk st')))
      (body_tgt := targetLoopStep t flag)
      (inv_v := fun _ => True) (done_v := fun _ => True) (meas_v := fun _ => ⟨`m, none, 0⟩)
      (by
        intro st s hrel
        have ⟨hs, hf⟩ := hstep st s hrel
        constructor
        · rintro (st' | st') hsucc
          · rcases hs (.inl st') hsucc with ⟨res, hres, hrel'⟩
            cases res with | done _ => exact False.elim hrel' | yield s' => exact ⟨.yield s', hres, hrel'⟩
          · rcases hs (.inr st') hsucc with ⟨res, hres, hrel'⟩
            cases res with | yield _ => exact False.elim hrel' | done s' => exact ⟨.done s', hres, hrel'⟩
        · exact hf)
      (by intro _ _ h; simp [evalStmt] at h)
      (by
        intro n st st' h
        have hbody_no_cl_brk : ∀ st0 st1, ¬ StmtEval body st0 (.contLoop st1) ∧ ¬ StmtEval body st0 (.brk st1) := by
          intro st0 st1
          constructor <;> intro hbad <;> (
            rcases stmtEval_seq_elim hbad with ⟨_, _, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
            · rcases stmtEval_seq_elim h2 with ⟨_, _, hb2⟩ | ⟨_, ha2, _⟩ | ⟨_, ha2, _⟩ | ⟨_, _, _, hne2⟩ | ⟨_, hne2⟩
              · rcases stmtEval_assign_iff.mp hb2 with ⟨_, _, _, hne3⟩ | ⟨_, hne3⟩ <;> cases hne3
              · rcases stmtEval_assign_iff.mp ha2 with ⟨_, _, _, hne3⟩ | ⟨_, hne3⟩ <;> cases hne3
              · rcases stmtEval_assign_iff.mp ha2 with ⟨_, _, _, hne3⟩ | ⟨_, hne3⟩ <;> cases hne3
              · cases hne2
              · cases hne2
            · rcases stmtEval_ite_elim h1 with ⟨_, ht1⟩ | ⟨_, hf1⟩ | ⟨_, hne2⟩
              · rcases stmtEval_ite_elim ht1 with ⟨_, ht2⟩ | ⟨_, hf2⟩ | ⟨_, hne3⟩
                · cases stmtEval_skip_iff.mp ht2
                · rcases stmtEval_assign_iff.mp hf2 with ⟨_, _, _, hne4⟩ | ⟨_, hne4⟩ <;> cases hne4
                · cases hne3
              · cases stmtEval_skip_iff.mp hf1
              · cases hne2
            · rcases stmtEval_ite_elim h1 with ⟨_, ht1⟩ | ⟨_, hf1⟩ | ⟨_, hne2⟩
              · rcases stmtEval_ite_elim ht1 with ⟨_, ht2⟩ | ⟨_, hf2⟩ | ⟨_, hne3⟩
                · cases stmtEval_skip_iff.mp ht2
                · rcases stmtEval_assign_iff.mp hf2 with ⟨_, _, _, hne4⟩ | ⟨_, hne4⟩ <;> cases hne4
                · cases hne3
              · cases stmtEval_skip_iff.mp hf1
              · cases hne2
            · cases hne
            · cases hne)
        simp only [evalStmt] at h
        cases hc : evalExpr st (.binop .lt (.var "i") (.intLit 2)) with
        | none => simp [hc] at h
        | some v =>
          cases v with
          | int _ | null | undefined | arrRef _ => simp [hc] at h
          | bool b =>
            cases b with
            | false => simp only [hc] at h; exact Or.inl ⟨rfl, (ExecRes.cont.inj (Option.some.inj h)).symm⟩
            | true =>
              simp only [hc] at h
              cases hb : evalStmt n body st with
              | none => simp [hb] at h
              | some rb =>
                simp only [hb] at h
                cases rb with
                | cont st1 => exact Or.inr ⟨st1, ⟨rfl, ⟨n, hb⟩⟩, h⟩
                | contLoop st1 => exact False.elim ((hbody_no_cl_brk st st1).1 ⟨n, hb⟩)
                | brk st1 => exact False.elim ((hbody_no_cl_brk st st1).2 ⟨n, hb⟩)
                | ret _ _ | fail => simp at h)
      (by intro _ h; rcases h with h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [evalStmt] at h)
      (by
        intro n st h
        rcases h with h | ⟨v_r, st_r, h⟩ | ⟨st_cl, h⟩ | ⟨st_bk, h⟩
        · simp only [evalStmt] at h
          cases hc : evalExpr st (.binop .lt (.var "i") (.intLit 2)) with
          | none => exact Or.inl (Or.inl fun _ h' => by cases h')
          | some v =>
            cases v with
            | int _ | null | undefined | arrRef _ => exact Or.inl (Or.inl fun _ h' => by cases h')
            | bool b =>
              cases b with
              | false => simp [hc] at h
              | true =>
                simp only [hc] at h
                cases hb : evalStmt n body st with
                | none => simp [hb] at h
                | some rb =>
                  simp only [hb] at h
                  cases rb with
                  | cont st1 => exact Or.inr ⟨st1, ⟨rfl, ⟨n, hb⟩⟩, Or.inl h⟩
                  | contLoop st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨st1, ⟨n, hb⟩⟩))⟩)
                  | brk st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨st1, ⟨n, hb⟩⟩))⟩)
                  | ret v1 st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl ⟨v1, st1, ⟨n, hb⟩⟩)⟩)
                  | fail => exact Or.inl (Or.inr ⟨rfl, Or.inl ⟨n, hb⟩⟩)
        · simp only [evalStmt] at h
          cases hc : evalExpr st (.binop .lt (.var "i") (.intLit 2)) with
          | none => simp [hc] at h
          | some v =>
            cases v with
            | int _ | null | undefined | arrRef _ => simp [hc] at h
            | bool b =>
              cases b with
              | false => simp [hc] at h
              | true =>
                simp only [hc] at h
                cases hb : evalStmt n body st with
                | none => simp [hb] at h
                | some rb =>
                  simp only [hb] at h
                  cases rb with
                  | cont st1 => exact Or.inr ⟨st1, ⟨rfl, ⟨n, hb⟩⟩, Or.inr (Or.inl ⟨v_r, st_r, h⟩)⟩
                  | contLoop st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨st1, ⟨n, hb⟩⟩))⟩)
                  | brk st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨st1, ⟨n, hb⟩⟩))⟩)
                  | ret v1 st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl ⟨v1, st1, ⟨n, hb⟩⟩)⟩)
                  | fail => simp at h
        · simp only [evalStmt] at h
          cases hc : evalExpr st (.binop .lt (.var "i") (.intLit 2)) with
          | none => simp [hc] at h
          | some v =>
            cases v with
            | int _ | null | undefined | arrRef _ => simp [hc] at h
            | bool b =>
              cases b with
              | false => simp [hc] at h
              | true =>
                simp only [hc] at h
                cases hb : evalStmt n body st with
                | none => simp [hb] at h
                | some rb =>
                  simp only [hb] at h
                  cases rb with
                  | cont st1 => exact Or.inr ⟨st1, ⟨rfl, ⟨n, hb⟩⟩, Or.inr (Or.inr (Or.inl ⟨st_cl, h⟩))⟩
                  | contLoop st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨st1, ⟨n, hb⟩⟩))⟩)
                  | brk st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨st1, ⟨n, hb⟩⟩))⟩)
                  | ret v1 st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl ⟨v1, st1, ⟨n, hb⟩⟩)⟩)
                  | fail => simp at h
        · simp only [evalStmt] at h
          cases hc : evalExpr st (.binop .lt (.var "i") (.intLit 2)) with
          | none => simp [hc] at h
          | some v =>
            cases v with
            | int _ | null | undefined | arrRef _ => simp [hc] at h
            | bool b =>
              cases b with
              | false => simp [hc] at h
              | true =>
                simp only [hc] at h
                cases hb : evalStmt n body st with
                | none => simp [hb] at h
                | some rb =>
                  simp only [hb] at h
                  cases rb with
                  | cont st1 => exact Or.inr ⟨st1, ⟨rfl, ⟨n, hb⟩⟩, Or.inr (Or.inr (Or.inr ⟨st_bk, h⟩))⟩
                  | contLoop st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨st1, ⟨n, hb⟩⟩))⟩)
                  | brk st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨st1, ⟨n, hb⟩⟩))⟩)
                  | ret v1 st1 => exact Or.inl (Or.inr ⟨rfl, Or.inr (Or.inl ⟨v1, st1, ⟨n, hb⟩⟩)⟩)
                  | fail => simp at h)
    intro st s hrel
    have ⟨hs, hf⟩ := hwl st s hrel
    refine ⟨hs, ?_⟩
    intro hfail
    apply hf
    rcases hfail with ⟨n, h1⟩ | ⟨v, st', n, h2⟩ | ⟨st', n, h3⟩ | ⟨st', n, h4⟩
    · exact ⟨n, Or.inl h1⟩
    · exact ⟨n, Or.inr (Or.inl ⟨v, st', h2⟩)⟩
    · exact ⟨n, Or.inr (Or.inr (Or.inl ⟨st', h3⟩))⟩
    · exact ⟨n, Or.inr (Or.inr (Or.inr ⟨st', h4⟩))⟩
  intro st₀ _ ⟨ht₀, hfl₀⟩
  let st1 := st₀.setEnv "count" (.int 0)
  let st2 := st1.setEnv "i" (.int 0)
  have hrel2 : R_inv t flag st2 (0, 0) :=
    ⟨by simp [st2, st1, ht₀], by simp [st2, st1, hfl₀], by simp [st2, st1], by simp [st2]⟩
  have ⟨hls, hlf⟩ := hloop st2 (0, 0) hrel2
  have hcnt_init : ∀ r, StmtEval (.letDecl "count" (.intLit 0)) st₀ r → r = .cont st1 := by
    intro r hr; rcases stmtEval_letDecl_iff.mp hr with ⟨v, hv, heq⟩ | ⟨hnone, _⟩
    · cases Option.some.inj hv; exact heq
    · simp [evalExpr] at hnone
  have hi_init : ∀ r, StmtEval (.letDecl "i" (.intLit 0)) st1 r → r = .cont st2 := by
    intro r hr; rcases stmtEval_letDecl_iff.mp hr with ⟨v, hv, heq⟩ | ⟨hnone, _⟩
    · cases Option.some.inj hv; exact heq
    · simp [evalExpr] at hnone
  have htarget_eq : switchGuardedBreak t flag =
      (Loop.Gadget.whileLoopTotal (0, 0) (targetLoopStep t flag)
        (fun _ => True) (fun _ => True) (fun _ => ⟨`m, none, 0⟩) >>= fun s => pure s.1) := by
    unfold switchGuardedBreak Loop.Gadget.whileLoopTotal
    simp only [bind, Option.bind, pure]
    apply congrArg (fun f => Option.bind (forIn Lean.Loop.mk (0, 0) f) _)
    funext _ ⟨cnt, i⟩
    unfold targetLoopStep stepVal
    by_cases hlt : i < 2
    · simp only [hlt, ↓reduceIte]
      cases t <;> cases flag <;> simp <;> omega
    · simp [hlt]
  rw [htarget_eq]
  constructor
  · intro ⟨v, h'⟩ ⟨env', hret⟩
    rcases stmtEval_seq_elim hret with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
    · cases hcnt_init _ h1
      rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
      · cases hi_init _ h3
        rcases stmtEval_seq_elim h4 with ⟨st_end, hwl, hret2⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, hwl, _⟩ | ⟨_, hne⟩
        · rcases hls st_end hwl with ⟨s_end, hwl_eq, _, _, hcnt_end, _⟩
          rcases stmtEval_ret_iff.mp hret2 with ⟨v', hv', heq⟩ | ⟨_, hne⟩
          · rw [evalExpr_var, hcnt_end] at hv'; cases Option.some.inj hv'
            exact ⟨s_end.1, by simp [hwl_eq], (ExecRes.ret.inj heq).1⟩
          · cases hne
        · cases hne
        · cases hne
        · exact False.elim (noRet_of_hasNoRet (s := .whileLoop (.binop .lt (.var "i") (.intLit 2)) body) rfl st2 _ _ hwl)
        · cases hne
      · cases hi_init _ h3
      · cases hi_init _ h3
      · cases hi_init _ h3
      · cases hi_init _ h3
    · cases hcnt_init _ h1
    · cases hcnt_init _ h1
    · cases hcnt_init _ h1
    · cases hcnt_init _ h1
  · intro hfail
    have hwl_fail : StmtFail (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st2 ∨
        (∃ v st', StmtEval (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st2 (.ret v st')) ∨
        (∃ st', StmtEval (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st2 (.contLoop st')) ∨
        (∃ st', StmtEval (.whileLoop (.binop .lt (.var "i") (.intLit 2)) body) st2 (.brk st')) := by
      rcases hfail with hf | ⟨_, hc⟩ | ⟨_, hcl⟩ | ⟨_, hbk⟩
      · rcases stmtEval_seq_elim hf with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hcnt_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hi_init _ h3
            rcases stmtEval_seq_elim h4 with ⟨st_end, hwl, hret2⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨hwl, _⟩
            · rcases hls st_end hwl with ⟨_, _, _, _, hcnt_end, _⟩
              rcases stmtEval_ret_iff.mp hret2 with ⟨_, _, hne⟩ | ⟨hnone, _⟩
              · cases hne
              · rw [evalExpr_var, hcnt_end] at hnone; cases hnone
            · cases hne
            · cases hne
            · cases hne
            · exact Or.inl hwl
          · cases hi_init _ h3
          · cases hi_init _ h3
          · cases hi_init _ h3
          · cases hi_init _ h3
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
      · rcases stmtEval_seq_elim hc with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hcnt_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hi_init _ h3
            rcases stmtEval_seq_elim h4 with ⟨_, _, hret2⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
            · rcases stmtEval_ret_iff.mp hret2 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
            · cases hne
            · cases hne
            · cases hne
            · cases hne
          · cases hi_init _ h3
          · cases hi_init _ h3
          · cases hi_init _ h3
          · cases hi_init _ h3
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
      · rcases stmtEval_seq_elim hcl with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hcnt_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hi_init _ h3
            rcases stmtEval_seq_elim h4 with ⟨_, _, hret2⟩ | ⟨st_end, hwl, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
            · rcases stmtEval_ret_iff.mp hret2 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
            · exact Or.inr (Or.inr (Or.inl ⟨st_end, hwl⟩))
            · cases hne
            · cases hne
            · cases hne
          · cases hi_init _ h3
          · cases hi_init _ h3
          · cases hi_init _ h3
          · cases hi_init _ h3
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
      · rcases stmtEval_seq_elim hbk with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hcnt_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, h3, h4⟩ | ⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩
          · cases hi_init _ h3
            rcases stmtEval_seq_elim h4 with ⟨_, _, hret2⟩ | ⟨_, _, hne⟩ | ⟨st_end, hwl, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
            · rcases stmtEval_ret_iff.mp hret2 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
            · cases hne
            · exact Or.inr (Or.inr (Or.inr ⟨st_end, hwl⟩))
            · cases hne
            · cases hne
          · cases hi_init _ h3
          · cases hi_init _ h3
          · cases hi_init _ h3
          · cases hi_init _ h3
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
        · cases hcnt_init _ h1
    simp [hlf hwl_fail]

/-! ## 4. End-to-End Soundness Theorem on TSCore (Fixed `switchGuardedBreak`) -/

theorem switchGuardedBreak_ts_sound (t : Tag) (flag : Bool) :
    ¬ FuncFail switchGuardedBreakAST { env := [("t", .int t.code), ("flag", .bool flag)] } ∧
    ∀ vh, FuncRet switchGuardedBreakAST { env := [("t", .int t.code), ("flag", .bool flag)] } vh →
      ∃ res : Int, vh.1 = .int res ∧
        (t = Tag.a ∧ flag = true → res = 2) ∧
        (t = Tag.a ∧ flag = false → res = 22) ∧
        (t = Tag.b → res = 2) := by
  have hvelvet := switchGuardedBreak.spec t flag
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("t", .int t.code), ("flag", .bool flag)] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (switchGuardedBreak_sim t flag)
    (by trivial)
    (by simp [R_in, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have ⟨he1, hrest⟩ := prop_meet_elim hpost
  have ⟨he2, he3⟩ := prop_meet_elim hrest
  simp [Named.mk_eq] at he1 he2 he3
  exact ⟨res, hveq, fun ⟨ha, hf⟩ => he1 ha hf, fun ⟨ha, hf⟩ => he2 ha hf, he3⟩

/-! ## 5. Formal Refutation of Pre-Fix `extract.ts` Guarded-Break Bug (BUG-04)!

Pre-fix `extract.ts:1887` left `if flag then break` inside the lowered `switch`,
breaking out of the enclosing `while` loop on iteration 0. Both Dafny (`1 verified,
0 errors`) and Velvet (`prove_correct`) CERTIFY THE FALSE POSTCONDITION
`t = Tag.a ∧ flag = true → res = 0` (while JavaScript returns `2`)! -/

method switchGuardedBreak_preFix (t : Tag) (flag : Bool) returns (res : Int)
  ensures ensures_1: (t = Tag.a ∧ flag = true → res = 0 : Prop)
  do
    let mut count : Int := 0
    let mut i : Int := 0
    while i < 2
      invariant invariant_1: (0 ≤ i : Prop)
      invariant invariant_2: (i ≤ 2 : Prop)
      invariant invariant_3: (t = Tag.a ∧ flag = true → count = 0 : Prop)
      decreasing (2 - i).toNat
      done_with (true : Prop)
    do
      if t = Tag.a then
        if flag then
          break
        count := count + 10
      count := count + 1
      i := i + 1
    return count

-- Velvet's verifier CERTIFIES THE FALSE POSTCONDITION `t = Tag.a ∧ flag = true → res = 0`!
prove_correct switchGuardedBreak_preFix by
  velvet_vcgen [switchGuardedBreak_preFix] with finish

/-- Formal proof that LemmaScript's pre-fix `switch` guarded-`break` lowering
is UNSOUND and cannot satisfy `tsFuncSim`! -/
theorem switchGuardedBreak_preFix_not_sim :
    ¬ (∀ t flag,
      tsFuncSim (R_in t flag) (fun vh r => vh.1 = .int r)
        switchGuardedBreakAST (fun _ => switchGuardedBreak_preFix t flag)) := by
  intro hsim
  let st₀ : State := { env := [("t", .int 0), ("flag", .bool true)] }
  have hrel : R_in Tag.a true st₀ () := by simp [R_in, Tag.code, Env.get?, st₀]
  have hret : FuncRet switchGuardedBreakAST st₀ (.int 2, #[]) := by
    refine ⟨[("i", .int 2), ("count", .int 2), ("i", .int 1), ("count", .int 1),
             ("i", .int 0), ("count", .int 0), ("t", .int 0), ("flag", .bool true)], 30, ?_⟩
    rfl
  rcases (hsim Tag.a true st₀ () hrel).1 (.int 2, #[]) hret with ⟨res, hvelvet, hveq⟩
  have hpost := triple_option_some (switchGuardedBreak_preFix.spec Tag.a true) trivial hvelvet
  have h0 : res = 0 := by simpa [Named.mk_eq] using hpost
  subst h0
  cases hveq

end Generated.SwitchGuardedBreak
