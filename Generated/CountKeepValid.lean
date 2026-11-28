/-
  REAL LEMMASCRIPT BUG DISCOVERED & FIXED — `countKeep` (`forContinue.ts`):
  `eliminateReturnInLoops` in `LemmaScript/tools/src/transform.ts`

  Source: `countKeep` in ../LemmaScript/examples/forContinue.ts
  Target: `countKeep` in ../LemmaScript/examples/forContinue.def.lean + .proof.lean

  Demonstrates BOTH:
  1. Pre-fix bug (`countKeep_preFix`): LemmaScript previously hoisted
     `let mut _loopRet : Int := count` BEFORE the loop and emitted `return _loopRet`
     after the loop. On all-`keep` arrays (`#[⟨.keep⟩, ⟨.keep⟩]`), Velvet's
     `prove_correct` PROVES THE FALSE POSTCONDITION `res = 0` (while JS returns `2`!).
     `countKeep_preFix_not_sim` formally refutes the buggy lowering in Lean 4.
  2. Post-fix (`countKeep` with `_loopRet : Option Int := none` + guarded post-loop
     `if h__loopRet : (_loopRet).isSome = true then ... else return count`):
     `countKeep_sim` + `countKeep_ts_sound` formally certify the fixed lowering
     against `TSCore`!
-/
import Velvet
import LemmaScriptValidate

namespace Generated.CountKeep

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim fixed Velvet definitions & proof from LemmaScript -/

inductive Kind where
  | keep : Kind
  | skip : Kind
  | stop : Kind
deriving Repr, Inhabited, DecidableEq

structure Item where
  kind : Kind
deriving Repr, Inhabited, DecidableEq

set_option velvet.semantics.termination "total"

method countKeep (items : Array Item) returns (res : Int)
  ensures ensures_1: (0 ≤ res : Prop)
  ensures ensures_2: (res ≤ items.size : Prop)
  do
    let mut count : Int := 0
    let mut i : Nat := 0
    let mut _loopRet : Option Int := none
    while i < items.size
      invariant invariant_1: (0 ≤ i : Prop)
      invariant invariant_2: (i ≤ items.size : Prop)
      invariant invariant_3: (0 ≤ count : Prop)
      invariant invariant_4: (count ≤ i : Prop)
      invariant invariant_5: (∀ (_h0 : (_loopRet.isSome) = true), 0 ≤ ((_loopRet).get (by grind)) : Prop)
      invariant invariant_6: (∀ (_h1 : (_loopRet.isSome) = true), ((_loopRet).get (by grind)) ≤ items.size : Prop)
      decreasing items.size - i
      done_with (true : Prop)
    do
      if (items[i]!).kind = Kind.skip then
        i := i + 1
        continue
      else if (items[i]!).kind = Kind.stop then
        _loopRet := some count
        break
      count := count + 1
      i := i + 1
    if h__loopRet : (_loopRet).isSome = true then
      let _loopRet_val := (_loopRet).get h__loopRet
      return _loopRet_val
    else
      return count

prove_correct countKeep by
  velvet_vcgen [countKeep] with finish

/-! ## 2. Deep-embedded TSCore AST (directly from `countKeep` in `forContinue.ts`) -/

def Kind.code : Kind → Int
  | .keep => 0
  | .skip => 1
  | .stop => 2

def encodeItems (items : Array Item) : Array Int :=
  items.map (fun it => it.kind.code)

@[simp] theorem encodeItems_size (items : Array Item) :
    (encodeItems items).size = items.size := by
  simp [encodeItems]

theorem encodeItems_getElem! {items : Array Item} {i : Nat} (hlt : i < items.size) :
    (encodeItems items)[i]! = items[i]!.kind.code := by
  have h1 : (encodeItems items)[i]! = (encodeItems items)[i]'(by simpa using hlt) :=
    getElem!_pos (encodeItems items) i (by simpa using hlt)
  have h2 : items[i]! = items[i] := getElem!_pos items i hlt
  rw [h1, h2]
  simp [encodeItems]

def countKeepBody : Stmt :=
  (.seq
    (.ite (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 1))
      .continueStmt
      (.ite (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 2))
        (.ret (.var "count"))
        .skip))
    (.assign "count" (.binop .add (.var "count") (.intLit 1))))

def countKeepUpd : Stmt :=
  (.assign "i" (.binop .add (.var "i") (.intLit 1)))

def countKeepCond : Expr :=
  (.binop .lt (.var "i") (.arrLen (.var "items")))

def countKeepAST : Stmt :=
  (.seq (.letDecl "count" (.intLit 0))
    (.seq
      (.forLoop (.letDecl "i" (.intLit 0)) countKeepCond countKeepUpd countKeepBody)
      (.ret (.var "count"))))

private theorem countKeepBody_noBrk (st st' : State) : ¬ StmtEval countKeepBody st (.brk st') := by
  intro h
  rcases stmtEval_seq_elim h with ⟨_, _, h2⟩ | ⟨_, _, hne⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
  · rcases stmtEval_assign_iff.mp h2 with ⟨_, _, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
  · cases hne
  · rcases stmtEval_ite_elim h1 with ⟨_, ht⟩ | ⟨_, he⟩ | ⟨_, hne⟩
    · cases stmtEval_continue_iff.mp ht
    · rcases stmtEval_ite_elim he with ⟨_, ht2⟩ | ⟨_, he2⟩ | ⟨_, hne⟩
      · rcases stmtEval_ret_iff.mp ht2 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
      · cases stmtEval_skip_iff.mp he2
      · cases hne
    · cases hne
  · cases hne
  · cases hne

/-! ## 3. Translation Validation Certificate (Fixed `Option Int` Lowering) -/

abbrev LoopState := Int × Nat × Option Int

abbrev R_in (items : Array Item) (st : State) (_ : Unit) : Prop :=
  st.env.get? "items" = some (.arrRef 0) ∧
  st.heap[0]? = some (encodeItems items)

abbrev R_inv (items : Array Item) (st : State) (s : LoopState) : Prop :=
  st.env.get? "items" = some (.arrRef 0) ∧
  st.heap[0]? = some (encodeItems items) ∧
  st.env.get? "count" = some (.int s.1) ∧
  st.env.get? "i" = some (.int ↑s.2.1) ∧
  s.2.1 ≤ items.size ∧
  s.2.2 = none

/-- Post-loop relation: either normal loop exit (`_loopRet = none`, fallthrough `count`)
or early `return` from inside the loop (`_loopRet = some v`). -/
def R_afterLoop (st_or_ret : State ⊕ (Val × Heap)) (s : LoopState) : Prop :=
  match st_or_ret with
  | .inl st => s.2.2 = none ∧ st.env.get? "count" = some (.int s.1)
  | .inr vh => ∃ v, s.2.2 = some v ∧ vh.1 = .int v

private def countKeepTargetStep (items : Array Item) (_ : Unit) (s : LoopState) :
    Option (ForInStep LoopState) :=
  if s.2.1 < items.size then
    if (items[s.2.1]!).kind = Kind.skip then
      pure (.yield (s.1, s.2.1 + 1, s.2.2))
    else if (items[s.2.1]!).kind = Kind.stop then
      pure (.done (s.1, s.2.1, some s.1))
    else
      pure (.yield (s.1 + 1, s.2.1 + 1, s.2.2))
  else
    pure (.done s)

private def R_step (items : Array Item) :
    (State ⊕ (State ⊕ (Val × Heap))) → ForInStep LoopState → Prop
  | .inl st', .yield s' => R_inv items st' s'
  | .inr out, .done s' => R_afterLoop out s'
  | _, _ => False

theorem countKeep_sim (items : Array Item) :
    tsFuncSim (R_in items) (fun vh r => vh.1 = .int r)
      countKeepAST (fun _ => countKeep items) := by
  let TailOut (n : Nat) (st : State) (out : State ⊕ (Val × Heap)) : Prop :=
    match out with
    | .inl st' => evalForTail n countKeepCond countKeepUpd countKeepBody st = some (.cont st')
    | .inr vh => ∃ env', evalForTail n countKeepCond countKeepUpd countKeepBody st = some (.ret vh.1 ⟨env', vh.2⟩)
  let TailFail (n : Nat) (st : State) : Prop :=
    evalForTail n countKeepCond countKeepUpd countKeepBody st = some .fail ∨
    (∃ st', evalForTail n countKeepCond countKeepUpd countKeepBody st = some (.contLoop st')) ∨
    (∃ st', evalForTail n countKeepCond countKeepUpd countKeepBody st = some (.brk st'))
  let StepYield (st st' : State) : Prop :=
    evalExpr st countKeepCond = some (.bool true) ∧ ForBodyYield countKeepBody countKeepUpd st st'
  let StepDone (st : State) (out : State ⊕ (Val × Heap)) : Prop :=
    match out with
    | .inl st' => evalExpr st countKeepCond = some (.bool false) ∧ st' = st
    | .inr vh => evalExpr st countKeepCond = some (.bool true) ∧
        ∃ env', StmtEval countKeepBody st (.ret vh.1 ⟨env', vh.2⟩)
  let StepFail (st : State) : Prop :=
    (∀ b, evalExpr st countKeepCond ≠ some (.bool b)) ∨
    (evalExpr st countKeepCond = some (.bool true) ∧
      (ForBodyFail countKeepBody countKeepUpd st ∨ (∃ st', StmtBrk countKeepBody st st')))
  have hstep : Sim (R_inv items) (R_step items)
      (fun st res => match res with | .inl st' => StepYield st st' | .inr out => StepDone st out)
      StepFail (countKeepTargetStep items ()) := by
    intro st ⟨cnt, i, retOpt⟩ ⟨hitems, hheap, hcnt, hi, hle, hopt⟩
    have hcond_ev : evalExpr st countKeepCond = some (.bool (decide (i < items.size))) := by
      have ha : evalExpr st (.var "items") = some (.arrRef 0) := hitems
      have hlen : evalExpr st (.arrLen (.var "items")) = some (.int ↑(encodeItems items).size) :=
        evalExpr_arrLen ha hheap
      rw [encodeItems_size] at hlen
      exact evalExpr_lt_nat (e1 := .var "i") (e2 := .arrLen (.var "items")) hi hlen
    unfold countKeepTargetStep
    by_cases hlt : i < items.size
    · simp only [hlt, decide_true] at hcond_ev
      simp only [hlt, ↓reduceIte]
      have hidx_ev : evalExpr st (.arrIdx (.var "items") (.var "i")) = some (.int (items[i]!).kind.code) := by
        have h := evalExpr_arrIdx_nat (arrE := .var "items") (idxE := .var "i") hitems hheap hi (by simpa using hlt)
        rwa [encodeItems_getElem! hlt] at h
      cases hk : (items[i]!).kind with
      | skip =>
        simp only [↓reduceIte]
        have hcond1 : evalExpr st (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 1)) = some (.bool true) := by
          simpa [hk, Kind.code] using evalExpr_eq_int hidx_ev (evalExpr_intLit st 1)
        have hbody_only : ∀ r, StmtEval countKeepBody st r → r = .contLoop st := by
          intro r hr
          rcases stmtEval_seq_elim hr with ⟨_, h1, _⟩ | ⟨_, h1, heq⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
          · rcases stmtEval_ite_elim h1 with ⟨_, ht⟩ | ⟨hf, _⟩ | ⟨hnb, _⟩
            · cases stmtEval_continue_iff.mp ht
            · rw [hcond1] at hf; cases hf
            · exact False.elim (hnb true hcond1)
          · rcases stmtEval_ite_elim h1 with ⟨_, ht⟩ | ⟨hf, _⟩ | ⟨hnb, _⟩
            · cases stmtEval_continue_iff.mp ht; exact heq
            · rw [hcond1] at hf; cases hf
            · exact False.elim (hnb true hcond1)
          · rcases stmtEval_ite_elim h1 with ⟨_, ht⟩ | ⟨hf, _⟩ | ⟨hnb, _⟩
            · cases stmtEval_continue_iff.mp ht
            · rw [hcond1] at hf; cases hf
            · exact False.elim (hnb true hcond1)
          · rcases stmtEval_ite_elim h1 with ⟨_, ht⟩ | ⟨hf, _⟩ | ⟨hnb, _⟩
            · cases stmtEval_continue_iff.mp ht
            · rw [hcond1] at hf; cases hf
            · exact False.elim (hnb true hcond1)
          · rcases stmtEval_ite_elim h1 with ⟨_, ht⟩ | ⟨hf, _⟩ | ⟨hnb, _⟩
            · cases stmtEval_continue_iff.mp ht
            · rw [hcond1] at hf; cases hf
            · exact False.elim (hnb true hcond1)
        have hupd_only : ∀ r, StmtEval countKeepUpd st r → r = .cont (st.setEnv "i" (.int ↑(i + 1))) := by
          intro r hr
          rcases stmtEval_assign_iff.mp hr with ⟨_, v, hv, heq⟩ | ⟨hbad, _⟩
          · have hv_ev : evalExpr st (.binop .add (.var "i") (.intLit 1)) = some (.int ↑(i + 1)) :=
              evalExpr_add_nat (e1 := .var "i") (e2 := .intLit 1) hi rfl
            rw [hv_ev] at hv; cases Option.some.inj hv; exact heq
          · rcases hbad with hh | hnone
            · simp [Env.has, hi] at hh
            · have hv_ev : evalExpr st (.binop .add (.var "i") (.intLit 1)) = some (.int ↑(i + 1)) :=
                evalExpr_add_nat (e1 := .var "i") (e2 := .intLit 1) hi rfl
              rw [hv_ev] at hnone; cases hnone
        constructor
        · rintro (st' | (st' | vh)) hsucc
          · rcases hsucc with ⟨_, st1, hc | hcl, hu⟩
            · cases hbody_only _ hc
            · cases hbody_only _ hcl
              cases hupd_only _ hu
              refine ⟨.yield (cnt, i + 1, retOpt), rfl, ?_⟩
              exact ⟨by simp [hitems], hheap, by simp [hcnt], by simp, by dsimp only; omega, hopt⟩
          · dsimp only [StepDone] at hsucc; rw [hcond_ev] at hsucc; cases hsucc.1
          · rcases hsucc with ⟨_, env', hret⟩
            cases hbody_only _ hret
        · intro hfail
          rcases hfail with hnb | ⟨_, (hbf | ⟨st1, hc | hcl, huf⟩) | ⟨st1, hbrk⟩⟩
          · exact False.elim (hnb true hcond_ev)
          · cases hbody_only _ hbf
          · cases hbody_only _ hc
          · cases hbody_only _ hcl
            rcases huf with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
            · cases hupd_only _ h1
            · cases hupd_only _ h2
            · cases hupd_only _ h3
          · cases hbody_only _ hbrk
      | stop =>
        simp only [reduceCtorEq, ↓reduceIte]
        have hcond1 : evalExpr st (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 1)) = some (.bool false) := by
          simpa [hk, Kind.code] using evalExpr_eq_int hidx_ev (evalExpr_intLit st 1)
        have hcond2 : evalExpr st (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 2)) = some (.bool true) := by
          simpa [hk, Kind.code] using evalExpr_eq_int hidx_ev (evalExpr_intLit st 2)
        have hbody_only : ∀ r, StmtEval countKeepBody st r → r = .ret (.int cnt) st := by
          intro r hr
          have hite_only : ∀ r1, StmtEval (.ite (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 1))
              .continueStmt (.ite (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 2))
                (.ret (.var "count")) .skip)) st r1 → r1 = .ret (.int cnt) st := by
            intro r1 hr1
            rcases stmtEval_ite_elim hr1 with ⟨ht, _⟩ | ⟨_, he⟩ | ⟨hnb, _⟩
            · rw [hcond1] at ht; cases ht
            · rcases stmtEval_ite_elim he with ⟨_, ht2⟩ | ⟨hf2, _⟩ | ⟨hnb2, _⟩
              · rcases stmtEval_ret_iff.mp ht2 with ⟨v, hv, heq⟩ | ⟨hnone, _⟩
                · rw [evalExpr_var, hcnt] at hv; cases Option.some.inj hv; exact heq
                · rw [evalExpr_var, hcnt] at hnone; cases hnone
              · rw [hcond2] at hf2; cases hf2
              · exact False.elim (hnb2 true hcond2)
            · exact False.elim (hnb false hcond1)
          rcases stmtEval_seq_elim hr with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, heq⟩ | ⟨h1, _⟩
          · cases hite_only _ h1
          · cases hite_only _ h1
          · cases hite_only _ h1
          · cases hite_only _ h1; exact heq
          · cases hite_only _ h1
        constructor
        · rintro (st' | (st' | vh)) hsucc
          · rcases hsucc with ⟨_, _, hc | hcl, _⟩
            · cases hbody_only _ hc
            · cases hbody_only _ hcl
          · dsimp only [StepDone] at hsucc; rw [hcond_ev] at hsucc; cases hsucc.1
          · rcases hsucc with ⟨_, env', hret⟩
            have hEq := hbody_only _ hret
            exact ⟨.done (cnt, i, some cnt), rfl, ⟨cnt, rfl, (ExecRes.ret.inj hEq).1⟩⟩
        · intro hfail
          rcases hfail with hnb | ⟨_, (hbf | ⟨_, hc | hcl, _⟩) | ⟨_, hbrk⟩⟩
          · exact False.elim (hnb true hcond_ev)
          · cases hbody_only _ hbf
          · cases hbody_only _ hc
          · cases hbody_only _ hcl
          · cases hbody_only _ hbrk
      | keep =>
        simp only [reduceCtorEq, ↓reduceIte]
        have hcond1 : evalExpr st (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 1)) = some (.bool false) := by
          simpa [hk, Kind.code] using evalExpr_eq_int hidx_ev (evalExpr_intLit st 1)
        have hcond2 : evalExpr st (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 2)) = some (.bool false) := by
          simpa [hk, Kind.code] using evalExpr_eq_int hidx_ev (evalExpr_intLit st 2)
        have hbody_only : ∀ r, StmtEval countKeepBody st r → r = .cont (st.setEnv "count" (.int (cnt + 1))) := by
          intro r hr
          have hite_only : ∀ r1, StmtEval (.ite (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 1))
              .continueStmt (.ite (.binop .eq (.arrIdx (.var "items") (.var "i")) (.intLit 2))
                (.ret (.var "count")) .skip)) st r1 → r1 = .cont st := by
            intro r1 hr1
            rcases stmtEval_ite_elim hr1 with ⟨ht, _⟩ | ⟨_, he⟩ | ⟨hnb, _⟩
            · rw [hcond1] at ht; cases ht
            · rcases stmtEval_ite_elim he with ⟨ht2, _⟩ | ⟨_, he2⟩ | ⟨hnb2, _⟩
              · rw [hcond2] at ht2; cases ht2
              · exact stmtEval_skip_iff.mp he2
              · exact False.elim (hnb2 false hcond2)
            · exact False.elim (hnb false hcond1)
          rcases stmtEval_seq_elim hr with ⟨st1, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
          · cases hite_only _ h1
            rcases stmtEval_assign_iff.mp h2 with ⟨_, v, hv, heq⟩ | ⟨hbad, _⟩
            · have hv_ev : evalExpr st (.binop .add (.var "count") (.intLit 1)) = some (.int (cnt + 1)) :=
                evalExpr_add (e1 := .var "count") (e2 := .intLit 1) hcnt rfl
              rw [hv_ev] at hv; cases Option.some.inj hv; exact heq
            · rcases hbad with hh | hnone
              · simp [Env.has, hcnt] at hh
              · have hv_ev : evalExpr st (.binop .add (.var "count") (.intLit 1)) = some (.int (cnt + 1)) :=
                  evalExpr_add (e1 := .var "count") (e2 := .intLit 1) hcnt rfl
                rw [hv_ev] at hnone; cases hnone
          · cases hite_only _ h1
          · cases hite_only _ h1
          · cases hite_only _ h1
          · cases hite_only _ h1
        let st1 := st.setEnv "count" (.int (cnt + 1))
        have hi1 : st1.env.get? "i" = some (.int ↑i) := by simp [st1, hi]
        have hupd_only : ∀ r, StmtEval countKeepUpd st1 r → r = .cont (st1.setEnv "i" (.int ↑(i + 1))) := by
          intro r hr
          rcases stmtEval_assign_iff.mp hr with ⟨_, v, hv, heq⟩ | ⟨hbad, _⟩
          · have hv_ev : evalExpr st1 (.binop .add (.var "i") (.intLit 1)) = some (.int ↑(i + 1)) :=
              evalExpr_add_nat (e1 := .var "i") (e2 := .intLit 1) hi1 rfl
            rw [hv_ev] at hv; cases Option.some.inj hv; exact heq
          · rcases hbad with hh | hnone
            · simp [Env.has, hi1] at hh
            · have hv_ev : evalExpr st1 (.binop .add (.var "i") (.intLit 1)) = some (.int ↑(i + 1)) :=
                evalExpr_add_nat (e1 := .var "i") (e2 := .intLit 1) hi1 rfl
              rw [hv_ev] at hnone; cases hnone
        constructor
        · rintro (st' | (st' | vh)) hsucc
          · rcases hsucc with ⟨_, st_m, hc | hcl, hu⟩
            · cases hbody_only _ hc
              cases hupd_only _ hu
              refine ⟨.yield (cnt + 1, i + 1, retOpt), rfl, ?_⟩
              exact ⟨by simp [st1, hitems], hheap, by simp [st1], by simp, by dsimp only; omega, hopt⟩
            · cases hbody_only _ hcl
          · dsimp only [StepDone] at hsucc; rw [hcond_ev] at hsucc; cases hsucc.1
          · rcases hsucc with ⟨_, env', hret⟩
            cases hbody_only _ hret
        · intro hfail
          rcases hfail with hnb | ⟨_, (hbf | ⟨st_m, hc | hcl, huf⟩) | ⟨_, hbrk⟩⟩
          · exact False.elim (hnb true hcond_ev)
          · cases hbody_only _ hbf
          · cases hbody_only _ hc
            rcases huf with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
            · cases hupd_only _ h1
            · cases hupd_only _ h2
            · cases hupd_only _ h3
          · cases hbody_only _ hcl
          · cases hbody_only _ hbrk
    · -- Loop exit (`¬ i < items.size`)
      simp only [hlt, decide_false] at hcond_ev
      simp only [hlt, ↓reduceIte]
      constructor
      · rintro (st' | (st' | vh)) hsucc
        · dsimp only [StepYield] at hsucc; rw [hcond_ev] at hsucc; cases hsucc.1
        · rcases hsucc with ⟨_, heq⟩; rw [heq]
          exact ⟨.done (cnt, i, retOpt), rfl, ⟨hopt, hcnt⟩⟩
        · dsimp only [StepDone] at hsucc; rw [hcond_ev] at hsucc; cases hsucc.1
      · intro hfail
        rcases hfail with hnb | ⟨ht, _⟩
        · exact False.elim (hnb false hcond_ev)
        · rw [hcond_ev] at ht; cases ht
  -- Lift single-step simulation to the whole `while` loop via `Sim.whileLoopTotal`
  have hloop : Sim (R_inv items) R_afterLoop
      (fun st out => ∃ n, TailOut n st out)
      (fun st => ∃ n, TailFail n st)
      (fun s => Loop.Gadget.whileLoopTotal s (countKeepTargetStep items)
        (fun _ => True) (fun _ => True) (fun _ => ⟨`m, none, 0⟩)) := by
    let R_inv' (x : State ⊕ (Val × Heap)) (s : LoopState) : Prop :=
      match x with | .inl st => R_inv items st s | .inr _ => False
    let StepYield' (x y : State ⊕ (Val × Heap)) : Prop :=
      match x, y with | .inl st, .inl st' => StepYield st st' | _, _ => False
    let StepDone' (x y : State ⊕ (Val × Heap)) : Prop :=
      match x with | .inl st => StepDone st y | .inr _ => False
    let StepFail' (x : State ⊕ (Val × Heap)) : Prop :=
      match x with | .inl st => StepFail st | .inr _ => False
    let LoopSucc' (n : Nat) (x y : State ⊕ (Val × Heap)) : Prop :=
      match x with | .inl st => TailOut n st y | .inr _ => False
    let LoopFail' (n : Nat) (x : State ⊕ (Val × Heap)) : Prop :=
      match x with | .inl st => TailFail n st | .inr _ => False
    have hwl := Sim.whileLoopTotal
      (R_inv := R_inv') (R_done := R_afterLoop)
      (StepYield := StepYield') (StepDone := StepDone') (StepFail := StepFail')
      (LoopSucc := LoopSucc') (LoopFail := LoopFail')
      (body_tgt := countKeepTargetStep items)
      (inv_v := fun _ => True) (done_v := fun _ => True) (meas_v := fun _ => ⟨`m, none, 0⟩)
      (by
        intro x s hr
        cases x with
        | inr _ => exact False.elim hr
        | inl st =>
          have ⟨hs, hf⟩ := hstep st s hr
          constructor
          · rintro (y | y) hy
            · cases y with
              | inr _ => exact False.elim hy
              | inl st' =>
                rcases hs (.inl st') hy with ⟨res, hres, hrel_res⟩
                cases res with
                | done _ => exact False.elim hrel_res
                | yield s' => exact ⟨.yield s', hres, hrel_res⟩
            · rcases hs (.inr y) hy with ⟨res, hres, hrel_res⟩
              cases res with
              | yield _ => exact False.elim hrel_res
              | done s' => exact ⟨.done s', hres, hrel_res⟩
          · exact hf)
      (by intro x y h; cases x with | inr _ => exact h | inl st => cases y with | inl _ => simp [LoopSucc', TailOut, evalForTail] at h | inr _ => rcases h with ⟨_, h⟩; simp [evalForTail] at h)
      (by
        intro n x y h
        cases x with
        | inr _ => exact False.elim h
        | inl st =>
          cases y with
          | inl st' =>
            simp only [LoopSucc', TailOut, evalForTail] at h
            cases hc : evalExpr st countKeepCond with
            | none => simp [hc] at h
            | some v =>
              cases v with
              | int _ | null | undefined | arrRef _ => simp [hc] at h
              | bool b =>
                cases b with
                | false =>
                  simp only [hc] at h
                  exact Or.inl ⟨hc, (ExecRes.cont.inj (Option.some.inj h)).symm⟩
                | true =>
                  simp only [hc] at h
                  cases hb : evalStmt n countKeepBody st with
                  | none => simp [hb] at h
                  | some rb =>
                    simp only [hb] at h
                    cases rb with
                    | cont st1 =>
                      cases hu : evalStmt n countKeepUpd st1 with
                      | none => simp [hu] at h
                      | some ru =>
                        simp only [hu] at h
                        cases ru with
                        | cont st2 => exact Or.inr ⟨.inl st2, ⟨hc, ⟨st1, Or.inl ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, h⟩
                        | contLoop _ | brk _ | ret _ _ | fail => simp at h
                    | contLoop st1 =>
                      cases hu : evalStmt n countKeepUpd st1 with
                      | none => simp [hu] at h
                      | some ru =>
                        simp only [hu] at h
                        cases ru with
                        | cont st2 => exact Or.inr ⟨.inl st2, ⟨hc, ⟨st1, Or.inr ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, h⟩
                        | contLoop _ | brk _ | ret _ _ | fail => simp at h
                    | brk st_b => exact False.elim (countKeepBody_noBrk st st_b ⟨n, hb⟩)
                    | ret _ _ | fail => simp at h
          | inr vh =>
            rcases h with ⟨env', h⟩
            simp only [evalForTail] at h
            cases hc : evalExpr st countKeepCond with
            | none => simp [hc] at h
            | some v =>
              cases v with
              | int _ | null | undefined | arrRef _ => simp [hc] at h
              | bool b =>
                cases b with
                | false => simp [hc] at h
                | true =>
                  simp only [hc] at h
                  cases hb : evalStmt n countKeepBody st with
                  | none => simp [hb] at h
                  | some rb =>
                    simp only [hb] at h
                    cases rb with
                    | cont st1 =>
                      cases hu : evalStmt n countKeepUpd st1 with
                      | none => simp [hu] at h
                      | some ru =>
                        simp only [hu] at h
                        cases ru with
                        | cont st2 => exact Or.inr ⟨.inl st2, ⟨hc, ⟨st1, Or.inl ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, ⟨env', h⟩⟩
                        | ret v2 st2 => exact False.elim (noRet_of_hasNoRet (s := countKeepUpd) rfl st1 v2 st2 ⟨n, hu⟩)
                        | contLoop _ | brk _ | fail => simp at h
                    | contLoop st1 =>
                      cases hu : evalStmt n countKeepUpd st1 with
                      | none => simp [hu] at h
                      | some ru =>
                        simp only [hu] at h
                        cases ru with
                        | cont st2 => exact Or.inr ⟨.inl st2, ⟨hc, ⟨st1, Or.inr ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, ⟨env', h⟩⟩
                        | ret v2 st2 => exact False.elim (noRet_of_hasNoRet (s := countKeepUpd) rfl st1 v2 st2 ⟨n, hu⟩)
                        | contLoop _ | brk _ | fail => simp at h
                    | ret v1 st1 =>
                      have hEq := Option.some.inj h
                      cases hEq
                      exact Or.inl ⟨hc, ⟨env', ⟨n, hb⟩⟩⟩
                    | brk _ | fail => simp at h)
      (by intro x h; cases x with | inr _ => exact h | inl st => rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [evalForTail] at h)
      (by
        intro n x h
        cases x with
        | inr _ => exact False.elim h
        | inl st =>
          rcases h with h | ⟨st_cl, h⟩ | ⟨st_bk, h⟩
          · simp only [evalForTail] at h
            cases hc : evalExpr st countKeepCond with
            | none => exact Or.inl (Or.inl fun _ h' => by rw [hc] at h'; cases h')
            | some v =>
              cases v with
              | int _ | null | undefined | arrRef _ =>
                exact Or.inl (Or.inl fun _ h' => by rw [hc] at h'; cases h')
              | bool b =>
                cases b with
                | false => simp [hc] at h
                | true =>
                  simp only [hc] at h
                  cases hb : evalStmt n countKeepBody st with
                  | none => simp [hb] at h
                  | some rb =>
                    simp only [hb] at h
                    cases rb with
                    | cont st1 =>
                      cases hu : evalStmt n countKeepUpd st1 with
                      | none => simp [hu] at h
                      | some ru =>
                        simp only [hu] at h
                        cases ru with
                        | cont st2 => exact Or.inr ⟨.inl st2, ⟨hc, ⟨st1, Or.inl ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, Or.inl h⟩
                        | contLoop st2 => exact Or.inl (Or.inr ⟨hc, Or.inl (Or.inr ⟨st1, Or.inl ⟨n, hb⟩, Or.inr (Or.inl ⟨st2, ⟨n, hu⟩⟩)⟩)⟩)
                        | brk st2 => exact Or.inl (Or.inr ⟨hc, Or.inl (Or.inr ⟨st1, Or.inl ⟨n, hb⟩, Or.inr (Or.inr ⟨st2, ⟨n, hu⟩⟩)⟩)⟩)
                        | ret _ _ => simp at h
                        | fail => exact Or.inl (Or.inr ⟨hc, Or.inl (Or.inr ⟨st1, Or.inl ⟨n, hb⟩, Or.inl ⟨n, hu⟩⟩)⟩)
                    | contLoop st1 =>
                      cases hu : evalStmt n countKeepUpd st1 with
                      | none => simp [hu] at h
                      | some ru =>
                        simp only [hu] at h
                        cases ru with
                        | cont st2 => exact Or.inr ⟨.inl st2, ⟨hc, ⟨st1, Or.inr ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, Or.inl h⟩
                        | contLoop st2 => exact Or.inl (Or.inr ⟨hc, Or.inl (Or.inr ⟨st1, Or.inr ⟨n, hb⟩, Or.inr (Or.inl ⟨st2, ⟨n, hu⟩⟩)⟩)⟩)
                        | brk st2 => exact Or.inl (Or.inr ⟨hc, Or.inl (Or.inr ⟨st1, Or.inr ⟨n, hb⟩, Or.inr (Or.inr ⟨st2, ⟨n, hu⟩⟩)⟩)⟩)
                        | ret _ _ => simp at h
                        | fail => exact Or.inl (Or.inr ⟨hc, Or.inl (Or.inr ⟨st1, Or.inr ⟨n, hb⟩, Or.inl ⟨n, hu⟩⟩)⟩)
                    | brk _ | ret _ _ => simp at h
                    | fail => exact Or.inl (Or.inr ⟨hc, Or.inl (Or.inl ⟨n, hb⟩)⟩)
          · exact False.elim (by
              have haux : ∀ m st0, evalForTail m countKeepCond countKeepUpd countKeepBody st0 ≠ some (.contLoop st_cl) := by
                intro m; induction m with
                | zero => intro _ he; simp [evalForTail] at he
                | succ m' ihm =>
                  intro st0 he; simp only [evalForTail] at he
                  cases hc : evalExpr st0 countKeepCond with
                  | none => simp [hc] at he
                  | some val =>
                    cases val with
                    | bool bl =>
                      cases bl
                      · simp [hc] at he
                      · simp only [hc] at he
                        cases hb : evalStmt m' countKeepBody st0 with
                        | none => simp [hb] at he
                        | some rb =>
                          simp only [hb] at he
                          cases rb with
                          | cont st1 | contLoop st1 =>
                            cases hu : evalStmt m' countKeepUpd st1 with
                            | none => simp [hu] at he
                            | some ru =>
                              simp only [hu] at he
                              cases ru with
                              | cont st2 => exact ihm st2 he
                              | contLoop _ | brk _ | ret _ _ | fail => cases he
                          | brk _ | ret _ _ | fail => cases he
                    | int _ | null | undefined | arrRef _ => simp [hc] at he
              exact haux (n + 1) st h)
          · exact False.elim (by
              have haux : ∀ m st0, evalForTail m countKeepCond countKeepUpd countKeepBody st0 ≠ some (.brk st_bk) := by
                intro m; induction m with
                | zero => intro _ he; simp [evalForTail] at he
                | succ m' ihm =>
                  intro st0 he; simp only [evalForTail] at he
                  cases hc : evalExpr st0 countKeepCond with
                  | none => simp [hc] at he
                  | some val =>
                    cases val with
                    | bool bl =>
                      cases bl
                      · simp [hc] at he
                      · simp only [hc] at he
                        cases hb : evalStmt m' countKeepBody st0 with
                        | none => simp [hb] at he
                        | some rb =>
                          simp only [hb] at he
                          cases rb with
                          | cont st1 | contLoop st1 =>
                            cases hu : evalStmt m' countKeepUpd st1 with
                            | none => simp [hu] at he
                            | some ru =>
                              simp only [hu] at he
                              cases ru with
                              | cont st2 => exact ihm st2 he
                              | contLoop _ | brk _ | ret _ _ | fail => cases he
                          | brk _ | ret _ _ | fail => cases he
                    | int _ | null | undefined | arrRef _ => simp [hc] at he
              exact haux (n + 1) st h))
    intro st s hrel
    exact hwl (.inl st) s hrel
  -- Compose `count := 0`, `i := 0`, `while`, and `if h : _loopRet.isSome = true then return _loopRet.get h else return count`
  intro st₀ _ hrel₀
  let st1 := st₀.setEnv "count" (.int 0)
  let st2 := st1.setEnv "i" (.int 0)
  have hrel2 : R_inv items st2 (0, 0, none) :=
    ⟨by simp [st2, st1, hrel₀.1], hrel₀.2, by simp [st2, st1], by simp [st2], Nat.zero_le _, rfl⟩
  have ⟨hls, hlf⟩ := hloop st2 (0, 0, none) hrel2
  have hcount_init : ∀ r, StmtEval (.letDecl "count" (.intLit 0)) st₀ r → r = .cont st1 := by
    intro r hr; rcases stmtEval_letDecl_iff.mp hr with ⟨v, hv, heq⟩ | ⟨hnone, _⟩
    · cases Option.some.inj hv; exact heq
    · simp [evalExpr] at hnone
  have hi_init : ∀ r, StmtEval (.letDecl "i" (.intLit 0)) st1 r → r = .cont st2 := by
    intro r hr; rcases stmtEval_letDecl_iff.mp hr with ⟨v, hv, heq⟩ | ⟨hnone, _⟩
    · cases Option.some.inj hv; exact heq
    · simp [evalExpr] at hnone
  have htarget_eq : countKeep items =
      (Loop.Gadget.whileLoopTotal (0, 0, (none : Option Int)) (countKeepTargetStep items)
        (fun _ => True) (fun _ => True) (fun _ => ⟨`m, none, 0⟩) >>= fun s =>
        if h : s.2.2.isSome = true then pure (s.2.2.get h) else pure s.1) := by
    unfold countKeep Loop.Gadget.whileLoopTotal
    simp only [bind, Option.bind, pure]
    apply congrArg (fun f => Option.bind (forIn Lean.Loop.mk (0, 0, (none : Option Int)) f) _)
    funext _ ⟨cnt, i, ro⟩
    unfold countKeepTargetStep
    by_cases hlt : i < items.size
    · simp only [hlt, ↓reduceIte]
      by_cases hskip : (items[i]!).kind = Kind.skip
      · simp [hskip]
      · by_cases hstop : (items[i]!).kind = Kind.stop <;> simp [hskip, hstop]
    · simp [hlt]
  rw [htarget_eq]
  constructor
  · intro ⟨v, h'⟩ ⟨env', hret⟩
    rcases stmtEval_seq_elim hret with ⟨st_a, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
    · cases hcount_init _ h1
      rcases stmtEval_seq_elim h2 with ⟨st_b, hfor, hret2⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨v', st_b, hfor, heq⟩ | ⟨_, hne⟩
      · rcases hfor with ⟨f, hf⟩
        cases f with
        | zero => simp [evalStmt] at hf
        | succ f' =>
          simp only [evalStmt] at hf
          cases hi_ev : evalStmt f' (.letDecl "i" (.intLit 0)) st1 with
          | none => simp [hi_ev] at hf
          | some r_i =>
            simp only [hi_ev] at hf
            cases hi_init _ ⟨f', hi_ev⟩
            rcases hls (.inl st_b) ⟨f', hf⟩ with ⟨s_end, hwl_eq, hopt_none, hcnt_end⟩
            rcases stmtEval_ret_iff.mp hret2 with ⟨v'', hv'', heq2⟩ | ⟨_, hne⟩
            · rw [evalExpr_var, hcnt_end] at hv''
              cases Option.some.inj hv''
              cases heq2
              exact ⟨s_end.1, by simp [hwl_eq, hopt_none], rfl⟩
            · cases hne
      · cases hne
      · cases hne
      · cases heq
        rcases hfor with ⟨f, hf⟩
        cases f with
        | zero => simp [evalStmt] at hf
        | succ f' =>
          simp only [evalStmt] at hf
          cases hi_ev : evalStmt f' (.letDecl "i" (.intLit 0)) st1 with
          | none => simp [hi_ev] at hf
          | some r_i =>
            simp only [hi_ev] at hf
            cases hi_init _ ⟨f', hi_ev⟩
            rcases hls (.inr (v, h')) ⟨f', ⟨env', hf⟩⟩ with ⟨s_end, hwl_eq, rv, hopt_some, hrv⟩
            exact ⟨rv, by simp [hwl_eq, hopt_some], hrv⟩
      · cases hne
    · cases hcount_init _ h1
    · cases hcount_init _ h1
    · cases hcount_init _ h1
    · cases hcount_init _ h1
  · intro hfail
    have hfor_fail : ∃ n, TailFail n st2 := by
      rcases hfail with hf | ⟨_, hc⟩ | ⟨_, hcl⟩ | ⟨_, hb⟩
      · rcases stmtEval_seq_elim hf with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hcount_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨st_b, hfor, hret2⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨hfor, _⟩
          · rcases hfor with ⟨f, hf'⟩
            cases f with
            | zero => simp [evalStmt] at hf'
            | succ f' =>
              simp only [evalStmt] at hf'
              cases hi_ev : evalStmt f' (.letDecl "i" (.intLit 0)) st1 with
              | none => simp [hi_ev] at hf'
              | some r_i =>
                simp only [hi_ev] at hf'
                cases hi_init _ ⟨f', hi_ev⟩
                rcases hls (.inl st_b) ⟨f', hf'⟩ with ⟨_, _, _, hcnt_end⟩
                rcases stmtEval_ret_iff.mp hret2 with ⟨_, _, hne⟩ | ⟨hnone, _⟩
                · cases hne
                · rw [evalExpr_var, hcnt_end] at hnone; cases hnone
          · cases hne
          · cases hne
          · cases hne
          · rcases hfor with ⟨f, hf'⟩
            cases f with
            | zero => simp [evalStmt] at hf'
            | succ f' =>
              simp only [evalStmt] at hf'
              cases hi_ev : evalStmt f' (.letDecl "i" (.intLit 0)) st1 with
              | none => simp [hi_ev] at hf'
              | some r_i =>
                simp only [hi_ev] at hf'
                cases hi_init _ ⟨f', hi_ev⟩
                exact ⟨f', Or.inl hf'⟩
        · cases hcount_init _ h1
        · cases hcount_init _ h1
        · cases hcount_init _ h1
        · cases hcount_init _ h1
      · rcases stmtEval_seq_elim hc with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hcount_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, _, hret2⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
          · rcases stmtEval_ret_iff.mp hret2 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · cases hne
          · cases hne
          · cases hne
          · cases hne
        · cases hcount_init _ h1
        · cases hcount_init _ h1
        · cases hcount_init _ h1
        · cases hcount_init _ h1
      · rcases stmtEval_seq_elim hcl with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hcount_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, _, hret2⟩ | ⟨st_b, hfor, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
          · rcases stmtEval_ret_iff.mp hret2 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · rcases hfor with ⟨f, hf'⟩
            cases f with
            | zero => simp [evalStmt] at hf'
            | succ f' =>
              simp only [evalStmt] at hf'
              cases hi_ev : evalStmt f' (.letDecl "i" (.intLit 0)) st1 with
              | none => simp [hi_ev] at hf'
              | some r_i =>
                simp only [hi_ev] at hf'
                cases hi_init _ ⟨f', hi_ev⟩
                exact ⟨f', Or.inr (Or.inl ⟨st_b, hf'⟩)⟩
          · cases hne
          · cases hne
          · cases hne
        · cases hcount_init _ h1
        · cases hcount_init _ h1
        · cases hcount_init _ h1
        · cases hcount_init _ h1
      · rcases stmtEval_seq_elim hb with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
        · cases hcount_init _ h1
          rcases stmtEval_seq_elim h2 with ⟨_, _, hret2⟩ | ⟨_, _, hne⟩ | ⟨st_b, hfor, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
          · rcases stmtEval_ret_iff.mp hret2 with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
          · cases hne
          · rcases hfor with ⟨f, hf'⟩
            cases f with
            | zero => simp [evalStmt] at hf'
            | succ f' =>
              simp only [evalStmt] at hf'
              cases hi_ev : evalStmt f' (.letDecl "i" (.intLit 0)) st1 with
              | none => simp [hi_ev] at hf'
              | some r_i =>
                simp only [hi_ev] at hf'
                cases hi_init _ ⟨f', hi_ev⟩
                exact ⟨f', Or.inr (Or.inr ⟨st_b, hf'⟩)⟩
          · cases hne
          · cases hne
        · cases hcount_init _ h1
        · cases hcount_init _ h1
        · cases hcount_init _ h1
        · cases hcount_init _ h1
    simp [hlf hfor_fail]

/-! ## 4. End-to-End Soundness Theorem on TSCore (Fixed `countKeep`) -/

theorem countKeep_ts_sound (items : Array Item) :
    ¬ FuncFail countKeepAST { env := [("items", .arrRef 0)], heap := #[encodeItems items] } ∧
    ∀ vh, FuncRet countKeepAST { env := [("items", .arrRef 0)], heap := #[encodeItems items] } vh →
      ∃ res : Int, vh.1 = .int res ∧
        (0 ≤ res) ∧ (res ≤ items.size) := by
  have hvelvet := countKeep.spec items
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("items", .arrRef 0)], heap := #[encodeItems items] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (countKeep_sim items)
    (by trivial)
    (by simp [R_in, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have ⟨he1, he2⟩ := prop_meet_elim hpost
  simp [Named.mk_eq] at he1 he2
  exact ⟨res, hveq, he1, he2⟩

/-! ## 5. Formal Refutation of LemmaScript's Pre-Fix `countKeep` Bug!

Verbatim pre-fix `countKeep` body from `LemmaScript/examples/forContinue.def.lean`:
Velvet's `prove_correct` CERTIFIES THE FALSE POSTCONDITION that all-`keep` arrays
return `0` (while JavaScript returns `items.length`, e.g. `2`)!
`countKeep_preFix_not_sim` formally proves NO simulation exists! -/

method countKeep_preFix (items : Array Item) returns (res : Int)
  ensures ensures_1: (0 ≤ res : Prop)
  ensures ensures_2: (res ≤ items.size : Prop)
  ensures ensures_3: ((∀ k : Nat, k < items.size → (items[k]!).kind = Kind.keep) → res = 0 : Prop)
  do
    let mut count : Int := 0
    let mut i : Nat := 0
    let mut _loopRet : Int := count
    while i < items.size
      invariant invariant_1: (0 ≤ i : Prop)
      invariant invariant_2: (i ≤ items.size : Prop)
      invariant invariant_3: (0 ≤ count : Prop)
      invariant invariant_4: (count ≤ i : Prop)
      invariant invariant_5: (0 ≤ _loopRet : Prop)
      invariant invariant_6: (_loopRet ≤ items.size : Prop)
      invariant invariant_7: ((∀ k : Nat, k < items.size → (items[k]!).kind = Kind.keep) → _loopRet = 0 : Prop)
      decreasing items.size - i
      done_with (true : Prop)
    do
      if (items[i]!).kind = Kind.skip then
        i := i + 1
        continue
      else if (items[i]!).kind = Kind.stop then
        _loopRet := count
        break
      count := count + 1
      i := i + 1
    return _loopRet

-- Velvet's verifier CERTIFIES THE FALSE POSTCONDITION `all-keep → res = 0`!
prove_correct countKeep_preFix by
  velvet_vcgen [countKeep_preFix] with finish

/-- Formal proof that LemmaScript's pre-fix `_loopRet` lowering of `countKeep` is
UNSOUND and cannot satisfy `tsFuncSim`! -/
theorem countKeep_preFix_not_sim :
    ¬ (∀ items,
      tsFuncSim (R_in items) (fun vh r => vh.1 = .int r)
        countKeepAST (fun _ => countKeep_preFix items)) := by
  intro hsim
  let items : Array Item := #[⟨.keep⟩, ⟨.keep⟩]
  let st₀ : State := { env := [("items", .arrRef 0)], heap := #[#[0, 0]] }
  have henc : encodeItems items = #[0, 0] := by simp [encodeItems, items, Kind.code]
  have hrel : R_in items st₀ () := by simp [R_in, Env.get?, st₀, henc]
  have hret : FuncRet countKeepAST st₀ (.int 2, #[#[0, 0]]) := by
    refine ⟨[("i", .int 2), ("count", .int 2), ("i", .int 1), ("count", .int 1),
             ("i", .int 0), ("count", .int 0), ("items", .arrRef 0)], 20, ?_⟩
    rfl
  rcases (hsim items st₀ () hrel).1 (.int 2, #[#[0, 0]]) hret with ⟨res, hvelvet, hveq⟩
  have hpost := triple_option_some (countKeep_preFix.spec items) trivial hvelvet
  have ⟨_, hrest⟩ := prop_meet_elim hpost
  have ⟨_, he3⟩ := prop_meet_elim hrest
  simp only [Named.mk_eq] at he3
  have hallKeep : ∀ k : Nat, k < items.size → (items[k]!).kind = Kind.keep := by
    intro k hk
    match k with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => simp [items] at hk; omega
  have hzero : res = 0 := (by simpa using he3 : _ → res = 0) hallKeep
  subst hzero
  cases hveq

end Generated.CountKeep
