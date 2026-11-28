import LemmaScriptValidate.Sim
import LemmaScriptValidate.TSCore

/-!
# LemmaScriptValidate.SimRules

Complete syntax-directed forward-simulation rules for `TSCore`, covering:
- `tsStmtSim` (continuing statements, including mutable heap `arrSet`, `dite`, `while`, `for`, `for..of`),
- `tsLoopBodySim` (loop bodies that may `yield` or `break`),
- `tsForBodySim` (C-style `for` loop bodies with `continue`-inversion & duplicated `update`),
- `tsFuncSim` (returning function bodies, including early `return` inside `if`),
- Computable syntactic checkers `Stmt.hasNoRet`, `Stmt.hasNoCont`, `Stmt.hasNoJump`.
-/

namespace LemmaScriptValidate.TS

open LemmaScriptValidate

/-! ## Big-step inversion lemmas -/

theorem stmtEval_skip_iff {st : State} {r : ExecRes} :
    StmtEval .skip st r ↔ r = .cont st := by
  constructor
  · rintro ⟨f, hf⟩; cases f with | zero => simp [evalStmt] at hf | succ _ => simp [evalStmt] at hf; exact hf.symm
  · rintro rfl; exact ⟨1, rfl⟩

theorem stmtEval_break_iff {st : State} {r : ExecRes} :
    StmtEval .breakStmt st r ↔ r = .brk st := by
  constructor
  · rintro ⟨f, hf⟩; cases f with | zero => simp [evalStmt] at hf | succ _ => simp [evalStmt] at hf; exact hf.symm
  · rintro rfl; exact ⟨1, rfl⟩

theorem stmtEval_continue_iff {st : State} {r : ExecRes} :
    StmtEval .continueStmt st r ↔ r = .contLoop st := by
  constructor
  · rintro ⟨f, hf⟩; cases f with | zero => simp [evalStmt] at hf | succ _ => simp [evalStmt] at hf; exact hf.symm
  · rintro rfl; exact ⟨1, rfl⟩

theorem stmtEval_letDecl_iff {x : String} {e : Expr} {st : State} {r : ExecRes} :
    StmtEval (.letDecl x e) st r ↔
      (∃ v, evalExpr st e = some v ∧ r = .cont (st.setEnv x v)) ∨
      (evalExpr st e = none ∧ r = .fail) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [evalStmt] at hf
    | succ _ =>
      simp only [evalStmt] at hf
      cases he : evalExpr st e with
      | none => rw [he] at hf; exact Or.inr ⟨rfl, (Option.some.inj hf).symm⟩
      | some v => rw [he] at hf; exact Or.inl ⟨v, rfl, (Option.some.inj hf).symm⟩
  · rintro (⟨v, he, rfl⟩ | ⟨he, rfl⟩)
    · exact ⟨1, by simp [evalStmt, he]⟩
    · exact ⟨1, by simp [evalStmt, he]⟩

theorem stmtEval_assign_iff {x : String} {e : Expr} {st : State} {r : ExecRes} :
    StmtEval (.assign x e) st r ↔
      (st.env.has x = true ∧ ∃ v, evalExpr st e = some v ∧ r = .cont (st.setEnv x v)) ∨
      ((st.env.has x = false ∨ evalExpr st e = none) ∧ r = .fail) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [evalStmt] at hf
    | succ _ =>
      simp only [evalStmt] at hf
      cases hh : st.env.has x with
      | false =>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at hf
        exact Or.inr ⟨Or.inl rfl, (Option.some.inj hf).symm⟩
      | true =>
        simp only [hh, ↓reduceIte] at hf
        cases he : evalExpr st e with
        | none => rw [he] at hf; exact Or.inr ⟨Or.inr rfl, (Option.some.inj hf).symm⟩
        | some v => rw [he] at hf; exact Or.inl ⟨rfl, v, rfl, (Option.some.inj hf).symm⟩
  · rintro (⟨hh, v, he, rfl⟩ | ⟨hbad, rfl⟩)
    · exact ⟨1, by simp [evalStmt, hh, he]⟩
    · rcases hbad with hh | he
      · exact ⟨1, by simp [evalStmt, hh]⟩
      · cases hh : st.env.has x <;> exact ⟨1, by simp [evalStmt, hh, he]⟩

theorem stmtEval_arrSet_iff {arrName : String} {idxE valE : Expr} {st : State} {r : ExecRes} :
    StmtEval (.arrSet arrName idxE valE) st r ↔
      (∃ loc xs i v,
        st.env.get? arrName = some (.arrRef loc) ∧
        st.heap[loc]? = some xs ∧
        evalExpr st idxE = some (.int i) ∧
        evalExpr st valE = some (.int v) ∧
        0 ≤ i ∧ i.toNat < xs.size ∧
        r = .cont (st.setArr loc (xs.set! i.toNat v))) ∨
      ((∀ loc xs i v,
        st.env.get? arrName = some (.arrRef loc) →
        st.heap[loc]? = some xs →
        evalExpr st idxE = some (.int i) →
        evalExpr st valE = some (.int v) →
        ¬ (0 ≤ i ∧ i.toNat < xs.size)) ∧ r = .fail) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [evalStmt] at hf
    | succ _ =>
      simp only [evalStmt] at hf
      cases ha : st.env.get? arrName with
      | none =>
        simp only [ha] at hf
        exact Or.inr ⟨(fun _ _ _ _ h1 => by cases h1), (Option.some.inj hf).symm⟩
      | some av =>
        cases av with
        | arrRef loc =>
          simp only [ha] at hf
          cases hh : st.heap[loc]? with
          | none =>
            simp only [hh] at hf
            exact Or.inr ⟨(fun _ _ _ _ h1 h2 => by
              cases Option.some.inj h1; rw [hh] at h2; cases h2),
              (Option.some.inj hf).symm⟩
          | some xs =>
            cases hi : evalExpr st idxE with
            | none =>
              simp only [hh, hi] at hf
              exact Or.inr ⟨(fun _ _ _ _ _ _ h3 => by cases h3), (Option.some.inj hf).symm⟩
            | some iv =>
              cases iv with
              | int i =>
                cases hv : evalExpr st valE with
                | none =>
                  simp only [hh, hi, hv] at hf
                  exact Or.inr ⟨(fun _ _ _ _ _ _ _ h4 => by cases h4), (Option.some.inj hf).symm⟩
                | some vv =>
                  cases vv with
                  | int v =>
                    simp only [hh, hi, hv] at hf
                    by_cases hb : 0 ≤ i ∧ i.toNat < xs.size
                    · simp only [hb, and_self, ↓reduceIte] at hf
                      exact Or.inl ⟨loc, xs, i, v, rfl, hh, rfl, rfl, hb.1, hb.2, (Option.some.inj hf).symm⟩
                    · simp only [hb, ↓reduceIte] at hf
                      refine Or.inr ⟨?_, (Option.some.inj hf).symm⟩
                      intro loc' xs' i' v' h1 h2 h3 _
                      cases Option.some.inj h1
                      rw [hh] at h2; cases Option.some.inj h2
                      cases Option.some.inj h3
                      exact hb
                  | bool _ | null | undefined | arrRef _ =>
                    simp only [hh, hi, hv] at hf
                    exact Or.inr ⟨(fun _ _ _ _ _ _ _ h4 => by cases h4), (Option.some.inj hf).symm⟩
              | bool _ | null | undefined | arrRef _ =>
                simp only [hh, hi] at hf
                exact Or.inr ⟨(fun _ _ _ _ _ _ h3 => by cases h3), (Option.some.inj hf).symm⟩
        | int _ | bool _ | null | undefined =>
          simp only [ha] at hf
          exact Or.inr ⟨(fun _ _ _ _ h1 => by cases h1), (Option.some.inj hf).symm⟩
  · rintro (⟨loc, xs, i, v, ha, hh, hi, hv, hlo, hhi, rfl⟩ | ⟨hbad, rfl⟩)
    · exact ⟨1, by simp [evalStmt, ha, hh, hi, hv, hlo, hhi]⟩
    · refine ⟨1, ?_⟩
      simp only [evalStmt]
      cases ha : st.env.get? arrName with
      | none => simp
      | some av =>
        cases av with
        | arrRef loc =>
          cases hh : st.heap[loc]? with
          | none => simp [hh]
          | some xs =>
            cases hi : evalExpr st idxE with
            | none => simp [hh]
            | some iv =>
              cases iv with
              | int i =>
                cases hv : evalExpr st valE with
                | none => simp [hh]
                | some vv =>
                  cases vv with
                  | int v =>
                    have hnb := hbad loc xs i v ha hh hi hv
                    simp [hh, hnb]
                  | bool _ | null | undefined | arrRef _ => simp [hh]
              | bool _ | null | undefined | arrRef _ => simp [hh]
        | int _ | bool _ | null | undefined => simp

theorem stmtEval_ret_iff {e : Expr} {st : State} {r : ExecRes} :
    StmtEval (.ret e) st r ↔
      (∃ v, evalExpr st e = some v ∧ r = .ret v st) ∨
      (evalExpr st e = none ∧ r = .fail) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [evalStmt] at hf
    | succ _ =>
      simp only [evalStmt] at hf
      cases he : evalExpr st e with
      | none => rw [he] at hf; exact Or.inr ⟨rfl, (Option.some.inj hf).symm⟩
      | some v => rw [he] at hf; exact Or.inl ⟨v, rfl, (Option.some.inj hf).symm⟩
  · rintro (⟨v, he, rfl⟩ | ⟨he, rfl⟩)
    · exact ⟨1, by simp [evalStmt, he]⟩
    · exact ⟨1, by simp [evalStmt, he]⟩

theorem stmtEval_seq_elim {s1 s2 : Stmt} {st : State} {r : ExecRes}
    (h : StmtEval (.seq s1 s2) st r) :
    (∃ st', StmtEval s1 st (.cont st') ∧ StmtEval s2 st' r) ∨
    (∃ st', StmtEval s1 st (.contLoop st') ∧ r = .contLoop st') ∨
    (∃ st', StmtEval s1 st (.brk st') ∧ r = .brk st') ∨
    (∃ v st', StmtEval s1 st (.ret v st') ∧ r = .ret v st') ∨
    (StmtEval s1 st .fail ∧ r = .fail) := by
  rcases h with ⟨f, hf⟩
  cases f with
  | zero => simp [evalStmt] at hf
  | succ n =>
    simp only [evalStmt] at hf
    cases h1 : evalStmt n s1 st with
    | none => simp [h1] at hf
    | some r1 =>
      rw [h1] at hf
      cases r1 with
      | cont st' => exact Or.inl ⟨st', ⟨n, h1⟩, ⟨n, hf⟩⟩
      | contLoop st' => exact Or.inr (Or.inl ⟨st', ⟨n, h1⟩, (Option.some.inj hf).symm⟩)
      | brk st' => exact Or.inr (Or.inr (Or.inl ⟨st', ⟨n, h1⟩, (Option.some.inj hf).symm⟩))
      | ret v st' => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, st', ⟨n, h1⟩, (Option.some.inj hf).symm⟩)))
      | fail => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨n, h1⟩, (Option.some.inj hf).symm⟩)))

theorem stmtEval_ite_elim {c : Expr} {thn els : Stmt} {st : State} {r : ExecRes}
    (h : StmtEval (.ite c thn els) st r) :
    (evalExpr st c = some (.bool true) ∧ StmtEval thn st r) ∨
    (evalExpr st c = some (.bool false) ∧ StmtEval els st r) ∨
    ((∀ b, evalExpr st c ≠ some (.bool b)) ∧ r = .fail) := by
  rcases h with ⟨f, hf⟩
  cases f with
  | zero => simp [evalStmt] at hf
  | succ n =>
    simp only [evalStmt] at hf
    cases hc : evalExpr st c with
    | none => rw [hc] at hf; exact Or.inr (Or.inr ⟨fun _ h' => (by cases h'), (Option.some.inj hf).symm⟩)
    | some v =>
      cases v with
      | bool b =>
        cases b
        · simp only [hc] at hf; exact Or.inr (Or.inl ⟨rfl, ⟨n, hf⟩⟩)
        · simp only [hc] at hf; exact Or.inl ⟨rfl, ⟨n, hf⟩⟩
      | int _ | null | undefined | arrRef _ =>
        simp only [hc] at hf; exact Or.inr (Or.inr ⟨fun _ h' => (by cases h'), (Option.some.inj hf).symm⟩)

/-! ## Computable syntactic checks for jump-freedom (discharged by `rfl`) -/

def Stmt.hasNoRet : Stmt → Bool
  | .skip | .letDecl _ _ | .assign _ _ | .arrSet _ _ _ | .breakStmt | .continueStmt => true
  | .ret _ => false
  | .seq s1 s2 => s1.hasNoRet && s2.hasNoRet
  | .ite _ t e => t.hasNoRet && e.hasNoRet
  | .whileLoop _ b => b.hasNoRet
  | .forLoop i _ u b => i.hasNoRet && u.hasNoRet && b.hasNoRet
  | .forOf _ _ b => b.hasNoRet

def Stmt.hasNoCont : Stmt → Bool
  | .skip | .letDecl _ _ | .assign _ _ | .arrSet _ _ _ | .breakStmt | .ret _ => true
  | .continueStmt => false
  | .seq s1 s2 => s1.hasNoCont && s2.hasNoCont
  | .ite _ t e => t.hasNoCont && e.hasNoCont
  | .whileLoop _ _ => true
  | .forLoop i _ _ _ => i.hasNoCont
  | .forOf _ _ _ => true

/-- `true` when executing `s` cannot escape via `break`, `continue`, or `return`. -/
def Stmt.hasNoJump : Stmt → Bool
  | .skip | .letDecl _ _ | .assign _ _ | .arrSet _ _ _ => true
  | .breakStmt | .continueStmt | .ret _ => false
  | .seq s1 s2 => s1.hasNoJump && s2.hasNoJump
  | .ite _ t e => t.hasNoJump && e.hasNoJump
  | .whileLoop _ b => b.hasNoRet
  | .forLoop i _ u b => i.hasNoJump && u.hasNoRet && b.hasNoRet
  | .forOf _ _ b => b.hasNoRet

def StmtNoJump (s : Stmt) (st : State) : Prop :=
  (∀ st', ¬ StmtEval s st (.brk st')) ∧
  (∀ st', ¬ StmtEval s st (.contLoop st')) ∧
  (∀ v st', ¬ StmtEval s st (.ret v st'))

private theorem eval_noJump_bundle (n : Nat) :
    (∀ s, s.hasNoRet = true → ∀ st v st', evalStmt n s st ≠ some (.ret v st')) ∧
    (∀ s, s.hasNoCont = true → ∀ st st', evalStmt n s st ≠ some (.contLoop st')) ∧
    (∀ s, s.hasNoJump = true → ∀ st st', evalStmt n s st ≠ some (.brk st')) ∧
    (∀ c u b, u.hasNoRet = true → b.hasNoRet = true → ∀ st,
      (∀ v st', evalForTail n c u b st ≠ some (.ret v st')) ∧
      (∀ st', evalForTail n c u b st ≠ some (.contLoop st')) ∧
      (∀ st', evalForTail n c u b st ≠ some (.brk st'))) ∧
    (∀ ev loc idx b, b.hasNoRet = true → ∀ st,
      (∀ v st', evalForOf n ev loc idx b st ≠ some (.ret v st')) ∧
      (∀ st', evalForOf n ev loc idx b st ≠ some (.contLoop st')) ∧
      (∀ st', evalForOf n ev loc idx b st ≠ some (.brk st'))) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ h; simp [evalStmt] at h
    · intro _ _ _ _ h; simp [evalStmt] at h
    · intro _ _ _ _ h; simp [evalStmt] at h
    · intro _ _ _ _ _ _; exact ⟨fun _ _ h => by simp [evalForTail] at h, fun _ h => by simp [evalForTail] at h, fun _ h => by simp [evalForTail] at h⟩
    · intro _ _ _ _ _ _; exact ⟨fun _ _ h => by simp [evalForOf] at h, fun _ h => by simp [evalForOf] at h, fun _ h => by simp [evalForOf] at h⟩
  | succ k ih =>
    rcases ih with ⟨ihRet, ihCont, ihBrk, ihFor, ihForOf⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- hasNoRet
      intro s hs st v st' heq
      cases s with
      | skip | breakStmt | continueStmt => simp [evalStmt] at heq
      | letDecl _ _ => simp [evalStmt] at heq; split at heq <;> cases heq
      | assign _ _ =>
        simp [evalStmt] at heq
        split at heq
        · split at heq <;> cases heq
        · cases heq
      | arrSet _ _ _ =>
        simp [evalStmt] at heq
        split at heq
        · split at heq
          · split at heq <;> cases heq
          · cases heq
        · cases heq
      | ret _ => simp [Stmt.hasNoRet] at hs
      | seq s1 s2 =>
        simp only [Stmt.hasNoRet, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases h1 : evalStmt k s1 st with
        | none => simp [h1] at heq
        | some r1 =>
          rw [h1] at heq
          cases r1 with
          | cont st1 => exact ihRet s2 hs.2 st1 v st' heq
          | contLoop _ | brk _ | fail => cases heq
          | ret v1 st1 => exact ihRet s1 hs.1 st v1 st1 h1
      | ite c t e =>
        simp only [Stmt.hasNoRet, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool b =>
            cases b
            · simp only [hc] at heq; exact ihRet e hs.2 st v st' heq
            · simp only [hc] at heq; exact ihRet t hs.1 st v st' heq
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
      | whileLoop c b =>
        simp only [Stmt.hasNoRet] at hs
        simp only [evalStmt] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool bl =>
            cases bl
            · simp [hc] at heq
            · simp only [hc] at heq
              cases hb : evalStmt k b st with
              | none => simp [hb] at heq
              | some rb =>
                rw [hb] at heq
                cases rb with
                | cont st1 | contLoop st1 => exact ihRet (.whileLoop c b) hs st1 v st' heq
                | brk _ | fail => cases heq
                | ret v1 st1 => exact ihRet b hs st v1 st1 hb
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
      | forLoop i c u b =>
        simp only [Stmt.hasNoRet, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases h1 : evalStmt k i st with
        | none => simp [h1] at heq
        | some r1 =>
          rw [h1] at heq
          cases r1 with
          | cont st1 => exact (ihFor c u b hs.1.2 hs.2 st1).1 v st' heq
          | contLoop _ | brk _ | fail => cases heq
          | ret v1 st1 => exact ihRet i hs.1.1 st v1 st1 h1
      | forOf ev arrE b =>
        simp only [Stmt.hasNoRet] at hs
        simp only [evalStmt] at heq
        cases ha : evalExpr st arrE with
        | none => simp [ha] at heq
        | some av =>
          cases av with
          | arrRef loc =>
            simp only [ha] at heq
            cases hh : st.heap[loc]? with
            | none => simp [hh] at heq
            | some _ =>
              simp only [hh] at heq
              exact (ihForOf ev loc 0 b hs st).1 v st' heq
          | int _ | bool _ | null | undefined => simp [ha] at heq
    · -- hasNoCont
      intro s hs st st' heq
      cases s with
      | skip | breakStmt => simp [evalStmt] at heq
      | continueStmt => simp [Stmt.hasNoCont] at hs
      | letDecl _ _ | ret _ => simp [evalStmt] at heq; split at heq <;> cases heq
      | assign _ _ =>
        simp [evalStmt] at heq
        split at heq
        · split at heq <;> cases heq
        · cases heq
      | arrSet _ _ _ =>
        simp [evalStmt] at heq
        split at heq
        · split at heq
          · split at heq <;> cases heq
          · cases heq
        · cases heq
      | seq s1 s2 =>
        simp only [Stmt.hasNoCont, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases h1 : evalStmt k s1 st with
        | none => simp [h1] at heq
        | some r1 =>
          rw [h1] at heq
          cases r1 with
          | cont st1 => exact ihCont s2 hs.2 st1 st' heq
          | contLoop st1 => exact ihCont s1 hs.1 st st1 h1
          | brk _ | ret _ _ | fail => cases heq
      | ite c t e =>
        simp only [Stmt.hasNoCont, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool b =>
            cases b
            · simp only [hc] at heq; exact ihCont e hs.2 st st' heq
            · simp only [hc] at heq; exact ihCont t hs.1 st st' heq
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
      | whileLoop c b =>
        simp only [evalStmt] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool bl =>
            cases bl
            · simp [hc] at heq
            · simp only [hc] at heq
              cases hb : evalStmt k b st with
              | none => simp [hb] at heq
              | some rb =>
                rw [hb] at heq
                cases rb with
                | cont st1 | contLoop st1 => exact ihCont (.whileLoop c b) rfl st1 st' heq
                | brk _ | ret _ _ | fail => cases heq
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
      | forLoop i c u b =>
        simp only [Stmt.hasNoCont] at hs
        simp only [evalStmt] at heq
        cases h1 : evalStmt k i st with
        | none => simp [h1] at heq
        | some r1 =>
          rw [h1] at heq
          cases r1 with
          | cont st1 =>
            have haux : ∀ m st0, evalForTail m c u b st0 ≠ some (.contLoop st') := by
              intro m
              induction m with
              | zero => intro _ h; simp [evalForTail] at h
              | succ m' ihm =>
                intro st0 h
                simp only [evalForTail] at h
                cases hc : evalExpr st0 c with
                | none => simp [hc] at h
                | some val =>
                  cases val with
                  | bool bl =>
                    cases bl
                    · simp [hc] at h
                    · simp only [hc] at h
                      cases hb : evalStmt m' b st0 with
                      | none => simp [hb] at h
                      | some rb =>
                        simp only [hb] at h
                        cases rb with
                        | cont st2 | contLoop st2 =>
                          cases hu : evalStmt m' u st2 with
                          | none => simp [hu] at h
                          | some ru =>
                            simp only [hu] at h
                            cases ru with
                            | cont st3 => exact ihm st3 h
                            | contLoop _ | brk _ | ret _ _ | fail => cases h
                        | brk _ | ret _ _ | fail => cases h
                  | int _ | null | undefined | arrRef _ => simp [hc] at h
            exact haux k st1 heq
          | contLoop _ | brk _ | ret _ _ | fail => cases heq
      | forOf ev arrE b =>
        simp only [evalStmt] at heq
        cases ha : evalExpr st arrE with
        | none => simp [ha] at heq
        | some av =>
          cases av with
          | arrRef loc =>
            simp only [ha] at heq
            cases hh : st.heap[loc]? with
            | none => simp [hh] at heq
            | some _ =>
              simp only [hh] at heq
              have haux : ∀ k idx st, evalForOf k ev loc idx b st ≠ some (.contLoop st') := by
                intro k'
                induction k' with
                | zero => intro _ _ h; simp [evalForOf] at h
                | succ m ihm =>
                  intro idx st0 h
                  simp only [evalForOf] at h
                  cases hhl : st0.heap[loc]? with
                  | none => simp [hhl] at h
                  | some xs =>
                    simp only [hhl] at h
                    by_cases hlt : idx < xs.size
                    · simp only [hlt, ↓reduceDIte] at h
                      cases hb : evalStmt m b (st0.setEnv ev (.int xs[idx])) with
                      | none => simp [hb] at h
                      | some rb =>
                        simp only [hb] at h
                        cases rb with
                        | cont st2 | contLoop st2 => exact ihm (idx + 1) st2 h
                        | brk _ | ret _ _ | fail => cases h
                    · simp [hlt] at h
              exact haux k 0 st heq
          | int _ | bool _ | null | undefined => simp [ha] at heq
    · -- hasNoJump → no brk
      intro s hs st st' heq
      cases s with
      | skip => simp [evalStmt] at heq
      | breakStmt | continueStmt | ret _ => simp [Stmt.hasNoJump] at hs
      | letDecl _ _ => simp [evalStmt] at heq; split at heq <;> cases heq
      | assign _ _ =>
        simp [evalStmt] at heq
        split at heq
        · split at heq <;> cases heq
        · cases heq
      | arrSet _ _ _ =>
        simp [evalStmt] at heq
        split at heq
        · split at heq
          · split at heq <;> cases heq
          · cases heq
        · cases heq
      | seq s1 s2 =>
        simp only [Stmt.hasNoJump, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases h1 : evalStmt k s1 st with
        | none => simp [h1] at heq
        | some r1 =>
          rw [h1] at heq
          cases r1 with
          | cont st1 => exact ihBrk s2 hs.2 st1 st' heq
          | brk st1 => exact ihBrk s1 hs.1 st st1 h1
          | contLoop _ | ret _ _ | fail => cases heq
      | ite c t e =>
        simp only [Stmt.hasNoJump, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool b =>
            cases b
            · simp only [hc] at heq; exact ihBrk e hs.2 st st' heq
            · simp only [hc] at heq; exact ihBrk t hs.1 st st' heq
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
      | whileLoop c b =>
        simp only [Stmt.hasNoJump] at hs
        simp only [evalStmt] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool bl =>
            cases bl
            · simp [hc] at heq
            · simp only [hc] at heq
              cases hb : evalStmt k b st with
              | none => simp [hb] at heq
              | some rb =>
                rw [hb] at heq
                cases rb with
                | cont st1 | contLoop st1 => exact ihBrk (.whileLoop c b) hs st1 st' heq
                | brk _ | ret _ _ | fail => cases heq
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
      | forLoop i c u b =>
        simp only [Stmt.hasNoJump, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases h1 : evalStmt k i st with
        | none => simp [h1] at heq
        | some r1 =>
          rw [h1] at heq
          cases r1 with
          | cont st1 => exact (ihFor c u b hs.1.2 hs.2 st1).2.2 st' heq
          | brk st1 => exact ihBrk i hs.1.1 st st1 h1
          | contLoop _ | ret _ _ | fail => cases heq
      | forOf ev arrE b =>
        simp only [Stmt.hasNoJump] at hs
        simp only [evalStmt] at heq
        cases ha : evalExpr st arrE with
        | none => simp [ha] at heq
        | some av =>
          cases av with
          | arrRef loc =>
            simp only [ha] at heq
            cases hh : st.heap[loc]? with
            | none => simp [hh] at heq
            | some _ =>
              simp only [hh] at heq
              exact (ihForOf ev loc 0 b hs st).2.2 st' heq
          | int _ | bool _ | null | undefined => simp [ha] at heq
    · -- evalForTail
      intro c u b hu hb st
      refine ⟨?_, ?_, ?_⟩
      · intro v st' heq
        simp only [evalForTail] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool bl =>
            cases bl
            · simp [hc] at heq
            · simp only [hc] at heq
              cases hbr : evalStmt k b st with
              | none => simp [hbr] at heq
              | some rb =>
                simp only [hbr] at heq
                cases rb with
                | cont st1 | contLoop st1 =>
                  cases hur : evalStmt k u st1 with
                  | none => simp [hur] at heq
                  | some ru =>
                    simp only [hur] at heq
                    cases ru with
                    | cont st2 => exact (ihFor c u b hu hb st2).1 v st' heq
                    | ret v2 st2 => exact ihRet u hu st1 v2 st2 hur
                    | contLoop _ | brk _ | fail => cases heq
                | ret v1 st1 => exact ihRet b hb st v1 st1 hbr
                | brk _ | fail => cases heq
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
      · intro st' heq
        simp only [evalForTail] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool bl =>
            cases bl
            · simp [hc] at heq
            · simp only [hc] at heq
              cases hbr : evalStmt k b st with
              | none => simp [hbr] at heq
              | some rb =>
                simp only [hbr] at heq
                cases rb with
                | cont st1 | contLoop st1 =>
                  cases hur : evalStmt k u st1 with
                  | none => simp [hur] at heq
                  | some ru =>
                    simp only [hur] at heq
                    cases ru with
                    | cont st2 => exact (ihFor c u b hu hb st2).2.1 st' heq
                    | contLoop _ | brk _ | ret _ _ | fail => cases heq
                | brk _ | ret _ _ | fail => cases heq
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
      · intro st' heq
        simp only [evalForTail] at heq
        cases hc : evalExpr st c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool bl =>
            cases bl
            · simp [hc] at heq
            · simp only [hc] at heq
              cases hbr : evalStmt k b st with
              | none => simp [hbr] at heq
              | some rb =>
                simp only [hbr] at heq
                cases rb with
                | cont st1 | contLoop st1 =>
                  cases hur : evalStmt k u st1 with
                  | none => simp [hur] at heq
                  | some ru =>
                    simp only [hur] at heq
                    cases ru with
                    | cont st2 => exact (ihFor c u b hu hb st2).2.2 st' heq
                    | contLoop _ | brk _ | ret _ _ | fail => cases heq
                | brk _ | ret _ _ | fail => cases heq
          | int _ | null | undefined | arrRef _ => simp [hc] at heq
    · -- evalForOf
      intro ev loc idx b hb st
      refine ⟨?_, ?_, ?_⟩
      · intro v st' heq
        simp only [evalForOf] at heq
        cases hh : st.heap[loc]? with
        | none => simp [hh] at heq
        | some xs =>
          simp only [hh] at heq
          by_cases hlt : idx < xs.size
          · simp only [hlt, ↓reduceDIte] at heq
            cases hbr : evalStmt k b (st.setEnv ev (.int xs[idx])) with
            | none => simp [hbr] at heq
            | some rb =>
              rw [hbr] at heq
              cases rb with
              | cont st1 | contLoop st1 => exact (ihForOf ev loc (idx + 1) b hb st1).1 v st' heq
              | ret v1 st1 => exact ihRet b hb _ v1 st1 hbr
              | brk _ | fail => cases heq
          · simp [hlt] at heq
      · intro st' heq
        simp only [evalForOf] at heq
        cases hh : st.heap[loc]? with
        | none => simp [hh] at heq
        | some xs =>
          simp only [hh] at heq
          by_cases hlt : idx < xs.size
          · simp only [hlt, ↓reduceDIte] at heq
            cases hbr : evalStmt k b (st.setEnv ev (.int xs[idx])) with
            | none => simp [hbr] at heq
            | some rb =>
              rw [hbr] at heq
              cases rb with
              | cont st1 | contLoop st1 => exact (ihForOf ev loc (idx + 1) b hb st1).2.1 st' heq
              | brk _ | ret _ _ | fail => cases heq
          · simp [hlt] at heq
      · intro st' heq
        simp only [evalForOf] at heq
        cases hh : st.heap[loc]? with
        | none => simp [hh] at heq
        | some xs =>
          simp only [hh] at heq
          by_cases hlt : idx < xs.size
          · simp only [hlt, ↓reduceDIte] at heq
            cases hbr : evalStmt k b (st.setEnv ev (.int xs[idx])) with
            | none => simp [hbr] at heq
            | some rb =>
              rw [hbr] at heq
              cases rb with
              | cont st1 | contLoop st1 => exact (ihForOf ev loc (idx + 1) b hb st1).2.2 st' heq
              | brk _ | ret _ _ | fail => cases heq
          · simp [hlt] at heq

theorem hasNoRet_of_hasNoJump : ∀ {s : Stmt}, s.hasNoJump = true → s.hasNoRet = true := by
  intro s
  induction s with
  | skip | letDecl _ _ | assign _ _ | arrSet _ _ _ => intro _; rfl
  | breakStmt | continueStmt | ret _ => intro h; cases h
  | seq s1 s2 ih1 ih2 =>
    simp only [Stmt.hasNoJump, Stmt.hasNoRet, Bool.and_eq_true]
    intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | ite _ t e iht ihe =>
    simp only [Stmt.hasNoJump, Stmt.hasNoRet, Bool.and_eq_true]
    intro ⟨ht, he⟩; exact ⟨iht ht, ihe he⟩
  | whileLoop _ b _ => intro h; exact h
  | forLoop i _ u b ihi _ _ =>
    simp only [Stmt.hasNoJump, Stmt.hasNoRet, Bool.and_eq_true]
    intro ⟨⟨hi, hu⟩, hb⟩; exact ⟨⟨ihi hi, hu⟩, hb⟩
  | forOf _ _ b _ => intro h; exact h

theorem hasNoCont_of_hasNoJump : ∀ {s : Stmt}, s.hasNoJump = true → s.hasNoCont = true := by
  intro s
  induction s with
  | skip | letDecl _ _ | assign _ _ | arrSet _ _ _ => intro _; rfl
  | breakStmt | continueStmt | ret _ => intro h; cases h
  | seq s1 s2 ih1 ih2 =>
    simp only [Stmt.hasNoJump, Stmt.hasNoCont, Bool.and_eq_true]
    intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | ite _ t e iht ihe =>
    simp only [Stmt.hasNoJump, Stmt.hasNoCont, Bool.and_eq_true]
    intro ⟨ht, he⟩; exact ⟨iht ht, ihe he⟩
  | whileLoop _ _ _ => intro _; rfl
  | forLoop i _ _ _ ihi _ _ =>
    simp only [Stmt.hasNoJump, Stmt.hasNoCont, Bool.and_eq_true]
    intro ⟨⟨hi, _⟩, _⟩; exact ihi hi
  | forOf _ _ _ _ => intro _; rfl

theorem noRet_of_hasNoRet {s : Stmt} (h : s.hasNoRet = true) :
    ∀ st v st', ¬ StmtEval s st (.ret v st') :=
  fun st v st' ⟨n, hn⟩ => (eval_noJump_bundle n).1 s h st v st' hn

theorem noCont_of_hasNoCont {s : Stmt} (h : s.hasNoCont = true) :
    ∀ st st', ¬ StmtEval s st (.contLoop st') :=
  fun st st' ⟨n, hn⟩ => (eval_noJump_bundle n).2.1 s h st st' hn

theorem stmtNoJump_of_hasNoJump {s : Stmt} (h : s.hasNoJump = true) :
    ∀ st, StmtNoJump s st :=
  fun st =>
    ⟨fun st' ⟨n, hn⟩ => (eval_noJump_bundle n).2.2.1 s h st st' hn,
     fun st' => noCont_of_hasNoCont (hasNoCont_of_hasNoJump h) st st',
     fun v st' => noRet_of_hasNoRet (hasNoRet_of_hasNoJump h) st v st'⟩

/-! ## Continuing statement rules (`tsStmtSim`) -/

theorem ts_skip {σ : Type _} {R : State → σ → Prop} :
    tsStmtSim R R .skip (fun s => pure s) := by
  intro st s hrel
  exact ⟨fun _ hc => by cases stmtEval_skip_iff.mp hc; exact ⟨s, rfl, hrel⟩,
         fun hf => nomatch stmtEval_skip_iff.mp hf⟩

theorem ts_letDecl {σ₁ σ₂ : Type _}
    {R_in : State → σ₁ → Prop} {R_out : State → σ₂ → Prop}
    {x : String} {e : Expr} {f : σ₁ → σ₂}
    (he : ∀ st s, R_in st s → ∃ v, evalExpr st e = some v ∧ R_out (st.setEnv x v) (f s)) :
    tsStmtSim R_in R_out (.letDecl x e) (fun s => pure (f s)) := by
  intro st s hrel
  rcases he st s hrel with ⟨v, hval, hrout⟩
  constructor
  · intro st' hc
    rcases stmtEval_letDecl_iff.mp hc with ⟨v', hval', heq⟩ | ⟨_, hne⟩
    · rw [hval] at hval'; cases Option.some.inj hval'; cases heq; exact ⟨f s, rfl, hrout⟩
    · cases hne
  · intro hf
    rcases stmtEval_letDecl_iff.mp hf with ⟨_, _, hne⟩ | ⟨hnone, _⟩
    · cases hne
    · rw [hval] at hnone; cases hnone

theorem ts_assign {σ₁ σ₂ : Type _}
    {R_in : State → σ₁ → Prop} {R_out : State → σ₂ → Prop}
    {x : String} {e : Expr} {f : σ₁ → σ₂}
    (hhas : ∀ st s, R_in st s → st.env.has x = true)
    (he : ∀ st s, R_in st s → ∃ v, evalExpr st e = some v ∧ R_out (st.setEnv x v) (f s)) :
    tsStmtSim R_in R_out (.assign x e) (fun s => pure (f s)) := by
  intro st s hrel
  have hh := hhas st s hrel
  rcases he st s hrel with ⟨v, hval, hrout⟩
  constructor
  · intro st' hc
    rcases stmtEval_assign_iff.mp hc with ⟨_, v', hval', heq⟩ | ⟨_, hne⟩
    · rw [hval] at hval'; cases Option.some.inj hval'; cases heq; exact ⟨f s, rfl, hrout⟩
    · cases hne
  · intro hf
    rcases stmtEval_assign_iff.mp hf with ⟨_, _, _, hne⟩ | ⟨hbad, _⟩
    · cases hne
    · rcases hbad with h1 | h2
      · rw [hh] at h1; cases h1
      · rw [hval] at h2; cases h2

/-- Heap-mutating array element assignment `arrName[idxE] = valE`.
Relates in-place heap update `st.setArr loc (xs.set! i v)` to Velvet's pure
value update `f s`. Sound only when any mutated alias is dead in `R_out`! -/
theorem ts_arrSet_nat {σ₁ σ₂ : Type _}
    {R_in : State → σ₁ → Prop} {R_out : State → σ₂ → Prop}
    {arrName : String} {idxE valE : Expr} {f : σ₁ → σ₂}
    (h : ∀ st s, R_in st s →
      ∃ (loc : Nat) (xs : Array Int) (i : Nat) (v : Int),
        st.env.get? arrName = some (.arrRef loc) ∧
        st.heap[loc]? = some xs ∧
        evalExpr st idxE = some (.int ↑i) ∧
        evalExpr st valE = some (.int v) ∧
        i < xs.size ∧
        R_out (st.setArr loc (xs.set! i v)) (f s)) :
    tsStmtSim R_in R_out (.arrSet arrName idxE valE) (fun s => pure (f s)) := by
  intro st s hrel
  rcases h st s hrel with ⟨loc, xs, i, v, ha, hh, hi, hv, hlt, hrout⟩
  constructor
  · intro st' hc
    rcases stmtEval_arrSet_iff.mp hc with ⟨loc', xs', i', v', ha', hh', hi', hv', _, _, heq⟩ | ⟨_, hne⟩
    · rw [ha] at ha'; cases Option.some.inj ha'
      rw [hh] at hh'; cases Option.some.inj hh'
      rw [hi] at hi'; cases Option.some.inj hi'
      rw [hv] at hv'; cases Option.some.inj hv'
      simp only [Int.toNat_natCast] at heq
      cases heq
      exact ⟨f s, rfl, hrout⟩
    · cases hne
  · intro hf
    rcases stmtEval_arrSet_iff.mp hf with ⟨_, _, _, _, _, _, _, _, _, _, hne⟩ | ⟨hbad, _⟩
    · cases hne
    · exact False.elim (hbad loc xs ↑i v ha hh hi hv ⟨Int.natCast_nonneg i, by simpa using hlt⟩)

theorem ts_seq_cont {σ₁ σ₂ σ₃ : Type _}
    {R₁ : State → σ₁ → Prop} {R₂ : State → σ₂ → Prop} {R₃ : State → σ₃ → Prop}
    {s1 s2 : Stmt} {p₁ : σ₁ → Option σ₂} {p₂ : σ₂ → Option σ₃}
    (h1 : tsStmtSim R₁ R₂ s1 p₁)
    (h2 : tsStmtSim R₂ R₃ s2 p₂) :
    tsStmtSim R₁ R₃ (.seq s1 s2) (fun s => p₁ s >>= p₂) := by
  apply Sim.comp h1 h2
  · intro st st'' hcont
    rcases stmtEval_seq_elim hcont with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
    · exact ⟨st', h1', h2'⟩
    · cases hne
    · cases hne
    · cases hne
    · cases hne
  · intro st hfail
    rcases stmtEval_seq_elim hfail with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1f, _⟩
    · exact Or.inr ⟨st', h1', h2'⟩
    · cases hne
    · cases hne
    · cases hne
    · exact Or.inl h1f

theorem ts_ite_cont {σ₁ σ₂ : Type _}
    {R_in : State → σ₁ → Prop} {R_out : State → σ₂ → Prop}
    {c : Expr} {thn els : Stmt}
    {c_tgt : σ₁ → Prop} [DecidablePred c_tgt]
    {p₁ p₂ : σ₁ → Option σ₂}
    (hcond : ∀ st s, R_in st s → evalExpr st c = some (.bool (decide (c_tgt s))))
    (hthen : tsStmtSim (fun st s => R_in st s ∧ c_tgt s) R_out thn p₁)
    (helse : tsStmtSim (fun st s => R_in st s ∧ ¬ c_tgt s) R_out els p₂) :
    tsStmtSim R_in R_out (.ite c thn els) (fun s => if c_tgt s then p₁ s else p₂ s) := by
  intro st s hrel
  have hc_eval := hcond st s hrel
  by_cases hc : c_tgt s
  · simp only [hc, decide_true] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hs, hf⟩ := hthen st s ⟨hrel, hc⟩
    constructor
    · intro st' hcont
      rcases stmtEval_ite_elim hcont with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact hs st' ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact hf ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
  · simp only [hc, decide_false] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hs, hf⟩ := helse st s ⟨hrel, hc⟩
    constructor
    · intro st' hcont
      rcases stmtEval_ite_elim hcont with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact hs st' he
      · exact False.elim (hnotb false hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact hf he
      · exact False.elim (hnotb false hc_eval)

/-- Dependent conditional (`if h : c_tgt s then p₁ s h else p₂ s h`), matching
Velvet's narrowing branches such as `incrementNullish`. -/
theorem ts_dite_cont {σ₁ σ₂ : Type _}
    {R_in : State → σ₁ → Prop} {R_out : State → σ₂ → Prop}
    {c : Expr} {thn els : Stmt}
    {c_tgt : σ₁ → Prop} [DecidablePred c_tgt]
    {p₁ : (s : σ₁) → c_tgt s → Option σ₂}
    {p₂ : (s : σ₁) → ¬ c_tgt s → Option σ₂}
    (hcond : ∀ st s, R_in st s → evalExpr st c = some (.bool (decide (c_tgt s))))
    (hthen : ∀ s (h : c_tgt s),
      tsStmtSim (fun st (_ : Unit) => R_in st s) (fun st s' => R_out st s') thn (fun _ => p₁ s h))
    (helse : ∀ s (h : ¬ c_tgt s),
      tsStmtSim (fun st (_ : Unit) => R_in st s) (fun st s' => R_out st s') els (fun _ => p₂ s h)) :
    tsStmtSim R_in R_out (.ite c thn els) (fun s => if h : c_tgt s then p₁ s h else p₂ s h) := by
  intro st s hrel
  have hc_eval := hcond st s hrel
  by_cases hc : c_tgt s
  · simp only [hc, decide_true] at hc_eval
    simp only [hc, ↓reduceDIte]
    have ⟨hs, hf⟩ := hthen s hc st () hrel
    constructor
    · intro st' hcont
      rcases stmtEval_ite_elim hcont with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact hs st' ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact hf ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
  · simp only [hc, decide_false] at hc_eval
    simp only [hc, ↓reduceDIte]
    have ⟨hs, hf⟩ := helse s hc st () hrel
    constructor
    · intro st' hcont
      rcases stmtEval_ite_elim hcont with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact hs st' he
      · exact False.elim (hnotb false hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact hf he
      · exact False.elim (hnotb false hc_eval)

/-! ## Loop-body rules (`tsLoopBodySim`: supports `yield` and `break` compositionally!) -/

theorem ts_break_step {σ : Type} {R_in R_y R_d : State → σ → Prop}
    (hdone : ∀ st s, R_in st s → R_d st s) :
    tsLoopBodySim R_in R_y R_d .breakStmt (fun s => pure (.done s)) := by
  intro st s hrel
  constructor
  · rintro (st' | st') hsucc
    · exact nomatch stmtEval_break_iff.mp hsucc
    · cases stmtEval_break_iff.mp hsucc
      exact ⟨.done s, rfl, hdone st s hrel⟩
  · intro hf
    exact nomatch stmtEval_break_iff.mp hf

theorem ts_skip_step {σ : Type} {R_in R_y R_d : State → σ → Prop}
    (hyield : ∀ st s, R_in st s → R_y st s) :
    tsLoopBodySim R_in R_y R_d .skip (fun s => pure (.yield s)) := by
  intro st s hrel
  constructor
  · rintro (st' | st') hsucc
    · cases stmtEval_skip_iff.mp hsucc
      exact ⟨.yield s, rfl, hyield st s hrel⟩
    · exact nomatch stmtEval_skip_iff.mp hsucc
  · intro hf
    exact nomatch stmtEval_skip_iff.mp hf

theorem ts_cont_step {σ₁ σ₂ : Type}
    {R_in : State → σ₁ → Prop} {R_y R_d : State → σ₂ → Prop}
    {s : Stmt} {p : σ₁ → Option σ₂}
    (hnj : s.hasNoJump = true)
    (h : tsStmtSim R_in R_y s p) :
    tsLoopBodySim R_in R_y R_d s (fun st => p st >>= fun st' => pure (.yield st')) := by
  intro st s0 hrel
  have ⟨hs, hf⟩ := h st s0 hrel
  have hnobrk := (stmtNoJump_of_hasNoJump hnj st).1
  constructor
  · rintro (st' | st') hsucc
    · rcases hs st' hsucc with ⟨s', hp, hry⟩
      exact ⟨.yield s', by simp [hp], hry⟩
    · exact False.elim (hnobrk st' hsucc)
  · intro hfail
    simp [hf hfail]

theorem ts_seq_step {σ₁ σ₂ σ₃ : Type}
    {R₁ : State → σ₁ → Prop} {R₂ : State → σ₂ → Prop}
    {R_y R_d : State → σ₃ → Prop}
    {s1 s2 : Stmt} {p₁ : σ₁ → Option σ₂} {p₂ : σ₂ → Option (ForInStep σ₃)}
    (hnj : s1.hasNoJump = true)
    (h1 : tsStmtSim R₁ R₂ s1 p₁)
    (h2 : tsLoopBodySim R₂ R_y R_d s2 p₂) :
    tsLoopBodySim R₁ R_y R_d (.seq s1 s2) (fun st => p₁ st >>= p₂) := by
  intro st s0 hrel
  have ⟨h1s, h1f⟩ := h1 st s0 hrel
  have hnobrk := (stmtNoJump_of_hasNoJump hnj st).1
  constructor
  · rintro (st'' | st'') hsucc
    · rcases stmtEval_seq_elim hsucc with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s st' h1' with ⟨s', hp1, hR2⟩
        rcases (h2 st' s' hR2).1 (.inl st'') h2' with ⟨res, hp2, hrel'⟩
        exact ⟨res, by simp [hp1, hp2], hrel'⟩
      · cases hne
      · cases hne
      · cases hne
      · cases hne
    · rcases stmtEval_seq_elim hsucc with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨st', h1b, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s st' h1' with ⟨s', hp1, hR2⟩
        rcases (h2 st' s' hR2).1 (.inr st'') h2' with ⟨res, hp2, hrel'⟩
        exact ⟨res, by simp [hp1, hp2], hrel'⟩
      · cases hne
      · exact False.elim (hnobrk st' h1b)
      · cases hne
      · cases hne
  · intro hfail
    rcases stmtEval_seq_elim hfail with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1f', _⟩
    · rcases h1s st' h1' with ⟨s', hp1, hR2⟩
      simp [hp1, (h2 st' s' hR2).2 h2']
    · cases hne
    · cases hne
    · cases hne
    · simp [h1f h1f']

theorem ts_seq_step_brk {σ₁ σ₂ : Type}
    {R₁ : State → σ₁ → Prop} {R₂ : State → σ₂ → Prop}
    {R_y R_d : State → σ₂ → Prop}
    {s1 s2 : Stmt} {p₁ : σ₁ → Option (ForInStep σ₂)} {p₂ : σ₂ → Option (ForInStep σ₂)}
    (h1 : tsLoopBodySim R₁ R₂ R_d s1 p₁)
    (h2 : tsLoopBodySim R₂ R_y R_d s2 p₂) :
    tsLoopBodySim R₁ R_y R_d (.seq s1 s2) (fun st =>
      p₁ st >>= fun r => match r with
        | .done st' => pure (.done st')
        | .yield st' => p₂ st') := by
  intro st s0 hrel
  have ⟨h1s, h1f⟩ := h1 st s0 hrel
  constructor
  · rintro (st'' | st'') hsucc
    · rcases stmtEval_seq_elim hsucc with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s (.inl st') h1' with ⟨res1, hp1, hrel1⟩
        cases res1 with
        | done _ => exact False.elim hrel1
        | yield s' =>
          rcases (h2 st' s' hrel1).1 (.inl st'') h2' with ⟨res2, hp2, hrel2⟩
          exact ⟨res2, by simp [hp1, hp2], hrel2⟩
      · cases hne
      · cases hne
      · cases hne
      · cases hne
    · rcases stmtEval_seq_elim hsucc with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨st', h1b, heq⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s (.inl st') h1' with ⟨res1, hp1, hrel1⟩
        cases res1 with
        | done _ => exact False.elim hrel1
        | yield s' =>
          rcases (h2 st' s' hrel1).1 (.inr st'') h2' with ⟨res2, hp2, hrel2⟩
          exact ⟨res2, by simp [hp1, hp2], hrel2⟩
      · cases hne
      · cases heq
        rcases h1s (.inr st'') h1b with ⟨res1, hp1, hrel1⟩
        cases res1 with
        | yield _ => exact False.elim hrel1
        | done s' => exact ⟨.done s', by simp [hp1], hrel1⟩
      · cases hne
      · cases hne
  · intro hfail
    rcases stmtEval_seq_elim hfail with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1f', _⟩
    · rcases h1s (.inl st') h1' with ⟨res1, hp1, hrel1⟩
      cases res1 with
      | done _ => exact False.elim hrel1
      | yield s' => simp [hp1, (h2 st' s' hrel1).2 h2']
    · cases hne
    · cases hne
    · cases hne
    · simp [h1f h1f']

theorem ts_ite_step {σ₁ σ₂ : Type}
    {R_in : State → σ₁ → Prop} {R_y R_d : State → σ₂ → Prop}
    {c : Expr} {thn els : Stmt}
    {c_tgt : σ₁ → Prop} [DecidablePred c_tgt]
    {p₁ p₂ : σ₁ → Option (ForInStep σ₂)}
    (hcond : ∀ st s, R_in st s → evalExpr st c = some (.bool (decide (c_tgt s))))
    (hthen : tsLoopBodySim (fun st s => R_in st s ∧ c_tgt s) R_y R_d thn p₁)
    (helse : tsLoopBodySim (fun st s => R_in st s ∧ ¬ c_tgt s) R_y R_d els p₂) :
    tsLoopBodySim R_in R_y R_d (.ite c thn els) (fun s => if c_tgt s then p₁ s else p₂ s) := by
  intro st s hrel
  have hc_eval := hcond st s hrel
  by_cases hc : c_tgt s
  · simp only [hc, decide_true] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hs, hf⟩ := hthen st s ⟨hrel, hc⟩
    constructor
    · rintro (st' | st') hsucc
      · rcases stmtEval_ite_elim hsucc with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
        · exact hs (.inl st') ht
        · rw [hc_eval] at hfalse; cases hfalse
        · exact False.elim (hnotb true hc_eval)
      · rcases stmtEval_ite_elim hsucc with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
        · exact hs (.inr st') ht
        · rw [hc_eval] at hfalse; cases hfalse
        · exact False.elim (hnotb true hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact hf ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
  · simp only [hc, decide_false] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hs, hf⟩ := helse st s ⟨hrel, hc⟩
    constructor
    · rintro (st' | st') hsucc
      · rcases stmtEval_ite_elim hsucc with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
        · rw [hc_eval] at htrue; cases htrue
        · exact hs (.inl st') he
        · exact False.elim (hnotb false hc_eval)
      · rcases stmtEval_ite_elim hsucc with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
        · rw [hc_eval] at htrue; cases htrue
        · exact hs (.inr st') he
        · exact False.elim (hnotb false hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact hf he
      · exact False.elim (hnotb false hc_eval)

/-- One-shot `while` loop rule matching Velvet 2's `elabDoWhileVelvet`. -/
theorem ts_whileLoopTotal_cond {σ : Type}
    {R_inv : State → σ → Prop} {R_done : State → σ → Prop}
    {c : Expr} {body : Stmt}
    {c_tgt : σ → Prop} [DecidablePred c_tgt]
    {p_body : σ → Option (ForInStep σ)}
    {inv_v done_v : σ → Prop} {meas_v : σ → Named.Measure}
    (hcond : ∀ st s, R_inv st s → evalExpr st c = some (.bool (decide (c_tgt s))))
    (hbody : tsLoopBodySim (fun st s => R_inv st s ∧ c_tgt s) R_inv R_done body p_body)
    (hdone : ∀ st s, R_inv st s → ¬ c_tgt s → R_done st s)
    (hnc : body.hasNoCont = true := by rfl) :
    tsStmtSim R_inv R_done (.whileLoop c body)
      (fun s => Loop.Gadget.whileLoopTotal s
        (fun _ s => if c_tgt s then p_body s else pure (.done s))
        inv_v done_v meas_v) := by
  let LoopSucc (n : Nat) (st st' : State) : Prop :=
    evalStmt n (.whileLoop c body) st = some (.cont st')
  let LoopFail (n : Nat) (st : State) : Prop :=
    evalStmt n (.whileLoop c body) st = some .fail
  let StepYield (st st' : State) : Prop :=
    evalExpr st c = some (.bool true) ∧ StmtEval body st (.cont st')
  let StepDone (st st' : State) : Prop :=
    (evalExpr st c = some (.bool false) ∧ st' = st) ∨
    (evalExpr st c = some (.bool true) ∧ StmtEval body st (.brk st'))
  let StepFail (st : State) : Prop :=
    (∀ b, evalExpr st c ≠ some (.bool b)) ∨
    (evalExpr st c = some (.bool true) ∧ StmtEval body st .fail)
  have hstep : Sim R_inv (LoopStepRel R_inv R_done) (LoopStepSucc StepYield StepDone) StepFail
      (fun s => if c_tgt s then p_body s else pure (.done s)) := by
    intro st s hrel
    have hc_eval := hcond st s hrel
    by_cases hc : c_tgt s
    · simp only [hc, decide_true] at hc_eval
      simp only [hc, ↓reduceIte]
      have ⟨hs, hf⟩ := hbody st s ⟨hrel, hc⟩
      constructor
      · rintro (st' | st') hsucc
        · exact hs (.inl st') hsucc.2
        · rcases hsucc with ⟨hfalse, _⟩ | ⟨_, hbrk⟩
          · rw [hc_eval] at hfalse; cases hfalse
          · exact hs (.inr st') hbrk
      · intro hfail
        rcases hfail with hnotb | ⟨_, hbf⟩
        · exact False.elim (hnotb true hc_eval)
        · exact hf hbf
    · simp only [hc, decide_false] at hc_eval
      simp only [hc, ↓reduceIte]
      constructor
      · rintro (st' | st') hsucc
        · dsimp only [LoopStepSucc, StepYield] at hsucc
          rw [hc_eval] at hsucc; cases hsucc.1
        · rcases hsucc with ⟨_, heq⟩ | ⟨htrue, _⟩
          · rw [heq]; exact ⟨.done s, rfl, hdone st s hrel hc⟩
          · rw [hc_eval] at htrue; cases htrue
      · intro hfail
        rcases hfail with hnotb | ⟨htrue, _⟩
        · exact False.elim (hnotb false hc_eval)
        · rw [hc_eval] at htrue; cases htrue
  exact Sim.whileLoopTotal
    (R_inv := R_inv) (R_done := R_done)
    (StepYield := StepYield) (StepDone := StepDone) (StepFail := StepFail)
    (LoopSucc := LoopSucc) (LoopFail := LoopFail)
    (body_tgt := fun _ s => if c_tgt s then p_body s else pure (.done s))
    (inv_v := inv_v) (done_v := done_v) (meas_v := meas_v)
    hstep
    (fun _ _ h => by simp [LoopSucc, evalStmt] at h)
    (fun n st st' h => by
      simp only [LoopSucc, evalStmt] at h
      cases hc : evalExpr st c with
      | none => simp [hc] at h
      | some v =>
        cases v with
        | int _ | null | undefined | arrRef _ => simp [hc] at h
        | bool b =>
          cases b with
          | false =>
            simp only [hc] at h
            exact Or.inl (Or.inl ⟨hc, (ExecRes.cont.inj (Option.some.inj h)).symm⟩)
          | true =>
            simp only [hc] at h
            cases hb : evalStmt n body st with
            | none => simp [hb] at h
            | some rb =>
              rw [hb] at h
              cases rb with
              | cont st_mid => exact Or.inr ⟨st_mid, ⟨hc, ⟨n, hb⟩⟩, h⟩
              | contLoop st_mid => exact False.elim (noCont_of_hasNoCont hnc st st_mid ⟨n, hb⟩)
              | brk st_brk =>
                exact Or.inl (Or.inr ⟨hc, by
                  have heq := ExecRes.cont.inj (Option.some.inj h)
                  subst heq; exact ⟨n, hb⟩⟩)
              | ret _ _ | fail => simp at h)
    (fun _ h => by simp [LoopFail, evalStmt] at h)
    (fun n st h => by
      simp only [LoopFail, evalStmt] at h
      cases hc : evalExpr st c with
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
            cases hb : evalStmt n body st with
            | none => simp [hb] at h
            | some rb =>
              rw [hb] at h
              cases rb with
              | cont st_mid => exact Or.inr ⟨st_mid, ⟨hc, ⟨n, hb⟩⟩, h⟩
              | contLoop st_mid => exact False.elim (noCont_of_hasNoCont hnc st st_mid ⟨n, hb⟩)
              | brk _ | ret _ _ => simp at h
              | fail => exact Or.inl (Or.inr ⟨hc, ⟨n, hb⟩⟩))

/-! ## Frontier 1A: `for..of` ↔ Velvet `forIn [:xs.size]` (`arrayContains`) -/

private theorem range'_head_or_size {k n : Nat} (hk : k ≤ n) :
    (match List.range' k (n - k) with | a :: _ => a | [] => n) = k := by
  cases hdiff : n - k with
  | zero =>
    have heq : k = n := by omega
    simp [List.range', heq]
  | succ m =>
    simp [List.range']

/-- Forward simulation rule validating JS `for (const elemVar of arrE) { body }`
against Velvet 2's `for _x_idx in [:xs.size] do ...` (`forInPureWithInvAndDone`). -/
theorem ts_forOf_range {σ : Type}
    {elemVar : String} {arrE : Expr} {body : Stmt}
    {loc : Nat} {xs : Array Int}
    {R_in : State → σ → Prop}
    {R_inv : Nat → State → σ → Prop}
    {R_done : State → σ → Prop}
    {body_tgt : Nat → σ → Option (ForInStep σ)}
    {inv_v : List Nat → Nat → List Nat → σ → Prop}
    {done_v : List Nat → σ → Prop}
    (harr : ∀ st s, R_in st s →
      evalExpr st arrE = some (.arrRef loc) ∧ st.heap[loc]? = some xs ∧ R_inv 0 st s)
    (hheap : ∀ k st s, k ≤ xs.size → R_inv k st s → st.heap[loc]? = some xs)
    (hbody : ∀ k, k < xs.size →
      tsLoopBodySim
        (fun st s => ∃ st₀, R_inv k st₀ s ∧ st = st₀.setEnv elemVar (.int xs[k]!))
        (R_inv (k + 1)) R_done body (body_tgt k))
    (hdone : ∀ st s, R_inv xs.size st s → R_done st s)
    (hnc : body.hasNoCont = true := by rfl) :
    tsStmtSim R_in R_done (.forOf elemVar arrE body)
      (fun s => Loop.Gadget.forInPureWithInvAndDone [:xs.size] s body_tgt inv_v done_v) := by
  let R_list (ks : List Nat) (st : State) (s : σ) : Prop :=
    ∃ k, k ≤ xs.size ∧ ks = List.range' k (xs.size - k) ∧ R_inv k st s
  let idxOf (ks : List Nat) : Nat := match ks with | a :: _ => a | [] => xs.size
  let LoopSucc (ks : List Nat) (st st' : State) : Prop :=
    ∃ f, evalForOf f elemVar loc (idxOf ks) body st = some (.cont st')
  let LoopFail (ks : List Nat) (st : State) : Prop :=
    ∃ f, evalForOf f elemVar loc (idxOf ks) body st = some .fail
  let StepYield (k : Nat) (st st' : State) : Prop :=
    k < xs.size ∧ StmtCont body (st.setEnv elemVar (.int xs[k]!)) st'
  let StepDone (k : Nat) (st st' : State) : Prop :=
    k < xs.size ∧ StmtBrk body (st.setEnv elemVar (.int xs[k]!)) st'
  let StepFail (k : Nat) (st : State) : Prop :=
    k < xs.size ∧ StmtFail body (st.setEnv elemVar (.int xs[k]!))
  have hrange_sim :
      Sim (R_list (List.range xs.size)) R_done
        (LoopSucc (List.range xs.size)) (LoopFail (List.range xs.size))
        (fun s => Loop.Gadget.forInPureWithInvAndDone [:xs.size] s body_tgt inv_v done_v) := by
    apply Sim.forInRange
      (R_inv := R_list) (R_done := R_done)
      (StepYield := StepYield) (StepDone := StepDone) (StepFail := StepFail)
      (LoopSucc := LoopSucc) (LoopFail := LoopFail)
      (body_tgt := body_tgt) (inv_v := inv_v) (done_v := done_v)
    · -- hstep
      intro a as st s ⟨k, hk, hks, hrinv⟩
      cases hdiff : xs.size - k with
      | zero => rw [hdiff] at hks; simp [List.range'] at hks
      | succ m =>
        rw [hdiff] at hks
        simp only [List.range'] at hks
        cases hks
        have halt : a < xs.size := by omega
        have hdiff' : xs.size - (a + 1) = m := by omega
        have ⟨hbs, hbf⟩ := hbody a halt (st.setEnv elemVar (.int xs[a]!)) s ⟨st, hrinv, rfl⟩
        constructor
        · rintro (st' | st') hsucc
          · rcases hbs (.inl st') hsucc.2 with ⟨res, hbt, hrres⟩
            cases res with
            | done _ => exact False.elim hrres
            | yield s' =>
              exact ⟨.yield s', hbt, ⟨a + 1, by omega, by rw [hdiff'], hrres⟩⟩
          · rcases hbs (.inr st') hsucc.2 with ⟨res, hbt, hrres⟩
            cases res with
            | yield _ => exact False.elim hrres
            | done s' => exact ⟨.done s', hbt, hrres⟩
        · intro hfail
          exact hbf hfail.2
    · -- hNilSucc
      intro st s st' ⟨k, hk, hks, hrinv⟩ ⟨f, hf⟩
      have hkeq : k = xs.size := by
        cases hdiff : xs.size - k with
        | zero => omega
        | succ m => rw [hdiff] at hks; simp [List.range'] at hks
      subst hkeq
      have hhl := hheap xs.size st s (Nat.le_refl _) hrinv
      cases f with
      | zero => simp [evalForOf] at hf
      | succ f' =>
        simp [evalForOf, idxOf, hhl] at hf
        exact hf.symm
    · -- hNilDone
      intro st s ⟨k, hk, hks, hrinv⟩
      have hkeq : k = xs.size := by
        cases hdiff : xs.size - k with
        | zero => omega
        | succ m => rw [hdiff] at hks; simp [List.range'] at hks
      subst hkeq
      exact hdone st s hrinv
    · -- hNilFail
      intro st s ⟨k, hk, hks, hrinv⟩ ⟨f, hf⟩
      have hkeq : k = xs.size := by
        cases hdiff : xs.size - k with
        | zero => omega
        | succ m => rw [hdiff] at hks; simp [List.range'] at hks
      subst hkeq
      have hhl := hheap xs.size st s (Nat.le_refl _) hrinv
      cases f with
      | zero => simp [evalForOf] at hf
      | succ f' => simp [evalForOf, idxOf, hhl] at hf
    · -- hConsSucc
      intro a as st s st' ⟨k, hk, hks, hrinv⟩ ⟨f, hf⟩
      cases hdiff : xs.size - k with
      | zero => rw [hdiff] at hks; simp [List.range'] at hks
      | succ m =>
        rw [hdiff] at hks
        simp only [List.range'] at hks
        cases hks
        have halt : a < xs.size := by omega
        have hhl := hheap a st s hk hrinv
        have hget : xs[a]! = xs[a] := getElem!_pos xs a halt
        have hidx_as : idxOf (List.range' (a + 1) m) = a + 1 := by
          have hdiff' : m = xs.size - (a + 1) := by omega
          rw [hdiff']
          exact range'_head_or_size (by omega)
        cases f with
        | zero => simp [evalForOf] at hf
        | succ f' =>
          simp only [evalForOf, idxOf, hhl, halt, ↓reduceDIte] at hf
          cases hbr : evalStmt f' body (st.setEnv elemVar (.int xs[a])) with
          | none => simp [hbr] at hf
          | some rb =>
            simp only [hbr] at hf
            cases rb with
            | cont st_mid =>
              refine Or.inr ⟨st_mid, ⟨halt, ?_⟩, ⟨f', by rw [hidx_as]; exact hf⟩⟩
              rw [hget]; exact ⟨f', hbr⟩
            | contLoop st_mid =>
              exact False.elim (noCont_of_hasNoCont hnc _ st_mid ⟨f', hbr⟩)
            | brk st_brk =>
              have heq := ExecRes.cont.inj (Option.some.inj hf)
              subst heq
              refine Or.inl ⟨halt, ?_⟩
              rw [hget]; exact ⟨f', hbr⟩
            | ret _ _ | fail => simp at hf
    · -- hConsFail
      intro a as st s ⟨k, hk, hks, hrinv⟩ ⟨f, hf⟩
      cases hdiff : xs.size - k with
      | zero => rw [hdiff] at hks; simp [List.range'] at hks
      | succ m =>
        rw [hdiff] at hks
        simp only [List.range'] at hks
        cases hks
        have halt : a < xs.size := by omega
        have hhl := hheap a st s hk hrinv
        have hget : xs[a]! = xs[a] := getElem!_pos xs a halt
        have hidx_as : idxOf (List.range' (a + 1) m) = a + 1 := by
          have hdiff' : m = xs.size - (a + 1) := by omega
          rw [hdiff']
          exact range'_head_or_size (by omega)
        cases f with
        | zero => simp [evalForOf] at hf
        | succ f' =>
          simp only [evalForOf, idxOf, hhl, halt, ↓reduceDIte] at hf
          cases hbr : evalStmt f' body (st.setEnv elemVar (.int xs[a])) with
          | none => simp [hbr] at hf
          | some rb =>
            simp only [hbr] at hf
            cases rb with
            | cont st_mid =>
              refine Or.inr ⟨st_mid, ⟨halt, ?_⟩, ⟨f', by rw [hidx_as]; exact hf⟩⟩
              rw [hget]; exact ⟨f', hbr⟩
            | contLoop st_mid =>
              exact False.elim (noCont_of_hasNoCont hnc _ st_mid ⟨f', hbr⟩)
            | brk _ | ret _ _ => simp at hf
            | fail =>
              refine Or.inl ⟨halt, ?_⟩
              rw [hget]; exact ⟨f', hbr⟩
  -- Connect `.forOf` to `LoopSucc`/`LoopFail (List.range xs.size)`
  intro st s hrel
  have ⟨harr_ev, hhl, hrinv0⟩ := harr st s hrel
  have hr_list0 : R_list (List.range xs.size) st s :=
    ⟨0, Nat.zero_le _, by simp [List.range_eq_range'], hrinv0⟩
  have hidx0 : idxOf (List.range xs.size) = 0 := by
    rw [List.range_eq_range']
    simpa using range'_head_or_size (k := 0) (n := xs.size) (Nat.zero_le _)
  have ⟨hs, hf⟩ := hrange_sim st s hr_list0
  constructor
  · intro st' ⟨f, hcont⟩
    cases f with
    | zero => simp [evalStmt] at hcont
    | succ f' =>
      simp only [evalStmt, harr_ev, hhl] at hcont
      exact hs st' ⟨f', by rw [hidx0]; exact hcont⟩
  · intro ⟨f, hfail⟩
    cases f with
    | zero => simp [evalStmt] at hfail
    | succ f' =>
      simp only [evalStmt, harr_ev, hhl] at hfail
      exact hf ⟨f', by rw [hidx0]; exact hfail⟩

/-! ## Frontier 1B: C-style `for` with `continue`-inversion & update duplication (`countOdds`) -/

/-- `continue` inside a C-style `for` loop executes the duplicated `update` and yields. -/
theorem ts_forBody_continue {σ₁ σ₂ : Type}
    {R_in : State → σ₁ → Prop} {R_y R_d : State → σ₂ → Prop}
    {upd : Stmt} {p_upd : σ₁ → Option σ₂}
    (hnj_upd : upd.hasNoJump = true := by rfl)
    (hupd : tsStmtSim R_in R_y upd p_upd) :
    tsForBodySim R_in R_y R_d .continueStmt upd
      (fun s => p_upd s >>= fun s' => pure (.yield s')) := by
  intro st s hrel
  have ⟨hus, huf⟩ := hupd st s hrel
  have ⟨hnobrk_u, hnocont_u, _⟩ := stmtNoJump_of_hasNoJump hnj_upd st
  constructor
  · rintro (st'' | st'') hsucc
    · rcases hsucc with ⟨st', hc | hcl, huc⟩
      · exact nomatch stmtEval_continue_iff.mp hc
      · cases stmtEval_continue_iff.mp hcl
        rcases hus st'' huc with ⟨s', hpu, hry⟩
        exact ⟨.yield s', by simp [hpu], hry⟩
    · exact nomatch stmtEval_continue_iff.mp hsucc
  · intro hfail
    rcases hfail with hbf | ⟨st', hbc, huf'⟩
    · exact nomatch stmtEval_continue_iff.mp hbf
    · rcases hbc with hc | hcl
      · exact nomatch stmtEval_continue_iff.mp hc
      · cases stmtEval_continue_iff.mp hcl
        rcases huf' with hfail_u | ⟨st'', huc⟩ | ⟨st'', hub⟩
        · simp [huf hfail_u]
        · exact False.elim (hnocont_u st'' huc)
        · exact False.elim (hnobrk_u st'' hub)

/-- Non-jumping `for`-loop body followed by `update` (e.g. `n = n + 1; i = i + 1;`). -/
theorem ts_forBody_cont {σ₁ σ₂ σ₃ : Type}
    {R_in : State → σ₁ → Prop} {R_mid : State → σ₂ → Prop}
    {R_y R_d : State → σ₃ → Prop}
    {body upd : Stmt} {p_body : σ₁ → Option σ₂} {p_upd : σ₂ → Option σ₃}
    (hbody : tsStmtSim R_in R_mid body p_body)
    (hupd : tsStmtSim R_mid R_y upd p_upd)
    (hnj_body : body.hasNoJump = true := by rfl)
    (hnj_upd : upd.hasNoJump = true := by rfl) :
    tsForBodySim R_in R_y R_d body upd
      (fun s => (p_body s >>= p_upd) >>= fun s' => pure (.yield s')) := by
  intro st s hrel
  have ⟨hbs, hbf⟩ := hbody st s hrel
  have ⟨hnobrk_b, hnocont_b, _⟩ := stmtNoJump_of_hasNoJump hnj_body st
  constructor
  · rintro (st'' | st'') hsucc
    · rcases hsucc with ⟨st', hc | hcl, huc⟩
      · rcases hbs st' hc with ⟨s1, hpb, hrm⟩
        rcases (hupd st' s1 hrm).1 st'' huc with ⟨s2, hpu, hry⟩
        exact ⟨.yield s2, by simp [hpb, hpu], hry⟩
      · exact False.elim (hnocont_b st' hcl)
    · exact False.elim (hnobrk_b st'' hsucc)
  · intro hfail
    rcases hfail with hfail_b | ⟨st', hbc, huf'⟩
    · simp [hbf hfail_b]
    · rcases hbc with hc | hcl
      · rcases huf' with hfail_u | ⟨st'', huc⟩ | ⟨st'', hub⟩
        · rcases hbs st' hc with ⟨s1, hpb, hrm⟩
          simp [hpb, (hupd st' s1 hrm).2 hfail_u]
        · exact False.elim ((stmtNoJump_of_hasNoJump hnj_upd st').2.1 st'' huc)
        · exact False.elim ((stmtNoJump_of_hasNoJump hnj_upd st').1 st'' hub)
      · exact False.elim (hnocont_b st' hcl)

/-- Continue-inversion rule: validates `if (c) continue; rest` inside a C-style `for` loop
against Velvet's inverted `if c_tgt then (p_upd >>= yield) else p_rest`! -/
theorem ts_forBody_seq_ite_continue {σ₁ σ₂ : Type}
    {R_in : State → σ₁ → Prop} {R_y R_d : State → σ₂ → Prop}
    {c : Expr} {rest upd : Stmt}
    {c_tgt : σ₁ → Prop} [DecidablePred c_tgt]
    {p_upd : σ₁ → Option σ₂}
    {p_rest : σ₁ → Option (ForInStep σ₂)}
    (hcond : ∀ st s, R_in st s → evalExpr st c = some (.bool (decide (c_tgt s))))
    (hupd : tsStmtSim (fun st s => R_in st s ∧ c_tgt s) R_y upd p_upd)
    (hrest : tsForBodySim (fun st s => R_in st s ∧ ¬ c_tgt s) R_y R_d rest upd p_rest)
    (hnj_upd : upd.hasNoJump = true := by rfl) :
    tsForBodySim R_in R_y R_d (.seq (.ite c .continueStmt .skip) rest) upd
      (fun s => if c_tgt s then (p_upd s >>= fun s' => pure (.yield s')) else p_rest s) := by
  intro st s hrel
  have hc_eval := hcond st s hrel
  by_cases hc : c_tgt s
  · simp only [hc, decide_true] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hus, huf⟩ := hupd st s ⟨hrel, hc⟩
    have ⟨hnobrk_u, hnocont_u, _⟩ := stmtNoJump_of_hasNoJump hnj_upd st
    have hite_only : ∀ r, StmtEval (.ite c .continueStmt .skip) st r → r = .contLoop st := by
      intro r hr
      rcases stmtEval_ite_elim hr with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact stmtEval_continue_iff.mp ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
    constructor
    · rintro (st'' | st'') hsucc
      · rcases hsucc with ⟨st', hseq | hseq, huc⟩
        · rcases stmtEval_seq_elim hseq with ⟨st1, h1, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
          · cases hite_only _ h1
          · cases hne
          · cases hne
          · cases hne
          · cases hne
        · rcases stmtEval_seq_elim hseq with ⟨st1, h1, _⟩ | ⟨st1, h1, heq⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
          · cases hite_only _ h1
          · have hcl := hite_only _ h1; cases hcl; cases heq
            rcases hus st'' huc with ⟨s', hpu, hry⟩
            exact ⟨.yield s', by simp [hpu], hry⟩
          · cases hne
          · cases hne
          · cases hne
      · rcases stmtEval_seq_elim hsucc with ⟨st1, h1, _⟩ | ⟨_, _, hne⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
        · cases hite_only _ h1
        · cases hne
        · cases hite_only _ h1
        · cases hne
        · cases hne
    · intro hfail
      rcases hfail with hbf | ⟨st', hbc, huf'⟩
      · rcases stmtEval_seq_elim hbf with ⟨st1, h1, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1, _⟩
        · cases hite_only _ h1
        · cases hne
        · cases hne
        · cases hne
        · cases hite_only _ h1
      · rcases hbc with hseq | hseq
        · rcases stmtEval_seq_elim hseq with ⟨st1, h1, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
          · cases hite_only _ h1
          · cases hne
          · cases hne
          · cases hne
          · cases hne
        · rcases stmtEval_seq_elim hseq with ⟨st1, h1, _⟩ | ⟨st1, h1, heq⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
          · cases hite_only _ h1
          · have hcl := hite_only _ h1; cases hcl; cases heq
            rcases huf' with hfail_u | ⟨st'', huc⟩ | ⟨st'', hub⟩
            · simp [huf hfail_u]
            · exact False.elim (hnocont_u st'' huc)
            · exact False.elim (hnobrk_u st'' hub)
          · cases hne
          · cases hne
          · cases hne
  · simp only [hc, decide_false] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hrs, hrf⟩ := hrest st s ⟨hrel, hc⟩
    have hite_only : ∀ r, StmtEval (.ite c .continueStmt .skip) st r → r = .cont st := by
      intro r hr
      rcases stmtEval_ite_elim hr with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact stmtEval_skip_iff.mp he
      · exact False.elim (hnotb false hc_eval)
    have hseq_iff : ∀ r, StmtEval (.seq (.ite c .continueStmt .skip) rest) st r → StmtEval rest st r := by
      intro r hr
      rcases stmtEval_seq_elim hr with ⟨st1, h1, h2⟩ | ⟨st1, h1, _⟩ | ⟨st1, h1, _⟩ | ⟨_, st1, h1, _⟩ | ⟨h1, _⟩
      · cases hite_only _ h1; exact h2
      · cases hite_only _ h1
      · cases hite_only _ h1
      · cases hite_only _ h1
      · cases hite_only _ h1
    constructor
    · rintro (st'' | st'') hsucc
      · rcases hsucc with ⟨st', h1 | h1, huc⟩
        · exact hrs (.inl st'') ⟨st', Or.inl (hseq_iff _ h1), huc⟩
        · exact hrs (.inl st'') ⟨st', Or.inr (hseq_iff _ h1), huc⟩
      · exact hrs (.inr st'') (hseq_iff _ hsucc)
    · intro hfail
      rcases hfail with hbf | ⟨st', h1 | h1, hrest_fail⟩
      · exact hrf (Or.inl (hseq_iff _ hbf))
      · exact hrf (Or.inr ⟨st', Or.inl (hseq_iff _ h1), hrest_fail⟩)
      · exact hrf (Or.inr ⟨st', Or.inr (hseq_iff _ h1), hrest_fail⟩)

/-- Forward simulation rule validating C-style `for (init; cond; upd) { body }` (including `continue`)
against Velvet 2's lowered `p_init >>= fun s => whileLoopTotal s ...`. -/
theorem ts_forLoop_while_total {σ₁ σ₂ : Type}
    {R_in : State → σ₁ → Prop}
    {R_inv : State → σ₂ → Prop} {R_done : State → σ₂ → Prop}
    {init upd body : Stmt} {c : Expr}
    {c_tgt : σ₂ → Prop} [DecidablePred c_tgt]
    {p_init : σ₁ → Option σ₂}
    {p_body : σ₂ → Option (ForInStep σ₂)}
    {inv_v done_v : σ₂ → Prop} {meas_v : σ₂ → Named.Measure}
    (hinit : tsStmtSim R_in R_inv init p_init)
    (hcond : ∀ st s, R_inv st s → evalExpr st c = some (.bool (decide (c_tgt s))))
    (hbody : tsForBodySim (fun st s => R_inv st s ∧ c_tgt s) R_inv R_done body upd p_body)
    (hdone : ∀ st s, R_inv st s → ¬ c_tgt s → R_done st s)
    (hnc_init : init.hasNoCont = true := by rfl) :
    tsStmtSim R_in R_done (.forLoop init c upd body)
      (fun s => p_init s >>= fun s1 =>
        Loop.Gadget.whileLoopTotal s1
          (fun _ s2 => if c_tgt s2 then p_body s2 else pure (.done s2))
          inv_v done_v meas_v) := by
  let TailSucc (n : Nat) (st st' : State) : Prop :=
    evalForTail n c upd body st = some (.cont st')
  let TailFail (n : Nat) (st : State) : Prop :=
    evalForTail n c upd body st = some .fail
  let StepYield (st st' : State) : Prop :=
    evalExpr st c = some (.bool true) ∧ ForBodyYield body upd st st'
  let StepDone (st st' : State) : Prop :=
    (evalExpr st c = some (.bool false) ∧ st' = st) ∨
    (evalExpr st c = some (.bool true) ∧ StmtBrk body st st')
  let StepFail (st : State) : Prop :=
    (∀ b, evalExpr st c ≠ some (.bool b)) ∨
    (evalExpr st c = some (.bool true) ∧ ForBodyFail body upd st)
  have hstep : Sim R_inv (LoopStepRel R_inv R_done) (LoopStepSucc StepYield StepDone) StepFail
      (fun s => if c_tgt s then p_body s else pure (.done s)) := by
    intro st s hrel
    have hc_eval := hcond st s hrel
    by_cases hc : c_tgt s
    · simp only [hc, decide_true] at hc_eval
      simp only [hc, ↓reduceIte]
      have ⟨hs, hf⟩ := hbody st s ⟨hrel, hc⟩
      constructor
      · rintro (st' | st') hsucc
        · exact hs (.inl st') hsucc.2
        · rcases hsucc with ⟨hfalse, _⟩ | ⟨_, hbrk⟩
          · rw [hc_eval] at hfalse; cases hfalse
          · exact hs (.inr st') hbrk
      · intro hfail
        rcases hfail with hnotb | ⟨_, hbf⟩
        · exact False.elim (hnotb true hc_eval)
        · exact hf hbf
    · simp only [hc, decide_false] at hc_eval
      simp only [hc, ↓reduceIte]
      constructor
      · rintro (st' | st') hsucc
        · dsimp only [LoopStepSucc, StepYield] at hsucc
          rw [hc_eval] at hsucc; cases hsucc.1
        · rcases hsucc with ⟨_, heq⟩ | ⟨htrue, _⟩
          · rw [heq]; exact ⟨.done s, rfl, hdone st s hrel hc⟩
          · rw [hc_eval] at htrue; cases htrue
      · intro hfail
        rcases hfail with hnotb | ⟨htrue, _⟩
        · exact False.elim (hnotb false hc_eval)
        · rw [hc_eval] at htrue; cases htrue
  have htail : Sim R_inv R_done (fun st st' => ∃ n, TailSucc n st st') (fun st => ∃ n, TailFail n st)
      (fun s1 => Loop.Gadget.whileLoopTotal s1
        (fun _ s2 => if c_tgt s2 then p_body s2 else pure (.done s2))
        inv_v done_v meas_v) := by
    exact Sim.whileLoopTotal
      (R_inv := R_inv) (R_done := R_done)
      (StepYield := StepYield) (StepDone := StepDone) (StepFail := StepFail)
      (LoopSucc := TailSucc) (LoopFail := TailFail)
      (body_tgt := fun _ s2 => if c_tgt s2 then p_body s2 else pure (.done s2))
      (inv_v := inv_v) (done_v := done_v) (meas_v := meas_v)
      hstep
      (fun _ _ h => by simp [TailSucc, evalForTail] at h)
      (fun n st st' h => by
        simp only [TailSucc, evalForTail] at h
        cases hc : evalExpr st c with
        | none => simp [hc] at h
        | some v =>
          cases v with
          | int _ | null | undefined | arrRef _ => simp [hc] at h
          | bool b =>
            cases b with
            | false =>
              simp only [hc] at h
              exact Or.inl (Or.inl ⟨hc, (ExecRes.cont.inj (Option.some.inj h)).symm⟩)
            | true =>
              simp only [hc] at h
              cases hb : evalStmt n body st with
              | none => simp [hb] at h
              | some rb =>
                simp only [hb] at h
                cases rb with
                | cont st1 =>
                  cases hu : evalStmt n upd st1 with
                  | none => simp [hu] at h
                  | some ru =>
                    simp only [hu] at h
                    cases ru with
                    | cont st2 => exact Or.inr ⟨st2, ⟨hc, ⟨st1, Or.inl ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, h⟩
                    | contLoop _ | brk _ | ret _ _ | fail => simp at h
                | contLoop st1 =>
                  cases hu : evalStmt n upd st1 with
                  | none => simp [hu] at h
                  | some ru =>
                    simp only [hu] at h
                    cases ru with
                    | cont st2 => exact Or.inr ⟨st2, ⟨hc, ⟨st1, Or.inr ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, h⟩
                    | contLoop _ | brk _ | ret _ _ | fail => simp at h
                | brk st_brk =>
                  exact Or.inl (Or.inr ⟨hc, by
                    have heq := ExecRes.cont.inj (Option.some.inj h)
                    subst heq; exact ⟨n, hb⟩⟩)
                | ret _ _ | fail => simp at h)
      (fun _ h => by simp [TailFail, evalForTail] at h)
      (fun n st h => by
        simp only [TailFail, evalForTail] at h
        cases hc : evalExpr st c with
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
              cases hb : evalStmt n body st with
              | none => simp [hb] at h
              | some rb =>
                simp only [hb] at h
                cases rb with
                | cont st1 =>
                  cases hu : evalStmt n upd st1 with
                  | none => simp [hu] at h
                  | some ru =>
                    simp only [hu] at h
                    cases ru with
                    | cont st2 => exact Or.inr ⟨st2, ⟨hc, ⟨st1, Or.inl ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, h⟩
                    | contLoop st2 => exact Or.inl (Or.inr ⟨hc, Or.inr ⟨st1, Or.inl ⟨n, hb⟩, Or.inr (Or.inl ⟨st2, ⟨n, hu⟩⟩)⟩⟩)
                    | brk st2 => exact Or.inl (Or.inr ⟨hc, Or.inr ⟨st1, Or.inl ⟨n, hb⟩, Or.inr (Or.inr ⟨st2, ⟨n, hu⟩⟩)⟩⟩)
                    | ret _ _ => simp at h
                    | fail => exact Or.inl (Or.inr ⟨hc, Or.inr ⟨st1, Or.inl ⟨n, hb⟩, Or.inl ⟨n, hu⟩⟩⟩)
                | contLoop st1 =>
                  cases hu : evalStmt n upd st1 with
                  | none => simp [hu] at h
                  | some ru =>
                    simp only [hu] at h
                    cases ru with
                    | cont st2 => exact Or.inr ⟨st2, ⟨hc, ⟨st1, Or.inr ⟨n, hb⟩, ⟨n, hu⟩⟩⟩, h⟩
                    | contLoop st2 => exact Or.inl (Or.inr ⟨hc, Or.inr ⟨st1, Or.inr ⟨n, hb⟩, Or.inr (Or.inl ⟨st2, ⟨n, hu⟩⟩)⟩⟩)
                    | brk st2 => exact Or.inl (Or.inr ⟨hc, Or.inr ⟨st1, Or.inr ⟨n, hb⟩, Or.inr (Or.inr ⟨st2, ⟨n, hu⟩⟩)⟩⟩)
                    | ret _ _ => simp at h
                    | fail => exact Or.inl (Or.inr ⟨hc, Or.inr ⟨st1, Or.inr ⟨n, hb⟩, Or.inl ⟨n, hu⟩⟩⟩)
                | brk _ | ret _ _ => simp at h
                | fail => exact Or.inl (Or.inr ⟨hc, Or.inl ⟨n, hb⟩⟩))
  -- Compose `init` with `htail`
  apply Sim.comp hinit htail
  · intro st st'' ⟨f, hcont⟩
    cases f with
    | zero => simp [evalStmt] at hcont
    | succ f' =>
      simp only [evalStmt] at hcont
      cases h1 : evalStmt f' init st with
      | none => simp [h1] at hcont
      | some r1 =>
        rw [h1] at hcont
        cases r1 with
        | cont st1 => exact ⟨st1, ⟨f', h1⟩, ⟨f', hcont⟩⟩
        | contLoop _ | brk _ | ret _ _ | fail => cases hcont
  · intro st ⟨f, hfail⟩
    cases f with
    | zero => simp [evalStmt] at hfail
    | succ f' =>
      simp only [evalStmt] at hfail
      cases h1 : evalStmt f' init st with
      | none => simp [h1] at hfail
      | some r1 =>
        rw [h1] at hfail
        cases r1 with
        | cont st1 => exact Or.inr ⟨st1, ⟨f', h1⟩, ⟨f', hfail⟩⟩
        | contLoop st1 => exact False.elim (noCont_of_hasNoCont hnc_init st st1 ⟨f', h1⟩)
        | brk _ | ret _ _ => cases hfail
        | fail => exact Or.inl ⟨f', h1⟩

/-! ## Function-level rules (`tsFuncSim`) -/

theorem ts_ret {σ₁ σ₂ : Type _}
    {R_in : State → σ₁ → Prop} {R_out : Val × Heap → σ₂ → Prop}
    {e : Expr} {f : σ₁ → σ₂}
    (he : ∀ st s, R_in st s → ∃ v, evalExpr st e = some v ∧ R_out (v, st.heap) (f s)) :
    tsFuncSim R_in R_out (.ret e) (fun s => pure (f s)) := by
  intro st s hrel
  rcases he st s hrel with ⟨v, hval, hrout⟩
  constructor
  · intro ⟨v', h'⟩ ⟨env', hret⟩
    rcases stmtEval_ret_iff.mp hret with ⟨v'', hval', heq⟩ | ⟨_, hne⟩
    · rw [hval] at hval'; cases Option.some.inj hval'
      cases heq
      exact ⟨f s, rfl, hrout⟩
    · cases hne
  · intro hfail
    rcases hfail with hf | ⟨_, hc⟩ | ⟨_, hcl⟩ | ⟨_, hb⟩
    · rcases stmtEval_ret_iff.mp hf with ⟨_, _, hne⟩ | ⟨hnone, _⟩
      · cases hne
      · rw [hval] at hnone; cases hnone
    · rcases stmtEval_ret_iff.mp hc with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
    · rcases stmtEval_ret_iff.mp hcl with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
    · rcases stmtEval_ret_iff.mp hb with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne

theorem ts_seq_func {σ₁ σ₂ σ₃ : Type _}
    {R₁ : State → σ₁ → Prop} {R₂ : State → σ₂ → Prop} {R₃ : Val × Heap → σ₃ → Prop}
    {s1 s2 : Stmt} {p₁ : σ₁ → Option σ₂} {p₂ : σ₂ → Option σ₃}
    (hnj : s1.hasNoJump = true)
    (h1 : tsStmtSim R₁ R₂ s1 p₁)
    (h2 : tsFuncSim R₂ R₃ s2 p₂) :
    tsFuncSim R₁ R₃ (.seq s1 s2) (fun s => p₁ s >>= p₂) := by
  intro st s hrel
  have ⟨h1s, h1f⟩ := h1 st s hrel
  have ⟨hnobrk, hnocont, hnoret⟩ := stmtNoJump_of_hasNoJump hnj st
  constructor
  · intro res ⟨env'', hret⟩
    rcases stmtEval_seq_elim hret with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨v', st', h1r, _⟩ | ⟨_, hne⟩
    · rcases h1s st' h1' with ⟨s', hp1, hR2⟩
      rcases (h2 st' s' hR2).1 res ⟨env'', h2'⟩ with ⟨s'', hp2, hR3⟩
      exact ⟨s'', by simp [hp1, hp2], hR3⟩
    · cases hne
    · cases hne
    · exact False.elim (hnoret v' st' h1r)
    · cases hne
  · intro hfail
    rcases hfail with hf | ⟨st'', hc⟩ | ⟨st'', hcl⟩ | ⟨st'', hb⟩
    · rcases stmtEval_seq_elim hf with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1f', _⟩
      · rcases h1s st' h1' with ⟨s', hp1, hR2⟩
        simp [hp1, (h2 st' s' hR2).2 (Or.inl h2')]
      · cases hne
      · cases hne
      · cases hne
      · simp [h1f h1f']
    · rcases stmtEval_seq_elim hc with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s st' h1' with ⟨s', hp1, hR2⟩
        simp [hp1, (h2 st' s' hR2).2 (Or.inr (Or.inl ⟨st'', h2'⟩))]
      · cases hne
      · cases hne
      · cases hne
      · cases hne
    · rcases stmtEval_seq_elim hcl with ⟨st', h1', h2'⟩ | ⟨st', h1cl, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s st' h1' with ⟨s', hp1, hR2⟩
        simp [hp1, (h2 st' s' hR2).2 (Or.inr (Or.inr (Or.inl ⟨st'', h2'⟩)))]
      · exact False.elim (hnocont st' h1cl)
      · cases hne
      · cases hne
      · cases hne
    · rcases stmtEval_seq_elim hb with ⟨st', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨st', h1b, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s st' h1' with ⟨s', hp1, hR2⟩
        simp [hp1, (h2 st' s' hR2).2 (Or.inr (Or.inr (Or.inr ⟨st'', h2'⟩)))]
      · cases hne
      · exact False.elim (hnobrk st' h1b)
      · cases hne
      · cases hne

/-- Early-return guard rule: validates `if (c) { thn } else { skip }; rest`
against dependent `if h : c_tgt s then p₁ s h else p₂ s h` (e.g. `classifyNullish`). -/
theorem ts_seq_ite_skip_func {σ₁ σ₂ : Type _}
    {R_in : State → σ₁ → Prop} {R_out : Val × Heap → σ₂ → Prop}
    {c : Expr} {thn rest : Stmt}
    {c_tgt : σ₁ → Prop} [DecidablePred c_tgt]
    {p₁ : (s : σ₁) → c_tgt s → Option σ₂}
    {p₂ : (s : σ₁) → ¬ c_tgt s → Option σ₂}
    (hcond : ∀ st s, R_in st s → evalExpr st c = some (.bool (decide (c_tgt s))))
    (hthen : ∀ s (h : c_tgt s),
      tsFuncSim (fun st (_ : Unit) => R_in st s) R_out thn (fun _ => p₁ s h))
    (hrest : ∀ s (h : ¬ c_tgt s),
      tsFuncSim (fun st (_ : Unit) => R_in st s) R_out rest (fun _ => p₂ s h))
    (hret_only : ∀ st st', ¬ StmtEval thn st (.cont st')) :
    tsFuncSim R_in R_out (.seq (.ite c thn .skip) rest)
      (fun s => if h : c_tgt s then p₁ s h else p₂ s h) := by
  intro st s hrel
  have hc_eval := hcond st s hrel
  by_cases hc : c_tgt s
  · simp only [hc, decide_true] at hc_eval
    simp only [hc, ↓reduceDIte]
    have ⟨hs, hf⟩ := hthen s hc st () hrel
    have hite_to_thn : ∀ r, StmtEval (.ite c thn .skip) st r → StmtEval thn st r := by
      intro r hr
      rcases stmtEval_ite_elim hr with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
    constructor
    · intro res ⟨env', hret⟩
      rcases stmtEval_seq_elim hret with ⟨st', h1, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨v', st', h1, heq⟩ | ⟨_, hne⟩
      · exact False.elim (hret_only st st' (hite_to_thn _ h1))
      · cases hne
      · cases hne
      · cases heq; exact hs res ⟨env', hite_to_thn _ h1⟩
      · cases hne
    · intro hfail
      rcases hfail with hff | ⟨_, hfc⟩ | ⟨_, hfcl⟩ | ⟨_, hfb⟩
      · rcases stmtEval_seq_elim hff with ⟨st', h1, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1, _⟩
        · exact False.elim (hret_only st st' (hite_to_thn _ h1))
        · cases hne
        · cases hne
        · cases hne
        · exact hf (Or.inl (hite_to_thn _ h1))
      · rcases stmtEval_seq_elim hfc with ⟨st', h1, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
        · exact False.elim (hret_only st st' (hite_to_thn _ h1))
        · cases hne
        · cases hne
        · cases hne
        · cases hne
      · rcases stmtEval_seq_elim hfcl with ⟨st', h1, _⟩ | ⟨st', h1, _⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
        · exact False.elim (hret_only st st' (hite_to_thn _ h1))
        · exact hf (Or.inr (Or.inr (Or.inl ⟨st', hite_to_thn _ h1⟩)))
        · cases hne
        · cases hne
        · cases hne
      · rcases stmtEval_seq_elim hfb with ⟨st', h1, _⟩ | ⟨_, _, hne⟩ | ⟨st', h1, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
        · exact False.elim (hret_only st st' (hite_to_thn _ h1))
        · cases hne
        · exact hf (Or.inr (Or.inr (Or.inr ⟨st', hite_to_thn _ h1⟩)))
        · cases hne
        · cases hne
  · simp only [hc, decide_false] at hc_eval
    simp only [hc, ↓reduceDIte]
    have ⟨hs, hf⟩ := hrest s hc st () hrel
    have hite_skip : ∀ r, StmtEval (.ite c thn .skip) st r → r = .cont st := by
      intro r hr
      rcases stmtEval_ite_elim hr with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact stmtEval_skip_iff.mp he
      · exact False.elim (hnotb false hc_eval)
    have hseq_to_rest : ∀ r, StmtEval (.seq (.ite c thn .skip) rest) st r → StmtEval rest st r := by
      intro r hr
      rcases stmtEval_seq_elim hr with ⟨st', h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨h1, _⟩
      · cases hite_skip _ h1; exact h2
      · cases hite_skip _ h1
      · cases hite_skip _ h1
      · cases hite_skip _ h1
      · cases hite_skip _ h1
    constructor
    · intro res ⟨env', hret⟩
      exact hs res ⟨env', hseq_to_rest _ hret⟩
    · intro hfail
      rcases hfail with hff | ⟨st', hfc⟩ | ⟨st', hfcl⟩ | ⟨st', hfb⟩
      · exact hf (Or.inl (hseq_to_rest _ hff))
      · exact hf (Or.inr (Or.inl ⟨st', hseq_to_rest _ hfc⟩))
      · exact hf (Or.inr (Or.inr (Or.inl ⟨st', hseq_to_rest _ hfcl⟩)))
      · exact hf (Or.inr (Or.inr (Or.inr ⟨st', hseq_to_rest _ hfb⟩)))

end LemmaScriptValidate.TS
