import LemmaScriptValidate.Sim
import LemmaScriptValidate.TSCore

/-!
# LemmaScriptValidate.SimRules

Complete syntax-directed forward-simulation rules for `TSCore`, covering:
- `tsStmtSim` (continuing statements),
- `tsLoopBodySim` (loop bodies that may `yield` or `break`),
- `tsFuncSim` (returning function bodies),
- Computable syntactic checkers `Stmt.hasNoRet` and `Stmt.hasNoJump` whose
  soundness lemmas discharge jump-freedom side conditions by `rfl`.
-/

namespace LemmaScriptValidate.TS

open LemmaScriptValidate

/-! ## Big-step inversion lemmas -/

theorem stmtEval_skip_iff {env : Env} {r : ExecRes} :
    StmtEval .skip env r ↔ r = .cont env := by
  constructor
  · rintro ⟨f, hf⟩; cases f with | zero => simp [evalStmt] at hf | succ _ => simp [evalStmt] at hf; exact hf.symm
  · rintro rfl; exact ⟨1, rfl⟩

theorem stmtEval_break_iff {env : Env} {r : ExecRes} :
    StmtEval .breakStmt env r ↔ r = .brk env := by
  constructor
  · rintro ⟨f, hf⟩; cases f with | zero => simp [evalStmt] at hf | succ _ => simp [evalStmt] at hf; exact hf.symm
  · rintro rfl; exact ⟨1, rfl⟩

theorem stmtEval_letDecl_iff {x : String} {e : Expr} {env : Env} {r : ExecRes} :
    StmtEval (.letDecl x e) env r ↔
      (∃ v, evalExpr env e = some v ∧ r = .cont (env.set x v)) ∨
      (evalExpr env e = none ∧ r = .fail) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [evalStmt] at hf
    | succ _ =>
      simp only [evalStmt] at hf
      cases he : evalExpr env e with
      | none => rw [he] at hf; exact Or.inr ⟨rfl, (Option.some.inj hf).symm⟩
      | some v => rw [he] at hf; exact Or.inl ⟨v, rfl, (Option.some.inj hf).symm⟩
  · rintro (⟨v, he, rfl⟩ | ⟨he, rfl⟩)
    · exact ⟨1, by simp [evalStmt, he]⟩
    · exact ⟨1, by simp [evalStmt, he]⟩

theorem stmtEval_assign_iff {x : String} {e : Expr} {env : Env} {r : ExecRes} :
    StmtEval (.assign x e) env r ↔
      (env.has x = true ∧ ∃ v, evalExpr env e = some v ∧ r = .cont (env.set x v)) ∨
      ((env.has x = false ∨ evalExpr env e = none) ∧ r = .fail) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [evalStmt] at hf
    | succ _ =>
      simp only [evalStmt] at hf
      cases hh : env.has x with
      | false =>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at hf
        exact Or.inr ⟨Or.inl rfl, (Option.some.inj hf).symm⟩
      | true =>
        simp only [hh, ↓reduceIte] at hf
        cases he : evalExpr env e with
        | none => rw [he] at hf; exact Or.inr ⟨Or.inr rfl, (Option.some.inj hf).symm⟩
        | some v => rw [he] at hf; exact Or.inl ⟨rfl, v, rfl, (Option.some.inj hf).symm⟩
  · rintro (⟨hh, v, he, rfl⟩ | ⟨hbad, rfl⟩)
    · exact ⟨1, by simp [evalStmt, hh, he]⟩
    · rcases hbad with hh | he
      · exact ⟨1, by simp [evalStmt, hh]⟩
      · cases hh : env.has x <;> exact ⟨1, by simp [evalStmt, hh, he]⟩

theorem stmtEval_ret_iff {e : Expr} {env : Env} {r : ExecRes} :
    StmtEval (.ret e) env r ↔
      (∃ v, evalExpr env e = some v ∧ r = .ret v env) ∨
      (evalExpr env e = none ∧ r = .fail) := by
  constructor
  · rintro ⟨f, hf⟩
    cases f with
    | zero => simp [evalStmt] at hf
    | succ _ =>
      simp only [evalStmt] at hf
      cases he : evalExpr env e with
      | none => rw [he] at hf; exact Or.inr ⟨rfl, (Option.some.inj hf).symm⟩
      | some v => rw [he] at hf; exact Or.inl ⟨v, rfl, (Option.some.inj hf).symm⟩
  · rintro (⟨v, he, rfl⟩ | ⟨he, rfl⟩)
    · exact ⟨1, by simp [evalStmt, he]⟩
    · exact ⟨1, by simp [evalStmt, he]⟩

theorem stmtEval_seq_elim {s1 s2 : Stmt} {env : Env} {r : ExecRes}
    (h : StmtEval (.seq s1 s2) env r) :
    (∃ env', StmtEval s1 env (.cont env') ∧ StmtEval s2 env' r) ∨
    (∃ env', StmtEval s1 env (.brk env') ∧ r = .brk env') ∨
    (∃ v env', StmtEval s1 env (.ret v env') ∧ r = .ret v env') ∨
    (StmtEval s1 env .fail ∧ r = .fail) := by
  rcases h with ⟨f, hf⟩
  cases f with
  | zero => simp [evalStmt] at hf
  | succ n =>
    simp only [evalStmt] at hf
    cases h1 : evalStmt n s1 env with
    | none => simp [h1] at hf
    | some r1 =>
      rw [h1] at hf
      cases r1 with
      | cont env' => exact Or.inl ⟨env', ⟨n, h1⟩, ⟨n, hf⟩⟩
      | brk env' => exact Or.inr (Or.inl ⟨env', ⟨n, h1⟩, (Option.some.inj hf).symm⟩)
      | ret v env' => exact Or.inr (Or.inr (Or.inl ⟨v, env', ⟨n, h1⟩, (Option.some.inj hf).symm⟩))
      | fail => exact Or.inr (Or.inr (Or.inr ⟨⟨n, h1⟩, (Option.some.inj hf).symm⟩))

theorem stmtEval_ite_elim {c : Expr} {thn els : Stmt} {env : Env} {r : ExecRes}
    (h : StmtEval (.ite c thn els) env r) :
    (evalExpr env c = some (.bool true) ∧ StmtEval thn env r) ∨
    (evalExpr env c = some (.bool false) ∧ StmtEval els env r) ∨
    ((∀ b, evalExpr env c ≠ some (.bool b)) ∧ r = .fail) := by
  rcases h with ⟨f, hf⟩
  cases f with
  | zero => simp [evalStmt] at hf
  | succ n =>
    simp only [evalStmt] at hf
    cases hc : evalExpr env c with
    | none => rw [hc] at hf; exact Or.inr (Or.inr ⟨fun _ h' => (by cases h'), (Option.some.inj hf).symm⟩)
    | some v =>
      cases v with
      | bool b =>
        cases b
        · simp only [hc] at hf; exact Or.inr (Or.inl ⟨rfl, ⟨n, hf⟩⟩)
        · simp only [hc] at hf; exact Or.inl ⟨rfl, ⟨n, hf⟩⟩
      | int _ => simp only [hc] at hf; exact Or.inr (Or.inr ⟨fun _ h' => (by cases h'), (Option.some.inj hf).symm⟩)
      | arr _ => simp only [hc] at hf; exact Or.inr (Or.inr ⟨fun _ h' => (by cases h'), (Option.some.inj hf).symm⟩)

/-! ## Computable syntactic checks for jump-freedom (discharged by `rfl`) -/

def Stmt.hasNoRet : Stmt → Bool
  | .skip | .letDecl _ _ | .assign _ _ | .breakStmt => true
  | .ret _ => false
  | .seq s1 s2 => s1.hasNoRet && s2.hasNoRet
  | .ite _ t e => t.hasNoRet && e.hasNoRet
  | .whileLoop _ b => b.hasNoRet

/-- `true` when executing `s` cannot escape via `break` or `return`. -/
def Stmt.hasNoJump : Stmt → Bool
  | .skip | .letDecl _ _ | .assign _ _ => true
  | .breakStmt | .ret _ => false
  | .seq s1 s2 => s1.hasNoJump && s2.hasNoJump
  | .ite _ t e => t.hasNoJump && e.hasNoJump
  | .whileLoop _ b => b.hasNoRet

def StmtNoJump (s : Stmt) (env : Env) : Prop :=
  (∀ env', ¬ StmtEval s env (.brk env')) ∧
  (∀ v env', ¬ StmtEval s env (.ret v env'))

theorem noRet_of_hasNoRet {s : Stmt} (h : s.hasNoRet = true) :
    ∀ env v env', ¬ StmtEval s env (.ret v env') := by
  have aux : ∀ n (s : Stmt), s.hasNoRet = true → ∀ env v env', evalStmt n s env ≠ some (.ret v env') := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ heq; simp [evalStmt] at heq
    | succ k ih =>
      intro s hs env v env' heq
      cases s with
      | skip | breakStmt => simp [evalStmt] at heq
      | letDecl _ e => simp [evalStmt] at heq; split at heq <;> cases heq
      | assign _ e =>
        simp [evalStmt] at heq
        split at heq
        · split at heq <;> cases heq
        · cases heq
      | ret _ => simp [Stmt.hasNoRet] at hs
      | seq s1 s2 =>
        simp only [Stmt.hasNoRet, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases h1 : evalStmt k s1 env with
        | none => simp [h1] at heq
        | some r1 =>
          rw [h1] at heq
          cases r1 with
          | cont env1 => exact ih s2 hs.2 env1 v env' heq
          | brk _ => cases heq
          | ret v1 env1 => exact ih s1 hs.1 env v1 env1 h1
          | fail => cases heq
      | ite c t e =>
        simp only [Stmt.hasNoRet, Bool.and_eq_true] at hs
        simp only [evalStmt] at heq
        cases hc : evalExpr env c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool b =>
            cases b
            · simp only [hc] at heq; exact ih e hs.2 env v env' heq
            · simp only [hc] at heq; exact ih t hs.1 env v env' heq
          | int _ => simp [hc] at heq
          | arr _ => simp [hc] at heq
      | whileLoop c b =>
        simp only [Stmt.hasNoRet] at hs
        simp only [evalStmt] at heq
        cases hc : evalExpr env c with
        | none => simp [hc] at heq
        | some val =>
          cases val with
          | bool bl =>
            cases bl
            · simp [hc] at heq
            · simp only [hc] at heq
              cases hb : evalStmt k b env with
              | none => simp [hb] at heq
              | some rb =>
                rw [hb] at heq
                cases rb with
                | cont env1 => exact ih (.whileLoop c b) hs env1 v env' heq
                | brk _ => cases heq
                | ret v1 env1 => exact ih b hs env v1 env1 hb
                | fail => cases heq
          | int _ => simp [hc] at heq
          | arr _ => simp [hc] at heq
  intro env v env' ⟨n, hn⟩
  exact aux n s h env v env' hn

theorem stmtNoJump_of_hasNoJump {s : Stmt} (h : s.hasNoJump = true) :
    ∀ env, StmtNoJump s env := by
  have aux : ∀ n (s : Stmt), s.hasNoJump = true → ∀ env,
      (∀ env', evalStmt n s env ≠ some (.brk env')) ∧
      (∀ v env', evalStmt n s env ≠ some (.ret v env')) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact ⟨fun _ heq => by simp [evalStmt] at heq, fun _ _ heq => by simp [evalStmt] at heq⟩
    | succ k ih =>
      intro s hs env
      cases s with
      | skip => exact ⟨fun _ heq => by simp [evalStmt] at heq, fun _ _ heq => by simp [evalStmt] at heq⟩
      | breakStmt | ret _ => simp [Stmt.hasNoJump] at hs
      | letDecl _ _ =>
        constructor
        · intro _ heq; simp [evalStmt] at heq; split at heq <;> cases heq
        · intro _ _ heq; simp [evalStmt] at heq; split at heq <;> cases heq
      | assign _ _ =>
        constructor
        · intro _ heq
          simp [evalStmt] at heq
          split at heq
          · split at heq <;> cases heq
          · cases heq
        · intro _ _ heq
          simp [evalStmt] at heq
          split at heq
          · split at heq <;> cases heq
          · cases heq
      | seq s1 s2 =>
        simp only [Stmt.hasNoJump, Bool.and_eq_true] at hs
        constructor
        · intro env' heq
          simp only [evalStmt] at heq
          cases h1 : evalStmt k s1 env with
          | none => simp [h1] at heq
          | some r1 =>
            rw [h1] at heq
            cases r1 with
            | cont env1 => exact (ih s2 hs.2 env1).1 env' heq
            | brk env1 => exact (ih s1 hs.1 env).1 env1 h1
            | ret _ _ => cases heq
            | fail => cases heq
        · intro v env' heq
          simp only [evalStmt] at heq
          cases h1 : evalStmt k s1 env with
          | none => simp [h1] at heq
          | some r1 =>
            rw [h1] at heq
            cases r1 with
            | cont env1 => exact (ih s2 hs.2 env1).2 v env' heq
            | brk _ => cases heq
            | ret v1 env1 => exact (ih s1 hs.1 env).2 v1 env1 h1
            | fail => cases heq
      | ite c t e =>
        simp only [Stmt.hasNoJump, Bool.and_eq_true] at hs
        constructor
        · intro env' heq
          simp only [evalStmt] at heq
          cases hc : evalExpr env c with
          | none => simp [hc] at heq
          | some val =>
            cases val with
            | bool b =>
              cases b
              · simp only [hc] at heq; exact (ih e hs.2 env).1 env' heq
              · simp only [hc] at heq; exact (ih t hs.1 env).1 env' heq
            | int _ => simp [hc] at heq
            | arr _ => simp [hc] at heq
        · intro v env' heq
          simp only [evalStmt] at heq
          cases hc : evalExpr env c with
          | none => simp [hc] at heq
          | some val =>
            cases val with
            | bool b =>
              cases b
              · simp only [hc] at heq; exact (ih e hs.2 env).2 v env' heq
              · simp only [hc] at heq; exact (ih t hs.1 env).2 v env' heq
            | int _ => simp [hc] at heq
            | arr _ => simp [hc] at heq
      | whileLoop c b =>
        simp only [Stmt.hasNoJump] at hs
        constructor
        · intro env' heq
          simp only [evalStmt] at heq
          cases hc : evalExpr env c with
          | none => simp [hc] at heq
          | some val =>
            cases val with
            | bool bl =>
              cases bl
              · simp [hc] at heq
              · simp only [hc] at heq
                cases hb : evalStmt k b env with
                | none => simp [hb] at heq
                | some rb =>
                  rw [hb] at heq
                  cases rb with
                  | cont env1 => exact (ih (.whileLoop c b) hs env1).1 env' heq
                  | brk _ => cases heq
                  | ret _ _ => cases heq
                  | fail => cases heq
            | int _ => simp [hc] at heq
            | arr _ => simp [hc] at heq
        · intro v env' heq
          exact noRet_of_hasNoRet (s := .whileLoop c b) hs env v env' ⟨k + 1, heq⟩
  intro env
  exact ⟨fun env' ⟨n, hn⟩ => (aux n s h env).1 env' hn,
         fun v env' ⟨n, hn⟩ => (aux n s h env).2 v env' hn⟩

/-! ## Continuing statement rules (`tsStmtSim`) -/

theorem ts_skip {σ : Type _} {R : Env → σ → Prop} :
    tsStmtSim R R .skip (fun s => pure s) := by
  intro env s hrel
  exact ⟨fun _ hc => by cases stmtEval_skip_iff.mp hc; exact ⟨s, rfl, hrel⟩,
         fun hf => nomatch stmtEval_skip_iff.mp hf⟩

theorem ts_letDecl {σ₁ σ₂ : Type _}
    {R_in : Env → σ₁ → Prop} {R_out : Env → σ₂ → Prop}
    {x : String} {e : Expr} {f : σ₁ → σ₂}
    (he : ∀ env s, R_in env s → ∃ v, evalExpr env e = some v ∧ R_out (env.set x v) (f s)) :
    tsStmtSim R_in R_out (.letDecl x e) (fun s => pure (f s)) := by
  intro env s hrel
  rcases he env s hrel with ⟨v, hval, hrout⟩
  constructor
  · intro env' hc
    rcases stmtEval_letDecl_iff.mp hc with ⟨v', hval', heq⟩ | ⟨_, hne⟩
    · rw [hval] at hval'; cases Option.some.inj hval'; cases heq; exact ⟨f s, rfl, hrout⟩
    · cases hne
  · intro hf
    rcases stmtEval_letDecl_iff.mp hf with ⟨_, _, hne⟩ | ⟨hnone, _⟩
    · cases hne
    · rw [hval] at hnone; cases hnone

theorem ts_assign {σ₁ σ₂ : Type _}
    {R_in : Env → σ₁ → Prop} {R_out : Env → σ₂ → Prop}
    {x : String} {e : Expr} {f : σ₁ → σ₂}
    (hhas : ∀ env s, R_in env s → env.has x = true)
    (he : ∀ env s, R_in env s → ∃ v, evalExpr env e = some v ∧ R_out (env.set x v) (f s)) :
    tsStmtSim R_in R_out (.assign x e) (fun s => pure (f s)) := by
  intro env s hrel
  have hh := hhas env s hrel
  rcases he env s hrel with ⟨v, hval, hrout⟩
  constructor
  · intro env' hc
    rcases stmtEval_assign_iff.mp hc with ⟨_, v', hval', heq⟩ | ⟨_, hne⟩
    · rw [hval] at hval'; cases Option.some.inj hval'; cases heq; exact ⟨f s, rfl, hrout⟩
    · cases hne
  · intro hf
    rcases stmtEval_assign_iff.mp hf with ⟨_, _, _, hne⟩ | ⟨hbad, _⟩
    · cases hne
    · rcases hbad with h1 | h2
      · rw [hh] at h1; cases h1
      · rw [hval] at h2; cases h2

theorem ts_seq_cont {σ₁ σ₂ σ₃ : Type _}
    {R₁ : Env → σ₁ → Prop} {R₂ : Env → σ₂ → Prop} {R₃ : Env → σ₃ → Prop}
    {s1 s2 : Stmt} {p₁ : σ₁ → Option σ₂} {p₂ : σ₂ → Option σ₃}
    (h1 : tsStmtSim R₁ R₂ s1 p₁)
    (h2 : tsStmtSim R₂ R₃ s2 p₂) :
    tsStmtSim R₁ R₃ (.seq s1 s2) (fun s => p₁ s >>= p₂) := by
  apply Sim.comp h1 h2
  · intro env env'' hcont
    rcases stmtEval_seq_elim hcont with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
    · exact ⟨env', h1', h2'⟩
    · cases hne
    · cases hne
    · cases hne
  · intro env hfail
    rcases stmtEval_seq_elim hfail with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1f, _⟩
    · exact Or.inr ⟨env', h1', h2'⟩
    · cases hne
    · cases hne
    · exact Or.inl h1f

theorem ts_ite_cont {σ₁ σ₂ : Type _}
    {R_in : Env → σ₁ → Prop} {R_out : Env → σ₂ → Prop}
    {c : Expr} {thn els : Stmt}
    {c_tgt : σ₁ → Prop} [DecidablePred c_tgt]
    {p₁ p₂ : σ₁ → Option σ₂}
    (hcond : ∀ env s, R_in env s → evalExpr env c = some (.bool (decide (c_tgt s))))
    (hthen : tsStmtSim (fun env s => R_in env s ∧ c_tgt s) R_out thn p₁)
    (helse : tsStmtSim (fun env s => R_in env s ∧ ¬ c_tgt s) R_out els p₂) :
    tsStmtSim R_in R_out (.ite c thn els) (fun s => if c_tgt s then p₁ s else p₂ s) := by
  intro env s hrel
  have hc_eval := hcond env s hrel
  by_cases hc : c_tgt s
  · simp only [hc, decide_true] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hs, hf⟩ := hthen env s ⟨hrel, hc⟩
    constructor
    · intro env' hcont
      rcases stmtEval_ite_elim hcont with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact hs env' ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact hf ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
  · simp only [hc, decide_false] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hs, hf⟩ := helse env s ⟨hrel, hc⟩
    constructor
    · intro env' hcont
      rcases stmtEval_ite_elim hcont with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact hs env' he
      · exact False.elim (hnotb false hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact hf he
      · exact False.elim (hnotb false hc_eval)

/-! ## Loop-body rules (`tsLoopBodySim`: supports `yield` and `break` compositionally!) -/

theorem ts_break_step {σ : Type} {R_in R_y R_d : Env → σ → Prop}
    (hdone : ∀ env s, R_in env s → R_d env s) :
    tsLoopBodySim R_in R_y R_d .breakStmt (fun s => pure (.done s)) := by
  intro env s hrel
  constructor
  · rintro (env' | env') hsucc
    · exact nomatch stmtEval_break_iff.mp hsucc
    · cases stmtEval_break_iff.mp hsucc
      exact ⟨.done s, rfl, hdone env s hrel⟩
  · intro hf
    exact nomatch stmtEval_break_iff.mp hf

theorem ts_skip_step {σ : Type} {R_in R_y R_d : Env → σ → Prop}
    (hyield : ∀ env s, R_in env s → R_y env s) :
    tsLoopBodySim R_in R_y R_d .skip (fun s => pure (.yield s)) := by
  intro env s hrel
  constructor
  · rintro (env' | env') hsucc
    · cases stmtEval_skip_iff.mp hsucc
      exact ⟨.yield s, rfl, hyield env s hrel⟩
    · exact nomatch stmtEval_skip_iff.mp hsucc
  · intro hf
    exact nomatch stmtEval_skip_iff.mp hf

/-- Lift any continuing statement (`tsStmtSim`, e.g. `assign` / `letDecl`) into a
yielding loop-body step. -/
theorem ts_cont_step {σ₁ σ₂ : Type}
    {R_in : Env → σ₁ → Prop} {R_y R_d : Env → σ₂ → Prop}
    {s : Stmt} {p : σ₁ → Option σ₂}
    (hnj : s.hasNoJump = true)
    (h : tsStmtSim R_in R_y s p) :
    tsLoopBodySim R_in R_y R_d s (fun st => p st >>= fun st' => pure (.yield st')) := by
  intro env st hrel
  have ⟨hs, hf⟩ := h env st hrel
  have hnobrk := (stmtNoJump_of_hasNoJump hnj env).1
  constructor
  · rintro (env' | env') hsucc
    · rcases hs env' hsucc with ⟨st', hp, hry⟩
      exact ⟨.yield st', by simp [hp], hry⟩
    · exact False.elim (hnobrk env' hsucc)
  · intro hfail
    simp [hf hfail]

/-- Sequence a non-jumping statement `s1` before a loop-body tail `s2`. -/
theorem ts_seq_step {σ₁ σ₂ σ₃ : Type}
    {R₁ : Env → σ₁ → Prop} {R₂ : Env → σ₂ → Prop}
    {R_y R_d : Env → σ₃ → Prop}
    {s1 s2 : Stmt} {p₁ : σ₁ → Option σ₂} {p₂ : σ₂ → Option (ForInStep σ₃)}
    (hnj : s1.hasNoJump = true)
    (h1 : tsStmtSim R₁ R₂ s1 p₁)
    (h2 : tsLoopBodySim R₂ R_y R_d s2 p₂) :
    tsLoopBodySim R₁ R_y R_d (.seq s1 s2) (fun st => p₁ st >>= p₂) := by
  intro env st hrel
  have ⟨h1s, h1f⟩ := h1 env st hrel
  have hnobrk := (stmtNoJump_of_hasNoJump hnj env).1
  constructor
  · rintro (env'' | env'') hsucc
    · rcases stmtEval_seq_elim hsucc with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s env' h1' with ⟨st', hp1, hR2⟩
        rcases (h2 env' st' hR2).1 (.inl env'') h2' with ⟨res, hp2, hrel'⟩
        exact ⟨res, by simp [hp1, hp2], hrel'⟩
      · cases hne
      · cases hne
      · cases hne
    · rcases stmtEval_seq_elim hsucc with ⟨env', h1', h2'⟩ | ⟨env', h1b, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s env' h1' with ⟨st', hp1, hR2⟩
        rcases (h2 env' st' hR2).1 (.inr env'') h2' with ⟨res, hp2, hrel'⟩
        exact ⟨res, by simp [hp1, hp2], hrel'⟩
      · exact False.elim (hnobrk env' h1b)
      · cases hne
      · cases hne
  · intro hfail
    rcases stmtEval_seq_elim hfail with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1f', _⟩
    · rcases h1s env' h1' with ⟨st', hp1, hR2⟩
      simp [hp1, (h2 env' st' hR2).2 h2']
    · cases hne
    · cases hne
    · simp [h1f h1f']

/-- Sequence a possibly-breaking statement `s1` before a loop-body tail `s2`
(e.g. `if (arr[i] === target) { result = i; break; }; i = i + 1;`). -/
theorem ts_seq_step_brk {σ₁ σ₂ : Type}
    {R₁ : Env → σ₁ → Prop} {R₂ : Env → σ₂ → Prop}
    {R_y R_d : Env → σ₂ → Prop}
    {s1 s2 : Stmt} {p₁ : σ₁ → Option (ForInStep σ₂)} {p₂ : σ₂ → Option (ForInStep σ₂)}
    (h1 : tsLoopBodySim R₁ R₂ R_d s1 p₁)
    (h2 : tsLoopBodySim R₂ R_y R_d s2 p₂) :
    tsLoopBodySim R₁ R_y R_d (.seq s1 s2) (fun st =>
      p₁ st >>= fun r => match r with
        | .done st' => pure (.done st')
        | .yield st' => p₂ st') := by
  intro env st hrel
  have ⟨h1s, h1f⟩ := h1 env st hrel
  constructor
  · rintro (env'' | env'') hsucc
    · rcases stmtEval_seq_elim hsucc with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s (.inl env') h1' with ⟨res1, hp1, hrel1⟩
        cases res1 with
        | done _ => exact False.elim hrel1
        | yield st' =>
          rcases (h2 env' st' hrel1).1 (.inl env'') h2' with ⟨res2, hp2, hrel2⟩
          exact ⟨res2, by simp [hp1, hp2], hrel2⟩
      · cases hne
      · cases hne
      · cases hne
    · rcases stmtEval_seq_elim hsucc with ⟨env', h1', h2'⟩ | ⟨env', h1b, heq⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s (.inl env') h1' with ⟨res1, hp1, hrel1⟩
        cases res1 with
        | done _ => exact False.elim hrel1
        | yield st' =>
          rcases (h2 env' st' hrel1).1 (.inr env'') h2' with ⟨res2, hp2, hrel2⟩
          exact ⟨res2, by simp [hp1, hp2], hrel2⟩
      · cases heq
        rcases h1s (.inr env'') h1b with ⟨res1, hp1, hrel1⟩
        cases res1 with
        | yield _ => exact False.elim hrel1
        | done st' => exact ⟨.done st', by simp [hp1], hrel1⟩
      · cases hne
      · cases hne
  · intro hfail
    rcases stmtEval_seq_elim hfail with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1f', _⟩
    · rcases h1s (.inl env') h1' with ⟨res1, hp1, hrel1⟩
      cases res1 with
      | done _ => exact False.elim hrel1
      | yield st' => simp [hp1, (h2 env' st' hrel1).2 h2']
    · cases hne
    · cases hne
    · simp [h1f h1f']

/-- Conditional inside a loop body (`tsLoopBodySim`). -/
theorem ts_ite_step {σ₁ σ₂ : Type}
    {R_in : Env → σ₁ → Prop} {R_y R_d : Env → σ₂ → Prop}
    {c : Expr} {thn els : Stmt}
    {c_tgt : σ₁ → Prop} [DecidablePred c_tgt]
    {p₁ p₂ : σ₁ → Option (ForInStep σ₂)}
    (hcond : ∀ env s, R_in env s → evalExpr env c = some (.bool (decide (c_tgt s))))
    (hthen : tsLoopBodySim (fun env s => R_in env s ∧ c_tgt s) R_y R_d thn p₁)
    (helse : tsLoopBodySim (fun env s => R_in env s ∧ ¬ c_tgt s) R_y R_d els p₂) :
    tsLoopBodySim R_in R_y R_d (.ite c thn els) (fun s => if c_tgt s then p₁ s else p₂ s) := by
  intro env s hrel
  have hc_eval := hcond env s hrel
  by_cases hc : c_tgt s
  · simp only [hc, decide_true] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hs, hf⟩ := hthen env s ⟨hrel, hc⟩
    constructor
    · rintro (env' | env') hsucc
      · rcases stmtEval_ite_elim hsucc with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
        · exact hs (.inl env') ht
        · rw [hc_eval] at hfalse; cases hfalse
        · exact False.elim (hnotb true hc_eval)
      · rcases stmtEval_ite_elim hsucc with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
        · exact hs (.inr env') ht
        · rw [hc_eval] at hfalse; cases hfalse
        · exact False.elim (hnotb true hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨_, ht⟩ | ⟨hfalse, _⟩ | ⟨hnotb, _⟩
      · exact hf ht
      · rw [hc_eval] at hfalse; cases hfalse
      · exact False.elim (hnotb true hc_eval)
  · simp only [hc, decide_false] at hc_eval
    simp only [hc, ↓reduceIte]
    have ⟨hs, hf⟩ := helse env s ⟨hrel, hc⟩
    constructor
    · rintro (env' | env') hsucc
      · rcases stmtEval_ite_elim hsucc with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
        · rw [hc_eval] at htrue; cases htrue
        · exact hs (.inl env') he
        · exact False.elim (hnotb false hc_eval)
      · rcases stmtEval_ite_elim hsucc with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
        · rw [hc_eval] at htrue; cases htrue
        · exact hs (.inr env') he
        · exact False.elim (hnotb false hc_eval)
    · intro hfail
      rcases stmtEval_ite_elim hfail with ⟨htrue, _⟩ | ⟨_, he⟩ | ⟨hnotb, _⟩
      · rw [hc_eval] at htrue; cases htrue
      · exact hf he
      · exact False.elim (hnotb false hc_eval)

/-- One-shot `while` loop rule matching Velvet 2's `elabDoWhileVelvet` (`if c_tgt then p_body else pure (.done s)`). -/
theorem ts_whileLoopTotal_cond {σ : Type}
    {R_inv : Env → σ → Prop} {R_done : Env → σ → Prop}
    {c : Expr} {body : Stmt}
    {c_tgt : σ → Prop} [DecidablePred c_tgt]
    {p_body : σ → Option (ForInStep σ)}
    {inv_v done_v : σ → Prop} {meas_v : σ → Named.Measure}
    (hcond : ∀ env s, R_inv env s → evalExpr env c = some (.bool (decide (c_tgt s))))
    (hbody : tsLoopBodySim (fun env s => R_inv env s ∧ c_tgt s) R_inv R_done body p_body)
    (hdone : ∀ env s, R_inv env s → ¬ c_tgt s → R_done env s) :
    tsStmtSim R_inv R_done (.whileLoop c body)
      (fun s => Loop.Gadget.whileLoopTotal s
        (fun _ s => if c_tgt s then p_body s else pure (.done s))
        inv_v done_v meas_v) := by
  let LoopSucc (n : Nat) (env env' : Env) : Prop :=
    evalStmt n (.whileLoop c body) env = some (.cont env')
  let LoopFail (n : Nat) (env : Env) : Prop :=
    evalStmt n (.whileLoop c body) env = some .fail
  let StepYield (env env' : Env) : Prop :=
    evalExpr env c = some (.bool true) ∧ StmtEval body env (.cont env')
  let StepDone (env env' : Env) : Prop :=
    (evalExpr env c = some (.bool false) ∧ env' = env) ∨
    (evalExpr env c = some (.bool true) ∧ StmtEval body env (.brk env'))
  let StepFail (env : Env) : Prop :=
    (∀ b, evalExpr env c ≠ some (.bool b)) ∨
    (evalExpr env c = some (.bool true) ∧ StmtEval body env .fail)
  have hstep : Sim R_inv (LoopStepRel R_inv R_done) (LoopStepSucc StepYield StepDone) StepFail
      (fun s => if c_tgt s then p_body s else pure (.done s)) := by
    intro env s hrel
    have hc_eval := hcond env s hrel
    by_cases hc : c_tgt s
    · simp only [hc, decide_true] at hc_eval
      simp only [hc, ↓reduceIte]
      have ⟨hs, hf⟩ := hbody env s ⟨hrel, hc⟩
      constructor
      · rintro (env' | env') hsucc
        · exact hs (.inl env') hsucc.2
        · rcases hsucc with ⟨hfalse, _⟩ | ⟨_, hbrk⟩
          · rw [hc_eval] at hfalse; cases hfalse
          · exact hs (.inr env') hbrk
      · intro hfail
        rcases hfail with hnotb | ⟨_, hbf⟩
        · exact False.elim (hnotb true hc_eval)
        · exact hf hbf
    · simp only [hc, decide_false] at hc_eval
      simp only [hc, ↓reduceIte]
      constructor
      · rintro (env' | env') hsucc
        · dsimp only [LoopStepSucc, StepYield] at hsucc
          rw [hc_eval] at hsucc; cases hsucc.1
        · rcases hsucc with ⟨_, heq⟩ | ⟨htrue, _⟩
          · rw [heq]; exact ⟨.done s, rfl, hdone env s hrel hc⟩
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
    (fun n env env' h => by
      simp only [LoopSucc, evalStmt] at h
      cases hc : evalExpr env c with
      | none => simp [hc] at h
      | some v =>
        cases v with
        | int _ => simp [hc] at h
        | arr _ => simp [hc] at h
        | bool b =>
          cases b with
          | false =>
            simp only [hc] at h
            exact Or.inl (Or.inl ⟨hc, (ExecRes.cont.inj (Option.some.inj h)).symm⟩)
          | true =>
            simp only [hc] at h
            cases hb : evalStmt n body env with
            | none => simp [hb] at h
            | some rb =>
              rw [hb] at h
              cases rb with
              | cont env_mid => exact Or.inr ⟨env_mid, ⟨hc, ⟨n, hb⟩⟩, h⟩
              | brk env_brk =>
                exact Or.inl (Or.inr ⟨hc, by
                  have heq := ExecRes.cont.inj (Option.some.inj h)
                  subst heq; exact ⟨n, hb⟩⟩)
              | ret _ _ => simp at h
              | fail => simp at h)
    (fun _ h => by simp [LoopFail, evalStmt] at h)
    (fun n env h => by
      simp only [LoopFail, evalStmt] at h
      cases hc : evalExpr env c with
      | none => exact Or.inl (Or.inl fun _ h' => by rw [hc] at h'; cases h')
      | some v =>
        cases v with
        | int _ => exact Or.inl (Or.inl fun _ h' => by rw [hc] at h'; cases h')
        | arr _ => exact Or.inl (Or.inl fun _ h' => by rw [hc] at h'; cases h')
        | bool b =>
          cases b with
          | false => simp [hc] at h
          | true =>
            simp only [hc] at h
            cases hb : evalStmt n body env with
            | none => simp [hb] at h
            | some rb =>
              rw [hb] at h
              cases rb with
              | cont env_mid => exact Or.inr ⟨env_mid, ⟨hc, ⟨n, hb⟩⟩, h⟩
              | brk _ => simp at h
              | ret _ _ => simp at h
              | fail => exact Or.inl (Or.inr ⟨hc, ⟨n, hb⟩⟩))

/-! ## Function-level rules (`tsFuncSim`) -/

theorem ts_ret {σ₁ σ₂ : Type _}
    {R_in : Env → σ₁ → Prop} {R_out : Val → σ₂ → Prop}
    {e : Expr} {f : σ₁ → σ₂}
    (he : ∀ env s, R_in env s → ∃ v, evalExpr env e = some v ∧ R_out v (f s)) :
    tsFuncSim R_in R_out (.ret e) (fun s => pure (f s)) := by
  intro env s hrel
  rcases he env s hrel with ⟨v, hval, hrout⟩
  constructor
  · intro v' ⟨env', hret⟩
    rcases stmtEval_ret_iff.mp hret with ⟨v'', hval', heq⟩ | ⟨_, hne⟩
    · rw [hval] at hval'; cases Option.some.inj hval'; cases heq; exact ⟨f s, rfl, hrout⟩
    · cases hne
  · intro hfail
    rcases hfail with hf | ⟨_, hc⟩ | ⟨_, hb⟩
    · rcases stmtEval_ret_iff.mp hf with ⟨_, _, hne⟩ | ⟨hnone, _⟩
      · cases hne
      · rw [hval] at hnone; cases hnone
    · rcases stmtEval_ret_iff.mp hc with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne
    · rcases stmtEval_ret_iff.mp hb with ⟨_, _, hne⟩ | ⟨_, hne⟩ <;> cases hne

theorem ts_seq_func {σ₁ σ₂ σ₃ : Type _}
    {R₁ : Env → σ₁ → Prop} {R₂ : Env → σ₂ → Prop} {R₃ : Val → σ₃ → Prop}
    {s1 s2 : Stmt} {p₁ : σ₁ → Option σ₂} {p₂ : σ₂ → Option σ₃}
    (hnj : s1.hasNoJump = true)
    (h1 : tsStmtSim R₁ R₂ s1 p₁)
    (h2 : tsFuncSim R₂ R₃ s2 p₂) :
    tsFuncSim R₁ R₃ (.seq s1 s2) (fun s => p₁ s >>= p₂) := by
  intro env s hrel
  have ⟨h1s, h1f⟩ := h1 env s hrel
  have ⟨hnobrk, hnoret⟩ := stmtNoJump_of_hasNoJump hnj env
  constructor
  · intro v ⟨env'', hret⟩
    rcases stmtEval_seq_elim hret with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨v', env', h1r, _⟩ | ⟨_, hne⟩
    · rcases h1s env' h1' with ⟨s', hp1, hR2⟩
      rcases (h2 env' s' hR2).1 v ⟨env'', h2'⟩ with ⟨s'', hp2, hR3⟩
      exact ⟨s'', by simp [hp1, hp2], hR3⟩
    · cases hne
    · exact False.elim (hnoret v' env' h1r)
    · cases hne
  · intro hfail
    rcases hfail with hf | ⟨env'', hc⟩ | ⟨env'', hb⟩
    · rcases stmtEval_seq_elim hf with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨h1f', _⟩
      · rcases h1s env' h1' with ⟨s', hp1, hR2⟩
        simp [hp1, (h2 env' s' hR2).2 (Or.inl h2')]
      · cases hne
      · cases hne
      · simp [h1f h1f']
    · rcases stmtEval_seq_elim hc with ⟨env', h1', h2'⟩ | ⟨_, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s env' h1' with ⟨s', hp1, hR2⟩
        simp [hp1, (h2 env' s' hR2).2 (Or.inr (Or.inl ⟨env'', h2'⟩))]
      · cases hne
      · cases hne
      · cases hne
    · rcases stmtEval_seq_elim hb with ⟨env', h1', h2'⟩ | ⟨env', h1b, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩
      · rcases h1s env' h1' with ⟨s', hp1, hR2⟩
        simp [hp1, (h2 env' s' hR2).2 (Or.inr (Or.inr ⟨env'', h2'⟩))]
      · exact False.elim (hnobrk env' h1b)
      · cases hne
      · cases hne

end LemmaScriptValidate.TS

