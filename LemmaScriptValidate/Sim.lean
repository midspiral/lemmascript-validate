import Velvet
import Std.Internal.Do
import LemmaScriptValidate.Range

/-!
# LemmaScriptValidate.Sim

Generic forward-simulation framework for validating LemmaScript's translation
to Velvet 2 (`Option` / `Std.Internal.Do.Triple`), adapted from Parthasarathy
et al. (2024), *"Towards Trustworthy Automated Program Verifiers: Formally
Validating Translations into an Intermediate Verification Language"*.
-/

namespace LemmaScriptValidate

open Std.Internal.Do
open Std.Internal.Do.Assertion
open Std.Internal.Do.CompleteLattice
open Lean.Order

/-- Three-outcome operational semantics (`normal`, `fail`, `magic`). -/
inductive Outcome (α : Type u) where
  | normal (val : α)
  | fail
  | magic
  deriving Repr, DecidableEq

/-- Eliminate `Triple` on `Option` when the computation returns `some a`. -/
theorem triple_option_some {α : Type u} {p : Option α} {a : α} {pre : Prop}
    {post : α → Prop} {epost : Prop}
    (h : Triple p pre post epost) (hpre : pre) (hp : p = some a) :
    post a := by
  have hwp := h.le_wp
  rw [hp] at hwp
  exact hwp hpre

/-- Eliminate `Triple` on `Option` when the computation returns `none`. -/
theorem triple_option_none {α : Type u} {p : Option α} {pre : Prop}
    {post : α → Prop} {epost : Prop}
    (h : Triple p pre post epost) (hpre : pre) (hp : p = none) :
    epost := by
  have hwp := h.le_wp
  rw [hp] at hwp
  exact hwp hpre

/-- Generic forward simulation judgment (Fig. 4 of Parthasarathy et al. 2024)
specialized to Velvet 2's `Option` monad. -/
def Sim {τ₁ τ₂ σ₁ σ₂ : Type _}
    (R_in : τ₁ → σ₁ → Prop)
    (R_out : τ₂ → σ₂ → Prop)
    (Succ : τ₁ → τ₂ → Prop)
    (Fail : τ₁ → Prop)
    (target : σ₁ → Option σ₂) : Prop :=
  ∀ t s, R_in t s →
    (∀ t', Succ t t' → ∃ s', target s = some s' ∧ R_out t' s') ∧
    (Fail t → target s = none)

/-- Stuttering simulation (`bSim`, Fig. 5). -/
abbrev BSim {τ σ₁ σ₂ : Type _}
    (R_in : τ → σ₁ → Prop)
    (R_out : τ → σ₂ → Prop)
    (target : σ₁ → Option σ₂) : Prop :=
  Sim R_in R_out (fun t t' => t = t') (fun _ => False) target

theorem BSim.of_pure {τ σ₁ σ₂ : Type _}
    {R_in : τ → σ₁ → Prop} {R_out : τ → σ₂ → Prop} {f : σ₁ → σ₂}
    (h : ∀ t s, R_in t s → R_out t (f s)) :
    BSim R_in R_out (fun s => some (f s)) := by
  intro t s hrel
  refine ⟨?_, fun hf => False.elim hf⟩
  intro t' heq
  subst heq
  exact ⟨f s, rfl, h t s hrel⟩

/-- Instantiation-independent sequential composition rule `COMP` (Fig. 5). -/
theorem Sim.comp {τ₁ τ₂ τ₃ σ₁ σ₂ σ₃ : Type _}
    {R₁ : τ₁ → σ₁ → Prop} {R₂ : τ₂ → σ₂ → Prop} {R₃ : τ₃ → σ₃ → Prop}
    {S₁ : τ₁ → τ₂ → Prop} {F₁ : τ₁ → Prop}
    {S₂ : τ₂ → τ₃ → Prop} {F₂ : τ₂ → Prop}
    {S : τ₁ → τ₃ → Prop} {F : τ₁ → Prop}
    {p₁ : σ₁ → Option σ₂} {p₂ : σ₂ → Option σ₃}
    (h1 : Sim R₁ R₂ S₁ F₁ p₁)
    (h2 : Sim R₂ R₃ S₂ F₂ p₂)
    (hS : ∀ t t'', S t t'' → ∃ t', S₁ t t' ∧ S₂ t' t'')
    (hF : ∀ t, F t → F₁ t ∨ ∃ t', S₁ t t' ∧ F₂ t') :
    Sim R₁ R₃ S F (fun s => p₁ s >>= p₂) := by
  intro t s hrel
  have ⟨h1s, h1f⟩ := h1 t s hrel
  constructor
  · intro t'' hSt
    rcases hS t t'' hSt with ⟨t', hS1, hS2⟩
    rcases h1s t' hS1 with ⟨s', hp1, hR2⟩
    rcases (h2 t' s' hR2).1 t'' hS2 with ⟨s'', hp2, hR3⟩
    exact ⟨s'', by simp [hp1, hp2], hR3⟩
  · intro hFt
    rcases hF t hFt with hF1 | ⟨t', hS1, hF2⟩
    · simp [h1f hF1]
    · rcases h1s t' hS1 with ⟨s', hp1, hR2⟩
      simp [hp1, (h2 t' s' hR2).2 hF2]

/-- Instantiation-independent stuttering propagation `BPROP` (Fig. 5). -/
theorem Sim.bprop {τ₁ τ₂ σ₁ σ₂ σ₃ σ₄ : Type _}
    {R : τ₁ → σ₁ → Prop} {R₁ : τ₁ → σ₂ → Prop}
    {R₂ : τ₂ → σ₃ → Prop} {R' : τ₂ → σ₄ → Prop}
    {S : τ₁ → τ₂ → Prop} {F : τ₁ → Prop}
    {p₁ : σ₁ → Option σ₂} {p₂ : σ₂ → Option σ₃} {p₃ : σ₃ → Option σ₄}
    (hb1 : BSim R R₁ p₁)
    (hmid : Sim R₁ R₂ S F p₂)
    (hb2 : BSim R₂ R' p₃) :
    Sim R R' S F (fun s => (p₁ s >>= p₂) >>= p₃) := by
  have h12 : Sim R R₂ S F (fun s => p₁ s >>= p₂) :=
    Sim.comp hb1 hmid (fun t _ hS => ⟨t, rfl, hS⟩) (fun t hF => Or.inr ⟨t, rfl, hF⟩)
  exact Sim.comp h12 hb2 (fun _ t' hS => ⟨t', hS, rfl⟩) (fun _ hF => Or.inl hF)

/-- Instantiation-independent consequence rule `CONS` (Fig. 13). -/
theorem Sim.cons {τ₁ τ₂ σ₁ σ₂ : Type _}
    {R₀ R₀' : τ₁ → σ₁ → Prop} {R₁' R₁'' : τ₂ → σ₂ → Prop}
    {S S' : τ₁ → τ₂ → Prop} {F F' : τ₁ → Prop}
    {target : σ₁ → Option σ₂}
    (hsim : Sim R₀' R₁' S' F' target)
    (hIn : ∀ t s, R₀ t s → R₀' t s)
    (hS : ∀ t t', S t t' → S' t t')
    (hF : ∀ t, F t → F' t)
    (hOut : ∀ t t' s', (∃ s, R₀ t s) → R₁' t' s' → S t t' → R₁'' t' s') :
    Sim R₀ R₁'' S F target := by
  intro t s hrel
  have ⟨hs, hf⟩ := hsim t s (hIn t s hrel)
  constructor
  · intro t' hSt
    rcases hs t' (hS t t' hSt) with ⟨s', htgt, hR1'⟩
    exact ⟨s', htgt, hOut t t' s' ⟨s, hrel⟩ hR1' hSt⟩
  · intro hFt
    exact hf (hF t hFt)

/-- Rewrite the target function extensionally in a `Sim` judgment. -/
theorem Sim.congr_target {τ₁ τ₂ σ₁ σ₂ : Type _}
    {R_in : τ₁ → σ₁ → Prop} {R_out : τ₂ → σ₂ → Prop}
    {S : τ₁ → τ₂ → Prop} {F : τ₁ → Prop}
    {p₁ p₂ : σ₁ → Option σ₂}
    (heq : ∀ s, p₁ s = p₂ s)
    (h : Sim R_in R_out S F p₁) :
    Sim R_in R_out S F p₂ := by
  intro t s hrel
  rw [← heq s]
  exact h t s hrel

/-- Output relation for a single `while` loop iteration (`yield` vs `done`). -/
def LoopStepRel {τ σ : Type} (R_inv R_done : τ → σ → Prop) : (τ ⊕ τ) → ForInStep σ → Prop
  | .inl t', .yield s' => R_inv t' s'
  | .inr t', .done s'  => R_done t' s'
  | _, _               => False

/-- Success predicate for a single `while` loop iteration (`yield` vs `done`). -/
def LoopStepSucc {τ : Type} (StepYield StepDone : τ → τ → Prop) (t : τ) : (τ ⊕ τ) → Prop
  | .inl t' => StepYield t t'
  | .inr t' => StepDone t t'

private theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  classical
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m, m < n ∧ P m
    · rcases hlt with ⟨m, hmn, hm⟩
      exact ih m hmn hm
    · exact ⟨n, hn, fun m hmn hm => hlt ⟨m, hmn, hm⟩⟩

/-- Forward simulation rule for Velvet 2's total `while` loop (`Loop.Gadget.whileLoopTotal`),
proven directly from Lean's `Spec.forIn_loop` without extra axioms. -/
theorem Sim.whileLoopTotal {τ σ : Type}
    {R_inv : τ → σ → Prop} {R_done : τ → σ → Prop}
    {StepYield : τ → τ → Prop} {StepDone : τ → τ → Prop} {StepFail : τ → Prop}
    {LoopSucc : Nat → τ → τ → Prop} {LoopFail : Nat → τ → Prop}
    {body_tgt : Unit → σ → Option (ForInStep σ)}
    {inv_v done_v : σ → Prop} {meas_v : σ → Named.Measure}
    (hstep : Sim R_inv (LoopStepRel R_inv R_done) (LoopStepSucc StepYield StepDone) StepFail (body_tgt ()))
    (hSucc_zero : ∀ t t', ¬ LoopSucc 0 t t')
    (hSucc_step : ∀ n t t', LoopSucc (n + 1) t t' →
      StepDone t t' ∨ ∃ t_mid, StepYield t t_mid ∧ LoopSucc n t_mid t')
    (hFail_zero : ∀ t, ¬ LoopFail 0 t)
    (hFail_step : ∀ n t, LoopFail (n + 1) t →
      StepFail t ∨ ∃ t_mid, StepYield t t_mid ∧ LoopFail n t_mid) :
    Sim R_inv R_done
      (fun t t' => ∃ n, LoopSucc n t t')
      (fun t => ∃ n, LoopFail n t)
      (fun s => Loop.Gadget.whileLoopTotal s body_tgt inv_v done_v meas_v) := by
  classical
  intro t₀ s₀ hrel₀
  constructor
  · intro t_final ⟨n₀, hloop⟩
    let P (s : σ) (n : Nat) : Prop := ∃ t, R_inv t s ∧ LoopSucc n t t_final
    let I : RepeatInvariant σ σ Prop := fun
      | .inl s => ∃ n, P s n
      | .inr s => R_done t_final s
    let meas : σ → Nat := fun s =>
      if h : ∃ n, P s n then Classical.choose (exists_min_nat (P s) h) else 0
    have htriple :
        Triple (forIn Lean.Loop.mk s₀ body_tgt) (I (.inl s₀)) (fun s => I (.inr s)) False := by
      let lm := RepeatVariant.ofMeasure (Pred := Prop) meas
      apply Spec.forIn_loop (l := Lean.Loop.mk) (init := s₀) lm I False
      intro s mb
      apply Triple.intro
      apply ofProp_meet_le_left
      intro hmb hex
      have hexP : ∃ n, P s n := hex
      have hspec := Classical.choose_spec (exists_min_nat (P s) hexP)
      let m := Classical.choose (exists_min_nat (P s) hexP)
      have hmeas_eq : meas s = m := by simp only [meas, hexP, ↓reduceDIte, m]
      have hm_eq : m = mb := by rw [← hmeas_eq]; exact hmb
      rcases hspec.1 with ⟨t, hr, hl⟩
      cases hm : m with
      | zero =>
        change LoopSucc m t t_final at hl
        rw [hm] at hl
        exact False.elim (hSucc_zero t t_final hl)
      | succ k =>
        change LoopSucc m t t_final at hl
        rw [hm] at hl
        rcases hSucc_step k t t_final hl with hdone | ⟨t_mid, hyield, hnext⟩
        · rcases (hstep t s hr).1 (.inr t_final) hdone with ⟨res, hbody, hrel_res⟩
          rw [hbody]
          cases res with
          | yield s' => exact False.elim hrel_res
          | done s' => exact hrel_res
        · rcases (hstep t s hr).1 (.inl t_mid) hyield with ⟨res, hbody, hrel_res⟩
          rw [hbody]
          cases res with
          | done s' => exact False.elim hrel_res
          | yield s' =>
            have hex' : ∃ n, P s' n := ⟨k, t_mid, hrel_res, hnext⟩
            have hspec' := Classical.choose_spec (exists_min_nat (P s') hex')
            let m' := Classical.choose (exists_min_nat (P s') hex')
            have hmeas' : meas s' = m' := by simp only [meas, hex', ↓reduceDIte, m']
            have hle : m' ≤ k :=
              Nat.le_of_not_lt fun hklt => hspec'.2 k hklt ⟨t_mid, hrel_res, hnext⟩
            have hlt : meas s' < mb := by omega
            have natRel (a b : Nat) : WellFoundedRelation.rel a b = (a < b) := rfl
            have hrel_below : lm.EvalsBelow s' mb := by
              simpa [lm, RepeatVariant.evalsBelow_ofMeasure, natRel] using hlt
            exact (le_meet (x := True) (y := lm.EvalsBelow s' mb) (z := I (.inl s'))
              (fun _ => hrel_below) (fun _ => hex')) trivial
    unfold Loop.Gadget.whileLoopTotal
    cases hrun : forIn Lean.Loop.mk s₀ body_tgt with
    | none => exact False.elim (triple_option_none htriple ⟨n₀, t₀, hrel₀, hloop⟩ hrun)
    | some s' => exact ⟨s', hrun, triple_option_some htriple ⟨n₀, t₀, hrel₀, hloop⟩ hrun⟩
  · intro ⟨n₀, hfail⟩
    let P (s : σ) (n : Nat) : Prop := ∃ t, R_inv t s ∧ LoopFail n t
    let I : RepeatInvariant σ σ Prop := fun
      | .inl s => ∃ n, P s n
      | .inr _ => False
    let meas : σ → Nat := fun s =>
      if h : ∃ n, P s n then Classical.choose (exists_min_nat (P s) h) else 0
    have htriple :
        Triple (forIn Lean.Loop.mk s₀ body_tgt) (I (.inl s₀)) (fun s => I (.inr s)) True := by
      let lm := RepeatVariant.ofMeasure (Pred := Prop) meas
      apply Spec.forIn_loop (l := Lean.Loop.mk) (init := s₀) lm I True
      intro s mb
      apply Triple.intro
      apply ofProp_meet_le_left
      intro hmb hex
      have hexP : ∃ n, P s n := hex
      have hspec := Classical.choose_spec (exists_min_nat (P s) hexP)
      let m := Classical.choose (exists_min_nat (P s) hexP)
      have hmeas_eq : meas s = m := by simp only [meas, hexP, ↓reduceDIte, m]
      have hm_eq : m = mb := by rw [← hmeas_eq]; exact hmb
      rcases hspec.1 with ⟨t, hr, hl⟩
      cases hm : m with
      | zero =>
        change LoopFail m t at hl
        rw [hm] at hl
        exact False.elim (hFail_zero t hl)
      | succ k =>
        change LoopFail m t at hl
        rw [hm] at hl
        rcases hFail_step k t hl with hf | ⟨t_mid, hyield, hnext⟩
        · rw [(hstep t s hr).2 hf]; trivial
        · rcases (hstep t s hr).1 (.inl t_mid) hyield with ⟨res, hbody, hrel_res⟩
          rw [hbody]
          cases res with
          | done s' => exact False.elim hrel_res
          | yield s' =>
            have hex' : ∃ n, P s' n := ⟨k, t_mid, hrel_res, hnext⟩
            have hspec' := Classical.choose_spec (exists_min_nat (P s') hex')
            let m' := Classical.choose (exists_min_nat (P s') hex')
            have hmeas' : meas s' = m' := by simp only [meas, hex', ↓reduceDIte, m']
            have hle : m' ≤ k :=
              Nat.le_of_not_lt fun hklt => hspec'.2 k hklt ⟨t_mid, hrel_res, hnext⟩
            have hlt : meas s' < mb := by omega
            have natRel (a b : Nat) : WellFoundedRelation.rel a b = (a < b) := rfl
            have hrel_below : lm.EvalsBelow s' mb := by
              simpa [lm, RepeatVariant.evalsBelow_ofMeasure, natRel] using hlt
            exact (le_meet (x := True) (y := lm.EvalsBelow s' mb) (z := I (.inl s'))
              (fun _ => hrel_below) (fun _ => hex')) trivial
    unfold Loop.Gadget.whileLoopTotal
    cases hrun : forIn Lean.Loop.mk s₀ body_tgt with
    | none => exact hrun
    | some s' => exact False.elim (triple_option_some htriple ⟨n₀, t₀, hrel₀, hfail⟩ hrun)

/-- Forward simulation rule for `forIn` over an explicit list `ks : List α` in `Option`,
proven by direct structural induction on `ks`. -/
theorem Sim.forInList {α τ σ : Type}
    {R_inv : List α → τ → σ → Prop}
    {R_done : τ → σ → Prop}
    {StepYield : α → τ → τ → Prop}
    {StepDone : α → τ → τ → Prop}
    {StepFail : α → τ → Prop}
    {LoopSucc : List α → τ → τ → Prop}
    {LoopFail : List α → τ → Prop}
    {body_tgt : α → σ → Option (ForInStep σ)}
    (hstep : ∀ a as, Sim (R_inv (a :: as)) (LoopStepRel (R_inv as) R_done)
      (LoopStepSucc (StepYield a) (StepDone a)) (StepFail a) (body_tgt a))
    (hNilSucc : ∀ t s t', R_inv [] t s → LoopSucc [] t t' → t' = t)
    (hNilDone : ∀ t s, R_inv [] t s → R_done t s)
    (hNilFail : ∀ t s, R_inv [] t s → ¬ LoopFail [] t)
    (hConsSucc : ∀ a as t s t', R_inv (a :: as) t s → LoopSucc (a :: as) t t' →
      StepDone a t t' ∨ ∃ t_mid, StepYield a t t_mid ∧ LoopSucc as t_mid t')
    (hConsFail : ∀ a as t s, R_inv (a :: as) t s → LoopFail (a :: as) t →
      StepFail a t ∨ ∃ t_mid, StepYield a t t_mid ∧ LoopFail as t_mid)
    (ks : List α) :
    Sim (R_inv ks) R_done (LoopSucc ks) (LoopFail ks) (fun s => forIn ks s body_tgt) := by
  induction ks with
  | nil =>
    intro t s hrel
    constructor
    · intro t' hsucc
      have heq := hNilSucc t s t' hrel hsucc
      rw [heq]
      exact ⟨s, rfl, hNilDone t s hrel⟩
    · intro hfail
      exact False.elim (hNilFail t s hrel hfail)
  | cons a as ih =>
    intro t s hrel
    have ⟨hs, hf⟩ := hstep a as t s hrel
    constructor
    · intro t' hsucc
      rcases hConsSucc a as t s t' hrel hsucc with hdone | ⟨t_mid, hyield, hrest⟩
      · rcases hs (.inr t') hdone with ⟨res, hbody, hrel_res⟩
        cases res with
        | yield _ => exact False.elim hrel_res
        | done s' =>
          exact ⟨s', by simp [List.forIn_cons, hbody], hrel_res⟩
      · rcases hs (.inl t_mid) hyield with ⟨res, hbody, hrel_res⟩
        cases res with
        | done _ => exact False.elim hrel_res
        | yield s_mid =>
          rcases (ih t_mid s_mid hrel_res).1 t' hrest with ⟨s', htail, hdone_res⟩
          exact ⟨s', by simp [List.forIn_cons, hbody, htail], hdone_res⟩
    · intro hfail
      rcases hConsFail a as t s hrel hfail with hsf | ⟨t_mid, hyield, hrest⟩
      · simp [List.forIn_cons, hf hsf]
      · rcases hs (.inl t_mid) hyield with ⟨res, hbody, hrel_res⟩
        cases res with
        | done _ => exact False.elim hrel_res
        | yield s_mid =>
          simp [List.forIn_cons, hbody, (ih t_mid s_mid hrel_res).2 hrest]

/-- Helper equating `forIn [:n]` to `forIn (List.range n)` in `Option`. -/
theorem forIn_range_eq_list_range {σ : Type} (n : Nat) (s : σ)
    (f : Nat → σ → Option (ForInStep σ)) :
    forIn [:n] s f = forIn (List.range n) s f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [List.range_eq_range']

/-- Forward simulation rule for Velvet 2's `for _x_idx in [:n]`
(`Loop.Gadget.forInPureWithInvAndDone`), parameterized by remaining range suffixes
`List.range' k (n - k)`. -/
theorem Sim.forInRange {τ σ : Type}
    {n : Nat}
    {R_inv : List Nat → τ → σ → Prop}
    {R_done : τ → σ → Prop}
    {StepYield : Nat → τ → τ → Prop}
    {StepDone : Nat → τ → τ → Prop}
    {StepFail : Nat → τ → Prop}
    {LoopSucc : List Nat → τ → τ → Prop}
    {LoopFail : List Nat → τ → Prop}
    {body_tgt : Nat → σ → Option (ForInStep σ)}
    {inv_v : List Nat → Nat → List Nat → σ → Prop}
    {done_v : List Nat → σ → Prop}
    (hstep : ∀ a as, Sim (R_inv (a :: as)) (LoopStepRel (R_inv as) R_done)
      (LoopStepSucc (StepYield a) (StepDone a)) (StepFail a) (body_tgt a))
    (hNilSucc : ∀ t s t', R_inv [] t s → LoopSucc [] t t' → t' = t)
    (hNilDone : ∀ t s, R_inv [] t s → R_done t s)
    (hNilFail : ∀ t s, R_inv [] t s → ¬ LoopFail [] t)
    (hConsSucc : ∀ a as t s t', R_inv (a :: as) t s → LoopSucc (a :: as) t t' →
      StepDone a t t' ∨ ∃ t_mid, StepYield a t t_mid ∧ LoopSucc as t_mid t')
    (hConsFail : ∀ a as t s, R_inv (a :: as) t s → LoopFail (a :: as) t →
      StepFail a t ∨ ∃ t_mid, StepYield a t t_mid ∧ LoopFail as t_mid) :
    Sim (R_inv (List.range n)) R_done (LoopSucc (List.range n)) (LoopFail (List.range n))
      (fun s => Loop.Gadget.forInPureWithInvAndDone [:n] s body_tgt inv_v done_v) := by
  apply Sim.congr_target (p₁ := fun s => forIn (List.range n) s body_tgt)
  · intro s
    unfold Loop.Gadget.forInPureWithInvAndDone
    exact (forIn_range_eq_list_range n s body_tgt).symm
  · exact Sim.forInList hstep hNilSucc hNilDone hNilFail hConsSucc hConsFail (List.range n)

/-- Unpack a lattice meet `p ⊓ q` on `Prop` into `p ∧ q`. -/
theorem prop_meet_elim {p q : Prop} (h : p ⊓ q) : p ∧ q :=
  ⟨meet_le_left p q h, meet_le_right p q h⟩

/-- Rewrite a lattice meet `p ⊓ q` on `Prop` to `p ∧ q` (used by independent contract checks). -/
@[simp] theorem prop_meet_iff (p q : Prop) : (p ⊓ q) ↔ (p ∧ q) :=
  ⟨prop_meet_elim, fun ⟨hp, hq⟩ => le_meet (x := True) (y := p) (z := q) (fun _ => hp) (fun _ => hq) trivial⟩

/-- Unpack Velvet's pure-prop lifting `⌜p⌝` on `Prop` without touching inner expressions. -/
theorem prop_ofProp_iff (p : Prop) : (⌜p⌝ : Prop) ↔ p := by simp

/-- Prove contravariant contract refinement `P_src → P_velvet` by unpacking Velvet's
    `⊓` / `⌜·⌝` / `Named.mk` / `⊤` wrappers without simplifying inner expressions. -/
macro "prove_contract_pre" : tactic =>
  `(tactic| (
    repeat (first
      | rw [prop_meet_iff]
      | rw [prop_ofProp_iff]
      | rw [Named.mk_eq]
      | rw [Lean.Order.top_prop_eq])
    try simp only [and_imp]
    repeat (first | assumption | trivial | omega | cases ‹_ ∧ _› | constructor)))

/-- Prove covariant contract refinement `Q_velvet → Q_src` from `hpost` by unpacking
    Velvet's `⊓` / `⌜·⌝` / `Named.mk` / `⊤` wrappers without simplifying inner expressions. -/
macro "prove_contract_post" h:ident : tactic =>
  `(tactic| (
    repeat (first
      | rw [prop_meet_iff] at $h:ident
      | rw [prop_ofProp_iff] at $h:ident
      | rw [Named.mk_eq] at $h:ident
      | rw [Lean.Order.top_prop_eq] at $h:ident)
    try simp only [and_imp] at $h:ident ⊢
    repeat (first | assumption | exact $h:ident | cases ‹_ ∧ _› | constructor)))

/-- End-to-end soundness theorem composing Velvet's `Triple` with `Sim`. -/
theorem Sim.sound_of_triple {τ₁ τ₂ σ₁ σ₂ : Type _}
    {R_in : τ₁ → σ₁ → Prop} {R_out : τ₂ → σ₂ → Prop}
    {Succ : τ₁ → τ₂ → Prop} {Fail : τ₁ → Prop}
    {target : σ₁ → Option σ₂} {pre : Prop} {post : σ₂ → Prop} {epost : Prop}
    {t₀ : τ₁} {s₀ : σ₁}
    (hvelvet : Triple (target s₀) pre post epost)
    (hepost : epost → False)
    (hsim : Sim R_in R_out Succ Fail target)
    (hpre : pre)
    (hrel : R_in t₀ s₀) :
    ¬ Fail t₀ ∧ (∀ t', Succ t₀ t' → ∃ s', post s' ∧ R_out t' s') := by
  have ⟨hs, hf⟩ := hsim t₀ s₀ hrel
  constructor
  · intro hfail
    exact hepost (triple_option_none hvelvet hpre (hf hfail))
  · intro t' hsucc
    rcases hs t' hsucc with ⟨s', hsome, hrout⟩
    exact ⟨s', triple_option_some hvelvet hpre hsome, hrout⟩

/-- Two-step non-local composition (Fig. 10 of Parthasarathy et al. 2024). -/
theorem combine_nonlocal {M : Type _}
    (Correct_tgt : M → Prop) (SpecWf : M → Prop) (Correct_src : M → Prop)
    (hrel : ∀ m, Correct_tgt m →
      SpecWf m ∧ ((∀ m', SpecWf m') → Correct_src m)) :
    (∀ m, Correct_tgt m) → (∀ m, Correct_src m) := by
  intro hall m
  exact (hrel m (hall m)).2 (fun m' => (hrel m' (hall m')).1)

end LemmaScriptValidate
