/-
  STRESS TEST — Frontier 1B: C-style `for` + `continue`-inversion + duplicated update + JS `%` (`Int.tmod`).
  Source: `countOdds` in ../LemmaScript/examples/forContinue.ts
  Target: `countOdds` in ../LemmaScript/examples/forContinue.def.lean + .proof.lean
-/
import Velvet
import LemmaScriptValidate

namespace Generated.CountOdds

open LemmaScriptValidate
open LemmaScriptValidate.TS

/-! ## 1. Verbatim Velvet definitions & proof from LemmaScript -/

set_option velvet.semantics.termination "total"

method countOdds (xs : Array Int) returns (res : Int)
  ensures ensures_1: (res ≤ xs.size : Prop)
  do
    let mut n : Int := 0
    let mut i : Nat := 0
    while i < xs.size
      invariant invariant_1: (i ≤ xs.size : Prop)
      invariant invariant_2: (n ≤ i : Prop)
      decreasing xs.size - i
    do
      if Int.tmod xs[i]! 2 = 0 then
        i := i + 1
      else
        n := n + 1
        i := i + 1
    return n

prove_correct countOdds by
  velvet_vcgen [countOdds] with finish

/-! ## 2. Deep-embedded TSCore AST (directly from `countOdds` in `forContinue.ts`) -/

def countOddsAST : Stmt :=
  (.seq (.letDecl "n" (.intLit 0))
    (.seq
      (.forLoop
        (.letDecl "i" (.intLit 0))
        (.binop .lt (.var "i") (.arrLen (.var "xs")))
        (.assign "i" (.binop .add (.var "i") (.intLit 1)))
        (.seq
          (.ite (.binop .eq (.binop .mod (.arrIdx (.var "xs") (.var "i")) (.intLit 2)) (.intLit 0))
            .continueStmt
            .skip)
          (.assign "n" (.binop .add (.var "n") (.intLit 1)))))
      (.ret (.var "n"))))

/-! ## 3. Translation Validation Certificate (C-style `for` + `continue` ↔ lowered `while`) -/

abbrev R_in (xs : Array Int) (st : State) (_ : Unit) : Prop :=
  st.env.get? "xs" = some (.arrRef 0) ∧
  st.heap[0]? = some xs

abbrev R_pre (xs : Array Int) (st : State) (n : Int) : Prop :=
  st.env.get? "xs" = some (.arrRef 0) ∧
  st.heap[0]? = some xs ∧
  st.env.get? "n" = some (.int n)

abbrev R_loop (xs : Array Int) (st : State) (s : Int × Nat) : Prop :=
  st.env.get? "xs" = some (.arrRef 0) ∧
  st.heap[0]? = some xs ∧
  st.env.get? "n" = some (.int s.1) ∧
  st.env.get? "i" = some (.int ↑s.2) ∧
  s.2 ≤ xs.size

theorem countOdds_sim (xs : Array Int) :
    tsFuncSim (R_in xs) (fun vh r => vh.1 = .int r)
      countOddsAST (fun _ => countOdds xs) := by
  have h_n : tsStmtSim (R_in xs) (R_pre xs) (.letDecl "n" (.intLit 0)) (fun _ => pure (0 : Int)) := by
    apply ts_letDecl; ts_leaf
  have h_i : tsStmtSim (R_pre xs) (R_loop xs) (.letDecl "i" (.intLit 0)) (fun n => pure (n, (0 : Nat))) := by
    apply ts_letDecl; ts_leaf
  have h_upd_cont : tsStmtSim
      (fun st (s : Int × Nat) => (R_loop xs st s ∧ s.2 < xs.size) ∧ Int.tmod xs[s.2]! 2 = 0)
      (R_loop xs)
      (.assign "i" (.binop .add (.var "i") (.intLit 1)))
      (fun s => pure (s.1, s.2 + 1)) := by
    apply ts_assign <;> ts_leaf
  have h_inc_n : tsStmtSim
      (fun st (s : Int × Nat) => (R_loop xs st s ∧ s.2 < xs.size) ∧ ¬ Int.tmod xs[s.2]! 2 = 0)
      (fun st (s : Int × Nat) => R_loop xs st s ∧ s.2 < xs.size)
      (.assign "n" (.binop .add (.var "n") (.intLit 1)))
      (fun s => pure (s.1 + 1, s.2)) := by
    apply ts_assign <;> ts_leaf
  have h_upd_fall : tsStmtSim
      (fun st (s : Int × Nat) => R_loop xs st s ∧ s.2 < xs.size)
      (R_loop xs)
      (.assign "i" (.binop .add (.var "i") (.intLit 1)))
      (fun s => pure (s.1, s.2 + 1)) := by
    apply ts_assign <;> ts_leaf
  have h_rest := ts_forBody_cont (R_d := R_loop xs) h_inc_n h_upd_fall
  have h_body := ts_forBody_seq_ite_continue
    (c := .binop .eq (.binop .mod (.arrIdx (.var "xs") (.var "i")) (.intLit 2)) (.intLit 0))
    (c_tgt := fun (s : Int × Nat) => Int.tmod xs[s.2]! 2 = 0)
    (by ts_leaf)
    h_upd_cont
    h_rest
  have h_for := ts_forLoop_while_total
    (R_in := R_pre xs) (R_inv := R_loop xs) (R_done := R_loop xs)
    (c := .binop .lt (.var "i") (.arrLen (.var "xs")))
    (c_tgt := fun (s : Int × Nat) => s.2 < xs.size)
    (inv_v := fun _ => True) (done_v := fun _ => True) (meas_v := fun _ => ⟨`m, none, 0⟩)
    h_i
    (by ts_leaf)
    h_body
    (by ts_leaf)
  have h_ret : tsFuncSim (R_loop xs) (fun vh r => vh.1 = .int r)
      (.ret (.var "n")) (fun (s : Int × Nat) => pure s.1) := by
    apply ts_ret; ts_leaf
  have h_chain := ts_seq_func (hnj := rfl) h_for h_ret
  have h_chain := ts_seq_func (hnj := rfl) h_n h_chain
  refine Sim.congr_target ?_ h_chain
  intro _
  unfold countOdds Loop.Gadget.whileLoopTotal
  simp only [bind, Option.bind, pure]
  apply congrArg (fun f => Option.bind (forIn Lean.Loop.mk (0, 0) f) _)
  funext _ s
  by_cases hc : s.2 < xs.size <;> simp [hc] <;> grind

/-! ## 4. End-to-End Soundness Theorem on TSCore -/

theorem countOdds_ts_sound (xs : Array Int) :
    ¬ FuncFail countOddsAST { env := [("xs", .arrRef 0)], heap := #[xs] } ∧
    ∀ vh, FuncRet countOddsAST { env := [("xs", .arrRef 0)], heap := #[xs] } vh →
      ∃ res : Int, vh.1 = .int res ∧
        (res ≤ xs.size) := by
  have hvelvet := countOdds.spec xs
  have hsound := Sim.sound_of_triple
    (s₀ := ())
    (t₀ := { env := [("xs", .arrRef 0)], heap := #[xs] })
    hvelvet
    (fun h => by simp [Named.mk_eq] at h)
    (countOdds_sim xs)
    (by trivial)
    (by simp [R_in, Env.get?])
  refine ⟨hsound.1, ?_⟩
  intro vh hret
  rcases hsound.2 vh hret with ⟨res, hpost, hveq⟩
  have he1 := hpost
  simp [Named.mk_eq] at he1
  exact ⟨res, hveq, he1⟩

end Generated.CountOdds
