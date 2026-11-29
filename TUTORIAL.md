# `lemmascript-validate` Tutorial: Methodology & Implementation

This tutorial explains how `lemmascript-validate` works, both conceptually (the translation-validation methodology from Parthasarathy et al., *"Towards Trustworthy Automated Program Verifiers: Formally Validating Translations into an Intermediate Verification Language"*, PLDI 2024) and concretely (every Lean 4 module and Node.js script in this repo).

---

## 1. The Problem: Why Validate Translations?

LemmaScript is a **translational verifier**:

```text
foo.ts  ──(lsc: ~600 KB of TS passes)──►  foo.def.lean (Velvet 2)  ──(prove_correct)──►  foo.spec
```

When `foo.proof.lean` succeeds, Lean's kernel certifies `foo.spec`—a theorem about the **generated Velvet method**, *not* directly about `foo.ts`.

If a bug in `lsc` (extraction, narrowing, peephole optimization, loop lowering, or Lean emission) produces a Velvet method that does not match `foo.ts`, Velvet can still verify it. For example, if a buggy emitter replaced the body of `clamp(x, lo, hi)` with `return lo`, Velvet's `prove_correct clamp` would **still pass** (because `lo ≤ hi` implies `lo ≥ lo ∧ lo ≤ hi`), even though `clamp.ts` does something completely different.

Proving the entire ~600 KB `lsc` compiler correct *once and for all* is impractical—it is written in TypeScript, evolves rapidly, and performs many context-dependent optimizations.

### The Solution: Per-Run Translation Validation

Instead of verifying `lsc` once and for all, **keep `lsc`'s imperative body lowering untrusted** and validate each translated method independently inside Lean 4 *(contract translation of `//@ requires`/`//@ ensures` into Velvet specs currently stays in the TCB — see Section 7)*:

```text
                   foo.ts (original TypeScript)
                    │                        │
      (Gap 1: Node.js diff-test)             │ (UNTRUSTED lsc lowering)
                    ▼                        ▼
           TSCore AST (`fooAST`)       Velvet `method foo`
           semantics: `evalStmt`       proof: `foo.spec`
                    ▲                        │
                    │  Gap 2: `foo_sim`      │
                    │  (Forward Simulation   │
                    │   checked in Lean 4)   │
                    └────────────────────────┘
                                 │
                        Sim.sound_of_triple
                                 ▼
                         `foo_ts_sound`
                  (theorem purely on `fooAST`!)
```

Notice the **two gaps** and how each is closed:

1. **Gap 1 (Node.js runtime ↔ `TSCore` semantics):** Closed empirically by making `TSCore`'s operational semantics (`evalStmt`) **executable** in Lean 4 and differentially testing it against actual Node.js execution (`tools/diff-test.mjs`).
2. **Gap 2 (`TSCore` semantics ↔ Velvet 2):** Closed **formally inside Lean 4's kernel** by proving a forward simulation (`foo_sim`) and composing it with Velvet's `foo.spec` via `Sim.sound_of_triple`.

Because both Velvet 2 and `lemmascript-validate` live in **Lean 4**, there is a single proof kernel checking both program verification and translation validation end-to-end.

### Division of Labor: What `*_sim` vs. `prove_correct` Each Catch

```text
  TS body  ══(*_sim)══►  Lean body  ──(prove_correct)──►  Lean spec
              ▲                            ▲
     catches compiler bugs        catches bugs in YOUR code
   (even with weak ensures!)      (needs real ensures/invariants!)
```

- **`*_sim`** checks **compiler faithfulness**: does the generated Lean body behave identically to the original TypeScript body on every input? It catches lowering bugs even when `ensures` is weak — for instance, on `countKeep([keep, keep])` (BUG-01), pre-fix `lsc` emitted Lean returning `0` instead of JavaScript's `2`; `prove_correct` passed because `0` still satisfied `-1 ≤ res ≤ items.length`, whereas `countKeep_sim` rejected it immediately (`2 ≠ 0`).
- **`prove_correct`** checks **algorithm correctness**: does the method satisfy your `requires`/`ensures`/`invariant` contract and avoid runtime hazards? `*_sim` alone would happily certify that a buggy TypeScript `binarySearch` compiles to an equally buggy Lean `binarySearch`; `prove_correct` is what proves your algorithm right.
- **Contract boundary:** Together they prove **TS body ⊨ Lean spec**, while still trusting that `lsc` translated your `//@ requires`/`//@ ensures` annotations into the intended Lean spec.

---

## 2. Core Methodology: One Generic `Sim` Judgment (`LemmaScriptValidate/Sim.lean`)

The foundation of Parthasarathy et al. (Sec. 3) is a **single generic forward-simulation judgment** parameterized over:
* Input and output **state relations** (`R_in`, `R_out`) linking source states to target states,
* Abstract **success** (`Succ`) and **failure** (`Fail`) predicates on the source side, and
* A target computation.

In Velvet 2, every total-correctness `method` elaborates to a Lean function in the `Option` monad (`some v` for normal return, `none` for failure/divergence). So `Sim` in `LemmaScriptValidate/Sim.lean` is:

```lean
def Sim {τ₁ τ₂ σ₁ σ₂ : Type _}
    (R_in : τ₁ → σ₁ → Prop)
    (R_out : τ₂ → σ₂ → Prop)
    (Succ : τ₁ → τ₂ → Prop)
    (Fail : τ₁ → Prop)
    (target : σ₁ → Option σ₂) : Prop :=
  ∀ t s, R_in t s →
    (∀ t', Succ t t' → ∃ s', target s = some s' ∧ R_out t' s') ∧
    (Fail t → target s = none)
```

Read both clauses carefully:
* **Failure clause (`Fail t → target s = none`):** This is what gives **safety/soundness**. If the source program fails (e.g., out-of-bounds array access or division by zero), the target *must* fail (`none`). Since Velvet's total-correctness `Triple` proves the target *never* returns `none`, it immediately follows that the source **cannot fail**.
* **Success clause (`Succ t t' → ∃ s', target s = some s' ∧ R_out t' s'`):** Needed for **two reasons**:
  1. Compositionality (sequential composition needs to know the intermediate target state `s'` still relates to `t'` via `R_out`), and
  2. Postcondition transfer (knowing `target s = some s'` lets Velvet's `Triple` transfer the verified postcondition from `s'` back to `t'` via `R_out`).

### Composing `Sim` with Velvet's `Triple`: `Sim.sound_of_triple`

Velvet's `prove_correct foo` produces a theorem:

```lean
foo.spec : ∀ params, Triple (foo params) pre post epost
```

where under total correctness, `epost` is `⌜⟪termination_semantics : False⟫⌝` (uninhabited). `Sim.sound_of_triple` (`Sim.lean`) combines `foo.spec` with `foo_sim` in 7 lines:

```lean
theorem Sim.sound_of_triple
    (hvelvet : Triple (target s₀) pre post epost)
    (hepost : epost → False)
    (hsim : Sim R_in R_out Succ Fail target)
    (hpre : pre)
    (hrel : R_in t₀ s₀) :
    ¬ Fail t₀ ∧ (∀ t', Succ t₀ t' → ∃ s', post s' ∧ R_out t' s')
```

### Instantiation-Independent Rules

Because `Sim` is polymorphic in `τ`, `σ`, `R_in`, `R_out`, `Succ`, `Fail`, we prove the recurring simulation idioms **once and for all**:

| Rule (`Sim.lean`) | Paper Equivalent | Purpose |
|---|---|---|
| `Sim.comp` | `COMP` (Fig. 5) | Sequential composition `p₁ >>= p₂` |
| `BSim` / `Sim.bprop` | `bSim` / `BPROP` (Fig. 5) | Stuttering steps (auxiliary target bindings that don't change source state) |
| `Sim.cons` | `CONS` (Fig. 13) | Weakening `R_in`/`Succ`/`Fail` and strengthening `R_out` |
| `Sim.congr_target` | — | Replacing our composed target expression with Velvet's actual `method` via extensional equality |
| `Sim.whileLoopTotal` | Loop extension | Forward simulation for Velvet's `Loop.Gadget.whileLoopTotal` |
| `combine_nonlocal` | Fig. 10 | Two-step non-local composition (`SpecWf` + per-method soundness → global soundness) |

### How `Sim.whileLoopTotal` Works Without Any Axioms

Velvet 2 elaborates total `while` loops into `Loop.Gadget.whileLoopTotal`, which unfolds to Lean's `forIn Lean.Loop.mk s₀ body_tgt`—a `partial` combinator whose execution cannot be unfolded directly by structural recursion.

Instead of adding axioms, `Sim.whileLoopTotal` uses a neat Lean 4 trick with **`Std.Internal.Do.Spec.forIn_loop`**:
* A finite source `while` execution terminates (or fails) in some finite step count `n : Nat`.
* For the **Success case**, we define the minimal remaining source step count `meas s : Nat` (via the well-ordering principle `exists_min_nat` on `Nat`) and prove:
  `Triple (forIn Lean.Loop.mk s₀ body_tgt) (I (.inl s₀)) (fun s => R_done t_final s) False`
  using `Spec.forIn_loop`. Eliminating that `Triple` immediately gives `∃ s', forIn Lean.Loop.mk s₀ body_tgt = some s' ∧ R_done t_final s'`.
* For the **Failure case**, we run the exact same `Spec.forIn_loop` argument with **`post := fun _ => False`** and **`epost := True`**! Eliminating that `Triple` proves `forIn Lean.Loop.mk s₀ body_tgt = none`.

Both cases check purely inside Lean's standard kernel with zero extra axioms.

---

## 3. Source Semantics (`LemmaScriptValidate/TSCore.lean`)

`TSCore.lean` defines a deep-embedded AST (`Expr`, `Stmt`) and an **executable** fuel-indexed big-step evaluator `evalStmt : Nat → Stmt → Env → Option ExecRes`.

### Why an Executable Fuel-Indexed Semantics?

1. **Zero drift between Gap 1 and Gap 2:** `tsc-eval` (`Main.lean`) runs `evalStmt` directly to compare against Node.js, and every `*_sim` proof in Lean reasons about that exact same `evalStmt` function via:
   ```lean
   def StmtEval (s : Stmt) (env : Env) (r : ExecRes) : Prop :=
     ∃ fuel, evalStmt fuel s env = some r
   ```
2. **Built-in finite step count for loops:** The fuel index `n` in `evalStmt n (.whileLoop c body) env` plugs straight into `Sim.whileLoopTotal`'s `LoopSucc n` / `LoopFail n` predicates.

### Explicit Runtime Failures Catch Silent Mismatches

Two real semantic gaps between JavaScript/TypeScript and Lean/Velvet are modeled directly in `evalExpr`:

1. **Partial array indexing (`Expr.arrIdx`):**
   ```lean
   | .arrIdx arrE idxE =>
     match evalExpr env arrE, evalExpr env idxE with
     | some (.arr xs), some (.int i) =>
       if h : 0 ≤ i ∧ i.toNat < xs.size then some (.int xs[i.toNat])
       else none   -- becomes ExecRes.fail!
   ```
   In Velvet, LemmaScript emits defaulted indexing `arr[i]!` (which silently returns `0` on out-of-bounds reads), whereas JavaScript returns `undefined`. Because `TSCore` marks out-of-bounds reads as `fail`, **no translation proof can succeed unless every array read is provably in bounds**.
2. **Floor division (`BinOp.floorDiv`):**
   `Math.floor(a / b)` evaluates to `none` (`fail`) when `b = 0`, and `Int.fdiv a b` otherwise. LemmaScript emits Lean's `a / b` (`Int.ediv`). The lemma `evalExpr_floorDiv_pos` bridges them by proving `Int.fdiv a b = a / b` whenever `0 < b` (e.g., `b = 2` in `binarySearch`).

### Compositional Expression Lemmas

`TSCore.lean` also provides small compositional lemmas (`evalExpr_add`, `evalExpr_add_nat`, `evalExpr_lt_nat`, `evalExpr_lt_int`, `evalExpr_arrIdx_nat`, `evalExpr_arrIdx_int`, `evalExpr_floorDiv_pos`, etc.) and the unconditional environment lookup lemma:

```lean
@[simp] theorem Env.get?_set (env : Env) (x y : String) (v : Val) :
    get? (set env x v) y = if x == y then some v else get? env y := rfl
```

Having `get?_set` as an unconditional rewrite lets `simp_all` reduce environment lookups on concrete variable names (`"result" == "x"` → `false`) automatically without extra inequality proofs.

---

## 4. Syntax-Directed Rules & Lean Tactics (`SimRules.lean` & `Tactic.lean`)

### Three Instantiations of `Sim`

Every statement form is validated using one of three instantiations of `Sim` (`TSCore.lean`):

| Abbreviation | Source Outcomes | Target Return Type | Used For |
|---|---|---|---|
| `tsStmtSim R_in R_out s p` | `StmtCont` / `StmtFail` | `Option σ₂` | Sequential statements (`let`, `assign`, non-breaking `if`, `while`) |
| `tsLoopBodySim R_in R_y R_d s p` | `StmtCont` (`inl`) & `StmtBrk` (`inr`) / `StmtFail` | `Option (ForInStep σ₂)` | Statements inside a `while` loop that may `yield` or `break` |
| `tsFuncSim R_in R_out s p` | `FuncRet` / `FuncFail` | `Option Ret` | Top-level function body ending in `return` |

### Key Rules in `SimRules.lean`

* **Continuing statements:** `ts_skip`, `ts_letDecl`, `ts_assign`, `ts_seq_cont`, `ts_ite_cont`.
* **Loop bodies:** `ts_break_step`, `ts_skip_step`, `ts_cont_step` (lift a continuing statement to `yield`), `ts_seq_step` (non-jumping `s1` before loop tail `s2`), `ts_seq_step_brk` (possibly-breaking `s1`, such as `if (cond) { ...; break; }`, before `s2`), `ts_ite_step`.
* **Loops:** `ts_whileLoopTotal_cond` — matches Velvet's `elabDoWhileVelvet` (`if c_tgt then p_body else pure (.done s)`) in a single rule application.
* **Functions:** `ts_ret`, `ts_seq_func`.
* **Automatic jump-freedom (`rfl`):** Sequencing `s1; s2` requires knowing `s1` cannot `return` or `break` unexpectedly. Instead of proving this manually per example, `SimRules.lean` defines computable Boolean checkers `Stmt.hasNoJump` and `Stmt.hasNoRet` with soundness theorems `stmtNoJump_of_hasNoJump` and `noRet_of_hasNoRet`—so every jump-freedom premise is discharged in one token by `(hnj := rfl)`.

### Automated Tactics (`LemmaScriptValidate/Tactic.lean`)

Three tactics discharge all leaf obligations in generated `.valid.lean` files:

1. **`ts_eval` (syntax-directed `elab` tactic):**
   Inspects the head constructor of `e` directly in `MetaM` (`Expr.var`, `Expr.intLit`, `Expr.arrLen`, `Expr.arrIdx`, `Expr.binop` + `BinOp.*`) and dispatches straight to the matching `evalExpr_*` lemma in $O(|e|)$ time.
   * *Why `elab` instead of a recursive macro?* Recursive Lean tactic macros expand at macro-expansion time (hitting `maxRecDepth`), whereas `runTsEval : TacticM Unit` inspects the goal term dynamically, backtracks cleanly between `Nat` and `Int` rules (e.g., `evalExpr_add_nat` vs `evalExpr_add`), and discharges array-bounds / positive-divisor subgoals with `omega`.
2. **`ts_rel`:** Splits state-relation conjunctions (`repeat (any_goals apply And.intro)`) and solves each conjunct via `simp_all` (for `Env.get?` equalities) or `omega` (for arithmetic bounds invariants).
3. **`ts_leaf`:** Unpacks `∧`, `×`, and `∃` hypotheses from the context and dispatches to `refine ⟨_, by ts_eval, by ts_rel⟩`, `Env.has`, `ts_eval`, or `ts_rel`.

---

## 5. Walkthrough of Two Generated Proofs

### Example 1: `Generated/ClampValid.lean` (Loop-Free)

A generated `*Valid.lean` file always has **4 sections**:

1. **Verbatim Velvet definition & proof:** Copied straight from `../LemmaScript/examples/clamp.def.lean` and `clamp.proof.lean` (giving `clamp` and `clamp.spec`).
2. **Deep-embedded `TSCore` AST (`clampAST`):** Parsed directly from `clamp.ts`, independent of `lsc`:
   ```lean
   def clampAST : Stmt :=
     (.seq (.letDecl "result" (.var "x"))
       (.seq (.ite (.binop .lt (.var "result") (.var "lo")) (.assign "result" (.var "lo")) .skip)
         (.seq (.ite (.binop .gt (.var "result") (.var "hi")) (.assign "result" (.var "hi")) .skip)
           (.ret (.var "result")))))
   ```
3. **Simulation proof (`clamp_sim`):**
   * Defines `abbrev R_in` (mapping `"x"`, `"lo"`, `"hi"` + precondition `lo ≤ hi`) and `abbrev R_mid` (adding mutable `"result"` mapped to `s : Int`). Making these `abbrev`s allows `ts_leaf`/`ts_rel` to see through them automatically.
   * Proves 4 one-line step lemmas (`hs_1` for `let result = x`, `hs_2`/`hs_3` for the two `if`s, `h_ret` for `return result`), each discharged by `ts_leaf`.
   * Chains them with `ts_seq_func (hnj := rfl)` into `h_chain`.
   * Calls `Sim.congr_target` and proves our composed pipeline equals Velvet's `clamp x lo hi` by unfolding `clamp` and closing the finite branch cases with `split`/`simp_all`/`omega`.
4. **End-to-end soundness theorem (`clamp_ts_sound`):**
   Calls `Sim.sound_of_triple` on `clamp.spec` + `clamp_sim` and unpacks Velvet's named `ensures` clauses via `prop_meet_elim`. The resulting theorem mentions **only `clampAST` and `TSCore`**—Velvet's method body and `lsc`'s body lowering disappear from the final guarantee (with the `requires`/`ensures` propositions themselves still read from `.def.lean`).

### Example 2: `Generated/BinarySearchValid.lean` (Loops, `break`, `Math.floor`, Array Bounds)

`binarySearch` exercises every hard feature at once:

1. **State relation carrying bounds invariants (`R_loop`):**
   Velvet's loop state is the tuple `s : Int × Int × Int` representing `(lo, hi, result)`. `gen-valid.mjs` reads the `//@ invariant` hints from `binarySearch.ts` and injects the arithmetic bounds into `R_loop`:
   ```lean
   abbrev R_loop (arr : Array Int) (target : Int) (env : Env) (s : Int × Int × Int) : Prop :=
     env.get? "arr" = some (.arr arr) ∧
     env.get? "target" = some (.int target) ∧
     env.get? "lo" = some (.int s.1) ∧
     env.get? "hi" = some (.int s.2.1) ∧
     env.get? "result" = some (.int s.2.2) ∧
     (0 ≤ s.1) ∧ (s.1 ≤ (arr.size : Int)) ∧ (-1 ≤ s.2.1) ∧ (s.2.1 < (arr.size : Int))
   ```
2. **Local `const mid = Math.floor((lo + hi) / 2)` inside the loop:**
   Introduces an intermediate relation `R_mid_1` extending `s` to a 4-tuple `(lo, hi, result, mid)` carrying `mid = (lo + hi) / 2` and `(∃ env₀, R_loop ... ∧ lo ≤ hi)`.
   * Inside the `if` branches, `ts_leaf` unpacks `∃ env₀, ...` to recover `0 ≤ lo`, `hi < arr.size`, and `lo ≤ hi`.
   * `ts_eval` applies `evalExpr_arrIdx_int`, and `omega` proves **`0 ≤ mid ∧ mid.toNat < arr.size`**—certifying that `arr[mid]` never goes out of bounds and equals Velvet's defaulted `arr[mid.toNat]!`.
   * `evalExpr_floorDiv_pos` bridges `Math.floor((lo + hi) / 2)` (`Int.fdiv`) to Velvet's `(lo + hi) / 2` (`Int.ediv`).
3. **Equating the loop with Velvet's elaborated `binarySearch`:**
   After chaining the pre-loop `let`s, `ts_whileLoopTotal_cond`, and `return result`, `Sim.congr_target` unfolds `binarySearch` and `Loop.Gadget.whileLoopTotal`, applies `congrArg` + `funext _ s` to focus on the loop body, and closes both the `lo ≤ hi` and `¬(lo ≤ hi)` cases with `by_cases hcond : (s.1 ≤ s.2.1) <;> simp [hcond] <;> grind`.

---

## 6. How the Tooling Works (`tools/`)

### `tools/gen-valid.mjs` — AST + Hint Extractor
* Uses the official TypeScript compiler API (`ts.createSourceFile` from `typescript`, independent of LemmaScript's `extract.ts` / IR) as a fail-closed AST walker into `TSCore` (rejecting unsupported `ts.SyntaxKind` nodes loudly instead of mis-parsing).
* Extracts lightweight hints from `//@` comments via `ts.getLeadingCommentRanges`:
  * `//@ type x nat` → maps `x` to `Nat` (with `↑x` in `Env` equalities),
  * `//@ requires ...` → extracts arithmetic bounds for `R_in` (e.g., `arr.length > 0` in `maxElement.ts` and `isSorted.ts`),
  * `//@ invariant ...` → extracts arithmetic bounds for `R_loop`.
* Recursively generates the compositional proof script (`hb_1`, `hb_2`, ...) mirroring the AST structure and emits `Generated/<Name>Valid.lean` + `Generated.lean`.

### `tools/diff-test.mjs` — Gap 1 Conformance Testing
* Loads the actual `.ts` functions from `../LemmaScript/examples/` in a Node.js VM sandbox.
* Executes the compiled Lean binary `tsc-eval` (`Main.lean`), which runs `TSCore.evalStmt` on the **exact** `*AST` definitions inside `Generated/*Valid.lean`.
* Asserts identical return values across 250 randomized + edge-case inputs (50 per example).

### `tools/mutation-test.mjs` — Testing the Validator Itself
* Takes copies of `Generated/*Valid.lean` and `Examples/*Valid.lean`, injects 16 realistic translator bugs into the Velvet `method` definitions (dropping `prove_correct` and `*_ts_sound` to isolate `*_sim`), plus 2 contract-tampering bugs (`ensures := True` and `requires := False` in `ClampValid.lean`, isolating Section 4 `clamp_ts_sound` after confirming Velvet `prove_correct` and `clamp_sim` still pass), and runs `lean` in bounded parallel batches to verify **18/18 bugs are rejected**.
* Specifically verifies for Mutation #1 (`clamp` → `return lo`) that **Velvet's `prove_correct clamp` still succeeds** while `clamp_sim` rejects it, and for Mutations #17–18 that **both Velvet `prove_correct` and `clamp_sim` still succeed** while independent contract refinement in `clamp_ts_sound` rejects them.
* Conversely, semantically equivalent translations (such as `if result < lo then result := lo` rewritten to `if result ≤ lo then result := lo`) are *accepted* by `clamp_sim` because `Sim` validates semantic behavior rather than syntactic equality.

---

## 7. Trusted Computing Base (TCB) & Extending Coverage

### What Is Removed From vs. Kept in the TCB

| Component | Status | Notes |
|---|---|---|
| LemmaScript `lsc` imperative body lowering (`extract`, `resolve`, `transform`, `narrow`, `peephole`, `lean-emit`) | **Untrusted** | Removed from the TCB for validated functions |
| LemmaScript `lsc` contract translation (`//@ requires` / `//@ ensures` → Velvet `requires`/`ensures`) | **Untrusted** (`live-gen`) | Removed from the TCB for the 6 `live-gen` modules via independent `.ts` spec parsing and Hoare contract refinement (`P_src → P_velvet` and `Q_velvet → Q_src`); hand-written `Examples/*` still verify against stated Lean contracts |
| `tools/gen-valid.mjs` proof generator | **Untrusted** | Lean 4 independently checks every generated proof |
| Lean 4 kernel + `Std.Internal.Do` | Trusted | Standard proof assistant TCB |
| `TSCore` semantics (`TSCore.lean`) | Trusted | Small (~200 LoC), empirically grounded against Node.js via `diff-test.mjs` |
| TypeScript AST + spec walker in `gen-valid.mjs` (`ts.createSourceFile` → `TSCore.Stmt` + `//@ requires`/`ensures` parser) | Trusted | Uses `tsc`'s canonical parser; must faithfully map supported TS AST nodes and contract expressions into Lean (body verified indirectly by `diff-test.mjs`) |

### How to Add a New TypeScript Feature

To extend `lemmascript-validate` to a new LemmaScript feature (e.g., `for..of`, array mutation `arr[i] = e`, `Nullish`, or helper calls):

1. **Semantics (`TSCore.lean`):** Add the AST constructor to `Expr`/`Stmt`, implement its executable step in `evalExpr`/`evalStmt` (marking runtime hazards as `none`/`fail`), and add compositional `evalExpr_*` lemmas.
2. **Differential test (`Main.lean` + `tools/diff-test.mjs`):** Add a real example using the feature and verify `TSCore.evalStmt` matches Node.js.
3. **Simulation rule (`SimRules.lean`):** Prove one compositional `Sim` rule (e.g., `ts_forIn` via `Loop.Spec.forInPure`, or `ts_arrSet` for array mutation) and update `hasNoJump`/`hasNoRet`.
4. **Tactic (`Tactic.lean`):** Add a branch in `runTsEval` for any new `Expr` constructor.
5. **Generator (`tools/gen-valid.mjs`):** Teach the parser and proof-script emitter to emit the new AST node and invoke the new `SimRules` lemma.
6. **Verify:** Run `node tools/gen-valid.mjs && lake build && node tools/diff-test.mjs && node tools/mutation-test.mjs`.
