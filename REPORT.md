# Translation Validation for LemmaScript: Methodology, Implementation, and Findings

This report documents `lemmascript-validate`, an instantiation of **per-run formal translation validation** — adapted from Parthasarathy et al. (PLDI 2024), *"Towards Trustworthy Automated Program Verifiers: Formally Validating Translations into an Intermediate Verification Language"* — for **LemmaScript**'s Lean 4 (**Velvet 2**) backend.

Rather than verifying LemmaScript's compiler (`lsc`) once and for all, `lemmascript-validate` produces a Lean 4 forward-simulation certificate for each translated function, removing `lsc`'s **imperative body lowering** (and Velvet's VC generator) from the trusted computing base (TCB); contract translation of `//@ requires` / `//@ ensures` into Velvet specs remains in the TCB. Stress-testing the approach on LemmaScript's hardest lowering passes also uncovered multiple **real soundness bugs in `lsc`**—starting with `eliminateReturnInLoops` on `examples/forContinue.ts` (`countKeep`), followed by dropped empty `switch` arms (`matchToIfChains`), signed floor division (`Int.ediv` vs `Int.fdiv`), and guarded `break` inside `switch` (see [LOG.md](LOG.md) for the full bug tracker).

---

## 1. Why the Approach Works: Separating What the Proof *Uses* from What You *Trust*

In LemmaScript's Lean backend, `lsc` translates annotated TypeScript (`*.ts`) into Velvet 2 methods (`*.def.lean`), and Velvet's `prove_correct` tactic verifies them (`*.proof.lean`):

```text
  TypeScript (*.ts) ──[ lsc: narrowing, desugaring, lowering ]──► Velvet 2 (*.def.lean) ──[ velvet_vcgen ]──► f.spec
```

Without translation validation, a green `prove_correct` only certifies *whatever Lean code `lsc` happened to emit*. If a lowering pass in `lsc` silently drops a branch, binds a stale variable, or mismodels a JS operator, Velvet can happily prove a postcondition that is **false at runtime in JavaScript**.

### The Per-Run Forward-Simulation Certificate (`f_sim`)
Following Parthasarathy et al. (2024), we define a small, executable operational semantics for TypeScript (`TSCore` in `LemmaScriptValidate/TSCore.lean`) and prove a per-function **forward simulation** (`Sim` in `LemmaScriptValidate/Sim.lean`) between the un-lowered TypeScript AST (`fAST`) and the generated Velvet method (`f`):

```lean
def Sim (R_in : τ₁ → σ₁ → Prop) (R_out : τ₂ → σ₂ → Prop)
    (Succ : τ₁ → τ₂ → Prop) (Fail : τ₁ → Prop)
    (target : σ₁ → Option σ₂) : Prop :=
  ∀ t s, R_in t s →
    (∀ t', Succ t t' → ∃ s', target s = some s' ∧ R_out t' s') ∧
    (Fail t → target s = none)
```

For any related input state `(t, s)`, the certificate `f_sim` proves two things:
1. **Return agreement:** Every normal execution of `fAST` returning `t'` is matched by Velvet's `f s` returning `some s'` with `R_out t' s'`.
2. **Crash preservation:** If `fAST` crashes (out-of-bounds array access, division by zero, type error, missing return), Velvet's `f s` *must* return `none`.

### Why Those Two Clauses Are Enough (`Sim.sound_of_triple`)
Velvet's `prove_correct` proves `f.spec : Triple (f s) pre post False`, meaning whenever `pre` holds, `f s` never returns `none` and every `some s'` satisfies `post s'`. Combining `f_sim` and `f.spec` takes five lines (`Sim.sound_of_triple`):
- **TS cannot crash:** If `fAST` crashed, clause (2) would force `f s = none`, contradicting `f.spec`.
- **Every TS return satisfies `post`:** If `fAST` returns `t'`, clause (1) gives `f s = some s'` with `R_out t' s'`, and `f.spec` gives `post s'`.

```math
\underbrace{\mathtt{fAST}\text{ runs}}_{\text{TSCore}}
\;\xrightarrow{\;\mathtt{f\_sim}\;}\;
\underbrace{\text{Velvet's }\mathtt{f}\text{ runs}}_{\text{eliminated from final theorem}}
\;\xrightarrow{\;\mathtt{f.spec}\;}\;
\underbrace{\text{spec holds}}_{\text{postcondition}}
```

### The Foundational Bonus of Velvet 2 in Lean 4
In the original Boogie/Viper paper, the IVL verifier and SMT solver (Z3) remain at the bottom of the TCB. Because **Velvet 2 is foundational inside Lean 4** (`velvet_vcgen` constructs Lean kernel proof terms rather than adding axioms), composing `f_sim` with `f.spec` inside Lean removes **both `lsc`'s body lowering and `velvet_vcgen`** from the TCB:

- **Not trusted:** `lsc`'s imperative body lowering (type narrowing, `for..of` lowering, `continue`-inversion, `Nullish` encoding, `Pure.*` mirrors, Velvet method body emission), Velvet's VC generator, or the generated `.def.lean` method body.
- **Trusted (4 small, auditable components):**
  1. **Lean 4's kernel** — audited via `#print axioms` (`[propext, Classical.choice, Quot.sound]` only; zero `sorryAx`, zero custom axioms).
  2. **The 1-to-1 AST parse (`fAST`)** — direct syntax tree of the `.ts` function via `ts.createSourceFile` with no lowering passes.
  3. **`TSCore` operational semantics** (`616` LoC in `TSCore.lean`) — audited directly and differentially fuzzed against Node.js.
  4. **The contract statement (`f_ts_sound`)** — whose `requires`/`ensures` propositions are stated directly over `TSCore` (without mentioning Velvet's `f`), though currently copied from `lsc`'s `.def.lean` contract clauses; weakening a generated postcondition to `True` in `.def.lean` is not caught by body simulation alone.

As a concrete example, `swap_ts_sound` states in plain English: *for any array `arr` in heap slot `0` and indices `i, j < arr.size`, running `swapAST` never crashes, and whenever it returns `(v, h')`, `v` points to slot `0` (mutated in place) and the array `res` now at `h'[0]` satisfies `res.size = arr.size`, `res[i]! = arr[j]!`, and `res[j]! = arr[i]!`.*

---

## 2. Real Bug Discovered & Fixed in LemmaScript (`countKeep` in `forContinue.ts`)

Stress-testing LemmaScript's loop-lowering passes surfaced a **real soundness bug in `lsc`'s Lean backend** on the existing checked-in example `LemmaScript/examples/forContinue.ts` (`countKeep`).

### The Bug
In `forContinue.ts`:
```ts
export function countKeep(items: Item[]): number {
  //@ ensures 0 <= \result && \result <= items.length
  let count = 0;
  for (let i = 0; i < items.length; i = i + 1) {
    switch (items[i]!.kind) {
      case "skip": continue;
      case "stop": return count;
      case "keep": break;
    }
    count = count + 1;
  }
  return count;
}
```
Because Velvet rejects `return` inside loops, `eliminateReturnInLoops` in `LemmaScript/tools/src/transform.ts` rewrote early loop returns by seeding a mutable `_loopRet` variable with the trailing fallthrough expression **before** the loop and returning `_loopRet` unconditionally afterward:
```lean
let mut count : Int := 0
let mut i : Nat := 0
let mut _loopRet : Int := count      -- evaluated BEFORE the loop (= 0)!
while i < items.size ... do
  if (items[i]!).kind = Kind.skip then
    i := i + 1
    continue
  else if (items[i]!).kind = Kind.stop then
    _loopRet := count
    break
  count := count + 1
  i := i + 1
return _loopRet                      -- never updated on normal loop exit!
```

On `[{ kind: "keep" }, { kind: "keep" }]`:
- **Node.js (`forContinue.ts`):** returns **`2`**.
- **Lean 4 `#eval` on pre-fix `forContinue.def.lean`:** returns **`some 0`**.
- **Velvet `prove_correct countKeep`:** **PASSED** — and even certifies the **false** postcondition `∀ k < items.size, items[k]!.kind = Kind.keep → res = 0`!

Inspecting `eliminateReturnInLoops` also revealed a second bug in the same 10 lines: when statements followed the loop (not a bare `return`), `lsc` still emitted an unconditional `return _loopRet` immediately after the loop, swallowing the rest of the function.

### Formal Refutation & Verified Fix
In `Generated/CountKeepValid.lean`:
1. **`countKeep_preFix_not_sim`** formally proves in Lean 4 that the pre-fix `forContinue.def.lean` lowering **cannot satisfy `tsFuncSim`**, even though `prove_correct countKeep_preFix` succeeds in Velvet on the false `all-keep → res = 0` spec.
2. We fixed `eliminateReturnInLoops` in `LemmaScript/tools/src/transform.ts` to hoist a `freshName`-allocated `Option T` variable `_loopRet : Option T := none` (avoiding both user-variable capture and `Inhabited T` defaults), guard injected postcondition invariants with `∀ (_h : (_loopRet.isSome) = true), P[((_loopRet).get (by grind)) / \result]`, set `_loopRet := some e; break` at each in-loop `return`, and match on `_loopRet` after the loop (`if h__loopRet : (_loopRet).isSome = true then ... else <rest>`).
3. **`countKeep_sim` + `countKeep_ts_sound`** formally certify the fixed lowering against `TSCore`, and `#eval` in Lean 4 now agrees with Node.js (`some 2` on `[keep, keep]`, `some 1` on `[keep, stop, keep]`).

---

## 3. Stress-Test Coverage Across LemmaScript's Semantic Frontiers

Beyond the 6 auto-generated core examples (`clamp`, `arraySum`, `linearSearch`, `maxElement`, `isSorted`, `binarySearch`), we validated LemmaScript's hardest semantic-gap lowerings:

| Frontier | LemmaScript Source | Validated Functions | Semantic Gap Bridged |
|---|---|---|---|
| **Auto-generated core (6)** | `clamp.ts`, `arraySum.ts`, `linearSearch.ts`, `maxElement.ts`, `isSorted.ts`, `binarySearch.ts` | 6 functions | Conditionals, `while` + `break`, `Math.floor(a / b)` (`Int.fdiv`), `Nat`/`Int` coercions, sortedness specs — generated automatically by `tools/gen-valid.mjs`. |
| **`for..of` → range `forIn`** | `arrayContains.ts` | `arrayContains` | JS `for (const x of arr)` with `break` ↔ Velvet `for _x_idx in [:_rangeStop0]` (`Loop.Gadget.forInPureWithInvAndDone`). |
| **C-style `for` + `continue` + `%`** | `forContinue.ts` | `countOdds` | Un-lowered `for (let i = 0; i < xs.length; i = i + 1)` with `if (xs[i]! % 2 === 0) continue;` ↔ Velvet `while` with `continue`-inversion, duplicated `i := i + 1`, and `Int.tmod`. |
| **Early `return` in loops** | `forContinue.ts` | `countKeep` (+ pre-fix refutation) | `for` + `switch` + `continue` + early `return` ↔ `_loopRet : Option Int` + guarded post-loop fallthrough (BUG-01, PR #411 merged). |
| **Empty `switch` arms** | `switchEmptyArm` (BUG-02) | `switchEmptyArm` (+ pre-fix refutation) | Empty `case "a": break;` before non-empty `default:` preserved as `if ... then pure () else ...` instead of dropped (PR #412 merged). |
| **Signed `Math.floor(a / b)`** | `floorDiv` (BUG-03) | `floorDiv` (+ pre-fix refutation) | Negative-divisor `Math.floor(a / b)` ↔ `Int.fdiv` instead of Lean's Euclidean `/` (`Int.ediv`, PR #413 merged). |
| **Guarded `break` in `switch`** | `switchGuardedBreak` (BUG-04, Dafny + Lean) | `switchGuardedBreak` (+ pre-fix refutation) | Guarded `if (flag) break;` inside `switch` inside `while` rewritten so `break` exits only the `switch`, not the enclosing loop (PR #414 merged). |
| **3-valued `Nullish`, narrowing, `Pure.*`** | `nullish.ts` | `classifyNullish`, `defaultNullish`, `incrementNullish` | `null ≠ undefined`, short-circuiting `??` (`0 ?? fb === 0`), imperative early `return` validated against `Pure.*` mirrors, dependent `if _h3 : !value.isNull && !value.isUndefined` + `Nullish.get (by grind)`. |
| **Narrowed-optional reassignment (PR #408)** | `optionReassign.ts` | `reassignInIf`, `reassignAfterEarlyReturn` (+ pre-fix refutation) | Post-PR-#408 `if` + `checkedUnwrap` validated; pre-PR-#408 stale `someMatch` binder formally refuted (`reassignInIf_prePR408_not_sim`) even though Velvet proves false `res = 1`. |
| **Mutable arrays & reference aliasing** | `swap.ts` | `swap` (+ live-alias refutation) | Heap-aliased `let result = arr; result[i] = result[j]; result[j] = tmp` validated against pure `Array.set!` (dead alias); live-alias read (`result[j] = arr[i]`) formally refuted (`liveAliasSwap_not_sim`) even though Velvet proves pure `swap`. |

---

## 4. Verification Results & Architecture

### End-to-End Pipeline (`node tools/validate.mjs`)
Running `node tools/validate.mjs` regenerates certificates, checks all proofs in Lean 4, and audits `#print axioms` on every theorem:

- **Lean 4 build:** **0 errors, 0 warnings, 0 `sorry`**, zero Mathlib dependency.
- **Certified functions:** **18/18 functions** certified (`*_ts_sound`) — **6 `live-gen`** regenerated from `$LEMMASCRIPT_DIR/examples/*.ts`, **9 `live-synced`** whose embedded Velvet definitions/types are verified verbatim against `$LEMMASCRIPT_DIR/examples/*.{def,types}.lean` (failing immediately on upstream drift), and **3 standalone `snapshot`** PR-regression modules (`switchEmptyArm`, `floorDiv`, `switchGuardedBreak`) — each depending solely on Lean's standard kernel axioms `[propext, Classical.choice, Quot.sound]`.
- **Formal soundness refutations:** **6/6 unsound lowerings formally proven impossible (`¬ tsFuncSim`)** — all six in cases where Velvet's `prove_correct` (and for BUG-04, also `dafny verify`) **passes**:
  1. `countKeep_preFix_not_sim` — real pre-fix `_loopRet` bug found in `forContinue.def.lean` (BUG-01, PR #411 merged),
  2. `switchEmptyArm_preFix_not_sim` — real pre-fix dropped empty `switch` arm in `matchToIfChains` (BUG-02, PR #412 merged),
  3. `floorDiv_preFix_not_sim` — real pre-fix `Math.floor(a / b)` lowering to Euclidean `Int.ediv` instead of `Int.fdiv` (BUG-03, PR #413 merged),
  4. `switchGuardedBreak_preFix_not_sim` — real pre-fix `extract.ts` bug where guarded `if (flag) break;` inside `switch` escaped to the enclosing `while` loop on both Dafny and Lean (BUG-04, PR #414),
  5. `reassignInIf_prePR408_not_sim` — real pre-PR-#408 stale `someMatch` binder regression,
  6. `liveAliasSwap_not_sim` — live-alias array mutation under pure value semantics.

### Grounding & Sensitivity Suites
- **Differential conformance (`node tools/diff-test.mjs`):** **`599/599` passed**, 0 failed comparing Node.js against Lean's `tsc-eval` across all 18 validated functions + `liveAliasSwap` (covering negative `%`, signed `Math.floor(a / b)` across all 4 sign quadrants, empty `switch` cases, guarded `switch` `break` in loops, `0 ?? fallback`, `null ≠ undefined`, `swap` with `i === j`, and mixed `keep`/`skip`/`stop` arrays for `countKeep`).
- **Mutation testing (`node tools/mutation-test.mjs`):** First confirms all **11/11 unmodified control modules** pass `isolateSimOnly` (`*_sim` with `prove_correct` stripped from Section 1), then confirms **`18/18` unsound translations are caught by genuine proof rejection** (**16/16** body-lowering mutations rejected strictly inside Section 3 `*_sim` + **2/2** contract-tampering mutations `ensures := True` and `requires := False` passing both Velvet `prove_correct` and `*_sim` yet rejected strictly inside Section 4 `*_ts_sound`, with `0` escaped and `0` invalid syntax/resource-limit/pre-sim/timeout failures). Three body mutations (`clamp → return lo`, `swap` live-alias, and `optionReassign` pre-PR-#408) also assert `checkVelvetStillPasses: true`. Conversely, a semantically equivalent mutant (`result < lo` → `result ≤ lo` in `clamp`) is rightly accepted, confirming `*_sim` checks behavioral equivalence rather than brittle syntax.

### Codebase Footprint
| Component | Files | LoC | Role |
|---|---|---|---|
| Target-side generic simulation core | `Sim.lean`, `Range.lean` | 437 | Generic 3-outcome `Sim`, `BSim`, `Sim.comp`, `Sim.whileLoopTotal`, `Sim.forInList`/`forInRange`, `Sim.sound_of_triple`. |
| TypeScript core operational semantics | `TSCore.lean`, `Nullish.lean` | 664 | Deep-embedded AST, reference heap (`State := Env × Heap`), 3-valued `Nullish`, `for..of`, C-style `for` + `continue`, `Int.tmod`/`Int.fdiv`. |
| Syntax-directed lowering rules & tactics | `SimRules.lean`, `Tactic.lean` | 2,171 | Compositional rules (`ts_arrSet_nat`, `ts_forOf_range`, `ts_forLoop_while_total`, `ts_dite_cont`, `ts_seq_ite_skip_func`) + `ts_eval`/`ts_rel`/`ts_leaf`. |
| Per-program certificates (15 modules, 18 fns) | `Generated/*Valid.lean` | 4,009 | 6 auto-generated + 9 stress-test/regression certificates & refutations. |

---

## 5. Honest Boundaries & Next Steps for LemmaScript

1. **Partial correctness + crash-freedom vs. TS termination:** Forward `Sim` proves *"TS never crashes, and every terminating run satisfies `post`."* Proving total termination of `TSCore` (`∃ vh, FuncRet fAST init vh`) requires an additional lockstep step-bound theorem in `Sim.whileLoopTotal` (straightforward for deterministic `TSCore` loops since Velvet already proves loop termination).
2. **`TSCore` modeling assumptions:** `TSCore` models JS `number` as mathematical `Int` (matching LemmaScript's integer subset, without IEEE-754 precision loss beyond $2^{53}$) and does not yet model strings, maps/sets, closures, exceptions, or records/tagged unions (in `CountKeepValid.lean`, `Kind` was encoded via integer tags). Expanding `TSCore` incrementally is straightforward and guarded by `diff-test.mjs`.
3. **Aliasing assumptions become explicit instead of silent:** Because LemmaScript's `alias-check-pass.ts` is intra-procedural, cross-function aliasing (e.g., a caller reading `a` after `swap(a, 0, 1)`, or passing `f(a, a)`) is outside `lsc`'s static checker. With a heap-aware `TSCore`, `swap_ts_sound` explicitly states that heap slot `0` was mutated in place, and multi-array functions require explicit disjointness hypotheses (`loc₁ ≠ loc₂`), preventing silent unsoundness under composition.
4. **Automating the remaining lowering patterns:** `tools/gen-valid.mjs` currently auto-generates 6 of the 15 modules (`clamp`, `arraySum`, `linearSearch`, `maxElement`, `isSorted`, `binarySearch`). Extending its generator to emit the `for..of`, `for`+`continue`, `Nullish`, `Option`, and `arrSet` proof templates — and parsing `//@ requires`/`//@ ensures` independently of `.def.lean` — would turn `node tools/validate.mjs` into an automated CI gate across LemmaScript's Lean example suite. See [BUG_HUNT.md](BUG_HUNT.md) for how to extend the suite and hunt for new soundness bugs.
