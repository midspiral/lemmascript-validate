# Hunting Soundness Bugs in LemmaScript with `lemmascript-validate`

This guide explains how to use `lemmascript-validate` to systematically discover, formally refute, and fix soundness bugs in [LemmaScript](https://github.com/midspiral/LemmaScript) (`lsc`) across **both its Lean 4 (Velvet 2) and Dafny backends**.

Using this workflow, we found and upstreamed five real compiler bugs ([LOG.md](LOG.md)):
- **BUG-01** ([PR #411](https://github.com/midspiral/LemmaScript/pull/411), merged): stale pre-loop snapshot in `eliminateReturnInLoops` (`countKeep([keep, keep])` returned `0` in Lean vs `2` in JS).
- **BUG-02** ([PR #412](https://github.com/midspiral/LemmaScript/pull/412), merged): dropped empty `switch` `case` arms before non-empty `default:` / exhaustive final arms in `matchToIfChains`.
- **BUG-03** ([PR #413](https://github.com/midspiral/LemmaScript/pull/413), merged): `Math.floor(a / b)` lowered to Lean's Euclidean `/` (`Int.ediv`) instead of `Int.fdiv` (`7 / -2` gave `-3` vs JS `-4`).
- **BUG-04** ([PR #414](https://github.com/midspiral/LemmaScript/pull/414)): guarded `if (flag) break;` inside `switch` escaped into the enclosing `while` loop on **both Dafny and Lean** (`dafny verify` proved `res == 0` while JS returned `2`).
- **BUG-05** ([PR #416](https://github.com/midspiral/LemmaScript/pull/416)): `matchToIfChains` guessed the union declaration from the first constructor name, emitting ill-typed Lean across unions sharing variant names (including `type Mode = "some" | "none"` hijacking `Option` matches).

---

## 1. The 4-Step Bug-Hunting Loop

Translation validation turns bug hunting from ad-hoc guessing into a structured proof search. Every bug above followed the same four steps:

### Step 1 — Pick a high-risk semantic-gap frontier
Focus on places where TypeScript/JavaScript semantics and the target verifier's semantics do **not** align 1-to-1, so `lsc` must synthesize control flow, state, or helper encodings:
- **Extraction & desugaring (`LemmaScript/tools/src/extract.ts`):** `switch` fallthrough & `break` stripping, `for`/`for..of` desugaring, destructuring, compound assignments, short-circuiting.
- **Narrowing & write-backs (`narrow.ts`, `place-lowering.ts`):** reassignment inside narrowed branches, aliased optional/union fields, closures capturing narrowed binders.
- **Control-flow & operator lowering (`transform.ts`, `peephole.ts`):** `eliminateReturnInLoops`, `matchToIfChains`, `eliminateTopLevelContinue`, `insertIncrementBeforeContinue`, integer/real/signed division & remainder (`%`, `Math.floor`, `Math.trunc`, `Math.round`, `Math.ceil`), bitwise operators, array/string index normalization.
- **Backend emitters (`lean-emit.ts`, `dafny-emit.ts`):** name capture on generated temps or proof hypothesis binders (`_hN`, `h_*`), precedence/parenthesization around `if`/`let`/`match`, empty blocks (`pure ()`), preamble axioms and preconditions.

### Step 2 — Attempt a forward-simulation proof (`f_sim`)
Write a small TypeScript function exercising the target feature, lower it with `lsc`, and try to prove `tsFuncSim` between the un-lowered `TSCore` AST (`fAST`) and the generated Velvet method (`f`) — or compare the generated Dafny against Node.js.

Whenever a simulation proof gets stuck at a specific branch or arithmetic obligation:
1. Check whether `TSCore` needs a missing rule/lemma, **or**
2. Check whether the lowered Lean/Dafny genuinely behaves differently from JavaScript!

If `lsc` dropped a guard, captured a variable, used the wrong division operator, or misdirected a `break`, **the `Sim` proof cannot close** — and the stuck subgoal hands you the exact counterexample input.

### Step 3 — Turn the counterexample into a false-postcondition repro + `¬Sim` theorem
A bug is highest-severity when the backend verifier **passes on a false postcondition**:
1. Write a minimal contract that is **false in JavaScript** (confirm with `node -e`) yet **verified** by Velvet (`prove_correct ... by velvet_vcgen with finish`) or Dafny (`dafny verify`).
2. Add a formal Lean 4 refutation theorem `f_preFix_not_sim : ¬ (∀ ..., tsFuncSim ... fAST f_preFix)` (see [`Generated/CountKeepValid.lean`](Generated/CountKeepValid.lean), [`Generated/SwitchEmptyArmValid.lean`](Generated/SwitchEmptyArmValid.lean), [`Generated/FloorDivValid.lean`](Generated/FloorDivValid.lean), and [`Generated/SwitchGuardedBreakValid.lean`](Generated/SwitchGuardedBreakValid.lean)).
3. The proof structure is short (~15 lines):
   - Exhibit the concrete counterexample state `st₀` and prove `FuncRet fAST st₀ (jsVal, heap)` by `rfl`.
   - Apply the assumed `Sim` to get `f_preFix ... = some res` with `jsVal = res`.
   - Apply `triple_option_some (f_preFix.spec ...)` to extract Velvet's false postcondition (`res = wrongVal`).
   - Derive a contradiction (`cases hveq`).

Because `f_preFix_not_sim` is checked by Lean's kernel, it is a machine-checked proof that **no** simulation can exist for the buggy lowering.

### Step 4 — Fix upstream, certify `f_sim`, and add regression tests
1. Implement the fix on a focused branch from `LemmaScript`'s `main`, with targeted unit tests under `LemmaScript/tools/tests/`.
2. Check **both backends** (Dafny and Lean): verify whether the bug also affects Dafny (as BUG-04 did!) or is backend-specific.
3. Prove `f_sim` and `f_ts_sound` for the fixed lowering in `Generated/<Bug>Valid.lean`, and wire it into the validator suite.

---

## 2. Adding a New Bug Certificate to `lemmascript-validate`

To add a new module `Generated/<Name>Valid.lean` with both a `*_preFix_not_sim` refutation and a certified `*_ts_sound` theorem:

1. **Create `Generated/<Name>Valid.lean`** following [`Generated/FloorDivValid.lean`](Generated/FloorDivValid.lean) (straight-line) or [`Generated/SwitchGuardedBreakValid.lean`](Generated/SwitchGuardedBreakValid.lean) (loop) with five sections:
   1. Verbatim fixed Velvet `method` + `prove_correct`.
   2. Deep-embedded `TSCore` AST (`<fn>AST`).
   3. Forward-simulation certificate (`<fn>_sim`).
   4. End-to-end soundness theorem (`<fn>_ts_sound` via `Sim.sound_of_triple`).
   5. Pre-fix Velvet `method` + `prove_correct` on the false postcondition + formal refutation (`<fn>_preFix_not_sim`).
2. **Register the module** in five places:
   - [`tools/gen-valid.mjs`](tools/gen-valid.mjs): add `"<Name>Valid"` to the `extra` list so `Generated.lean` imports it.
   - [`tools/validate.mjs`](tools/validate.mjs): add entries to `certifiedTheorems` and `negativeTheorems` (so `#print axioms` audits both).
   - [`Main.lean`](Main.lean): add a CLI arm in `tsc-eval` for `<fn>AST`.
   - [`tools/diff-test.mjs`](tools/diff-test.mjs): add Node.js vs `tsc-eval` test cases covering the bug inputs.
   - [`LOG.md`](LOG.md): log the bug, counterexample, refutation theorem, and upstream PR link.
3. **Run the full check:**
   ```bash
   node tools/validate.mjs
   node tools/diff-test.mjs
   node tools/mutation-test.mjs
   ```
   Confirm 0 warnings, 0 `sorry`, only standard kernel axioms `[propext, Classical.choice, Quot.sound]`, and 100% differential + mutation pass rates.

---

## 3. Upstream PR Review Checklist (Lessons Learned from #411–#416)

Every review cycle on `#411`–`#416` caught subtle compiler edge cases worth checking proactively before opening a PR on `LemmaScript`:

- **Name capture on generated value variables *and* proof binders:** Pass every minted identifier through `freshName(...)` (`tools/src/names.ts`) — not just `let mut` temps (`_loopRet`, `_switchBroken`), but also Lean proof hypothesis binders (`h_*`, `_hN` in `lean-emit.ts`). Always add a collision test where a user parameter has the exact minted name.
- **Avoid `Inhabited T` / `(default : T)` on generic types:** Prefer `Option T := none` over a boolean flag + `default : T` so generic functions don't require `Inhabited T` when all source paths return an existing `T`.
- **Don't dispatch intrinsics by bare function name in emitters:** Matching `e.fn === "JSFloorDiv"` in `lean-emit.ts` hijacks any user-defined function named `JSFloorDiv`. Emit qualified Lean names (e.g., `Int.fdiv`) directly from `transform.ts`, or tag IR nodes explicitly (like `unionType?: string` on statement `match`).
- **Parenthesize compound expressions in Lean function applications:** In Lean 4, `f if c then a else b` is a syntax error; wrap `if`, `let`, `match`, `binop`, `unop`, `app`, `methodCall`, and negative literals in parentheses.
- **Guard against exponential AST blowup in control-flow rewrites:** When eliminating `break`/`continue` by pushing continuations into `if` branches, check whether *both* branches can fall through to a non-empty tail; if so, switch to a fresh boolean exit flag so $N$ sequential guards stay $O(N)$ instead of $O(2^N)$.
- **Check Dafny identifier escaping & negative test discrimination:** Dafny rejects leading underscores (`_foo` is escaped to `i_foo` by `dafny-emit.ts`), and negative regression tests should be verified to **pass** on the buggy base and **fail** on the fix.

---

## 4. Open Frontiers Worth Auditing Next

These areas of `LemmaScript` have not yet been formally validated and are prime candidates for future bug hunts:

1. **Dafny bitwise shifts & masks (`tools/src/dafny-emit.ts:629-656`):** `x << n` lowers to `x * 2^n` and `x >> n` to `x / 2^n` without JavaScript's 32-bit signed wrapping or shift-count masking (`& 31`), so e.g. `1 << 31` is `-2147483648` in JS vs `2147483648` in Dafny, and `1 << 32` is `1` in JS vs `4294967296` in Dafny.
2. **Lean `.toNat` clamping on signed array indices (`tools/src/transform.ts:1257, 1419-1424`):** Negative `Int` indices passed to `arr[idx]`, `arr.with(idx, v)`, `arr.includes(x, from)`, or `arr.indexOf(x, from)` clamp via `Int.toNat` to `0` on Lean (whereas JS counts from `arr.length + idx` for `with`/`includes`/`indexOf`, or returns `undefined` for `arr[-1]`).
3. **`for..of` with surviving `continue` on Lean (`tools/src/transform.ts:2468`):** `insertIncrementBeforeContinue` injects `_x_idx := _x_idx + 1; continue`, which mutates a `while` counter in Dafny but targets an immutable `let _x_idx` binder inside Lean's `for _x_idx in [:_rangeStop0]`.
4. **Cross-function & multi-parameter array aliasing:** `alias-check-pass.ts` is intra-procedural; functions mutating two array parameters (`f(a, b)` called as `f(xs, xs)`) or returning an aliased slice/reference are outside its check and can diverge from pure value-type lowering (as demonstrated by `liveAliasSwap_not_sim` in [`Generated/SwapValid.lean`](Generated/SwapValid.lean)).
5. **String, `Map`, and `Set` operations:** Expanding `TSCore` with strings and collections would allow `Sim`-based validation of `StringIndexOf`, `SafeSlice`, `Map.delete` comprehension binders, and `Set.filter` across both backends.
