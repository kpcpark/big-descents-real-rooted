# Human Reviewer Audit Guide (`REVIEW_GUIDE.md`)

This guide explains **what a human mathematician or referee needs to check** to verify that our Lean 4.36.0 + Mathlib4 formalization faithfully resolves the open real-rootedness conjecture and establishes strict consecutive interlacing for big-descent polynomials of pattern-avoiding permutations from:

> Sergi Elizalde, Johnny Rivera Jr., and Yan Zhuang (`[ERZ26]`),
> *"Counting Pattern-Avoiding Permutations by Big Descents"*,
> *Annals of Combinatorics* (2026), DOI `10.1007/s00026-026-00805-1`,
> `arXiv:2408.15111v2` (`[math.CO]`, 30 Aug 2024, 36 pp.),
>
> and Per Alexandersson's open-problem catalog *"Real-rooted polynomials: open problems"* (`2026-12-04`, listing `{132}` open) and *"Interlacing polynomials"* (Wagner `[Wag92]` strict interlacing convention).

## 1. Two-Step Verification Architecture (1–2 Punch)

1. **Deterministic Machine Verification (Lean 4.36.0 + Mathlib4 Kernel + `.olean` Replay):**
   All `13` proof modules (`BigDescents/BigDescent{Combinatorics,Ferrari,Phase,Branches,Cauchy,Envelopes,Boxes,Bounds,231_321,Interlacing,FiniteCerts,Companions,TrivialB7}.lean`) and the master assembly (`BigDescents/Master.lean`, re-exported with `BigDescents/BigDescentStatement.lean` by the thin barrel `BigDescents.lean`) are checked by the Lean 4.36.0 kernel against pinned Mathlib4 (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, and `0` proof linter warnings. Furthermore:
   - `scripts/check_axioms.lean` enforces compile-time **definitional equality** between `BigDescents.bigDescentsMaster_proved` in `BigDescents/Master.lean` and the exact `Prop` specifications in `BigDescents/BigDescentStatement.lean`, and runs a dependency-free fail-closed `Lean.collectAxioms` check over all `89` principal theorems spanning all `14` proof modules against the strict allowlist `{propext, Classical.choice, Quot.sound}` (exiting non-zero on any disallowed axiom).
   - GitHub Actions CI (`.github/workflows/verify.yml`, `timeout-minutes: 90`) builds all `15` leaf modules strictly serially in topological order (1 process at a time, guarding against 16 GB runner OOM), runs `lake env lean scripts/check_axioms.lean`, and then runs the Lean `v4.36.0` toolchain-bundled `lake env leanchecker -v` binary sequentially across all `15` leaf project modules as a required step to independently replay every compiled `.olean` file through the kernel.

2. **Human-Auditable Specification (`BigDescents/BigDescentStatement.lean`, `288` lines, proof-free):**
   You do **not** need to read the `21,366` lines of downstream proof code to verify that the formal theorems match Elizalde–Rivera–Zhuang `[ERZ26]` and Wagner–Alexandersson `[Wag92]`. Every mathematical definition, permutation pattern, explicit companion formula, real-rootedness/interlacing predicate, and all `6` headline propositions are isolated in a single **proof-free** file:
   - [`BigDescents/BigDescentStatement.lean`](BigDescents/BigDescentStatement.lean) (`288` lines)
   - Imports **only** `5` standard Mathlib modules (`Mathlib.Algebra.Polynomial.Splits`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Mathlib.Data.Fin.Rev`, `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.GroupTheory.Perm.Fin`, lines `1–5`) — zero local proof imports.
   - Contains **zero** `theorem`, `lemma`, `example`, `by`, `sorry`, `admit`, `axiom`, or `native_decide` tokens (`0` kernel theorems, `37` declarations).

---

## 2. Primary Source ↔ `BigDescents/BigDescentStatement.lean` Line-by-Line Map

Theorem and section numbers match both the published *Annals of Combinatorics* (2026) article (`doi:10.1007/s00026-026-00805-1`) and `arXiv:2408.15111v2`.

| `[ERZ26]` / Wagner `[Wag92]` Item | `BigDescentStatement.lean` Lines | Lean Identifier(s) & Fidelity Notes |
| :--- | :---: | :--- |
| **Mathlib-only imports** | `L1–L5` | `Polynomial.Splits`, `Trigonometric.Basic`, `Data.Fin.Rev`, `Nat.Choose.Basic`, `GroupTheory.Perm.Fin` only |
| **§1 big descent count `bdes(π)`** | `L68–L71` | `bdes : Equiv.Perm (Fin n) → ℕ` (0-indexed: `(π k.succ).val + 1 < (π k.castSucc).val`) |
| **§1 pattern containment/avoidance & `B_n(t; Π)`** | `L76–L95` | `ContainsPat`, `AvoidsPat`, `AvoidsSet`, `avoidingPerms`, `bigDescentPoly` (`Polynomial ℝ`) |
| **§1 reverse-complement involution `rc(π)`** | `L98–L99` | `revComp := Fin.revPerm * π * Fin.revPerm` |
| **Table 1 length-3 patterns `𝔖_3`** | `L104–L119` | `pat123`, `pat132`, `pat213`, `pat231`, `pat312`, `pat321` (`Equiv.Perm (Fin 3)`) |
| **Degree function & companion formulas (Thms 2.13, 3.1)** | `L124–L142` | `deg132 n := (2*n - 2)/3`, `B123Formula` (Bala OEIS `A108838`), `B213_231Formula` (`∑ C(n, 2k+1) t^k`) |
| **Real-rootedness, simple negative roots, strict interlacing** | `L148–L173` | `IsRealRooted` (`P ≠ 0 ∧ P.Splits`, Mathlib 4.36 parameterless `Splits`), `HasSimpleNegativeRoots`, `StrictInterlaces` (Wagner `[Wag92]` convention) |
| **Headline Prop 0 (`[ERZ26]` §1 `rc`-invariance)** | `L180–L185` | `RevCompInvarianceStatement`: `bdes`, `AvoidsSet`, and `bigDescentPoly` invariance across `rc`-orbits |
| **Headline Prop 1A (Novel — `{132}` & `{213}` roots)** | `L191–L197` | `MainTheorem1AStatement`: `∀ n ≥ 0`, `HasSimpleNegativeRoots` & `IsRealRooted`; `∀ n ≥ 1`, `natDegree = deg132 n`, `eval 0 = n` |
| **Headline Prop 1B (Novel — `{132}` & `{213}` interlacing)** | `L202–L204` | `MainTheorem1BStatement`: `∀ n ≥ 2`, `StrictInterlaces B_n B_{n+1}` for `{pat132}` and `{pat213}` |
| **Headline Prop 2 (Novel — `{231, 321}` & `{312, 321}`)** | `L210–L220` | `MainTheorem2Statement`: `∀ n ≥ 0`, `HasSimpleNegativeRoots` & `IsRealRooted`, `natDegree = n / 3`, all roots `< -5/27`; `∀ n ≥ 3`, `StrictInterlaces` |
| **Headline Prop 3 (Companions & excluded `B_7`)** | `L238–L265` | `MainTheorem3Statement`: (i) direct `{213, 231}`/`{132, 312}` formula, exact `-tan²(jπ/n)` roots & interlacing; (ii) `B123Formula` Favard/Jacobi; (iii) all 4 trivial 2-pattern classes (`B_4 = (X+1)²`, Erdős–Szekeres `B_n = 0` for `n ≥ 5`); (iv) direct `Equiv.Perm (Fin 7)` `¬ IsRealRooted B_7` (`{123, 132}`/`{123, 213}`) |
| **Headline Prop 4 (Non-vacuity & Table 1 checks)** | `L270–L277` | `NonVacuityStatement`: `HasSimpleNegativeRoots → IsRealRooted`, `B_{0..3}(132)`, `B_3(231,321)`, `B_3(213,231)` |
| **Master Bundled Review Target** | `L280–L286` | `BigDescentsMasterStatement` — proved verbatim by `BigDescents.bigDescentsMaster_proved` and locked in `scripts/check_axioms.lean` |

---

## 3. Trust Base, Prior-Art Attribution & Published External Bridges

### 3.1 Formal Trust Base
1. **Lean 4.36.0 kernel** (`lean-toolchain`: `leanprover/lean4:v4.36.0`).
2. **Pinned Mathlib4 `v4.36.0`** (`lake-manifest.json`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, fetched via prebuilt cache `lake exe cache get`).
3. **Standard axioms only:** `{propext, Classical.choice, Quot.sound}` — verified fail-closed across `89` principal theorems by `scripts/check_axioms.lean` and replayed independently across all `15` leaf modules by `lake env leanchecker -v`.
4. **Zero `native_decide`:** All `2,223` finite alternating brackets (`n = 3..59`) are verified by a single pure-`Nat` kernel `rfl` (`cert_all_3_59`), and all `13` compact-core Ferrari boxes (`S = 4096`) are verified by pure-`Int` kernel `decide` (`cert_M2..cert_Rb`).

### 3.2 Direct `Equiv.Perm (Fin n)` Formalization vs. Prior Art & Published Bridges
- **Proved directly from `Equiv.Perm (Fin n)` with ZERO external bridge inside `BigDescents`:**
  - `RevCompInvarianceStatement` (`[ERZ26]` §1),
  - **Main Theorems 1A & 1B (Novel):** single-pattern class `[{132}] = {132, 213}` (simple negative roots, exact degree, `B_n(0) = n`, and strict consecutive interlacing for all `n ≥ 2`),
  - **Main Theorem 2 (Novel):** 2-pattern class `[{231, 321}] = {{231, 321}, {312, 321}}` (simple negative roots `< -5/27`, exact degree `⌊n/3⌋`, and strict consecutive interlacing for all `n ≥ 3`),
  - **Main Theorem 3 (i), (iii), (iv):** `{213, 231}` / `{132, 312}` (exact `-tan²(jπ/n)` roots & interlacing), all four trivial 2-pattern classes (including Erdős–Szekeres `B_n(t; 123, 321) = 0` for `n ≥ 5`), and the excluded non-real-rooted witness `B_7(t; 123, 132)` / `{123, 213}`.
- **Prior Art (explicitly attributed, NOT claimed as novel and NOT re-formalized here):**
  - Single-pattern class `[{231}] = {231, 312}`: real-rootedness proved by Elizalde–Rivera–Zhuang (`[ERZ26]`, Theorem 4.5).
  - Single-pattern class `[{321}] = {321}`: real-rootedness proved in Lean by Per Alexandersson (Oct 2026, `PerAlexandersson/RealRooted/theorems/big-descents-321/`).
- **Published Combinatorial Bridges (NOT re-formalized on `Equiv.Perm (Fin n)` here; combined with prior art and `BigDescentsMasterStatement` they close every `|Π| ∈ {1, 2}` class of `[ERZ26]` Conjecture 4.4):**
  - `[ERZ26]` Theorem 2.13 (identifying `bigDescentPoly n {pat123} = B123Formula n`, attributing Bala OEIS `A108838`; we formalize `HasSimpleNegativeRoots` and `StrictInterlaces` for `B123Formula n` in `BigDescentCompanions.lean`),
  - `[ERZ26]` Theorem 3.3 (`bdes`-Wilf equivalence of `{213, 312}` and `{132, 231}` to `{213, 231}`),
  - `[ERZ26]` Theorem 3.8 (`bdes`-Wilf equivalence of excluded `{132, 213}` to `{123, 132}`).

### 3.3 Explicitly Preserved Open Boundaries
1. **`[ERZ26]` Conjecture 4.6 (log-concavity of `{123, 132}` for all `n ≥ 0`):** Because `B_7(t; 123, 132)` is not real-rooted, Newton's inequalities do not apply and log-concavity remains open.
2. **`[ERZ26]` Problem 4.2 (`|Π| ≥ 3`) and Problem 4.3 (`r`-descents for `r ≥ 2`):** Remain open.
3. **Purely combinatorial proof of `{132}` strict consecutive interlacing:** A non-analytic combinatorial interlacing-family proof without contour integration remains open.
4. **Direct `Equiv.Perm (Fin n)` bijections for `[ERZ26]` Theorems 2.13, 3.3, and 3.8:** Left as companion formalization tasks (all novel classes are already proved directly on `Equiv.Perm (Fin n)`).

---

## 4. Local Reproduction Checklist

> **16 GB RAM note:** Build the `15` modules **serially** in topological order (one module per `lake build` invocation) so peak memory remains bounded on 16 GB machines.

```bash
# 1. Fetch prebuilt Mathlib4 cache
lake exe cache get

# 2. Build all 15 BigDescents modules strictly serially in topological order
for mod in \
  BigDescents.BigDescentStatement \
  BigDescents.BigDescentCombinatorics \
  BigDescents.BigDescentFerrari \
  BigDescents.BigDescentPhase \
  BigDescents.BigDescentBranches \
  BigDescents.BigDescentCauchy \
  BigDescents.BigDescentEnvelopes \
  BigDescents.BigDescentBoxes \
  BigDescents.BigDescentBounds \
  BigDescents.BigDescent231_321 \
  BigDescents.BigDescentInterlacing \
  BigDescents.BigDescentFiniteCerts \
  BigDescents.BigDescentCompanions \
  BigDescents.BigDescentTrivialB7 \
  BigDescents.Master; do
  lake build "$mod"
done
lake build

# 3. Run fail-closed axiom allowlist + BigDescentStatement.lean definitional-equality audit
lake env lean scripts/check_axioms.lean

# 4. Independently replay all 15 compiled project .olean modules through the kernel
for mod in \
  BigDescents.BigDescentStatement \
  BigDescents.BigDescentCombinatorics \
  BigDescents.BigDescentFerrari \
  BigDescents.BigDescentPhase \
  BigDescents.BigDescentBranches \
  BigDescents.BigDescentCauchy \
  BigDescents.BigDescentEnvelopes \
  BigDescents.BigDescentBoxes \
  BigDescents.BigDescentBounds \
  BigDescents.BigDescent231_321 \
  BigDescents.BigDescentInterlacing \
  BigDescents.BigDescentFiniteCerts \
  BigDescents.BigDescentCompanions \
  BigDescents.BigDescentTrivialB7 \
  BigDescents.Master; do
  lake env leanchecker -v "$mod"
done

# 5. Run pure-stdlib exact Python verification suite (zero external runtime deps)
python verify/run_verify.py
pytest verify/test_repro.py -v
```
