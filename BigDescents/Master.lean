import BigDescents.BigDescentInterlacing
import BigDescents.BigDescentFiniteCerts
import BigDescents.BigDescentTrivialB7

/-!
# Master Theorem Assembly (`BigDescents/Master.lean`)

Master assembly proving all headline propositions specified in
`BigDescents/BigDescentStatement.lean` for Elizalde–Rivera–Zhuang `[ERZ26]` (*Annals of Combinatorics* 2026,
`doi:10.1007/s00026-026-00805-1`, `arXiv:2408.15111v2`) **Conjecture 4.4** and strict consecutive
interlacing:

1. `revCompInvariance_master : RevCompInvarianceStatement` (`[ERZ26]` §1 `rc`-invariance, direct on `Equiv.Perm`);
2. `mainTheorem1A_proved : MainTheorem1AStatement` (novel direct `Equiv.Perm` resolution of the sole
   open single-pattern class `Π = {132}` & `{213}`: `HasSimpleNegativeRoots`, `IsRealRooted`, exact
   degree `⌊(2n - 2)/3⌋`, and `B_n(0; 132) = n` for all `n ≥ 0`/`n ≥ 1`);
3. `mainTheorem1B_proved : MainTheorem1BStatement` (novel direct `Equiv.Perm` strict consecutive
   interlacing `B_n(t; 132) ≺_strict B_{n+1}(t; 132)` and `{213}` for all `n ≥ 2`);
4. `mainTheorem2_master : MainTheorem2Statement` (novel direct `Equiv.Perm` resolution of
   `Π = {231, 321}` & `{312, 321}`: `HasSimpleNegativeRoots`, `IsRealRooted`, exact degree `⌊n/3⌋`,
   all roots `< -5/27`, and strict consecutive interlacing for all `n ≥ 3`);
5. `mainTheorem3_master : MainTheorem3Statement` (companion classes & excluded witness: direct
   `Equiv.Perm` `{213, 231}`/`{132, 312}` with exact `-tan²(jπ/n)` roots & interlacing, formula-level
   `{123}` Jacobi `B123Formula` roots & interlacing, direct `Equiv.Perm` proofs for all 4 trivial
   2-pattern classes incl. `{123, 321}` Erdős–Szekeres, and direct `Equiv.Perm (Fin 7)`
   non-real-rooted witness for `{123, 132}`/`{123, 213}`);
6. `nonVacuity_proved : NonVacuityStatement` (`HasSimpleNegativeRoots → IsRealRooted` and small-`n`
   direct `Equiv.Perm` evaluations).

### Prior-Art Attribution & External-Bridge Scope
- **Prior art (NOT claimed as novel, NOT re-formalized here):** `[{231}] = {231, 312}` (`[ERZ26]`
  Theorem 4.5) and `[{321}] = {321}` (Per Alexandersson, Oct 2026 Lean proof).
- **Published combinatorial bridges (NOT formalized on `Equiv.Perm (Fin n)` here):** `[ERZ26]`
  Theorem 2.13 (`bigDescentPoly n {pat123} = B123Formula n`), Theorem 3.3 (`bdes`-Wilf equivalence
  of `{213, 312}` & `{132, 231}` to `{213, 231}`), and Theorem 3.8 (excluded `{132, 213}` to
  `{123, 132}`). Combined with these published results, `bigDescentsMaster_proved` mathematically
  closes every class of `[ERZ26]` Conjecture 4.4.

Bundled verbatim as `bigDescentsMaster_proved : BigDescentsMasterStatement` with 0 `sorry`,
0 custom axioms, and 0 `native_decide`.
-/

namespace BigDescents

open Polynomial

/-- **Reverse-Complement `bdes`-Invariance (`RevCompInvarianceStatement`) proved verbatim.** -/
theorem revCompInvariance_master : RevCompInvarianceStatement :=
  revCompInvariance_proved

/-- **Headline Proposition 1A (`MainTheorem1AStatement`, novel) proved verbatim:**
    Combines `n ≤ 59` pure-`Nat` alternating-bracket certificates (`BigDescentFiniteCerts`)
    with `n ≥ 60` Ferrari–Cauchy–envelope asymptotics (`BigDescentBounds`). -/
theorem mainTheorem1A_proved : MainTheorem1AStatement := by
  have h132_simple : ∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat132}) := fun n => by
    change HasSimpleNegativeRoots (B132 n)
    by_cases hle : n ≤ 59
    · exact B132_hasSimpleNegativeRoots_of_le_59 n hle
    · exact B132_hasSimpleNegativeRoots_of_ge_60 (by omega)
  refine ⟨h132_simple,
    fun n => hasSimpleNegativeRoots_implies_isRealRooted _ (h132_simple n),
    fun n => by rw [bigDescentPoly_pat213_eq]; exact h132_simple n,
    fun n => by rw [bigDescentPoly_pat213_eq]; exact hasSimpleNegativeRoots_implies_isRealRooted _ (h132_simple n),
    fun n hn => B132_natDegree n hn,
    fun n hn => B132_eval_zero n hn⟩

/-- **Headline Proposition 1B (`MainTheorem1BStatement`, novel) proved verbatim:**
    Strict consecutive interlacing `B_n(t; 132) ≺_strict B_{n+1}(t; 132)` and `{213}` for all `n ≥ 2`. -/
theorem mainTheorem1B_proved : MainTheorem1BStatement := by
  have h132_inter : ∀ n : ℕ, 2 ≤ n →
      StrictInterlaces (bigDescentPoly n {pat132}) (bigDescentPoly (n + 1) {pat132}) := fun n hn => by
    change StrictInterlaces (B132 n) (B132 (n + 1))
    by_cases hle : n ≤ 59
    · exact B132_strictInterlaces_of_le_59 n hn hle
    · exact B132_strictInterlaces_of_ge_60 (by omega)
  exact ⟨h132_inter, fun n hn => by
    rw [bigDescentPoly_pat213_eq, bigDescentPoly_pat213_eq]
    exact h132_inter n hn⟩

/-- **Headline Proposition 2 (`MainTheorem2Statement`, novel) proved verbatim.** -/
theorem mainTheorem2_master : MainTheorem2Statement :=
  mainTheorem2_proved

/-- **Headline Proposition 3 (`MainTheorem3Statement`) proved verbatim.** -/
theorem mainTheorem3_master : MainTheorem3Statement :=
  mainTheorem3_proved

/-- **Non-Vacuity & Small-`n` Witnesses (`NonVacuityStatement`) proved verbatim.** -/
theorem nonVacuity_proved : NonVacuityStatement := by
  have hB213_three : bigDescentPoly 3 {pat213, pat231} = 3 + Polynomial.X := by
    rw [B213_eq_formula 3]
    unfold B213_231Formula
    simp only [show ¬(3 = 0) by omega, ↓reduceIte, show (3 + 1) / 2 = 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc1 : Nat.choose 3 1 = 3 := by decide
    have hc3 : Nat.choose 3 3 = 1 := by decide
    simp only [hc1, hc3, Nat.cast_ofNat, Nat.cast_one, map_ofNat, map_one, pow_zero, pow_one, mul_one, one_mul]
  exact ⟨hasSimpleNegativeRoots_implies_isRealRooted,
    B132_zero, B132_one, B132_two, B132_three, B231_three, hB213_three⟩

/-- **Master Theorem (`BigDescentsMasterStatement`) proved verbatim:**
    Unconditional, zero-`sorry`, zero-custom-axiom, zero-`native_decide` kernel assembly of
    `RevCompInvarianceStatement`, `MainTheorem1AStatement`, `MainTheorem1BStatement`,
    `MainTheorem2Statement`, `MainTheorem3Statement`, and `NonVacuityStatement`. -/
theorem bigDescentsMaster_proved : BigDescentsMasterStatement :=
  ⟨revCompInvariance_master,
   mainTheorem1A_proved,
   mainTheorem1B_proved,
   mainTheorem2_master,
   mainTheorem3_master,
   nonVacuity_proved⟩

end BigDescents
