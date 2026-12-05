import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# BigDescents — Proof-Free Formal Specification (`BigDescents/BigDescentStatement.lean`)

**What a human reviewer must check** is isolated in this single proof-free specification file
(Mathlib-only imports, zero local proof imports, zero `theorem`/`lemma`/tactic proofs), defining
the exact mathematical model and headline propositions for:

- Sergi Elizalde, Johnny Rivera Jr., Yan Zhuang (`[ERZ26]`),
  *"Counting Pattern-Avoiding Permutations by Big Descents"*,
  *Annals of Combinatorics* (2026), DOI `10.1007/s00026-026-00805-1`, `arXiv:2408.15111v2`
  (`Section 1`, `Theorem 1.1`, `Table 1`, `Theorem 2.1`, `Lemma 2.2`, `Theorem 2.13`,
  `Theorems 3.1, 3.3, 3.5, 3.8, 3.10`, `Propositions 3.12–3.15`, `Section 4.2 Conjecture 4.4`,
  `Theorem 4.5`),
- Per Alexandersson, *"Real-rooted polynomials: open problems"* (`2026-12-04`) and
  *"Interlacing polynomials"* (Wagner `[Wag92]` strict interlacing convention).

### Prior-Art Attribution & External-Bridge Scope

- **Proved directly from `Equiv.Perm (Fin n)` inside `BigDescentsMasterStatement`:**
  1. Novel breakthroughs: sole open single-pattern class `[{132}] = {132, 213}`
     (`MainTheorem1AStatement`, `MainTheorem1BStatement`: simple negative roots, real-rootedness,
     exact degree `⌊(2n-2)/3⌋`, `B_n(0; 132) = n`, and strict consecutive interlacing for all
     `n ≥ 2`) and non-trivial 2-pattern class `[{231, 321}] = {{231, 321}, {312, 321}}`
     (`MainTheorem2Statement`: simple negative roots `< -5/27`, exact degree `⌊n/3⌋`, and strict
     consecutive interlacing for all `n ≥ 3`).
  2. Directly formalized companion classes & excluded witness: `revComp` `bdes`-invariance
     (`RevCompInvarianceStatement`, `[ERZ26]` §1), `{213, 231}` & `{132, 312}` (`[ERZ26]` Thm 3.1
     plus exact `-tan²(jπ/n)` roots & strict interlacing), all four trivial 2-pattern classes
     (`{123, 231}`/`{123, 312}`, `{132, 321}`/`{213, 321}`, `{231, 312}`, `{123, 321}` with
     Erdős–Szekeres `B_n = 0` for `n ≥ 5`, `[ERZ26]` Props 3.12–3.15), and the excluded
     non-real-rooted witness `B_7(t; 123, 132)` / `{123, 213}` (`[ERZ26]` Thm 3.5).
  3. Formula-level companion: simple negative roots and strict consecutive interlacing for the
     explicit formula `B123Formula n` (`[ERZ26]` Thm 2.13, attributing Bala OEIS `A108838`).
- **Prior art (explicitly attributed, NOT claimed as novel and NOT re-formalized here):**
  - Single-pattern class `[{231}] = {231, 312}`: real-rootedness proved in `[ERZ26]` Theorem 4.5.
  - Single-pattern class `[{321}] = {321}`: real-rootedness proved in Lean by Per Alexandersson
    (Oct 2026, `PerAlexandersson/RealRooted/theorems/big-descents-321/`).
- **Published combinatorial bridges (NOT formalized on `Equiv.Perm (Fin n)` here; combined with the
  above prior art and `BigDescentsMasterStatement` they close every class of `[ERZ26]` Conjecture 4.4):**
  - `[ERZ26]` Theorem 2.13 identifying `bigDescentPoly n {pat123} = B123Formula n`;
  - `[ERZ26]` Theorem 3.3 (`bdes`-Wilf equivalence of `{213, 312}` and `{132, 231}` to `{213, 231}`);
  - `[ERZ26]` Theorem 3.8 (`bdes`-Wilf equivalence of excluded `{132, 213}` to `{123, 132}`).
- **Open boundaries preserved:** `[ERZ26]` Conjecture 4.6 (log-concavity of `{123, 132}`),
  Problems 4.2–4.3 (`|Π| ≥ 3`, `r`-descents), a purely combinatorial interlacing proof for `{132}`,
  and direct `Equiv.Perm (Fin n)` formalizations of `[ERZ26]` Theorems 2.13, 3.3, and 3.8.

Every downstream proof module imports this file, and `BigDescents/Master.lean` proves the exact
propositions defined here (`RevCompInvarianceStatement`, `MainTheorem1AStatement`,
`MainTheorem1BStatement`, `MainTheorem2Statement`, `MainTheorem3Statement`, `NonVacuityStatement`,
bundled as `BigDescentsMasterStatement`) using zero `sorry`, zero custom axioms, and zero
`native_decide`.
-/

namespace BigDescents

open Finset Polynomial

/-! ### 1. Big Descents, Pattern Avoidance & Reverse-Complement Involution (`[ERZ26]` §1) -/

/-- Number of big descents `bdes(π) = |{ k ∈ [n-1] : π(k) > π(k+1) + 1 }|` of a permutation
    `π ∈ 𝔖_n` (`[ERZ26]` §1, 0-indexed on `Fin n`). -/
def bdes : ∀ {n : ℕ}, Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | _ + 1, π =>
    (Finset.univ.filter fun k : Fin _ => (π k.succ).val + 1 < (π k.castSucc).val).card

/-- `π ∈ 𝔖_n` contains an occurrence of pattern `σ ∈ 𝔖_m` iff there exists a strictly increasing
    subsequence of indices `f : Fin m → Fin n` whose values under `π` have the exact same relative
    order as `σ` (`[ERZ26]` §1). -/
def ContainsPat {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ i j : Fin m, (σ i < σ j ↔ π (f i) < π (f j))

/-- `π ∈ 𝔖_n` avoids pattern `σ ∈ 𝔖_m` iff it contains no occurrence of `σ`. -/
def AvoidsPat {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ContainsPat σ π

/-- `π ∈ 𝔖_n` avoids a finite pattern set `pats ⊆ 𝔖_m` iff it avoids every `σ ∈ pats`. -/
def AvoidsSet {m n : ℕ} (pats : Finset (Equiv.Perm (Fin m))) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ ∈ pats, AvoidsPat σ π

/-- The set `𝔖_n(pats)` of all permutations in `𝔖_n` avoiding every pattern in `pats`. -/
noncomputable def avoidingPerms {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (AvoidsSet pats) (Classical.decPred _) Finset.univ

/-- Big-descent distribution polynomial `B_n(t; pats) = ∑_{π ∈ 𝔖_n(pats)} t^{bdes(π)}` (`[ERZ26]` §1). -/
noncomputable def bigDescentPoly {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))) :
    Polynomial ℝ :=
  ∑ π ∈ avoidingPerms n pats, Polynomial.X ^ (bdes π)

/-- Reverse-complement involution `rc(π)_k = n + 1 - π_{n+1-k}` on `𝔖_n` (`[ERZ26]` §1). -/
def revComp {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * π * Fin.revPerm

/-! ### 2. The Six Length-3 Patterns in `𝔖_3` (`[ERZ26]` Table 1) -/

/-- Pattern `123` (`[0, 1, 2]` on `Fin 3`). -/
def pat123 : Equiv.Perm (Fin 3) := 1

/-- Pattern `132` (`[0, 2, 1]` on `Fin 3`). -/
def pat132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Pattern `213` (`[1, 0, 2]` on `Fin 3`, reverse-complement of `132`). -/
def pat213 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Pattern `231` (`[1, 2, 0]` on `Fin 3`). -/
def pat231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Pattern `312` (`[2, 0, 1]` on `Fin 3`, reverse-complement of `231`). -/
def pat312 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

/-- Pattern `321` (`[2, 1, 0]` on `Fin 3`). -/
def pat321 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-! ### 3. Explicit Formulas for Companion Classes & Degree Function -/

/-- Exact degree `d_n = ⌊(2n - 2)/3⌋` of `B_n(t; 132)` for `n ≥ 1` (`0` for `n = 0`). -/
def deg132 (n : ℕ) : ℕ :=
  (2 * n - 2) / 3

/-- Explicit coefficient polynomial for `B_n(t; 123)` (`[ERZ26]` Theorem 2.13, attributing Bala
    OEIS `A108838`): `1` for `n ≤ 1`, and `∑_{k=0}^{n-2} (2/(n+1)) C(n+1, k+2) C(n-2, k) t^k`
    for `n ≥ 2`. -/
noncomputable def B123Formula (n : ℕ) : Polynomial ℝ :=
  if n ≤ 1 then 1
  else ∑ k ∈ Finset.range (n - 1),
    Polynomial.C ((2 : ℝ) / ((n + 1 : ℕ) : ℝ) *
      ((Nat.choose (n + 1) (k + 2) : ℕ) : ℝ) *
      ((Nat.choose (n - 2) k : ℕ) : ℝ)) * Polynomial.X ^ k

/-- Explicit binomial odd-index polynomial `∑_{k=0}^{⌊(n-1)/2⌋} C(n, 2k+1) t^k` (`n ≥ 1`, `1` for `n = 0`)
    for `B_n(t; 213, 231)` (`[ERZ26]` Theorem 3.1). -/
noncomputable def B213_231Formula (n : ℕ) : Polynomial ℝ :=
  if n = 0 then 1
  else ∑ k ∈ Finset.range ((n + 1) / 2),
    Polynomial.C ((Nat.choose n (2 * k + 1) : ℕ) : ℝ) * Polynomial.X ^ k

/-! ### 4. Real-Rootedness, Simple Negative Roots & Wagner–Alexandersson Strict Interlacing -/

/-- Standard real-rootedness of a nonzero real polynomial (`P ≠ 0 ∧ P.Splits`, allowing
    repeated real roots, e.g. `B_4(t; 123, 321) = (1 + t)^2`). -/
def IsRealRooted (P : Polynomial ℝ) : Prop :=
  P ≠ 0 ∧ P.Splits

/-- Stronger simple strictly negative real-rootedness: positive leading coefficient and
    `P.natDegree` strictly increasing negative real roots. -/
def HasSimpleNegativeRoots (P : Polynomial ℝ) : Prop :=
  0 < P.leadingCoeff ∧
  ∃ r : Fin P.natDegree → ℝ,
    StrictMono r ∧ ∀ i : Fin P.natDegree, r i < 0 ∧ P.eval (r i) = 0

/-- Strict consecutive interlacing `f ≺_strict g` (Wagner `[Wag92]` / Alexandersson convention):
    both polynomials have positive leading coefficients and simple real roots, and either:
    - `deg g = deg f + 1` with `rg(0) < rf(0) < rg(1) < … < rf(d-1) < rg(d)`, or
    - `deg g = deg f` with `rf(0) < rg(0) < rf(1) < … < rf(d-1) < rg(d-1)`. -/
def StrictInterlaces (f g : Polynomial ℝ) : Prop :=
  0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
  ∃ (rf : Fin f.natDegree → ℝ) (rg : Fin g.natDegree → ℝ),
    StrictMono rf ∧ StrictMono rg ∧
    (∀ i : Fin f.natDegree, f.eval (rf i) = 0) ∧
    (∀ j : Fin g.natDegree, g.eval (rg j) = 0) ∧
    ((∃ h : g.natDegree = f.natDegree + 1,
        (∀ i : Fin f.natDegree, rg (i.castSucc.cast h.symm) < rf i) ∧
        (∀ i : Fin f.natDegree, rf i < rg (i.succ.cast h.symm))) ∨
     (∃ h : g.natDegree = f.natDegree,
        (∀ i : Fin f.natDegree, rf i < rg (i.cast h.symm)) ∧
        (∀ (i j : Fin f.natDegree), i.val + 1 = j.val → rg (i.cast h.symm) < rf j)))

/-! ### 5. Headline Proposition Specifications (Definitions Only — Proved in `BigDescents/Master.lean`) -/

/-- **Reverse-Complement `bdes`-Invariance (`[ERZ26]` §1):**
    `revComp` preserves `bdes`, maps `𝔖_n(Π)` bijectively onto `𝔖_n(rc(Π))`, and leaves
    `B_n(t; Π)` invariant across every `rc`-orbit. -/
def RevCompInvarianceStatement : Prop :=
  (∀ {n : ℕ} (π : Equiv.Perm (Fin n)), bdes (revComp π) = bdes π) ∧
  (∀ {m n : ℕ} (pats : Finset (Equiv.Perm (Fin m))) (π : Equiv.Perm (Fin n)),
    AvoidsSet pats π ↔ AvoidsSet (pats.image revComp) (revComp π)) ∧
  (∀ {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))),
    bigDescentPoly n (pats.image revComp) = bigDescentPoly n pats)

/-- **Headline Proposition 1A (Novel — Resolution of Sole Open Single-Pattern Class `Π = {132}` & `{213}`):**
    For every `n ≥ 0`, `B_n(t; 132)` and `B_n(t; 213)` have simple strictly negative real roots
    (hence are real-rooted), with exact degree `⌊(2n - 2)/3⌋` and constant term `B_n(0; 132) = n`
    for all `n ≥ 1`. -/
def MainTheorem1AStatement : Prop :=
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat132})) ∧
  (∀ n : ℕ, IsRealRooted (bigDescentPoly n {pat132})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat213})) ∧
  (∀ n : ℕ, IsRealRooted (bigDescentPoly n {pat213})) ∧
  (∀ n : ℕ, 1 ≤ n → (bigDescentPoly n {pat132}).natDegree = deg132 n) ∧
  (∀ n : ℕ, 1 ≤ n → (bigDescentPoly n {pat132}).eval 0 = (n : ℝ))

/-- **Headline Proposition 1B (Novel — Strict Consecutive Interlacing for `Π = {132}` & `{213}`):**
    For every `n ≥ 2`, `B_n(t; 132) ≺_strict B_{n+1}(t; 132)` and
    `B_n(t; 213) ≺_strict B_{n+1}(t; 213)`. -/
def MainTheorem1BStatement : Prop :=
  (∀ n : ℕ, 2 ≤ n → StrictInterlaces (bigDescentPoly n {pat132}) (bigDescentPoly (n + 1) {pat132})) ∧
  (∀ n : ℕ, 2 ≤ n → StrictInterlaces (bigDescentPoly n {pat213}) (bigDescentPoly (n + 1) {pat213}))

/-- **Headline Proposition 2 (Novel — Non-Trivial 2-Pattern Class `Π = {231, 321}` & `{312, 321}`):**
    For every `n ≥ 0`, `B_n(t; 231, 321)` and `B_n(t; 312, 321)` have simple strictly negative
    real roots (hence are real-rooted) with exact degree `⌊n/3⌋` and every root strictly below
    `-5/27`, and satisfy strict consecutive interlacing for all `n ≥ 3`. -/
def MainTheorem2Statement : Prop :=
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat231, pat321})) ∧
  (∀ n : ℕ, IsRealRooted (bigDescentPoly n {pat231, pat321})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat312, pat321})) ∧
  (∀ n : ℕ, IsRealRooted (bigDescentPoly n {pat312, pat321})) ∧
  (∀ n : ℕ, (bigDescentPoly n {pat231, pat321}).natDegree = n / 3) ∧
  (∀ n : ℕ, ∀ r : ℝ, (bigDescentPoly n {pat231, pat321}).eval r = 0 → r < -(5 / 27 : ℝ)) ∧
  (∀ n : ℕ, 3 ≤ n →
    StrictInterlaces (bigDescentPoly n {pat231, pat321}) (bigDescentPoly (n + 1) {pat231, pat321})) ∧
  (∀ n : ℕ, 3 ≤ n →
    StrictInterlaces (bigDescentPoly n {pat312, pat321}) (bigDescentPoly (n + 1) {pat312, pat321}))

/-- **Headline Proposition 3 (Companion Classes & Excluded Class Witness):**
    Combined with prior art (`[ERZ26]` Thm 4.5 for `{231}`/`{312}`, Alexandersson Oct 2026 for
    `{321}`) and published combinatorial bridges (`[ERZ26]` Thm 2.13 for `{123}`, Thm 3.3 for
    `{213, 312}`/`{132, 231}`, Thm 3.8 for excluded `{132, 213}`), completes the mathematical
    closure of `[ERZ26]` Conjecture 4.4 across all `|Π| ∈ {1, 2}`:
    (i) Direct `Equiv.Perm (Fin n)` resolution of `{213, 231}` and `{132, 312}` (`[ERZ26]` Thm 3.1):
        exact formula `B213_231Formula`, exact roots `-tan²(jπ/n)`, simple negative roots, and
        strict consecutive interlacing (`n ≥ 1`);
    (ii) Exact Jacobi/Favard resolution of `B123Formula` (formula-level; `[ERZ26]` Thm 2.13
        provides the external bridge `bigDescentPoly n {pat123} = B123Formula n`): simple negative
        roots (`n ≥ 0`) and strict consecutive interlacing (`n ≥ 2`);
    (iii) Direct `Equiv.Perm (Fin n)` verification of all 4 trivial 2-pattern classes
        (`{123, 231}`/`{123, 312}`, `{132, 321}`/`{213, 321}`, `{231, 312}`, and `{123, 321}` with
        `B_4 = (X + 1)^2` and `B_n = 0` for `n ≥ 5` by Erdős–Szekeres);
    (iv) Direct `Equiv.Perm (Fin 7)` witness for the excluded class `{123, 132}` / `{123, 213}`:
        `B_7(t; 123, 132) = t^4 + 16 t^3 + 31 t^2 + 14 t + 2` is NOT real-rooted (`[ERZ26]` Thm 3.5). -/
def MainTheorem3Statement : Prop :=
  -- (i) {213, 231} and rc-image {132, 312}
  (∀ n : ℕ, bigDescentPoly n {pat213, pat231} = B213_231Formula n) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat213, pat231})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat132, pat312})) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 →
    (bigDescentPoly n {pat213, pat231}).eval (-(Real.tan ((j : ℝ) * Real.pi / (n : ℝ))) ^ 2) = 0) ∧
  (∀ n : ℕ, 1 ≤ n →
    StrictInterlaces (bigDescentPoly n {pat213, pat231}) (bigDescentPoly (n + 1) {pat213, pat231})) ∧
  (∀ n : ℕ, 1 ≤ n →
    StrictInterlaces (bigDescentPoly n {pat132, pat312}) (bigDescentPoly (n + 1) {pat132, pat312})) ∧
  -- (ii) {123} explicit formula ([ERZ26] Thm 2.13)
  (∀ n : ℕ, HasSimpleNegativeRoots (B123Formula n)) ∧
  (∀ n : ℕ, 2 ≤ n → StrictInterlaces (B123Formula n) (B123Formula (n + 1))) ∧
  -- (iii) All four trivial 2-pattern classes + rc-orbits ([ERZ26] Props 3.12–3.15)
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat123, pat231})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat123, pat312})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat132, pat321})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat213, pat321})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat231, pat312})) ∧
  (∀ n : ℕ, n ≤ 4 → IsRealRooted (bigDescentPoly n {pat123, pat321})) ∧
  bigDescentPoly 4 {pat123, pat321} = (Polynomial.X + 1) ^ 2 ∧
  (∀ n : ℕ, 5 ≤ n → bigDescentPoly n {pat123, pat321} = 0) ∧
  -- (iv) Excluded class counterexample ([ERZ26] Thm 3.5)
  bigDescentPoly 7 {pat123, pat132} =
    Polynomial.X ^ 4 + 16 * Polynomial.X ^ 3 + 31 * Polynomial.X ^ 2 + 14 * Polynomial.X + 2 ∧
  ¬ IsRealRooted (bigDescentPoly 7 {pat123, pat132}) ∧
  ¬ IsRealRooted (bigDescentPoly 7 {pat123, pat213})

/-- **Non-Vacuity & Structural Implications:**
    Simple strictly negative roots imply `IsRealRooted`, and small-`n` evaluations directly from
    `Equiv.Perm (Fin n)` agree with `[ERZ26]` Table 1 and Theorems 2.1, 3.1, 3.10. -/
def NonVacuityStatement : Prop :=
  (∀ P : Polynomial ℝ, HasSimpleNegativeRoots P → IsRealRooted P) ∧
  bigDescentPoly 0 {pat132} = 1 ∧
  bigDescentPoly 1 {pat132} = 1 ∧
  bigDescentPoly 2 {pat132} = 2 ∧
  bigDescentPoly 3 {pat132} = 3 + 2 * Polynomial.X ∧
  bigDescentPoly 3 {pat231, pat321} = 3 + Polynomial.X ∧
  bigDescentPoly 3 {pat213, pat231} = 3 + Polynomial.X

/-- Bundled master specification proved verbatim in `BigDescents/Master.lean`. -/
def BigDescentsMasterStatement : Prop :=
  RevCompInvarianceStatement ∧
  MainTheorem1AStatement ∧
  MainTheorem1BStatement ∧
  MainTheorem2Statement ∧
  MainTheorem3Statement ∧
  NonVacuityStatement

end BigDescents
