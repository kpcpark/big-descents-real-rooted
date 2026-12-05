import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import BigDescents.BigDescentCombinatorics

/-!
# Main Theorem 2 for `Π = {231, 321}` & `{312, 321}` (`BigDescent231_321.lean`)

Direct `Equiv.Perm (Fin n)` proof of `[ERZ26]` Theorem 3.10 and complete resolution of
`MainTheorem2Statement`:
1. Combinatorial bijection on `𝔖_n(312, 321)` proving
   `B_{n+1} = B_n + B_{n-1} + X * ∑_{v < n-1} B_v`, hence `B_{n+3} = 2 B_{n+2} - (1 - X) B_n`,
   lifted to `{231, 321}` via `bigDescentPoly_pat312_321_eq`.
2. Exact depressed-cubic closed form on `θ ∈ (0, π/3)` with `r_0 = (4 cos²θ - 1)/2`,
   `t(θ) = 1 - s(θ) ∈ (-∞, -5/27)`, exact 1st-quadrant argument `arg c_cpx ∈ (0, π/2)`,
   and 1-line Bernstein polynomial witness proving `e_B² + e_D² < 1` for all `n ≥ 2, θ ∈ (0, π/3)`.
3. Complete proof of `mainTheorem2_proved : MainTheorem2Statement`.
-/

namespace BigDescents

open Complex Filter Topology Set Polynomial

/-! ### 1. Direct `Equiv.Perm (Fin n)` Proof of `[ERZ26]` Theorem 3.10 -/

/-- Shorthand `B231 n := bigDescentPoly n {pat231, pat321}`. -/
noncomputable abbrev B231 (n : ℕ) : Polynomial ℝ := bigDescentPoly n {pat231, pat321}

/-- Shorthand `B312 n := bigDescentPoly n {pat312, pat321}`. -/
noncomputable abbrev B312 (n : ℕ) : Polynomial ℝ := bigDescentPoly n {pat312, pat321}

/-- Exact pattern characterization: `π` avoids `{312, 321}` iff no entry has two smaller entries to its right. -/
theorem avoids_312_321_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsSet {pat312, pat321} π ↔
      ∀ i j k : Fin n, i < j → j < k → ¬(π j < π i ∧ π k < π i) := by
  have hpat312 : ∀ a b : Fin 3, pat312 a < pat312 b ↔
      (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) := by decide
  have hpat321 : ∀ a b : Fin 3, pat321 a < pat321 b ↔
      (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide
  constructor
  · intro hav i j k hij hjk ⟨hji, hki⟩
    have hne : π j ≠ π k := fun h => (ne_of_lt hjk) (π.injective h)
    let f : Fin 3 → Fin n := ![i, j, k]
    have hf : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, lt_trans hij hjk]
    rcases lt_or_gt_of_ne hne with hjk_v | hkj_v
    · apply hav pat312 (by simp)
      refine ⟨f, hf, fun a b => ?_⟩
      rw [hpat312]
      fin_cases a <;> fin_cases b <;> simp [f, hji, hki, hjk_v, lt_asymm hji, lt_asymm hki, lt_asymm hjk_v]
    · apply hav pat321 (by simp)
      refine ⟨f, hf, fun a b => ?_⟩
      rw [hpat321]
      fin_cases a <;> fin_cases b <;> simp [f, hji, hki, hkj_v, lt_asymm hji, lt_asymm hki, lt_asymm hkj_v]
  · intro h p hp ⟨f, hf, hord⟩
    have h01 : f 0 < f 1 := hf (by decide : (0 : Fin 3) < 1)
    have h12 : f 1 < f 2 := hf (by decide : (1 : Fin 3) < 2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h (f 0) (f 1) (f 2) h01 h12
        ⟨(hord 1 0).mp (by decide), (hord 2 0).mp (by decide)⟩
    · exact h (f 0) (f 1) (f 2) h01 h12
        ⟨(hord 1 0).mp (by decide), (hord 2 0).mp (by decide)⟩

/-- Append `Fin.last n` at the end of `σ : Equiv.Perm (Fin n)`. -/
def glueLast312 (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val < n then ⟨(σ ⟨i.val, h⟩).val, by have := (σ ⟨i.val, h⟩).isLt; omega⟩ else Fin.last n
  invFun v := if h : v.val < n then ⟨(σ.symm ⟨v.val, h⟩).val, by have := (σ.symm ⟨v.val, h⟩).isLt; omega⟩ else Fin.last n
  left_inv i := by
    ext; dsimp only
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte]
      have hs := (σ ⟨i.val, h⟩).isLt
      simp only [hs, ↓reduceDIte]
      have : (⟨(σ ⟨i.val, h⟩).val, hs⟩ : Fin n) = σ ⟨i.val, h⟩ := by ext; rfl
      rw [this, Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte, Fin.val_last, lt_irrefl]; omega
  right_inv v := by
    ext; dsimp only
    by_cases h : v.val < n
    · simp only [h, ↓reduceDIte]
      have hs := (σ.symm ⟨v.val, h⟩).isLt
      simp only [hs, ↓reduceDIte]
      have : (⟨(σ.symm ⟨v.val, h⟩).val, hs⟩ : Fin n) = σ.symm ⟨v.val, h⟩ := by ext; rfl
      rw [this, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte, Fin.val_last, lt_irrefl]; omega

/-- Construct `σ · (v+1, …, n-1, n, v)` in `Equiv.Perm (Fin (n + 1))` for `v < n`. -/
def glueBlock312 (n : ℕ) (v : Fin n) (σ : Equiv.Perm (Fin v.val)) : Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    if h1 : i.val < v.val then
      ⟨(σ ⟨i.val, h1⟩).val, by have := (σ ⟨i.val, h1⟩).isLt; omega⟩
    else if h2 : i.val < n then
      ⟨i.val + 1, by omega⟩
    else
      ⟨v.val, by omega⟩
  invFun y :=
    if h1 : y.val < v.val then
      ⟨(σ.symm ⟨y.val, h1⟩).val, by have := (σ.symm ⟨y.val, h1⟩).isLt; omega⟩
    else if h2 : y.val = v.val then
      Fin.last n
    else
      ⟨y.val - 1, by omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < v.val
    · simp only [h1, ↓reduceDIte]
      have hs := (σ ⟨i.val, h1⟩).isLt
      simp only [hs, ↓reduceDIte]
      have : (⟨(σ ⟨i.val, h1⟩).val, hs⟩ : Fin v.val) = σ ⟨i.val, h1⟩ := by ext; rfl
      rw [this, Equiv.symm_apply_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val < n
      · simp only [h2, ↓reduceDIte]
        have hn1 : ¬i.val + 1 < v.val := by omega
        have hn2 : ¬i.val + 1 = v.val := by omega
        simp only [hn1, hn2, ↓reduceDIte]; omega
      · simp only [h2, ↓reduceDIte, lt_irrefl, Fin.val_last]; omega
  right_inv y := by
    ext; dsimp only
    by_cases h1 : y.val < v.val
    · simp only [h1, ↓reduceDIte]
      have hs := (σ.symm ⟨y.val, h1⟩).isLt
      simp only [hs, ↓reduceDIte]
      have : (⟨(σ.symm ⟨y.val, h1⟩).val, hs⟩ : Fin v.val) = σ.symm ⟨y.val, h1⟩ := by ext; rfl
      rw [this, Equiv.apply_symm_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : y.val = v.val
      · simp only [h2, ↓reduceDIte, Fin.val_last, lt_irrefl]
        have hn1 : ¬n < v.val := by omega
        simp only [hn1, ↓reduceDIte]
      · simp only [h2, ↓reduceDIte]
        have hn1 : ¬y.val - 1 < v.val := by omega
        have hn2 : y.val - 1 < n := by omega
        simp only [hn1, hn2, ↓reduceDIte]; omega

theorem glueLast312_avoids {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    AvoidsSet {pat312, pat321} (glueLast312 n σ) ↔ AvoidsSet {pat312, pat321} σ := by
  rw [avoids_312_321_iff, avoids_312_321_iff]
  constructor
  · intro h i j k hij hjk ⟨hji, hki⟩
    have hi : i.val < n := i.isLt; have hj : j.val < n := j.isLt; have hk : k.val < n := k.isLt
    apply h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk
    simp only [glueLast312, Equiv.coe_fn_mk, hi, hj, hk, ↓reduceDIte, Fin.lt_def]
    exact ⟨hji, hki⟩
  · intro h i j k hij hjk ⟨hji, hki⟩
    have hi : i.val < n := by omega
    have hj : j.val < n := by omega
    by_cases hk : k.val < n
    · simp only [glueLast312, Equiv.coe_fn_mk, hi, hj, hk, ↓reduceDIte, Fin.lt_def] at hji hki
      exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ hij hjk ⟨hji, hki⟩
    · simp only [glueLast312, Equiv.coe_fn_mk, hi, hk, ↓reduceDIte, Fin.lt_def, Fin.val_last] at hki
      have := (σ ⟨i.val, hi⟩).isLt; omega

theorem glueLast312_bdes : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), bdes (glueLast312 n σ) = bdes σ
  | 0, σ => by
      simp only [bdes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; exact Fin.elim0 k
  | m + 1, σ => by
      unfold bdes
      refine Finset.card_bij (fun k hk => ⟨k.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_contra hge; push Not at hge
        have hkm : k.val = m := by omega
        have h1 : k.castSucc.val < m + 1 := by simp [hkm]
        have h2 : ¬k.succ.val < m + 1 := by simp [hkm]
        simp only [glueLast312, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, Fin.val_last] at hk
        have := (σ ⟨k.castSucc.val, h1⟩).isLt; omega⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hklt : k.val < m := by
          by_contra hge; push Not at hge
          have hkm : k.val = m := by omega
          have h1 : k.castSucc.val < m + 1 := by simp [hkm]
          have h2 : ¬k.succ.val < m + 1 := by simp [hkm]
          simp only [glueLast312, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, Fin.val_last] at hk
          have := (σ ⟨k.castSucc.val, h1⟩).isLt; omega
        have h1 : k.castSucc.val < m + 1 := by simp; omega
        have h2 : k.succ.val < m + 1 := by simp; omega
        simp only [glueLast312, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte] at hk
        exact hk
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.castSucc, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : j.castSucc.castSucc.val < m + 1 := by simp
        have h2 : j.castSucc.succ.val < m + 1 := by simp
        simp only [glueLast312, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        exact hj

theorem glueBlock312_avoids {n : ℕ} {v : Fin n} {σ : Equiv.Perm (Fin v.val)} :
    AvoidsSet {pat312, pat321} (glueBlock312 n v σ) ↔ AvoidsSet {pat312, pat321} σ := by
  rw [avoids_312_321_iff, avoids_312_321_iff]
  constructor
  · intro h i j k hij hjk ⟨hji, hki⟩
    have hi : i.val < v.val := i.isLt; have hj : j.val < v.val := j.isLt; have hk : k.val < v.val := k.isLt
    apply h ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk
    simp only [glueBlock312, Equiv.coe_fn_mk, hi, hj, hk, ↓reduceDIte, Fin.lt_def]
    exact ⟨hji, hki⟩
  · intro h i j k hij hjk ⟨hji, hki⟩
    by_cases hi : i.val < v.val
    · have hσi := (σ ⟨i.val, hi⟩).isLt
      have hj : j.val < v.val := by
        by_contra hge
        by_cases hjn : j.val < n
        · simp only [glueBlock312, Equiv.coe_fn_mk, hi, hge, hjn, ↓reduceDIte, Fin.lt_def] at hji; omega
        · simp only [glueBlock312, Equiv.coe_fn_mk, hi, hge, hjn, ↓reduceDIte, Fin.lt_def] at hji; omega
      have hk : k.val < v.val := by
        by_contra hge
        by_cases hkn : k.val < n
        · simp only [glueBlock312, Equiv.coe_fn_mk, hi, hge, hkn, ↓reduceDIte, Fin.lt_def] at hki; omega
        · simp only [glueBlock312, Equiv.coe_fn_mk, hi, hge, hkn, ↓reduceDIte, Fin.lt_def] at hki; omega
      simp only [glueBlock312, Equiv.coe_fn_mk, hi, hj, hk, ↓reduceDIte, Fin.lt_def] at hji hki
      exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ hij hjk ⟨hji, hki⟩
    · have hin : i.val < n := by omega
      have hjn : j.val < n := by omega
      have hjv : ¬j.val < v.val := by omega
      simp only [glueBlock312, Equiv.coe_fn_mk, hi, hin, hjv, hjn, ↓reduceDIte, Fin.lt_def] at hji
      omega

theorem glueBlock312_bdes {n : ℕ} (v : Fin n) (σ : Equiv.Perm (Fin v.val)) :
    bdes (glueBlock312 n v σ) = bdes σ + if v.val + 1 < n then 1 else 0 := by
  have hcard : ∀ k : Fin n, ((glueBlock312 n v σ k.succ).val + 1 < (glueBlock312 n v σ k.castSucc).val) ↔
      (∃ hk : k.val + 1 < v.val, (σ ⟨k.val + 1, hk⟩).val + 1 < (σ ⟨k.val, by omega⟩).val) ∨
      (k.val + 1 = n ∧ v.val + 1 < n) := by
    intro k
    by_cases h1 : k.val + 1 < v.val
    · have hc : k.castSucc.val < v.val := by simp; omega
      have hs : k.succ.val < v.val := by simp; omega
      simp only [glueBlock312, Equiv.coe_fn_mk, hc, hs, ↓reduceDIte, h1, exists_true_left,
        show ¬(k.val + 1 = n) by omega, false_and, or_false]
      rfl
    · by_cases h2 : k.val < v.val
      · have hc : k.castSucc.val < v.val := by simp; omega
        have hs1 : ¬k.succ.val < v.val := by simp; omega
        have hs2 : k.succ.val < n := by simp; omega
        simp only [glueBlock312, Equiv.coe_fn_mk, hc, hs1, hs2, ↓reduceDIte, h1,
          show ¬(k.val + 1 = n) by omega, false_and, or_false]
        have := (σ ⟨k.castSucc.val, hc⟩).isLt
        constructor
        · intro hlt; simp [Fin.val_castSucc, Fin.val_succ] at hlt; omega
        · rintro ⟨hk, _⟩; exact hk.elim
      · by_cases h3 : k.val + 1 < n
        · have hc1 : ¬k.castSucc.val < v.val := by simp; omega
          have hc2 : k.castSucc.val < n := by simp
          have hs1 : ¬k.succ.val < v.val := by simp; omega
          have hs2 : k.succ.val < n := by simp; omega
          simp only [glueBlock312, Equiv.coe_fn_mk, hc1, hc2, hs1, hs2, ↓reduceDIte, h1,
            show ¬(k.val + 1 = n) by omega, false_and, or_false]
          constructor
          · intro hlt; simp [Fin.val_castSucc, Fin.val_succ] at hlt; omega
          · rintro ⟨hk, _⟩; exact hk.elim
        · have hk_eq : k.val + 1 = n := by omega
          have hc1 : ¬k.castSucc.val < v.val := by simp; omega
          have hc2 : k.castSucc.val < n := by simp
          have hs1 : ¬k.succ.val < v.val := by simp; omega
          have hs2 : ¬k.succ.val < n := by simp; omega
          simp only [glueBlock312, Equiv.coe_fn_mk, hc1, hc2, hs1, hs2, ↓reduceDIte, hk_eq, true_and]
          constructor
          · intro hlt; right; simp [Fin.val_castSucc] at hlt; omega
          · rintro (⟨hk, _⟩ | hlt)
            · have := v.isLt; omega
            · simp [Fin.val_castSucc]; omega
  change (Finset.univ.filter fun k : Fin n =>
      (glueBlock312 n v σ k.succ).val + 1 < (glueBlock312 n v σ k.castSucc).val).card =
    bdes σ + if v.val + 1 < n then 1 else 0
  have hsplit : (Finset.univ.filter fun k : Fin n =>
        (glueBlock312 n v σ k.succ).val + 1 < (glueBlock312 n v σ k.castSucc).val) =
      (Finset.univ.filter fun k : Fin n => ∃ hk : k.val + 1 < v.val,
        (σ ⟨k.val + 1, hk⟩).val + 1 < (σ ⟨k.val, by omega⟩).val) ∪
      (Finset.univ.filter fun k : Fin n => k.val + 1 = n ∧ v.val + 1 < n) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hcard]
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    · rcases v with ⟨vv, hvv⟩
      cases vv with
      | zero =>
        simp only [bdes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨hk, _⟩; omega
      | succ m =>
        unfold bdes
        refine Finset.card_bij (fun k hk => ⟨k.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases hk with ⟨hlt, _⟩; omega⟩) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          rcases hk with ⟨_, hlt⟩; exact hlt
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hj⟩
    · split_ifs with hlt
      · have hsing : (Finset.univ.filter fun k : Fin n => k.val + 1 = n ∧ v.val + 1 < n) =
            {⟨n - 1, by omega⟩} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          constructor <;> intro h <;> simp_all <;> omega
        rw [hsing, Finset.card_singleton]
      · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨_, h⟩; exact hlt h
  · rw [Finset.disjoint_filter]
    intro k _ ⟨hk, _⟩ ⟨heq, _⟩; omega

/-- Structural decomposition of any `π ∈ 𝔖_{n+1}(312, 321)` (`n ≥ 1`):
    either `π = glueLast312 n σ` or `π = glueBlock312 n v σ` uniquely! -/
theorem decomp_312_321 {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : AvoidsSet {pat312, pat321} π) :
    (∃ σ : Equiv.Perm (Fin n), AvoidsSet {pat312, pat321} σ ∧ π = glueLast312 n σ) ∨
    (∃ (v : Fin n) (σ : Equiv.Perm (Fin v.val)), AvoidsSet {pat312, pat321} σ ∧ π = glueBlock312 n v σ) := by
  have hav := (avoids_312_321_iff π).mp hπ
  by_cases hlast : π (Fin.last n) = Fin.last n
  · left
    let σ : Equiv.Perm (Fin n) := {
      toFun := fun i => ⟨(π ⟨i.val, by omega⟩).val, by
        have hlt := (π ⟨i.val, by omega⟩).isLt
        have hne : π ⟨i.val, by omega⟩ ≠ Fin.last n := by
          rw [← hlast]; intro heq; have := π.injective heq; simp [Fin.ext_iff] at this; omega
        simp [Fin.ext_iff] at hne; omega⟩
      invFun := fun y => ⟨(π.symm ⟨y.val, by omega⟩).val, by
        have hlt := (π.symm ⟨y.val, by omega⟩).isLt
        have hne : π.symm ⟨y.val, by omega⟩ ≠ Fin.last n := by
          intro heq; have := congrArg π heq; rw [Equiv.apply_symm_apply, hlast] at this
          simp [Fin.ext_iff] at this; omega
        simp [Fin.ext_iff] at hne; omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun y => by ext; simp }
    have heq : π = glueLast312 n σ := by
      ext i; dsimp only [glueLast312, Equiv.coe_fn_mk]
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte, σ, Equiv.coe_fn_mk]
      · have : i = Fin.last n := by ext; simp; omega
        rw [this, hlast]; simp
    exact ⟨σ, glueLast312_avoids.mp (heq ▸ hπ), heq⟩
  · right
    have hv_lt : (π (Fin.last n)).val < n := by
      have := (π (Fin.last n)).isLt
      have hne : (π (Fin.last n)).val ≠ n := fun h => hlast (Fin.ext h)
      omega
    set v : Fin n := ⟨(π (Fin.last n)).val, hv_lt⟩
    -- Position of `Fin.last n` MUST be `n - 1` (so `n ≥ 1`), and elements `> v` are in increasing order on `[v, n-1]`
    have hgt_mono : ∀ i j : Fin (n + 1), i < j → j < Fin.last n → v.val < (π i).val → π i < π j := by
      intro i j hij hjn hvi
      by_contra hle; push Not at hle
      have hlt : π j < π i := lt_of_le_of_ne hle (fun h => (ne_of_lt hij) (π.injective h.symm))
      exact hav i j (Fin.last n) hij hjn ⟨hlt, hvi⟩
    have hlt_left : ∀ i : Fin (n + 1), i.val < v.val → (π i).val < v.val := by
      -- If some `j < v` had `π j > v`, then at least `n - v + 1` elements `≥ v` would lie at indices `≥ j`, wait:
      -- Easier: all `i` with `π i > v` have strictly increasing values `π i ∈ {v+1, …, n}`, so there are `n - v` such indices,
      -- and EVERY index to the right of any such index `i` (before `Fin.last n`) ALSO has value `> π i > v`!
      -- Thus `{i < n | π i > v}` is an upper interval `[v, n - 1]` of size `n - v`!
      intro i hi
      by_contra hge; push Not at hge
      have hvi : v.val < (π i).val := by
        have hne : (π i).val ≠ v.val := by
          intro heq
          have : π i = π (Fin.last n) := Fin.ext heq
          have := π.injective this; simp [Fin.ext_iff] at this; omega
        omega
      -- Every `j` with `i ≤ j < n` has `v.val < (π j).val`
      have hall : ∀ j : Fin (n + 1), i.val ≤ j.val → j.val < n → v.val < (π j).val := by
        intro j hij hjn
        rcases eq_or_lt_of_le hij with heq | hlt
        · have : j = i := Fin.ext heq.symm; rwa [this]
        · exact lt_trans hvi (hgt_mono i j hlt hjn hvi)
      -- Count: `{j < n | i ≤ j}` has size `n - i.val > n - v.val`, injecting into `{y < n+1 | v < y}` of size `n - v.val`!
      let A : Finset (Fin (n + 1)) := Finset.univ.filter fun j => i.val ≤ j.val ∧ j.val < n
      let B : Finset (Fin (n + 1)) := Finset.univ.filter fun y => v.val < y.val
      have hcardA : A.card = n - i.val := by
        refine (Finset.card_bij (fun (j : Fin (n + 1)) _ => j.val - i.val) ?_ ?_ ?_).trans (Finset.card_range (n - i.val))
        · intro j hj; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨⟨i.val + k, by omega⟩, ?_, by simp⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hcardB : B.card = n - v.val := by
        refine (Finset.card_bij (fun (y : Fin (n + 1)) _ => y.val - (v.val + 1)) ?_ ?_ ?_).trans (Finset.card_range (n - v.val))
        · intro y hy; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨⟨v.val + 1 + k, by omega⟩, ?_, by simp⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hsub : A.image π ⊆ B := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hall j hj.1 hj.2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ π.injective, hcardA, hcardB] at hle
      omega
    have hgt_right : ∀ i : Fin (n + 1), v.val ≤ i.val → i.val < n → v.val < (π i).val := by
      intro i hi1 hi2
      by_contra hle; push Not at hle
      have hlt : (π i).val < v.val := by
        have hne : (π i).val ≠ v.val := by
          intro heq; have := π.injective (Fin.ext heq : π i = π (Fin.last n)); simp [Fin.ext_iff] at this; omega
        omega
      -- `{j | j < v} ∪ {i}` has `v + 1` elements all mapping into `{y | y < v}` of size `v`!
      let A : Finset (Fin (n + 1)) := insert i (Finset.univ.filter fun j => j.val < v.val)
      let B : Finset (Fin (n + 1)) := Finset.univ.filter fun y => y.val < v.val
      have hni : i ∉ Finset.univ.filter (fun j : Fin (n + 1) => j.val < v.val) := by simp; omega
      have hcardB : B.card = v.val := by
        refine (Finset.card_bij (fun (y : Fin (n + 1)) _ => y.val) ?_ ?_ ?_).trans (Finset.card_range v.val)
        · intro y hy; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact Finset.mem_range.mpr hy
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩; simp [B, hk]
      have hsub : A.image π ⊆ B := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        simp only [A, B, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hjlt
        · exact hlt
        · exact hlt_left j hjlt
      have hle' := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ π.injective, Finset.card_insert_of_notMem hni] at hle'
      change (B.card + 1) ≤ B.card at hle'; omega
    have hblock : ∀ i : Fin (n + 1), v.val ≤ i.val → i.val < n → (π i).val = i.val + 1 := by
      have hge : ∀ k : ℕ, (hk : v.val + k < n) → v.val + 1 + k ≤ (π ⟨v.val + k, by omega⟩).val := by
        intro k; induction k with
        | zero =>
          intro hk
          have h0 := hgt_right ⟨v.val, by omega⟩ le_rfl (by omega)
          simpa using h0
        | succ m ih =>
          intro hk
          have h1 := ih (by omega)
          have hr := hgt_right ⟨v.val + m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have h2 : (π ⟨v.val + m, by omega⟩).val < (π ⟨v.val + (m + 1), by omega⟩).val :=
            hgt_mono ⟨v.val + m, by omega⟩ ⟨v.val + (m + 1), by omega⟩
              (Fin.mk_lt_mk.mpr (by omega)) (by show v.val + (m + 1) < n; omega) hr
          omega
      have hle : ∀ k : ℕ, (hk : k < n - v.val) → (π ⟨n - 1 - k, by omega⟩).val ≤ n - k := by
        intro k; induction k with
        | zero => intro _; have := (π ⟨n - 1, by omega⟩).isLt; omega
        | succ m ih =>
          intro hk
          have h1 := ih (by omega)
          have hr := hgt_right ⟨n - 1 - (m + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have h2 : (π ⟨n - 1 - (m + 1), by omega⟩).val < (π ⟨n - 1 - m, by omega⟩).val :=
            hgt_mono ⟨n - 1 - (m + 1), by omega⟩ ⟨n - 1 - m, by omega⟩
              (Fin.mk_lt_mk.mpr (by omega)) (by show n - 1 - m < n; omega) hr
          omega
      intro i hi1 hi2
      have ha := hge (i.val - v.val) (by omega)
      have hb := hle (n - 1 - i.val) (by omega)
      have hidx1 : (⟨v.val + (i.val - v.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
      have hidx2 : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
      rw [hidx1] at ha; rw [hidx2] at hb; omega
    let σ : Equiv.Perm (Fin v.val) := {
      toFun := fun i => ⟨(π ⟨i.val, by omega⟩).val, hlt_left ⟨i.val, by omega⟩ i.isLt⟩
      invFun := fun y => ⟨(π.symm ⟨y.val, by omega⟩).val, by
        by_contra hge; push Not at hge
        have hy_lt : y.val < v.val := y.isLt
        have hlt_n : (π.symm ⟨y.val, by omega⟩).val < n := by
          by_contra hn; push Not at hn
          have heq : π.symm ⟨y.val, by omega⟩ = Fin.last n :=
            Fin.ext (by simp; have := (π.symm ⟨y.val, by omega⟩).isLt; omega)
          have h1 := congrArg (fun x => (π x).val) heq
          rw [Equiv.apply_symm_apply] at h1
          have hv_eq : (π (Fin.last n)).val = v.val := rfl
          dsimp at h1; omega
        have h2 := hgt_right (π.symm ⟨y.val, by omega⟩) hge hlt_n
        rw [Equiv.apply_symm_apply] at h2; dsimp at h2; omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun y => by ext; simp }
    have heq : π = glueBlock312 n v σ := by
      ext i; dsimp only [glueBlock312, Equiv.coe_fn_mk]
      by_cases h1 : i.val < v.val
      · simp only [h1, ↓reduceDIte, σ, Equiv.coe_fn_mk]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : i.val < n
        · simp only [h2, ↓reduceDIte]; exact hblock i (by omega) h2
        · have : i = Fin.last n := Fin.ext (by simp; omega)
          rw [this]; simp [v]
    exact ⟨v, σ, glueBlock312_avoids.mp (heq ▸ hπ), heq⟩

/-- Exact combinatorial sum recurrence for `B312` (`n ≥ 1`):
    `B312 (n + 1) = B312 n + B312 (n - 1) + X * ∑_{v < n - 1} B312 v`. -/
theorem B312_rec_sum {n : ℕ} (hn : 1 ≤ n) :
    B312 (n + 1) = B312 n + B312 (n - 1) + Polynomial.X * ∑ v ∈ Finset.range (n - 1), B312 v := by
  unfold B312 bigDescentPoly
  let Slast := (avoidingPerms (n + 1) {pat312, pat321}).filter fun π => π (Fin.last n) = Fin.last n
  let Sblk := (avoidingPerms (n + 1) {pat312, pat321}).filter fun π => π (Fin.last n) ≠ Fin.last n
  have hpart : avoidingPerms (n + 1) {pat312, pat321} = Slast ∪ Sblk := by
    ext π; simp only [Slast, Sblk, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint Slast Sblk := by
    rw [Finset.disjoint_filter]; intro π _ h1 h2; exact h2 h1
  rw [hpart, Finset.sum_union hdisj]
  have hsum_last : ∑ π ∈ Slast, (Polynomial.X : Polynomial ℝ) ^ bdes π =
      ∑ σ ∈ avoidingPerms n {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ := by
    symm
    refine Finset.sum_bij (fun σ _ => glueLast312 n σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Slast, avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨glueLast312_avoids.mpr hσ, by simp [glueLast312]⟩
    · intro a _ b _ hab
      ext i
      have h := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p ⟨i.val, by omega⟩).val) hab
      simp only [glueLast312, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte] at h
      exact h
    · intro π hπ
      simp only [Slast, avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      rcases decomp_312_321 π hπ.1 with ⟨σ, hσ, rfl⟩ | ⟨v, σ, _, rfl⟩
      · exact ⟨σ, by simp [avoidingPerms, hσ], rfl⟩
      · exfalso
        have h := congrArg Fin.val hπ.2
        simp only [glueBlock312, Equiv.coe_fn_mk, Fin.val_last, lt_irrefl,
          show ¬n < v.val by omega, ↓reduceDIte] at h
        omega
    · intro σ _; rw [glueLast312_bdes]
  have hsum_blk : ∑ π ∈ Sblk, (Polynomial.X : Polynomial ℝ) ^ bdes π =
      ∑ v ∈ Finset.univ (α := Fin n),
        (if v.val + 1 < n then (Polynomial.X : Polynomial ℝ) else 1) *
          ∑ σ ∈ avoidingPerms v.val {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ := by
    have hpart_v : Sblk = Finset.univ.biUnion fun v : Fin n =>
        (avoidingPerms v.val {pat312, pat321}).image (glueBlock312 n v) := by
      ext π; simp only [Sblk, avoidingPerms, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro ⟨hav, hne⟩
        rcases decomp_312_321 π hav with ⟨σ, _, rfl⟩ | ⟨v, σ, hσ, rfl⟩
        · exfalso; exact hne (by simp [glueLast312])
        · exact ⟨v, σ, hσ, rfl⟩
      · rintro ⟨v, σ, hσ, rfl⟩
        refine ⟨glueBlock312_avoids.mpr hσ, fun heq => ?_⟩
        have h := congrArg Fin.val heq
        simp only [glueBlock312, Equiv.coe_fn_mk, Fin.val_last, lt_irrefl, show ¬n < v.val by omega,
          ↓reduceDIte] at h; omega
    have hdisj_v : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun v => (avoidingPerms v.val {pat312, pat321}).image (glueBlock312 n v)) := by
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h1 h2
      rcases Finset.mem_image.mp h1 with ⟨σ1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨σ2, _, heq⟩
      have h := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p (Fin.last n)).val) heq
      simp only [glueBlock312, Equiv.coe_fn_mk, Fin.val_last, lt_irrefl,
        show ¬n < v1.val by omega, show ¬n < v2.val by omega, ↓reduceDIte] at h
      exact hne (Fin.ext h.symm)
    rw [hpart_v, Finset.sum_biUnion hdisj_v]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hinj : Set.InjOn (glueBlock312 n v) (avoidingPerms v.val {pat312, pat321}) := by
      intro a _ b _ hab; ext i
      have h := congrArg (fun p : Equiv.Perm (Fin (n + 1)) => (p ⟨i.val, by omega⟩).val) hab
      simp only [glueBlock312, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte] at h
      exact h
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [glueBlock312_bdes]
    split_ifs <;> simp [pow_succ']
  rw [hsum_last, hsum_blk]
  have hfin_split : (∑ v : Fin n, (if v.val + 1 < n then (Polynomial.X : Polynomial ℝ) else 1) *
        ∑ σ ∈ avoidingPerms v.val {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ) =
      (∑ σ ∈ avoidingPerms (n - 1) {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ) +
      (Polynomial.X : Polynomial ℝ) * ∑ k ∈ Finset.range (n - 1),
        ∑ σ ∈ avoidingPerms k {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 1 + m = m + 1 by omega, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, lt_irrefl, ↓reduceIte, one_mul,
      show m + 1 - 1 = m by omega, add_comm]
    congr 1
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (f := fun k =>
      (if k + 1 < m + 1 then (Polynomial.X : Polynomial ℝ) else 1) *
        ∑ σ ∈ avoidingPerms k {pat312, pat321}, (Polynomial.X : Polynomial ℝ) ^ bdes σ)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [show k + 1 < m + 1 by omega, ↓reduceIte]
  rw [hfin_split]; ring

/-- `[ERZ26]` Theorem 3.10 recurrence: `B_{k+3} = 2 B_{k+2} - (1 - X) B_k` for all `k : ℕ`. -/
theorem B312_rec_3 (k : ℕ) :
    B312 (k + 3) = 2 * B312 (k + 2) - (1 - Polynomial.X) * B312 k := by
  have h1 := B312_rec_sum (n := k + 2) (by omega)
  have h2 := B312_rec_sum (n := k + 1) (by omega)
  simp only [show k + 2 + 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega,
    show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega] at h1 h2
  rw [Finset.sum_range_succ, mul_add] at h1
  linear_combination h1 - h2

theorem B231_eq_B312 (n : ℕ) : B231 n = B312 n := (bigDescentPoly_pat312_321_eq n).symm

theorem B231_rec_3 (k : ℕ) :
    B231 (k + 3) = 2 * B231 (k + 2) - (1 - Polynomial.X) * B231 k := by
  simp only [B231_eq_B312]; exact B312_rec_3 k

theorem B231_zero : B231 0 = 1 := by
  rw [B231_eq_B312]; unfold B312 bigDescentPoly
  have h : avoidingPerms 0 {pat312, pat321} = {1} := by
    ext π; simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext i; exact Fin.elim0 i
    · rintro rfl; rw [avoids_312_321_iff]; intro i; exact Fin.elim0 i
  rw [h, Finset.sum_singleton]; simp [bdes]

theorem B231_one : B231 1 = 1 := by
  rw [B231_eq_B312]; unfold B312 bigDescentPoly
  have h : avoidingPerms 1 {pat312, pat321} = {1} := by
    ext π; simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; ext i; fin_cases i; simp
    · rintro rfl; rw [avoids_312_321_iff]; intro i j k hij; omega
  rw [h, Finset.sum_singleton]; simp [bdes]

theorem B231_two : B231 2 = 2 := by
  rw [B231_eq_B312]
  have h := B312_rec_sum (n := 1) le_rfl
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h
  rw [h, ← B231_eq_B312, ← B231_eq_B312, B231_one, B231_zero]; norm_num

theorem B231_three : B231 3 = 3 + Polynomial.X := by
  have h := B231_rec_3 0
  rw [B231_two, B231_zero] at h; linear_combination h

/-- Exact degree `⌊n/3⌋`, positive leading coefficient, and positive value at `0` for `B231 n`. -/
theorem B231_deg_lc_eval0 (n : ℕ) :
    (B231 n).natDegree = n / 3 ∧ 0 < (B231 n).leadingCoeff ∧ 0 < (B231 n).eval 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [B231_zero]; simp
    | 1 => rw [B231_one]; simp
    | 2 => rw [B231_two, show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) by rw [map_ofNat]]; simp
    | k + 3 =>
      have hrec := B231_rec_3 k
      have hk := ih k (by omega)
      have hk2 := ih (k + 2) (by omega)
      have hX_deg : ((1 - Polynomial.X : Polynomial ℝ) * B231 k).natDegree = k / 3 + 1 := by
        have h1X : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := by
          intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
        have hBk : B231 k ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hk; exact lt_irrefl 0 hk.2.1
        rw [Polynomial.natDegree_mul h1X hBk, hk.1]
        have hdeg1X : (1 - Polynomial.X : Polynomial ℝ).natDegree = 1 := by
          rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp,
            Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
        rw [hdeg1X, add_comm]
      have hX_lc : ((1 - Polynomial.X : Polynomial ℝ) * B231 k).leadingCoeff = -(B231 k).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul]
        have hlc1X : (1 - Polynomial.X : Polynomial ℝ).leadingCoeff = -1 := by
          rw [show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by simp,
            Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_sub_C]
        rw [hlc1X]; ring
      have h2_deg : (2 * B231 (k + 2)).natDegree = (k + 2) / 3 := by
        rw [show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) by rw [map_ofNat],
          Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), hk2.1]
      have h2_lc : (2 * B231 (k + 2)).leadingCoeff = 2 * (B231 (k + 2)).leadingCoeff := by
        rw [show (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) by rw [map_ofNat], Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hev0 : 0 < (B231 (k + 3)).eval 0 := by
        rw [B231_eq_B312, B312_rec_sum (n := k + 2) (by omega)]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero,
          show k + 2 - 1 = k + 1 by omega]
        rw [← B231_eq_B312, ← B231_eq_B312]
        linarith [(ih (k + 2) (by omega)).2.2, (ih (k + 1) (by omega)).2.2]
      have hdeg_eq : (k + 3) / 3 = k / 3 + 1 := by omega
      by_cases hlt : (k + 2) / 3 < k / 3 + 1
      · have hdeg : (B231 (k + 3)).natDegree = k / 3 + 1 := by
          rw [hrec, sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
          · rw [Polynomial.natDegree_neg, hX_deg]
          · rw [Polynomial.natDegree_neg, h2_deg, hX_deg]; exact hlt
        have hlc : 0 < (B231 (k + 3)).leadingCoeff := by
          rw [hrec, sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt]
          · rw [Polynomial.leadingCoeff_neg, hX_lc]; linarith [hk.2.1]
          · have hne : -((1 - Polynomial.X) * B231 k) ≠ 0 := by
              intro h0; rw [neg_eq_zero] at h0; rw [h0, Polynomial.leadingCoeff_zero] at hX_lc; linarith [hk.2.1]
            exact Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_neg, h2_deg, hX_deg]; exact hlt)
        exact ⟨by omega, hlc, hev0⟩
      · have heq : (k + 2) / 3 = k / 3 + 1 := by omega
        have hlc_pos : 0 < (2 * B231 (k + 2)).leadingCoeff + (-((1 - Polynomial.X) * B231 k)).leadingCoeff := by
          rw [h2_lc, Polynomial.leadingCoeff_neg, hX_lc]; linarith [hk.2.1, hk2.2.1]
        have hcoeff_pos : 0 < (B231 (k + 3)).coeff (k / 3 + 1) := by
          rw [hrec, sub_eq_add_neg, Polynomial.coeff_add]
          have hc1 : (2 * B231 (k + 2)).coeff (k / 3 + 1) = (2 * B231 (k + 2)).leadingCoeff := by
            rw [← heq, ← h2_deg, Polynomial.coeff_natDegree]
          have hc2 : (-((1 - Polynomial.X) * B231 k)).coeff (k / 3 + 1) =
              (-((1 - Polynomial.X) * B231 k)).leadingCoeff := by
            rw [← hX_deg, ← Polynomial.natDegree_neg, Polynomial.coeff_natDegree]
          rw [hc1, hc2]; exact hlc_pos
        have hdeg_le : (B231 (k + 3)).natDegree ≤ k / 3 + 1 := by
          rw [hrec, sub_eq_add_neg]
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          rw [Polynomial.natDegree_neg, h2_deg, hX_deg, heq, max_self]
        have hdeg_ge : k / 3 + 1 ≤ (B231 (k + 3)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero hcoeff_pos.ne'
        have hdeg : (B231 (k + 3)).natDegree = k / 3 + 1 := le_antisymm hdeg_le hdeg_ge
        refine ⟨by omega, ?_, hev0⟩
        rw [Polynomial.leadingCoeff, hdeg]; exact hcoeff_pos

/-! ### 2. Depressed-Cubic Closed Form, Phase Range & Exact Bernstein Witness (`e_B² + e_D² < 1`) -/

/-- Positive real root scale `r_0(θ) = (4 cos²θ - 1) / 2 ∈ (0, 3/2)` on `θ ∈ (0, π/3)`. -/
noncomputable def r0_231 (θ : ℝ) : ℝ := (4 * Real.cos θ ^ 2 - 1) / 2

/-- Complex branch-point modulus `R(θ) = r_0(θ) / (2 cos θ) > 0` on `θ ∈ (0, π/3)`. -/
noncomputable def R231 (θ : ℝ) : ℝ := r0_231 θ / (2 * Real.cos θ)

/-- Upper-half-plane complex root `z_c(θ) = R(θ) e^{iθ}` of `1 - 2 z + s(θ) z³ = 0`. -/
noncomputable def zc231 (θ : ℝ) : ℂ := (R231 θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Parameter `s(θ) = (2 r_0(θ) + 1) / r_0(θ)³ = 1 / (2 R(θ)³ cos θ) > 32/27` on `θ ∈ (0, π/3)`. -/
noncomputable def s231 (θ : ℝ) : ℝ := (2 * r0_231 θ + 1) / (r0_231 θ) ^ 3

/-- Negative evaluation coordinate `t(θ) = 1 - s(θ) ∈ (-∞, -5/27)` on `θ ∈ (0, π/3)`. -/
noncomputable def t231 (θ : ℝ) : ℝ := 1 - s231 θ

/-- Complex partial-fraction coefficient `c_cpx(θ) = (1 - z_c(θ)) / (3 - 4 z_c(θ))`. -/
noncomputable def cCpx231 (θ : ℝ) : ℂ := (1 - zc231 θ) / (3 - 4 * zc231 θ)

/-- Real partial-fraction coefficient `c_real(θ) = (1 + r_0(θ)) / (3 + 4 r_0(θ))`. -/
noncomputable def cReal231 (θ : ℝ) : ℝ := (1 + r0_231 θ) / (3 + 4 * r0_231 θ)

/-- Oscillatory phase `Ψ_n(θ) = n θ - arg(c_cpx(θ))`. -/
noncomputable def Psi231 (n : ℕ) (θ : ℝ) : ℝ := (n : ℝ) * θ - Complex.arg (cCpx231 θ)

theorem cos_mem_Ioo_231 {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    1 / 2 < Real.cos θ ∧ Real.cos θ < 1 := by
  have h1 : Real.cos (Real.pi / 3) < Real.cos θ :=
    Real.strictAntiOn_cos ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
  have h2 : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
      ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
  rw [Real.cos_pi_div_three] at h1; rw [Real.cos_zero] at h2
  exact ⟨h1, h2⟩

theorem sin_pos_231 {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

theorem r0_231_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    0 < r0_231 θ ∧ r0_231 θ < 3 / 2 := by
  rcases cos_mem_Ioo_231 hθ with ⟨hc1, hc2⟩
  unfold r0_231; constructor <;> nlinarith only [hc1, hc2]

theorem R231_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) : 0 < R231 θ :=
  div_pos (r0_231_mem_Ioo hθ).1 (by linarith [(cos_mem_Ioo_231 hθ).1])

theorem zc231_ne_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) : zc231 θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (R231_pos hθ).ne') (Complex.exp_ne_zero _)

theorem zc231_re_im (θ : ℝ) :
    (zc231 θ).re = R231 θ * Real.cos θ ∧ (zc231 θ).im = R231 θ * Real.sin θ := by
  unfold zc231
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_add]

theorem R231_mul_cos (θ : ℝ) {hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)} :
    2 * R231 θ * Real.cos θ = r0_231 θ := by
  unfold R231; have hc := (by linarith [(cos_mem_Ioo_231 hθ).1] : Real.cos θ ≠ 0); field_simp [hc]

theorem R231_sq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    (R231 θ) ^ 2 = (r0_231 θ) ^ 2 / (2 * r0_231 θ + 1) := by
  unfold R231 r0_231
  have hc : Real.cos θ ≠ 0 := by linarith [(cos_mem_Ioo_231 hθ).1]
  have h4 : 2 * ((4 * Real.cos θ ^ 2 - 1) / 2) + 1 = 4 * Real.cos θ ^ 2 := by ring
  rw [h4, div_pow, mul_pow]; norm_num

theorem s231_gt_32_div_27 {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    32 / 27 < s231 θ := by
  rcases r0_231_mem_Ioo hθ with ⟨hr0, hr1⟩
  unfold s231
  rw [div_lt_div_iff₀ (by norm_num) (pow_pos hr0 3)]
  have hfac : (2 * r0_231 θ + 1) * 27 - 32 * (r0_231 θ) ^ 3 =
      (3 - 2 * r0_231 θ) * (4 * r0_231 θ + 3) ^ 2 := by ring
  have hpos : 0 < (3 - 2 * r0_231 θ) * (4 * r0_231 θ + 3) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  linarith

theorem t231_lt {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) : t231 θ < -(5 / 27 : ℝ) := by
  unfold t231; linarith [s231_gt_32_div_27 hθ]

theorem t231_strictAntiOn : StrictAntiOn t231 (Set.Ioo (0 : ℝ) (Real.pi / 3)) := by
  intro a ha b hb hab
  unfold t231 s231
  have hcos : Real.cos b < Real.cos a :=
    Real.strictAntiOn_cos ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩
      ⟨hb.1.le, by linarith [hb.2, Real.pi_pos]⟩ hab
  have hr : r0_231 b < r0_231 a := by
    unfold r0_231; nlinarith only [hcos, (cos_mem_Ioo_231 ha).1, (cos_mem_Ioo_231 hb).1]
  have hra := (r0_231_mem_Ioo ha).1; have hrb := (r0_231_mem_Ioo hb).1
  have hs : (2 * r0_231 a + 1) / (r0_231 a) ^ 3 < (2 * r0_231 b + 1) / (r0_231 b) ^ 3 := by
    rw [div_lt_div_iff₀ (pow_pos hra 3) (pow_pos hrb 3)]
    have hdiff : (2 * r0_231 b + 1) * (r0_231 a) ^ 3 - (2 * r0_231 a + 1) * (r0_231 b) ^ 3 =
        (r0_231 a - r0_231 b) * (2 * r0_231 a * r0_231 b * (r0_231 a + r0_231 b) +
          (r0_231 a) ^ 2 + r0_231 a * r0_231 b + (r0_231 b) ^ 2) := by ring
    have hpos : 0 < (r0_231 a - r0_231 b) * (2 * r0_231 a * r0_231 b * (r0_231 a + r0_231 b) +
        (r0_231 a) ^ 2 + r0_231 a * r0_231 b + (r0_231 b) ^ 2) :=
      mul_pos (by linarith) (by positivity)
    linarith
  linarith

/-- Characteristic cubic equation for `z_c(θ)⁻¹` and `(-r_0(θ))⁻¹`. -/
theorem zc231_inv_cubic {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    (zc231 θ)⁻¹ ^ 3 = 2 * (zc231 θ)⁻¹ ^ 2 - (s231 θ : ℂ) ∧
    (-(r0_231 θ))⁻¹ ^ 3 = 2 * (-(r0_231 θ))⁻¹ ^ 2 - s231 θ := by
  have hr0 := (r0_231_mem_Ioo hθ).1
  have hc := (cos_mem_Ioo_231 hθ).1
  have hreal : (-(r0_231 θ))⁻¹ ^ 3 = 2 * (-(r0_231 θ))⁻¹ ^ 2 - s231 θ := by
    unfold s231; field_simp [hr0.ne']; ring
  refine ⟨?_, hreal⟩
  have hquad : (zc231 θ) ^ 2 - (r0_231 θ : ℂ) * zc231 θ + ((R231 θ) ^ 2 : ℝ) = 0 := by
    have hre := (zc231_re_im θ).1; have him := (zc231_re_im θ).2
    have hRcos : 2 * R231 θ * Real.cos θ = r0_231 θ := R231_mul_cos θ (hθ := hθ)
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero, hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      linear_combination -(R231 θ) ^ 2 * hsc + (R231 θ * Real.cos θ) * hRcos
    · simp only [Complex.add_im, Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero, hre, him]
      linear_combination (R231 θ * Real.sin θ) * hRcos
  have hs_eq : s231 θ * (R231 θ) ^ 2 * r0_231 θ = 1 := by
    unfold s231; rw [R231_sq hθ]
    have h2r : 2 * r0_231 θ + 1 ≠ 0 := by linarith
    field_simp [hr0.ne', h2r]
  have hcubic : 1 - 2 * zc231 θ + (s231 θ : ℂ) * (zc231 θ) ^ 3 = 0 := by
    have hs_C : (s231 θ : ℂ) * ((R231 θ) ^ 2 : ℝ) * (r0_231 θ : ℂ) = 1 := by exact_mod_cast hs_eq
    have h1 : (s231 θ : ℂ) * (zc231 θ + (r0_231 θ : ℂ)) *
        ((zc231 θ) ^ 2 - (r0_231 θ : ℂ) * zc231 θ + ((R231 θ) ^ 2 : ℝ)) = 0 := by rw [hquad, mul_zero]
    have h2 : (s231 θ : ℂ) * (zc231 θ) ^ 3 + (s231 θ : ℂ) * ((R231 θ) ^ 2 - (r0_231 θ) ^ 2 : ℝ) * zc231 θ +
        (s231 θ : ℂ) * ((R231 θ) ^ 2 : ℝ) * (r0_231 θ : ℂ) = 0 := by
      have hcast : (((R231 θ) ^ 2 - (r0_231 θ) ^ 2 : ℝ) : ℂ) = ((R231 θ) ^ 2 : ℝ) - (r0_231 θ : ℂ) ^ 2 := by
        push_cast; rfl
      rw [hcast]; linear_combination h1
    have hcoef : s231 θ * ((R231 θ) ^ 2 - (r0_231 θ) ^ 2) = -2 := by
      unfold s231; rw [R231_sq hθ]
      have h2r : 2 * r0_231 θ + 1 ≠ 0 := by linarith
      field_simp [hr0.ne', h2r]; ring
    have hcoefC : (s231 θ : ℂ) * ((R231 θ) ^ 2 - (r0_231 θ) ^ 2 : ℝ) = -2 := by exact_mod_cast hcoef
    rw [hcoefC, hs_C] at h2; linear_combination h2
  have hz := zc231_ne_zero hθ
  have hmul := congrArg (· * (zc231 θ)⁻¹ ^ 3) hcubic
  simp only [zero_mul] at hmul
  have h1 : (1 - 2 * zc231 θ + (s231 θ : ℂ) * (zc231 θ) ^ 3) * (zc231 θ)⁻¹ ^ 3 =
      (zc231 θ)⁻¹ ^ 3 - 2 * (zc231 θ)⁻¹ ^ 2 + (s231 θ : ℂ) := by
    rw [inv_pow]; field_simp [hz]
  rw [h1] at hmul; linear_combination hmul

/-- Exact norm squared and 1st-quadrant sign of `cCpx231 θ`. -/
theorem cCpx231_props {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    3 - 4 * zc231 θ ≠ 0 ∧
    0 < (cCpx231 θ).re ∧ 0 < (cCpx231 θ).im ∧
    0 < Complex.arg (cCpx231 θ) ∧ Complex.arg (cCpx231 θ) < Real.pi / 2 ∧
    ‖cCpx231 θ‖ ^ 2 = (1 + r0_231 θ - (r0_231 θ) ^ 2) / ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ)) := by
  rcases r0_231_mem_Ioo hθ with ⟨hr0, hr1⟩
  have hre := (zc231_re_im θ).1; have him := (zc231_re_im θ).2
  have hRcos : 2 * R231 θ * Real.cos θ = r0_231 θ := R231_mul_cos θ (hθ := hθ)
  have hR2 : (R231 θ) ^ 2 = (r0_231 θ) ^ 2 / (2 * r0_231 θ + 1) := R231_sq hθ
  have h2r : 0 < 2 * r0_231 θ + 1 := by linarith
  have hnsq_z : (zc231 θ).re ^ 2 + (zc231 θ).im ^ 2 = (R231 θ) ^ 2 := by
    rw [hre, him]; have := Real.sin_sq_add_cos_sq θ; nlinarith only [this]
  have hnsq_num : Complex.normSq (1 - zc231 θ) = (1 + r0_231 θ - (r0_231 θ) ^ 2) / (2 * r0_231 θ + 1) := by
    rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    have h1 : (1 - (zc231 θ).re) ^ 2 + (-(zc231 θ).im) ^ 2 = 1 - 2 * (zc231 θ).re + ((zc231 θ).re ^ 2 + (zc231 θ).im ^ 2) := by ring
    rw [← sq, ← sq, h1, hnsq_z, hre, hR2]
    have : 2 * (R231 θ * Real.cos θ) = r0_231 θ := by linarith
    rw [this]; field_simp [h2r.ne']; ring
  have hnsq_den : Complex.normSq (3 - 4 * zc231 θ) =
      (3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ) / (2 * r0_231 θ + 1) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    have h1 : (3 - 4 * (zc231 θ).re) ^ 2 + (-(4 * (zc231 θ).im)) ^ 2 =
        9 - 24 * (zc231 θ).re + 16 * ((zc231 θ).re ^ 2 + (zc231 θ).im ^ 2) := by ring
    rw [← sq, ← sq, h1, hnsq_z, hre, hR2]
    have : 24 * (R231 θ * Real.cos θ) = 12 * r0_231 θ := by linarith
    rw [this]; field_simp [h2r.ne']; ring
  have hden_pos : 0 < Complex.normSq (3 - 4 * zc231 θ) := by
    rw [hnsq_den]; exact div_pos (mul_pos (by linarith) (by linarith)) h2r
  have hden_ne : 3 - 4 * zc231 θ ≠ 0 := Complex.normSq_pos.mp hden_pos
  have hre_c : (cCpx231 θ).re =
      ((3 - 2 * r0_231 θ) * (3 * r0_231 θ + 2) / (2 * (2 * r0_231 θ + 1))) / Complex.normSq (3 - 4 * zc231 θ) := by
    unfold cCpx231; rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    have h1 : (1 - (zc231 θ).re) * (3 - 4 * (zc231 θ).re) + -(zc231 θ).im * -(4 * (zc231 θ).im) =
        3 - 7 * (zc231 θ).re + 4 * ((zc231 θ).re ^ 2 + (zc231 θ).im ^ 2) := by ring
    rw [h1, hnsq_z, hre, hR2]
    have : 7 * (R231 θ * Real.cos θ) = (7 / 2 : ℝ) * r0_231 θ := by linarith
    rw [this]; field_simp [h2r.ne']; ring
  have him_c : (cCpx231 θ).im = (R231 θ * Real.sin θ) / Complex.normSq (3 - 4 * zc231 θ) := by
    unfold cCpx231; rw [Complex.div_im, ← sub_div]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    rw [him]; ring
  have hre_pos : 0 < (cCpx231 θ).re := by
    rw [hre_c]; exact div_pos (div_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hden_pos
  have him_pos : 0 < (cCpx231 θ).im := by
    rw [him_c]; exact div_pos (mul_pos (R231_pos hθ) (sin_pos_231 hθ)) hden_pos
  have harg1 : 0 < Complex.arg (cCpx231 θ) := by
    have hnn : 0 ≤ Complex.arg (cCpx231 θ) := Complex.arg_nonneg_iff.mpr him_pos.le
    refine lt_of_le_of_ne hnn fun heq => ?_
    have hs := Complex.sin_arg (cCpx231 θ)
    rw [← heq, Real.sin_zero] at hs
    have hnorm_pos : 0 < ‖cCpx231 θ‖ := norm_pos_iff.mpr (by
      intro h0; rw [h0, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos)
    have hdiv_pos : 0 < (cCpx231 θ).im / ‖cCpx231 θ‖ := div_pos him_pos hnorm_pos
    linarith
  have harg2 : Complex.arg (cCpx231 θ) < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))).2
  have hnorm_sq : ‖cCpx231 θ‖ ^ 2 = (1 + r0_231 θ - (r0_231 θ) ^ 2) / ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ)) := by
    unfold cCpx231
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, hnsq_num, hnsq_den]
    field_simp [h2r.ne', (by linarith : 3 - 2 * r0_231 θ ≠ 0), (by linarith : 3 + 4 * r0_231 θ ≠ 0)]
  exact ⟨hden_ne, hre_pos, him_pos, harg1, harg2, hnorm_sq⟩

/-- Exact partial-fraction closed form for `B231 n` at `t231 θ` (`∀ n : ℕ, θ ∈ (0, π/3)`). -/
theorem B231_eval_t231 (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    (B231 n).eval (t231 θ) =
      2 * (cCpx231 θ * (zc231 θ)⁻¹ ^ n).re + cReal231 θ * (-(r0_231 θ))⁻¹ ^ n := by
  have hr0 := (r0_231_mem_Ioo hθ).1; have hr1 := (r0_231_mem_Ioo hθ).2
  have h2r : (0 : ℝ) < 2 * r0_231 θ + 1 := by linarith
  have hre := (zc231_re_im θ).1; have him := (zc231_re_im θ).2
  have hRcos : 2 * R231 θ * Real.cos θ = r0_231 θ := R231_mul_cos θ (hθ := hθ)
  have hR2 : (R231 θ) ^ 2 = (r0_231 θ) ^ 2 / (2 * r0_231 θ + 1) := R231_sq hθ
  have hnsq_z : Complex.normSq (zc231 θ) = (R231 θ) ^ 2 := by
    rw [Complex.normSq_apply, hre, him]; have := Real.sin_sq_add_cos_sq θ; nlinarith only [this]
  have hnsq_den : Complex.normSq (3 - 4 * zc231 θ) =
      (3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ) / (2 * r0_231 θ + 1) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    have h1 : (3 - 4 * (zc231 θ).re) ^ 2 + (-(4 * (zc231 θ).im)) ^ 2 =
        9 - 24 * (zc231 θ).re + 16 * ((zc231 θ).re ^ 2 + (zc231 θ).im ^ 2) := by ring
    rw [← sq, ← sq, h1, show (zc231 θ).re ^ 2 + (zc231 θ).im ^ 2 = (R231 θ) ^ 2 by
      rw [sq, sq, ← Complex.normSq_apply, hnsq_z], hre, hR2]
    have : 24 * (R231 θ * Real.cos θ) = 12 * r0_231 θ := by linarith
    rw [this]; field_simp [h2r.ne']; ring
  have hre_c : (cCpx231 θ).re = (3 * r0_231 θ + 2) / (2 * (3 + 4 * r0_231 θ)) := by
    unfold cCpx231; rw [Complex.div_re, ← add_div, hnsq_den]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    have h1 : (1 - (zc231 θ).re) * (3 - 4 * (zc231 θ).re) + -(zc231 θ).im * -(4 * (zc231 θ).im) =
        3 - 7 * (zc231 θ).re + 4 * ((zc231 θ).re ^ 2 + (zc231 θ).im ^ 2) := by ring
    rw [h1, show (zc231 θ).re ^ 2 + (zc231 θ).im ^ 2 = (R231 θ) ^ 2 by
      rw [sq, sq, ← Complex.normSq_apply, hnsq_z], hre, hR2]
    have : 7 * (R231 θ * Real.cos θ) = (7 / 2 : ℝ) * r0_231 θ := by linarith
    rw [this]; field_simp [h2r.ne', (by linarith : 3 - 2 * r0_231 θ ≠ 0), (by linarith : 3 + 4 * r0_231 θ ≠ 0)]; ring
  have him_c : (cCpx231 θ).im = (R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ)) := by
    unfold cCpx231; rw [Complex.div_im, ← sub_div, hnsq_den]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    rw [him]; field_simp [h2r.ne', (by linarith : 3 - 2 * r0_231 θ ≠ 0), (by linarith : 3 + 4 * r0_231 θ ≠ 0)]; ring
  have hinv_re : ((zc231 θ)⁻¹).re = (2 * r0_231 θ + 1) / (2 * r0_231 θ) := by
    rw [Complex.inv_re, hnsq_z, hre, hR2]
    have : R231 θ * Real.cos θ = r0_231 θ / 2 := by linarith
    rw [this]; field_simp [hr0.ne', h2r.ne']
  have hinv_im : ((zc231 θ)⁻¹).im = -(R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / (r0_231 θ) ^ 2 := by
    rw [Complex.inv_im, hnsq_z, him, hR2]; field_simp [hr0.ne', h2r.ne']
  have hRsin2 : (R231 θ * Real.sin θ) ^ 2 = (r0_231 θ) ^ 2 * (3 - 2 * r0_231 θ) / (4 * (2 * r0_231 θ + 1)) := by
    rw [mul_pow, hR2]
    have hsin2 : Real.sin θ ^ 2 = (3 - 2 * r0_231 θ) / 4 := by
      unfold r0_231; have := Real.sin_sq_add_cos_sq θ; linarith
    rw [hsin2]; field_simp [h2r.ne']
  have h32_pos : 0 < 3 - 2 * r0_231 θ := by linarith
  have h34_pos : 0 < 3 + 4 * r0_231 θ := by linarith
  have h32_ne : 3 - 2 * r0_231 θ ≠ 0 := h32_pos.ne'
  have h34_ne : 3 + 4 * r0_231 θ ≠ 0 := h34_pos.ne'
  have hr0_ne : r0_231 θ ≠ 0 := hr0.ne'
  have h2r_ne : 2 * r0_231 θ + 1 ≠ 0 := h2r.ne'
  have hbase0 : 2 * (cCpx231 θ).re + cReal231 θ = 1 := by
    rw [hre_c]; unfold cReal231; field_simp; ring
  have hbase1 : 2 * (cCpx231 θ * (zc231 θ)⁻¹).re + cReal231 θ * (-(r0_231 θ))⁻¹ = 1 := by
    rw [Complex.mul_re, hre_c, him_c, hinv_re, hinv_im]; unfold cReal231
    have hprod : ((R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ))) *
        (-(R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / (r0_231 θ) ^ 2) =
        -(2 * r0_231 θ + 1) / (4 * (3 + 4 * r0_231 θ)) := by
      have hrew : ((R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ))) *
          (-(R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / (r0_231 θ) ^ 2) =
          -((R231 θ * Real.sin θ) ^ 2) * (2 * r0_231 θ + 1) ^ 2 /
            ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ) * (r0_231 θ) ^ 2) := by
        rw [div_mul_div_comm]; congr 1; ring
      rw [hrew, hRsin2, ← neg_div, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [hprod]; field_simp; ring
  have hbase2 : 2 * (cCpx231 θ * (zc231 θ)⁻¹ ^ 2).re + cReal231 θ * (-(r0_231 θ))⁻¹ ^ 2 = 2 := by
    have hsq_inv : ((zc231 θ)⁻¹ ^ 2).re = (2 * r0_231 θ + 1) * (2 * r0_231 θ - 1) / (2 * (r0_231 θ) ^ 2) ∧
        ((zc231 θ)⁻¹ ^ 2).im = -(R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) ^ 2 / (r0_231 θ) ^ 3 := by
      rw [sq, Complex.mul_re, Complex.mul_im, hinv_re, hinv_im]
      constructor
      · have hrew : (-(R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / (r0_231 θ) ^ 2) *
            (-(R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / (r0_231 θ) ^ 2) =
            (R231 θ * Real.sin θ) ^ 2 * (2 * r0_231 θ + 1) ^ 2 / (r0_231 θ) ^ 4 := by
          rw [div_mul_div_comm]; congr 1 <;> ring
        rw [hrew, hRsin2]; field_simp; ring
      · field_simp; ring
    rw [Complex.mul_re, hre_c, him_c, hsq_inv.1, hsq_inv.2]; unfold cReal231
    have hprod : ((R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ))) *
        (-(R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) ^ 2 / (r0_231 θ) ^ 3) =
        -(2 * r0_231 θ + 1) ^ 2 / (4 * r0_231 θ * (3 + 4 * r0_231 θ)) := by
      have hrew : ((R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) / ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ))) *
          (-(R231 θ * Real.sin θ) * (2 * r0_231 θ + 1) ^ 2 / (r0_231 θ) ^ 3) =
          -((R231 θ * Real.sin θ) ^ 2) * (2 * r0_231 θ + 1) ^ 3 /
            ((3 - 2 * r0_231 θ) * (3 + 4 * r0_231 θ) * (r0_231 θ) ^ 3) := by
        rw [div_mul_div_comm]; congr 1; ring
      rw [hrew, hRsin2, ← neg_div, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [hprod]; field_simp; ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [B231_zero]; simpa using hbase0.symm
    | 1 => rw [B231_one]; simpa using hbase1.symm
    | 2 => rw [B231_two]; simpa using hbase2.symm
    | k + 3 =>
      rw [B231_rec_3 k, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat,
        ih (k + 2) (by omega), ih k (by omega)]
      have h1t : 1 - t231 θ = s231 θ := by unfold t231; ring
      rw [h1t]
      rcases zc231_inv_cubic hθ with ⟨hcC, hcR⟩
      have hC_step : cCpx231 θ * (zc231 θ)⁻¹ ^ (k + 3) =
          2 * (cCpx231 θ * (zc231 θ)⁻¹ ^ (k + 2)) - (s231 θ : ℂ) * (cCpx231 θ * (zc231 θ)⁻¹ ^ k) := by
        rw [pow_add, pow_add, hcC]; ring
      have hR_step : cReal231 θ * (-(r0_231 θ))⁻¹ ^ (k + 3) =
          2 * (cReal231 θ * (-(r0_231 θ))⁻¹ ^ (k + 2)) - s231 θ * (cReal231 θ * (-(r0_231 θ))⁻¹ ^ k) := by
        rw [pow_add, pow_add, hcR]; ring
      have hre_step : (cCpx231 θ * (zc231 θ)⁻¹ ^ (k + 3)).re =
          2 * (cCpx231 θ * (zc231 θ)⁻¹ ^ (k + 2)).re - s231 θ * (cCpx231 θ * (zc231 θ)⁻¹ ^ k).re := by
        rw [hC_step, Complex.sub_re, Complex.re_ofReal_mul]
        have h2 : (2 * (cCpx231 θ * (zc231 θ)⁻¹ ^ (k + 2))).re =
            2 * (cCpx231 θ * (zc231 θ)⁻¹ ^ (k + 2)).re := by simp
        rw [h2]
      linarith [hre_step, hR_step]

/-- Trigonometric polar form of `B231 n (t231 θ)` and its 90° interlacing operator. -/
theorem B231_polar_and_op (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    (B231 n).eval (t231 θ) =
      2 * ‖cCpx231 θ‖ * (R231 θ)⁻¹ ^ n * Real.cos (Psi231 n θ) +
        cReal231 θ * (-(r0_231 θ))⁻¹ ^ n ∧
    (R231 θ * (B231 (n + 1)).eval (t231 θ) - Real.cos θ * (B231 n).eval (t231 θ)) / Real.sin θ =
      -(2 * ‖cCpx231 θ‖ * (R231 θ)⁻¹ ^ n * Real.sin (Psi231 n θ)) -
        cReal231 θ * (-(r0_231 θ))⁻¹ ^ n * ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ) := by
  have hpol : ∀ m : ℕ, (cCpx231 θ * (zc231 θ)⁻¹ ^ m).re =
      ‖cCpx231 θ‖ * (R231 θ)⁻¹ ^ m * Real.cos (Psi231 m θ) := by
    intro m
    have hzc_inv : (zc231 θ)⁻¹ ^ m = ((R231 θ)⁻¹ ^ m : ℝ) * Complex.exp (-((m : ℝ) * θ : ℝ) * Complex.I) := by
      unfold zc231
      rw [mul_inv, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
      push_cast; congr 2; ring
    have hc_pol := (Complex.norm_mul_exp_arg_mul_I (cCpx231 θ)).symm
    have hprod : cCpx231 θ * (zc231 θ)⁻¹ ^ m =
        ((‖cCpx231 θ‖ * (R231 θ)⁻¹ ^ m : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (cCpx231 θ) - (m : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hc_pol, hzc_inv]
      push_cast
      have h1 : (‖cCpx231 θ‖ : ℂ) * Complex.exp ((Complex.arg (cCpx231 θ) : ℂ) * Complex.I) *
          (((R231 θ)⁻¹ : ℂ) ^ m * Complex.exp (-((m : ℂ) * (θ : ℂ)) * Complex.I)) =
          ((‖cCpx231 θ‖ : ℂ) * ((R231 θ)⁻¹ : ℂ) ^ m) *
            (Complex.exp ((Complex.arg (cCpx231 θ) : ℂ) * Complex.I) *
              Complex.exp (-((m : ℂ) * (θ : ℂ)) * Complex.I)) := by ring
      rw [h1, ← Complex.exp_add]; congr 2; ring
    rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero]
    have hang : Complex.arg (cCpx231 θ) - (m : ℝ) * θ = -Psi231 m θ := by unfold Psi231; ring
    rw [hang, Real.cos_neg]; ring
  have h1 : (B231 n).eval (t231 θ) =
      2 * ‖cCpx231 θ‖ * (R231 θ)⁻¹ ^ n * Real.cos (Psi231 n θ) +
        cReal231 θ * (-(r0_231 θ))⁻¹ ^ n := by
    rw [B231_eval_t231 n hθ, hpol n]; ring
  have h2 : (B231 (n + 1)).eval (t231 θ) =
      2 * ‖cCpx231 θ‖ * (R231 θ)⁻¹ ^ (n + 1) * Real.cos (Psi231 n θ + θ) +
        cReal231 θ * (-(r0_231 θ))⁻¹ ^ (n + 1) := by
    rw [B231_eval_t231 (n + 1) hθ, hpol (n + 1)]
    have hpsi : Psi231 (n + 1) θ = Psi231 n θ + θ := by unfold Psi231; push_cast; ring
    rw [hpsi]; ring
  refine ⟨h1, ?_⟩
  rw [h1, h2, pow_succ, pow_succ, Real.cos_add]
  have hR := (R231_pos hθ).ne'; have hsin := (sin_pos_231 hθ).ne'; have hr0 := (r0_231_mem_Ioo hθ).1.ne'
  field_simp [hR, hsin, hr0]; ring

/-- **Exact 1-Line Bernstein Witness (`e_B² + e_D² < 1` for ALL `n ≥ 2` and ALL `θ ∈ (0, π/3)`):**
    Zero numerical margin loss as `θ → (π/3)⁻`! -/
theorem eB_sq_add_eD_sq_lt_one {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) :
    let eB231 : ℝ := (cReal231 θ / (2 * ‖cCpx231 θ‖)) * (R231 θ / r0_231 θ) ^ n
    let eD231 : ℝ := eB231 * ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ)
    eB231 ^ 2 + eD231 ^ 2 < 1 := by
  intro eB231 eD231
  rcases r0_231_mem_Ioo hθ with ⟨hr0, hr1⟩
  have h2r : 0 < 2 * r0_231 θ + 1 := by linarith
  have hc_props := cCpx231_props hθ
  have h1r : 0 < 1 + r0_231 θ - (r0_231 θ) ^ 2 := by nlinarith only [hr0, hr1]
  have hnc_pos : 0 < ‖cCpx231 θ‖ ^ 2 := by
    rw [hc_props.2.2.2.2.2]; exact div_pos h1r (mul_pos (by linarith) (by linarith))
  have hcos2 : 4 * Real.cos θ ^ 2 = 2 * r0_231 θ + 1 := by unfold r0_231; ring
  have hsin2 : 4 * Real.sin θ ^ 2 = 3 - 2 * r0_231 θ := by
    have := Real.sin_sq_add_cos_sq θ; linarith
  have hRr2 : (R231 θ / r0_231 θ) ^ 2 = (2 * r0_231 θ + 1)⁻¹ := by
    rw [div_pow, R231_sq hθ]; field_simp [hr0.ne', h2r.ne']
  have hRr_pow : ((R231 θ / r0_231 θ) ^ n) ^ 2 = ((2 * r0_231 θ + 1) ^ n)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, hRr2, inv_pow]
  have hw_sq : 1 + ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ) ^ 2 =
      4 * (3 + 4 * r0_231 θ) / ((2 * r0_231 θ + 1) * (3 - 2 * r0_231 θ)) := by
    have hRdiv : R231 θ / r0_231 θ = (2 * Real.cos θ)⁻¹ := by
      unfold R231; field_simp [hr0.ne', (by linarith [(cos_mem_Ioo_231 hθ).1] : Real.cos θ ≠ 0)]
    rw [hRdiv, div_pow, one_add_div (sq_pos_of_pos (sin_pos_231 hθ)).ne']
    have hnum : Real.sin θ ^ 2 + ((2 * Real.cos θ)⁻¹ + Real.cos θ) ^ 2 =
        (3 + 4 * r0_231 θ) / (2 * r0_231 θ + 1) := by
      have hc_ne : Real.cos θ ≠ 0 := by linarith [(cos_mem_Ioo_231 hθ).1]
      have h2r_ne : 2 * r0_231 θ + 1 ≠ 0 := h2r.ne'
      have hsc := Real.sin_sq_add_cos_sq θ
      field_simp
      linear_combination (4 * Real.cos θ ^ 2 * (2 * r0_231 θ + 1)) * hsc - hcos2
    rw [hnum]
    have h32_pos : 0 < 3 - 2 * r0_231 θ := by linarith
    have hsin_pos : 0 < Real.sin θ := sin_pos_231 hθ
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -((3 + 4 * r0_231 θ) * (2 * r0_231 θ + 1)) * hsin2
  have hid : eB231 ^ 2 + eD231 ^ 2 =
      (1 + r0_231 θ) ^ 2 / ((2 * r0_231 θ + 1) ^ (n + 1) * (1 + r0_231 θ - (r0_231 θ) ^ 2)) := by
    have hfac : eB231 ^ 2 + eD231 ^ 2 = eB231 ^ 2 * (1 + ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ) ^ 2) := by
      dsimp only [eD231]; ring
    rw [hfac, hw_sq]
    dsimp only [eB231]
    rw [mul_pow, div_pow, mul_pow, hRr_pow, hc_props.2.2.2.2.2]
    unfold cReal231
    rw [div_pow, pow_succ]
    set t32 : ℝ := 3 - 2 * r0_231 θ
    have ht32 : 0 < t32 := by dsimp only [t32]; linarith
    have h34_pos : 0 < 3 + 4 * r0_231 θ := by linarith
    have hpow_pos : 0 < (2 * r0_231 θ + 1) ^ n := pow_pos h2r n
    field_simp; ring
  rw [hid, div_lt_one (mul_pos (pow_pos h2r (n + 1)) h1r)]
  have hpow3 : (2 * r0_231 θ + 1) ^ 3 ≤ (2 * r0_231 θ + 1) ^ (n + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hmul := mul_le_mul_of_nonneg_right hpow3 h1r.le
  set x : ℝ := 2 * r0_231 θ
  set y : ℝ := 3 - 2 * r0_231 θ
  have hx : 0 < x := by dsimp only [x]; linarith
  have hy : 0 < y := by dsimp only [y]; linarith
  have hbern : (2 * r0_231 θ + 1) ^ 3 * (1 + r0_231 θ - (r0_231 θ) ^ 2) - (1 + r0_231 θ) ^ 2 =
      (r0_231 θ / 162) * (13 * x ^ 4 + 283 * x ^ 3 * y + 267 * x ^ 2 * y ^ 2 +
        88 * x * y ^ 3 + 10 * y ^ 4) := by dsimp only [x, y]; ring
  have hpos : 0 < (r0_231 θ / 162) * (13 * x ^ 4 + 283 * x ^ 3 * y + 267 * x ^ 2 * y ^ 2 +
      88 * x * y ^ 3 + 10 * y ^ 4) := by positivity
  linarith

/-! ### 3. Phase Trapping & Complete Proof of `MainTheorem2Statement` -/

theorem cCpx231_continuousOn : ContinuousOn cCpx231 (Set.Ioo (0 : ℝ) (Real.pi / 3)) := by
  have hr0 : Continuous r0_231 := ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).div_const 2
  have hR : ContinuousOn R231 (Set.Ioo (0 : ℝ) (Real.pi / 3)) :=
    hr0.continuousOn.div (continuous_const.mul Real.continuous_cos).continuousOn
      (fun θ hθ => by linarith [(cos_mem_Ioo_231 hθ).1])
  have hzc : ContinuousOn zc231 (Set.Ioo (0 : ℝ) (Real.pi / 3)) :=
    (Complex.continuous_ofReal.continuousOn.comp hR (mapsTo_univ _ _)).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  exact (continuousOn_const.sub hzc).div (continuousOn_const.sub (continuousOn_const.mul hzc))
    (fun θ hθ => (cCpx231_props hθ).1)

theorem Psi231_continuousOn (n : ℕ) : ContinuousOn (Psi231 n) (Set.Ioo (0 : ℝ) (Real.pi / 3)) := by
  refine (continuous_const.mul continuous_id).continuousOn.sub ?_
  intro θ hθ
  have hsp : cCpx231 θ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (cCpx231_props hθ).2.1)
  exact (Complex.continuousAt_arg hsp).comp_continuousWithinAt (cCpx231_continuousOn θ hθ)

theorem arg_cCpx231_limits :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 3 ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) δ, Real.pi / 2 - ε < Complex.arg (cCpx231 θ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 3 ∧
      ∀ θ ∈ Set.Ioo (Real.pi / 3 - δ) (Real.pi / 3), Complex.arg (cCpx231 θ) < ε) := by
  have htan : ∀ {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)),
      Complex.arg (cCpx231 θ) = Real.arctan ((cCpx231 θ).im / (cCpx231 θ).re) := by
    intro θ hθ
    have hre := (cCpx231_props hθ).2.1
    have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
    rw [← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg]
  have hratio : ∀ {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)),
      (cCpx231 θ).im / (cCpx231 θ).re =
        (2 * R231 θ * Real.sin θ * (2 * r0_231 θ + 1)) / ((3 - 2 * r0_231 θ) * (3 * r0_231 θ + 2)) := by
    intro θ hθ
    rcases r0_231_mem_Ioo hθ with ⟨hr0, hr1⟩
    have h2r : 0 < 2 * r0_231 θ + 1 := by linarith
    have hre := (zc231_re_im θ).1; have him := (zc231_re_im θ).2
    have hRcos : 2 * R231 θ * Real.cos θ = r0_231 θ := R231_mul_cos θ (hθ := hθ)
    have hR2 : (R231 θ) ^ 2 = (r0_231 θ) ^ 2 / (2 * r0_231 θ + 1) := R231_sq hθ
    have hnsq_z : (zc231 θ).re ^ 2 + (zc231 θ).im ^ 2 = (R231 θ) ^ 2 := by
      rw [hre, him]; have := Real.sin_sq_add_cos_sq θ; nlinarith only [this]
    have hden_ne : Complex.normSq (3 - 4 * zc231 θ) ≠ 0 :=
      (Complex.normSq_pos.mpr (cCpx231_props hθ).1).ne'
    unfold cCpx231; rw [Complex.div_im, Complex.div_re, ← sub_div, ← add_div, div_div_div_cancel_right₀ hden_ne]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, zero_sub, add_zero]
    have hnum : -(zc231 θ).im * (3 - 4 * (zc231 θ).re) - (1 - (zc231 θ).re) * -(4 * (zc231 θ).im) =
        R231 θ * Real.sin θ := by rw [him]; ring
    have hden : (1 - (zc231 θ).re) * (3 - 4 * (zc231 θ).re) + -(zc231 θ).im * -(4 * (zc231 θ).im) =
        (3 - 2 * r0_231 θ) * (3 * r0_231 θ + 2) / (2 * (2 * r0_231 θ + 1)) := by
      have h1 : (1 - (zc231 θ).re) * (3 - 4 * (zc231 θ).re) + -(zc231 θ).im * -(4 * (zc231 θ).im) =
          3 - 7 * (zc231 θ).re + 4 * ((zc231 θ).re ^ 2 + (zc231 θ).im ^ 2) := by ring
      rw [h1, hnsq_z, hre, hR2]
      have : 7 * (R231 θ * Real.cos θ) = (7 / 2 : ℝ) * r0_231 θ := by linarith
      rw [this]; field_simp [h2r.ne']; ring
    rw [hnum, hden]
    field_simp [h2r.ne', (by linarith : 3 - 2 * r0_231 θ ≠ 0), (by linarith : 3 * r0_231 θ + 2 ≠ 0)]
  constructor
  · intro ε hε
    have hlim : Tendsto (fun θ : ℝ => Real.arctan ((cCpx231 θ).im / (cCpx231 θ).re))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
      have htop : Tendsto (fun θ : ℝ => (cCpx231 θ).im / (cCpx231 θ).re)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        -- On `θ ∈ (0, π/6)`: `r0 ≥ 1`, `R ≥ 1/2`, `3 - 2 r0 = 4 sin²θ`, so ratio `≥ 1 / (26 sin θ) → +∞`!
        have hsin_lim : Tendsto Real.sin (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (Real.continuous_sin.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 3)] with θ hθ
          exact sin_pos_231 hθ
        have hinv : Tendsto (fun θ : ℝ => (1 / 26 : ℝ) * (Real.sin θ)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          (tendsto_inv_nhdsGT_zero.comp hsin_lim).const_mul_atTop (by norm_num)
        refine tendsto_atTop_mono' _ ?_ hinv
        filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 6)] with θ hθ
        have hθ3 : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
        rw [hratio hθ3]
        have hc_lo : Real.sqrt 3 / 2 < Real.cos θ := by
          rw [← Real.cos_pi_div_six]
          exact Real.strictAntiOn_cos ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
        have hr0_lo : 1 ≤ r0_231 θ := by
          unfold r0_231
          have hsq : (3 / 4 : ℝ) < Real.cos θ ^ 2 := by
            have h1 : (Real.sqrt 3 / 2) ^ 2 < Real.cos θ ^ 2 :=
              sq_lt_sq' (by linarith [Real.sqrt_nonneg 3, (cos_mem_Ioo_231 hθ3).1]) hc_lo
            rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
          linarith
        have hR_lo : 1 / 2 ≤ R231 θ := by
          unfold R231; rw [le_div_iff₀ (by linarith [(cos_mem_Ioo_231 hθ3).1])]
          linarith [(cos_mem_Ioo_231 hθ3).2]
        have h32 : 3 - 2 * r0_231 θ = 4 * Real.sin θ ^ 2 := by
          unfold r0_231; have := Real.sin_sq_add_cos_sq θ; linarith
        have hsinp := sin_pos_231 hθ3
        have hr1 := (r0_231_mem_Ioo hθ3).2
        rw [h32, one_div, ← mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 3 ≤ 2 * R231 θ * (2 * r0_231 θ + 1) := by nlinarith only [hR_lo, hr0_lo]
        have h2 : 3 * r0_231 θ + 2 ≤ 13 / 2 := by linarith
        nlinarith only [h1, h2, hsinp, sq_pos_of_pos hsinp]
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htop
    have hev := hlim.eventually (lt_mem_nhds (by linarith : Real.pi / 2 - ε < Real.pi / 2))
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ0, hδ0, hball⟩
    refine ⟨min δ0 (Real.pi / 6), lt_min hδ0 (by linarith [Real.pi_pos]),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun θ hθ => ?_⟩
    have hθ3 : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) :=
      ⟨hθ.1, lt_trans hθ.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))⟩
    rw [htan hθ3]
    exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]; exact lt_of_lt_of_le hθ.2 (min_le_left _ _), hθ.1⟩
  · intro ε hε
    have hlim : Tendsto (fun θ : ℝ => Real.arctan ((cCpx231 θ).im / (cCpx231 θ).re))
        (nhdsWithin (Real.pi / 3) (Set.Iio (Real.pi / 3))) (nhds 0) := by
      have h0 : Tendsto (fun θ : ℝ => (cCpx231 θ).im / (cCpx231 θ).re)
          (nhdsWithin (Real.pi / 3) (Set.Iio (Real.pi / 3))) (nhds 0) := by
        have hr0_lim : Tendsto r0_231 (nhdsWithin (Real.pi / 3) (Set.Iio (Real.pi / 3))) (nhds 0) := by
          have hc : Continuous r0_231 := ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).div_const 2
          have hval : r0_231 (Real.pi / 3) = 0 := by unfold r0_231; rw [Real.cos_pi_div_three]; norm_num
          simpa [hval] using (hc.tendsto (Real.pi / 3)).mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' (a := fun θ => 4 * r0_231 θ) ?_ (by simpa using hr0_lim.const_mul 4)
        filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi / 6 < Real.pi / 3)] with θ hθ
        have hθ3 : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (cCpx231_props hθ3).2.2.1 (cCpx231_props hθ3).2.1), hratio hθ3]
        rcases r0_231_mem_Ioo hθ3 with ⟨hr0, hr1⟩
        have hc_lo := (cos_mem_Ioo_231 hθ3).1
        have hR_le : R231 θ ≤ r0_231 θ := by
          unfold R231; rw [div_le_iff₀ (by linarith)]; nlinarith only [hc_lo, hr0]
        have hr0_hi : r0_231 θ ≤ 1 := by
          have hc_hi : Real.cos θ < Real.sqrt 3 / 2 := by
            rw [← Real.cos_pi_div_six]
            exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
          unfold r0_231
          have hsq : Real.cos θ ^ 2 < 3 / 4 := by
            have h1 : Real.cos θ ^ 2 < (Real.sqrt 3 / 2) ^ 2 :=
              sq_lt_sq' (by linarith [Real.sqrt_nonneg 3, hc_lo]) hc_hi
            rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
          linarith
        rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
        have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
        have hden_ge : 2 ≤ (3 - 2 * r0_231 θ) * (3 * r0_231 θ + 2) := by nlinarith only [hr0, hr0_hi]
        have hnum_le : 2 * R231 θ * Real.sin θ * (2 * r0_231 θ + 1) ≤ 6 * r0_231 θ := by
          have h1 : R231 θ * Real.sin θ ≤ r0_231 θ := by nlinarith only [hR_le, hsin_le, sin_pos_231 hθ3, hr0]
          nlinarith only [h1, hr0, hr0_hi]
        nlinarith only [hden_ge, hnum_le, hr0]
      simpa [Real.arctan_zero, Function.comp_def] using ((Real.continuous_arctan.tendsto (0 : ℝ)).comp h0)
    have hev := hlim.eventually (gt_mem_nhds hε)
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ0, hδ0, hball⟩
    refine ⟨min δ0 (Real.pi / 6), lt_min hδ0 (by linarith [Real.pi_pos]),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun θ hθ => ?_⟩
    have hθ3 : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨by linarith [hθ.1, min_le_right δ0 (Real.pi / 6), Real.pi_pos], hθ.2⟩
    rw [htan hθ3]
    exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1, min_le_left δ0 (Real.pi / 6)], hθ.2⟩

private theorem B231_fence_sign {n : ℕ} (hn : 2 ≤ n) (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3)) (hPsi : Psi231 n θ = (j : ℝ) * Real.pi) :
    0 < (-1 : ℝ) ^ j * (B231 n).eval (t231 θ) := by
  have hpol := (B231_polar_and_op n hθ).1
  have heb_lt : |(cReal231 θ / (2 * ‖cCpx231 θ‖)) * (R231 θ / r0_231 θ) ^ n| < 1 := by
    have hsq := eB_sq_add_eD_sq_lt_one hn hθ
    dsimp only at hsq
    have hsq1 : ((cReal231 θ / (2 * ‖cCpx231 θ‖)) * (R231 θ / r0_231 θ) ^ n) ^ 2 < 1 := by
      nlinarith only [hsq, sq_nonneg ((cReal231 θ / (2 * ‖cCpx231 θ‖)) * (R231 θ / r0_231 θ) ^ n *
        ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ))]
    rw [← sq_abs] at hsq1; nlinarith only [hsq1, abs_nonneg ((cReal231 θ / (2 * ‖cCpx231 θ‖)) * (R231 θ / r0_231 θ) ^ n)]
  set Amp : ℝ := 2 * ‖cCpx231 θ‖ * (R231 θ)⁻¹ ^ n
  have hc_pos : 0 < ‖cCpx231 θ‖ := norm_pos_iff.mpr (by
    intro h0; have := (cCpx231_props hθ).2.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this)
  have hAmp : 0 < Amp := mul_pos (mul_pos (by norm_num) hc_pos) (pow_pos (inv_pos.mpr (R231_pos hθ)) n)
  have herr : |cReal231 θ * (-(r0_231 θ))⁻¹ ^ n| < Amp := by
    have hr0 := (r0_231_mem_Ioo hθ).1
    have hcr_pos : 0 < cReal231 θ := by unfold cReal231; exact div_pos (by linarith) (by linarith)
    have heq : |cReal231 θ * (-(r0_231 θ))⁻¹ ^ n| =
        Amp * |(cReal231 θ / (2 * ‖cCpx231 θ‖)) * (R231 θ / r0_231 θ) ^ n| := by
      rw [abs_mul, abs_pow, abs_inv, abs_neg, abs_of_pos hr0, abs_of_pos hcr_pos,
        abs_of_pos (mul_pos (div_pos hcr_pos (by positivity)) (pow_pos (div_pos (R231_pos hθ) hr0) n))]
      dsimp only [Amp]; rw [div_pow, inv_pow, inv_pow]
      field_simp [hc_pos.ne', (R231_pos hθ).ne', hr0.ne']
    rw [heq]; nlinarith only [heb_lt, hAmp]
  rw [hpol, hPsi, Real.cos_nat_mul_pi]
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hrew : (-1 : ℝ) ^ j * (Amp * (-1 : ℝ) ^ j + cReal231 θ * (-(r0_231 θ))⁻¹ ^ n) =
      Amp + (-1 : ℝ) ^ j * (cReal231 θ * (-(r0_231 θ))⁻¹ ^ n) := by
    rw [mul_add, mul_left_comm, ← sq, hsq, mul_one]
  change 0 < (-1 : ℝ) ^ j * (Amp * (-1 : ℝ) ^ j + cReal231 θ * (-(r0_231 θ))⁻¹ ^ n)
  rw [hrew]
  have habs : |(-1 : ℝ) ^ j * (cReal231 θ * (-(r0_231 θ))⁻¹ ^ n)| < Amp := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact herr
  linarith [(abs_lt.mp habs).1]

private noncomputable def fHi231 (n : ℕ) (y : ℝ) : ℝ :=
  sSup {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ Psi231 n θ ≤ y}

private noncomputable def fLo231 (n : ℕ) (y : ℝ) : ℝ :=
  sInf {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ y ≤ Psi231 n θ}

private theorem fHi231_fLo231_specs {n : ℕ} (hn : 3 ≤ n) :
    (∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) →
      fHi231 n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ Psi231 n (fHi231 n y) = y ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → fHi231 n y < θ → y < Psi231 n θ) ∧
    (∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) →
      fLo231 n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ Psi231 n (fLo231 n y) = y ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → θ < fLo231 n y → Psi231 n θ < y) ∧
    (∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) → fLo231 n y ≤ fHi231 n y) ∧
    (∀ {y1 y2 : ℝ}, 0 ≤ y1 → y1 < (n : ℝ) * (Real.pi / 3) →
      0 ≤ y2 → y2 < (n : ℝ) * (Real.pi / 3) → y1 + Real.pi / 2 ≤ y2 → fHi231 n y1 < fLo231 n y2) := by
  have hPsi_neg : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 < Real.pi / 3 ∧ ∀ θ ∈ Set.Ioo (0 : ℝ) δ0, Psi231 n θ < -(Real.pi / 8) := by
    rcases arg_cCpx231_limits.1 (Real.pi / 4) (by linarith [Real.pi_pos]) with ⟨δ1, hδ1, hδ1', harg1⟩
    set δ0 : ℝ := min δ1 (Real.pi / (8 * (n : ℝ)))
    have hδ0 : 0 < δ0 := lt_min hδ1 (div_pos Real.pi_pos (by positivity))
    refine ⟨δ0, hδ0, lt_of_le_of_lt (min_le_left _ _) hδ1', fun θ hθ => ?_⟩
    have h1 := harg1 θ ⟨hθ.1, lt_of_lt_of_le hθ.2 (min_le_left _ _)⟩
    have h2 : (n : ℝ) * θ < Real.pi / 8 := by
      have hlt : θ < Real.pi / (8 * (n : ℝ)) := lt_of_lt_of_le hθ.2 (min_le_right _ _)
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (n : ℝ))
      have hrew : (n : ℝ) * (Real.pi / (8 * (n : ℝ))) = Real.pi / 8 := by
        field_simp [(by positivity : (n : ℝ) ≠ 0)]
      linarith
    unfold Psi231; linarith
  have hPsi_pos : ∀ {y : ℝ}, y < (n : ℝ) * (Real.pi / 3) →
      ∃ δ1 : ℝ, 0 < δ1 ∧ δ1 < Real.pi / 3 ∧ ∀ θ ∈ Set.Ioo (Real.pi / 3 - δ1) (Real.pi / 3), y < Psi231 n θ := by
    intro y hy
    set gap : ℝ := (n : ℝ) * (Real.pi / 3) - y
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    rcases arg_cCpx231_limits.2 (gap / 2) (by linarith) with ⟨δ2, hδ2, hδ2', harg2⟩
    set δ1 : ℝ := min δ2 (gap / (2 * (n : ℝ)))
    have hδ1 : 0 < δ1 := lt_min hδ2 (div_pos hgap (by positivity))
    refine ⟨δ1, hδ1, lt_of_le_of_lt (min_le_left _ _) hδ2', fun θ hθ => ?_⟩
    have h1 := harg2 θ ⟨by linarith [hθ.1, min_le_left δ2 (gap / (2 * (n : ℝ)))], hθ.2⟩
    have h2 : (n : ℝ) * (Real.pi / 3 - θ) < gap / 2 := by
      have hlt : Real.pi / 3 - θ < gap / (2 * (n : ℝ)) := by
        linarith [hθ.1, min_le_right δ2 (gap / (2 * (n : ℝ)))]
      have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (n : ℝ))
      have hrew : (n : ℝ) * (gap / (2 * (n : ℝ))) = gap / 2 := by
        field_simp [(by positivity : (n : ℝ) ≠ 0)]
      linarith
    unfold Psi231; dsimp only [gap] at h1 h2; linarith
  have hfHi_spec : ∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) →
      fHi231 n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ Psi231 n (fHi231 n y) = y ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → fHi231 n y < θ → y < Psi231 n θ := by
    intro y hy0 hy1
    rcases hPsi_neg with ⟨δ0, hδ0, hδ0', hneg⟩
    rcases hPsi_pos hy1 with ⟨δ1, hδ1, hδ1', hpos⟩
    set S : Set ℝ := {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ Psi231 n θ ≤ y}
    have hmem0 : δ0 / 2 ∈ S := ⟨⟨by linarith, by linarith⟩, by linarith [hneg (δ0 / 2) ⟨by linarith, by linarith⟩, Real.pi_pos]⟩
    have hne : S.Nonempty := ⟨δ0 / 2, hmem0⟩
    have hbdd : BddAbove S := ⟨Real.pi / 3 - δ1, fun θ hθ => by
      by_contra hgt; push Not at hgt; linarith [hpos θ ⟨hgt, hθ.1.2⟩, hθ.2]⟩
    have hmem_gt0 : 0 < fHi231 n y := lt_of_lt_of_le (by linarith : (0 : ℝ) < δ0 / 2) (le_csSup hbdd hmem0)
    have hmem_lt : fHi231 n y < Real.pi / 3 := lt_of_le_of_lt (csSup_le hne (fun θ hθ => by
      by_contra hgt; push Not at hgt; linarith [hpos θ ⟨hgt, hθ.1.2⟩, hθ.2])) (by linarith)
    have hIoo : fHi231 n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨hmem_gt0, hmem_lt⟩
    have hgt : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → fHi231 n y < θ → y < Psi231 n θ := by
      intro θ hθ hlt; by_contra hle; push Not at hle
      exact not_le_of_gt hlt (le_csSup hbdd ⟨hθ, hle⟩)
    have hcont := (Psi231_continuousOn n).continuousAt (isOpen_Ioo.mem_nhds hIoo)
    have hle : Psi231 n (fHi231 n y) ≤ y := by
      by_contra hlt; push Not at hlt
      rcases Metric.eventually_nhds_iff.mp (hcont.eventually (lt_mem_nhds hlt)) with ⟨ε, hε, hball⟩
      rcases exists_lt_of_lt_csSup hne (by linarith : fHi231 n y - ε < fHi231 n y) with ⟨θ, hθS, hθgt⟩
      have hθle : θ ≤ fHi231 n y := le_csSup hbdd hθS
      have := hball (y := θ) (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
      linarith [hθS.2]
    have hge : y ≤ Psi231 n (fHi231 n y) := by
      by_contra hlt; push Not at hlt
      rcases Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hlt)) with ⟨ε, hε, hball⟩
      set η := min (ε / 2) ((Real.pi / 3 - fHi231 n y) / 2)
      have hη : 0 < η := lt_min (by linarith) (by linarith)
      have hθI : fHi231 n y + η ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) :=
        ⟨by linarith, by linarith [min_le_right (ε / 2) ((Real.pi / 3 - fHi231 n y) / 2)]⟩
      have h1 := hball (y := fHi231 n y + η) (by
        rw [Real.dist_eq, show fHi231 n y + η - fHi231 n y = η by ring, abs_of_pos hη]
        linarith [min_le_left (ε / 2) ((Real.pi / 3 - fHi231 n y) / 2)])
      linarith [hgt hθI (by linarith)]
    exact ⟨hIoo, le_antisymm hle hge, hgt⟩
  have hfLo_spec : ∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) →
      fLo231 n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ Psi231 n (fLo231 n y) = y ∧
      ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → θ < fLo231 n y → Psi231 n θ < y := by
    intro y hy0 hy1
    rcases hPsi_neg with ⟨δ0, hδ0, hδ0', hneg⟩
    rcases hPsi_pos hy1 with ⟨δ1, hδ1, hδ1', hpos⟩
    set S : Set ℝ := {θ : ℝ | θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧ y ≤ Psi231 n θ}
    have hmem1 : Real.pi / 3 - δ1 / 2 ∈ S := ⟨⟨by linarith, by linarith⟩, (hpos _ ⟨by linarith, by linarith⟩).le⟩
    have hne : S.Nonempty := ⟨Real.pi / 3 - δ1 / 2, hmem1⟩
    have hbdd : BddBelow S := ⟨δ0, fun θ hθ => by
      by_contra hlt; push Not at hlt; linarith [hneg θ ⟨hθ.1.1, hlt⟩, hθ.2, Real.pi_pos]⟩
    have hmem_gt0 : 0 < fLo231 n y := lt_of_lt_of_le hδ0 (le_csInf hne (fun θ hθ => by
      by_contra hlt; push Not at hlt; linarith [hneg θ ⟨hθ.1.1, hlt⟩, hθ.2, Real.pi_pos]))
    have hmem_lt : fLo231 n y < Real.pi / 3 := lt_of_le_of_lt (csInf_le hbdd hmem1)
      (by linarith : Real.pi / 3 - δ1 / 2 < Real.pi / 3)
    have hIoo : fLo231 n y ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨hmem_gt0, hmem_lt⟩
    have hlt_f : ∀ {θ : ℝ}, θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) → θ < fLo231 n y → Psi231 n θ < y := by
      intro θ hθ hlt; by_contra hge; push Not at hge
      exact not_le_of_gt hlt (csInf_le hbdd ⟨hθ, hge⟩)
    have hcont := (Psi231_continuousOn n).continuousAt (isOpen_Ioo.mem_nhds hIoo)
    have hge : y ≤ Psi231 n (fLo231 n y) := by
      by_contra hlt; push Not at hlt
      rcases Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds hlt)) with ⟨ε, hε, hball⟩
      rcases exists_lt_of_csInf_lt hne (by linarith : fLo231 n y < fLo231 n y + ε) with ⟨θ, hθS, hθlt⟩
      have hθge : fLo231 n y ≤ θ := csInf_le hbdd hθS
      have := hball (y := θ) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
      linarith [hθS.2]
    have hle : Psi231 n (fLo231 n y) ≤ y := by
      by_contra hgt; push Not at hgt
      rcases Metric.eventually_nhds_iff.mp (hcont.eventually (lt_mem_nhds hgt)) with ⟨ε, hε, hball⟩
      set η := min (ε / 2) (fLo231 n y / 2)
      have hη : 0 < η := lt_min (by linarith) (by linarith)
      have hθI : fLo231 n y - η ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) :=
        ⟨by linarith [min_le_right (ε / 2) (fLo231 n y / 2)], by linarith⟩
      have h1 := hball (y := fLo231 n y - η) (by
        rw [Real.dist_eq, show fLo231 n y - η - fLo231 n y = -η by ring, abs_neg, abs_of_pos hη]
        linarith [min_le_left (ε / 2) (fLo231 n y / 2)])
      linarith [hlt_f hθI (by linarith)]
    exact ⟨hIoo, le_antisymm hle hge, hlt_f⟩
  have hfLo_le_fHi : ∀ {y : ℝ}, 0 ≤ y → y < (n : ℝ) * (Real.pi / 3) → fLo231 n y ≤ fHi231 n y := by
    intro y hy0 hy1; by_contra hlt; push Not at hlt
    have h1 := hfHi_spec hy0 hy1; have h2 := hfLo_spec hy0 hy1
    linarith [h1.2.2 h2.1 hlt]
  have hfHi_lt_fLo : ∀ {y1 y2 : ℝ}, 0 ≤ y1 → y1 < (n : ℝ) * (Real.pi / 3) →
      0 ≤ y2 → y2 < (n : ℝ) * (Real.pi / 3) → y1 + Real.pi / 2 ≤ y2 → fHi231 n y1 < fLo231 n y2 := by
    intro y1 y2 hy1a hy1b hy2a hy2b hgap
    by_contra hle; push Not at hle
    have h1 := hfHi_spec hy1a hy1b; have h2 := hfLo_spec hy2a hy2b
    have ha1 := cCpx231_props h1.1; have ha2 := cCpx231_props h2.1
    unfold Psi231 at h1 h2
    nlinarith only [h1.2.1, h2.2.1, hle, ha1.2.2.2.2.1, ha2.2.2.2.1, hgap, show (0 : ℝ) ≤ (n : ℝ) by positivity]
  exact ⟨hfHi_spec, hfLo_spec, hfLo_le_fHi, hfHi_lt_fLo⟩

private theorem B231_exists_trapped_root {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ n / 3) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3),
      fHi231 n (((j - 1 : ℕ) : ℝ) * Real.pi) < θ ∧
      ((j : ℝ) * Real.pi < (n : ℝ) * (Real.pi / 3) → θ < fLo231 n ((j : ℝ) * Real.pi)) ∧
      ((j - 1 : ℕ) : ℝ) * Real.pi < Psi231 n θ ∧ Psi231 n θ < (j : ℝ) * Real.pi ∧
      (B231 n).eval (t231 θ) = 0 := by
  have hdeg_n := B231_deg_lc_eval0 n
  rcases fHi231_fLo231_specs hn with ⟨hfHi_spec, hfLo_spec, _, hfHi_lt_fLo⟩
  set y1 : ℝ := ((j - 1 : ℕ) : ℝ) * Real.pi
  have hy1_lt : y1 < (n : ℝ) * (Real.pi / 3) := by
    dsimp only [y1]
    have : 3 * (j - 1) < n := by omega
    have hcast : ((3 * (j - 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast this
    push_cast at hcast; nlinarith only [hcast, Real.pi_pos]
  have hsp1 := hfHi_spec (by positivity) hy1_lt
  have hs1 := B231_fence_sign (by omega) (j - 1) hsp1.1 hsp1.2.1
  by_cases hlt_n : (j : ℝ) * Real.pi < (n : ℝ) * (Real.pi / 3)
  · set y2 : ℝ := (j : ℝ) * Real.pi
    have hsp2 := hfLo_spec (by positivity) hlt_n
    have hs2 := B231_fence_sign (by omega) j hsp2.1 hsp2.2.1
    have hgap : y1 + Real.pi / 2 ≤ y2 := by
      dsimp only [y1, y2]
      have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1]; push_cast; rfl
      rw [hsub]; linarith [Real.pi_pos]
    have hlt_ab : fHi231 n y1 < fLo231 n y2 := hfHi_lt_fLo (by positivity) hy1_lt (by positivity) hlt_n hgap
    have ht_lt : t231 (fLo231 n y2) < t231 (fHi231 n y1) := t231_strictAntiOn hsp1.1 hsp2.1 hlt_ab
    have hprod : (B231 n).eval (t231 (fLo231 n y2)) * (B231 n).eval (t231 (fHi231 n y1)) < 0 := by
      have hexp : j = (j - 1) + 1 := by omega
      rw [hexp, pow_succ] at hs2
      have hsq : ((-1 : ℝ) ^ (j - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith only [mul_pos hs1 hs2, hsq]
    rcases exists_root_Ioo_of_sign_change ht_lt hprod with ⟨r, hr, hBr⟩
    have ht_cont : ContinuousOn t231 (Set.Icc (fHi231 n y1) (fLo231 n y2)) := by
      have hr0c : Continuous r0_231 := ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).div_const 2
      refine continuousOn_const.sub ((continuousOn_const.mul hr0c.continuousOn |>.add continuousOn_const).div
        (hr0c.continuousOn.pow 3) fun θ hθ => ?_)
      exact (pow_pos (r0_231_mem_Ioo ⟨lt_of_lt_of_le hsp1.1.1 hθ.1, lt_of_le_of_lt hθ.2 hsp2.1.2⟩).1 3).ne'
    rcases intermediate_value_Ioo' hlt_ab.le ht_cont ⟨hr.1, hr.2⟩ with ⟨θ, hθ_ab, hθ_eq⟩
    have hθI : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨lt_trans hsp1.1.1 hθ_ab.1, lt_trans hθ_ab.2 hsp2.1.2⟩
    exact ⟨θ, hθI, hθ_ab.1, fun _ => hθ_ab.2, hsp1.2.2 hθI hθ_ab.1, hsp2.2.2 hθI hθ_ab.2, by rwa [hθ_eq]⟩
  · have hjd_eq : j = n / 3 ∧ 3 * (n / 3) = n := by
      have hge : (n : ℝ) ≤ 3 * (j : ℝ) := by nlinarith only [hlt_n, Real.pi_pos]
      have hnat : n ≤ 3 * j := by exact_mod_cast hge
      omega
    rcases exists_neg_eval_sign_of_leadingCoeff hdeg_n.2.1 (t231 (fHi231 n y1)) with ⟨M, hM_lt, hM_sign⟩
    rw [hdeg_n.1] at hM_sign
    have hlim_t : Tendsto t231 (nhdsWithin (Real.pi / 3) (Set.Iio (Real.pi / 3))) atBot := by
      have hr0_lim : Tendsto r0_231 (nhdsWithin (Real.pi / 3) (Set.Iio (Real.pi / 3))) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous r0_231 := ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).div_const 2
          have hval : r0_231 (Real.pi / 3) = 0 := by unfold r0_231; rw [Real.cos_pi_div_three]; norm_num
          simpa [hval] using (hc.tendsto (Real.pi / 3)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 3)] with θ hθ
          exact (r0_231_mem_Ioo hθ).1
      have hpow3 : Tendsto (fun θ => (r0_231 θ) ^ 3)
          (nhdsWithin (Real.pi / 3) (Set.Iio (Real.pi / 3))) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [Function.comp_def] using (((continuous_pow 3).tendsto (0 : ℝ)).comp (hr0_lim.mono_right nhdsWithin_le_nhds))) ?_
        filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 3)] with θ hθ
        exact pow_pos (r0_231_mem_Ioo hθ).1 3
      have hs_top : Tendsto s231 (nhdsWithin (Real.pi / 3) (Set.Iio (Real.pi / 3))) atTop := by
        refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp hpow3)
        filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 3)] with θ hθ
        dsimp only [Function.comp_apply]; unfold s231; rw [← one_div]
        exact div_le_div_of_nonneg_right (by linarith [(r0_231_mem_Ioo hθ).1]) (pow_pos (r0_231_mem_Ioo hθ).1 3).le
      exact tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp hs_top)
    have hev_t := hlim_t.eventually (eventually_lt_atBot M)
    rcases Metric.mem_nhdsWithin_iff.mp hev_t with ⟨δ, hδ, hball⟩
    set θ2 := Real.pi / 3 - min (δ / 2) ((Real.pi / 3 - fHi231 n y1) / 2)
    have hθ2_gt : fHi231 n y1 < θ2 := by dsimp only [θ2]; linarith [min_le_right (δ / 2) ((Real.pi / 3 - fHi231 n y1) / 2), hsp1.1.2]
    have hθ2_lt : θ2 < Real.pi / 3 := by dsimp only [θ2]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith [hsp1.1.2] : 0 < (Real.pi / 3 - fHi231 n y1) / 2)]
    have ht2_lt : t231 θ2 < M := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      dsimp only [θ2]; linarith [min_le_left (δ / 2) ((Real.pi / 3 - fHi231 n y1) / 2)], hθ2_lt⟩
    have hprod : (B231 n).eval M * (B231 n).eval (t231 (fHi231 n y1)) < 0 := by
      have hexp : n / 3 = (j - 1) + 1 := by omega
      rw [hexp, pow_succ] at hM_sign
      have hsq : ((-1 : ℝ) ^ (j - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith only [mul_pos hs1 hM_sign, hsq]
    rcases exists_root_Ioo_of_sign_change hM_lt hprod with ⟨r, hr, hBr⟩
    have ht_cont : ContinuousOn t231 (Set.Icc (fHi231 n y1) θ2) := by
      have hr0c : Continuous r0_231 := ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).div_const 2
      refine continuousOn_const.sub ((continuousOn_const.mul hr0c.continuousOn |>.add continuousOn_const).div
        (hr0c.continuousOn.pow 3) fun θ hθ => ?_)
      exact (pow_pos (r0_231_mem_Ioo ⟨lt_of_lt_of_le hsp1.1.1 hθ.1, lt_of_le_of_lt hθ.2 hθ2_lt⟩).1 3).ne'
    rcases intermediate_value_Ioo' hθ2_gt.le ht_cont ⟨lt_trans ht2_lt hr.1, hr.2⟩ with ⟨θ, hθ_ab, hθ_eq⟩
    have hθI : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := ⟨lt_trans hsp1.1.1 hθ_ab.1, lt_trans hθ_ab.2 hθ2_lt⟩
    have hPsi_lt : Psi231 n θ < (j : ℝ) * Real.pi := by
      unfold Psi231
      have harg_pos := (cCpx231_props hθI).2.2.2.1
      have hnj : (n : ℝ) = 3 * (j : ℝ) := by exact_mod_cast hjd_eq.2.symm.trans (by rw [hjd_eq.1])
      rw [hnj]; nlinarith only [hθI.2, harg_pos, show (0 : ℝ) < (j : ℝ) by positivity]
    exact ⟨θ, hθI, hθ_ab.1, fun hlt => (hlt_n hlt).elim, hsp1.2.2 hθI hθ_ab.1, hPsi_lt, by rwa [hθ_eq]⟩

private theorem B231_strictMono_roots_eq {P : Polynomial ℝ} (hP : P ≠ 0)
    {r1 r2 : Fin P.natDegree → ℝ} (hm1 : StrictMono r1) (hm2 : StrictMono r2)
    (he1 : ∀ i, P.eval (r1 i) = 0) (he2 : ∀ i, P.eval (r2 i) = 0) : r1 = r2 := by
  have hEq1 : Finset.univ.image r1 = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (he1 k))
    · rw [Finset.card_image_of_injective _ hm1.injective, Finset.card_univ, Fintype.card_fin]
      exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
  have hEq2 : Finset.univ.image r2 = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (he2 k))
    · rw [Finset.card_image_of_injective _ hm2.injective, Finset.card_univ, Fintype.card_fin]
      exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
  have himg : Finset.univ.image r1 = Finset.univ.image r2 := hEq1.trans hEq2.symm
  funext k
  have hnat : ∀ m : ℕ, (hm : m < P.natDegree) → r1 ⟨m, hm⟩ = r2 ⟨m, hm⟩ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have h1 : r1 ⟨m, hm⟩ ∈ Finset.univ.image r2 := himg ▸ Finset.mem_image_of_mem r1 (Finset.mem_univ _)
      have h2 : r2 ⟨m, hm⟩ ∈ Finset.univ.image r1 := himg.symm ▸ Finset.mem_image_of_mem r2 (Finset.mem_univ _)
      rcases Finset.mem_image.mp h1 with ⟨j1, _, hj1⟩
      rcases Finset.mem_image.mp h2 with ⟨j2, _, hj2⟩
      have hge1 : m ≤ j1.val := by
        by_contra hlt; push Not at hlt
        have := hm1 (Fin.mk_lt_mk.mpr hlt : (⟨j1.val, j1.isLt⟩ : Fin _) < ⟨m, hm⟩)
        rw [ih j1.val hlt j1.isLt] at this; linarith
      have hge2 : m ≤ j2.val := by
        by_contra hlt; push Not at hlt
        have := hm2 (Fin.mk_lt_mk.mpr hlt : (⟨j2.val, j2.isLt⟩ : Fin _) < ⟨m, hm⟩)
        rw [← ih j2.val hlt j2.isLt] at this; linarith
      have hle1 : r2 ⟨m, hm⟩ ≤ r2 j1 := hm2.monotone (show (⟨m, hm⟩ : Fin P.natDegree) ≤ j1 from hge1)
      have hle2 : r1 ⟨m, hm⟩ ≤ r1 j2 := hm1.monotone (show (⟨m, hm⟩ : Fin P.natDegree) ≤ j2 from hge2)
      linarith
  exact hnat k.val k.isLt

/-- Complete root characterization & strict consecutive interlacing for `B231 n` (`n ≥ 3`). -/
theorem B231_roots_and_interlacing {n : ℕ} (hn : 3 ≤ n) :
    HasSimpleNegativeRoots (B231 n) ∧
    (∀ r : ℝ, (B231 n).eval r = 0 → r < -(5 / 27 : ℝ)) ∧
    StrictInterlaces (B231 n) (B231 (n + 1)) := by
  have hdeg_n := B231_deg_lc_eval0 n
  have hdeg_n1 := B231_deg_lc_eval0 (n + 1)
  rcases fHi231_fLo231_specs hn with ⟨_, _, hfLo_le_fHi, _⟩
  let thOf : (j : ℕ) → 1 ≤ j → j ≤ n / 3 → ℝ :=
    fun j hj1 hjd => Classical.choose (B231_exists_trapped_root hn j hj1 hjd)
  have hth_spec : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ n / 3),
      thOf j hj1 hjd ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) ∧
      fHi231 n (((j - 1 : ℕ) : ℝ) * Real.pi) < thOf j hj1 hjd ∧
      (∀ hlt : (j : ℝ) * Real.pi < (n : ℝ) * (Real.pi / 3), thOf j hj1 hjd < fLo231 n ((j : ℝ) * Real.pi)) ∧
      ((j - 1 : ℕ) : ℝ) * Real.pi < Psi231 n (thOf j hj1 hjd) ∧
      Psi231 n (thOf j hj1 hjd) < (j : ℝ) * Real.pi ∧
      (B231 n).eval (t231 (thOf j hj1 hjd)) = 0 :=
    fun j hj1 hjd => Classical.choose_spec (B231_exists_trapped_root hn j hj1 hjd)
  have hth_mono : ∀ (j1 j2 : ℕ) (h1a : 1 ≤ j1) (h1b : j1 ≤ n / 3) (h2a : 1 ≤ j2) (h2b : j2 ≤ n / 3),
      j1 < j2 → thOf j1 h1a h1b < thOf j2 h2a h2b := by
    have hstep : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j + 1 ≤ n / 3),
        thOf j hj1 (by omega) < thOf (j + 1) (by omega) hjd := by
      intro j hj1 hjd
      have hlt_n : (j : ℝ) * Real.pi < (n : ℝ) * (Real.pi / 3) := by
        have : 3 * j < n := by omega
        have hcast : ((3 * j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast this
        push_cast at hcast; nlinarith only [hcast, Real.pi_pos]
      have h1 := (hth_spec j hj1 (by omega)).2.2.1 hlt_n
      have h2 := hfLo_le_fHi (by positivity) hlt_n
      have h3 := (hth_spec (j + 1) (by omega) hjd).2.1
      simp only [Nat.add_sub_cancel] at h3; linarith
    intro j1 j2 h1a h1b h2a h2b hlt
    induction j2 with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · exact hstep j1 h1a h2b
      · exact lt_trans (ih (by omega) (by omega) hlt') (hstep k (by omega) h2b)
  let r0 : Fin (B231 n).natDegree → ℝ := fun i =>
    t231 (thOf (n / 3 - i.val) (by have := hdeg_n.1; have := i.isLt; omega) (by omega))
  have hr0_mono : StrictMono r0 := fun a b hab => by
    have ha := a.isLt; have hb := b.isLt; have hdn := hdeg_n.1
    exact t231_strictAntiOn
      (hth_spec (n / 3 - b.val) (by omega) (by omega)).1
      (hth_spec (n / 3 - a.val) (by omega) (by omega)).1
      (hth_mono (n / 3 - b.val) (n / 3 - a.val) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hr0_prop : ∀ i : Fin (B231 n).natDegree, r0 i < -(5 / 27 : ℝ) ∧ (B231 n).eval (r0 i) = 0 := by
    intro i; have hi := i.isLt; have hdn := hdeg_n.1
    exact ⟨t231_lt (hth_spec (n / 3 - i.val) (by omega) (by omega)).1,
      (hth_spec (n / 3 - i.val) (by omega) (by omega)).2.2.2.2.2⟩
  have hsimple : HasSimpleNegativeRoots (B231 n) :=
    ⟨hdeg_n.2.1, r0, hr0_mono, fun i => ⟨by linarith [(hr0_prop i).1], (hr0_prop i).2⟩⟩
  have hP0 : B231 n ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hdeg_n; exact lt_irrefl 0 hdeg_n.2.1
  have hall_lt : ∀ r : ℝ, (B231 n).eval r = 0 → r < -(5 / 27 : ℝ) := by
    intro r hr
    have hmem : r ∈ (B231 n).roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hr)
    have hEq : Finset.univ.image r0 = (B231 n).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hr0_prop i).2)
      · rw [Finset.card_image_of_injective _ hr0_mono.injective, Finset.card_univ, Fintype.card_fin]
        exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
    rw [← hEq] at hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
    exact (hr0_prop i).1
  have hinter : StrictInterlaces (B231 n) (B231 (n + 1)) := by
    refine (strictInterlaces_and_simpleNeg_of_root_signs hsimple hdeg_n1.2.1 hdeg_n1.2.2 ?_ ?_).2
    · rw [hdeg_n.1, hdeg_n1.1]; omega
    · intro rf hrf_mono hrf_eval i
      rw [B231_strictMono_roots_eq hP0 hrf_mono hr0_mono hrf_eval (fun k => (hr0_prop k).2)]
      have hi := i.isLt; have hdn := hdeg_n.1
      set j : ℕ := n / 3 - i.val
      have hj1 : 1 ≤ j := by omega
      have hjd : j ≤ n / 3 := by omega
      set θ : ℝ := thOf j hj1 hjd
      have hsp := hth_spec j hj1 hjd
      have hθ : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) := hsp.1
      have hBr : (B231 n).eval (t231 θ) = 0 := hsp.2.2.2.2.2
      have hpol := B231_polar_and_op n hθ
      set Amp : ℝ := 2 * ‖cCpx231 θ‖ * (R231 θ)⁻¹ ^ n
      have hc_pos : 0 < ‖cCpx231 θ‖ := norm_pos_iff.mpr (by
        intro h0; have := (cCpx231_props hθ).2.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this)
      have hAmp : 0 < Amp := mul_pos (mul_pos (by norm_num) hc_pos) (pow_pos (inv_pos.mpr (R231_pos hθ)) n)
      set eB231 : ℝ := (cReal231 θ / (2 * ‖cCpx231 θ‖)) * (R231 θ / r0_231 θ) ^ n
      set eD231 : ℝ := eB231 * ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ)
      have hr0 := (r0_231_mem_Ioo hθ).1
      have hcr_pos : 0 < cReal231 θ := by unfold cReal231; exact div_pos (by linarith) (by linarith)
      have hrem_abs : |cReal231 θ * (-(r0_231 θ))⁻¹ ^ n| = Amp * eB231 := by
        rw [abs_mul, abs_pow, abs_inv, abs_neg, abs_of_pos hr0, abs_of_pos hcr_pos]
        dsimp only [Amp, eB231]; rw [div_pow, inv_pow, inv_pow]
        field_simp [hc_pos.ne', (R231_pos hθ).ne', hr0.ne']
      have hcos_eq : |Real.cos (Psi231 n θ)| = eB231 := by
        have h0 : Amp * Real.cos (Psi231 n θ) = -(cReal231 θ * (-(r0_231 θ))⁻¹ ^ n) := by linarith [hpol.1, hBr]
        have h1 := congrArg abs h0
        rw [abs_mul, abs_of_pos hAmp, abs_neg, hrem_abs] at h1
        exact mul_left_cancel₀ hAmp.ne' h1
      have hsin_sign : 0 < (-1 : ℝ) ^ (j - 1) * Real.sin (Psi231 n θ) := by
        have hshift : Psi231 n θ - ((j - 1 : ℕ) : ℝ) * Real.pi ∈ Set.Ioo (0 : ℝ) Real.pi := by
          have hsub : (j : ℝ) * Real.pi - ((j - 1 : ℕ) : ℝ) * Real.pi = Real.pi := by
            rw [Nat.cast_sub hj1]; push_cast; ring
          exact ⟨by linarith [hsp.2.2.2.1], by linarith [hsp.2.2.2.2.1]⟩
        have hs := Real.sin_pos_of_pos_of_lt_pi hshift.1 hshift.2
        have hsin_eq : Real.sin (Psi231 n θ - ((j - 1 : ℕ) : ℝ) * Real.pi) =
            (-1 : ℝ) ^ (j - 1) * Real.sin (Psi231 n θ) := by
          rw [Real.sin_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_zero, mul_comm]
        rwa [hsin_eq] at hs
      have hsin_sq : ((-1 : ℝ) ^ (j - 1) * Real.sin (Psi231 n θ)) ^ 2 = 1 - eB231 ^ 2 := by
        rw [mul_pow, show ((-1 : ℝ) ^ (j - 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul,
          ← hcos_eq, sq_abs]
        linarith [Real.sin_sq_add_cos_sq (Psi231 n θ)]
      have hbern : eB231 ^ 2 + eD231 ^ 2 < 1 := eB_sq_add_eD_sq_lt_one (by omega : 2 ≤ n) hθ
      have heD_nn : 0 ≤ eD231 := by
        dsimp only [eD231, eB231]
        have h1 : 0 ≤ cReal231 θ / (2 * ‖cCpx231 θ‖) * (R231 θ / r0_231 θ) ^ n :=
          mul_nonneg (div_nonneg hcr_pos.le (by positivity)) (pow_nonneg (div_nonneg (R231_pos hθ).le hr0.le) n)
        have h2 : 0 ≤ (R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ :=
          div_nonneg (add_nonneg (div_nonneg (R231_pos hθ).le hr0.le) (by linarith [(cos_mem_Ioo_231 hθ).1]))
            (sin_pos_231 hθ).le
        exact mul_nonneg h1 h2
      have hsin_gt : eD231 < (-1 : ℝ) ^ (j - 1) * Real.sin (Psi231 n θ) := by
        have hsq_lt : eD231 ^ 2 < ((-1 : ℝ) ^ (j - 1) * Real.sin (Psi231 n θ)) ^ 2 := by linarith
        nlinarith only [hsq_lt, heD_nn, hsin_sign]
      have hop := hpol.2
      rw [hBr, mul_zero, sub_zero] at hop
      have hj_eq : (B231 n).natDegree - i.val = j := by dsimp only [j]; omega
      rw [hj_eq]
      have hpow_j : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hop_mul : (-1 : ℝ) ^ j * (R231 θ * (B231 (n + 1)).eval (t231 θ) / Real.sin θ) =
          Amp * ((-1 : ℝ) ^ (j - 1) * Real.sin (Psi231 n θ)) +
            (-1 : ℝ) ^ (j - 1) * (cReal231 θ * (-(r0_231 θ))⁻¹ ^ n * ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ)) := by
        rw [hop, hpow_j]; dsimp only [Amp]; ring
      have hremD : |(-1 : ℝ) ^ (j - 1) * (cReal231 θ * (-(r0_231 θ))⁻¹ ^ n *
          ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ))| = Amp * eD231 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, hrem_abs,
          abs_of_pos (div_pos (add_pos (div_pos (R231_pos hθ) hr0) (by linarith [(cos_mem_Ioo_231 hθ).1]))
            (sin_pos_231 hθ))]
        dsimp only [eD231]; ring
      have hop_pos : 0 < (-1 : ℝ) ^ j * (R231 θ * (B231 (n + 1)).eval (t231 θ) / Real.sin θ) := by
        rw [hop_mul]
        have hlb : -(Amp * eD231) ≤ (-1 : ℝ) ^ (j - 1) *
            (cReal231 θ * (-(r0_231 θ))⁻¹ ^ n * ((R231 θ / r0_231 θ + Real.cos θ) / Real.sin θ)) := by
          linarith [(abs_le.mp (le_of_eq hremD)).1]
        nlinarith only [hlb, hsin_gt, hAmp]
      have hfac_pos : 0 < R231 θ / Real.sin θ := div_pos (R231_pos hθ) (sin_pos_231 hθ)
      have hrew : (-1 : ℝ) ^ j * (R231 θ * (B231 (n + 1)).eval (t231 θ) / Real.sin θ) =
          (R231 θ / Real.sin θ) * ((-1 : ℝ) ^ j * (B231 (n + 1)).eval (t231 θ)) := by ring
      rw [hrew] at hop_pos
      exact pos_of_mul_pos_right hop_pos hfac_pos.le
  exact ⟨hsimple, hall_lt, hinter⟩

/-- **Complete Proof of Main Theorem 2 (`MainTheorem2Statement`):**
    Resolves both `{231, 321}` and `{312, 321}` for ALL `n : ℕ` (`HasSimpleNegativeRoots`,
    `IsRealRooted`, exact degree `⌊n/3⌋`, all roots `< -5/27`, strict consecutive interlacing `n ≥ 3`). -/
theorem mainTheorem2_proved : MainTheorem2Statement := by
  have hsimple231 : ∀ n : ℕ, HasSimpleNegativeRoots (B231 n) := by
    intro n
    match n with
    | 0 => exact ⟨by rw [B231_zero]; simp, fun i => by rw [B231_zero, Polynomial.natDegree_one] at i; exact Fin.elim0 i,
        fun i => by rw [B231_zero, Polynomial.natDegree_one] at i; exact Fin.elim0 i,
        fun i => by rw [B231_zero, Polynomial.natDegree_one] at i; exact Fin.elim0 i⟩
    | 1 => exact ⟨by rw [B231_one]; simp, fun i => by rw [B231_one, Polynomial.natDegree_one] at i; exact Fin.elim0 i,
        fun i => by rw [B231_one, Polynomial.natDegree_one] at i; exact Fin.elim0 i,
        fun i => by rw [B231_one, Polynomial.natDegree_one] at i; exact Fin.elim0 i⟩
    | 2 =>
      have hdeg2 : (B231 2).natDegree = 0 := (B231_deg_lc_eval0 2).1
      exact ⟨(B231_deg_lc_eval0 2).2.1, fun i => by rw [hdeg2] at i; exact Fin.elim0 i,
        fun i => by rw [hdeg2] at i; exact Fin.elim0 i,
        fun i => by rw [hdeg2] at i; exact Fin.elim0 i⟩
    | k + 3 => exact (B231_roots_and_interlacing (by omega)).1
  have hlt231 : ∀ n : ℕ, ∀ r : ℝ, (B231 n).eval r = 0 → r < -(5 / 27 : ℝ) := by
    intro n r hr
    match n with
    | 0 => rw [B231_zero, Polynomial.eval_one] at hr; norm_num at hr
    | 1 => rw [B231_one, Polynomial.eval_one] at hr; norm_num at hr
    | 2 => rw [B231_two, Polynomial.eval_ofNat] at hr; norm_num at hr
    | k + 3 => exact (B231_roots_and_interlacing (by omega)).2.1 r hr
  have hinter231 : ∀ n : ℕ, 3 ≤ n → StrictInterlaces (B231 n) (B231 (n + 1)) :=
    fun _ hn => (B231_roots_and_interlacing hn).2.2
  refine ⟨hsimple231, fun n => hasSimpleNegativeRoots_implies_isRealRooted _ (hsimple231 n),
    fun n => by rw [bigDescentPoly_pat312_321_eq]; exact hsimple231 n,
    fun n => by rw [bigDescentPoly_pat312_321_eq]; exact hasSimpleNegativeRoots_implies_isRealRooted _ (hsimple231 n),
    fun n => (B231_deg_lc_eval0 n).1, hlt231, hinter231,
    fun n hn => by rw [bigDescentPoly_pat312_321_eq, bigDescentPoly_pat312_321_eq]; exact hinter231 n hn⟩

end BigDescents
