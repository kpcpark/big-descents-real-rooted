import BigDescents.BigDescentCompanions

/-!
# Trivial 2-Pattern Classes & Excluded `B_7` Witness (`BigDescentTrivialB7.lean`)

Completes `MainTheorem3Statement` directly from `Equiv.Perm (Fin n)` (importing
`BigDescentCompanions.lean`):
1. All four trivial 2-pattern classes and their `rc`-orbits (`[ERZ26]` Props 3.12–3.15):
   - `{231, 312}` (`bdes π = 0` for all avoiding permutations);
   - `{123, 231}` / `{123, 312}` (`bdes π ≤ 1` with `Fin.revPerm` witness);
   - `{132, 321}` / `{213, 321}` (`bdes π ≤ 1` with `1` witness);
   - `{123, 321}` (`n ≤ 4` real-rooted, `B_4 = (X + 1)^2`, and Erdős–Szekeres `B_n = 0` for `n ≥ 5`).
2. Excluded class counterexample `{123, 132}` / `{123, 213}` (`[ERZ26]` Thm 3.5):
   exact 2-way recursive enumeration proving `B_7(t; 123, 132) = X^4 + 16 X^3 + 31 X^2 + 14 X + 2`,
   and shifted-Vieta algebraic proof of `¬ IsRealRooted`.
3. Assembly of `mainTheorem3_proved : MainTheorem3Statement`.
-/

namespace BigDescents

open Finset Polynomial

/-! ### 1. All Four Trivial 2-Pattern Classes & `rc`-Orbits (`[ERZ26]` Props 3.12–3.15) -/

/-- Any `bigDescentPoly` whose avoiding permutations all satisfy `bdes π ≤ 1` and include at least
    one `bdes π = 0` witness has degree `≤ 1` and strictly simple negative roots. -/
theorem hasSimpleNegativeRoots_of_bdes_le_one {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m)))
    (h0 : ∃ π ∈ avoidingPerms n pats, bdes π = 0)
    (hle : ∀ π ∈ avoidingPerms n pats, bdes π ≤ 1) :
    HasSimpleNegativeRoots (bigDescentPoly n pats) := by
  unfold bigDescentPoly
  set S := avoidingPerms n pats
  set S0 := S.filter (fun π => bdes π = 0)
  set S1 := S.filter (fun π => bdes π = 1)
  have hpart : S = S0 ∪ S1 := by
    ext π; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hπ
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle π hπ) with hb | hb
      · exact Or.inl ⟨hπ, hb⟩
      · exact Or.inr ⟨hπ, hb⟩
    · rintro (⟨hπ, _⟩ | ⟨hπ, _⟩) <;> exact hπ
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]; intro π _ h1 h2; omega
  have hpoly : ∑ π ∈ S, (Polynomial.X : Polynomial ℝ) ^ (bdes π) =
      Polynomial.C (S0.card : ℝ) + Polynomial.C (S1.card : ℝ) * Polynomial.X := by
    rw [hpart, Finset.sum_union hdisj]
    have hs0 : ∑ π ∈ S0, (Polynomial.X : Polynomial ℝ) ^ (bdes π) = Polynomial.C (S0.card : ℝ) := by
      have hconst : ∀ π ∈ S0, (Polynomial.X : Polynomial ℝ) ^ (bdes π) = 1 := fun π hπ => by
        rw [(Finset.mem_filter.mp hπ).2, pow_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]; simp
    have hs1 : ∑ π ∈ S1, (Polynomial.X : Polynomial ℝ) ^ (bdes π) =
        Polynomial.C (S1.card : ℝ) * Polynomial.X := by
      have hconst : ∀ π ∈ S1, (Polynomial.X : Polynomial ℝ) ^ (bdes π) = Polynomial.X := fun π hπ => by
        rw [(Finset.mem_filter.mp hπ).2, pow_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; simp
    rw [hs0, hs1]
  rw [hpoly]
  have hc0_pos : (0 : ℝ) < (S0.card : ℝ) := by
    rcases h0 with ⟨π, hπ, hb0⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨hπ, hb0⟩⟩)
  by_cases hc1 : S1.card = 0
  · rw [hc1, Nat.cast_zero, map_zero, zero_mul, add_zero]
    refine ⟨by rw [Polynomial.leadingCoeff_C]; exact hc0_pos,
      fun i => by simp at i; exact Fin.elim0 i,
      fun i => by simp at i; exact Fin.elim0 i,
      fun i => by simp at i; exact Fin.elim0 i⟩
  · have hc1_pos : (0 : ℝ) < (S1.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc1)
    set P : Polynomial ℝ := Polynomial.C (S0.card : ℝ) + Polynomial.C (S1.card : ℝ) * Polynomial.X
    have hdeg1 : P.natDegree = 1 := by
      have hc_1 : P.coeff 1 = (S1.card : ℝ) := by dsimp only [P]; simp
      have hle1 : P.natDegree ≤ 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        cases j with
        | zero => omega
        | succ j' => cases j' with
          | zero => omega
          | succ j'' => dsimp only [P]; simp
      have hge1 : 1 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hc_1]; exact hc1_pos.ne')
      omega
    have hlc : P.leadingCoeff = (S1.card : ℝ) := by
      rw [Polynomial.leadingCoeff, hdeg1]; dsimp only [P]; simp
    refine ⟨by rw [hlc]; exact hc1_pos, fun _ => -(S0.card : ℝ) / (S1.card : ℝ),
      fun a b hab => by
        have ha := lt_of_lt_of_eq a.isLt hdeg1; have hb := lt_of_lt_of_eq b.isLt hdeg1
        have : a.val < b.val := hab; omega,
      fun _ => ⟨by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hc0_pos hc1_pos), ?_⟩⟩
    dsimp only [P]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X,
      mul_div_cancel₀ _ hc1_pos.ne']
    ring

theorem bdes_one (n : ℕ) : bdes (1 : Equiv.Perm (Fin n)) = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    dsimp only [bdes]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _; simp; omega

theorem bdes_revPerm (n : ℕ) : bdes (Fin.revPerm : Equiv.Perm (Fin n)) = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    dsimp only [bdes]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    change ¬(((k.succ).rev).val + 1 < ((k.castSucc).rev).val)
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega

theorem avoidsPat_one_of_ne_pat123 {n : ℕ} {p : Equiv.Perm (Fin 3)} (hp : p ≠ pat123) :
    AvoidsPat p (1 : Equiv.Perm (Fin n)) := by
  rintro ⟨f, hf, hord⟩
  apply hp
  have hmono : ∀ a b : Fin 3, p a < p b ↔ a < b := fun a b => by
    rw [hord a b]; exact hf.lt_iff_lt
  have hdec : ∀ q : Equiv.Perm (Fin 3), (∀ a b : Fin 3, q a < q b ↔ a < b) → q = pat123 := by decide
  exact hdec p hmono

theorem avoidsPat_revPerm_of_ne_pat321 {n : ℕ} {p : Equiv.Perm (Fin 3)} (hp : p ≠ pat321) :
    AvoidsPat p (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rintro ⟨f, hf, hord⟩
  apply hp
  have hanti : ∀ a b : Fin 3, p a < p b ↔ b < a := fun a b => by
    rw [hord a b]
    change (f a).rev < (f b).rev ↔ b < a
    rw [Fin.rev_lt_rev, hf.lt_iff_lt]
  have hdec : ∀ q : Equiv.Perm (Fin 3), (∀ a b : Fin 3, q a < q b ↔ b < a) → q = pat321 := by decide
  exact hdec p hanti

theorem avoids_pat123_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsPat pat123 π ↔ ∀ i j k : Fin n, i < j → j < k → ¬(π i < π j ∧ π j < π k) := by
  have hpat : ∀ a b : Fin 3, pat123 a < pat123 b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by decide
  constructor
  · intro hav i j k hij hjk ⟨h1, h2⟩
    let f : Fin 3 → Fin n := ![i, j, k]
    have hf : StrictMono f := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [f, lt_trans hij hjk]
    apply hav; refine ⟨f, hf, fun a b => ?_⟩; rw [hpat]
    have h3 : π i < π k := lt_trans h1 h2
    fin_cases a <;> fin_cases b <;> simp [f, h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · intro h ⟨f, hf, hord⟩
    exact h (f 0) (f 1) (f 2) (hf (by decide : (0 : Fin 3) < 1)) (hf (by decide : (1 : Fin 3) < 2))
      ⟨(hord 0 1).mp (by decide), (hord 1 2).mp (by decide)⟩

theorem avoids_pat321_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsPat pat321 π ↔ ∀ i j k : Fin n, i < j → j < k → ¬(π k < π j ∧ π j < π i) := by
  have hpat : ∀ a b : Fin 3, pat321 a < pat321 b ↔
      (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) := by decide
  constructor
  · intro hav i j k hij hjk ⟨h1, h2⟩
    let f : Fin 3 → Fin n := ![i, j, k]
    have hf : StrictMono f := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [f, lt_trans hij hjk]
    apply hav; refine ⟨f, hf, fun a b => ?_⟩; rw [hpat]
    have h3 : π k < π i := lt_trans h1 h2
    fin_cases a <;> fin_cases b <;> simp [f, h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]
  · intro h ⟨f, hf, hord⟩
    exact h (f 0) (f 1) (f 2) (hf (by decide : (0 : Fin 3) < 1)) (hf (by decide : (1 : Fin 3) < 2))
      ⟨(hord 2 1).mp (by decide), (hord 1 0).mp (by decide)⟩

theorem avoids_pat132_of_avoid {n : ℕ} {π : Equiv.Perm (Fin n)} (hav : AvoidsPat pat132 π) :
    ∀ i j k : Fin n, i < j → j < k → ¬(π i < π k ∧ π k < π j) := by
  have hpat : ∀ a b : Fin 3, pat132 a < pat132 b ↔
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 0 ∧ b = 1) := by decide
  intro i j k hij hjk ⟨h1, h2⟩
  let f : Fin 3 → Fin n := ![i, j, k]
  have hf : StrictMono f := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [f, lt_trans hij hjk]
  apply hav; refine ⟨f, hf, fun a b => ?_⟩; rw [hpat]
  have h3 : π i < π j := lt_trans h1 h2
  fin_cases a <;> fin_cases b <;> simp [f, h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]

theorem avoids_pat231_of_avoid {n : ℕ} {π : Equiv.Perm (Fin n)} (hav : AvoidsPat pat231 π) :
    ∀ i j k : Fin n, i < j → j < k → ¬(π k < π i ∧ π i < π j) := by
  have hpat : ∀ a b : Fin 3, pat231 a < pat231 b ↔
      (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 1) := by decide
  intro i j k hij hjk ⟨h1, h2⟩
  let f : Fin 3 → Fin n := ![i, j, k]
  have hf : StrictMono f := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [f, lt_trans hij hjk]
  apply hav; refine ⟨f, hf, fun a b => ?_⟩; rw [hpat]
  have h3 : π k < π j := lt_trans h1 h2
  fin_cases a <;> fin_cases b <;> simp [f, h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]

theorem avoids_pat312_of_avoid {n : ℕ} {π : Equiv.Perm (Fin n)} (hav : AvoidsPat pat312 π) :
    ∀ i j k : Fin n, i < j → j < k → ¬(π j < π k ∧ π k < π i) := by
  have hpat : ∀ a b : Fin 3, pat312 a < pat312 b ↔
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 0) := by decide
  intro i j k hij hjk ⟨h1, h2⟩
  let f : Fin 3 → Fin n := ![i, j, k]
  have hf : StrictMono f := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all [f, lt_trans hij hjk]
  apply hav; refine ⟨f, hf, fun a b => ?_⟩; rw [hpat]
  have h3 : π j < π i := lt_trans h1 h2
  fin_cases a <;> fin_cases b <;> simp [f, h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]

/-- `[ERZ26]` Prop 3.14: every `π ∈ 𝔖_n(231, 312)` has `bdes π = 0`, so `B_n(t; 231, 312)` is constant
    positive and has `HasSimpleNegativeRoots`. -/
theorem B231_312_hasSimpleNegativeRoots (n : ℕ) :
    HasSimpleNegativeRoots (bigDescentPoly n {pat231, pat312}) := by
  refine hasSimpleNegativeRoots_of_bdes_le_one n {pat231, pat312} ?_ ?_
  · refine ⟨1, mem_avoidingPerms.mpr fun p hp => ?_, bdes_one n⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact avoidsPat_one_of_ne_pat123 (by decide)
    · exact avoidsPat_one_of_ne_pat123 (by decide)
  · intro π hπ
    have hav := mem_avoidingPerms.mp hπ
    have h231 := avoids_pat231_of_avoid (hav pat231 (by simp))
    have h312 := avoids_pat312_of_avoid (hav pat312 (by simp))
    cases n with
    | zero => simp [bdes]
    | succ m =>
      have hzero : bdes π = 0 := by
        dsimp only [bdes]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hlt
        set v : Fin (m + 1) := ⟨(π k.succ).val + 1, by have := (π k.castSucc).isLt; omega⟩
        set j : Fin (m + 1) := π.symm v
        have hpj : π j = v := Equiv.apply_symm_apply π v
        have hlt1 : π k.succ < π j := Fin.lt_def.mpr (by rw [hpj]; dsimp only [v]; omega)
        have hlt2 : π j < π k.castSucc := Fin.lt_def.mpr (by rw [hpj]; dsimp only [v]; exact hlt)
        have hj_ne1 : j ≠ k.castSucc := fun h => ne_of_lt hlt2 (by rw [h])
        have hj_ne2 : j ≠ k.succ := fun h => ne_of_lt hlt1 (by rw [h])
        have hcs : k.castSucc < k.succ := Fin.lt_def.mpr (by simp)
        by_cases hjlt : j < k.castSucc
        · exact h231 j k.castSucc k.succ hjlt hcs ⟨hlt1, hlt2⟩
        · have hgt : k.succ < j := Fin.lt_def.mpr (by
            have h1 : k.castSucc.val ≤ j.val := not_lt.mp hjlt
            have h2 : j.val ≠ k.castSucc.val := fun h => hj_ne1 (Fin.ext h)
            have h3 : j.val ≠ k.succ.val := fun h => hj_ne2 (Fin.ext h)
            simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2 h3 ⊢; omega)
          exact h312 k.castSucc k.succ j hcs hgt ⟨hlt1, hlt2⟩
      omega

/-- `[ERZ26]` Prop 3.12: every `π ∈ 𝔖_n(123, 231)` has `bdes π ≤ 1`, yielding `HasSimpleNegativeRoots`
    for `{123, 231}` and its `rc`-image `{123, 312}`. -/
theorem B123_231_hasSimpleNegativeRoots (n : ℕ) :
    HasSimpleNegativeRoots (bigDescentPoly n {pat123, pat231}) := by
  refine hasSimpleNegativeRoots_of_bdes_le_one n {pat123, pat231} ?_ ?_
  · refine ⟨Fin.revPerm, mem_avoidingPerms.mpr fun p hp => ?_, bdes_revPerm n⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact avoidsPat_revPerm_of_ne_pat321 (by decide)
    · exact avoidsPat_revPerm_of_ne_pat321 (by decide)
  · intro π hπ
    have hav := mem_avoidingPerms.mp hπ
    have h123 := (avoids_pat123_iff π).mp (hav pat123 (by simp))
    have h231 := avoids_pat231_of_avoid (hav pat231 (by simp))
    cases n with
    | zero => simp [bdes]
    | succ m =>
      dsimp only [bdes]
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hne
      wlog hab : a < b generalizing a b
      · exact this b a hb ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
      have hmid_right : ∀ k : Fin m, (π k.succ).val + 1 < (π k.castSucc).val →
          ∃ r : Fin (m + 1), k.succ < r ∧ π k.succ < π r ∧ π r < π k.castSucc := by
        intro k hk
        set v : Fin (m + 1) := ⟨(π k.succ).val + 1, by have := (π k.castSucc).isLt; omega⟩
        set r : Fin (m + 1) := π.symm v
        have hpr : π r = v := Equiv.apply_symm_apply π v
        have h1 : π k.succ < π r := Fin.lt_def.mpr (by rw [hpr]; dsimp only [v]; omega)
        have h2 : π r < π k.castSucc := Fin.lt_def.mpr (by rw [hpr]; dsimp only [v]; exact hk)
        have hcs : k.castSucc < k.succ := Fin.lt_def.mpr (by simp)
        have hr_gt : k.succ < r := by
          by_contra hle; push Not at hle
          have hr_lt : r < k.castSucc := Fin.lt_def.mpr (by
            have hne1 : r ≠ k.castSucc := fun h => ne_of_lt h2 (by rw [h])
            have hne2 : r ≠ k.succ := fun h => ne_of_lt h1 (by rw [h])
            have hle' : r.val ≤ k.succ.val := hle
            have h1' : r.val ≠ k.val := fun h => hne1 (Fin.ext h)
            have h2' : r.val ≠ k.val + 1 := fun h => hne2 (Fin.ext h)
            simp only [Fin.val_castSucc, Fin.val_succ] at hle' ⊢; omega)
          exact h231 r k.castSucc k.succ hr_lt hcs ⟨h1, h2⟩
        exact ⟨r, hr_gt, h1, h2⟩
      rcases hmid_right a ha with ⟨ma, hma_gt, hma1, hma2⟩
      rcases hmid_right b hb with ⟨mb, hmb_gt, hmb1, hmb2⟩
      have hab_succ : a.succ < b.succ := Fin.lt_def.mpr (by
        have h1 : a.val < b.val := hab; simp only [Fin.val_succ]; omega)
      have hba_val : π b.succ < π a.succ := by
        by_contra hle; push Not at hle
        have hlt : π a.succ < π b.succ := lt_of_le_of_ne hle (fun h => ne_of_lt hab_succ (π.injective h))
        exact h123 a.succ b.succ mb hab_succ hmb_gt ⟨hlt, hmb1⟩
      have hma_gt_b : b.succ < ma := by
        by_contra hle; push Not at hle
        have hne_mb : ma ≠ b.succ := fun h => ne_of_lt (lt_trans hba_val hma1) (by rw [h])
        have hlt : ma < b.succ := lt_of_le_of_ne hle hne_mb
        exact h231 a.succ ma b.succ hma_gt hlt ⟨hba_val, hma1⟩
      have hbc_le : π b.castSucc ≤ π a.succ := by
        by_cases hsame : a.succ = b.castSucc
        · rw [hsame]
        · have hab_c : a.succ < b.castSucc := Fin.lt_def.mpr (by
            have h1 : a.val < b.val := hab
            have h2 : a.val + 1 ≠ b.val := fun h => hsame (Fin.ext (by simp [h]))
            simp only [Fin.val_succ, Fin.val_castSucc]; omega)
          by_contra hgt; push Not at hgt
          exact h231 a.succ b.castSucc b.succ hab_c (Fin.lt_def.mpr (by simp)) ⟨hba_val, hgt⟩
      have hvb_lt_va : π mb < π ma := lt_trans (lt_of_lt_of_le hmb2 hbc_le) hma1
      have hne_m : mb ≠ ma := fun h => ne_of_lt hvb_lt_va (by rw [h])
      rcases lt_or_gt_of_ne hne_m with hmb_ma | hma_mb
      · exact h123 b.succ mb ma hmb_gt hmb_ma ⟨hmb1, hvb_lt_va⟩
      · exact h231 b.castSucc ma mb (lt_trans (Fin.lt_def.mpr (by simp)) hma_gt_b) hma_mb
          ⟨hmb2, lt_of_le_of_lt hbc_le hma1⟩

/-- `[ERZ26]` Prop 3.13: every `π ∈ 𝔖_n(132, 321)` has `bdes π ≤ 1`, yielding `HasSimpleNegativeRoots`
    for `{132, 321}` and its `rc`-image `{213, 321}`. -/
theorem B132_321_hasSimpleNegativeRoots (n : ℕ) :
    HasSimpleNegativeRoots (bigDescentPoly n {pat132, pat321}) := by
  refine hasSimpleNegativeRoots_of_bdes_le_one n {pat132, pat321} ?_ ?_
  · refine ⟨1, mem_avoidingPerms.mpr fun p hp => ?_, bdes_one n⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact avoidsPat_one_of_ne_pat123 (by decide)
    · exact avoidsPat_one_of_ne_pat123 (by decide)
  · intro π hπ
    have hav := mem_avoidingPerms.mp hπ
    have h132 := avoids_pat132_of_avoid (hav pat132 (by simp))
    have h321 := (avoids_pat321_iff π).mp (hav pat321 (by simp))
    cases n with
    | zero => simp [bdes]
    | succ m =>
      dsimp only [bdes]
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hne
      wlog hab : a < b generalizing a b
      · exact this b a hb ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
      have hda : π a.succ < π a.castSucc := Fin.lt_def.mpr (by omega)
      have hdb : π b.succ < π b.castSucc := Fin.lt_def.mpr (by omega)
      have hcs_a : a.castSucc < a.succ := Fin.lt_def.mpr (by simp)
      have hcs_b : b.castSucc < b.succ := Fin.lt_def.mpr (by simp)
      have hab_lt : a.succ < b.castSucc := by
        by_contra hle; push Not at hle
        have heq : a.succ = b.castSucc := Fin.ext (by
          have h1 : a.val < b.val := hab
          have h2 : b.castSucc.val ≤ a.succ.val := hle
          simp only [Fin.val_castSucc, Fin.val_succ] at h2 ⊢; omega)
        exact h321 a.castSucc a.succ b.succ hcs_a (by rw [heq]; exact hcs_b)
          ⟨by rw [heq]; exact hdb, hda⟩
      have has_lt_bs : π a.succ < π b.succ := by
        by_contra hle; push Not at hle
        have hlt : π b.succ < π a.succ := lt_of_le_of_ne hle (fun h =>
          ne_of_lt (lt_trans hab_lt hcs_b) (π.injective h.symm))
        exact h321 a.castSucc a.succ b.succ hcs_a (lt_trans hab_lt hcs_b) ⟨hlt, hda⟩
      exact h132 a.succ b.castSucc b.succ hab_lt hcs_b ⟨has_lt_bs, hdb⟩

/-- **Erdős–Szekeres (`[ERZ26]` Prop 3.15):** `𝔖_n(123, 321) = ∅` for all `n ≥ 5`, hence
    `B_n(t; 123, 321) = 0`. -/
theorem B123_321_eq_zero_of_ge_five {n : ℕ} (hn : 5 ≤ n) :
    bigDescentPoly n {pat123, pat321} = 0 := by
  unfold bigDescentPoly
  suffices hemp : avoidingPerms n {pat123, pat321} = ∅ by rw [hemp, Finset.sum_empty]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  have hav := mem_avoidingPerms.mp hπ
  have h123 := (avoids_pat123_iff π).mp (hav pat123 (by simp))
  have h321 := (avoids_pat321_iff π).mp (hav pat321 (by simp))
  let emb : Fin 5 → Fin n := fun i => ⟨i.val, by omega⟩
  have hemb : StrictMono emb := fun a b hab => hab
  let f : Fin 5 → Bool × Bool := fun i =>
    (decide (∃ j : Fin 5, j < i ∧ π (emb j) < π (emb i)),
     decide (∃ j : Fin 5, j < i ∧ π (emb i) < π (emb j)))
  have hcard : Fintype.card (Bool × Bool) < Fintype.card (Fin 5) := by decide
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨a, b, hne, heq⟩
  wlog hab : a < b generalizing a b
  · exact this b a (Ne.symm hne) heq.symm (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
  have hne_val : π (emb a) ≠ π (emb b) := fun h => hne (hemb.injective (π.injective h))
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hb_t : (f b).1 = true := by simp [f]; exact ⟨a, hab, hlt⟩
    have ha_t : (f a).1 = true := by rw [heq]; exact hb_t
    simp only [f, decide_eq_true_eq] at ha_t
    rcases ha_t with ⟨c, hca, hca_v⟩
    exact h123 (emb c) (emb a) (emb b) (hemb hca) (hemb hab) ⟨hca_v, hlt⟩
  · have hb_t : (f b).2 = true := by simp [f]; exact ⟨a, hab, hgt⟩
    have ha_t : (f a).2 = true := by rw [heq]; exact hb_t
    simp only [f, decide_eq_true_eq] at ha_t
    rcases ha_t with ⟨c, hca, hca_v⟩
    exact h321 (emb c) (emb a) (emb b) (hemb hca) (hemb hab) ⟨hgt, hca_v⟩

private def avoids123_321B {n : ℕ} (π : Equiv.Perm (Fin n)) : Bool :=
  decide ((∀ i j k : Fin n, i < j → j < k → ¬(π i < π j ∧ π j < π k)) ∧
          (∀ i j k : Fin n, i < j → j < k → ¬(π k < π j ∧ π j < π i)))

private theorem avoidingPerms_123_321_eq_filter (n : ℕ) :
    avoidingPerms n {pat123, pat321} = Finset.univ.filter (fun π => avoids123_321B π = true) := by
  ext π
  rw [mem_avoidingPerms, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, avoids123_321B, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨(avoids_pat123_iff π).mp (h pat123 (by simp)), (avoids_pat321_iff π).mp (h pat321 (by simp))⟩
  · intro ⟨h1, h2⟩ p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (avoids_pat123_iff π).mpr h1
    · exact (avoids_pat321_iff π).mpr h2

/-- Exact direct `Equiv.Perm (Fin 4)` witness `B_4(t; 123, 321) = (X + 1)^2` (`[ERZ26]` Prop 3.15). -/
theorem B123_321_four : bigDescentPoly 4 {pat123, pat321} = (Polynomial.X + 1) ^ 2 := by
  unfold bigDescentPoly
  rw [avoidingPerms_123_321_eq_filter]
  set S := Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => avoids123_321B π = true)
  have hpart : S = S.filter (fun π => bdes π = 0) ∪
      (S.filter (fun π => bdes π = 1) ∪ S.filter (fun π => bdes π = 2)) := by decide
  have hd1 : Disjoint (S.filter (fun π => bdes π = 0))
      (S.filter (fun π => bdes π = 1) ∪ S.filter (fun π => bdes π = 2)) := by decide
  have hd2 : Disjoint (S.filter (fun π => bdes π = 1)) (S.filter (fun π => bdes π = 2)) := by decide
  have hc0 : (S.filter (fun π => bdes π = 0)).card = 1 := by decide
  have hc1 : (S.filter (fun π => bdes π = 1)).card = 2 := by decide
  have hc2 : (S.filter (fun π => bdes π = 2)).card = 1 := by decide
  have hs0 : ∑ π ∈ S.filter (fun π => bdes π = 0), (Polynomial.X : Polynomial ℝ) ^ (bdes π) = 1 := by
    have hconst : ∀ π ∈ S.filter (fun π => bdes π = 0), (Polynomial.X : Polynomial ℝ) ^ (bdes π) = 1 :=
      fun π hπ => by rw [(Finset.mem_filter.mp hπ).2, pow_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc0]; simp
  have hs1 : ∑ π ∈ S.filter (fun π => bdes π = 1), (Polynomial.X : Polynomial ℝ) ^ (bdes π) =
      2 * Polynomial.X := by
    have hconst : ∀ π ∈ S.filter (fun π => bdes π = 1), (Polynomial.X : Polynomial ℝ) ^ (bdes π) = Polynomial.X :=
      fun π hπ => by rw [(Finset.mem_filter.mp hπ).2, pow_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc1]; simp [two_smul, two_mul]
  have hs2 : ∑ π ∈ S.filter (fun π => bdes π = 2), (Polynomial.X : Polynomial ℝ) ^ (bdes π) =
      Polynomial.X ^ 2 := by
    have hconst : ∀ π ∈ S.filter (fun π => bdes π = 2), (Polynomial.X : Polynomial ℝ) ^ (bdes π) = Polynomial.X ^ 2 :=
      fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hc2]; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hd1, Finset.sum_union hd2, hs0, hs1, hs2]; ring

theorem B123_321_isRealRooted_of_le_four {n : ℕ} (hn : n ≤ 4) :
    IsRealRooted (bigDescentPoly n {pat123, pat321}) := by
  have hconst_rr : ∀ c : ℝ, 0 < c → IsRealRooted (Polynomial.C c) := fun c hc =>
    ⟨Polynomial.C_ne_zero.mpr hc.ne', Polynomial.Splits.C c⟩
  match n with
  | 0 =>
    have h0 : bigDescentPoly 0 {pat123, pat321} = Polynomial.C 1 := by
      unfold bigDescentPoly; rw [avoidingPerms_123_321_eq_filter]
      have hs : Finset.univ.filter (fun π : Equiv.Perm (Fin 0) => avoids123_321B π = true) = {1} := by decide
      rw [hs, Finset.sum_singleton, bdes_one]; simp
    rw [h0]; exact hconst_rr 1 one_pos
  | 1 =>
    have h1 : bigDescentPoly 1 {pat123, pat321} = Polynomial.C 1 := by
      unfold bigDescentPoly; rw [avoidingPerms_123_321_eq_filter]
      have hs : Finset.univ.filter (fun π : Equiv.Perm (Fin 1) => avoids123_321B π = true) = {1} := by decide
      rw [hs, Finset.sum_singleton, bdes_one]; simp
    rw [h1]; exact hconst_rr 1 one_pos
  | 2 =>
    have h2 : bigDescentPoly 2 {pat123, pat321} = Polynomial.C 2 := by
      unfold bigDescentPoly; rw [avoidingPerms_123_321_eq_filter]
      set S := Finset.univ.filter (fun π : Equiv.Perm (Fin 2) => avoids123_321B π = true)
      have hb0 : ∀ π ∈ S, (Polynomial.X : Polynomial ℝ) ^ (bdes π) = 1 := fun π hπ => by
        have h : ∀ σ ∈ S, bdes σ = 0 := by decide
        rw [h π hπ, pow_zero]
      have hc : S.card = 2 := by decide
      rw [Finset.sum_congr rfl hb0, Finset.sum_const, hc, nsmul_eq_mul, mul_one]
      exact (map_ofNat Polynomial.C 2).symm
    rw [h2]; exact hconst_rr 2 (by norm_num)
  | 3 =>
    refine hasSimpleNegativeRoots_implies_isRealRooted _ ?_
    refine hasSimpleNegativeRoots_of_bdes_le_one 3 {pat123, pat321} ?_ ?_
    · rw [avoidingPerms_123_321_eq_filter]
      refine ⟨Equiv.swap 0 1, by decide, by decide⟩
    · intro π hπ; rw [avoidingPerms_123_321_eq_filter] at hπ
      have hle : ∀ σ ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin 3) => avoids123_321B p = true),
          bdes σ ≤ 1 := by decide
      exact hle π hπ
  | 4 =>
    rw [B123_321_four]
    refine ⟨fun h0 => ?_, ?_⟩
    · have := congrArg (Polynomial.eval 0) h0; norm_num at this
    · rw [sq]
      exact Polynomial.Splits.mul (by simpa using Polynomial.Splits.X_add_C (1 : ℝ))
        (by simpa using Polynomial.Splits.X_add_C (1 : ℝ))

/-! ### 2. Excluded Class Counterexample `B_7(t; 123, 132)` (`[ERZ26]` Thm 3.5) -/

/-- Exact pattern characterization: `π` avoids `{123, 132}` iff no entry has two larger entries
    to its right. -/
theorem avoids_123_132_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsSet {pat123, pat132} π ↔
      ∀ i j k : Fin n, i < j → j < k → ¬(π i < π j ∧ π i < π k) := by
  constructor
  · intro hav i j k hij hjk ⟨hij_v, hik_v⟩
    have hne : π j ≠ π k := fun h => ne_of_lt hjk (π.injective h)
    rcases lt_or_gt_of_ne hne with hjk_v | hkj_v
    · exact (avoids_pat123_iff π).mp (hav pat123 (by simp)) i j k hij hjk ⟨hij_v, hjk_v⟩
    · exact avoids_pat132_of_avoid (hav pat132 (by simp)) i j k hij hjk ⟨hik_v, hkj_v⟩
  · intro h p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (avoids_pat123_iff π).mpr fun i j k hij hjk ⟨h1, h2⟩ => h i j k hij hjk ⟨h1, lt_trans h1 h2⟩
    · rintro ⟨f, hf, hord⟩
      exact h (f 0) (f 1) (f 2) (hf (by decide : (0 : Fin 3) < 1)) (hf (by decide : (1 : Fin 3) < 2))
        ⟨(hord 0 1).mp (by decide), (hord 0 2).mp (by decide)⟩

/-- Every `π ∈ 𝔖_{n+2}(123, 132)` starts with either `n + 1` or `n`. -/
theorem avoids_123_132_first_top_two {n : ℕ} {π : Equiv.Perm (Fin (n + 2))}
    (hπ : AvoidsSet {pat123, pat132} π) :
    π 0 = Fin.last (n + 1) ∨ π 0 = ⟨n, by omega⟩ := by
  by_contra hne; push Not at hne
  have hlt : (π 0).val < n := by
    have h1 := (π 0).isLt
    have h2 : (π 0).val ≠ n + 1 := fun h => hne.1 (Fin.ext h)
    have h3 : (π 0).val ≠ n := fun h => hne.2 (Fin.ext h)
    omega
  set j : Fin (n + 2) := π.symm (Fin.last (n + 1))
  set k : Fin (n + 2) := π.symm ⟨n, by omega⟩
  have hj0 : (0 : Fin (n + 2)) < j := Fin.pos_iff_ne_zero.mpr fun h => hne.1 (by
    simpa [j, h] using Equiv.apply_symm_apply π (Fin.last (n + 1)))
  have hk0 : (0 : Fin (n + 2)) < k := Fin.pos_iff_ne_zero.mpr fun h => hne.2 (by
    simpa [k, h] using Equiv.apply_symm_apply π (⟨n, by omega⟩ : Fin (n + 2)))
  have hjk_ne : j ≠ k := fun heq => by
    have := congrArg (fun x => (π x).val) heq; simp [j, k] at this
  have hpj : π 0 < π j := Fin.lt_def.mpr (by
    have h1 : π j = Fin.last (n + 1) := Equiv.apply_symm_apply π _
    rw [h1, Fin.val_last]; omega)
  have hpk : π 0 < π k := Fin.lt_def.mpr (by
    have h1 : π k = ⟨n, by omega⟩ := Equiv.apply_symm_apply π _
    rw [h1]; exact hlt)
  have hav := (avoids_123_132_iff π).mp hπ
  rcases lt_or_gt_of_ne hjk_ne with hjk | hkj
  · exact hav 0 j k hj0 hjk ⟨hpj, hpk⟩
  · exact hav 0 k j hk0 hkj ⟨hpk, hpj⟩

/-- Prepend `n` at index `0`, place `σ : Equiv.Perm (Fin (n + 1))` at `1..n+1` lifting value `n` to `n+1`. -/
def prependSec123 (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) where
  toFun i :=
    if h : i.val = 0 then ⟨n, by omega⟩
    else
      let v := (σ ⟨i.val - 1, by omega⟩).val
      if hv : v = n then Fin.last (n + 1) else ⟨v, by omega⟩
  invFun y :=
    if h1 : y.val = n then 0
    else if h2 : y.val = n + 1 then ⟨(σ.symm (Fin.last n)).val + 1, by have := (σ.symm (Fin.last n)).isLt; omega⟩
    else ⟨(σ.symm ⟨y.val, by omega⟩).val + 1, by have := (σ.symm ⟨y.val, by omega⟩).isLt; omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h : i.val = 0
    · simp [h]
    · simp only [h, ↓reduceDIte]
      by_cases hv : (σ ⟨i.val - 1, by omega⟩).val = n
      · simp only [hv, ↓reduceDIte, Fin.val_last, show ¬(n + 1 = n) by omega, ↓reduceDIte]
        have hEq : σ ⟨i.val - 1, by omega⟩ = Fin.last n := Fin.ext hv
        rw [← hEq, Equiv.symm_apply_apply]; dsimp only; omega
      · have hlt := (σ ⟨i.val - 1, by omega⟩).isLt
        simp only [hv, ↓reduceDIte, show ¬((σ ⟨i.val - 1, by omega⟩).val = n + 1) by omega]
        have hEq : (⟨(σ ⟨i.val - 1, by omega⟩).val, by omega⟩ : Fin (n + 1)) = σ ⟨i.val - 1, by omega⟩ := by ext; rfl
        rw [hEq, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv y := by
    ext; dsimp only
    by_cases h1 : y.val = n
    · simp [h1]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : y.val = n + 1
      · simp only [h2, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hEq : (⟨(σ.symm (Fin.last n)).val, (σ.symm (Fin.last n)).isLt⟩ : Fin (n + 1)) = σ.symm (Fin.last n) := by ext; rfl
        have hval : (σ ⟨(σ.symm (Fin.last n)).val, (σ.symm (Fin.last n)).isLt⟩).val = n := by
          rw [hEq, Equiv.apply_symm_apply, Fin.val_last]
        simp only [Fin.val_last, hval, ↓reduceDIte]
      · simp only [h2, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hEq : (⟨(σ.symm ⟨y.val, by omega⟩).val, (σ.symm ⟨y.val, by omega⟩).isLt⟩ : Fin (n + 1)) =
            σ.symm ⟨y.val, by omega⟩ := by ext; rfl
        have hval : (σ ⟨(σ.symm ⟨y.val, by omega⟩).val, (σ.symm ⟨y.val, by omega⟩).isLt⟩).val = y.val := by
          rw [hEq, Equiv.apply_symm_apply]
        simp only [hval, h1, ↓reduceDIte]

theorem prependSec123_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    prependSec123 n σ 0 = ⟨n, by omega⟩ := by
  ext; simp [prependSec123]

theorem prependSec123_apply_ne {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) {i : Fin (n + 2)} (hi : i.val ≠ 0) :
    (prependSec123 n σ i).val =
      if (σ ⟨i.val - 1, by omega⟩).val = n then n + 1 else (σ ⟨i.val - 1, by omega⟩).val := by
  simp only [prependSec123, Equiv.coe_fn_mk, hi, ↓reduceDIte]
  split_ifs <;> simp

theorem prependMax213_avoids_123_132 {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    AvoidsSet {pat123, pat132} (prependMax213 n σ) ↔ AvoidsSet {pat123, pat132} σ := by
  rw [avoids_123_132_iff, avoids_123_132_iff]
  constructor
  · intro h i j k hij hjk hlt
    apply h ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    simp only [Fin.lt_def, prependMax213_apply_ne _ (show (⟨i.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp),
      prependMax213_apply_ne _ (show (⟨j.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp),
      prependMax213_apply_ne _ (show (⟨k.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp)]
    have heqi : (⟨(⟨i.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = i := by ext; simp
    have heqj : (⟨(⟨j.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = j := by ext; simp
    have heqk : (⟨(⟨k.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = k := by ext; simp
    rw [heqi, heqj, heqk]; exact hlt
  · intro h i j k hij hjk hlt
    have hj : j.val ≠ 0 := by omega
    have hk : k.val ≠ 0 := by omega
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi; rw [hi0] at hlt
      simp only [Fin.lt_def, prependMax213_apply_zero, Fin.val_last, prependMax213_apply_ne _ hj] at hlt
      have := (σ ⟨j.val - 1, by omega⟩).isLt; omega
    · simp only [Fin.lt_def, prependMax213_apply_ne _ hi, prependMax213_apply_ne _ hj,
        prependMax213_apply_ne _ hk] at hlt
      exact h ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hlt

theorem prependSec123_avoids_123_132 {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))} :
    AvoidsSet {pat123, pat132} (prependSec123 n σ) ↔ AvoidsSet {pat123, pat132} σ := by
  have hord : ∀ a b : Fin (n + 1),
      (if a.val = n then n + 1 else a.val) < (if b.val = n then n + 1 else b.val) ↔ a.val < b.val := by
    intro a b; have ha := a.isLt; have hb := b.isLt; split_ifs <;> omega
  rw [avoids_123_132_iff, avoids_123_132_iff]
  constructor
  · intro h i j k hij hjk hlt
    apply h ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    simp only [Fin.lt_def, prependSec123_apply_ne _ (show (⟨i.val + 1, by omega⟩ : Fin (n + 2)).val ≠ 0 by simp),
      prependSec123_apply_ne _ (show (⟨j.val + 1, by omega⟩ : Fin (n + 2)).val ≠ 0 by simp),
      prependSec123_apply_ne _ (show (⟨k.val + 1, by omega⟩ : Fin (n + 2)).val ≠ 0 by simp)]
    have heqi : (⟨(⟨i.val + 1, by omega⟩ : Fin (n + 2)).val - 1, by simp; omega⟩ : Fin (n + 1)) = i := by ext; simp
    have heqj : (⟨(⟨j.val + 1, by omega⟩ : Fin (n + 2)).val - 1, by simp; omega⟩ : Fin (n + 1)) = j := by ext; simp
    have heqk : (⟨(⟨k.val + 1, by omega⟩ : Fin (n + 2)).val - 1, by simp; omega⟩ : Fin (n + 1)) = k := by ext; simp
    rw [heqi, heqj, heqk, hord, hord]; exact hlt
  · intro h i j k hij hjk hlt
    have hj : j.val ≠ 0 := by omega
    have hk : k.val ≠ 0 := by omega
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi; rw [hi0] at hlt
      simp only [Fin.lt_def, prependSec123_apply_zero, prependSec123_apply_ne _ hj,
        prependSec123_apply_ne _ hk] at hlt
      have h1 := (σ ⟨j.val - 1, by omega⟩).isLt
      have h2 := (σ ⟨k.val - 1, by omega⟩).isLt
      have hj_eq : (σ ⟨j.val - 1, by omega⟩).val = n := by split_ifs at hlt <;> omega
      have hk_eq : (σ ⟨k.val - 1, by omega⟩).val = n := by split_ifs at hlt <;> omega
      have heq := σ.injective (Fin.ext (hj_eq.trans hk_eq.symm))
      have := congrArg Fin.val heq; dsimp only at this; omega
    · simp only [Fin.lt_def, prependSec123_apply_ne _ hi, prependSec123_apply_ne _ hj,
        prependSec123_apply_ne _ hk, hord] at hlt
      exact h ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hlt

/-- Unique 2-way decomposition of `𝔖_{n+2}(123, 132)`. -/
theorem decomp_123_132 {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (hπ : AvoidsSet {pat123, pat132} π) :
    (∃ σ : Equiv.Perm (Fin (n + 1)), AvoidsSet {pat123, pat132} σ ∧ π = prependMax213 (n + 1) σ) ∨
    (∃ σ : Equiv.Perm (Fin (n + 1)), AvoidsSet {pat123, pat132} σ ∧ π = prependSec123 n σ) := by
  rcases avoids_123_132_first_top_two hπ with htop | hsec
  · left
    let σ : Equiv.Perm (Fin (n + 1)) := {
      toFun := fun i => ⟨(π ⟨i.val + 1, by omega⟩).val, by
        have hlt := (π ⟨i.val + 1, by omega⟩).isLt
        have hne : π ⟨i.val + 1, by omega⟩ ≠ Fin.last (n + 1) := by
          rw [← htop]; intro heq; have := congrArg Fin.val (π.injective heq); simp at this
        have hne' : (π ⟨i.val + 1, by omega⟩).val ≠ n + 1 := fun h => hne (Fin.ext h)
        omega⟩
      invFun := fun y => ⟨(π.symm ⟨y.val, by omega⟩).val - 1, by
        have hlt := (π.symm ⟨y.val, by omega⟩).isLt
        have hne : π.symm ⟨y.val, by omega⟩ ≠ 0 := by
          intro heq; have := congrArg (fun x => (π x).val) heq
          rw [Equiv.apply_symm_apply, htop, Fin.val_last] at this
          have hy := y.isLt; dsimp only at this; omega
        have hpos : 0 < (π.symm ⟨y.val, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        omega⟩
      left_inv := fun i => by
        ext; dsimp only
        have heq : (⟨(π ⟨i.val + 1, by omega⟩).val, by have := (π ⟨i.val + 1, by omega⟩).isLt; omega⟩ : Fin (n + 2)) =
            π ⟨i.val + 1, by omega⟩ := by ext; rfl
        rw [heq, Equiv.symm_apply_apply]; simp
      right_inv := fun y => by
        ext; dsimp only
        have hne : π.symm ⟨y.val, by omega⟩ ≠ 0 := by
          intro heq; have := congrArg (fun x => (π x).val) heq
          rw [Equiv.apply_symm_apply, htop, Fin.val_last] at this
          have hy := y.isLt; dsimp only at this; omega
        have hpos : 0 < (π.symm ⟨y.val, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have heq : (⟨(π.symm ⟨y.val, by omega⟩).val - 1 + 1, by have := (π.symm ⟨y.val, by omega⟩).isLt; omega⟩ : Fin (n + 2)) =
            π.symm ⟨y.val, by omega⟩ := by ext; dsimp only; omega
        rw [heq, Equiv.apply_symm_apply] }
    have heq : π = prependMax213 (n + 1) σ := by
      ext i; by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi; rw [this, htop, prependMax213_apply_zero]
      · rw [prependMax213_apply_ne _ hi]; dsimp only [σ, Equiv.coe_fn_mk]
        have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 2)) = i := by ext; dsimp only; omega
        rw [hi']
    exact ⟨σ, prependMax213_avoids_123_132.mp (heq ▸ hπ), heq⟩
  · right
    let σ : Equiv.Perm (Fin (n + 1)) := {
      toFun := fun i =>
        let v := (π ⟨i.val + 1, by omega⟩).val
        if hv : v = n + 1 then Fin.last n else ⟨v, by
          have hlt := (π ⟨i.val + 1, by omega⟩).isLt
          have hne : π ⟨i.val + 1, by omega⟩ ≠ ⟨n, by omega⟩ := by
            rw [← hsec]; intro heq; have := congrArg Fin.val (π.injective heq); simp at this
          have hne' : v ≠ n := fun h => hne (Fin.ext h)
          omega⟩
      invFun := fun y =>
        if hy : y.val = n then ⟨(π.symm (Fin.last (n + 1))).val - 1, by
          have hlt := (π.symm (Fin.last (n + 1))).isLt
          have hne : π.symm (Fin.last (n + 1)) ≠ 0 := by
            intro heq; have := congrArg (fun x => (π x).val) heq
            rw [Equiv.apply_symm_apply, hsec, Fin.val_last] at this; dsimp only at this; omega
          have hpos : 0 < (π.symm (Fin.last (n + 1))).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          omega⟩
        else ⟨(π.symm ⟨y.val, by omega⟩).val - 1, by
          have hlt := (π.symm ⟨y.val, by omega⟩).isLt
          have hne : π.symm ⟨y.val, by omega⟩ ≠ 0 := by
            intro heq; have := congrArg (fun x => (π x).val) heq
            rw [Equiv.apply_symm_apply, hsec] at this; dsimp only at this; exact hy this
          have hpos : 0 < (π.symm ⟨y.val, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          omega⟩
      left_inv := fun i => by
        ext; dsimp only
        by_cases hv : (π ⟨i.val + 1, by omega⟩).val = n + 1
        · simp only [hv, ↓reduceDIte, Fin.val_last]
          have hEq : Fin.last (n + 1) = π ⟨i.val + 1, by omega⟩ := Fin.ext hv.symm
          rw [hEq, Equiv.symm_apply_apply]; simp
        · have hne : (π ⟨i.val + 1, by omega⟩).val ≠ n := by
            intro h; have h1 : π ⟨i.val + 1, by omega⟩ = π 0 := by rw [hsec]; exact Fin.ext h
            have := congrArg Fin.val (π.injective h1); simp at this
          simp only [hv, ↓reduceDIte, hne]
          have hEq : (⟨(π ⟨i.val + 1, by omega⟩).val, by have := (π ⟨i.val + 1, by omega⟩).isLt; omega⟩ : Fin (n + 2)) =
              π ⟨i.val + 1, by omega⟩ := by ext; rfl
          rw [hEq, Equiv.symm_apply_apply]; simp
      right_inv := fun y => by
        ext; dsimp only
        by_cases hy : y.val = n
        · simp only [hy, ↓reduceDIte]
          have hne : π.symm (Fin.last (n + 1)) ≠ 0 := by
            intro heq; have := congrArg (fun x => (π x).val) heq
            rw [Equiv.apply_symm_apply, hsec, Fin.val_last] at this; dsimp only at this; omega
          have hpos : 0 < (π.symm (Fin.last (n + 1))).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          have hval : (π ⟨(π.symm (Fin.last (n + 1))).val - 1 + 1, by have := (π.symm (Fin.last (n + 1))).isLt; omega⟩).val = n + 1 := by
            have hEq : (⟨(π.symm (Fin.last (n + 1))).val - 1 + 1, by have := (π.symm (Fin.last (n + 1))).isLt; omega⟩ : Fin (n + 2)) =
                π.symm (Fin.last (n + 1)) := by ext; dsimp only; omega
            rw [hEq, Equiv.apply_symm_apply, Fin.val_last]
          simp [hval]
        · simp only [hy, ↓reduceDIte]
          have hne : π.symm ⟨y.val, by omega⟩ ≠ 0 := by
            intro heq; have := congrArg (fun x => (π x).val) heq
            rw [Equiv.apply_symm_apply, hsec] at this; dsimp only at this; exact hy this
          have hpos : 0 < (π.symm ⟨y.val, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
          have hval : (π ⟨(π.symm ⟨y.val, by omega⟩).val - 1 + 1, by have := (π.symm ⟨y.val, by omega⟩).isLt; omega⟩).val = y.val := by
            have hEq : (⟨(π.symm ⟨y.val, by omega⟩).val - 1 + 1, by have := (π.symm ⟨y.val, by omega⟩).isLt; omega⟩ : Fin (n + 2)) =
                π.symm ⟨y.val, by omega⟩ := by ext; dsimp only; omega
            rw [hEq, Equiv.apply_symm_apply]
          simp [hval, show ¬(y.val = n + 1) by omega] }
    have heq : π = prependSec123 n σ := by
      ext i; by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi; rw [this, hsec, prependSec123_apply_zero]
      · rw [prependSec123_apply_ne _ hi]; dsimp only [σ, Equiv.coe_fn_mk]
        have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 2)) = i := by ext; dsimp only; omega
        have hval : (π ⟨i.val - 1 + 1, by omega⟩).val = (π i).val := congrArg (fun x => (π x).val) hi'
        by_cases hv : (π ⟨i.val - 1 + 1, by omega⟩).val = n + 1
        · simp only [hv, ↓reduceDIte, Fin.val_last, ↓reduceIte]; omega
        · have hne : (π ⟨i.val - 1 + 1, by omega⟩).val ≠ n := by
            intro h; have h1 : π i = π 0 := by rw [hsec]; exact Fin.ext (hval.symm.trans h)
            exact hi (congrArg Fin.val (π.injective h1))
          simp only [hv, ↓reduceDIte, hne, ↓reduceIte]; exact hval.symm
    exact ⟨σ, prependSec123_avoids_123_132.mp (heq ▸ hπ), heq⟩

/-- Pure-`List ℕ` big-descent counter. -/
def bdesList : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b + 1 < a then 1 else 0) + bdesList (b :: rest)

/-- Value list of a permutation `π : Equiv.Perm (Fin n)`. -/
def permToList {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i : Fin n => (π i).val

theorem bdesList_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ),
    bdesList (List.ofFn f) =
      match n with
      | 0 => 0
      | m + 1 => (Finset.univ.filter fun k : Fin m => f k.succ + 1 < f k.castSucc).card
  | 0, _ => rfl
  | 1, f => by simp [bdesList]
  | m + 2, f => by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [bdesList]
      rw [← List.ofFn_succ (f := fun i : Fin (m + 1) => f i.succ),
        bdesList_ofFn (fun i : Fin (m + 1) => f i.succ)]
      have hsplit : (Finset.univ.filter fun k : Fin (m + 1) => f k.succ + 1 < f k.castSucc) =
          (Finset.univ.filter fun k : Fin (m + 1) => k.val = 0 ∧ f k.succ + 1 < f k.castSucc) ∪
          (Finset.univ.filter fun k : Fin (m + 1) => k.val ≠ 0 ∧ f k.succ + 1 < f k.castSucc) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
      rw [hsplit, Finset.card_union_of_disjoint (by rw [Finset.disjoint_filter]; intro k _ h1 h2; exact h2.1 h1.1)]
      congr 1
      · split_ifs with h0
        · have hsing : (Finset.univ.filter fun k : Fin (m + 1) => k.val = 0 ∧ f k.succ + 1 < f k.castSucc) = {0} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
            exact ⟨fun h => h.1, fun hk => ⟨hk, by have : k = 0 := Fin.ext hk; subst this; exact h0⟩⟩
          rw [hsing, Finset.card_singleton]
        · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ ⟨hk, hlt⟩; have : k = 0 := Fin.ext hk; subst this; exact h0 hlt
      · symm
        refine Finset.card_bij (fun k hk => ⟨k.val - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have h1 : (⟨k.val - 1, by omega⟩ : Fin m).succ.succ = k.succ := by ext; simp; omega
          have h2 : (⟨k.val - 1, by omega⟩ : Fin m).castSucc.succ = k.castSucc := by ext; simp; omega
          rw [h1, h2]; exact hk.2
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hval := congrArg Fin.val hab; dsimp only at hval; exact Fin.ext (by omega)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨j.succ, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by simp, by simpa [Fin.castSucc_succ] using hj⟩

theorem bdesList_permToList {n : ℕ} (π : Equiv.Perm (Fin n)) :
    bdesList (permToList π) = bdes π := by
  unfold permToList; rw [bdesList_ofFn]; cases n <;> rfl

theorem permToList_prependMax213 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permToList (prependMax213 n σ) = n :: permToList σ := by
  unfold permToList
  rw [List.ofFn_succ, prependMax213_apply_zero, Fin.val_last]
  congr 1

theorem permToList_prependSec123 {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    permToList (prependSec123 n σ) =
      n :: (permToList σ).map (fun x => if x = n then n + 1 else x) := by
  unfold permToList
  rw [List.ofFn_succ, prependSec123_apply_zero, List.map_ofFn]
  congr 1; exact congrArg List.ofFn (funext fun i => by
    rw [prependSec123_apply_ne _ (by simp)]
    have hi : (⟨i.succ.val - 1, by simp; omega⟩ : Fin (n + 1)) = i := by ext; simp
    rw [hi]; rfl)

/-- Exact 2-way list generator for `𝔖_n(123, 132)` (`2^{n-1}` lists for `n ≥ 1`). -/
def gen123_132L : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[0]]
  | n + 2 =>
    let prev := gen123_132L (n + 1)
    prev.map (fun l => (n + 1) :: l) ++
    prev.map (fun l => n :: l.map (fun x => if x = n then n + 1 else x))

/-- Pure-`Nat` polynomial summation of `X^(bdesList l)` over a list of permutations. -/
def bdesListPoly : List (List ℕ) → List ℕ
  | [] => []
  | l :: ls => natPolyAdd (List.replicate (bdesList l) 0 ++ [1]) (bdesListPoly ls)

theorem polyOfNatList_replicate_one (k : ℕ) :
    polyOfNatList (List.replicate k 0 ++ [1]) = Polynomial.X ^ k := by
  induction k with
  | zero => simp [polyOfNatList]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, polyOfNatList, ih, Nat.cast_zero, map_zero, zero_add, pow_succ']

theorem polyOfNatList_bdesListPoly (ls : List (List ℕ)) :
    polyOfNatList (bdesListPoly ls) = (ls.map fun l => (Polynomial.X : Polynomial ℝ) ^ (bdesList l)).sum := by
  induction ls with
  | nil => simp [bdesListPoly, polyOfNatList]
  | cons l ls ih =>
    rw [bdesListPoly, polyOfNatList_add, polyOfNatList_replicate_one, ih, List.map_cons, List.sum_cons]

private theorem finset_union_val_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h]; rfl

theorem avoidingPerms_123_132_map_list (n : ℕ) :
    (avoidingPerms n {pat123, pat132}).val.map permToList = (gen123_132L n : Multiset (List ℕ)) := by
  induction n with
  | zero =>
    have h : avoidingPerms 0 {pat123, pat132} = {1} := by
      ext π; rw [mem_avoidingPerms, Finset.mem_singleton]
      exact ⟨fun _ => by ext i; exact Fin.elim0 i, fun h => by subst h; rw [avoids_123_132_iff]; intro i; exact Fin.elim0 i⟩
    rw [h]; rfl
  | succ r ihr =>
    cases r with
    | zero =>
      have h : avoidingPerms 1 {pat123, pat132} = {1} := by
        ext π; rw [mem_avoidingPerms, Finset.mem_singleton]
        exact ⟨fun _ => by ext i; fin_cases i; simp, fun h => by subst h; rw [avoids_123_132_iff]; intro i j k hij; omega⟩
      rw [h]; rfl
    | succ s =>
      have hpart_s : avoidingPerms (s + 2) {pat123, pat132} =
          (avoidingPerms (s + 1) {pat123, pat132}).image (prependMax213 (s + 1)) ∪
          (avoidingPerms (s + 1) {pat123, pat132}).image (prependSec123 s) := by
        ext π; simp only [Finset.mem_union, Finset.mem_image, mem_avoidingPerms]
        constructor
        · intro hπ; rcases decomp_123_132 π hπ with ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
          · exact Or.inl ⟨σ, hσ, rfl⟩
          · exact Or.inr ⟨σ, hσ, rfl⟩
        · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩)
          · exact prependMax213_avoids_123_132.mpr hσ
          · exact prependSec123_avoids_123_132.mpr hσ
      have hdisj_s : Disjoint
          ((avoidingPerms (s + 1) {pat123, pat132}).image (prependMax213 (s + 1)))
          ((avoidingPerms (s + 1) {pat123, pat132}).image (prependSec123 s)) := by
        rw [Finset.disjoint_left]; intro π h1 h2
        rcases Finset.mem_image.mp h1 with ⟨σ1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨σ2, _, heq⟩
        have h := congrArg (fun p : Equiv.Perm (Fin (s + 2)) => (p 0).val) heq
        rw [prependSec123_apply_zero, prependMax213_apply_zero, Fin.val_last] at h
        dsimp only at h; omega
      have hinj1_s : Set.InjOn (prependMax213 (s + 1)) (avoidingPerms (s + 1) {pat123, pat132}) := by
        intro a _ b _ hab; ext i
        have h := congrArg (fun p : Equiv.Perm (Fin (s + 2)) => (p ⟨i.val + 1, by omega⟩).val) hab
        rw [prependMax213_apply_ne _ (by simp), prependMax213_apply_ne _ (by simp)] at h
        have hi : (⟨(⟨i.val + 1, by omega⟩ : Fin (s + 2)).val - 1, by simp; omega⟩ : Fin (s + 1)) = i := by ext; simp
        rw [hi] at h; exact h
      have hinj2_s : Set.InjOn (prependSec123 s) (avoidingPerms (s + 1) {pat123, pat132}) := by
        intro a _ b _ hab; ext i
        have h := congrArg (fun p : Equiv.Perm (Fin (s + 2)) => (p ⟨i.val + 1, by omega⟩).val) hab
        rw [prependSec123_apply_ne _ (by simp), prependSec123_apply_ne _ (by simp)] at h
        have hi : (⟨(⟨i.val + 1, by omega⟩ : Fin (s + 2)).val - 1, by simp; omega⟩ : Fin (s + 1)) = i := by ext; simp
        rw [hi] at h; have ha := (a i).isLt; have hb := (b i).isLt; split_ifs at h <;> omega
      rw [hpart_s, finset_union_val_of_disjoint hdisj_s, Multiset.map_add,
        Finset.image_val_of_injOn hinj1_s, Finset.image_val_of_injOn hinj2_s,
        Multiset.map_map, Multiset.map_map]
      have hf1 : permToList ∘ prependMax213 (s + 1) = (fun l => (s + 1) :: l) ∘ permToList := by
        funext σ; exact permToList_prependMax213 σ
      have hf2 : permToList ∘ prependSec123 s =
          (fun l => s :: l.map (fun x => if x = s then s + 1 else x)) ∘ permToList := by
        funext σ; exact permToList_prependSec123 σ
      rw [hf1, hf2, ← Multiset.map_map, ← Multiset.map_map, ihr]
      simp [gen123_132L]

theorem bigDescentPoly_123_132_eq_gen (n : ℕ) :
    bigDescentPoly n {pat123, pat132} = polyOfNatList (bdesListPoly (gen123_132L n)) := by
  rw [polyOfNatList_bdesListPoly]
  unfold bigDescentPoly
  have hsum : (∑ π ∈ avoidingPerms n {pat123, pat132}, (Polynomial.X : Polynomial ℝ) ^ (bdes π)) =
      (((avoidingPerms n {pat123, pat132}).val.map permToList).map
        (fun l => (Polynomial.X : Polynomial ℝ) ^ (bdesList l))).sum := by
    rw [Multiset.map_map]
    have hf : (fun l => (Polynomial.X : Polynomial ℝ) ^ (bdesList l)) ∘ (@permToList n) =
        (fun π : Equiv.Perm (Fin n) => (Polynomial.X : Polynomial ℝ) ^ (bdes π)) := by
      funext π; simp [bdesList_permToList]
    rw [hf]; rfl
  rw [hsum, avoidingPerms_123_132_map_list n]; simp

private theorem bdesListPoly_gen7 : bdesListPoly (gen123_132L 7) = [2, 14, 31, 16, 1] := by rfl

/-- Direct `Equiv.Perm (Fin 7)` witness `B_7(t; 123, 132) = X^4 + 16 X^3 + 31 X^2 + 14 X + 2`
    (`[ERZ26]` Thm 3.5). -/
theorem B123_132_seven :
    bigDescentPoly 7 {pat123, pat132} =
      Polynomial.X ^ 4 + 16 * Polynomial.X ^ 3 + 31 * Polynomial.X ^ 2 + 14 * Polynomial.X + 2 := by
  rw [bigDescentPoly_123_132_eq_gen 7, bdesListPoly_gen7]
  simp only [polyOfNatList, Nat.cast_ofNat, map_ofNat, mul_zero, add_zero, Nat.cast_one, map_one]
  ring

private theorem multiset_card_succ_exists {α : Type*} {s : Multiset α} {k : ℕ}
    (hc : s.card = k + 1) : ∃ a t, s = a ::ₘ t ∧ t.card = k := by
  induction s using Multiset.induction_on with
  | empty => simp at hc
  | cons a t _ =>
    rw [Multiset.card_cons] at hc
    exact ⟨a, t, rfl, by omega⟩

/-- Shifted-Vieta algebraic proof that `B_7(t; 123, 132)` is NOT real-rooted (`[ERZ26]` Thm 3.5). -/
theorem B123_132_seven_not_isRealRooted : ¬ IsRealRooted (bigDescentPoly 7 {pat123, pat132}) := by
  rw [B123_132_seven]
  set P : Polynomial ℝ :=
    Polynomial.X ^ 4 + 16 * Polynomial.X ^ 3 + 31 * Polynomial.X ^ 2 + 14 * Polynomial.X + 2
  have hpos_ge : ∀ t : ℝ, -1 ≤ t → 0 < P.eval t := by
    intro t ht
    have hev : P.eval t = t ^ 4 + 16 * t ^ 3 + 31 * t ^ 2 + 14 * t + 2 := by simp [P]
    rw [hev]
    by_cases h0 : 0 ≤ t
    · positivity
    · set s : ℝ := -t
      have hs0 : 0 < s := by linarith
      have hs1 : s ≤ 1 := by linarith
      have hrew : t ^ 4 + 16 * t ^ 3 + 31 * t ^ 2 + 14 * t + 2 =
          (1 - s) * (19 * s ^ 2 - 12 * s + 2) + s ^ 3 * (s + 3) := by dsimp only [s]; ring
      rw [hrew]
      have hq : 0 < 19 * s ^ 2 - 12 * s + 2 := by nlinarith [sq_nonneg (19 * s - 6)]
      have h1 : 0 ≤ (1 - s) * (19 * s ^ 2 - 12 * s + 2) := mul_nonneg (by linarith) hq.le
      have h2 : 0 < s ^ 3 * (s + 3) := mul_pos (pow_pos hs0 3) (by linarith)
      linarith
  have hcoeff : ∀ j : ℕ, P.coeff j =
      (if j = 4 then 1 else 0) + 16 * (if j = 3 then 1 else 0) +
      31 * (if j = 2 then 1 else 0) + 14 * (if 1 = j then 1 else 0) +
      (if j = 0 then 2 else 0) := by
    intro j; dsimp only [P]
    rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
    simp only [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
  have hdeg : P.natDegree = 4 := by
    have hc4 : P.coeff 4 = 1 := by rw [hcoeff]; norm_num
    have hle : P.natDegree ≤ 4 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [hcoeff]
      simp only [show ¬(j = 4) by omega, show ¬(j = 3) by omega, show ¬(j = 2) by omega,
        show ¬(1 = j) by omega, show ¬(j = 0) by omega, ↓reduceIte]
      norm_num
    have hge : 4 ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hc4]; norm_num)
    omega
  have hmonic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff]; norm_num
  rintro ⟨hP0, hsplits⟩
  have hcard : P.roots.card = 4 := by rw [← hsplits.natDegree_eq_card_roots, hdeg]
  rcases multiset_card_succ_exists hcard with ⟨r1, s1, hEq1, hc1⟩
  rcases multiset_card_succ_exists hc1 with ⟨r2, s2, hEq2, hc2⟩
  rcases multiset_card_succ_exists hc2 with ⟨r3, s3, hEq3, hc3⟩
  rcases multiset_card_succ_exists hc3 with ⟨r4, s4, hEq4, hc4⟩
  have hs4 : s4 = 0 := Multiset.card_eq_zero.mp hc4
  have hroots : P.roots = r1 ::ₘ r2 ::ₘ r3 ::ₘ r4 ::ₘ 0 := by rw [hEq1, hEq2, hEq3, hEq4, hs4]
  have hfac : P = (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
      (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4) := by
    have h := hsplits.eq_prod_roots_of_monic hmonic
    rw [hroots] at h
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one] at h
    rw [h]; ring
  have hlt : ∀ r ∈ P.roots, r < -1 := fun r hr => by
    by_contra hge; push Not at hge
    have h0 : P.eval r = 0 := (Polynomial.mem_roots hP0).mp hr
    linarith [hpos_ge r hge]
  have hr1 : r1 < -1 := hlt r1 (by rw [hroots]; simp)
  have hr2 : r2 < -1 := hlt r2 (by rw [hroots]; simp)
  have hr3 : r3 < -1 := hlt r3 (by rw [hroots]; simp)
  have hr4 : r4 < -1 := hlt r4 (by rw [hroots]; simp)
  have hexp : (Polynomial.X - Polynomial.C r1) * (Polynomial.X - Polynomial.C r2) *
      (Polynomial.X - Polynomial.C r3) * (Polynomial.X - Polynomial.C r4) =
      Polynomial.X ^ 4 - Polynomial.C (r1 + r2 + r3 + r4) * Polynomial.X ^ 3 +
      Polynomial.C (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) * Polynomial.X ^ 2 -
      Polynomial.C (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) * Polynomial.X +
      Polynomial.C (r1 * r2 * r3 * r4) := by
    simp only [map_add, map_mul]; ring
  have hc3_eq : -(r1 + r2 + r3 + r4) = 16 := by
    have h := congrArg (fun Q : Polynomial ℝ => Q.coeff 3) (hfac.trans hexp)
    rw [hcoeff] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; linarith
  have hc2_eq : r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4 = 31 := by
    have h := congrArg (fun Q : Polynomial ℝ => Q.coeff 2) (hfac.trans hexp)
    rw [hcoeff] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h; linarith
  set x1 : ℝ := -1 - r1
  set x2 : ℝ := -1 - r2
  set x3 : ℝ := -1 - r3
  set x4 : ℝ := -1 - r4
  have hx1 : 0 < x1 := by linarith
  have hx2 : 0 < x2 := by linarith
  have hx3 : 0 < x3 := by linarith
  have hx4 : 0 < x4 := by linarith
  have hsum_pos : 0 < x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4 := by positivity
  have hsum_neg : x1 * x2 + x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4 = -11 := by
    dsimp only [x1, x2, x3, x4]; linarith
  linarith

/-! ### 3. Assembly of `MainTheorem3Statement` -/

/-- **Proof of Main Theorem 3 (`MainTheorem3Statement`):**
    Formalizes the companion classes (`{213, 231}`/`{132, 312}` directly on `Equiv.Perm`,
    formula-level `{123}` Jacobi `B123Formula`, and all four trivial 2-pattern classes +
    Erdős–Szekeres directly on `Equiv.Perm`) and certifies the excluded counterexample
    `B_7(t; 123, 132)` / `B_7(t; 123, 213)` directly on `Equiv.Perm (Fin 7)`. (Combined with
    prior art `[ERZ26]` Thm 4.5 / Alexandersson Oct 2026 and published combinatorial bridges
    `[ERZ26]` Thms 2.13, 3.3, 3.8, this mathematically closes all remaining classes of `[ERZ26]`
    Conjecture 4.4.) -/
theorem mainTheorem3_proved : MainTheorem3Statement := by
  refine ⟨B213_eq_formula,
    fun n => by rw [B213_eq_formula]; exact B213Formula_hasSimpleNegativeRoots n,
    fun n => by rw [bigDescentPoly_pat132_312_eq, B213_eq_formula]; exact B213Formula_hasSimpleNegativeRoots n,
    fun n hn j hj1 hjd => by rw [B213_eq_formula]; exact B213_exact_roots hn hj1 hjd,
    fun n hn => by rw [B213_eq_formula, B213_eq_formula]; exact B213Formula_strictInterlaces hn,
    fun n hn => by
      rw [bigDescentPoly_pat132_312_eq, bigDescentPoly_pat132_312_eq, B213_eq_formula, B213_eq_formula]
      exact B213Formula_strictInterlaces hn,
    B123Formula_hasSimpleNegativeRoots,
    fun n hn => B123Formula_strictInterlaces hn,
    B123_231_hasSimpleNegativeRoots,
    fun n => by rw [bigDescentPoly_pat123_312_eq]; exact B123_231_hasSimpleNegativeRoots n,
    B132_321_hasSimpleNegativeRoots,
    fun n => by rw [bigDescentPoly_pat213_321_eq]; exact B132_321_hasSimpleNegativeRoots n,
    B231_312_hasSimpleNegativeRoots,
    fun n hn => B123_321_isRealRooted_of_le_four hn,
    B123_321_four,
    fun n hn => B123_321_eq_zero_of_ge_five hn,
    B123_132_seven,
    B123_132_seven_not_isRealRooted,
    by rw [bigDescentPoly_pat123_213_eq]; exact B123_132_seven_not_isRealRooted⟩

end BigDescents
