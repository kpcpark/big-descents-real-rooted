import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import BigDescents.BigDescentStatement

/-!
# Combinatorial Bijections, Root Criteria & Generating Functions (`BigDescentCombinatorics.lean`)

Establishes directly from `Equiv.Perm (Fin n)` (zero external bridges):
1. Reverse-complement `bdes`-invariance and `rc`-orbit polynomial lifts (`RevCompInvarianceStatement`).
2. General polynomial real-rootedness and unified strict interlacing sign-change criteria.
3. The unique `π = σ · n · τ` bijection on `𝔖_n(132)`, deriving `[ERZ26]` Lemma 2.2 recurrences.
4. Subtraction-free memoized `Nat` DP table `(A_n, C_n)` (proving exact degrees, constant terms,
   linear coefficients, and small-`n` witnesses) and convergent generating function (`[ERZ26]` Thm 2.1).
-/

namespace BigDescents

open Finset Polynomial

/-! ### 1. Reverse-Complement `bdes`-Invariance (`[ERZ26]` §1) -/

theorem revComp_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    revComp π i = (π i.rev).rev := rfl

theorem revComp_involutive {n : ℕ} : Function.Involutive (@revComp n) := by
  intro π
  ext i
  simp [revComp_apply, Fin.rev_rev]

theorem revComp_revComp {n : ℕ} (π : Equiv.Perm (Fin n)) : revComp (revComp π) = π :=
  revComp_involutive π

theorem revComp_injective {n : ℕ} : Function.Injective (@revComp n) :=
  revComp_involutive.injective

theorem revComp_pat123 : revComp pat123 = pat123 := by decide
theorem revComp_pat321 : revComp pat321 = pat321 := by decide
theorem revComp_pat132 : revComp pat132 = pat213 := by decide
theorem revComp_pat213 : revComp pat213 = pat132 := by decide
theorem revComp_pat231 : revComp pat231 = pat312 := by decide
theorem revComp_pat312 : revComp pat312 = pat231 := by decide

theorem bdes_revComp {n : ℕ} (π : Equiv.Perm (Fin n)) : bdes (revComp π) = bdes π := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold bdes
    refine Finset.card_bij (fun k _ => k.rev) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have h1 : (k.succ).rev = k.rev.castSucc := by ext; simp [Fin.val_rev]
      have h2 : (k.castSucc).rev = k.rev.succ := by ext; simp [Fin.val_rev]; omega
      rw [revComp_apply, revComp_apply, h1, h2] at hk
      simp only [Fin.val_rev] at hk
      omega
    · intro a _ b _ hab
      exact Fin.rev_injective hab
    · intro k hk
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have h1 : (k.rev.succ).rev = k.castSucc := by ext; simp [Fin.val_rev]; omega
      have h2 : (k.rev.castSucc).rev = k.succ := by ext; simp [Fin.val_rev]; omega
      rw [revComp_apply, revComp_apply, h1, h2]
      simp only [Fin.val_rev]
      omega

theorem containsPat_revComp_iff {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    ContainsPat (revComp σ) (revComp π) ↔ ContainsPat σ π := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun i => (f i.rev).rev, fun a b hab => Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab)), ?_⟩
    intro i j
    have h1 := hord j.rev i.rev
    simp only [revComp_apply, Fin.rev_rev, Fin.rev_lt_rev] at h1
    exact h1
  · rintro ⟨f, hf, hord⟩
    refine ⟨fun i => (f i.rev).rev, fun a b hab => Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab)), ?_⟩
    intro i j
    have h1 := hord j.rev i.rev
    simp only [revComp_apply, Fin.rev_rev, Fin.rev_lt_rev]
    exact h1

theorem avoidsPat_revComp_iff {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    AvoidsPat (revComp σ) (revComp π) ↔ AvoidsPat σ π :=
  not_congr (containsPat_revComp_iff σ π)

theorem avoidsSet_revComp_iff {m n : ℕ} (pats : Finset (Equiv.Perm (Fin m)))
    (π : Equiv.Perm (Fin n)) :
    AvoidsSet pats π ↔ AvoidsSet (pats.image revComp) (revComp π) := by
  constructor
  · intro h τ hτ
    rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
    exact (avoidsPat_revComp_iff σ π).mpr (h σ hσ)
  · intro h σ hσ
    exact (avoidsPat_revComp_iff σ π).mp (h (revComp σ) (Finset.mem_image_of_mem revComp hσ))

theorem bigDescentPoly_image_revComp {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))) :
    bigDescentPoly n (pats.image revComp) = bigDescentPoly n pats := by
  unfold bigDescentPoly avoidingPerms
  refine Finset.sum_bij (fun π _ => revComp π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    have := (avoidsSet_revComp_iff pats (revComp π)).mpr
    rw [revComp_revComp] at this
    exact this hπ
  · intro a _ b _ hab
    exact revComp_injective hab
  · intro π hπ
    refine ⟨revComp π, ?_, revComp_revComp π⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact (avoidsSet_revComp_iff pats π).mp hπ
  · intro π _
    rw [bdes_revComp]

theorem revCompInvariance_proved : RevCompInvarianceStatement :=
  ⟨fun π => bdes_revComp π, fun pats π => avoidsSet_revComp_iff pats π,
   fun n pats => bigDescentPoly_image_revComp n pats⟩

theorem bigDescentPoly_pat213_eq (n : ℕ) :
    bigDescentPoly n {pat213} = bigDescentPoly n {pat132} := by
  have h : ({pat132} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat213} := by
    simp [revComp_pat132]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat312_321_eq (n : ℕ) :
    bigDescentPoly n {pat312, pat321} = bigDescentPoly n {pat231, pat321} := by
  have h : ({pat231, pat321} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat312, pat321} := by
    simp [revComp_pat231, revComp_pat321]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat132_312_eq (n : ℕ) :
    bigDescentPoly n {pat132, pat312} = bigDescentPoly n {pat213, pat231} := by
  have h : ({pat213, pat231} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat132, pat312} := by
    simp [revComp_pat213, revComp_pat231]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat123_312_eq (n : ℕ) :
    bigDescentPoly n {pat123, pat312} = bigDescentPoly n {pat123, pat231} := by
  have h : ({pat123, pat231} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat123, pat312} := by
    simp [revComp_pat123, revComp_pat231]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat213_321_eq (n : ℕ) :
    bigDescentPoly n {pat213, pat321} = bigDescentPoly n {pat132, pat321} := by
  have h : ({pat132, pat321} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat213, pat321} := by
    simp [revComp_pat132, revComp_pat321]
  rw [← h, bigDescentPoly_image_revComp]

theorem bigDescentPoly_pat123_213_eq (n : ℕ) :
    bigDescentPoly n {pat123, pat213} = bigDescentPoly n {pat123, pat132} := by
  have h : ({pat123, pat132} : Finset (Equiv.Perm (Fin 3))).image revComp = {pat123, pat213} := by
    simp [revComp_pat123, revComp_pat132]
  rw [← h, bigDescentPoly_image_revComp]

/-! ### 2. Structural Root, Splitting & Unified Interlacing Criteria -/

theorem finset_prod_X_sub_C_dvd_of_roots {P : Polynomial ℝ} {s : Finset ℝ}
    (hs : ∀ r ∈ s, P.eval r = 0) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    rcases ih (fun r hr => hs r (Finset.mem_insert_of_mem hr)) with ⟨Q, hQ⟩
    have hPa : P.eval a = 0 := hs a (Finset.mem_insert_self a t)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hPa
    have hprod_ne : (∏ r ∈ t, (Polynomial.X - Polynomial.C r).eval a) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun heq => ha (heq ▸ hr)
    rcases Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp hPa).resolve_left hprod_ne) with ⟨R, hR⟩
    exact ⟨R, by rw [hQ, hR]; ring⟩

theorem hasSimpleNegativeRoots_implies_isRealRooted (P : Polynomial ℝ)
    (h : HasSimpleNegativeRoots P) : IsRealRooted P := by
  rcases h with ⟨hlc, r, hr_mono, hr_prop⟩
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl 0 hlc
  refine ⟨hP0, ?_⟩
  let s : Finset ℝ := Finset.univ.image r
  have hs_card : s.card = P.natDegree := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_univ, Fintype.card_fin]
  have hdvd : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) ∣ P := by
    refine finset_prod_X_sub_C_dvd_of_roots ?_
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact (hr_prop i).2
  rcases hdvd with ⟨Q, hQ⟩
  have hprod_monic : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).Monic :=
    Polynomial.monic_prod_of_monic s _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hprod_deg : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic s _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp [hs_card]
  have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hQ, h0, mul_zero])
  have hdegQ : Q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hprod_monic.ne_zero hQ0, hprod_deg] at hdeg
    omega
  rw [hQ]
  refine Polynomial.Splits.mul ?_ (Polynomial.Splits.of_natDegree_eq_zero hdegQ)
  have hsplit_prod : ∀ t : Finset ℝ, (∏ a ∈ t, (Polynomial.X - Polynomial.C a)).Splits := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      refine Polynomial.Splits.mul ?_ ih
      have : Polynomial.X - Polynomial.C a = Polynomial.X + Polynomial.C (-a) := by
        simp [sub_eq_add_neg]
      rw [this]
      exact Polynomial.Splits.X_add_C (-a)
  exact hsplit_prod s

theorem exists_root_Ioo_of_sign_change {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) :
    ∃ c ∈ Set.Ioo a b, P.eval c = 0 := by
  have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc a b) := P.continuous.continuousOn
  by_cases ha : P.eval a < 0
  · exact intermediate_value_Ioo hab.le hcont ⟨ha, by nlinarith⟩
  · have ha' : 0 < P.eval a := by
      rcases lt_or_eq_of_le (not_lt.mp ha) with h | h
      · exact h
      · exfalso; rw [← h, zero_mul] at hsign; exact lt_irrefl 0 hsign
    exact intermediate_value_Ioo' hab.le hcont ⟨by nlinarith, ha'⟩

theorem exists_neg_eval_sign_of_leadingCoeff {P : Polynomial ℝ} (hlc : 0 < P.leadingCoeff)
    (B : ℝ) : ∃ M < B, 0 < (-1 : ℝ) ^ P.natDegree * P.eval M := by
  set d := P.natDegree
  set S : ℝ := ∑ k ∈ Finset.range d, |P.coeff k|
  set R : ℝ := max (max 1 (-B + 1)) (2 * S / P.leadingCoeff + 1)
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRB : -B + 1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRS : 2 * S / P.leadingCoeff + 1 ≤ R := le_max_right _ _
  refine ⟨-R, by linarith, ?_⟩
  have heval : P.eval (-R) = P.leadingCoeff * (-R) ^ d +
      ∑ k ∈ Finset.range d, P.coeff k * (-R) ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, Polynomial.coeff_natDegree]
  rw [heval, mul_add]
  have hlead : (-1 : ℝ) ^ d * (P.leadingCoeff * (-R) ^ d) = P.leadingCoeff * R ^ d := by
    have : (-1 : ℝ) ^ d * (-R) ^ d = R ^ d := by rw [← mul_pow]; simp
    calc (-1 : ℝ) ^ d * (P.leadingCoeff * (-R) ^ d)
        = P.leadingCoeff * ((-1 : ℝ) ^ d * (-R) ^ d) := by ring
      _ = P.leadingCoeff * R ^ d := by rw [this]
  rw [hlead]
  by_cases hd : d = 0
  · simp [hd, hlc]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    have hrem : |(-1 : ℝ) ^ d * ∑ k ∈ Finset.range d, P.coeff k * (-R) ^ k| ≤ S * R ^ (d - 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc |∑ k ∈ Finset.range d, P.coeff k * (-R) ^ k|
          ≤ ∑ k ∈ Finset.range d, |P.coeff k * (-R) ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range d, |P.coeff k| * R ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (show 0 ≤ R by linarith)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hR1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
              (abs_nonneg _)
        _ = S * R ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hrem_ge : -(S * R ^ (d - 1)) ≤ (-1 : ℝ) ^ d * ∑ k ∈ Finset.range d, P.coeff k * (-R) ^ k :=
      neg_le_of_abs_le hrem
    have hRpow : R ^ d = R * R ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
    have hRpos : 0 < R ^ (d - 1) := pow_pos (by linarith) _
    have hdom : S < P.leadingCoeff * R := by
      have h1 : 2 * S / P.leadingCoeff < R := by linarith
      have h2 : 2 * S < R * P.leadingCoeff := (div_lt_iff₀ hlc).mp h1
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
      linarith
    rw [hRpow]; nlinarith

/-- Unified strict interlacing & simple-negative-root criterion:
    if `f` has simple negative roots `rf`, `0 < g.leadingCoeff`, `0 < g.eval 0`,
    `g.natDegree ∈ {f.natDegree, f.natDegree + 1}`, and `(-1)^{d_f - i} g(rf_i) > 0` for every
    `i : Fin d_f`, then both `HasSimpleNegativeRoots g` and `StrictInterlaces f g` hold. -/
theorem strictInterlaces_and_simpleNeg_of_root_signs {f g : Polynomial ℝ}
    (hf : HasSimpleNegativeRoots f) (hglc : 0 < g.leadingCoeff) (hg0 : 0 < g.eval 0)
    (hdeg : g.natDegree = f.natDegree + 1 ∨ g.natDegree = f.natDegree)
    (hsigns : ∀ rf : Fin f.natDegree → ℝ, StrictMono rf → (∀ i, f.eval (rf i) = 0) →
      ∀ i : Fin f.natDegree, 0 < (-1 : ℝ) ^ (f.natDegree - i.val) * g.eval (rf i)) :
    HasSimpleNegativeRoots g ∧ StrictInterlaces f g := by
  rcases hf with ⟨hflc, rf, hrf_mono, hrf_prop⟩
  have hrf_root : ∀ i, f.eval (rf i) = 0 := fun i => (hrf_prop i).2
  have hs := hsigns rf hrf_mono hrf_root
  have hmid : ∀ (i : Fin f.natDegree), (hi : i.val + 1 < f.natDegree) →
      ∃ c ∈ Set.Ioo (rf i) (rf ⟨i.val + 1, hi⟩), g.eval c = 0 := by
    intro i hi
    refine exists_root_Ioo_of_sign_change (hrf_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))) ?_
    have h1 := hs i
    have h2 := hs ⟨i.val + 1, hi⟩
    have hexp : f.natDegree - i.val = (f.natDegree - (i.val + 1)) + 1 := by omega
    rw [hexp, pow_succ] at h1
    have hprod := mul_pos h1 h2
    have hsq : ((-1 : ℝ) ^ (f.natDegree - (i.val + 1))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith
  have hright : (hd : 0 < f.natDegree) →
      ∃ c ∈ Set.Ioo (rf ⟨f.natDegree - 1, by omega⟩) 0, g.eval c = 0 := by
    intro hd
    refine exists_root_Ioo_of_sign_change (hrf_prop ⟨f.natDegree - 1, by omega⟩).1 ?_
    have h1 := hs ⟨f.natDegree - 1, by omega⟩
    have hexp : f.natDegree - (f.natDegree - 1) = 1 := by omega
    rw [hexp, pow_one] at h1
    nlinarith
  rcases hdeg with hd_succ | hd_eq
  · have hleft_pt : ∃ c : ℝ, c < 0 ∧ (∀ i : Fin f.natDegree, c < rf i) ∧ g.eval c = 0 := by
      by_cases hdf0 : f.natDegree = 0
      · rcases exists_neg_eval_sign_of_leadingCoeff hglc 0 with ⟨M, hM0, hMsign⟩
        rw [hd_succ, hdf0, zero_add, pow_one] at hMsign
        rcases exists_root_Ioo_of_sign_change hM0 (by nlinarith) with ⟨c, hc, hgc⟩
        exact ⟨c, hc.2, fun i => by have := i.isLt; omega, hgc⟩
      · have hd0 : 0 < f.natDegree := Nat.pos_of_ne_zero hdf0
        rcases exists_neg_eval_sign_of_leadingCoeff hglc (rf ⟨0, hd0⟩) with ⟨M, hM, hMsign⟩
        rw [hd_succ, pow_succ] at hMsign
        have h0 := hs ⟨0, hd0⟩
        simp only [Nat.sub_zero] at h0
        have hsq : ((-1 : ℝ) ^ f.natDegree) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hprod : g.eval M * g.eval (rf ⟨0, hd0⟩) < 0 := by
          have := mul_pos hMsign h0; nlinarith
        rcases exists_root_Ioo_of_sign_change hM hprod with ⟨c, hc, hgc⟩
        refine ⟨c, lt_trans hc.2 (hrf_prop ⟨0, hd0⟩).1, fun i => ?_, hgc⟩
        rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi0
        · have : i = ⟨0, hd0⟩ := Fin.ext hi0.symm
          rw [this]; exact hc.2
        · exact lt_trans hc.2 (hrf_mono (Fin.mk_lt_mk.mpr hi0))
    choose c0 hc0_neg hc0_lt hgc0 using hleft_pt
    let pick : Fin (f.natDegree + 1) → ℝ := fun j =>
      if hj0 : j.val = 0 then c0
      else if hjend : j.val < f.natDegree then
        Classical.choose (hmid ⟨j.val - 1, by omega⟩ (by dsimp; omega))
      else
        Classical.choose (hright (by omega))
    have hpick_root : ∀ j : Fin (f.natDegree + 1), g.eval (pick j) = 0 := by
      intro j; dsimp only [pick]; split_ifs with hj0 hjend
      · exact hgc0
      · exact (Classical.choose_spec (hmid ⟨j.val - 1, by omega⟩ (by dsimp; omega))).2
      · exact (Classical.choose_spec (hright (by omega))).2
    have hpick_lt_rf : ∀ i : Fin f.natDegree, pick i.castSucc < rf i := by
      intro i; dsimp only [pick]; split_ifs with hj0 hjend
      · exact hc0_lt i
      · have hsp := (Classical.choose_spec (hmid ⟨i.castSucc.val - 1, by omega⟩ (by dsimp; omega))).1.2
        have heq : (⟨(⟨i.castSucc.val - 1, by omega⟩ : Fin f.natDegree).val + 1, by dsimp; omega⟩ : Fin f.natDegree) = i := by
          ext; simp [Fin.val_castSucc] at hj0 ⊢; omega
        exact lt_of_lt_of_eq hsp (congrArg rf heq)
      · exfalso; simp at hjend
    have hrf_lt_pick : ∀ i : Fin f.natDegree, rf i < pick i.succ := by
      intro i; dsimp only [pick]; split_ifs with hj0 hjend
      · exfalso; simp at hj0
      · have h1 : i.succ.val - 1 < f.natDegree := by simp [Fin.val_succ]
        have h2 : (⟨i.succ.val - 1, h1⟩ : Fin f.natDegree).val + 1 < f.natDegree := by
          dsimp; simp [Fin.val_succ] at hjend ⊢; exact hjend
        have hsp := (Classical.choose_spec (hmid ⟨i.succ.val - 1, h1⟩ h2)).1.1
        have heq : i = ⟨i.succ.val - 1, h1⟩ := by ext; simp [Fin.val_succ]
        exact lt_of_eq_of_lt (congrArg rf heq) hsp
      · have hsp := (Classical.choose_spec (hright (by omega))).1.1
        have heq : i = ⟨f.natDegree - 1, by omega⟩ := by
          ext; dsimp; simp [Fin.val_succ] at hjend; omega
        exact lt_of_eq_of_lt (congrArg rf heq) hsp
    have hpick_neg : ∀ j : Fin (f.natDegree + 1), pick j < 0 := by
      intro j; dsimp only [pick]; split_ifs with hj0 hjend
      · exact hc0_neg
      · exact lt_trans (Classical.choose_spec (hmid ⟨j.val - 1, by omega⟩ (by dsimp; omega))).1.2
          (hrf_prop _).1
      · exact (Classical.choose_spec (hright (by omega))).1.2
    have hpick_mono : StrictMono pick := by
      intro a b hab
      have hstep : ∀ k : ℕ, (hk : k + 1 < f.natDegree + 1) →
          pick ⟨k, by omega⟩ < pick ⟨k + 1, hk⟩ :=
        fun k hk => lt_trans (hpick_lt_rf ⟨k, by omega⟩) (hrf_lt_pick ⟨k, by omega⟩)
      have hnat : ∀ (n m : ℕ) (hmn : m < n) (hn : n < f.natDegree + 1),
          pick ⟨m, Nat.lt_trans hmn hn⟩ < pick ⟨n, hn⟩ := by
        intro n; induction n with
        | zero => intro m hmn; omega
        | succ k ih =>
          intro m hmn hk
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with hmk | hlt
          · subst hmk; exact hstep m hk
          · exact lt_trans (ih m hlt (by omega)) (hstep k hk)
      exact hnat b.val a.val hab b.isLt
    let rg : Fin g.natDegree → ℝ := fun j => pick (j.cast hd_succ)
    have hrg_mono : StrictMono rg := fun a b hab =>
      hpick_mono (Fin.mk_lt_mk.mpr hab)
    refine ⟨⟨hglc, rg, hrg_mono, fun j => ⟨hpick_neg _, hpick_root _⟩⟩,
            ⟨hflc, hglc, rf, rg, hrf_mono, hrg_mono, hrf_root, fun j => hpick_root _,
             Or.inl ⟨hd_succ, fun i => by simpa [rg] using hpick_lt_rf i,
                              fun i => by simpa [rg] using hrf_lt_pick i⟩⟩⟩
  · let pick : Fin f.natDegree → ℝ := fun i =>
      if hi : i.val + 1 < f.natDegree then Classical.choose (hmid i hi)
      else Classical.choose (hright (by omega))
    have hpick_root : ∀ i : Fin f.natDegree, g.eval (pick i) = 0 := by
      intro i; dsimp only [pick]; split_ifs with hi
      · exact (Classical.choose_spec (hmid i hi)).2
      · exact (Classical.choose_spec (hright (by omega))).2
    have hrf_lt_pick : ∀ i : Fin f.natDegree, rf i < pick i := by
      intro i; dsimp only [pick]; split_ifs with hi
      · exact (Classical.choose_spec (hmid i hi)).1.1
      · have hsp := (Classical.choose_spec (hright (by omega))).1.1
        have heq : i = ⟨f.natDegree - 1, by omega⟩ := by ext; dsimp; omega
        exact lt_of_eq_of_lt (congrArg rf heq) hsp
    have hpick_lt_rf : ∀ (i j : Fin f.natDegree), i.val + 1 = j.val → pick i < rf j := by
      intro i j hij
      have hi : i.val + 1 < f.natDegree := by omega
      dsimp only [pick]; split_ifs
      have hsp := (Classical.choose_spec (hmid i hi)).1.2
      have heq : (⟨i.val + 1, hi⟩ : Fin f.natDegree) = j := Fin.ext hij
      exact lt_of_lt_of_eq hsp (congrArg rf heq)
    have hpick_neg : ∀ i : Fin f.natDegree, pick i < 0 := by
      intro i; dsimp only [pick]; split_ifs with hi
      · exact lt_trans (Classical.choose_spec (hmid i hi)).1.2 (hrf_prop _).1
      · exact (Classical.choose_spec (hright (by omega))).1.2
    have hpick_mono : StrictMono pick := by
      intro a b hab
      have hstep : ∀ k : ℕ, (hk : k + 1 < f.natDegree) →
          pick ⟨k, by omega⟩ < pick ⟨k + 1, hk⟩ :=
        fun k hk => lt_trans (hpick_lt_rf ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl) (hrf_lt_pick ⟨k + 1, hk⟩)
      have hnat : ∀ (n m : ℕ) (hmn : m < n) (hn : n < f.natDegree),
          pick ⟨m, Nat.lt_trans hmn hn⟩ < pick ⟨n, hn⟩ := by
        intro n; induction n with
        | zero => intro m hmn; omega
        | succ k ih =>
          intro m hmn hk
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with hmk | hlt
          · subst hmk; exact hstep m hk
          · exact lt_trans (ih m hlt (by omega)) (hstep k hk)
      exact hnat b.val a.val hab b.isLt
    let rg : Fin g.natDegree → ℝ := fun j => pick (j.cast hd_eq)
    have hrg_mono : StrictMono rg := fun a b hab =>
      hpick_mono (Fin.mk_lt_mk.mpr hab)
    refine ⟨⟨hglc, rg, hrg_mono, fun j => ⟨hpick_neg _, hpick_root _⟩⟩,
            ⟨hflc, hglc, rf, rg, hrf_mono, hrg_mono, hrf_root, fun j => hpick_root _,
             Or.inr ⟨hd_eq, fun i => by simpa [rg] using hrf_lt_pick i,
                            fun i j hij => by simpa [rg] using hpick_lt_rf i j hij⟩⟩⟩

/-! ### 3. Direct `Equiv.Perm (Fin n)` Decomposition for `Π = {132}` (`[ERZ26]` Lemma 2.2) -/

/-- Convenience alias `B_n(t; 132)`. -/
noncomputable def B132 (n : ℕ) : Polynomial ℝ :=
  bigDescentPoly n {pat132}

/-- Permutations in `𝔖_n(132)` starting with the maximum element (`π 0 = n - 1`). -/
noncomputable def avoiding132StartMax : (n : ℕ) → Finset (Equiv.Perm (Fin n))
  | 0 => ∅
  | m + 1 => (avoidingPerms (m + 1) {pat132}).filter (fun π => π 0 = Fin.last m)

/-- Distribution polynomial `B̄_n(t; 132)` over `𝔖_n(132)` starting with `n`. -/
noncomputable def Bbar132 (n : ℕ) : Polynomial ℝ :=
  ∑ π ∈ avoiding132StartMax n, Polynomial.X ^ (bdes π)

/-- Complementary polynomial `C_n(t; 132) = B_n - B̄_n` (permutations NOT starting with `n`). -/
noncomputable def Bnot132 (n : ℕ) : Polynomial ℝ :=
  ∑ π ∈ (avoidingPerms n {pat132}) \ avoiding132StartMax n, Polynomial.X ^ (bdes π)

theorem B132_eq_Bbar_add_Bnot (n : ℕ) : B132 n = Bbar132 n + Bnot132 n := by
  unfold B132 bigDescentPoly Bbar132 Bnot132
  have hsub : avoiding132StartMax n ⊆ avoidingPerms n {pat132} := by
    cases n with
    | zero => exact Finset.empty_subset _
    | succ m => exact Finset.filter_subset _ _
  rw [add_comm, Finset.sum_sdiff hsub]

theorem avoidsPat132_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsPat pat132 π ↔
    ∀ i j k : Fin n, i < j → j < k → ¬ (π i < π k ∧ π k < π j) := by
  unfold AvoidsPat ContainsPat
  constructor
  · intro h i j k hij hjk ⟨hik, hkj⟩
    apply h
    let f : Fin 3 → Fin n := ![i, j, k]
    refine ⟨f, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f]
      exact lt_trans hij hjk
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [f, pat132, Equiv.swap_apply_def]
      · exact lt_trans hik hkj
      · exact hik
      · exact le_of_lt (lt_trans hik hkj)
      · exact le_of_lt hkj
      · exact le_of_lt hik
      · exact hkj
  · rintro h ⟨f, hf, hord⟩
    exact h (f 0) (f 1) (f 2) (hf (by decide)) (hf (by decide))
      ⟨(hord 0 2).mp (by decide), (hord 2 1).mp (by decide)⟩

theorem bdes_eq_card_range {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    bdes σ = ((Finset.range (m - 1)).filter fun j =>
      if h : j + 1 < m then (σ ⟨j + 1, h⟩).val + 1 < (σ ⟨j, by omega⟩).val else False).card := by
  cases m with
  | zero => simp [bdes]
  | succ k =>
    unfold bdes
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Nat.add_sub_cancel] at hj ⊢
      refine ⟨j.isLt, ?_⟩
      split_ifs with h
      · exact hj
      · omega
    · intro a _ b _ hab; exact Fin.ext hab
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel] at hj
      refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 := hj.2
      split_ifs at h2
      exact h2

/-- Explicit gluing `π = σ · n · τ` placing the maximum element at position `k : Fin (n + 1)`,
    values `{n - k, …, n - 1}` via `σ` to the left, and `{0, …, n - k - 1}` via `τ` to the right. -/
def glue132 (n : ℕ) (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) : Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    if h1 : i.val < k.val then
      ⟨(n - k.val) + (σ ⟨i.val, h1⟩).val, by have := (σ ⟨i.val, h1⟩).isLt; omega⟩
    else if h2 : i.val = k.val then
      Fin.last n
    else
      ⟨(τ ⟨i.val - (k.val + 1), by omega⟩).val, by have := (τ ⟨i.val - (k.val + 1), by omega⟩).isLt; omega⟩
  invFun v :=
    if h1 : v.val < n - k.val then
      ⟨k.val + 1 + (τ.symm ⟨v.val, h1⟩).val, by have := (τ.symm ⟨v.val, h1⟩).isLt; omega⟩
    else if h2 : v.val = n then
      k
    else
      ⟨(σ.symm ⟨v.val - (n - k.val), by omega⟩).val, by have := (σ.symm ⟨v.val - (n - k.val), by omega⟩).isLt; omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < k.val
    · simp only [h1, ↓reduceDIte]
      have hσ := (σ ⟨i.val, h1⟩).isLt
      have hn1 : ¬ (n - k.val) + (σ ⟨i.val, h1⟩).val < n - k.val := by omega
      have hn2 : ¬ (n - k.val) + (σ ⟨i.val, h1⟩).val = n := by omega
      simp only [hn1, hn2, ↓reduceDIte]
      have hsub : (⟨(n - k.val) + (σ ⟨i.val, h1⟩).val - (n - k.val), by omega⟩ : Fin k.val) =
          σ ⟨i.val, h1⟩ := by ext; simp
      rw [hsub, Equiv.symm_apply_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val = k.val
      · simp only [h2, ↓reduceDIte, Fin.val_last]
        have hn1 : ¬ n < n - k.val := by omega
        simp only [hn1, ↓reduceDIte]
      · simp only [h2, ↓reduceDIte]
        have hτ := (τ ⟨i.val - (k.val + 1), by omega⟩).isLt
        simp only [hτ, ↓reduceDIte]
        have hsub : (⟨(τ ⟨i.val - (k.val + 1), by omega⟩).val, hτ⟩ : Fin (n - k.val)) =
            τ ⟨i.val - (k.val + 1), by omega⟩ := by ext; rfl
        rw [hsub, Equiv.symm_apply_apply]; dsimp; omega
  right_inv v := by
    ext
    dsimp only
    by_cases h1 : v.val < n - k.val
    · simp only [h1, ↓reduceDIte]
      have hτ := (τ.symm ⟨v.val, h1⟩).isLt
      have hn1 : ¬ k.val + 1 + (τ.symm ⟨v.val, h1⟩).val < k.val := by omega
      have hn2 : ¬ k.val + 1 + (τ.symm ⟨v.val, h1⟩).val = k.val := by omega
      simp only [hn1, hn2, ↓reduceDIte]
      have hsub : (⟨k.val + 1 + (τ.symm ⟨v.val, h1⟩).val - (k.val + 1), by omega⟩ : Fin (n - k.val)) =
          τ.symm ⟨v.val, h1⟩ := by ext; simp
      rw [hsub, Equiv.apply_symm_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : v.val = n
      · simp only [h2, ↓reduceDIte]
        simp only [lt_irrefl, ↓reduceDIte, Fin.val_last]
      · simp only [h2, ↓reduceDIte]
        have hσ := (σ.symm ⟨v.val - (n - k.val), by omega⟩).isLt
        simp only [hσ, ↓reduceDIte]
        have hsub : (⟨(σ.symm ⟨v.val - (n - k.val), by omega⟩).val, hσ⟩ : Fin k.val) =
            σ.symm ⟨v.val - (n - k.val), by omega⟩ := by ext; rfl
        rw [hsub, Equiv.apply_symm_apply]; dsimp; omega

theorem glue132_apply_lt {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) (i : Fin (n + 1)) (hi : i.val < k.val) :
    (glue132 n k σ τ i).val = (n - k.val) + (σ ⟨i.val, hi⟩).val := by
  dsimp only [glue132, Equiv.coe_fn_mk]
  split_ifs
  rfl

theorem glue132_apply_eq {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) :
    glue132 n k σ τ k = Fin.last n := by
  ext; dsimp only [glue132, Equiv.coe_fn_mk]; split_ifs <;> [omega; rfl; omega]

theorem glue132_apply_gt {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) (i : Fin (n + 1)) (hi : k.val < i.val) :
    (glue132 n k σ τ i).val = (τ ⟨i.val - (k.val + 1), by omega⟩).val := by
  dsimp only [glue132, Equiv.coe_fn_mk]
  split_ifs <;> [omega; omega; rfl]

theorem avoidsPat132_glue132_iff {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) :
    AvoidsPat pat132 (glue132 n k σ τ) ↔ AvoidsPat pat132 σ ∧ AvoidsPat pat132 τ := by
  rw [avoidsPat132_iff, avoidsPat132_iff, avoidsPat132_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b c hab hbc ⟨hac, hcb⟩
      refine h ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ hab hbc ?_
      have ea := glue132_apply_lt k σ τ ⟨a.val, by omega⟩ a.isLt
      have eb := glue132_apply_lt k σ τ ⟨b.val, by omega⟩ b.isLt
      have ec := glue132_apply_lt k σ τ ⟨c.val, by omega⟩ c.isLt
      change (glue132 n k σ τ ⟨a.val, _⟩).val < (glue132 n k σ τ ⟨c.val, _⟩).val ∧
        (glue132 n k σ τ ⟨c.val, _⟩).val < (glue132 n k σ τ ⟨b.val, _⟩).val
      rw [ea, eb, ec]; dsimp only
      have eqA : (⟨a.val, a.isLt⟩ : Fin k.val) = a := Fin.eta a a.isLt
      have eqB : (⟨b.val, b.isLt⟩ : Fin k.val) = b := Fin.eta b b.isLt
      have eqC : (⟨c.val, c.isLt⟩ : Fin k.val) = c := Fin.eta c c.isLt
      rw [eqA, eqB, eqC]
      exact ⟨by have : (σ a).val < (σ c).val := hac; omega,
             by have : (σ c).val < (σ b).val := hcb; omega⟩
    · intro a b c hab hbc ⟨hac, hcb⟩
      refine h ⟨k.val + 1 + a.val, by omega⟩ ⟨k.val + 1 + b.val, by omega⟩
        ⟨k.val + 1 + c.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) ?_
      have ea := glue132_apply_gt k σ τ ⟨k.val + 1 + a.val, by omega⟩ (by dsimp; omega)
      have eb := glue132_apply_gt k σ τ ⟨k.val + 1 + b.val, by omega⟩ (by dsimp; omega)
      have ec := glue132_apply_gt k σ τ ⟨k.val + 1 + c.val, by omega⟩ (by dsimp; omega)
      change (glue132 n k σ τ ⟨k.val + 1 + a.val, _⟩).val < (glue132 n k σ τ ⟨k.val + 1 + c.val, _⟩).val ∧
        (glue132 n k σ τ ⟨k.val + 1 + c.val, _⟩).val < (glue132 n k σ τ ⟨k.val + 1 + b.val, _⟩).val
      rw [ea, eb, ec]
      have eqA : (⟨k.val + 1 + a.val - (k.val + 1), by omega⟩ : Fin (n - k.val)) = a := by ext; simp
      have eqB : (⟨k.val + 1 + b.val - (k.val + 1), by omega⟩ : Fin (n - k.val)) = b := by ext; simp
      have eqC : (⟨k.val + 1 + c.val - (k.val + 1), by omega⟩ : Fin (n - k.val)) = c := by ext; simp
      rw [eqA, eqB, eqC]
      exact ⟨hac, hcb⟩
  · rintro ⟨hσ, hτ⟩ a b c hab hbc ⟨hac, hcb⟩
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have hac' : (glue132 n k σ τ a).val < (glue132 n k σ τ c).val := hac
    have hcb' : (glue132 n k σ τ c).val < (glue132 n k σ τ b).val := hcb
    by_cases hc : c.val < k.val
    · have ha : a.val < k.val := by omega
      have hb : b.val < k.val := by omega
      rw [glue132_apply_lt k σ τ a ha, glue132_apply_lt k σ τ c hc] at hac'
      rw [glue132_apply_lt k σ τ c hc, glue132_apply_lt k σ τ b hb] at hcb'
      exact hσ ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ (Fin.mk_lt_mk.mpr hab') (Fin.mk_lt_mk.mpr hbc')
        ⟨show (σ ⟨a.val, ha⟩).val < (σ ⟨c.val, hc⟩).val by omega,
         show (σ ⟨c.val, hc⟩).val < (σ ⟨b.val, hb⟩).val by omega⟩
    · by_cases ha : k.val < a.val
      · have hb : k.val < b.val := by omega
        have hc' : k.val < c.val := by omega
        rw [glue132_apply_gt k σ τ a ha, glue132_apply_gt k σ τ c hc'] at hac'
        rw [glue132_apply_gt k σ τ c hc', glue132_apply_gt k σ τ b hb] at hcb'
        exact hτ ⟨a.val - (k.val + 1), by omega⟩ ⟨b.val - (k.val + 1), by omega⟩
          ⟨c.val - (k.val + 1), by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega)) ⟨Fin.mk_lt_mk.mpr hac', Fin.mk_lt_mk.mpr hcb'⟩
      · by_cases hak : a.val = k.val
        · have : a = k := Fin.ext hak
          rw [this, glue132_apply_eq] at hac'
          have := (glue132 n k σ τ c).isLt; simp at hac'; omega
        · have ha' : a.val < k.val := by omega
          rw [glue132_apply_lt _ _ _ _ ha'] at hac'
          by_cases hck : c.val = k.val
          · have : c = k := Fin.ext hck
            rw [this, glue132_apply_eq] at hcb'
            have := (glue132 n k σ τ b).isLt; simp at hcb'; omega
          · have hc' : k.val < c.val := by omega
            rw [glue132_apply_gt _ _ _ _ hc'] at hac'
            have hτc := (τ ⟨c.val - (k.val + 1), by omega⟩).isLt
            omega

theorem bdes_glue132 {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) :
    bdes (glue132 n k σ τ) = bdes σ + bdes τ +
      if hk : k.val < n then
        if (τ ⟨0, by omega⟩).val + 1 < n then 1 else 0
      else 0 := by
  let π := glue132 n k σ τ
  rw [bdes_eq_card_range π, bdes_eq_card_range σ, bdes_eq_card_range τ]
  simp only [Nat.add_sub_cancel]
  let S := (Finset.range n).filter fun j =>
    if h : j + 1 < n + 1 then (π ⟨j + 1, h⟩).val + 1 < (π ⟨j, by omega⟩).val else False
  let SL := S.filter (fun j => j + 1 < k.val)
  let SM := S.filter (fun j => j = k.val)
  let SR := S.filter (fun j => k.val < j)
  have hpart : S = SL ∪ (SM ∪ SR) := by
    ext j
    simp only [SL, SM, SR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hj
      by_cases h1 : j + 1 < k.val
      · exact Or.inl ⟨hj, h1⟩
      · by_cases h2 : j = k.val
        · exact Or.inr (Or.inl ⟨hj, h2⟩)
        · by_cases h3 : k.val < j
          · exact Or.inr (Or.inr ⟨hj, h3⟩)
          · exfalso
            have hj1 : j + 1 = k.val := by omega
            simp only [S, Finset.mem_filter, Finset.mem_range] at hj
            rcases hj with ⟨hjn, hbd⟩
            have hlt1 : j + 1 < n + 1 := by omega
            simp only [hlt1, ↓reduceDIte] at hbd
            have heq : (⟨j + 1, hlt1⟩ : Fin (n + 1)) = k := Fin.ext hj1
            have hltj : j < k.val := by omega
            rw [heq, glue132_apply_eq, glue132_apply_lt _ _ _ ⟨j, by omega⟩ hltj] at hbd
            have := (σ ⟨j, hltj⟩).isLt
            simp at hbd; omega
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hd1 : Disjoint SL (SM ∪ SR) := by
    rw [Finset.disjoint_left]; intro j hjL hjMR
    simp only [SL, SM, SR, Finset.mem_union, Finset.mem_filter] at hjL hjMR
    rcases hjMR with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd2 : Disjoint SM SR := by
    rw [Finset.disjoint_left]; intro j hjM hjR
    simp only [SM, SR, Finset.mem_filter] at hjM hjR; omega
  change S.card = _
  rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  have hSL : SL.card = ((Finset.range (k.val - 1)).filter fun j =>
      if h : j + 1 < k.val then (σ ⟨j + 1, h⟩).val + 1 < (σ ⟨j, by omega⟩).val else False).card := by
    refine Finset.card_bij (fun j _ => j) ?_ (fun _ _ _ _ h => h) ?_
    · intro j hj
      simp only [SL, S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨⟨hjn, hbd⟩, hjk⟩
      refine ⟨by omega, ?_⟩
      have h1 : j + 1 < n + 1 := by omega
      simp only [h1, ↓reduceDIte] at hbd
      simp only [hjk, ↓reduceDIte]
      rw [glue132_apply_lt k σ τ ⟨j + 1, h1⟩ hjk,
          glue132_apply_lt k σ τ ⟨j, by omega⟩ (by dsimp; omega)] at hbd
      dsimp only at hbd; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hjk : j + 1 < k.val := by omega
      refine ⟨j, ?_, rfl⟩
      simp only [SL, S, Finset.mem_filter, Finset.mem_range]
      have h1 : j + 1 < n + 1 := by omega
      have hbd := hj.2
      simp only [hjk, ↓reduceDIte] at hbd
      simp only [h1, ↓reduceDIte]
      refine ⟨⟨by omega, ?_⟩, hjk⟩
      rw [glue132_apply_lt k σ τ ⟨j + 1, h1⟩ hjk,
          glue132_apply_lt k σ τ ⟨j, by omega⟩ (by dsimp; omega)]
      dsimp only; omega
  have hSR : SR.card = ((Finset.range (n - k.val - 1)).filter fun j =>
      if h : j + 1 < n - k.val then (τ ⟨j + 1, h⟩).val + 1 < (τ ⟨j, by omega⟩).val else False).card := by
    refine Finset.card_bij (fun j _ => j - (k.val + 1)) ?_ ?_ ?_
    · intro j hj
      simp only [SR, S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨⟨hjn, hbd⟩, hkj⟩
      have h1 : j + 1 < n + 1 := by omega
      have h2 : j - (k.val + 1) + 1 < n - k.val := by omega
      simp only [h1, ↓reduceDIte] at hbd
      simp only [h2, ↓reduceDIte]
      refine ⟨by omega, ?_⟩
      rw [glue132_apply_gt k σ τ ⟨j + 1, h1⟩ (by dsimp; omega),
          glue132_apply_gt k σ τ ⟨j, by omega⟩ hkj] at hbd
      have e1 : (⟨j + 1 - (k.val + 1), by omega⟩ : Fin (n - k.val)) =
          ⟨j - (k.val + 1) + 1, h2⟩ := by ext; dsimp; omega
      rwa [e1] at hbd
    · intro a ha b hb hab
      simp only [SR, Finset.mem_filter] at ha hb; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨k.val + 1 + j, ?_, by omega⟩
      simp only [SR, S, Finset.mem_filter, Finset.mem_range]
      have h1 : k.val + 1 + j + 1 < n + 1 := by omega
      have h2 : j + 1 < n - k.val := by omega
      have hbd := hj.2
      simp only [h2, ↓reduceDIte] at hbd
      simp only [h1, ↓reduceDIte]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [glue132_apply_gt k σ τ ⟨k.val + 1 + j + 1, h1⟩ (by dsimp; omega),
          glue132_apply_gt k σ τ ⟨k.val + 1 + j, by omega⟩ (by dsimp; omega)]
      have e1 : (⟨k.val + 1 + j + 1 - (k.val + 1), by omega⟩ : Fin (n - k.val)) =
          ⟨j + 1, h2⟩ := by ext; dsimp; omega
      have e2 : (⟨k.val + 1 + j - (k.val + 1), by omega⟩ : Fin (n - k.val)) =
          ⟨j, by omega⟩ := by ext; dsimp; omega
      rwa [e1, e2]
  have hSM : SM.card = if hk : k.val < n then
      if (τ ⟨0, by omega⟩).val + 1 < n then 1 else 0 else 0 := by
    split_ifs with hk hbd
    · have hSM_eq : SM = {k.val} := by
        ext j
        simp only [SM, S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl
          refine ⟨⟨hk, ?_⟩, rfl⟩
          have h1 : k.val + 1 < n + 1 := by omega
          simp only [h1, ↓reduceDIte]
          have heq : (⟨k.val, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
          rw [heq, glue132_apply_eq, glue132_apply_gt k σ τ ⟨k.val + 1, h1⟩ (by dsimp; omega), Fin.val_last]
          have e0 : (⟨k.val + 1 - (k.val + 1), by omega⟩ : Fin (n - k.val)) =
              ⟨0, by omega⟩ := by ext; simp
          rwa [e0]
      rw [hSM_eq, Finset.card_singleton]
    · have hSM_eq : SM = ∅ := by
        ext j
        simp only [SM, S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hjbd⟩, rfl⟩
        have h1 : k.val + 1 < n + 1 := by omega
        simp only [h1, ↓reduceDIte] at hjbd
        have heq : (⟨k.val, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
        rw [heq, glue132_apply_eq, glue132_apply_gt k σ τ ⟨k.val + 1, h1⟩ (by dsimp; omega), Fin.val_last] at hjbd
        have e0 : (⟨k.val + 1 - (k.val + 1), by omega⟩ : Fin (n - k.val)) =
            ⟨0, by omega⟩ := by ext; simp
        rw [e0] at hjbd
        exact hbd hjbd
      rw [hSM_eq, Finset.card_empty]
    · have hSM_eq : SM = ∅ := by
        ext j; simp only [SM, S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hjn, _⟩, rfl⟩; exact hk hjn
      rw [hSM_eq, Finset.card_empty]
  rw [hSL, hSR, hSM]; ring

theorem glue132_pos_max {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin k.val))
    (τ : Equiv.Perm (Fin (n - k.val))) :
    (glue132 n k σ τ).symm (Fin.last n) = k := by
  rw [Equiv.symm_apply_eq]; exact (glue132_apply_eq k σ τ).symm

theorem glue132_injective {n : ℕ} (k : Fin (n + 1)) :
    Function.Injective (fun p : Equiv.Perm (Fin k.val) × Equiv.Perm (Fin (n - k.val)) =>
      glue132 n k p.1 p.2) := by
  rintro ⟨σ1, τ1⟩ ⟨σ2, τ2⟩ heq
  dsimp only at heq
  ext i
  · have hi := congrArg (fun f => (f ⟨i.val, by omega⟩).val) heq
    rw [glue132_apply_lt k σ1 τ1 ⟨i.val, by omega⟩ i.isLt,
        glue132_apply_lt k σ2 τ2 ⟨i.val, by omega⟩ i.isLt] at hi
    dsimp only at hi ⊢
    have hη : (⟨i.val, i.isLt⟩ : Fin k.val) = i := Fin.eta i i.isLt
    rw [hη] at hi; omega
  · have hi := congrArg (fun f => (f ⟨k.val + 1 + i.val, by omega⟩).val) heq
    rw [glue132_apply_gt k σ1 τ1 ⟨k.val + 1 + i.val, by omega⟩ (by dsimp; omega),
        glue132_apply_gt k σ2 τ2 ⟨k.val + 1 + i.val, by omega⟩ (by dsimp; omega)] at hi
    have hη : (⟨k.val + 1 + i.val - (k.val + 1), by omega⟩ : Fin (n - k.val)) = i := by ext; simp
    rw [hη] at hi; exact hi

theorem avoids132_left_gt_right {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (hπ : AvoidsPat pat132 π)
    (i j : Fin (n + 1)) (hi : i.val < (π.symm (Fin.last n)).val)
    (hj : (π.symm (Fin.last n)).val < j.val) :
    (π j).val < (π i).val := by
  set k := π.symm (Fin.last n)
  have hπk : π k = Fin.last n := Equiv.apply_symm_apply π (Fin.last n)
  have hij_ne : π i ≠ π j := fun h => by have := π.injective h; omega
  have hjk_ne : π j ≠ Fin.last n := fun h => by
    have : j = k := by rw [← Equiv.apply_symm_apply π (Fin.last n)] at h; exact π.injective h
    omega
  have hlt_n : (π j).val < n := by
    have := (π j).isLt
    have : (π j).val ≠ n := fun h => hjk_ne (Fin.ext h)
    omega
  by_contra hge
  have hlt : (π i).val < (π j).val := by
    have : (π i).val ≠ (π j).val := fun h => hij_ne (Fin.ext h)
    omega
  exact (avoidsPat132_iff π).mp hπ i k j (Fin.mk_lt_mk.mpr hi) (Fin.mk_lt_mk.mpr hj)
    ⟨Fin.mk_lt_mk.mpr hlt, by rw [hπk]; exact Fin.mk_lt_mk.mpr hlt_n⟩

theorem avoids132_split_bounds {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (hπ : AvoidsPat pat132 π) :
    (∀ i : Fin (n + 1), i.val < (π.symm (Fin.last n)).val →
      n - (π.symm (Fin.last n)).val ≤ (π i).val ∧ (π i).val < n) ∧
    (∀ j : Fin (n + 1), (π.symm (Fin.last n)).val < j.val →
      (π j).val < n - (π.symm (Fin.last n)).val) := by
  set k := π.symm (Fin.last n)
  have hπk : π k = Fin.last n := Equiv.apply_symm_apply π (Fin.last n)
  have hlt_n : ∀ x : Fin (n + 1), x ≠ k → (π x).val < n := by
    intro x hx
    have hne : π x ≠ Fin.last n := fun h => hx (π.injective (h.trans hπk.symm))
    have := (π x).isLt
    have : (π x).val ≠ n := fun h => hne (Fin.ext h)
    omega
  constructor
  · intro i hi
    refine ⟨?_, hlt_n i (fun h => by rw [h] at hi; exact lt_irrefl _ hi)⟩
    by_contra hlt
    push Not at hlt
    let R : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => k.val < j.val)
    have hRcard : R.card = n - k.val := by
      refine (Finset.card_bij (fun j _ => j.val - (k.val + 1)) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro j hj; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]; omega
      · intro a ha b hb hab; simp only [R, Finset.mem_filter] at ha hb; ext; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        refine ⟨⟨k.val + 1 + r, by omega⟩, ?_, by simp⟩
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hsub : R.image (fun j => (π j).val) ⊆ Finset.range (π i).val := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr (avoids132_left_gt_right hπ i j hi hj)
    have hinj : Set.InjOn (fun j : Fin (n + 1) => (π j).val) (R : Set (Fin (n + 1))) :=
      fun a _ b _ hab => π.injective (Fin.ext hab)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, hRcard, Finset.card_range] at hle
    omega
  · intro j hj
    by_contra hge
    push Not at hge
    let L : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => i.val < k.val)
    have hLcard : L.card = k.val := by
      refine (Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_).trans (Finset.card_range _)
      · intro i hi; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro a _ b _ hab; exact Fin.ext hab
      · intro r hr; simp only [Finset.mem_range] at hr
        refine ⟨⟨r, by omega⟩, ?_, rfl⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact hr
    have hsub : L.image (fun i => (π i).val) ⊆ Finset.Ico ((π j).val + 1) n := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr ⟨avoids132_left_gt_right hπ i j hi hj,
        hlt_n i (fun h => by rw [h] at hi; exact lt_irrefl _ hi)⟩
    have hinj : Set.InjOn (fun i : Fin (n + 1) => (π i).val) (L : Set (Fin (n + 1))) :=
      fun a _ b _ hab => π.injective (Fin.ext hab)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, hLcard, Nat.card_Ico] at hle
    have hltj := hlt_n j (fun h => by rw [h] at hj; exact lt_irrefl _ hj)
    have hklt := k.isLt; omega

theorem exists_glue132_of_avoids132 {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : AvoidsPat pat132 π) (k : Fin (n + 1)) (hk : π.symm (Fin.last n) = k) :
    ∃ (σ : Equiv.Perm (Fin k.val)) (τ : Equiv.Perm (Fin (n - k.val))),
      AvoidsPat pat132 σ ∧ AvoidsPat pat132 τ ∧ glue132 n k σ τ = π := by
  subst hk
  set k := π.symm (Fin.last n)
  rcases avoids132_split_bounds hπ with ⟨hL, hR⟩
  let fL : Fin k.val → Fin k.val := fun i =>
    ⟨(π ⟨i.val, by omega⟩).val - (n - k.val), by
      have := hL ⟨i.val, by omega⟩ i.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro a b hab
    have h1 := hL ⟨a.val, by omega⟩ a.isLt
    have h2 := hL ⟨b.val, by omega⟩ b.isLt
    have hval := congrArg Fin.val hab
    dsimp only [fL] at hval
    have hπeq : π ⟨a.val, by omega⟩ = π ⟨b.val, by omega⟩ := Fin.ext (by omega)
    have hidx := congrArg Fin.val (π.injective hπeq)
    exact Fin.ext hidx
  let fR : Fin (n - k.val) → Fin (n - k.val) := fun j =>
    ⟨(π ⟨k.val + 1 + j.val, by omega⟩).val, hR ⟨k.val + 1 + j.val, by omega⟩ (by dsimp; omega)⟩
  have hfR : Function.Injective fR := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [fR] at hval
    have hπeq : π ⟨k.val + 1 + a.val, by omega⟩ = π ⟨k.val + 1 + b.val, by omega⟩ := Fin.ext hval
    have := congrArg Fin.val (π.injective hπeq); dsimp at this; exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin k.val) := Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL)
  let τ : Equiv.Perm (Fin (n - k.val)) := Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR)
  have hglue : glue132 n k σ τ = π := by
    ext i
    by_cases h1 : i.val < k.val
    · rw [glue132_apply_lt k σ τ i h1]
      have hb := hL i h1
      change (n - k.val) + (fL ⟨i.val, h1⟩).val = (π i).val
      dsimp only [fL]
      have hη : (⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.eta i _
      rw [hη]; omega
    · by_cases h2 : i.val = k.val
      · have hik : i = k := Fin.ext h2
        rw [hik, glue132_apply_eq]
        exact (Equiv.apply_symm_apply π (Fin.last n)).symm ▸ rfl
      · have h3 : k.val < i.val := by omega
        rw [glue132_apply_gt k σ τ i h3]
        change (fR ⟨i.val - (k.val + 1), by omega⟩).val = (π i).val
        dsimp only [fR]
        have heq : (⟨k.val + 1 + (i.val - (k.val + 1)), by omega⟩ : Fin (n + 1)) = i := by
          ext; dsimp; omega
        rw [heq]
  have hσ_τ := (avoidsPat132_glue132_iff k σ τ).mp (hglue.symm ▸ hπ)
  exact ⟨σ, τ, hσ_τ.1, hσ_τ.2, hglue⟩

theorem avoidingPerms_singleton_mem {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) :
    π ∈ avoidingPerms n {σ} ↔ AvoidsPat σ π := by
  simp [avoidingPerms, AvoidsSet]

theorem B132_zero : B132 0 = 1 := by
  unfold B132 bigDescentPoly
  have h : avoidingPerms 0 {pat132} = {1} := by
    ext π; simp only [avoidingPerms_singleton_mem, Finset.mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
    rw [avoidsPat132_iff]; intro i; exact i.elim0
  rw [h, Finset.sum_singleton]; rfl

theorem B132_one : B132 1 = 1 := by
  unfold B132 bigDescentPoly
  have h : avoidingPerms 1 {pat132} = {1} := by
    ext π; simp only [avoidingPerms_singleton_mem, Finset.mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
    rw [avoidsPat132_iff]; intro i j _ hij; omega
  rw [h, Finset.sum_singleton]; simp [bdes]

theorem Bbar132_zero : Bbar132 0 = 0 := by simp [Bbar132, avoiding132StartMax]

theorem Bbar132_one : Bbar132 1 = 1 := by
  unfold Bbar132
  dsimp only [avoiding132StartMax]
  have h : (avoidingPerms 1 {pat132}).filter (fun π => π 0 = Fin.last 0) = {1} := by
    ext π; simp only [Finset.mem_filter, avoidingPerms_singleton_mem, Finset.mem_singleton]
    refine ⟨fun _ => Subsingleton.elim _ _, fun hπ => ⟨?_, by simp [hπ]⟩⟩
    rw [avoidsPat132_iff]; intro i j _ hij; omega
  rw [h, Finset.sum_singleton]; simp [bdes]

theorem Bnot132_zero : Bnot132 0 = 1 := by
  have := B132_eq_Bbar_add_Bnot 0
  rw [B132_zero, Bbar132_zero, zero_add] at this; exact this.symm

theorem Bnot132_one : Bnot132 1 = 0 := by
  have h := B132_eq_Bbar_add_Bnot 1
  rw [B132_one, Bbar132_one] at h
  calc Bnot132 1 = (1 + Bnot132 1) - 1 := by ring
    _ = 1 - 1 := by rw [← h]
    _ = 0 := by ring

/-- `[ERZ26]` Lemma 2.2 (first recurrence, subtraction-free):
    `B̄_{n+2}(t; 132) = B̄_{n+1}(t; 132) + t · C_{n+1}(t; 132)`. -/
theorem Bbar132_succ_succ (n : ℕ) :
    Bbar132 (n + 2) = Bbar132 (n + 1) + Polynomial.X * Bnot132 (n + 1) := by
  unfold Bbar132 Bnot132
  rw [Finset.mul_sum]
  have hbij : ∑ τ ∈ avoidingPerms (n + 1) {pat132},
      (Polynomial.X : Polynomial ℝ) ^ (bdes τ + if τ 0 = Fin.last n then 0 else 1) =
      ∑ π ∈ avoiding132StartMax (n + 2), (Polynomial.X : Polynomial ℝ) ^ bdes π := by
    refine Finset.sum_bij (fun τ _ => glue132 (n + 1) 0 1 τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [avoidingPerms_singleton_mem] at hτ
      simp only [avoiding132StartMax, Finset.mem_filter, avoidingPerms_singleton_mem]
      refine ⟨(avoidsPat132_glue132_iff (0 : Fin (n + 2)) 1 τ).mpr ⟨?_, hτ⟩,
              glue132_apply_eq (0 : Fin (n + 2)) 1 τ⟩
      rw [avoidsPat132_iff]; intro i; exact i.elim0
    · intro τ1 _ τ2 _ heq
      have h := glue132_injective (n := n + 1) (0 : Fin (n + 2)) (a₁ := (1, τ1)) (a₂ := (1, τ2)) heq
      exact congrArg Prod.snd h
    · intro π hπ
      simp only [avoiding132StartMax, Finset.mem_filter, avoidingPerms_singleton_mem] at hπ
      have hk0 : π.symm (Fin.last (n + 1)) = (0 : Fin (n + 2)) := by
        rw [Equiv.symm_apply_eq]; exact hπ.2.symm
      rcases exists_glue132_of_avoids132 hπ.1 0 hk0 with ⟨σ, τ, _, hτ, hglue⟩
      have hσ1 : σ = 1 := by ext i; have := i.isLt; simp at this
      rw [hσ1] at hglue
      exact ⟨τ, (avoidingPerms_singleton_mem pat132 τ).mpr hτ, hglue⟩
    · intro τ _
      rw [bdes_glue132 (0 : Fin (n + 2)) 1 τ]
      have hb1 : bdes (1 : Equiv.Perm (Fin (0 : Fin (n + 2)).val)) = 0 := by
        rw [bdes_eq_card_range]; simp
      have h0lt : (0 : Fin (n + 2)).val < n + 1 := by simp
      simp only [h0lt, ↓reduceDIte]
      rw [hb1, zero_add]
      have hcond : ((τ ⟨0, by simp⟩).val + 1 < n + 1) ↔ (τ 0 ≠ Fin.last n) := by
        have hlt := (τ 0).isLt
        change (τ 0).val + 1 < n + 1 ↔ τ 0 ≠ Fin.last n
        constructor
        · intro h heq; rw [heq, Fin.val_last] at h; omega
        · intro hne
          have hval : (τ 0).val ≠ n := fun h => hne (Fin.ext h)
          omega
      by_cases hlast : τ 0 = Fin.last n
      · have hnot : ¬ ((τ ⟨0, by simp⟩).val + 1 < n + 1) := by
          rw [hcond]; exact not_not.mpr hlast
        congr 2; split_ifs with h1
        · exact (hnot h1).elim
        · rfl
      · have hyes : (τ ⟨0, by simp⟩).val + 1 < n + 1 := hcond.mpr hlast
        congr 2; split_ifs with h1
        · rfl
        · exact (h1 hyes).elim
  rw [← hbij]
  have hsub : avoiding132StartMax (n + 1) ⊆ avoidingPerms (n + 1) {pat132} :=
    Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hsub, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    simp only [avoiding132StartMax, Finset.mem_filter] at hτ
    simp [hτ.2]
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    simp only [Finset.mem_sdiff, avoiding132StartMax, Finset.mem_filter] at hτ
    have hne : τ 0 ≠ Fin.last n := fun heq => hτ.2 ⟨hτ.1, heq⟩
    simp [hne, pow_succ']

/-- `[ERZ26]` Lemma 2.2 (second recurrence, subtraction-free):
    `C_{n+2}(t; 132) = B_{n+1}(t; 132) + t · ∑_{k=1}^{n} B_k(t; 132) B_{n+1-k}(t; 132)`. -/
theorem Bnot132_succ_succ (n : ℕ) :
    Bnot132 (n + 2) = B132 (n + 1) +
      Polynomial.X * ∑ k ∈ Finset.Ico 1 (n + 1), B132 k * B132 (n + 1 - k) := by
  unfold Bnot132
  let S := (avoidingPerms (n + 2) {pat132}) \ avoiding132StartMax (n + 2)
  have hpart : S = (Finset.Ico 1 (n + 2)).biUnion (fun k =>
      S.filter (fun π => (π.symm (Fin.last (n + 1))).val = k)) := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    constructor
    · intro hπ
      refine ⟨(π.symm (Fin.last (n + 1))).val, ⟨?_, (π.symm (Fin.last (n + 1))).isLt⟩, hπ, rfl⟩
      by_contra h0
      have hk0 : π.symm (Fin.last (n + 1)) = 0 := Fin.ext (by change (π.symm _).val = 0; omega)
      have hπ0 : π 0 = Fin.last (n + 1) := by
        rw [← hk0, Equiv.apply_symm_apply]
      simp only [S, Finset.mem_sdiff, avoiding132StartMax, Finset.mem_filter] at hπ
      exact hπ.2 ⟨hπ.1, hπ0⟩
    · rintro ⟨_, _, hπ, _⟩; exact hπ
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 (n + 2) : Set ℕ)
      (fun k => S.filter (fun π => (π.symm (Fin.last (n + 1))).val = k)) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro π ha hb
    simp only [Finset.mem_filter] at ha hb
    exact hab (ha.2.symm.trans hb.2)
  change ∑ π ∈ S, Polynomial.X ^ bdes π = _
  rw [hpart, Finset.sum_biUnion hdisj]
  have hsplit : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.mul_sum]
  congr 1
  · -- k = n + 1 term equals B132 (n + 1)
    unfold B132 bigDescentPoly
    let kl : Fin (n + 2) := Fin.last (n + 1)
    symm
    refine Finset.sum_bij (fun σ _ => glue132 (n + 1) kl σ 1) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [avoidingPerms_singleton_mem] at hσ
      simp only [Finset.mem_filter, S, Finset.mem_sdiff, avoiding132StartMax,
        avoidingPerms_singleton_mem]
      refine ⟨⟨(avoidsPat132_glue132_iff kl σ 1).mpr ⟨hσ, ?_⟩, ?_⟩, ?_⟩
      · rw [avoidsPat132_iff]; intro i; have := i.isLt; simp [kl] at this
      · rintro ⟨_, h0⟩
        have hpos := glue132_pos_max kl σ 1
        have h0' : (glue132 (n + 1) kl σ 1).symm (Fin.last (n + 1)) = 0 := by
          rw [Equiv.symm_apply_eq]; exact h0.symm
        rw [hpos] at h0'
        have := congrArg Fin.val h0'; simp [kl] at this
      · rw [glue132_pos_max]; simp [kl]
    · intro σ1 _ σ2 _ heq
      have h := glue132_injective (n := n + 1) kl (a₁ := (σ1, 1)) (a₂ := (σ2, 1)) heq
      exact congrArg Prod.fst h
    · intro π hπ
      simp only [Finset.mem_filter, S, Finset.mem_sdiff, avoidingPerms_singleton_mem] at hπ
      have hkl : π.symm (Fin.last (n + 1)) = kl := Fin.ext (by simp [kl, hπ.2])
      rcases exists_glue132_of_avoids132 hπ.1.1 kl hkl with ⟨σ, τ, hσ, _, hglue⟩
      have hτ1 : τ = 1 := by
        ext i; have := i.isLt; simp [kl] at this
      rw [hτ1] at hglue
      exact ⟨σ, (avoidingPerms_singleton_mem pat132 σ).mpr hσ, hglue⟩
    · intro σ _
      rw [bdes_glue132 kl σ 1]
      have hb1 : bdes (1 : Equiv.Perm (Fin (n + 1 - kl.val))) = 0 := by
        have h0 : n + 1 - kl.val = 0 := by simp [kl]
        rw [bdes_eq_card_range]; simp [h0]
      have hnot : ¬ (kl.val < n + 1) := by simp [kl]
      simp [hb1, hnot]
  · -- 1 ≤ k ≤ n terms equal X * B132 k * B132 (n + 1 - k)
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    let kf : Fin (n + 2) := ⟨k, by omega⟩
    unfold B132 bigDescentPoly
    rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => glue132 (n + 1) kf p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, avoidingPerms_singleton_mem] at hp
      simp only [Finset.mem_filter, S, Finset.mem_sdiff, avoiding132StartMax,
        avoidingPerms_singleton_mem]
      refine ⟨⟨(avoidsPat132_glue132_iff kf p.1 p.2).mpr hp, ?_⟩, ?_⟩
      · rintro ⟨_, h0⟩
        have hpos := glue132_pos_max kf p.1 p.2
        have h0' : (glue132 (n + 1) kf p.1 p.2).symm (Fin.last (n + 1)) = 0 := by
          rw [Equiv.symm_apply_eq]; exact h0.symm
        rw [hpos] at h0'
        have := congrArg Fin.val h0'; simp [kf] at this; omega
      · rw [glue132_pos_max]
    · intro p1 _ p2 _ heq
      exact glue132_injective (n := n + 1) kf heq
    · intro π hπ
      simp only [Finset.mem_filter, S, Finset.mem_sdiff, avoidingPerms_singleton_mem] at hπ
      have hkf : π.symm (Fin.last (n + 1)) = kf := Fin.ext hπ.2
      rcases exists_glue132_of_avoids132 hπ.1.1 kf hkf with ⟨σ, τ, hσ, hτ, hglue⟩
      exact ⟨(σ, τ), Finset.mem_product.mpr ⟨(avoidingPerms_singleton_mem pat132 σ).mpr hσ,
        (avoidingPerms_singleton_mem pat132 τ).mpr hτ⟩, hglue⟩
    · intro p _
      rw [bdes_glue132 kf p.1 p.2]
      have hlt : kf.val < n + 1 := hk.2
      have hτ0 : (p.2 ⟨0, by omega⟩).val + 1 < n + 1 := by
        have := (p.2 ⟨0, by omega⟩).isLt
        omega
      simp only [hlt, hτ0, ↓reduceDIte, ↓reduceIte]
      ring

/-- Combined `[ERZ26]` Lemma 2.2 recurrence for `B_n(t; 132)`:
    `B_{n+2} = B̄_{n+2} + B_{n+1} + X · ∑_{k=1}^{n} B_k · B_{n+1-k}`. -/
theorem B132_succ_succ (n : ℕ) :
    B132 (n + 2) = Bbar132 (n + 2) + B132 (n + 1) +
      Polynomial.X * ∑ k ∈ Finset.Ico 1 (n + 1), B132 k * B132 (n + 1 - k) := by
  rw [B132_eq_Bbar_add_Bnot, Bnot132_succ_succ]; ring

theorem B132_two : B132 2 = 2 := by
  have hb2 := Bbar132_succ_succ 0
  rw [Bbar132_one, Bnot132_one, mul_zero, add_zero] at hb2
  have h2 := B132_succ_succ 0
  rw [hb2, B132_one] at h2
  simp at h2; norm_num at h2; exact h2

theorem B132_three : B132 3 = 3 + 2 * Polynomial.X := by
  have hb2 : Bbar132 2 = 1 := by
    have := Bbar132_succ_succ 0; rw [Bbar132_one, Bnot132_one, mul_zero, add_zero] at this; exact this
  have hc2 : Bnot132 2 = 1 := by
    have := Bnot132_succ_succ 0; rw [B132_one] at this; simpa using this
  have hb3 := Bbar132_succ_succ 1
  rw [hb2, hc2, mul_one] at hb3
  have h3 := B132_succ_succ 1
  rw [hb3, B132_two] at h3
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, B132_one] at h3
  rw [h3]; ring

/-! ### 4. Subtraction-Free `Nat` DP Table, Exact Coefficients, Degrees & Growth Bounds -/

/-- Pure-`Nat` polynomial addition (dense little-endian coefficient lists). -/
def natPolyAdd : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: natPolyAdd xs ys

/-- Pure-`Nat` scalar multiplication on dense coefficient lists. -/
def natPolyScale (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (c * x) :: natPolyScale c xs

/-- Pure-`Nat` polynomial multiplication on dense coefficient lists. -/
def natPolyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, b => natPolyAdd (natPolyScale a b) (0 :: natPolyMul as b)

/-- Real polynomial represented by a dense little-endian `List ℕ`. -/
noncomputable def polyOfNatList : List ℕ → Polynomial ℝ
  | [] => 0
  | a :: as => Polynomial.C (a : ℝ) + Polynomial.X * polyOfNatList as

theorem polyOfNatList_add (a b : List ℕ) :
    polyOfNatList (natPolyAdd a b) = polyOfNatList a + polyOfNatList b := by
  induction a generalizing b with
  | nil => cases b <;> simp [natPolyAdd, polyOfNatList]
  | cons x xs ih =>
    cases b with
    | nil => simp [natPolyAdd, polyOfNatList]
    | cons y ys =>
      simp only [natPolyAdd, polyOfNatList, ih, Nat.cast_add, map_add]; ring

theorem polyOfNatList_scale (c : ℕ) (b : List ℕ) :
    polyOfNatList (natPolyScale c b) = Polynomial.C (c : ℝ) * polyOfNatList b := by
  induction b with
  | nil => simp [natPolyScale, polyOfNatList]
  | cons y ys ih =>
    simp only [natPolyScale, polyOfNatList, ih, Nat.cast_mul, map_mul]; ring

theorem polyOfNatList_mul (a b : List ℕ) :
    polyOfNatList (natPolyMul a b) = polyOfNatList a * polyOfNatList b := by
  induction a with
  | nil => simp [natPolyMul, polyOfNatList]
  | cons x xs ih =>
    simp only [natPolyMul, polyOfNatList_add, polyOfNatList_scale, polyOfNatList, ih,
      Nat.cast_zero, map_zero, zero_add]
    ring

theorem polyOfNatList_coeff (l : List ℕ) (k : ℕ) :
    (polyOfNatList l).coeff k = ((l.getD k 0 : ℕ) : ℝ) := by
  induction l generalizing k with
  | nil => simp [polyOfNatList]
  | cons a as ih =>
    cases k with
    | zero => simp [polyOfNatList]
    | succ k' => simp [polyOfNatList, Polynomial.coeff_X_mul, ih]

theorem polyOfNatList_coeff_nonneg (l : List ℕ) (k : ℕ) : 0 ≤ (polyOfNatList l).coeff k := by
  rw [polyOfNatList_coeff]; exact Nat.cast_nonneg _

/-- Single `O(n^2)` DP step appending `(A_m, C_m, B_m)` using pure `Nat` arithmetic. -/
def dp132Step (tbl : List (List ℕ × List ℕ × List ℕ)) : List (List ℕ × List ℕ × List ℕ) :=
  let m := tbl.length
  if m = 0 then [([], [1], [1])]
  else if m = 1 then tbl ++ [([1], [], [1])]
  else
    let prev := tbl.getD (m - 1) ([], [], [])
    let aNext := natPolyAdd prev.1 (0 :: prev.2.1)
    let conv := (List.range (m - 2)).foldl (fun acc i =>
      let k := i + 1
      let bk := (tbl.getD k ([], [], [])).2.2
      let bmk := (tbl.getD (m - 1 - k) ([], [], [])).2.2
      natPolyAdd acc (natPolyMul bk bmk)) []
    let cNext := natPolyAdd prev.2.2 (0 :: conv)
    let bNext := natPolyAdd aNext cNext
    tbl ++ [(aNext, cNext, bNext)]

/-- Memoized `O(n^3)` pure-`Nat` DP table `[(A_0, C_0, B_0), …, (A_n, C_n, B_n)]`. -/
def dp132Table : ℕ → List (List ℕ × List ℕ × List ℕ)
  | 0 => [([], [1], [1])]
  | n + 1 => dp132Step (dp132Table n)

/-- Pure-`Nat` coefficient list of `B_n(t; 132)` computed in `O(n^3)`. -/
def b132Coeffs (n : ℕ) : List ℕ :=
  ((dp132Table n).getD n ([], [], [])).2.2

theorem dp132Table_length (n : ℕ) : (dp132Table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dp132Table, dp132Step, ih]
    split_ifs <;> simp [List.length_append] <;> omega

theorem dp132Table_prefix (n k : ℕ) (hk : k ≤ n) :
    (dp132Table n).getD k ([], [], []) = (dp132Table k).getD k ([], [], []) := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkn : k ≤ n := Nat.le_of_lt_succ hlt
      have hlen : (dp132Table n).length = n + 1 := dp132Table_length n
      have hget : ∀ (l : List (List ℕ × List ℕ × List ℕ)) (x : List ℕ × List ℕ × List ℕ),
          k < l.length → (l ++ [x]).getD k ([], [], []) = l.getD k ([], [], []) := by
        intro l x hkl
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkl]
      have hne0 : ¬ (n + 1 = 0) := by omega
      simp only [dp132Table, dp132Step, hlen, hne0, ↓reduceIte]
      split_ifs <;> rw [hget _ _ (by omega), ih hkn]

theorem polyOfNatList_foldl_add {α : Type*} (l : List α) (f : α → List ℕ) (init : List ℕ) :
    polyOfNatList (l.foldl (fun acc x => natPolyAdd acc (f x)) init) =
      polyOfNatList init + (l.map (fun x => polyOfNatList (f x))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, polyOfNatList_add]
    ring

theorem dp132Table_spec (n : ℕ) :
    polyOfNatList ((dp132Table n).getD n ([], [], [])).1 = Bbar132 n ∧
    polyOfNatList ((dp132Table n).getD n ([], [], [])).2.1 = Bnot132 n ∧
    polyOfNatList ((dp132Table n).getD n ([], [], [])).2.2 = B132 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [dp132Table, polyOfNatList, Bbar132_zero, Bnot132_zero, B132_zero]
    | 1 =>
      simp [dp132Table, dp132Step, polyOfNatList, Bbar132_one, Bnot132_one, B132_one]
    | m + 2 =>
      have hlen : (dp132Table (m + 1)).length = m + 2 := dp132Table_length (m + 1)
      have hget_last : ∀ (l : List (List ℕ × List ℕ × List ℕ)) (x : List ℕ × List ℕ × List ℕ),
          (l ++ [x]).getD l.length ([], [], []) = x := by
        intro l x; simp [List.getD_eq_getElem?_getD]
      have hstep : (dp132Table (m + 2)).getD (m + 2) ([], [], []) =
          (let prev := (dp132Table (m + 1)).getD (m + 1) ([], [], [])
           let aNext := natPolyAdd prev.1 (0 :: prev.2.1)
           let conv := (List.range m).foldl (fun acc i =>
             let k := i + 1
             let bk := ((dp132Table (m + 1)).getD k ([], [], [])).2.2
             let bmk := ((dp132Table (m + 1)).getD (m + 1 - k) ([], [], [])).2.2
             natPolyAdd acc (natPolyMul bk bmk)) []
           let cNext := natPolyAdd prev.2.2 (0 :: conv)
           (aNext, cNext, natPolyAdd aNext cNext)) := by
        conv_lhs => rw [dp132Table, dp132Step]
        have hm0 : ¬ (dp132Table (m + 1)).length = 0 := by omega
        have hm1 : ¬ (dp132Table (m + 1)).length = 1 := by omega
        simp only [hm0, hm1, ↓reduceIte]
        have hidx : m + 2 = (dp132Table (m + 1)).length := hlen.symm
        conv_lhs => arg 2; rw [hidx]
        rw [hget_last]
        simp only [hlen, Nat.add_sub_cancel]
        rfl
      rw [hstep]
      have hprev := ih (m + 1) (by omega)
      have ha : polyOfNatList (natPolyAdd ((dp132Table (m + 1)).getD (m + 1) ([], [], [])).1
          (0 :: ((dp132Table (m + 1)).getD (m + 1) ([], [], [])).2.1)) = Bbar132 (m + 2) := by
        rw [polyOfNatList_add, polyOfNatList, Nat.cast_zero, map_zero, zero_add,
            hprev.1, hprev.2.1, Bbar132_succ_succ]
      have hconv : polyOfNatList ((List.range m).foldl (fun acc i =>
          natPolyAdd acc (natPolyMul ((dp132Table (m + 1)).getD (i + 1) ([], [], [])).2.2
            ((dp132Table (m + 1)).getD (m + 1 - (i + 1)) ([], [], [])).2.2)) []) =
          ∑ k ∈ Finset.Ico 1 (m + 1), B132 k * B132 (m + 1 - k) := by
        rw [polyOfNatList_foldl_add, polyOfNatList, zero_add]
        have hmap : (List.range m).map (fun i => polyOfNatList
            (natPolyMul ((dp132Table (m + 1)).getD (i + 1) ([], [], [])).2.2
              ((dp132Table (m + 1)).getD (m + 1 - (i + 1)) ([], [], [])).2.2)) =
            (List.range m).map (fun i => B132 (i + 1) * B132 (m + 1 - (i + 1))) := by
          refine List.map_congr_left fun i hi => ?_
          rw [List.mem_range] at hi
          rw [polyOfNatList_mul, dp132Table_prefix (m + 1) (i + 1) (by omega),
              dp132Table_prefix (m + 1) (m + 1 - (i + 1)) (by omega),
              (ih (i + 1) (by omega)).2.2, (ih (m + 1 - (i + 1)) (by omega)).2.2]
        rw [hmap]
        have hlist_sum : ∀ (r : ℕ) (g : ℕ → Polynomial ℝ),
            ((List.range r).map g).sum = ∑ i ∈ Finset.range r, g i := by
          intro r g
          induction r with
          | zero => simp
          | succ r ih_r =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, ih_r, Finset.sum_range_succ]
        rw [hlist_sum]
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega
        · intro a _ b _ hab; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      have hc : polyOfNatList (natPolyAdd ((dp132Table (m + 1)).getD (m + 1) ([], [], [])).2.2
          (0 :: (List.range m).foldl (fun acc i =>
            natPolyAdd acc (natPolyMul ((dp132Table (m + 1)).getD (i + 1) ([], [], [])).2.2
              ((dp132Table (m + 1)).getD (m + 1 - (i + 1)) ([], [], [])).2.2)) [])) =
          Bnot132 (m + 2) := by
        rw [polyOfNatList_add, polyOfNatList, Nat.cast_zero, map_zero, zero_add,
            hprev.2.2, hconv, Bnot132_succ_succ]
      refine ⟨ha, hc, ?_⟩
      rw [polyOfNatList_add, ha, hc, B132_eq_Bbar_add_Bnot]

theorem polyOfNatList_b132Coeffs (n : ℕ) : polyOfNatList (b132Coeffs n) = B132 n :=
  (dp132Table_spec n).2.2

theorem Bbar132_coeff_nonneg (n k : ℕ) : 0 ≤ (Bbar132 n).coeff k := by
  rw [← (dp132Table_spec n).1]; exact polyOfNatList_coeff_nonneg _ _

theorem Bnot132_coeff_nonneg (n k : ℕ) : 0 ≤ (Bnot132 n).coeff k := by
  rw [← (dp132Table_spec n).2.1]; exact polyOfNatList_coeff_nonneg _ _

theorem B132_coeff_nonneg (n k : ℕ) : 0 ≤ (B132 n).coeff k := by
  rw [← polyOfNatList_b132Coeffs n]; exact polyOfNatList_coeff_nonneg _ _

theorem Bbar132_eval_zero (n : ℕ) (hn : 1 ≤ n) : (Bbar132 n).eval 0 = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [Bbar132_one]
    | succ m =>
      rw [Bbar132_succ_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          zero_mul, add_zero]
      exact ih (by omega)

theorem B132_eval_zero (n : ℕ) (hn : 1 ≤ n) : (B132 n).eval 0 = (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [B132_one]
    | succ m =>
      rw [B132_succ_succ, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, zero_mul, add_zero, Bbar132_eval_zero (m + 2) (by omega),
          ih (by omega)]
      push_cast; ring

theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem Bbar132_coeff_one (n : ℕ) :
    (Bbar132 (n + 1)).coeff 1 = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp [Bbar132_one, Polynomial.coeff_one]
  | succ m ih =>
    rw [Bbar132_succ_succ, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih]
    have hc0 : (Bnot132 (m + 1)).coeff 0 = (m : ℝ) := by
      have h1 := congrArg (Polynomial.eval 0) (B132_eq_Bbar_add_Bnot (m + 1))
      simp only [Polynomial.eval_add, B132_eval_zero (m + 1) (by omega),
        Bbar132_eval_zero (m + 1) (by omega), ← Polynomial.coeff_zero_eq_eval_zero] at h1
      push_cast at h1; linarith
    rw [hc0]; push_cast; ring

theorem sum_Ico_mul_sub (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    have hsplit : ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * ((m + 2 - k : ℕ) : ℝ) =
        ∑ k ∈ Finset.Ico 1 (m + 1), ((k : ℝ) * ((m + 1 - k : ℕ) : ℝ) + (k : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      have hnat : m + 2 - k = (m + 1 - k) + 1 := by omega
      rw [hnat]; push_cast; ring
    rw [hsplit, Finset.sum_add_distrib, ih]
    have htri : ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have h0 : ∑ k ∈ Finset.range (m + 1), (k : ℝ) =
          (0 : ℝ) + ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) := by
        have : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [this, Finset.sum_insert (by simp)]; simp
      have hnat_sum : 2 * ∑ k ∈ Finset.range (m + 1), k = m * (m + 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two (m + 1)
      have hcast : (2 : ℝ) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
        have hc := congrArg (Nat.cast (R := ℝ)) hnat_sum
        push_cast at hc; exact hc
      linarith
    rw [htri]
    have hsub : m + 2 - (m + 1) = 1 := by omega
    rw [hsub]; push_cast; ring

theorem B132_coeff_one (n : ℕ) :
    (B132 (n + 1)).coeff 1 =
      ((n + 1 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 6)) / 24 := by
  induction n with
  | zero => simp [B132_one, Polynomial.coeff_one]
  | succ m ih =>
    rw [B132_succ_succ, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Bbar132_coeff_one (m + 1), ih, coeff_finset_sum]
    have hconv : ∑ k ∈ Finset.Ico 1 (m + 1), (B132 k * B132 (m + 1 - k)).coeff 0 =
        ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * ((m + 1 - k : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_zero_eq_eval_zero,
          B132_eval_zero k (by omega), B132_eval_zero (m + 1 - k) (by omega)]
    rw [hconv, sum_Ico_mul_sub]
    push_cast; ring

theorem B132_deg_profile (n : ℕ) (hn : 1 ≤ n) :
    (0 < (Bbar132 n).coeff (deg132 n) ∧ ∀ j, deg132 n < j → (Bbar132 n).coeff j = 0) ∧
    ((2 ≤ n → 0 < (Bnot132 n).coeff ((2 * n - 3) / 3)) ∧
     ∀ j, (2 * n - 3) / 3 < j → (Bnot132 n).coeff j = 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      refine ⟨⟨by simp [deg132, Bbar132_one], fun j hj => ?_⟩,
              ⟨fun h2 => by omega, fun j _ => by simp [Bnot132_one]⟩⟩
      simp only [deg132] at hj; rw [Bbar132_one, Polynomial.coeff_one]; split_ifs with h <;> [omega; rfl]
    | 2 =>
      have hb2 : Bbar132 2 = 1 := by
        have := Bbar132_succ_succ 0; rw [Bbar132_one, Bnot132_one, mul_zero, add_zero] at this; exact this
      have hc2 : Bnot132 2 = 1 := by
        have := Bnot132_succ_succ 0; rw [B132_one] at this; simpa using this
      refine ⟨⟨by simp [deg132, hb2], fun j hj => ?_⟩,
              ⟨fun _ => by simp [hc2], fun j hj => ?_⟩⟩
      · simp only [deg132] at hj; rw [hb2, Polynomial.coeff_one]; split_ifs with h <;> [omega; rfl]
      · rw [hc2, Polynomial.coeff_one]; split_ifs with h <;> [omega; rfl]
    | m + 3 =>
      have hprev := ih (m + 2) (by omega) (by omega)
      have hB_zero : ∀ r, 1 ≤ r → r < m + 3 → ∀ j, deg132 r < j → (B132 r).coeff j = 0 := by
        intro r hr1 hrlt j hj
        have hr := ih r hrlt hr1
        rw [B132_eq_Bbar_add_Bnot, Polynomial.coeff_add, hr.1.2 j hj,
            hr.2.2 j (by unfold deg132 at hj; omega), add_zero]
      have hB_pos : ∀ r, 1 ≤ r → r < m + 3 → 0 < (B132 r).coeff (deg132 r) := by
        intro r hr1 hrlt
        have hr := ih r hrlt hr1
        rw [B132_eq_Bbar_add_Bnot, Polynomial.coeff_add]
        have := Bnot132_coeff_nonneg r (deg132 r); linarith [hr.1.1]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · -- 0 < (Bbar132 (m + 3)).coeff (deg132 (m + 3))
        rw [Bbar132_succ_succ, Polynomial.coeff_add]
        have hd : deg132 (m + 3) = (2 * (m + 2) - 3) / 3 + 1 := by unfold deg132; omega
        rw [hd, Polynomial.coeff_X_mul]
        have h1 := Bbar132_coeff_nonneg (m + 2) ((2 * (m + 2) - 3) / 3 + 1)
        have h2 := hprev.2.1 (by omega)
        linarith
      · -- ∀ j > deg132 (m + 3), (Bbar132 (m + 3)).coeff j = 0
        intro j hj
        rw [Bbar132_succ_succ, Polynomial.coeff_add]
        cases j with
        | zero => unfold deg132 at hj; omega
        | succ j' =>
          rw [Polynomial.coeff_X_mul, hprev.1.2 (j' + 1) (by unfold deg132 at hj ⊢; omega),
              hprev.2.2 j' (by unfold deg132 at hj; omega), add_zero]
      · -- 0 < (Bnot132 (m + 3)).coeff ((2 * (m + 3) - 3) / 3)
        intro _
        rw [Bnot132_succ_succ, Polynomial.coeff_add]
        have hterm_nn : ∀ t, 0 ≤ (Polynomial.X * ∑ k ∈ Finset.Ico 1 (m + 2),
            B132 k * B132 (m + 2 - k)).coeff t := by
          intro t
          cases t with
          | zero => simp
          | succ t' =>
            rw [Polynomial.coeff_X_mul, coeff_finset_sum]
            refine Finset.sum_nonneg fun k _ => ?_
            rw [Polynomial.coeff_mul]
            exact Finset.sum_nonneg fun p _ =>
              mul_nonneg (B132_coeff_nonneg _ _) (B132_coeff_nonneg _ _)
        by_cases hmod : (m + 3) % 3 = 0
        · -- k = 1 term contributes > 0
          have h1 : 0 ≤ (B132 (m + 2)).coeff ((2 * (m + 3) - 3) / 3) := B132_coeff_nonneg _ _
          have hd_eq : (2 * (m + 3) - 3) / 3 = deg132 (m + 1) + 1 := by unfold deg132; omega
          rw [hd_eq] at h1 ⊢
          rw [Polynomial.coeff_X_mul, coeff_finset_sum]
          have hmem : (1 : ℕ) ∈ Finset.Ico 1 (m + 2) := by simp
          have hle_sum : (B132 1 * B132 (m + 2 - 1)).coeff (deg132 (m + 1)) ≤
              ∑ k ∈ Finset.Ico 1 (m + 2), (B132 k * B132 (m + 2 - k)).coeff (deg132 (m + 1)) := by
            refine Finset.single_le_sum
              (f := fun k => (B132 k * B132 (m + 2 - k)).coeff (deg132 (m + 1))) (fun k _ => ?_) hmem
            rw [Polynomial.coeff_mul]
            exact Finset.sum_nonneg fun p _ =>
              mul_nonneg (B132_coeff_nonneg _ _) (B132_coeff_nonneg _ _)
          have h1val : (B132 1 * B132 (m + 2 - 1)).coeff (deg132 (m + 1)) =
              (B132 (m + 1)).coeff (deg132 (m + 1)) := by
            simp [B132_one]
          have hpos := hB_pos (m + 1) (by omega) (by omega)
          linarith
        · -- B132 (m + 2) already has deg132 (m + 2) = (2 * (m + 3) - 3) / 3
          have hd_eq : (2 * (m + 3) - 3) / 3 = deg132 (m + 2) := by
            unfold deg132
            have hrem : m % 3 = 1 ∨ m % 3 = 2 := by omega
            rcases hrem with hm | hm <;> omega
          rw [hd_eq]
          have hpos := hB_pos (m + 2) (by omega) (by omega)
          linarith [hterm_nn (deg132 (m + 2))]
      · -- ∀ j > (2 * (m + 3) - 3) / 3, (Bnot132 (m + 3)).coeff j = 0
        intro j hj
        rw [Bnot132_succ_succ, Polynomial.coeff_add,
            hB_zero (m + 2) (by omega) (by omega) j (by unfold deg132; omega), zero_add]
        cases j with
        | zero => omega
        | succ j' =>
          rw [Polynomial.coeff_X_mul, coeff_finset_sum]
          refine Finset.sum_eq_zero fun k hk => ?_
          simp only [Finset.mem_Ico] at hk
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          by_cases hp1 : deg132 k < p.1
          · rw [hB_zero k (by omega) (by omega) p.1 hp1, zero_mul]
          · have hp2 : deg132 (m + 2 - k) < p.2 := by unfold deg132 at hp1 ⊢; omega
            rw [hB_zero (m + 2 - k) (by omega) (by omega) p.2 hp2, mul_zero]

theorem B132_natDegree (n : ℕ) (hn : 1 ≤ n) : (B132 n).natDegree = deg132 n := by
  have hprof := B132_deg_profile n hn
  have hpos : 0 < (B132 n).coeff (deg132 n) := by
    rw [B132_eq_Bbar_add_Bnot, Polynomial.coeff_add]
    linarith [hprof.1.1, Bnot132_coeff_nonneg n (deg132 n)]
  have hle : (B132 n).natDegree ≤ deg132 n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [B132_eq_Bbar_add_Bnot, Polynomial.coeff_add, hprof.1.2 j hj,
        hprof.2.2 j (by unfold deg132 at hj; omega), add_zero]
  have hge : deg132 n ≤ (B132 n).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (ne_of_gt hpos)
  omega

theorem B132_leadingCoeff_pos (n : ℕ) : 0 < (B132 n).leadingCoeff := by
  cases n with
  | zero => simp [B132_zero]
  | succ k =>
    rw [Polynomial.leadingCoeff, B132_natDegree (k + 1) (by omega),
        B132_eq_Bbar_add_Bnot, Polynomial.coeff_add]
    linarith [(B132_deg_profile (k + 1) (by omega)).1.1, Bnot132_coeff_nonneg (k + 1) (deg132 (k + 1))]

/-! ### 5. Growth Bounds & Convergent Generating Function (`[ERZ26]` Theorem 2.1) -/

theorem eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

theorem sum_conv_le_sq {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), g j * g (k - j) ≤
      (∑ i ∈ Finset.range (M + 1), g i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  let T := (Finset.range (M + 1)).sigma (fun k => Finset.range (k + 1))
  have h1 : ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), g j * g (k - j) =
      ∑ x ∈ T, g x.2 * g (x.1 - x.2) :=
    (Finset.sum_sigma (Finset.range (M + 1)) (fun k => Finset.range (k + 1))
      (fun x => g x.2 * g (x.1 - x.2))).symm
  rw [h1]
  have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2)) (T : Set (Σ _ : ℕ, ℕ)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_range] at ha hb
    have hfst : a.2 = b.2 := congrArg Prod.fst hab
    have hsnd : a.1 - a.2 = b.1 - b.2 := congrArg Prod.snd hab
    have h1eq : a.1 = b.1 := by omega
    cases a; cases b; simp_all
  have hsub : T.image (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2)) ⊆
      Finset.range (M + 1) ×ˢ Finset.range (M + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    simp only [T, Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_product, Finset.mem_range]; omega
  calc ∑ x ∈ T, g x.2 * g (x.1 - x.2)
      = ∑ p ∈ T.image (fun x : Σ _ : ℕ, ℕ => (x.2, x.1 - x.2)), g p.1 * g p.2 :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => g p.1 * g p.2) hinj).symm
    _ ≤ ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), g p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (hg p.1) (hg p.2))
    _ = ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), g i * g j :=
        Finset.sum_product' (Finset.range (M + 1)) (Finset.range (M + 1)) (fun i j => g i * g j)

theorem Bbar132_eval_one (n : ℕ) : (Bbar132 (n + 1)).eval 1 = (B132 n).eval 1 := by
  cases n with
  | zero => simp [Bbar132_one, B132_zero]
  | succ m =>
    rw [Bbar132_succ_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
        ← Polynomial.eval_add, ← B132_eq_Bbar_add_Bnot]

theorem B132_eval_one_nonneg (n : ℕ) : 0 ≤ (B132 n).eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun k _ => by simpa using B132_coeff_nonneg n k

theorem B132_eval_one_catalan (n : ℕ) :
    (B132 (n + 1)).eval 1 =
      ∑ k ∈ Finset.range (n + 1), (B132 k).eval 1 * (B132 (n - k)).eval 1 := by
  cases n with
  | zero => simp [B132_zero, B132_one]
  | succ m =>
    rw [B132_succ_succ, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, one_mul, Bbar132_eval_one (m + 1), eval_finset_sum]
    have hsplit : Finset.range (m + 2) =
        insert 0 (insert (m + 1) (Finset.Ico 1 (m + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [B132_zero, Polynomial.eval_one, one_mul, Nat.sub_zero, Nat.sub_self, mul_one,
      Polynomial.eval_mul]
    ring

theorem B132_eval_one_le_four_pow (n : ℕ) : (B132 n).eval 1 ≤ (4 : ℝ) ^ n := by
  let g : ℕ → ℝ := fun k => (B132 k).eval 1 * (1 / 4 : ℝ) ^ k
  have hg : ∀ k, 0 ≤ g k := fun k => mul_nonneg (B132_eval_one_nonneg k) (by positivity)
  have hS : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), g k ≤ 2 := by
    intro N
    induction N with
    | zero => simp [g, B132_zero]
    | succ M ih =>
      rw [Finset.sum_range_succ']
      have hg0 : g 0 = 1 := by simp [g, B132_zero]
      rw [hg0]
      have hrew : ∑ k ∈ Finset.range (M + 1), g (k + 1) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (k + 1), g j * g (k - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [g]
        rw [B132_eval_one_catalan k, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hpow : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (k - j)) := by
          rw [← pow_add, Nat.add_sub_of_le hjk, pow_succ']
        rw [hpow]; ring
      have hconv : ∑ k ∈ Finset.range (M + 1), g (k + 1) ≤
          (1 / 4 : ℝ) * (∑ i ∈ Finset.range (M + 1), g i) ^ 2 := by
        rw [hrew]; exact mul_le_mul_of_nonneg_left (sum_conv_le_sq hg M) (by norm_num)
      have hS_nn : 0 ≤ ∑ i ∈ Finset.range (M + 1), g i := Finset.sum_nonneg fun i _ => hg i
      nlinarith
  cases n with
  | zero => simp [B132_zero]
  | succ m =>
    have h2 := hS (m + 1)
    have hterm : g 0 + g (m + 1) ≤ ∑ k ∈ Finset.range (m + 2), g k := by
      have hsub : ({0, m + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]; omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hg k)
      rw [Finset.sum_pair (by omega)] at hle; exact hle
    have hg0 : g 0 = 1 := by simp [g, B132_zero]
    rw [hg0] at hterm
    have hpow : (B132 (m + 1)).eval 1 * (1 / 4 : ℝ) ^ (m + 1) ≤ 1 := by
      change g (m + 1) ≤ 1; linarith
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
    have hmul : (B132 (m + 1)).eval 1 * ((1 / 4 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1)) ≤
        1 * (4 : ℝ) ^ (m + 1) := by nlinarith
    have hcancel : (1 / 4 : ℝ) ^ (m + 1) * (4 : ℝ) ^ (m + 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hcancel] at hmul; linarith

theorem abs_B132_eval_neg_le {u : ℝ} (hu : 0 < u) (n : ℕ) :
    |(B132 n).eval (-u)| ≤ (4 * (1 + u)) ^ n := by
  have hdeg_le : (B132 n).natDegree ≤ n := by
    cases n with
    | zero => simp [B132_zero]
    | succ m => rw [B132_natDegree (m + 1) (by omega)]; unfold deg132; omega
  have hev_neg : (B132 n).eval (-u) = ∑ k ∈ Finset.range (n + 1), (B132 n).coeff k * (-u) ^ k :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le) (-u)
  have h1 : |(B132 n).eval (-u)| ≤ (B132 n).eval 1 * (1 + u) ^ n := by
    rw [hev_neg]
    calc |∑ k ∈ Finset.range (n + 1), (B132 n).coeff k * (-u) ^ k|
        ≤ ∑ k ∈ Finset.range (n + 1), |(B132 n).coeff k * (-u) ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (B132 n).coeff k * (1 + u) ^ n := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (B132_coeff_nonneg n k), abs_of_pos hu]
          refine mul_le_mul_of_nonneg_left ?_ (B132_coeff_nonneg n k)
          calc u ^ k ≤ (1 + u) ^ k := pow_le_pow_left₀ hu.le (by linarith) k
            _ ≤ (1 + u) ^ n := pow_le_pow_right₀ (by linarith) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ = (B132 n).eval 1 * (1 + u) ^ n := by
          rw [← Finset.sum_mul, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]; simp
  calc |(B132 n).eval (-u)| ≤ (B132 n).eval 1 * (1 + u) ^ n := h1
    _ ≤ (4 : ℝ) ^ n * (1 + u) ^ n :=
        mul_le_mul_of_nonneg_right (B132_eval_one_le_four_pow n) (by positivity)
    _ = (4 * (1 + u)) ^ n := (mul_pow 4 (1 + u) n).symm

theorem abs_Bbar132_eval_neg_le {u : ℝ} (hu : 0 < u) (n : ℕ) :
    |(Bbar132 n).eval (-u)| ≤ (4 * (1 + u)) ^ n := by
  have hdeg_le : (Bbar132 n).natDegree ≤ n := by
    cases n with
    | zero => simp [Bbar132_zero]
    | succ m =>
      have hprof := (B132_deg_profile (m + 1) (by omega)).1.2
      have hle : (Bbar132 (m + 1)).natDegree ≤ deg132 (m + 1) :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hprof
      unfold deg132 at hle; omega
  have hev_neg : (Bbar132 n).eval (-u) = ∑ k ∈ Finset.range (n + 1), (Bbar132 n).coeff k * (-u) ^ k :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le) (-u)
  have h1 : |(Bbar132 n).eval (-u)| ≤ (Bbar132 n).eval 1 * (1 + u) ^ n := by
    rw [hev_neg]
    calc |∑ k ∈ Finset.range (n + 1), (Bbar132 n).coeff k * (-u) ^ k|
        ≤ ∑ k ∈ Finset.range (n + 1), |(Bbar132 n).coeff k * (-u) ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (Bbar132 n).coeff k * (1 + u) ^ n := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (Bbar132_coeff_nonneg n k), abs_of_pos hu]
          refine mul_le_mul_of_nonneg_left ?_ (Bbar132_coeff_nonneg n k)
          calc u ^ k ≤ (1 + u) ^ k := pow_le_pow_left₀ hu.le (by linarith) k
            _ ≤ (1 + u) ^ n := pow_le_pow_right₀ (by linarith) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ = (Bbar132 n).eval 1 * (1 + u) ^ n := by
          rw [← Finset.sum_mul, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]; simp
  have hle4 : (Bbar132 n).eval 1 ≤ (4 : ℝ) ^ n := by
    cases n with
    | zero => simp [Bbar132_zero]
    | succ m =>
      rw [Bbar132_eval_one]
      calc (B132 m).eval 1 ≤ (4 : ℝ) ^ m := B132_eval_one_le_four_pow m
        _ ≤ (4 : ℝ) ^ (m + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) m]
  calc |(Bbar132 n).eval (-u)| ≤ (Bbar132 n).eval 1 * (1 + u) ^ n := h1
    _ ≤ (4 : ℝ) ^ n * (1 + u) ^ n := mul_le_mul_of_nonneg_right hle4 (by positivity)
    _ = (4 * (1 + u)) ^ n := (mul_pow 4 (1 + u) n).symm

/-- Linear part `P_lin(z, s) = 1 - 2sz + s(2s - 1)z^2` of the `[ERZ26]` Thm 2.1 algebraic GF. -/
def Plin (z s : ℂ) : ℂ :=
  1 - 2 * s * z + s * (2 * s - 1) * z ^ 2

/-- Quartic discriminant `Δ(z, s) = 1 - 4z + 6sz^2 - 4s^2 z^3 + s^2 z^4` (`[ERZ26]` Thm 2.1). -/
def Delta (z s : ℂ) : ℂ :=
  1 - 4 * z + 6 * s * z ^ 2 - 4 * s ^ 2 * z ^ 3 + s ^ 2 * z ^ 4

/-- Exact rationalization polynomial identity for the `{132}` quartic discriminant. -/
theorem Delta_sub_Plin_sq (z s : ℂ) :
    Delta z s - (Plin z s) ^ 2 = 4 * (s - 1) * z * (1 - s * z) * (s ^ 2 * z ^ 2 - s * z + 1) := by
  unfold Delta Plin; ring

/-- Complex-cast coefficient helper `B_n(-u; 132) ∈ ℂ`. -/
noncomputable def B132C (u : ℝ) (n : ℕ) : ℂ :=
  Complex.ofReal ((B132 n).eval (-u))

/-- Complex-cast auxiliary coefficient `B̄_n(-u; 132) ∈ ℂ`. -/
noncomputable def Bbar132C (u : ℝ) (n : ℕ) : ℂ :=
  Complex.ofReal ((Bbar132 n).eval (-u))

/-- Complex-cast complementary coefficient `C_n(-u; 132) ∈ ℂ`. -/
noncomputable def Bnot132C (u : ℝ) (n : ℕ) : ℂ :=
  Complex.ofReal ((Bnot132 n).eval (-u))

/-- Convergent generating function `B(-u, z) = ∑_{n=0}^∞ B_n(-u; 132) z^n`. -/
noncomputable def B132GF (u : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, B132C u n * z ^ n

/-- Convergent auxiliary generating function `B̄(-u, z) = ∑_{n=0}^∞ B̄_n(-u; 132) z^n`. -/
noncomputable def Bbar132GF (u : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, Bbar132C u n * z ^ n

theorem B132GF_summable_norm {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : ‖z‖ < (4 * (1 + u))⁻¹) :
    Summable (fun n : ℕ => ‖B132C u n * z ^ n‖) := by
  have h4s : 0 < 4 * (1 + u) := by linarith
  have hlt1 : 4 * (1 + u) * ‖z‖ < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz h4s
    rwa [mul_inv_cancel₀ h4s.ne'] at hmul
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hlt1)
  rw [B132C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_B132_eval_neg_le hu n) (by positivity)

theorem Bbar132GF_summable_norm {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : ‖z‖ < (4 * (1 + u))⁻¹) :
    Summable (fun n : ℕ => ‖Bbar132C u n * z ^ n‖) := by
  have h4s : 0 < 4 * (1 + u) := by linarith
  have hlt1 : 4 * (1 + u) * ‖z‖ < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz h4s
    rwa [mul_inv_cancel₀ h4s.ne'] at hmul
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hlt1)
  rw [Bbar132C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_Bbar132_eval_neg_le hu n) (by positivity)

/-- Exact quadratic algebraic equation satisfied by `B(-u, z)` on `‖z‖ < (4(1+u))⁻¹`
    (`[ERZ26]` Theorem 2.1):
    `u z (1 - s z) B(-u, z)² + P_lin(z, s) B(-u, z) - (s² z² - s z + 1) = 0`, where `s = 1 + u`. -/
theorem B132GF_quadratic {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : ‖z‖ < (4 * (1 + u))⁻¹) :
    let s : ℂ := 1 + (u : ℂ)
    (u : ℂ) * z * (1 - s * z) * (B132GF u z) ^ 2 +
      Plin z s * B132GF u z - (s ^ 2 * z ^ 2 - s * z + 1) = 0 := by
  intro s
  set B := B132GF u z
  set Bb := Bbar132GF u z
  have hB_norm := B132GF_summable_norm hu hz
  have hBb_norm := Bbar132GF_summable_norm hu hz
  have hB_sum : Summable (fun n : ℕ => B132C u n * z ^ n) := hB_norm.of_norm
  have hBb_sum : Summable (fun n : ℕ => Bbar132C u n * z ^ n) := hBb_norm.of_norm
  have hB0 : B132C u 0 = 1 := by simp [B132C, B132_zero]
  have hBb0 : Bbar132C u 0 = 0 := by simp [Bbar132C, Bbar132_zero]
  have hBb1 : Bbar132C u 1 = 1 := by simp [Bbar132C, Bbar132_one]
  have hBn0 : Bnot132C u 0 = 1 := by simp [Bnot132C, Bnot132_zero]
  have hBn1 : Bnot132C u 1 = 0 := by simp [Bnot132C, Bnot132_one]
  have hBn_eq : ∀ n, Bnot132C u n = B132C u n - Bbar132C u n := by
    intro n
    have h := congrArg (Polynomial.eval (-u)) (B132_eq_Bbar_add_Bnot n)
    simp only [Polynomial.eval_add] at h
    unfold Bnot132C B132C Bbar132C
    rw [show (Bnot132 n).eval (-u) = (B132 n).eval (-u) - (Bbar132 n).eval (-u) by linarith,
        Complex.ofReal_sub]
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else B132C u n * z ^ n
  have ha_norm : Summable (fun n => ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hB_norm
    dsimp only [a]; split_ifs
    · simp; positivity
    · exact le_rfl
  have hB_tail : ∑' m : ℕ, B132C u (m + 1) * z ^ (m + 1) = B - 1 := by
    have hsplit := hB_sum.tsum_eq_zero_add
    change _ = (∑' n, B132C u n * z ^ n) - 1
    rw [hsplit, hB0]; ring
  have hBb_tail : ∑' m : ℕ, Bbar132C u (m + 1) * z ^ (m + 1) = Bb := by
    have hsplit := hBb_sum.tsum_eq_zero_add
    change _ = ∑' n, Bbar132C u n * z ^ n
    rw [hsplit, hBb0]; ring
  have ha_sum : ∑' n, a n = B - 1 := by
    rw [ha_norm.of_norm.tsum_eq_zero_add]
    simp only [a, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    exact hB_tail
  have hB1 : Summable (fun m : ℕ => B132C u (m + 1) * z ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hB_sum
  have hBb1_s : Summable (fun m : ℕ => Bbar132C u (m + 1) * z ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hBb_sum
  have heq1 : Bb = z + z * Bb - (u : ℂ) * z * (B - Bb - 1) := by
    have hBb_shift : Bb = z + ∑' m : ℕ, Bbar132C u (m + 2) * z ^ (m + 2) := by
      change ∑' n, Bbar132C u n * z ^ n = _
      rw [hBb_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hBb_sum).tsum_eq_zero_add,
          hBb0, hBb1]; ring
    have hstep1 : ∀ m : ℕ, Bbar132C u (m + 2) * z ^ (m + 2) =
        z * (Bbar132C u (m + 1) * z ^ (m + 1)) -
        (u : ℂ) * z * (B132C u (m + 1) * z ^ (m + 1) - Bbar132C u (m + 1) * z ^ (m + 1)) := by
      intro m
      have hrec := congrArg (Polynomial.eval (-u)) (Bbar132_succ_succ m)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] at hrec
      have hcast : Bbar132C u (m + 2) =
          Bbar132C u (m + 1) - (u : ℂ) * (B132C u (m + 1) - Bbar132C u (m + 1)) := by
        rw [← hBn_eq (m + 1)]
        unfold Bbar132C Bnot132C
        rw [hrec, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]; ring
      rw [hcast]; ring
    conv_lhs => rw [hBb_shift]
    simp_rw [hstep1]
    rw [Summable.tsum_sub (hBb1_s.mul_left z) ((hB1.sub hBb1_s).mul_left ((u : ℂ) * z)),
        tsum_mul_left, tsum_mul_left, Summable.tsum_sub hB1 hBb1_s, hB_tail, hBb_tail]
    ring
  have heq2 : B - Bb = 1 + z * (B - 1) - (u : ℂ) * z * (B - 1) ^ 2 := by
    let c : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1), a k * a (n - k)
    have hcauchy : (B - 1) ^ 2 = ∑' n : ℕ, c n := by
      rw [sq, ← ha_sum]
      exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm ha_norm
    have hc_sum : Summable c := (summable_norm_sum_mul_range_of_summable_norm ha_norm ha_norm).of_norm
    have hdiff_fun : (fun n : ℕ => Bnot132C u n * z ^ n) =
        (fun n : ℕ => B132C u n * z ^ n - Bbar132C u n * z ^ n) := by
      ext n; rw [hBn_eq n]; ring
    have hdiff_sum : Summable (fun n : ℕ => Bnot132C u n * z ^ n) := by
      rw [hdiff_fun]; exact hB_sum.sub hBb_sum
    have hBnot_eq : B - Bb = ∑' n : ℕ, Bnot132C u n * z ^ n := by
      rw [hdiff_fun, Summable.tsum_sub hB_sum hBb_sum]; rfl
    have hBnot_shift : ∑' n : ℕ, Bnot132C u n * z ^ n =
        1 + ∑' m : ℕ, Bnot132C u (m + 2) * z ^ (m + 2) := by
      rw [hdiff_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hdiff_sum).tsum_eq_zero_add,
          hBn0, hBn1]; ring
    have hconv_term : ∀ m : ℕ, c (m + 1) =
        (∑ k ∈ Finset.Ico 1 (m + 1), B132C u k * B132C u (m + 1 - k)) * z ^ (m + 1) := by
      intro m
      dsimp only [c]
      have hsplit : Finset.range (m + 2) = insert 0 (insert (m + 1) (Finset.Ico 1 (m + 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_mul]
      simp only [a, ↓reduceIte, zero_mul, Nat.sub_self, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      have h1 : k ≠ 0 := by omega
      have h2 : m + 1 - k ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      have hpow : z ^ k * z ^ (m + 1 - k) = z ^ (m + 1) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      linear_combination B132C u k * B132C u (m + 1 - k) * hpow
    have hstep2 : ∀ m : ℕ, Bnot132C u (m + 2) * z ^ (m + 2) =
        z * (B132C u (m + 1) * z ^ (m + 1)) - (u : ℂ) * z * c (m + 1) := by
      intro m
      have hrec := congrArg (Polynomial.eval (-u)) (Bnot132_succ_succ m)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, eval_finset_sum] at hrec
      have hcast : Bnot132C u (m + 2) = B132C u (m + 1) -
          (u : ℂ) * ∑ k ∈ Finset.Ico 1 (m + 1), B132C u k * B132C u (m + 1 - k) := by
        unfold Bnot132C B132C
        rw [hrec, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum]
        simp only [Complex.ofReal_mul]; ring
      rw [hcast, hconv_term m]; ring
    have hc1 : Summable (fun m : ℕ => c (m + 1)) := (summable_nat_add_iff 1).mpr hc_sum
    have hc0 : c 0 = 0 := by simp [c, a]
    have hc_tail : ∑' m : ℕ, c (m + 1) = (B - 1) ^ 2 := by
      rw [hcauchy, hc_sum.tsum_eq_zero_add, hc0, zero_add]
    conv_lhs => rw [hBnot_eq, hBnot_shift]
    simp_rw [hstep2]
    rw [Summable.tsum_sub (hB1.mul_left z) (hc1.mul_left ((u : ℂ) * z)),
        tsum_mul_left, tsum_mul_left, hB_tail, hc_tail]
    ring
  unfold Plin
  linear_combination (1 - s * z) * heq2 + heq1

end BigDescents
