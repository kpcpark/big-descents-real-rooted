import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import BigDescents.BigDescentCombinatorics

/-!
# Companion Classes `{213, 231}` & `{123}` (`BigDescentCompanions.lean`)

Direct `Equiv.Perm (Fin n)` proof and exact polynomial resolutions for `RevCompInvarianceStatement`
and Parts (i)–(ii) of `MainTheorem3Statement` from `BigDescentStatement.lean`:
1. `Π = {213, 231}` and its `rc`-image `{132, 312}` (`[ERZ26]` Thm 3.1): direct `prependMin` /
   `prependMax` bijection proving `bigDescentPoly n {pat213, pat231} = B213_231Formula n`,
   exact roots `-tan²(jπ/n)`, `HasSimpleNegativeRoots`, and `StrictInterlaces`.
2. `Π = {123}` (`[ERZ26]` Thm 2.13, `B123Formula`): exact 3-term Favard/Jacobi recurrence
   proving `HasSimpleNegativeRoots` (`n ≥ 0`) and `StrictInterlaces` (`n ≥ 2`).

Parts (iii)–(iv) (all four trivial 2-pattern classes, Erdős–Szekeres, and the excluded
`B_7(t; 123, 132)` counterexample) plus `mainTheorem3_proved` live in
(`BigDescentTrivialB7.lean`).
-/

namespace BigDescents

open Finset Polynomial

/-! ### 1. Direct `Equiv.Perm (Fin n)` Resolution of `Π = {213, 231}` & `{132, 312}` (`[ERZ26]` Thm 3.1) -/

/-- Shorthand `B213 n := bigDescentPoly n {pat213, pat231}`. -/
noncomputable abbrev B213 (n : ℕ) : Polynomial ℝ := bigDescentPoly n {pat213, pat231}

/-- Exact pattern characterization: `π` avoids `{213, 231}` iff no entry lies strictly between two
    entries to its right. -/
theorem avoids_213_231_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsSet {pat213, pat231} π ↔
      ∀ i j k : Fin n, i < j → j < k →
        ¬((π j < π i ∧ π i < π k) ∨ (π k < π i ∧ π i < π j)) := by
  have hpat213 : ∀ a b : Fin 3, pat213 a < pat213 b ↔
      (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by decide
  have hpat231 : ∀ a b : Fin 3, pat231 a < pat231 b ↔
      (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 0 ∧ b = 1) := by decide
  constructor
  · intro hav i j k hij hjk hmid
    let f : Fin 3 → Fin n := ![i, j, k]
    have hf : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, lt_trans hij hjk]
    rcases hmid with ⟨hji, hik⟩ | ⟨hki, hij_v⟩
    · apply hav pat213 (by simp)
      refine ⟨f, hf, fun a b => ?_⟩
      rw [hpat213]
      have hjk_v : π j < π k := lt_trans hji hik
      fin_cases a <;> fin_cases b <;>
        simp [f, hji, hik, hjk_v, lt_asymm hji, lt_asymm hik, lt_asymm hjk_v]
    · apply hav pat231 (by simp)
      refine ⟨f, hf, fun a b => ?_⟩
      rw [hpat231]
      have hkj_v : π k < π j := lt_trans hki hij_v
      fin_cases a <;> fin_cases b <;>
        simp [f, hki, hij_v, hkj_v, lt_asymm hki, lt_asymm hij_v, lt_asymm hkj_v]
  · intro h p hp ⟨f, hf, hord⟩
    have h01 : f 0 < f 1 := hf (by decide : (0 : Fin 3) < 1)
    have h12 : f 1 < f 2 := hf (by decide : (1 : Fin 3) < 2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h (f 0) (f 1) (f 2) h01 h12
        (Or.inl ⟨(hord 1 0).mp (by decide), (hord 0 2).mp (by decide)⟩)
    · exact h (f 0) (f 1) (f 2) h01 h12
        (Or.inr ⟨(hord 2 0).mp (by decide), (hord 0 1).mp (by decide)⟩)

/-- Every `π ∈ 𝔖_{n+1}(213, 231)` starts with either `0` or `Fin.last n`. -/
theorem avoids_213_231_first_extremal {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : AvoidsSet {pat213, pat231} π) :
    π 0 = 0 ∨ π 0 = Fin.last n := by
  by_contra hne
  push Not at hne
  have hpos : 0 < (π 0).val := Nat.pos_of_ne_zero (fun h => hne.1 (Fin.ext h))
  have hlt : (π 0).val < n := by
    have := (π 0).isLt
    have hne' : (π 0).val ≠ n := fun h => hne.2 (Fin.ext h)
    omega
  set j : Fin (n + 1) := π.symm 0
  set k : Fin (n + 1) := π.symm (Fin.last n)
  have hj0 : (0 : Fin (n + 1)) < j := by
    refine Fin.pos_iff_ne_zero.mpr fun h => hne.1 ?_
    simpa [j, h] using Equiv.apply_symm_apply π (0 : Fin (n + 1))
  have hk0 : (0 : Fin (n + 1)) < k := by
    refine Fin.pos_iff_ne_zero.mpr fun h => hne.2 ?_
    simpa [k, h] using Equiv.apply_symm_apply π (Fin.last n)
  have hjk_ne : j ≠ k := by
    intro heq
    have h0 : (0 : Fin (n + 1)) = Fin.last n := by
      have := congrArg π heq; simpa [j, k] using this
    have := congrArg Fin.val h0; simp at this; omega
  have hpj : π j < π 0 := by simp [j, Fin.lt_def, hpos]
  have hpk : π 0 < π k := by simp [k, Fin.lt_def, hlt]
  have hav := (avoids_213_231_iff π).mp hπ
  rcases lt_or_gt_of_ne hjk_ne with hjk | hkj
  · exact hav 0 j k hj0 hjk (Or.inl ⟨hpj, hpk⟩)
  · exact hav 0 k j hk0 hkj (Or.inr ⟨hpj, hpk⟩)

/-- Prepend `0` at index `0` and shift values of `σ : Equiv.Perm (Fin n)` up by `1`. -/
def prependMin213 (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val = 0 then 0 else ⟨(σ ⟨i.val - 1, by omega⟩).val + 1, by have := (σ ⟨i.val - 1, by omega⟩).isLt; omega⟩
  invFun v := if h : v.val = 0 then 0 else ⟨(σ.symm ⟨v.val - 1, by omega⟩).val + 1, by have := (σ.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h : i.val = 0
    · simp [h]
    · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have hs := (σ ⟨i.val - 1, by omega⟩).isLt
      have : (⟨(σ ⟨i.val - 1, by omega⟩).val, hs⟩ : Fin n) = σ ⟨i.val - 1, by omega⟩ := by ext; rfl
      rw [this, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv v := by
    ext; dsimp only
    by_cases h : v.val = 0
    · simp [h]
    · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have hs := (σ.symm ⟨v.val - 1, by omega⟩).isLt
      have : (⟨(σ.symm ⟨v.val - 1, by omega⟩).val, hs⟩ : Fin n) = σ.symm ⟨v.val - 1, by omega⟩ := by ext; rfl
      rw [this, Equiv.apply_symm_apply]; dsimp only; omega

/-- Prepend `Fin.last n` at index `0` and place `σ : Equiv.Perm (Fin n)` at indices `1..n`. -/
def prependMax213 (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val = 0 then Fin.last n else ⟨(σ ⟨i.val - 1, by omega⟩).val, by have := (σ ⟨i.val - 1, by omega⟩).isLt; omega⟩
  invFun v := if h : v.val = n then 0 else ⟨(σ.symm ⟨v.val, by omega⟩).val + 1, by have := (σ.symm ⟨v.val, by omega⟩).isLt; omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h : i.val = 0
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hs := (σ ⟨i.val - 1, by omega⟩).isLt
      have hne : (σ ⟨i.val - 1, by omega⟩).val ≠ n := by omega
      simp only [hne, ↓reduceDIte]
      have : (⟨(σ ⟨i.val - 1, by omega⟩).val, hs⟩ : Fin n) = σ ⟨i.val - 1, by omega⟩ := by ext; rfl
      rw [this, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv v := by
    ext; dsimp only
    by_cases h : v.val = n
    · simp [h]
    · simp only [h, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have hs := (σ.symm ⟨v.val, by omega⟩).isLt
      have : (⟨(σ.symm ⟨v.val, by omega⟩).val, hs⟩ : Fin n) = σ.symm ⟨v.val, by omega⟩ := by ext; rfl
      rw [this, Equiv.apply_symm_apply]

/-- Membership characterization for `avoidingPerms` avoiding classical `DecidablePred` friction. -/
theorem mem_avoidingPerms {m n : ℕ} {pats : Finset (Equiv.Perm (Fin m))} {π : Equiv.Perm (Fin n)} :
    π ∈ avoidingPerms n pats ↔ AvoidsSet pats π := by
  unfold avoidingPerms; simp

theorem prependMin213_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    prependMin213 n σ 0 = 0 := by
  ext; simp [prependMin213]

theorem prependMin213_apply_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin (n + 1)} (hi : i.val ≠ 0) :
    (prependMin213 n σ i).val = (σ ⟨i.val - 1, by omega⟩).val + 1 := by
  have hne : i ≠ 0 := fun h => hi (by simp [h])
  simp [prependMin213, hne]

theorem prependMax213_apply_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    prependMax213 n σ 0 = Fin.last n := by
  ext; simp [prependMax213]

theorem prependMax213_apply_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : Fin (n + 1)} (hi : i.val ≠ 0) :
    (prependMax213 n σ i).val = (σ ⟨i.val - 1, by omega⟩).val := by
  have hne : i ≠ 0 := fun h => hi (by simp [h])
  simp [prependMax213, hne]

theorem prependMin213_avoids {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    AvoidsSet {pat213, pat231} (prependMin213 n σ) ↔ AvoidsSet {pat213, pat231} σ := by
  rw [avoids_213_231_iff, avoids_213_231_iff]
  constructor
  · intro h i j k hij hjk hmid
    apply h ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    simp only [Fin.lt_def, prependMin213_apply_ne _ (show (⟨i.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp),
      prependMin213_apply_ne _ (show (⟨j.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp),
      prependMin213_apply_ne _ (show (⟨k.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp)]
    have heqi : (⟨(⟨i.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = i := by ext; simp
    have heqj : (⟨(⟨j.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = j := by ext; simp
    have heqk : (⟨(⟨k.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = k := by ext; simp
    rw [heqi, heqj, heqk]
    rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Nat.add_lt_add_right h1 1, Nat.add_lt_add_right h2 1⟩
    · exact Or.inr ⟨Nat.add_lt_add_right h1 1, Nat.add_lt_add_right h2 1⟩
  · intro h i j k hij hjk hmid
    have hj : j.val ≠ 0 := by omega
    have hk : k.val ≠ 0 := by omega
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      rw [hi0] at hmid
      simp only [Fin.lt_def, prependMin213_apply_zero, Fin.val_zero] at hmid
      omega
    · simp only [Fin.lt_def, prependMin213_apply_ne _ hi, prependMin213_apply_ne _ hj,
        prependMin213_apply_ne _ hk] at hmid
      apply h ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩
      · exact Or.inr ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega⟩

theorem prependMax213_avoids {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    AvoidsSet {pat213, pat231} (prependMax213 n σ) ↔ AvoidsSet {pat213, pat231} σ := by
  rw [avoids_213_231_iff, avoids_213_231_iff]
  constructor
  · intro h i j k hij hjk hmid
    apply h ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    simp only [Fin.lt_def, prependMax213_apply_ne _ (show (⟨i.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp),
      prependMax213_apply_ne _ (show (⟨j.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp),
      prependMax213_apply_ne _ (show (⟨k.val + 1, by omega⟩ : Fin (n + 1)).val ≠ 0 by simp)]
    have heqi : (⟨(⟨i.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = i := by ext; simp
    have heqj : (⟨(⟨j.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = j := by ext; simp
    have heqk : (⟨(⟨k.val + 1, by omega⟩ : Fin (n + 1)).val - 1, by simp⟩ : Fin n) = k := by ext; simp
    rw [heqi, heqj, heqk]
    exact hmid
  · intro h i j k hij hjk hmid
    have hj : j.val ≠ 0 := by omega
    have hk : k.val ≠ 0 := by omega
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      rw [hi0] at hmid
      simp only [Fin.lt_def, prependMax213_apply_zero, Fin.val_last,
        prependMax213_apply_ne _ hj, prependMax213_apply_ne _ hk] at hmid
      have h1 := (σ ⟨j.val - 1, by omega⟩).isLt
      have h2 := (σ ⟨k.val - 1, by omega⟩).isLt
      omega
    · simp only [Fin.lt_def, prependMax213_apply_ne _ hi, prependMax213_apply_ne _ hj,
        prependMax213_apply_ne _ hk] at hmid
      exact h ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) hmid

theorem prependMin213_bdes : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)),
    bdes (prependMin213 n σ) = bdes σ
  | 0, σ => by
      simp only [bdes, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; exact Fin.elim0 k
  | m + 1, σ => by
      dsimp only [bdes]
      refine Finset.card_bij (fun k hk => ⟨k.val - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_contra hge
        have hk0 : k.val = 0 := by omega
        have h1 : k.castSucc = 0 := Fin.ext (by simp [hk0])
        rw [h1, prependMin213_apply_zero] at hk
        simp at hk⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hk0 : k.val ≠ 0 := by
          intro h0
          have h1 : k.castSucc = 0 := Fin.ext (by simp [h0])
          rw [h1, prependMin213_apply_zero] at hk; simp at hk
        have hc : k.castSucc.val ≠ 0 := by simp [hk0]
        have hs : k.succ.val ≠ 0 := by simp
        rw [prependMin213_apply_ne _ hs, prependMin213_apply_ne _ hc] at hk
        have hsucc : (⟨k.val - 1, by omega⟩ : Fin m).succ = ⟨k.succ.val - 1, by simp; omega⟩ := by ext; simp; omega
        have hcast : (⟨k.val - 1, by omega⟩ : Fin m).castSucc = ⟨k.castSucc.val - 1, by simp⟩ := by ext; simp
        rw [hsucc, hcast]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha0 : a.val ≠ 0 := by
          intro h0; have h1 : a.castSucc = 0 := Fin.ext (by simp [h0])
          rw [h1, prependMin213_apply_zero] at ha; simp at ha
        have hb0 : b.val ≠ 0 := by
          intro h0; have h1 : b.castSucc = 0 := Fin.ext (by simp [h0])
          rw [h1, prependMin213_apply_zero] at hb; simp at hb
        have hval := congrArg Fin.val hab; dsimp only at hval
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.succ, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hc : j.succ.castSucc.val ≠ 0 := by simp
        have hs : j.succ.succ.val ≠ 0 := by simp
        rw [prependMin213_apply_ne _ hs, prependMin213_apply_ne _ hc]
        have heq1 : (⟨j.succ.succ.val - 1, by simp⟩ : Fin (m + 1)) = j.succ := by ext; simp
        have heq2 : (⟨j.succ.castSucc.val - 1, by simp⟩ : Fin (m + 1)) = j.castSucc := by ext; simp
        rw [heq1, heq2]; omega

theorem prependMax213_bdes {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    bdes (prependMax213 (m + 1) σ) = bdes σ + if (σ 0).val + 1 < m + 1 then 1 else 0 := by
  dsimp only [bdes]
  have hsplit : (Finset.univ.filter fun k : Fin (m + 1) =>
        (prependMax213 (m + 1) σ k.succ).val + 1 < (prependMax213 (m + 1) σ k.castSucc).val) =
      (Finset.univ.filter fun k : Fin (m + 1) =>
        k.val ≠ 0 ∧ (prependMax213 (m + 1) σ k.succ).val + 1 < (prependMax213 (m + 1) σ k.castSucc).val) ∪
      (Finset.univ.filter fun k : Fin (m + 1) =>
        k.val = 0 ∧ (prependMax213 (m + 1) σ k.succ).val + 1 < (prependMax213 (m + 1) σ k.castSucc).val) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    · refine Finset.card_bij (fun k hk => ⟨k.val - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hc : k.castSucc.val ≠ 0 := by simp [hk.1]
        have hs : k.succ.val ≠ 0 := by simp
        have hlt := hk.2
        rw [prependMax213_apply_ne _ hs, prependMax213_apply_ne _ hc] at hlt
        have hsucc : (⟨k.val - 1, by omega⟩ : Fin m).succ = ⟨k.succ.val - 1, by simp; omega⟩ := by ext; simp; omega
        have hcast : (⟨k.val - 1, by omega⟩ : Fin m).castSucc = ⟨k.castSucc.val - 1, by simp⟩ := by ext; simp
        rw [hsucc, hcast]; exact hlt
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hval := congrArg Fin.val hab; dsimp only at hval
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨j.succ, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp, ?_⟩
        have hc : j.succ.castSucc.val ≠ 0 := by simp
        have hs : j.succ.succ.val ≠ 0 := by simp
        rw [prependMax213_apply_ne _ hs, prependMax213_apply_ne _ hc]
        have heq1 : (⟨j.succ.succ.val - 1, by simp⟩ : Fin (m + 1)) = j.succ := by ext; simp
        have heq2 : (⟨j.succ.castSucc.val - 1, by simp⟩ : Fin (m + 1)) = j.castSucc := by ext; simp
        rw [heq1, heq2]; exact hj
    · split_ifs with hlt
      · have hsing : (Finset.univ.filter fun k : Fin (m + 1) =>
            k.val = 0 ∧ (prependMax213 (m + 1) σ k.succ).val + 1 < (prependMax213 (m + 1) σ k.castSucc).val) =
            {0} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
          constructor
          · exact fun h => h.1
          · intro hk0; refine ⟨hk0, ?_⟩
            have hc : k.castSucc = 0 := Fin.ext (by simp [hk0])
            have hs : k.succ.val ≠ 0 := by simp
            rw [hc, prependMax213_apply_zero, prependMax213_apply_ne _ hs, Fin.val_last]
            have h0 : (⟨k.succ.val - 1, by simp; omega⟩ : Fin (m + 1)) = 0 := by ext; simp [hk0]
            rw [h0]; exact hlt
        rw [hsing, Finset.card_singleton]
      · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨hk0, hlt'⟩
        have hc : k.castSucc = 0 := Fin.ext (by simp [hk0])
        have hs : k.succ.val ≠ 0 := by simp
        rw [hc, prependMax213_apply_zero, prependMax213_apply_ne _ hs, Fin.val_last] at hlt'
        have h0 : (⟨k.succ.val - 1, by simp; omega⟩ : Fin (m + 1)) = 0 := by ext; simp [hk0]
        rw [h0] at hlt'
        exact hlt hlt'
  · rw [Finset.disjoint_filter]
    intro k _ h1 h2; exact h1.1 h2.1

/-- Every `π ∈ 𝔖_{n+1}(213, 231)` uniquely decomposes as `prependMin213` or `prependMax213`. -/
theorem decomp_213_231 {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : AvoidsSet {pat213, pat231} π) :
    (∃ σ : Equiv.Perm (Fin n), AvoidsSet {pat213, pat231} σ ∧ π = prependMin213 n σ) ∨
    (∃ σ : Equiv.Perm (Fin n), AvoidsSet {pat213, pat231} σ ∧ π = prependMax213 n σ) := by
  rcases avoids_213_231_first_extremal hπ with h0 | hlast
  · left
    let σ : Equiv.Perm (Fin n) := {
      toFun := fun i => ⟨(π ⟨i.val + 1, by omega⟩).val - 1, by
        have hlt := (π ⟨i.val + 1, by omega⟩).isLt
        have hne : π ⟨i.val + 1, by omega⟩ ≠ 0 := by
          rw [← h0]; intro heq; have := π.injective heq; simp [Fin.ext_iff] at this
        have hpos : 0 < (π ⟨i.val + 1, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        omega⟩
      invFun := fun v => ⟨(π.symm ⟨v.val + 1, by omega⟩).val - 1, by
        have hlt := (π.symm ⟨v.val + 1, by omega⟩).isLt
        have hne : π.symm ⟨v.val + 1, by omega⟩ ≠ 0 := by
          intro heq; have := congrArg π heq; rw [Equiv.apply_symm_apply, h0] at this
          simp [Fin.ext_iff] at this
        have hpos : 0 < (π.symm ⟨v.val + 1, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        omega⟩
      left_inv := fun i => by
        ext; dsimp only
        have hne : π ⟨i.val + 1, by omega⟩ ≠ 0 := by
          rw [← h0]; intro heq; have := π.injective heq; simp [Fin.ext_iff] at this
        have hpos : 0 < (π ⟨i.val + 1, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have heq : (⟨(π ⟨i.val + 1, by omega⟩).val - 1 + 1, by have := (π ⟨i.val + 1, by omega⟩).isLt; omega⟩ : Fin (n + 1)) =
            π ⟨i.val + 1, by omega⟩ := by ext; dsimp only; omega
        rw [heq, Equiv.symm_apply_apply]; simp
      right_inv := fun v => by
        ext; dsimp only
        have hne : π.symm ⟨v.val + 1, by omega⟩ ≠ 0 := by
          intro heq; have := congrArg π heq; rw [Equiv.apply_symm_apply, h0] at this
          simp [Fin.ext_iff] at this
        have hpos : 0 < (π.symm ⟨v.val + 1, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have heq : (⟨(π.symm ⟨v.val + 1, by omega⟩).val - 1 + 1, by have := (π.symm ⟨v.val + 1, by omega⟩).isLt; omega⟩ : Fin (n + 1)) =
            π.symm ⟨v.val + 1, by omega⟩ := by ext; dsimp only; omega
        rw [heq, Equiv.apply_symm_apply]; simp }
    have heq : π = prependMin213 n σ := by
      ext i; dsimp only [prependMin213, Equiv.coe_fn_mk]
      by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi; rw [this, h0]; simp
      · simp only [hi, ↓reduceDIte, σ, Equiv.coe_fn_mk]
        have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := by ext; dsimp only; omega
        rw [hi']
        have hne : π i ≠ 0 := by rw [← h0]; intro h; exact hi (congrArg Fin.val (π.injective h))
        have hpos : 0 < (π i).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        omega
    exact ⟨σ, prependMin213_avoids.mp (heq ▸ hπ), heq⟩
  · right
    let σ : Equiv.Perm (Fin n) := {
      toFun := fun i => ⟨(π ⟨i.val + 1, by omega⟩).val, by
        have hlt := (π ⟨i.val + 1, by omega⟩).isLt
        have hne : π ⟨i.val + 1, by omega⟩ ≠ Fin.last n := by
          rw [← hlast]; intro heq; have := π.injective heq; simp [Fin.ext_iff] at this
        have hne' : (π ⟨i.val + 1, by omega⟩).val ≠ n := fun h => hne (Fin.ext h)
        omega⟩
      invFun := fun v => ⟨(π.symm ⟨v.val, by omega⟩).val - 1, by
        have hlt := (π.symm ⟨v.val, by omega⟩).isLt
        have hne : π.symm ⟨v.val, by omega⟩ ≠ 0 := by
          intro heq; have := congrArg π heq; rw [Equiv.apply_symm_apply, hlast] at this
          simp [Fin.ext_iff] at this; omega
        have hpos : 0 < (π.symm ⟨v.val, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        omega⟩
      left_inv := fun i => by
        ext; dsimp only
        have heq : (⟨(π ⟨i.val + 1, by omega⟩).val, by have := (π ⟨i.val + 1, by omega⟩).isLt; omega⟩ : Fin (n + 1)) =
            π ⟨i.val + 1, by omega⟩ := by ext; rfl
        rw [heq, Equiv.symm_apply_apply]; simp
      right_inv := fun v => by
        ext; dsimp only
        have hne : π.symm ⟨v.val, by omega⟩ ≠ 0 := by
          intro heq; have := congrArg π heq; rw [Equiv.apply_symm_apply, hlast] at this
          simp [Fin.ext_iff] at this; omega
        have hpos : 0 < (π.symm ⟨v.val, by omega⟩).val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        have heq : (⟨(π.symm ⟨v.val, by omega⟩).val - 1 + 1, by have := (π.symm ⟨v.val, by omega⟩).isLt; omega⟩ : Fin (n + 1)) =
            π.symm ⟨v.val, by omega⟩ := by ext; dsimp only; omega
        rw [heq, Equiv.apply_symm_apply] }
    have heq : π = prependMax213 n σ := by
      ext i; dsimp only [prependMax213, Equiv.coe_fn_mk]
      by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi; rw [this, hlast]; simp
      · simp only [hi, ↓reduceDIte, σ, Equiv.coe_fn_mk]
        have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := by ext; dsimp only; omega
        rw [hi']
    exact ⟨σ, prependMax213_avoids.mp (heq ▸ hπ), heq⟩

/-- Even binomial polynomial `E_n(t) = ∑_{k=0}^{⌊n/2⌋} C(n, 2k) t^k`. -/
noncomputable def evenBinomPoly (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    Polynomial.C ((Nat.choose n (2 * k) : ℕ) : ℝ) * Polynomial.X ^ k

/-- Odd binomial polynomial `O_n(t) = ∑_{k=0}^{⌊(n-1)/2⌋} C(n, 2k+1) t^k` (`0` for `n = 0`). -/
noncomputable def oddBinomPoly (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range ((n + 1) / 2),
    Polynomial.C ((Nat.choose n (2 * k + 1) : ℕ) : ℝ) * Polynomial.X ^ k

theorem oddBinomPoly_eq_B213Formula {n : ℕ} (hn : 1 ≤ n) :
    oddBinomPoly n = B213_231Formula n := by
  unfold oddBinomPoly B213_231Formula
  simp [show n ≠ 0 by omega]

theorem evenBinomPoly_coeff (n k : ℕ) :
    (evenBinomPoly n).coeff k = ((Nat.choose n (2 * k) : ℕ) : ℝ) := by
  unfold evenBinomPoly
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · simp only [Finset.mem_range] at hk
    have hgt : n < 2 * k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp

theorem oddBinomPoly_coeff (n k : ℕ) :
    (oddBinomPoly n).coeff k = ((Nat.choose n (2 * k + 1) : ℕ) : ℝ) := by
  unfold oddBinomPoly
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · simp only [Finset.mem_range] at hk
    have hgt : n < 2 * k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp

theorem evenBinomPoly_succ (n : ℕ) :
    evenBinomPoly (n + 1) = evenBinomPoly n + Polynomial.X * oddBinomPoly n := by
  ext k
  rw [evenBinomPoly_coeff, Polynomial.coeff_add, evenBinomPoly_coeff]
  cases k with
  | zero => simp
  | succ k' =>
    rw [Polynomial.coeff_X_mul, oddBinomPoly_coeff,
      show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add, add_comm]

theorem oddBinomPoly_succ (n : ℕ) :
    oddBinomPoly (n + 1) = evenBinomPoly n + oddBinomPoly n := by
  ext k
  rw [oddBinomPoly_coeff, Polynomial.coeff_add, evenBinomPoly_coeff, oddBinomPoly_coeff,
    Nat.choose_succ_succ, Nat.cast_add]

/-- Distribution of `bdes` over `𝔖_n(213, 231)` starting with `0` (`n ≥ 1`). -/
noncomputable def B213Min (n : ℕ) : Polynomial ℝ :=
  match n with
  | 0 => 0
  | m + 1 => ∑ π ∈ (avoidingPerms (m + 1) {pat213, pat231}).filter (fun π => π 0 = 0),
      Polynomial.X ^ (bdes π)

/-- Distribution of `bdes` over `𝔖_n(213, 231)` starting with `Fin.last (n - 1)` (`n ≥ 1`). -/
noncomputable def B213Max (n : ℕ) : Polynomial ℝ :=
  match n with
  | 0 => 0
  | m + 1 => ∑ π ∈ (avoidingPerms (m + 1) {pat213, pat231}).filter (fun π => π 0 = Fin.last m),
      Polynomial.X ^ (bdes π)

theorem B213_eq_Min_add_Max {m : ℕ} (hm : 1 ≤ m) :
    B213 (m + 1) = B213Min (m + 1) + B213Max (m + 1) := by
  dsimp only [B213, B213Min, B213Max, bigDescentPoly]
  have hpart : avoidingPerms (m + 1) {pat213, pat231} =
      (avoidingPerms (m + 1) {pat213, pat231}).filter (fun π => π 0 = 0) ∪
      (avoidingPerms (m + 1) {pat213, pat231}).filter (fun π => π 0 = Fin.last m) := by
    ext π
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hπ
      have hav : AvoidsSet {pat213, pat231} π := mem_avoidingPerms.mp hπ
      rcases avoids_213_231_first_extremal hav with h0 | hlast
      · exact Or.inl ⟨hπ, h0⟩
      · exact Or.inr ⟨hπ, hlast⟩
    · rintro (⟨hπ, _⟩ | ⟨hπ, _⟩) <;> exact hπ
  have hdisj : Disjoint
      ((avoidingPerms (m + 1) {pat213, pat231}).filter (fun π => π 0 = 0))
      ((avoidingPerms (m + 1) {pat213, pat231}).filter (fun π => π 0 = Fin.last m)) := by
    rw [Finset.disjoint_filter]
    intro π _ h1 h2
    have h0 : (0 : Fin (m + 1)) = Fin.last m := h1.symm.trans h2
    have := congrArg Fin.val h0; simp at this; omega
  conv_lhs => rw [hpart]
  exact Finset.sum_union hdisj

theorem B213Min_succ {m : ℕ} :
    B213Min (m + 2) = B213 (m + 1) := by
  dsimp only [B213Min, B213, bigDescentPoly]
  symm
  refine Finset.sum_bij (fun σ _ => prependMin213 (m + 1) σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨prependMin213_avoids.mpr hσ, prependMin213_apply_zero σ⟩
  · intro a _ b _ hab
    ext i
    have h := congrArg (fun p : Equiv.Perm (Fin (m + 2)) => (p ⟨i.val + 1, by omega⟩).val) hab
    rw [prependMin213_apply_ne _ (by simp), prependMin213_apply_ne _ (by simp)] at h
    have hi : (⟨(⟨i.val + 1, by omega⟩ : Fin (m + 2)).val - 1, by simp; omega⟩ : Fin (m + 1)) = i := by ext; simp
    rw [hi] at h; omega
  · intro π hπ
    simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rcases decomp_213_231 π hπ.1 with ⟨σ, hσ, rfl⟩ | ⟨σ, _, rfl⟩
    · exact ⟨σ, by simp [avoidingPerms, hσ], rfl⟩
    · exfalso; have h := congrArg Fin.val hπ.2; rw [prependMax213_apply_zero] at h; simp at h
  · intro σ _; rw [prependMin213_bdes]

theorem B213Max_succ {m : ℕ} (hm : 1 ≤ m) :
    B213Max (m + 2) = B213Max (m + 1) + Polynomial.X * B213Min (m + 1) := by
  dsimp only [B213Max, B213Min]
  have hbij : ∑ π ∈ (avoidingPerms (m + 2) {pat213, pat231}).filter (fun π => π 0 = Fin.last (m + 1)),
        (Polynomial.X : Polynomial ℝ) ^ (bdes π) =
      ∑ σ ∈ avoidingPerms (m + 1) {pat213, pat231},
        (Polynomial.X : Polynomial ℝ) ^ (bdes (prependMax213 (m + 1) σ)) := by
    symm
    refine Finset.sum_bij (fun σ _ => prependMax213 (m + 1) σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨prependMax213_avoids.mpr hσ, prependMax213_apply_zero σ⟩
    · intro a _ b _ hab
      ext i
      have h := congrArg (fun p : Equiv.Perm (Fin (m + 2)) => (p ⟨i.val + 1, by omega⟩).val) hab
      rw [prependMax213_apply_ne _ (by simp), prependMax213_apply_ne _ (by simp)] at h
      have hi : (⟨(⟨i.val + 1, by omega⟩ : Fin (m + 2)).val - 1, by simp; omega⟩ : Fin (m + 1)) = i := by ext; simp
      rw [hi] at h; exact h
    · intro π hπ
      simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      rcases decomp_213_231 π hπ.1 with ⟨σ, _, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exfalso; have h := congrArg Fin.val hπ.2; rw [prependMin213_apply_zero] at h; simp at h
      · exact ⟨σ, by simp [avoidingPerms, hσ], rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hpart : avoidingPerms (m + 1) {pat213, pat231} =
      (avoidingPerms (m + 1) {pat213, pat231}).filter (fun σ => σ 0 = Fin.last m) ∪
      (avoidingPerms (m + 1) {pat213, pat231}).filter (fun σ => σ 0 = 0) := by
    ext σ; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hσ
      have hav : AvoidsSet {pat213, pat231} σ := mem_avoidingPerms.mp hσ
      rcases avoids_213_231_first_extremal hav with h0 | hlast
      · exact Or.inr ⟨hσ, h0⟩
      · exact Or.inl ⟨hσ, hlast⟩
    · rintro (⟨hσ, _⟩ | ⟨hσ, _⟩) <;> exact hσ
  have hdisj : Disjoint
      ((avoidingPerms (m + 1) {pat213, pat231}).filter (fun σ => σ 0 = Fin.last m))
      ((avoidingPerms (m + 1) {pat213, pat231}).filter (fun σ => σ 0 = 0)) := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    have h0 : Fin.last m = (0 : Fin (m + 1)) := h1.symm.trans h2
    have := congrArg Fin.val h0; simp at this; omega
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have hlast : σ 0 = Fin.last m := (Finset.mem_filter.mp hσ).2
    rw [prependMax213_bdes, hlast]; simp
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
    rw [prependMax213_bdes, h0]
    simp only [Fin.val_zero, zero_add, show 1 < m + 1 by omega, ↓reduceIte, pow_succ']

theorem B213_Min_Max_eq (m : ℕ) :
    B213Min (m + 2) = oddBinomPoly (m + 1) ∧ B213Max (m + 2) = evenBinomPoly (m + 1) := by
  induction m with
  | zero =>
    have h2min : (avoidingPerms 2 {pat213, pat231}).filter (fun π => π 0 = 0) = {1} := by
      ext π
      simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h0⟩; ext i; fin_cases i
        · exact congrArg Fin.val h0
        · have h1 := (π 1).isLt
          have hne : π 1 ≠ π 0 := fun h => by have := π.injective h; simp at this
          rw [h0] at hne; have hne' : (π 1).val ≠ 0 := fun h => hne (Fin.ext h); simp; omega
      · rintro rfl; refine ⟨?_, rfl⟩
        rw [avoids_213_231_iff]; intro i j k hij hjk; omega
    have h2max : (avoidingPerms 2 {pat213, pat231}).filter (fun π => π 0 = Fin.last 1) = {Equiv.swap 0 1} := by
      ext π
      simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h0⟩; ext i; fin_cases i
        · simpa using congrArg Fin.val h0
        · have h1 := (π 1).isLt
          have hne : π 1 ≠ π 0 := fun h => by have := π.injective h; simp at this
          rw [h0] at hne; have hne' : (π 1).val ≠ 1 := fun h => hne (Fin.ext h); simp; omega
      · rintro rfl; refine ⟨?_, by decide⟩
        rw [avoids_213_231_iff]; intro i j k hij hjk; omega
    constructor
    · dsimp only [B213Min, oddBinomPoly]; rw [h2min, Finset.sum_singleton]
      have hb : bdes (1 : Equiv.Perm (Fin 2)) = 0 := by decide
      rw [hb]; simp
    · dsimp only [B213Max, evenBinomPoly]; rw [h2max, Finset.sum_singleton]
      have hb : bdes (Equiv.swap (0 : Fin 2) 1) = 0 := by decide
      rw [hb]; simp
  | succ k ih =>
    constructor
    · rw [B213Min_succ, B213_eq_Min_add_Max (by omega), ih.1, ih.2, add_comm, ← oddBinomPoly_succ]
    · rw [B213Max_succ (by omega), ih.1, ih.2, ← evenBinomPoly_succ]

/-- **Direct `Equiv.Perm (Fin n)` proof of `[ERZ26]` Theorem 3.1:**
    `B_n(t; 213, 231) = B213_231Formula n` for ALL `n : ℕ`. -/
theorem B213_eq_formula (n : ℕ) : bigDescentPoly n {pat213, pat231} = B213_231Formula n := by
  match n with
  | 0 =>
    unfold bigDescentPoly B213_231Formula
    have h : avoidingPerms 0 {pat213, pat231} = {1} := by
      ext π; simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; rw [avoids_213_231_iff]; intro i; exact Fin.elim0 i
    rw [h, Finset.sum_singleton]; simp [bdes]
  | 1 =>
    unfold bigDescentPoly B213_231Formula
    have h : avoidingPerms 1 {pat213, pat231} = {1} := by
      ext π; simp only [avoidingPerms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; fin_cases i; simp
      · rintro rfl; rw [avoids_213_231_iff]; intro i j k hij; omega
    rw [h, Finset.sum_singleton]; simp [bdes]
  | m + 2 =>
    change B213 (m + 2) = B213_231Formula (m + 2)
    rw [B213_eq_Min_add_Max (by omega), (B213_Min_Max_eq m).1, (B213_Min_Max_eq m).2,
      add_comm, ← oddBinomPoly_succ, oddBinomPoly_eq_B213Formula (by omega)]

/-- Complex identity: `(1 + i u)^n = E_n(-u^2) + i u O_n(-u^2)` for all `n : ℕ` and `u : ℝ`. -/
theorem one_add_I_mul_pow_re_im (n : ℕ) (u : ℝ) :
    ((1 + Complex.I * (u : ℂ)) ^ n).re = (evenBinomPoly n).eval (-u ^ 2) ∧
    ((1 + Complex.I * (u : ℂ)) ^ n).im = u * (oddBinomPoly n).eval (-u ^ 2) := by
  induction n with
  | zero => simp [evenBinomPoly, oddBinomPoly]
  | succ m ih =>
    rw [pow_succ, evenBinomPoly_succ, oddBinomPoly_succ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      ih.1, ih.2]
    constructor <;> ring

/-- Exact trigonometric evaluation: `tan θ * B213_231Formula n (-tan² θ) = sin(n θ) / cos^n θ`. -/
theorem B213Formula_eval_neg_tan_sq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    Real.tan θ * (B213_231Formula n).eval (-(Real.tan θ) ^ 2) =
      Real.sin ((n : ℝ) * θ) / (Real.cos θ) ^ n := by
  rw [← oddBinomPoly_eq_B213Formula hn, ← (one_add_I_mul_pow_re_im n (Real.tan θ)).2]
  have hcosC : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have h1 : (1 : ℂ) + Complex.I * (Real.tan θ : ℂ) =
      ((Real.cos θ : ℂ))⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Real.tan_eq_sin_div_cos, Complex.ofReal_div,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    field_simp [hcosC]
  rw [h1, mul_pow, ← Complex.exp_nat_mul]
  have hexp : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
  rw [div_eq_inv_mul, inv_pow]

theorem B213Formula_natDegree_and_lc {n : ℕ} (hn : 1 ≤ n) :
    (B213_231Formula n).natDegree = (n - 1) / 2 ∧ 0 < (B213_231Formula n).leadingCoeff := by
  rw [← oddBinomPoly_eq_B213Formula hn]
  set d := (n - 1) / 2
  have htop : 0 < (oddBinomPoly n).coeff d := by
    rw [oddBinomPoly_coeff]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hle : (oddBinomPoly n).natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [oddBinomPoly_coeff, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hge : d ≤ (oddBinomPoly n).natDegree := Polynomial.le_natDegree_of_ne_zero (ne_of_gt htop)
  have hdeg : (oddBinomPoly n).natDegree = d := by omega
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg]; exact htop⟩

theorem tan_strictMono_Ioo_zero_pi_div_two {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < Real.pi / 2) :
    Real.tan a < Real.tan b := by
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩
  have hsin : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsub : Real.tan b - Real.tan a = Real.sin (b - a) / (Real.cos a * Real.cos b) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp [hca.ne', hcb.ne']
  have hpos : 0 < Real.tan b - Real.tan a := by rw [hsub]; exact div_pos hsin (mul_pos hca hcb)
  linarith

theorem neg_tan_sq_lt_of_cross {a b c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (hab : 2 * a < b)
    (hcd : 2 * c < d) (hcross : a * d < c * b) :
    -(Real.tan ((c : ℝ) * Real.pi / (d : ℝ))) ^ 2 < -(Real.tan ((a : ℝ) * Real.pi / (b : ℝ))) ^ 2 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ1 : 0 < (a : ℝ) * Real.pi / (b : ℝ) :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hbR
  have hθ2 : (c : ℝ) * Real.pi / (d : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hdR (by norm_num : (0 : ℝ) < 2)]
    have hcast : (2 : ℝ) * (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
    nlinarith only [hcast, Real.pi_pos]
  have hθlt : (a : ℝ) * Real.pi / (b : ℝ) < (c : ℝ) * Real.pi / (d : ℝ) := by
    rw [div_lt_div_iff₀ hbR hdR]
    have hcast : (a : ℝ) * (d : ℝ) < (c : ℝ) * (b : ℝ) := by exact_mod_cast hcross
    nlinarith only [hcast, Real.pi_pos]
  have ht1 : 0 < Real.tan ((a : ℝ) * Real.pi / (b : ℝ)) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ1 (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have htan := tan_strictMono_Ioo_zero_pi_div_two hθ1 hθlt hθ2
  nlinarith

theorem B213_exact_roots {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjd : j ≤ (n - 1) / 2) :
    (B213_231Formula n).eval (-(Real.tan ((j : ℝ) * Real.pi / (n : ℝ))) ^ 2) = 0 := by
  set θ : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2j : (2 * (j : ℝ)) < (n : ℝ) := by
    have : 2 * j < n := by omega
    exact_mod_cast this
  have hθ0 : 0 < θ := div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hnR
  have hθhi : θ < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [h2j, Real.pi_pos]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθhi⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have htan : 0 < Real.tan θ := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin hcos
  have hev := B213Formula_eval_neg_tan_sq hn hcos.ne'
  have hmul : (n : ℝ) * θ = (j : ℝ) * Real.pi := by dsimp only [θ]; field_simp [hnR.ne']
  rw [hmul, Real.sin_nat_mul_pi, zero_div] at hev
  exact (mul_eq_zero.mp hev).resolve_left htan.ne'

/-- Explicit strictly increasing negative roots of `B213_231Formula n` (`n ≥ 1`). -/
noncomputable def rootsB213 (n : ℕ) (i : Fin (B213_231Formula n).natDegree) : ℝ :=
  -(Real.tan ((((n - 1) / 2 - i.val : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2

theorem rootsB213_strictMono {n : ℕ} (hn : 1 ≤ n) : StrictMono (rootsB213 n) := by
  have hdeg := (B213Formula_natDegree_and_lc hn).1
  intro a b hab
  unfold rootsB213
  have ha : a.val < (n - 1) / 2 := lt_of_lt_of_eq a.isLt hdeg
  have hb : b.val < (n - 1) / 2 := lt_of_lt_of_eq b.isLt hdeg
  have hlt : (n - 1) / 2 - b.val < (n - 1) / 2 - a.val := by omega
  exact neg_tan_sq_lt_of_cross (by omega) (by omega) (by omega) (by omega)
    (Nat.mul_lt_mul_of_pos_right hlt (by omega))

theorem B213Formula_hasSimpleNegativeRoots (n : ℕ) : HasSimpleNegativeRoots (B213_231Formula n) := by
  cases n with
  | zero =>
    refine ⟨by simp [B213_231Formula], fun i => by simp [B213_231Formula] at i; exact Fin.elim0 i,
      fun i => by simp [B213_231Formula] at i; exact Fin.elim0 i,
      fun i => by simp [B213_231Formula] at i; exact Fin.elim0 i⟩
  | succ m =>
    have hdl := B213Formula_natDegree_and_lc (n := m + 1) (by omega)
    refine ⟨hdl.2, rootsB213 (m + 1), rootsB213_strictMono (by omega), fun i => ?_⟩
    have hi : i.val < (m + 1 - 1) / 2 := lt_of_lt_of_eq i.isLt hdl.1
    set j : ℕ := (m + 1 - 1) / 2 - i.val
    have hnR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hθ0 : 0 < (j : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) :=
      div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hnR
    have hθhi : (j : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
      have hcast : (2 : ℝ) * (j : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 * j < m + 1 by omega)
      nlinarith only [hcast, Real.pi_pos]
    have htan : 0 < Real.tan ((j : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθhi⟩)
    exact ⟨by unfold rootsB213; nlinarith, B213_exact_roots (by omega) (by omega) (by omega)⟩

private theorem strictInterlaces_tan_roots {f g : Polynomial ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hflc : 0 < f.leadingCoeff) (hglc : 0 < g.leadingCoeff)
    (hdf : f.natDegree = (n - 1) / 2) (hdg : g.natDegree = n / 2)
    (hev_f : ∀ j : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 → f.eval (-(Real.tan ((j : ℝ) * Real.pi / (n : ℝ))) ^ 2) = 0)
    (hev_g : ∀ j : ℕ, 1 ≤ j → j ≤ n / 2 → g.eval (-(Real.tan ((j : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ))) ^ 2) = 0) :
    StrictInterlaces f g := by
  let rf : Fin f.natDegree → ℝ := fun i => -(Real.tan ((((n - 1) / 2 - i.val : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2
  let rg : Fin g.natDegree → ℝ := fun j => -(Real.tan (((n / 2 - j.val : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ))) ^ 2
  have hrf_mono : StrictMono rf := fun a b hab => by
    have ha : a.val < (n - 1) / 2 := lt_of_lt_of_eq a.isLt hdf
    have hb : b.val < (n - 1) / 2 := lt_of_lt_of_eq b.isLt hdf
    exact neg_tan_sq_lt_of_cross (by omega) (by omega) (by omega) (by omega)
      (Nat.mul_lt_mul_of_pos_right (show (n - 1) / 2 - b.val < (n - 1) / 2 - a.val by omega) (by omega))
  have hrg_mono : StrictMono rg := fun a b hab => by
    have ha : a.val < n / 2 := lt_of_lt_of_eq a.isLt hdg
    have hb : b.val < n / 2 := lt_of_lt_of_eq b.isLt hdg
    exact neg_tan_sq_lt_of_cross (by omega) (by omega) (by omega) (by omega)
      (Nat.mul_lt_mul_of_pos_right (show n / 2 - b.val < n / 2 - a.val by omega) (by omega))
  refine ⟨hflc, hglc, rf, rg, hrf_mono, hrg_mono,
    fun i => by have hi := lt_of_lt_of_eq i.isLt hdf; exact hev_f _ (by omega) (by omega),
    fun j => by have hj := lt_of_lt_of_eq j.isLt hdg; exact hev_g _ (by omega) (by omega), ?_⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    have hdeg_succ : g.natDegree = f.natDegree + 1 := by omega
    have hnf : (n - 1) / 2 = m - 1 := by omega
    have hng : n / 2 = m := by omega
    refine ⟨hdeg_succ, fun i => ?_, fun i => ?_⟩
    · have hi : i.val < m - 1 := by have := lt_of_lt_of_eq i.isLt hdf; omega
      dsimp only [rf, rg]; simp only [Fin.val_cast, Fin.val_castSucc, hnf, hng]
      have hk_eq : m - i.val = (m - 1 - i.val) + 1 := by omega
      rw [hk_eq]
      have hcross : (m - 1 - i.val) * (n + 1) < ((m - 1 - i.val) + 1) * n := by
        have h1 : (m - 1 - i.val) * (n + 1) = (m - 1 - i.val) * n + (m - 1 - i.val) := by ring
        have h2 : ((m - 1 - i.val) + 1) * n = (m - 1 - i.val) * n + n := by ring
        omega
      exact neg_tan_sq_lt_of_cross (by omega) (by omega) (by omega) (by omega) hcross
    · have hi : i.val < m - 1 := by have := lt_of_lt_of_eq i.isLt hdf; omega
      dsimp only [rf, rg]; simp only [Fin.val_cast, Fin.val_succ, hnf, hng]
      have hk_eq : m - (i.val + 1) = m - 1 - i.val := by omega
      rw [hk_eq]
      exact neg_tan_sq_lt_of_cross (by omega) (by omega) (by omega) (by omega)
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  · right
    have hdeg_eq : g.natDegree = f.natDegree := by omega
    have hnf : (n - 1) / 2 = m := by omega
    have hng : n / 2 = m := by omega
    refine ⟨hdeg_eq, fun i => ?_, fun i j hij => ?_⟩
    · have hi : i.val < m := by have := lt_of_lt_of_eq i.isLt hdf; omega
      dsimp only [rf, rg]; simp only [Fin.val_cast, hnf, hng]
      exact neg_tan_sq_lt_of_cross (by omega) (by omega) (by omega) (by omega)
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    · have hi : i.val < m := by have := lt_of_lt_of_eq i.isLt hdf; omega
      have hj : j.val < m := by have := lt_of_lt_of_eq j.isLt hdf; omega
      dsimp only [rf, rg]; simp only [Fin.val_cast, hnf, hng]
      have hk_eq : m - i.val = (m - j.val) + 1 := by omega
      rw [hk_eq]
      have hcross : (m - j.val) * (n + 1) < ((m - j.val) + 1) * n := by
        have h1 : (m - j.val) * (n + 1) = (m - j.val) * n + (m - j.val) := by ring
        have h2 : ((m - j.val) + 1) * n = (m - j.val) * n + n := by ring
        omega
      exact neg_tan_sq_lt_of_cross (by omega) (by omega) (by omega) (by omega) hcross

theorem B213Formula_strictInterlaces {n : ℕ} (hn : 1 ≤ n) :
    StrictInterlaces (B213_231Formula n) (B213_231Formula (n + 1)) := by
  have hdl_f := B213Formula_natDegree_and_lc hn
  have hdl_g := B213Formula_natDegree_and_lc (n := n + 1) (by omega)
  exact strictInterlaces_tan_roots hn hdl_f.2 hdl_g.2 hdl_f.1 (by simpa using hdl_g.1)
    (fun j hj1 hjd => B213_exact_roots hn hj1 hjd)
    (fun j hj1 hjd => B213_exact_roots (n := n + 1) (by omega) hj1 (by simpa using hjd))

/-! ### 2. Jacobi 3-Term Favard Resolution of `B123Formula` (`[ERZ26]` Thm 2.13) -/

/-- Closed-form coefficient `b_{n,k}(123) = (2/(n+1)) C(n+1, k+2) C(n-2, k)`. -/
noncomputable def b123Coeff (n k : ℕ) : ℝ :=
  (2 : ℝ) / ((n + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (k + 2) : ℕ) : ℝ) *
    ((Nat.choose (n - 2) k : ℕ) : ℝ)

theorem B123Formula_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (B123Formula n).coeff k = b123Coeff n k := by
  unfold B123Formula b123Coeff
  simp only [show ¬(n ≤ 1) by omega, ↓reduceIte]
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · simp only [Finset.mem_range] at hk
    have hlt : n - 2 < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]; simp

theorem two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    linarith

theorem B123Formula_deg_lc_eval0 {n : ℕ} (hn : 2 ≤ n) :
    (B123Formula n).natDegree = n - 2 ∧
    (B123Formula n).leadingCoeff = 2 ∧
    (B123Formula n).eval 0 = (n : ℝ) := by
  have htop : (B123Formula n).coeff (n - 2) = 2 := by
    rw [B123Formula_coeff hn, b123Coeff, Nat.choose_self]
    have hch : Nat.choose (n + 1) (n - 2 + 2) = n + 1 := by
      rw [show n - 2 + 2 = n by omega, Nat.choose_succ_self_right]
    rw [hch]
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_one, mul_one]
    field_simp [hpos]
  have hle : (B123Formula n).natDegree ≤ n - 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [B123Formula_coeff hn, b123Coeff, Nat.choose_eq_zero_of_lt hj]; simp
  have hge : n - 2 ≤ (B123Formula n).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [htop]; norm_num)
  have hdeg : (B123Formula n).natDegree = n - 2 := by omega
  have hlc : (B123Formula n).leadingCoeff = 2 := by rw [Polynomial.leadingCoeff, hdeg, htop]
  have hev0 : (B123Formula n).eval 0 = (n : ℝ) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, B123Formula_coeff hn, b123Coeff]
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have h2 : (2 : ℝ) * ((Nat.choose (n + 1) 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast two_mul_choose_two n
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; linarith
  exact ⟨hdeg, hlc, hev0⟩

private theorem b123Coeff_mul_facts {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ m - 2) :
    b123Coeff m j * (((j + 2).factorial : ℝ) * ((m - 1 - j).factorial : ℝ) *
      (j.factorial : ℝ) * ((m - 2 - j).factorial : ℝ)) =
    2 * (m.factorial : ℝ) * ((m - 2).factorial : ℝ) := by
  unfold b123Coeff
  have h1 : ((Nat.choose (m + 1) (j + 2) : ℕ) : ℝ) * ((j + 2).factorial : ℝ) * ((m - 1 - j).factorial : ℝ) =
      ((m + 1).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ m + 1 by omega)
    rw [show m + 1 - (j + 2) = m - 1 - j by omega] at hnat
    exact_mod_cast hnat
  have h2 : ((Nat.choose (m - 2) j : ℕ) : ℝ) * (j.factorial : ℝ) * ((m - 2 - j).factorial : ℝ) =
      ((m - 2).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hf1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc (2 : ℝ) / ((m + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (j + 2) : ℕ) : ℝ) *
        ((Nat.choose (m - 2) j : ℕ) : ℝ) *
        (((j + 2).factorial : ℝ) * ((m - 1 - j).factorial : ℝ) *
          (j.factorial : ℝ) * ((m - 2 - j).factorial : ℝ))
      = (2 : ℝ) / ((m + 1 : ℕ) : ℝ) *
          (((Nat.choose (m + 1) (j + 2) : ℕ) : ℝ) * ((j + 2).factorial : ℝ) * ((m - 1 - j).factorial : ℝ)) *
          (((Nat.choose (m - 2) j : ℕ) : ℝ) * (j.factorial : ℝ) * ((m - 2 - j).factorial : ℝ)) := by ring
    _ = (2 : ℝ) / ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * ((m - 2).factorial : ℝ) := by
          rw [h1, h2, hf1]
    _ = 2 * (m.factorial : ℝ) * ((m - 2).factorial : ℝ) := by field_simp [hpos]

private theorem fact_cast_step {a : ℕ} (ha : 1 ≤ a) :
    (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 1 + b = b + 1 by omega, Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast; ring

/-- Exact 3-term Jacobi/Favard recurrence for `B123Formula` (`n ≥ 3`):
    `(n+2)(2n-1) B_{n+1} = [(4n² + 2) + (4n² - 4) X] B_n - (n-2)(2n+1) (1 - X)² B_{n-1}`. -/
theorem B123Formula_rec {n : ℕ} (hn : 3 ≤ n) :
    Polynomial.C (((n : ℝ) + 2) * (2 * (n : ℝ) - 1)) * B123Formula (n + 1) =
      (Polynomial.C (4 * (n : ℝ) ^ 2 + 2) + Polynomial.C (4 * (n : ℝ) ^ 2 - 4) * Polynomial.X) *
        B123Formula n -
      Polynomial.C (((n : ℝ) - 2) * (2 * (n : ℝ) + 1)) * (1 - Polynomial.X) ^ 2 *
        B123Formula (n - 1) := by
  ext k
  have hsq : (1 - Polynomial.X : Polynomial ℝ) ^ 2 =
      1 - Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [sq]; simp only [map_ofNat]; ring
  rw [hsq]
  have hc_lhs : (Polynomial.C (((n : ℝ) + 2) * (2 * (n : ℝ) - 1)) * B123Formula (n + 1)).coeff k =
      ((n : ℝ) + 2) * (2 * (n : ℝ) - 1) * b123Coeff (n + 1) k := by
    rw [Polynomial.coeff_C_mul, B123Formula_coeff (by omega)]
  have hc_mid : ((Polynomial.C (4 * (n : ℝ) ^ 2 + 2) + Polynomial.C (4 * (n : ℝ) ^ 2 - 4) * Polynomial.X) *
        B123Formula n).coeff k =
      (4 * (n : ℝ) ^ 2 + 2) * b123Coeff n k +
      (4 * (n : ℝ) ^ 2 - 4) * (if k = 0 then 0 else b123Coeff n (k - 1)) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
      B123Formula_coeff (by omega)]
    cases k with
    | zero => simp
    | succ k' =>
      rw [Polynomial.coeff_X_mul, B123Formula_coeff (n := n) (by omega)]
      simp
  have hc_prev : (Polynomial.C (((n : ℝ) - 2) * (2 * (n : ℝ) + 1)) *
        (1 - Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2) * B123Formula (n - 1)).coeff k =
      ((n : ℝ) - 2) * (2 * (n : ℝ) + 1) *
        (b123Coeff (n - 1) k - 2 * (if k = 0 then 0 else b123Coeff (n - 1) (k - 1)) +
          (if k ≤ 1 then 0 else b123Coeff (n - 1) (k - 2))) := by
    have hdist : (1 - Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2) * B123Formula (n - 1) =
        B123Formula (n - 1) - Polynomial.C 2 * (Polynomial.X * B123Formula (n - 1)) +
          Polynomial.X * (Polynomial.X * B123Formula (n - 1)) := by ring
    rw [mul_assoc, hdist, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, B123Formula_coeff (n := n - 1) (by omega)]
    match k with
    | 0 => simp
    | 1 =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, B123Formula_coeff (n := n - 1) (by omega)]
      simp
    | k' + 2 =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
        B123Formula_coeff (n := n - 1) (by omega), B123Formula_coeff (n := n - 1) (by omega)]
      simp only [show ¬(k' + 2 = 0) by omega, show ¬(k' + 2 ≤ 1) by omega, ↓reduceIte,
        show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega]
  rw [Polynomial.coeff_sub, hc_lhs, hc_mid, hc_prev]
  by_cases hkn : n ≤ k
  · have hzero : ∀ m j, m - 2 < j → b123Coeff m j = 0 := fun m j h => by
      unfold b123Coeff; rw [Nat.choose_eq_zero_of_lt h]; simp
    rw [hzero (n + 1) k (by omega), hzero n k (by omega), hzero (n - 1) k (by omega)]
    have hk0 : ¬(k = 0) := by omega
    have hk1 : ¬(k ≤ 1) := by omega
    simp only [hk0, hk1, ↓reduceIte, hzero n (k - 1) (by omega),
      hzero (n - 1) (k - 1) (by omega), hzero (n - 1) (k - 2) (by omega)]
    ring
  · have hkle : k ≤ n - 1 := by omega
    set D : ℝ := ((k + 2).factorial : ℝ) * ((n - k).factorial : ℝ) *
      (k.factorial : ℝ) * ((n - 1 - k).factorial : ℝ)
    have hD_pos : 0 < D := by
      dsimp only [D]
      exact mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    set B0 : ℝ := 2 * ((n - 1).factorial : ℝ) * ((n - 3).factorial : ℝ)
    have hfn1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n : ℝ) * ((n - 1).factorial : ℝ) := by
      rw [fact_cast_step (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel,
        fact_cast_step (show 1 ≤ n by omega)]
      push_cast; ring
    have hfn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := fact_cast_step (by omega)
    have hfnm1 : ((n - 1).factorial : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n - 3).factorial : ℝ) := by
      rw [fact_cast_step (show 1 ≤ n - 1 by omega), show n - 1 - 1 = n - 2 by omega,
        fact_cast_step (show 1 ≤ n - 2 by omega), show n - 2 - 1 = n - 3 by omega,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have hfnm2 : ((n - 2).factorial : ℝ) = ((n : ℝ) - 2) * ((n - 3).factorial : ℝ) := by
      rw [fact_cast_step (show 1 ≤ n - 2 by omega), show n - 2 - 1 = n - 3 by omega,
        Nat.cast_sub (by omega)]
      push_cast; ring
    -- Scale all 6 coefficients by `D > 0`
    have hs1 : D * b123Coeff (n + 1) k = B0 * (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      have h := b123Coeff_mul_facts (m := n + 1) (j := k) (by omega) (by omega)
      simp only [show n + 1 - 1 - k = n - k by omega, show n + 1 - 2 = n - 1 by omega] at h
      have h1 : D * b123Coeff (n + 1) k = 2 * ((n + 1).factorial : ℝ) * ((n - 1).factorial : ℝ) := by
        dsimp only [D]; linarith
      rw [h1, hfn1]; dsimp only [B0]
      linear_combination 2 * ((n : ℝ) + 1) * (n : ℝ) * ((n - 1).factorial : ℝ) * hfnm1
    have hs2 : D * b123Coeff n k = B0 * ((n : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1 - (k : ℝ))) := by
      by_cases hk_top : k = n - 1
      · have h0 : b123Coeff n k = 0 := by
          unfold b123Coeff; rw [Nat.choose_eq_zero_of_lt (show n - 2 < k by omega)]; simp
        rw [h0, mul_zero, hk_top, Nat.cast_sub (by omega)]; push_cast; ring
      · have h := b123Coeff_mul_facts (m := n) (j := k) (by omega) (by omega)
        have hnk : ((n - k).factorial : ℝ) = ((n : ℝ) - (k : ℝ)) * ((n - 1 - k).factorial : ℝ) := by
          rw [fact_cast_step (show 1 ≤ n - k by omega), show n - k - 1 = n - 1 - k by omega,
            Nat.cast_sub (by omega)]
        have hnk1 : ((n - 1 - k).factorial : ℝ) = ((n : ℝ) - 1 - (k : ℝ)) * ((n - 2 - k).factorial : ℝ) := by
          rw [fact_cast_step (show 1 ≤ n - 1 - k by omega), show n - 1 - k - 1 = n - 2 - k by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have hD : D = (((k + 2).factorial : ℝ) * ((n - 1 - k).factorial : ℝ) * (k.factorial : ℝ) *
            ((n - 2 - k).factorial : ℝ)) * (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1 - (k : ℝ))) := by
          dsimp only [D]
          calc ((k + 2).factorial : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) * ((n - 1 - k).factorial : ℝ)
              = ((k + 2).factorial : ℝ) * (((n : ℝ) - (k : ℝ)) * ((n - 1 - k).factorial : ℝ)) *
                  (k.factorial : ℝ) * (((n : ℝ) - 1 - (k : ℝ)) * ((n - 2 - k).factorial : ℝ)) := by
                  conv_lhs => rw [hnk]; arg 2; rw [hnk1]
            _ = _ := by ring
        rw [hD, mul_comm _ (b123Coeff n k), ← mul_assoc, mul_comm (b123Coeff n k), mul_comm _ (b123Coeff n k),
          h, hfn, hfnm2]; dsimp only [B0]; ring
    have hs3 : D * (if k = 0 then 0 else b123Coeff n (k - 1)) =
        B0 * ((n : ℝ) * ((n : ℝ) - 2) * ((k : ℝ) + 2) * (k : ℝ)) := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        have h := b123Coeff_mul_facts (m := n) (j := k - 1) (by omega) (by omega)
        simp only [show k - 1 + 2 = k + 1 by omega, show n - 1 - (k - 1) = n - k by omega,
          show n - 2 - (k - 1) = n - 1 - k by omega] at h
        have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfk : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := fact_cast_step (by omega)
        have hD : D = (((k + 1).factorial : ℝ) * ((n - k).factorial : ℝ) * ((k - 1).factorial : ℝ) *
            ((n - 1 - k).factorial : ℝ)) * (((k : ℝ) + 2) * (k : ℝ)) := by
          dsimp only [D]; rw [hfk2, hfk]; ring
        rw [hD, mul_comm _ (b123Coeff n (k - 1)), ← mul_assoc, mul_comm (b123Coeff n (k - 1)),
          mul_comm _ (b123Coeff n (k - 1)), h, hfn, hfnm2]; dsimp only [B0]; ring
    have hs4 : D * b123Coeff (n - 1) k =
        B0 * (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1 - (k : ℝ)) ^ 2 * ((n : ℝ) - 2 - (k : ℝ))) := by
      by_cases hk_hi : n - 2 ≤ k
      · have h0 : b123Coeff (n - 1) k = 0 := by
          unfold b123Coeff; rw [Nat.choose_eq_zero_of_lt (show n - 1 - 2 < k by omega)]; simp
        rw [h0, mul_zero]
        have hcase : k = n - 2 ∨ k = n - 1 := by omega
        rcases hcase with rfl | rfl
        · rw [Nat.cast_sub (by omega)]; push_cast; ring
        · rw [Nat.cast_sub (by omega)]; push_cast; ring
      · have h := b123Coeff_mul_facts (m := n - 1) (j := k) (by omega) (by omega)
        simp only [show n - 1 - 1 - k = n - 2 - k by omega, show n - 1 - 2 = n - 3 by omega] at h
        have h1 : ((n - k).factorial : ℝ) = ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1 - (k : ℝ)) * ((n - 2 - k).factorial : ℝ) := by
          rw [fact_cast_step (show 1 ≤ n - k by omega), show n - k - 1 = n - 1 - k by omega,
            fact_cast_step (show 1 ≤ n - 1 - k by omega), show n - 1 - k - 1 = n - 2 - k by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have h2 : ((n - 1 - k).factorial : ℝ) = ((n : ℝ) - 1 - (k : ℝ)) * ((n : ℝ) - 2 - (k : ℝ)) * ((n - 3 - k).factorial : ℝ) := by
          rw [fact_cast_step (show 1 ≤ n - 1 - k by omega), show n - 1 - k - 1 = n - 2 - k by omega,
            fact_cast_step (show 1 ≤ n - 2 - k by omega), show n - 2 - k - 1 = n - 3 - k by omega,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
            Nat.cast_sub (by omega)]; push_cast; ring
        have hD : D = (((k + 2).factorial : ℝ) * ((n - 2 - k).factorial : ℝ) * (k.factorial : ℝ) *
            ((n - 3 - k).factorial : ℝ)) *
            (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 1 - (k : ℝ)) ^ 2 * ((n : ℝ) - 2 - (k : ℝ))) := by
          dsimp only [D]; rw [h1, h2]; ring
        rw [hD, mul_comm _ (b123Coeff (n - 1) k), ← mul_assoc, mul_comm (b123Coeff (n - 1) k),
          mul_comm _ (b123Coeff (n - 1) k), h]
    have hs5 : D * (if k = 0 then 0 else b123Coeff (n - 1) (k - 1)) =
        B0 * (((k : ℝ) + 2) * ((n : ℝ) - (k : ℝ)) * (k : ℝ) * ((n : ℝ) - 1 - (k : ℝ))) := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        by_cases hk_top : k = n - 1
        · have h0 : b123Coeff (n - 1) (k - 1) = 0 := by
            unfold b123Coeff; rw [Nat.choose_eq_zero_of_lt (show n - 1 - 2 < k - 1 by omega)]; simp
          rw [h0, mul_zero, hk_top, Nat.cast_sub (by omega)]; push_cast; ring
        · have h := b123Coeff_mul_facts (m := n - 1) (j := k - 1) (by omega) (by omega)
          simp only [show k - 1 + 2 = k + 1 by omega, show n - 1 - 1 - (k - 1) = n - 1 - k by omega,
            show n - 1 - 2 = n - 3 by omega, show n - 3 - (k - 1) = n - 2 - k by omega] at h
          have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hfk : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := fact_cast_step (by omega)
          have hnk : ((n - k).factorial : ℝ) = ((n : ℝ) - (k : ℝ)) * ((n - 1 - k).factorial : ℝ) := by
            rw [fact_cast_step (show 1 ≤ n - k by omega), show n - k - 1 = n - 1 - k by omega,
              Nat.cast_sub (by omega)]
          have hnk1 : ((n - 1 - k).factorial : ℝ) = ((n : ℝ) - 1 - (k : ℝ)) * ((n - 2 - k).factorial : ℝ) := by
            rw [fact_cast_step (show 1 ≤ n - 1 - k by omega), show n - 1 - k - 1 = n - 2 - k by omega,
              Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hD : D = (((k + 1).factorial : ℝ) * ((n - 1 - k).factorial : ℝ) * ((k - 1).factorial : ℝ) *
              ((n - 2 - k).factorial : ℝ)) *
              (((k : ℝ) + 2) * ((n : ℝ) - (k : ℝ)) * (k : ℝ) * ((n : ℝ) - 1 - (k : ℝ))) := by
            dsimp only [D]
            calc ((k + 2).factorial : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) * ((n - 1 - k).factorial : ℝ)
                = (((k : ℝ) + 2) * ((k + 1).factorial : ℝ)) * (((n : ℝ) - (k : ℝ)) * ((n - 1 - k).factorial : ℝ)) *
                    ((k : ℝ) * ((k - 1).factorial : ℝ)) * (((n : ℝ) - 1 - (k : ℝ)) * ((n - 2 - k).factorial : ℝ)) := by
                    conv_lhs => rw [hfk2, hfk, hnk]; arg 2; rw [hnk1]
              _ = _ := by ring
          rw [hD, mul_comm _ (b123Coeff (n - 1) (k - 1)), ← mul_assoc, mul_comm (b123Coeff (n - 1) (k - 1)),
            mul_comm _ (b123Coeff (n - 1) (k - 1)), h]
    have hs6 : D * (if k ≤ 1 then 0 else b123Coeff (n - 1) (k - 2)) =
        B0 * (((k : ℝ) + 2) * ((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1)) := by
      by_cases hk1 : k ≤ 1
      · simp only [hk1, ↓reduceIte, mul_zero]
        have hcase : k = 0 ∨ k = 1 := by omega
        rcases hcase with rfl | rfl <;> norm_num
      · simp only [hk1, ↓reduceIte]
        have h := b123Coeff_mul_facts (m := n - 1) (j := k - 2) (by omega) (by omega)
        simp only [show k - 2 + 2 = k by omega, show n - 1 - 1 - (k - 2) = n - k by omega,
          show n - 1 - 2 = n - 3 by omega, show n - 3 - (k - 2) = n - 1 - k by omega] at h
        have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        have hfk : (k.factorial : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) := by
          rw [fact_cast_step (show 1 ≤ k by omega), fact_cast_step (show 1 ≤ k - 1 by omega),
            show k - 1 - 1 = k - 2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
        have hD : D = ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((k - 2).factorial : ℝ) *
            ((n - 1 - k).factorial : ℝ)) *
            (((k : ℝ) + 2) * ((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1)) := by
          dsimp only [D]
          calc ((k + 2).factorial : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) * ((n - 1 - k).factorial : ℝ)
              = (((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ)) * ((n - k).factorial : ℝ) *
                  ((k : ℝ) * ((k : ℝ) - 1) * ((k - 2).factorial : ℝ)) * ((n - 1 - k).factorial : ℝ) := by
                  conv_lhs => rw [hfk2]; arg 1; arg 2; rw [hfk]
            _ = _ := by ring
        rw [hD, mul_comm _ (b123Coeff (n - 1) (k - 2)), ← mul_assoc, mul_comm (b123Coeff (n - 1) (k - 2)),
          mul_comm _ (b123Coeff (n - 1) (k - 2)), h]
    apply mul_left_cancel₀ hD_pos.ne'
    linear_combination
      ((n : ℝ) + 2) * (2 * (n : ℝ) - 1) * hs1 -
      (4 * (n : ℝ) ^ 2 + 2) * hs2 -
      (4 * (n : ℝ) ^ 2 - 4) * hs3 +
      ((n : ℝ) - 2) * (2 * (n : ℝ) + 1) * (hs4 - 2 * hs5 + hs6)

/-- Uniqueness of the strictly increasing enumeration of roots of a simple-rooted polynomial. -/
theorem strictMono_roots_eq {P : Polynomial ℝ} (hP : P ≠ 0)
    {r1 r2 : Fin P.natDegree → ℝ} (h1 : StrictMono r1) (h2 : StrictMono r2)
    (he1 : ∀ i, P.eval (r1 i) = 0) (he2 : ∀ i, P.eval (r2 i) = 0) : r1 = r2 := by
  have himg : Finset.univ.image r1 = Finset.univ.image r2 := by
    have heq1 : Finset.univ.image r1 = P.roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (he1 i))
      · rw [Finset.card_image_of_injective _ h1.injective, Finset.card_univ, Fintype.card_fin]
        exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
    have heq2 : Finset.univ.image r2 = P.roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (he2 i))
      · rw [Finset.card_image_of_injective _ h2.injective, Finset.card_univ, Fintype.card_fin]
        exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
    exact heq1.trans heq2.symm
  funext i
  suffices h : ∀ k (hk : k < P.natDegree), r1 ⟨k, hk⟩ = r2 ⟨k, hk⟩ from h i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases lt_trichotomy (r1 ⟨k, hk⟩) (r2 ⟨k, hk⟩) with hlt | heq | hgt
    · exfalso
      have hmem : r1 ⟨k, hk⟩ ∈ Finset.univ.image r2 := himg ▸ Finset.mem_image_of_mem r1 (Finset.mem_univ _)
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have hjk : j < ⟨k, hk⟩ := h2.lt_iff_lt.mp (hj.symm ▸ hlt)
      have heqj := ih j.val hjk j.isLt
      exact ne_of_lt (h1 hjk) (heqj.trans hj)
    · exact heq
    · exfalso
      have hmem : r2 ⟨k, hk⟩ ∈ Finset.univ.image r1 := himg.symm ▸ Finset.mem_image_of_mem r2 (Finset.mem_univ _)
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have hjk : j < ⟨k, hk⟩ := h1.lt_iff_lt.mp (hj.symm ▸ hgt)
      have heqj := ih j.val hjk j.isLt
      exact ne_of_lt (h2 hjk) (heqj.symm.trans hj)

/-- Complete linear factorization `P = C P.leadingCoeff * ∏ i, (X - C (r i))` of a simple-rooted polynomial. -/
theorem eq_C_lc_mul_prod_of_simple_roots {P : Polynomial ℝ}
    (hlc : 0 < P.leadingCoeff) {r : Fin P.natDegree → ℝ}
    (hr_mono : StrictMono r) (hr_eval : ∀ i, P.eval (r i) = 0) :
    P = Polynomial.C P.leadingCoeff * ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (r i)) := by
  have hP0 : P ≠ 0 := fun h0 => lt_irrefl (0 : ℝ) (by rwa [h0, Polynomial.leadingCoeff_zero] at hlc)
  let s : Finset ℝ := Finset.univ.image r
  have hdvd : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) ∣ P := by
    refine finset_prod_X_sub_C_dvd_of_roots fun a ha => ?_
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact hr_eval i
  have hprod_eq : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) =
      ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (r i)) := by
    exact Finset.prod_image fun a _ b _ hab => hr_mono.injective hab
  rw [hprod_eq] at hdvd
  rcases hdvd with ⟨Q, hQ⟩
  have hmonic : (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)
  have hdeg_prod : (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (r i))).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (r i)]
    simp
  have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hQ, h0, mul_zero])
  have hdegQ : Q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hmonic.ne_zero hQ0, hdeg_prod] at hdeg; omega
  have hQc : Q = Polynomial.C Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdegQ]; exact Polynomial.eq_C_of_natDegree_eq_zero hdegQ
  have hQlc : Q.leadingCoeff = P.leadingCoeff := by
    have := congrArg Polynomial.leadingCoeff hQ
    rw [Polynomial.leadingCoeff_mul, hmonic.leadingCoeff, one_mul] at this
    exact this.symm
  exact hQ.trans (by rw [hQc, hQlc, mul_comm])

/-- Sign of `f(x)` determined by the exact number of roots of `f` strictly above `x`. -/
theorem eval_sign_of_strictInterlaces_succ {f g : Polynomial ℝ}
    (hinter : StrictInterlaces f g) (hdeg : g.natDegree = f.natDegree + 1)
    {rg : Fin g.natDegree → ℝ} (hrg_mono : StrictMono rg) (hrg_eval : ∀ j, g.eval (rg j) = 0)
    (j : Fin g.natDegree) :
    0 < (-1 : ℝ) ^ (f.natDegree - j.val) * f.eval (rg j) := by
  rcases hinter with ⟨hflc, hglc, rf, rg0, hrf_mono, hrg0_mono, hrf_eval, hrg0_eval, hcases⟩
  have hg0 : g ≠ 0 := fun h0 => lt_irrefl (0 : ℝ) (by rwa [h0, Polynomial.leadingCoeff_zero] at hglc)
  have hrg_eq : rg = rg0 := strictMono_roots_eq hg0 hrg_mono hrg0_mono hrg_eval hrg0_eval
  subst hrg_eq
  rcases hcases with ⟨_, hlt_left, hlt_right⟩ | ⟨heq, _, _⟩
  · have hfac := eq_C_lc_mul_prod_of_simple_roots hflc hrf_mono hrf_eval
    have heval_f : f.eval (rg j) = f.leadingCoeff * ∏ i : Fin f.natDegree, (rg j - rf i) := by
      conv_lhs => rw [hfac]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ => by simp
    have hprod_sign : ∀ (m : ℕ) (hm : m ≤ f.natDegree),
        0 < (-1 : ℝ) ^ (m - min m j.val) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin f.natDegree => i.val < m), (rg j - rf i) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hstep : Finset.univ.filter (fun i : Fin f.natDegree => i.val < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin f.natDegree => i.val < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm⟩ : Fin f.natDegree) ∉ Finset.univ.filter (fun i : Fin f.natDegree => i.val < m) := by
          simp
        rw [hstep, Finset.prod_insert hnotmem]
        have hih := ih (by omega)
        by_cases hmj : m < j.val
        · have hmin1 : min (m + 1) j.val = m + 1 := by omega
          have hmin0 : min m j.val = m := by omega
          rw [hmin1, Nat.sub_self, pow_zero, one_mul]
          rw [hmin0, Nat.sub_self, pow_zero, one_mul] at hih
          have hpos : 0 < rg j - rf ⟨m, hm⟩ := by
            have h1 := hlt_right ⟨m, hm⟩
            have hle : (⟨m, hm⟩ : Fin f.natDegree).succ.cast hdeg.symm ≤ j := by
              change (⟨m, hm⟩ : Fin f.natDegree).succ.val ≤ j.val; simp; omega
            have h2 : rg ((⟨m, hm⟩ : Fin f.natDegree).succ.cast hdeg.symm) ≤ rg j := hrg_mono.monotone hle
            linarith
          exact mul_pos hpos hih
        · have hmin1 : min (m + 1) j.val = j.val := by omega
          have hmin0 : min m j.val = j.val := by omega
          rw [hmin1, show m + 1 - j.val = (m - j.val) + 1 by omega, pow_succ]
          rw [hmin0] at hih
          have hneg : rg j - rf ⟨m, hm⟩ < 0 := by
            have h1 := hlt_left ⟨m, hm⟩
            have hle : j ≤ (⟨m, hm⟩ : Fin f.natDegree).castSucc.cast hdeg.symm := by
              change j.val ≤ (⟨m, hm⟩ : Fin f.natDegree).castSucc.val; simp; omega
            have h2 : rg j ≤ rg ((⟨m, hm⟩ : Fin f.natDegree).castSucc.cast hdeg.symm) := hrg_mono.monotone hle
            linarith
          have hrew : (-1 : ℝ) ^ (m - j.val) * (-1) * ((rg j - rf ⟨m, hm⟩) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin f.natDegree => i.val < m), (rg j - rf i)) =
              (-(rg j - rf ⟨m, hm⟩)) * ((-1 : ℝ) ^ (m - j.val) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin f.natDegree => i.val < m), (rg j - rf i)) := by ring
          rw [hrew]; exact mul_pos (by linarith) hih
    have hfull := hprod_sign f.natDegree le_rfl
    have hfilt : Finset.univ.filter (fun i : Fin f.natDegree => i.val < f.natDegree) = Finset.univ := by
      ext i; simp
    rw [hfilt] at hfull
    have hexp : f.natDegree - min f.natDegree j.val = f.natDegree - j.val := by
      have := j.isLt; omega
    rw [hexp] at hfull
    rw [heval_f]
    have hrew : (-1 : ℝ) ^ (f.natDegree - j.val) * (f.leadingCoeff * ∏ i : Fin f.natDegree, (rg j - rf i)) =
        f.leadingCoeff * ((-1 : ℝ) ^ (f.natDegree - j.val) * ∏ i : Fin f.natDegree, (rg j - rf i)) := by ring
    rw [hrew]; exact mul_pos hflc hfull
  · omega

/-- Joint induction proving `HasSimpleNegativeRoots (B123Formula (m + 3))` and
    `StrictInterlaces (B123Formula (m + 2)) (B123Formula (m + 3))` for all `m : ℕ`. -/
theorem B123Formula_simple_and_interlacing (m : ℕ) :
    HasSimpleNegativeRoots (B123Formula (m + 3)) ∧
    StrictInterlaces (B123Formula (m + 2)) (B123Formula (m + 3)) := by
  induction m with
  | zero =>
    have hdl2 := B123Formula_deg_lc_eval0 (n := 2) le_rfl
    have hdl3 := B123Formula_deg_lc_eval0 (n := 3) (by omega)
    have h2s : HasSimpleNegativeRoots (B123Formula 2) := by
      refine ⟨by rw [hdl2.2.1]; norm_num, fun i => absurd (lt_of_lt_of_eq i.isLt hdl2.1) (by omega),
        fun i => absurd (lt_of_lt_of_eq i.isLt hdl2.1) (by omega),
        fun i => absurd (lt_of_lt_of_eq i.isLt hdl2.1) (by omega)⟩
    refine strictInterlaces_and_simpleNeg_of_root_signs h2s (by rw [hdl3.2.1]; norm_num)
      (by rw [hdl3.2.2]; norm_num) (Or.inl (by rw [hdl2.1, hdl3.1])) ?_
    intro rf _ _ i; exact absurd (lt_of_lt_of_eq i.isLt hdl2.1) (by omega)
  | succ k ih =>
    have hdl_prev := B123Formula_deg_lc_eval0 (n := k + 2) (by omega)
    have hdl_curr := B123Formula_deg_lc_eval0 (n := k + 3) (by omega)
    have hdl_next := B123Formula_deg_lc_eval0 (n := k + 4) (by omega)
    refine strictInterlaces_and_simpleNeg_of_root_signs ih.1
      (by rw [hdl_next.2.1]; norm_num) (by rw [hdl_next.2.2]; positivity)
      (Or.inl (by rw [hdl_curr.1, hdl_next.1]; omega)) ?_
    intro rf hrf_mono hrf_eval j
    have hrec := congrArg (Polynomial.eval (rf j)) (B123Formula_rec (n := k + 3) (by omega))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, show k + 3 + 1 = k + 4 by omega,
      show k + 3 - 1 = k + 2 by omega, hrf_eval j, mul_zero, zero_sub] at hrec
    have hrf_neg : rf j < 0 := by
      rcases ih.1 with ⟨hlc, r0, hr0_mono, hr0_prop⟩
      have hP0 : B123Formula (k + 3) ≠ 0 := fun h0 => lt_irrefl (0 : ℝ) (by rwa [h0, Polynomial.leadingCoeff_zero] at hlc)
      have heq := strictMono_roots_eq hP0 hrf_mono hr0_mono hrf_eval (fun i => (hr0_prop i).2)
      rw [heq]; exact (hr0_prop j).1
    have hprev_sign := eval_sign_of_strictInterlaces_succ ih.2
      (by rw [hdl_prev.1, hdl_curr.1]; omega) hrf_mono hrf_eval j
    have hj : j.val < k + 3 - 2 := lt_of_lt_of_eq j.isLt hdl_curr.1
    have hexp : (B123Formula (k + 3)).natDegree - j.val =
        ((B123Formula (k + 2)).natDegree - j.val) + 1 := by
      have hc := hdl_curr.1; have hp := hdl_prev.1; omega
    have hpos1 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) + 2 := by positivity
    have hpos2 : (0 : ℝ) < 2 * ((k + 3 : ℕ) : ℝ) - 1 := by
      have : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 3 by omega)
      linarith
    have hpos3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) - 2 := by
      have : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 3 by omega)
      linarith
    have hpos4 : (0 : ℝ) < 2 * ((k + 3 : ℕ) : ℝ) + 1 := by positivity
    have hsq_pos : (0 : ℝ) < (1 - rf j) ^ 2 := sq_pos_of_pos (by linarith)
    have hmul_pos : 0 < (((k + 3 : ℕ) : ℝ) + 2) * (2 * ((k + 3 : ℕ) : ℝ) - 1) *
        ((-1 : ℝ) ^ ((B123Formula (k + 3)).natDegree - j.val) * (B123Formula (k + 4)).eval (rf j)) := by
      have hrew : (((k + 3 : ℕ) : ℝ) + 2) * (2 * ((k + 3 : ℕ) : ℝ) - 1) *
          ((-1 : ℝ) ^ ((B123Formula (k + 3)).natDegree - j.val) * (B123Formula (k + 4)).eval (rf j)) =
          (-1 : ℝ) ^ ((B123Formula (k + 3)).natDegree - j.val) *
          ((((k + 3 : ℕ) : ℝ) + 2) * (2 * ((k + 3 : ℕ) : ℝ) - 1) * (B123Formula (k + 4)).eval (rf j)) := by ring
      rw [hrew, hrec, hexp, pow_succ]
      have hrew2 : (-1 : ℝ) ^ ((B123Formula (k + 2)).natDegree - j.val) * (-1) *
          -((((k + 3 : ℕ) : ℝ) - 2) * (2 * ((k + 3 : ℕ) : ℝ) + 1) * (1 - rf j) ^ 2 *
            (B123Formula (k + 2)).eval (rf j)) =
          ((((k + 3 : ℕ) : ℝ) - 2) * (2 * ((k + 3 : ℕ) : ℝ) + 1) * (1 - rf j) ^ 2) *
          ((-1 : ℝ) ^ ((B123Formula (k + 2)).natDegree - j.val) * (B123Formula (k + 2)).eval (rf j)) := by ring
      rw [hrew2]
      exact mul_pos (mul_pos (mul_pos hpos3 hpos4) hsq_pos) hprev_sign
    exact pos_of_mul_pos_right hmul_pos (mul_pos hpos1 hpos2).le

theorem B123Formula_hasSimpleNegativeRoots (n : ℕ) : HasSimpleNegativeRoots (B123Formula n) := by
  match n with
  | 0 =>
    refine ⟨by simp [B123Formula], fun i => by simp [B123Formula] at i; exact Fin.elim0 i,
      fun i => by simp [B123Formula] at i; exact Fin.elim0 i,
      fun i => by simp [B123Formula] at i; exact Fin.elim0 i⟩
  | 1 =>
    refine ⟨by simp [B123Formula], fun i => by simp [B123Formula] at i; exact Fin.elim0 i,
      fun i => by simp [B123Formula] at i; exact Fin.elim0 i,
      fun i => by simp [B123Formula] at i; exact Fin.elim0 i⟩
  | 2 =>
    have hdl2 := B123Formula_deg_lc_eval0 (n := 2) le_rfl
    refine ⟨by rw [hdl2.2.1]; norm_num, fun i => absurd (lt_of_lt_of_eq i.isLt hdl2.1) (by omega),
      fun i => absurd (lt_of_lt_of_eq i.isLt hdl2.1) (by omega),
      fun i => absurd (lt_of_lt_of_eq i.isLt hdl2.1) (by omega)⟩
  | m + 3 => exact (B123Formula_simple_and_interlacing m).1

theorem B123Formula_strictInterlaces {n : ℕ} (hn : 2 ≤ n) :
    StrictInterlaces (B123Formula n) (B123Formula (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + m = m + 2 by omega, show m + 2 + 1 = m + 3 by omega]
  exact (B123Formula_simple_and_interlacing m).2

/-- Re-export of `RevCompInvarianceStatement` from `BigDescentCombinatorics`. -/
theorem revCompInvariance_proved_reexport : RevCompInvarianceStatement :=
  revCompInvariance_proved

end BigDescents
