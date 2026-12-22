/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GaleRyser.Realization

/-!
# Drop-Index Sufficiency for the Gale--Ryser Theorem

This module proves the Zverovich--Zverovich (1992) drop-index reduction for the Gale--Ryser
realizability criterion on `{0, 1}`-valued matrices with an antitone row-sum vector `r : Fin m → ℕ`:

1. **Drop indices (`Matrix.IsDropIndex`)**: a prefix length `k` satisfies `1 ≤ k ≤ m` and either
   `k = m` or `k < m` with a strict drop `r ⟨k, h⟩ < r ⟨k - 1, _⟩`.
2. **Discrete concavity and drop-index sufficiency
   (`Matrix.prefixSum_le_sum_min_of_drop_indices`)**: for antitone `r`, if
   `TauCeti.prefixSum k r ≤ ∑ j, min (c j) k` holds at every drop index `k`, then it holds for all
   `k ≤ m` by linear interpolation across each constant plateau of `r` and discrete concavity of
   `k ↦ min (c j) k`.
3. **Direct `sum_min` and Zverovich--Zverovich characterizations**:
   `Matrix.exists_isZeroOneValued_antitone_iff_sum_min`,
   `Matrix.exists_isZeroOneValued_antitone_iff_drop_indices`, and
   `Matrix.exists_monotoneLineSum_isZeroOneValued_iff_drop_indices`. Notice that explicit bounds
   `∀ j, c j ≤ m` are automatic from the `k = m` inequality (when `0 < m`) or `∑ i, r i = ∑ j, c j`
   (when `m = 0`).
4. **Concrete witnesses**: realizable witnesses on `Fin 3` and `Fin 4`, non-realizable drop-index
   obstruction on `Fin 3`, and boundary sharpness on `Fin 2` showing that `k = m` is essential.

## Main declarations

* `Matrix.IsDropIndex`, `Matrix.isDropIndex_def`, `Matrix.isDropIndex_iff`,
  `Matrix.isDropIndex_self_of_pos`, `Matrix.isDropIndex_iff_of_lt`
* `Matrix.prefixSum_le_sum_min_of_drop_indices`,
  `Matrix.prefixSum_le_prefixSum_conjugateTuple_of_drop_indices`
* `Matrix.exists_isZeroOneValued_antitone_iff_sum_min`,
  `Matrix.exists_isZeroOneValued_antitone_iff_drop_indices`,
  `Matrix.exists_monotoneLineSum_isZeroOneValued_iff_drop_indices`
* `Matrix.exists_realizable_dropIndices_fin3`, `Matrix.exists_realizable_dropIndices_fin4`,
  `Matrix.exists_nonrealizable_dropIndices_fin3`, `Matrix.exists_endpoint_dropIndex_sharp_fin2`

## References

* Péter L. Erdős, Gábor Lippner, Na'ama Nevo, Lajos Soukup, *P-stable degree sequence regions
  for bipartite and directed graphs*, arXiv:2610.35777 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Drop indices of a tuple -/

section DropIndices

/-- A prefix length `k` is a *drop index* of `r : Fin m → ℕ` if `1 ≤ k ≤ m` and either `k = m` or
`k < m` with a strict drop `r ⟨k, h⟩ < r ⟨k - 1, _⟩`. -/
def IsDropIndex {m : ℕ} (r : Fin m → ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ m ∧ (k = m ∨ ∃ h : k < m, r ⟨k, h⟩ < r ⟨k - 1, by omega⟩)

lemma isDropIndex_def {m : ℕ} (r : Fin m → ℕ) (k : ℕ) :
    IsDropIndex r k ↔
      1 ≤ k ∧ k ≤ m ∧ (k = m ∨ ∃ h : k < m, r ⟨k, h⟩ < r ⟨k - 1, by omega⟩) :=
  Iff.rfl

@[simp, grind =]
lemma isDropIndex_iff {m : ℕ} (r : Fin m → ℕ) (k : ℕ) :
    IsDropIndex r k ↔
      1 ≤ k ∧ k ≤ m ∧ (k = m ∨ ∃ h : k < m, r ⟨k, h⟩ < r ⟨k - 1, by omega⟩) :=
  Iff.rfl

/-- For a nonempty tuple (`0 < m`), the full length `m` is always a drop index. -/
theorem isDropIndex_self_of_pos {m : ℕ} {r : Fin m → ℕ} (hm : 0 < m) : IsDropIndex r m :=
  ⟨hm, le_rfl, Or.inl rfl⟩

/-- For `1 ≤ k < m`, `k` is a drop index of `r` if and only if `r ⟨k, hkm⟩ < r ⟨k - 1, _⟩`. -/
theorem isDropIndex_iff_of_lt {m : ℕ} {r : Fin m → ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    IsDropIndex r k ↔ r ⟨k, hkm⟩ < r ⟨k - 1, by omega⟩ := by
  simp only [isDropIndex_iff, hk1, hkm.le, hkm.ne, false_or, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hkm, h⟩⟩

end DropIndices

/-! ### 2. Discrete concavity and drop-index sufficiency -/

section DropIndexSufficiency

private lemma card_filter_lt_eq {m t : ℕ} (ht : t ≤ m) :
    (univ.filter fun i : Fin m ↦ i.val < t).card = t := by
  have hbij : (univ.filter fun i : Fin m ↦ i.val < t) = univ.map (Fin.castLEEmb ht) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

private lemma prefixSum_eq_add_mul_of_const_on_Ico {m a t b v : ℕ} {r : Fin m → ℕ}
    (hat : a ≤ t) (htb : t ≤ b) (hbm : b ≤ m)
    (hconst : ∀ i : Fin m, a ≤ i.val → i.val < b → r i = v) :
    TauCeti.prefixSum t r = TauCeti.prefixSum a r + (t - a) * v := by
  let A : Finset (Fin m) := univ.filter fun i : Fin m ↦ i.val < a
  let T : Finset (Fin m) := univ.filter fun i : Fin m ↦ i.val < t
  have hsub : A ⊆ T := fun i hi ↦ by
    simp only [A, T, mem_filter, mem_univ, true_and] at hi ⊢; omega
  have hsplit := Finset.sum_sdiff hsub (f := r)
  have hdiff_const : ∑ i ∈ T \ A, r i = ∑ _i ∈ T \ A, v := by
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [A, T, mem_sdiff, mem_filter, mem_univ, true_and] at hi
    exact hconst i (by omega) (hi.1.trans_le htb)
  have hcard_sdiff : (T \ A).card = t - a := by
    have hsum_card := card_sdiff_add_card_eq_card hsub
    have hA : A.card = a := card_filter_lt_eq (hat.trans (htb.trans hbm))
    have hT : T.card = t := card_filter_lt_eq (htb.trans hbm)
    omega
  rw [hdiff_const, sum_const, smul_eq_mul, hcard_sdiff] at hsplit
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, ← hsplit, add_comm]

private lemma nat_min_concave {x a k b : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    (b - k) * min x a + (k - a) * min x b ≤ (b - a) * min x k := by
  have hba : (b - k) + (k - a) = b - a := by omega
  rcases le_total x k with hxk | hkx
  · rw [min_eq_left hxk]
    calc (b - k) * min x a + (k - a) * min x b
        ≤ (b - k) * x + (k - a) * x :=
          add_le_add (Nat.mul_le_mul_left _ (min_le_left x a))
            (Nat.mul_le_mul_left _ (min_le_left x b))
      _ = (b - a) * x := by rw [← add_mul, hba]
  · rw [min_eq_right hkx, min_eq_right (hak.trans hkx)]
    calc (b - k) * a + (k - a) * min x b
        ≤ (b - k) * a + (k - a) * b :=
          add_le_add le_rfl (Nat.mul_le_mul_left _ (min_le_right x b))
      _ = (b - a) * k := by
          have hk_eq : a + (k - a) = k := by omega
          have hb_eq : k + (b - k) = b := by omega
          calc (b - k) * a + (k - a) * b
              = (b - k) * a + (k - a) * (k + (b - k)) := by
                  conv_lhs => rhs; rw [← hb_eq]
            _ = (b - k) * a + ((k - a) * k + (k - a) * (b - k)) := by rw [mul_add]
            _ = (b - k) * a + (b - k) * (k - a) + (k - a) * k := by
                rw [mul_comm (k - a) (b - k), add_comm ((k - a) * k), ← add_assoc]
            _ = (b - k) * k + (k - a) * k := by rw [← mul_add, hk_eq]
            _ = (b - a) * k := by rw [← add_mul, hba]

/-- **Discrete concavity / drop-index sufficiency**: for an antitone tuple `r : Fin m → ℕ` and any
`c : Fin n → ℕ`, if `TauCeti.prefixSum k r ≤ ∑ j, min (c j) k` holds at every drop index `k` of
`r`, then it holds for every `k ≤ m`. -/
theorem prefixSum_le_sum_min_of_drop_indices {m n : ℕ} {r : Fin m → ℕ} (hr : Antitone r)
    (c : Fin n → ℕ)
    (hdrop : ∀ k, IsDropIndex r k → TauCeti.prefixSum k r ≤ ∑ j : Fin n, min (c j) k) :
    ∀ k ≤ m, TauCeti.prefixSum k r ≤ ∑ j : Fin n, min (c j) k := by
  intro k hkm
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  set v : ℕ := r ⟨k - 1, by omega⟩
  set a : ℕ := (univ.filter fun i : Fin m ↦ v < r i).card
  set b : ℕ := (univ.filter fun i : Fin m ↦ v ≤ r i).card
  have ha_iff : ∀ i : Fin m, i.val < a ↔ v < r i := fun _ ↦
    Tuple.lt_card_gt_iff_apply_gt_of_antitone hr
  have hb_iff : ∀ i : Fin m, i.val < b ↔ v ≤ r i := fun _ ↦
    Tuple.lt_card_ge_iff_apply_ge_of_antitone hr
  have hak : a < k := by
    have hnot : ¬ (k - 1 < a) := fun hlt ↦ lt_irrefl v ((ha_iff ⟨k - 1, by omega⟩).mp hlt)
    omega
  have hkb : k ≤ b := by
    have hlt : k - 1 < b := (hb_iff ⟨k - 1, by omega⟩).mpr le_rfl
    omega
  have hbm : b ≤ m := by simpa using card_le_univ (univ.filter fun i : Fin m ↦ v ≤ r i)
  have ha_bound : TauCeti.prefixSum a r ≤ ∑ j : Fin n, min (c j) a := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · simp [ha0]
    · apply hdrop a
      refine ⟨hapos, by omega, Or.inr ⟨by omega, ?_⟩⟩
      have hhi : v < r ⟨a - 1, by omega⟩ :=
        (ha_iff ⟨a - 1, by omega⟩).mp (show (⟨a - 1, by omega⟩ : Fin m).val < a by dsimp; omega)
      have hlo : r ⟨a, by omega⟩ ≤ v := by
        have hnot := (ha_iff ⟨a, by omega⟩).not.mp (lt_irrefl a)
        omega
      exact lt_of_le_of_lt hlo hhi
  have hb_bound : TauCeti.prefixSum b r ≤ ∑ j : Fin n, min (c j) b := by
    apply hdrop b
    refine ⟨by omega, hbm, ?_⟩
    rcases eq_or_lt_of_le hbm with hbeq | hb_lt
    · exact Or.inl hbeq
    · refine Or.inr ⟨hb_lt, ?_⟩
      have hhi : v ≤ r ⟨b - 1, by omega⟩ :=
        (hb_iff ⟨b - 1, by omega⟩).mp (show (⟨b - 1, by omega⟩ : Fin m).val < b by dsimp; omega)
      have hlo : r ⟨b, hb_lt⟩ < v := by
        have hnot := (hb_iff ⟨b, hb_lt⟩).not.mp (lt_irrefl b)
        omega
      exact lt_of_lt_of_le hlo hhi
  have hconst : ∀ i : Fin m, a ≤ i.val → i.val < b → r i = v := fun i hai hib ↦ by
    have hge : v ≤ r i := (hb_iff i).mp hib
    have hle : r i ≤ v := by
      have hnot := (ha_iff i).not.mp (by omega : ¬ i.val < a)
      omega
    omega
  have hk_eq : TauCeti.prefixSum k r = TauCeti.prefixSum a r + (k - a) * v :=
    prefixSum_eq_add_mul_of_const_on_Ico (le_of_lt hak) hkb hbm hconst
  have hb_eq : TauCeti.prefixSum b r = TauCeti.prefixSum a r + (b - a) * v :=
    prefixSum_eq_add_mul_of_const_on_Ico (le_of_lt (lt_of_lt_of_le hak hkb)) le_rfl hbm hconst
  have hba : (b - k) + (k - a) = b - a := by omega
  have hinterp : (b - a) * TauCeti.prefixSum k r =
      (b - k) * TauCeti.prefixSum a r + (k - a) * TauCeti.prefixSum b r := by
    calc (b - a) * TauCeti.prefixSum k r
        = (b - a) * TauCeti.prefixSum a r + (b - a) * ((k - a) * v) := by
          rw [hk_eq, mul_add]
      _ = (b - k) * TauCeti.prefixSum a r + (k - a) * TauCeti.prefixSum a r +
            (k - a) * ((b - a) * v) := by
          rw [mul_left_comm (b - a) (k - a) v]
          congr 1
          rw [← hba, add_mul]
      _ = (b - k) * TauCeti.prefixSum a r +
            ((k - a) * TauCeti.prefixSum a r + (k - a) * ((b - a) * v)) := add_assoc _ _ _
      _ = (b - k) * TauCeti.prefixSum a r + (k - a) * TauCeti.prefixSum b r := by
          rw [← mul_add, hb_eq]
  have hmul : (b - a) * TauCeti.prefixSum k r ≤ (b - a) * ∑ j : Fin n, min (c j) k := by
    calc (b - a) * TauCeti.prefixSum k r
        = (b - k) * TauCeti.prefixSum a r + (k - a) * TauCeti.prefixSum b r := hinterp
      _ ≤ (b - k) * (∑ j : Fin n, min (c j) a) + (k - a) * (∑ j : Fin n, min (c j) b) :=
          add_le_add (Nat.mul_le_mul_left _ ha_bound) (Nat.mul_le_mul_left _ hb_bound)
      _ = ∑ j : Fin n, ((b - k) * min (c j) a + (k - a) * min (c j) b) := by
          simp only [mul_sum, sum_add_distrib]
      _ ≤ ∑ j : Fin n, (b - a) * min (c j) k :=
          sum_le_sum fun j _ ↦ nat_min_concave (le_of_lt hak) hkb
      _ = (b - a) * ∑ j : Fin n, min (c j) k := (mul_sum Finset.univ _ _).symm
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < b - a)

/-- **Conjugate-tuple drop-index sufficiency**: for an antitone tuple `r : Fin m → ℕ` and any
`c : Fin n → ℕ`, if `TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c)` holds at
every drop index `k` of `r`, then it holds for every `k ≤ m`. -/
theorem prefixSum_le_prefixSum_conjugateTuple_of_drop_indices {m n : ℕ} {r : Fin m → ℕ}
    (hr : Antitone r) (c : Fin n → ℕ)
    (hdrop : ∀ k, IsDropIndex r k →
      TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c)) :
    ∀ k ≤ m, TauCeti.prefixSum k r ≤ TauCeti.prefixSum k (conjugateTuple m c) := by
  intro k hk
  have hsum_min : ∀ k', IsDropIndex r k' →
      TauCeti.prefixSum k' r ≤ ∑ j : Fin n, min (c j) k' := by
    intro k' hk'
    have hle := hdrop k' hk'
    rw [prefixSum_conjugateTuple_eq_sum_min c hk'.2.1] at hle
    simpa only [min_comm] using hle
  have hle := prefixSum_le_sum_min_of_drop_indices hr c hsum_min k hk
  rw [prefixSum_conjugateTuple_eq_sum_min c hk]
  simpa only [min_comm] using hle

end DropIndexSufficiency

/-! ### 3. Direct `sum_min` and Zverovich--Zverovich Gale--Ryser theorems -/

section ZverovichTheorems

/-- **Gale--Ryser theorem (direct `sum_min` form)**: when `r : Fin m → ℕ` is antitone, a
`{0, 1}`-valued `m × n` matrix with row sums `r` and column sums `c` exists if and only if
`TauCeti.prefixSum k r ≤ ∑ j, min (c j) k` for every `1 ≤ k ≤ m` and `∑ i, r i = ∑ j, c j`. -/
theorem exists_isZeroOneValued_antitone_iff_sum_min {m n : ℕ} {r : Fin m → ℕ}
    (hr : Antitone r) (c : Fin n → ℕ) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c) ↔
      (∀ k, 1 ≤ k → k ≤ m → TauCeti.prefixSum k r ≤ ∑ j : Fin n, min (c j) k) ∧
        ∑ i, r i = ∑ j, c j := by
  rw [exists_isZeroOneValued_antitone_iff hr c]
  constructor
  · rintro ⟨_, hpref, hsum⟩
    refine ⟨fun k _ hk ↦ ?_, hsum⟩
    have hle := hpref k hk
    rw [prefixSum_conjugateTuple_eq_sum_min c hk] at hle
    simpa only [min_comm] using hle
  · rintro ⟨hmin, hsum⟩
    have hc : ∀ j, c j ≤ m := by
      intro j
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hc0 : ∑ j' : Fin n, c j' = 0 := by simpa using hsum.symm
        have hle := single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
        omega
      · by_contra hgt
        have hcm : m < c j := by omega
        have hm_le := hmin m hmpos le_rfl
        rw [TauCeti.prefixSum_of_le le_rfl r, hsum] at hm_le
        have hlt : ∑ j' : Fin n, min (c j') m < ∑ j' : Fin n, c j' := by
          refine sum_lt_sum (fun j' _ ↦ min_le_left _ _) ⟨j, mem_univ j, ?_⟩
          rw [min_eq_right hcm.le]
          exact hcm
        omega
    refine ⟨hc, fun k hk ↦ ?_, hsum⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · rw [prefixSum_conjugateTuple_eq_sum_min c hk]
      simpa only [min_comm] using hmin k hkpos hk

/-- **Zverovich--Zverovich theorem (drop-index reduction for Gale--Ryser)**: when `r : Fin m → ℕ`
is antitone, a `{0, 1}`-valued `m × n` matrix with row sums `r` and column sums `c` exists if and
only if `TauCeti.prefixSum k r ≤ ∑ j, min (c j) k` holds at every drop index `k` of `r` and
`∑ i, r i = ∑ j, c j`. -/
theorem exists_isZeroOneValued_antitone_iff_drop_indices {m n : ℕ} {r : Fin m → ℕ}
    (hr : Antitone r) (c : Fin n → ℕ) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c) ↔
      (∀ k, IsDropIndex r k → TauCeti.prefixSum k r ≤ ∑ j : Fin n, min (c j) k) ∧
        ∑ i, r i = ∑ j, c j := by
  rw [exists_isZeroOneValued_antitone_iff_sum_min hr c]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h k hk ↦ h k hk.1 hk.2.1,
    fun h k _ hkm ↦ prefixSum_le_sum_min_of_drop_indices hr c h k hkm⟩

/-- **Zverovich--Zverovich theorem (monotone line-sum form)**: when both `r : Fin m → ℕ` and
`c : Fin n → ℕ` are antitone, a `{0, 1}`-valued `m × n` matrix with monotone line sums
`A.rowSum = r` and `A.colSum = c` exists if and only if
`TauCeti.prefixSum k r ≤ ∑ j, min (c j) k` holds at every drop index `k` of `r` and
`∑ i, r i = ∑ j, c j`. -/
theorem exists_monotoneLineSum_isZeroOneValued_iff_drop_indices {m n : ℕ} {r : Fin m → ℕ}
    {c : Fin n → ℕ} (hr : Antitone r) (hc : Antitone c) :
    (∃ A : Matrix (Fin m) (Fin n) ℕ,
        A.IsZeroOneValued ∧ A.IsMonotoneLineSum ∧ A.rowSum = r ∧ A.colSum = c) ↔
      (∀ k, IsDropIndex r k → TauCeti.prefixSum k r ≤ ∑ j : Fin n, min (c j) k) ∧
        ∑ i, r i = ∑ j, c j := by
  rw [← exists_isZeroOneValued_antitone_iff_drop_indices hr c]
  constructor
  · rintro ⟨A, hA, _, hrow, hcol⟩; exact ⟨A, hA, hrow, hcol⟩
  · rintro ⟨A, hA, hrow, hcol⟩
    exact ⟨A, hA, by rw [isMonotoneLineSum_iff, hrow, hcol]; exact ⟨hr, hc⟩, hrow, hcol⟩

end ZverovichTheorems

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- Concrete realizable witness on `Fin 3 × Fin 3`: for `r = c = ![2, 2, 1]`, `k = 1` is not a
drop index, only `k = 2` and `k = 3` are drop indices, and realizability follows directly from
`exists_isZeroOneValued_antitone_iff_drop_indices`. -/
theorem exists_realizable_dropIndices_fin3 :
    let r : Fin 3 → ℕ := ![2, 2, 1]
    let c : Fin 3 → ℕ := ![2, 2, 1]
    ¬ IsDropIndex r 1 ∧ IsDropIndex r 2 ∧ IsDropIndex r 3 ∧
      ∃ A : Matrix (Fin 3) (Fin 3) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c := by
  have hr : Antitone (![2, 2, 1] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨?_, ?_, isDropIndex_self_of_pos (by omega), ?_⟩
  · rw [isDropIndex_iff_of_lt (by omega) (by omega)]; simp
  · rw [isDropIndex_iff_of_lt (by omega) (by omega)]; simp
  · rw [exists_isZeroOneValued_antitone_iff_drop_indices hr]
    refine ⟨fun k hk ↦ ?_, by simp [Fin.sum_univ_three]⟩
    have hle : k ≤ 3 := hk.2.1
    have h1 : 1 ≤ k := hk.1
    interval_cases k <;>
      simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three] at hk ⊢

/-- Concrete realizable witness on `Fin 4 × Fin 4`: for `r = ![3, 3, 2, 2]` and `c = ![4, 2, 2, 2]`,
neither `k = 1` nor `k = 3` is a drop index, only `k = 2` and `k = 4` are drop indices, and
realizability follows from `exists_isZeroOneValued_antitone_iff_drop_indices`. -/
theorem exists_realizable_dropIndices_fin4 :
    let r : Fin 4 → ℕ := ![3, 3, 2, 2]
    let c : Fin 4 → ℕ := ![4, 2, 2, 2]
    ¬ IsDropIndex r 1 ∧ IsDropIndex r 2 ∧ ¬ IsDropIndex r 3 ∧ IsDropIndex r 4 ∧
      ∃ A : Matrix (Fin 4) (Fin 4) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c := by
  have hr : Antitone (![3, 3, 2, 2] : Fin 4 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨?_, ?_, ?_, isDropIndex_self_of_pos (by omega), ?_⟩
  · rw [isDropIndex_iff_of_lt (by omega) (by omega)]; simp
  · rw [isDropIndex_iff_of_lt (by omega) (by omega)]; simp
  · rw [isDropIndex_iff_of_lt (by omega) (by omega)]; simp
  · rw [exists_isZeroOneValued_antitone_iff_drop_indices hr]
    refine ⟨fun k hk ↦ ?_, by simp [Fin.sum_univ_four]⟩
    have hle : k ≤ 4 := hk.2.1
    have h1 : 1 ≤ k := hk.1
    interval_cases k <;>
      simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_four] at hk ⊢

/-- Concrete non-realizable witness on `Fin 3 × Fin 3`: `(3, 2, 0)` and `(3, 1, 1)` are antitone
with equal total sum `5`, yet no `{0, 1}`-matrix realizes them because the drop index `k = 2`
fails the inequality `5 ≤ 4`. -/
theorem exists_nonrealizable_dropIndices_fin3 :
    let r : Fin 3 → ℕ := ![3, 2, 0]
    let c : Fin 3 → ℕ := ![3, 1, 1]
    Antitone r ∧ Antitone c ∧ (∑ i, r i = ∑ j, c j) ∧ IsDropIndex r 2 ∧
      ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c := by
  have hr : Antitone (![3, 2, 0] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hc : Antitone (![3, 1, 1] : Fin 3 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hr, hc, by simp [Fin.sum_univ_three], ?_, ?_⟩
  · rw [isDropIndex_iff_of_lt (by omega) (by omega)]; simp
  · rw [exists_isZeroOneValued_antitone_iff_drop_indices hr]
    intro h
    have hdrop2 : IsDropIndex (![3, 2, 0] : Fin 3 → ℕ) 2 := by
      rw [isDropIndex_iff_of_lt (by omega) (by omega)]; simp
    have h2 := h.1 2 hdrop2
    simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three] at h2

/-- Endpoint sharpness witness on `Fin 2 × Fin 2`: `r = ![2, 2]` and `c = ![3, 1]` are antitone
with equal total sum `4` and have no strict drop below `2`, yet no `{0, 1}`-matrix realizes them
because the endpoint drop index `k = 2` fails `4 ≤ 3`. -/
theorem exists_endpoint_dropIndex_sharp_fin2 :
    let r : Fin 2 → ℕ := ![2, 2]
    let c : Fin 2 → ℕ := ![3, 1]
    Antitone r ∧ Antitone c ∧ (∑ i, r i = ∑ j, c j) ∧
      (∀ k, 1 ≤ k → k < 2 → ¬ ∃ h : k < 2, r ⟨k, h⟩ < r ⟨k - 1, by omega⟩) ∧
      IsDropIndex r 2 ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℕ, A.IsZeroOneValued ∧ A.rowSum = r ∧ A.colSum = c := by
  have hr : Antitone (![2, 2] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hc : Antitone (![3, 1] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hr, hc, by simp [Fin.sum_univ_two], ?_, isDropIndex_self_of_pos (by omega), ?_⟩
  · intro k hk1 hk2 ⟨_, hlt⟩
    interval_cases k
    simp at hlt
  · rw [exists_isZeroOneValued_antitone_iff_drop_indices hr]
    intro h
    have h2 := h.1 2 (isDropIndex_self_of_pos (by omega))
    simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two] at h2

end Witnesses

end Matrix
