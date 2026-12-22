module

public import PaperLib.Combinatorics.MatchingEnumeration.Bregman

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

/-!
# Strict Log-Concavity of Brégman Weights and Brégman–Minc Equality

This module establishes the discrete strict log-concavity of the Brégman weight function
`Real.bregmanWeight`, the balanced-degree optimality inequality for products of Brégman weights,
and the complete characterization of equality in the Brégman–Minc theorem for finite relations and
`{0, 1}`-matrices, together with the resulting block-size divisibility and permutation-equivalence
uniqueness theorem for rectangular `{0, 1}`-matrices with positive permanent.

## Main declarations

- `Real.bregmanWeight_strict_log_concave`: strict discrete log-concavity
  `bregmanWeight (m + t) * bregmanWeight (m - 1) < bregmanWeight (m + t - 1) * bregmanWeight m`
  for `m ≥ 2` and `t ≥ 1`.
- `Real.prod_bregmanWeight_le_balanced`, `Real.prod_bregmanWeight_eq_balanced_iff`: for a
  positive degree sequence with sum in `[k * n, (k + 1) * n]` (`k ≥ 1`), the product of Brégman
  weights is maximized uniquely when every degree lies in `{k, k + 1}`.
- `Equiv.card_subtype_eq_prod_bregmanWeight_iff`: a relation `R : α → β → Prop` admitting at least
  one valid bijection achieves equality in the Brégman–Minc bound if and only if `R` is rectangular
  (`R a₁ b₁ → R a₂ b₁ → R a₁ b₂ → R a₂ b₂`).
- `Matrix.nat_permanent_eq_prod_bregmanWeight_iff`,
  `Matrix.int_permanent_eq_prod_bregmanWeight_iff`: equality in the Brégman–Minc permanent bound
  for `{0, 1}`-matrices over `ℕ` and `ℤ` with positive permanent.
- `Matrix.dvd_card_filter_rowSupportCard_of_rectangular`: every block size `d` divides the number
  of rows of row-support cardinality `d` in a rectangular `{0, 1}`-matrix with positive permanent.
- `Matrix.exists_submatrix_eq_of_rectangular_of_rowSupportCard_eq`: two rectangular `{0, 1}`-
  matrices with positive permanent and identical row-support-cardinality distributions are
  permutation equivalent (`M₂ = M₁.submatrix e₁ e₂`).

## References

* Tingzeng Wu, Xiangshuai Dong, Huazhong Lü, *Brualdi-Goldwasser-Michael problem for maximum
  permanents of {\rm(0,1)}-matrices*, arXiv:2502.12787 (2025) (source licensed under CC BY 4.0).
-/

public section

open Equiv Finset

namespace Real

section StrictLogConcavity

private noncomputable def bregmanLogDiff (m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) + 1) * Real.log m - (m : ℝ) * ((m : ℝ) - 1) * Real.log ((m : ℝ) + 1) -
    2 * Real.log (m.factorial : ℝ)

private lemma bregmanLogDiff_pos {m : ℕ} (hm : 2 ≤ m) : 0 < bregmanLogDiff m := by
  induction m, hm using Nat.le_induction with
  | base =>
    unfold bregmanLogDiff
    have hlog34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by positivity) (by norm_num)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Nat.factorial_two]; norm_num; linarith
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have hfac : Real.log ((m + 1).factorial : ℝ) =
        Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul hm1_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
    have hstep : bregmanLogDiff (m + 1) - bregmanLogDiff m =
        (m : ℝ) * ((m : ℝ) + 1) *
          (2 * Real.log ((m : ℝ) + 1) - Real.log ((m : ℝ) + 2) - Real.log m) := by
      unfold bregmanLogDiff
      rw [hfac, Nat.cast_add, Nat.cast_one]
      have h2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [h2]; ring
    have hlog_pos : 0 < 2 * Real.log ((m : ℝ) + 1) - Real.log ((m : ℝ) + 2) - Real.log m := by
      have h1 : 2 * Real.log ((m : ℝ) + 1) = Real.log (((m : ℝ) + 1) ^ 2) := by
        rw [Real.log_pow]; norm_num
      have h2 : Real.log ((m : ℝ) + 2) + Real.log m = Real.log (((m : ℝ) + 2) * m) :=
        (Real.log_mul hm2_pos.ne' hm_pos.ne').symm
      have hlt : Real.log (((m : ℝ) + 2) * m) < Real.log (((m : ℝ) + 1) ^ 2) :=
        Real.log_lt_log (by positivity) (by nlinarith)
      linarith
    have hdiff_pos : 0 < bregmanLogDiff (m + 1) - bregmanLogDiff m := by
      rw [hstep]; positivity
    linarith

private lemma log_bregmanWeight_succ_sub_lt {m : ℕ} (hm : 2 ≤ m) :
    Real.log (bregmanWeight (m + 1)) - Real.log (bregmanWeight m) <
      Real.log (bregmanWeight m) - Real.log (bregmanWeight (m - 1)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmp_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [log_bregmanWeight_of_pos (by omega : 0 < m + 1),
    log_bregmanWeight_of_pos (by omega : 0 < m),
    log_bregmanWeight_of_pos (by omega : 0 < m - 1)]
  have hfac_succ : Real.log ((m + 1).factorial : ℝ) =
      Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hm1_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
  have hfac_pred : Real.log ((m - 1).factorial : ℝ) =
      Real.log (m.factorial : ℝ) - Real.log m := by
    have h := Nat.mul_factorial_pred (by omega : m ≠ 0)
    have h' : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by exact_mod_cast h.symm
    rw [h', Real.log_mul hm_pos.ne' (Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))).ne']
    ring
  have hcast_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hcast_add : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  rw [hfac_succ, hfac_pred, hcast_sub, hcast_add]
  have hdiff : (Real.log (m.factorial : ℝ) / m - (Real.log (m.factorial : ℝ) - Real.log m) /
        ((m : ℝ) - 1)) -
      ((Real.log ((m : ℝ) + 1) + Real.log (m.factorial : ℝ)) / ((m : ℝ) + 1) -
        Real.log (m.factorial : ℝ) / m) =
      bregmanLogDiff m / ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) - 1)) := by
    unfold bregmanLogDiff
    field_simp [hm_pos.ne', hm1_pos.ne', hmp_pos.ne']
    ring
  have hpos : 0 < bregmanLogDiff m / ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) - 1)) :=
    div_pos (bregmanLogDiff_pos hm) (by positivity)
  linarith

/-- **Strict discrete log-concavity of the Brégman weight**: for all `m ≥ 2` and `t ≥ 1`,
`bregmanWeight (m + t) * bregmanWeight (m - 1) < bregmanWeight (m + t - 1) * bregmanWeight m`. -/
theorem bregmanWeight_strict_log_concave {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) :
    bregmanWeight (m + t) * bregmanWeight (m - 1) <
      bregmanWeight (m + t - 1) * bregmanWeight m := by
  have hlog : Real.log (bregmanWeight (m + t)) - Real.log (bregmanWeight (m + t - 1)) <
      Real.log (bregmanWeight m) - Real.log (bregmanWeight (m - 1)) := by
    induction t, ht using Nat.le_induction with
    | base => simpa using log_bregmanWeight_succ_sub_lt hm
    | succ t ht ih =>
      have hstep := log_bregmanWeight_succ_sub_lt (by omega : 2 ≤ m + t)
      have h1 : m + (t + 1) - 1 = m + t := by omega
      have h2 : m + t + 1 = m + (t + 1) := by omega
      rw [h1, ← h2]
      exact lt_trans hstep ih
  have hpos1 : 0 < bregmanWeight (m + t) := bregmanWeight_pos (by omega)
  have hpos2 : 0 < bregmanWeight (m - 1) := bregmanWeight_pos (by omega)
  have hpos3 : 0 < bregmanWeight (m + t - 1) := bregmanWeight_pos (by omega)
  have hpos4 : 0 < bregmanWeight m := bregmanWeight_pos (by omega)
  rw [← Real.log_lt_log_iff (mul_pos hpos1 hpos2) (mul_pos hpos3 hpos4),
    Real.log_mul hpos1.ne' hpos2.ne', Real.log_mul hpos3.ne' hpos4.ne']
  linarith

private lemma prod_bregmanWeight_eq_balanced_of_mem {ι : Type*} [Fintype ι] (r : ι → ℕ) {k : ℕ}
    (hbal : ∀ i, r i = k ∨ r i = k + 1) :
    ∏ i, bregmanWeight (r i) =
      bregmanWeight (k + 1) ^ (∑ i, r i - k * Fintype.card ι) *
        bregmanWeight k ^ ((k + 1) * Fintype.card ι - ∑ i, r i) := by
  classical
  let A := univ.filter fun i : ι ↦ r i = k + 1
  let B := univ.filter fun i : ι ↦ r i = k
  have hdisj : Disjoint A B := by
    rw [disjoint_filter]; intro i _ h1 h2; omega
  have hunion : A ∪ B = univ := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, A, B]
    exact (hbal i).symm
  have hcard : A.card + B.card = Fintype.card ι := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hsum : ∑ i, r i = A.card * (k + 1) + B.card * k := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A, r i = A.card * (k + 1) := by
      rw [sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2, sum_const, smul_eq_mul]
    have hB : ∑ i ∈ B, r i = B.card * k := by
      rw [sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2, sum_const, smul_eq_mul]
    rw [hA, hB]
  have hsum' : ∑ i, r i = k * Fintype.card ι + A.card := by
    rw [hsum, ← hcard]; ring
  have hsum'' : (k + 1) * Fintype.card ι = k * Fintype.card ι + A.card + B.card := by
    rw [← hcard]; ring
  have hAcard : A.card = ∑ i, r i - k * Fintype.card ι := by omega
  have hBcard : B.card = (k + 1) * Fintype.card ι - ∑ i, r i := by omega
  conv_lhs => rw [← hunion]
  rw [prod_union hdisj,
    prod_congr rfl fun i hi ↦ congrArg bregmanWeight (mem_filter.mp hi).2,
    prod_congr rfl fun i hi ↦ congrArg bregmanWeight (mem_filter.mp hi).2,
    prod_const, prod_const, hAcard, hBcard]

private lemma exists_gap_two_of_not_balanced {ι : Type*} [Fintype ι] (r : ι → ℕ) {k : ℕ}
    (hk : 1 ≤ k) (hlo : k * Fintype.card ι ≤ ∑ i, r i)
    (hhi : ∑ i, r i ≤ (k + 1) * Fintype.card ι)
    (hnb : ¬ ∀ i, r i = k ∨ r i = k + 1) :
    ∃ i j : ι, r j + 2 ≤ r i := by
  push Not at hnb
  rcases hnb with ⟨i₀, hne1, hne2⟩
  by_cases hle : r i₀ ≤ k - 1
  · have hlt : r i₀ < k := Nat.lt_of_le_pred hk hle
    have : ∃ i : ι, k + 1 ≤ r i := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ i : ι, r i < ∑ _i : ι, k :=
        sum_lt_sum (fun i _ ↦ Nat.lt_succ_iff.mp (hall i)) ⟨i₀, mem_univ i₀, hlt⟩
      rw [sum_const, card_univ, smul_eq_mul, mul_comm] at hsum_lt
      omega
    rcases this with ⟨i, hi⟩
    exact ⟨i, i₀, by omega⟩
  · have hge2 : k + 2 ≤ r i₀ := by omega
    have : ∃ j : ι, r j ≤ k := by
      by_contra hall
      push Not at hall
      have hsum_gt : ∑ _j : ι, (k + 1) < ∑ j : ι, r j :=
        sum_lt_sum (fun j _ ↦ hall j) ⟨i₀, mem_univ i₀, by omega⟩
      rw [sum_const, card_univ, smul_eq_mul, mul_comm] at hsum_gt
      omega
    rcases this with ⟨j, hj⟩
    exact ⟨i₀, j, by omega⟩

private lemma prod_bregmanWeight_lt_balanced_of_not_mem {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : 1 ≤ k) :
    ∀ S : ℕ, ∀ r : ι → ℕ, (∑ i, (r i) ^ 2 = S) → (∀ i, 0 < r i) →
      k * Fintype.card ι ≤ ∑ i, r i → ∑ i, r i ≤ (k + 1) * Fintype.card ι →
      (¬ ∀ i, r i = k ∨ r i = k + 1) →
      ∏ i, bregmanWeight (r i) <
        bregmanWeight (k + 1) ^ (∑ i, r i - k * Fintype.card ι) *
          bregmanWeight k ^ ((k + 1) * Fintype.card ι - ∑ i, r i) := by
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro r hS hr hlo hhi hnb
    classical
    obtain ⟨i, j, hij⟩ := exists_gap_two_of_not_balanced r hk hlo hhi hnb
    have hne : i ≠ j := fun h ↦ by subst h; omega
    let r' : ι → ℕ := Function.update (Function.update r i (r i - 1)) j (r j + 1)
    have hr'_i : r' i = r i - 1 := by simp [r', Function.update_of_ne hne]
    have hr'_j : r' j = r j + 1 := by simp [r']
    have hr'_other : ∀ l, l ≠ i → l ≠ j → r' l = r l := fun l hli hlj ↦ by
      simp [r', Function.update_of_ne hlj, Function.update_of_ne hli]
    have hr'_pos : ∀ l, 0 < r' l := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; rw [hr'_j]; omega
      · by_cases hli : l = i
        · subst hli; rw [hr'_i]; have := hr j; omega
        · rw [hr'_other l hli hlj]; exact hr l
    let rest : Finset ι := (univ.erase i).erase j
    have hj_mem : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm, mem_univ j⟩
    have hsum_eq : ∑ l, r' l = ∑ l, r l := by
      have h1 : ∑ l, r' l = r' j + (r' i + ∑ l ∈ rest, r' l) := by
        rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj_mem]; ring
      have h2 : ∑ l, r l = r j + (r i + ∑ l ∈ rest, r l) := by
        rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj_mem]; ring
      have h3 : ∑ l ∈ rest, r' l = ∑ l ∈ rest, r l := sum_congr rfl fun l hl ↦ by
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_of_mem_erase hl)).1
        exact hr'_other l hli hlj
      rw [h1, h2, h3, hr'_i, hr'_j]; omega
    have hsq_lt : ∑ l, (r' l) ^ 2 < S := by
      rw [← hS]
      have h1 : ∑ l, (r' l) ^ 2 = (r' j) ^ 2 + ((r' i) ^ 2 + ∑ l ∈ rest, (r' l) ^ 2) := by
        rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj_mem]; ring
      have h2 : ∑ l, (r l) ^ 2 = (r j) ^ 2 + ((r i) ^ 2 + ∑ l ∈ rest, (r l) ^ 2) := by
        rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj_mem]; ring
      have h3 : ∑ l ∈ rest, (r' l) ^ 2 = ∑ l ∈ rest, (r l) ^ 2 := sum_congr rfl fun l hl ↦ by
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_of_mem_erase hl)).1
        rw [hr'_other l hli hlj]
      rw [h1, h2, h3, hr'_i, hr'_j]
      have hsq2 : (r j + 1) ^ 2 + (r i - 1) ^ 2 < (r j) ^ 2 + (r i) ^ 2 := by
        zify [show 1 ≤ r i by omega]; nlinarith
      omega
    have hprod_lt : ∏ l, bregmanWeight (r l) < ∏ l, bregmanWeight (r' l) := by
      have h1 : ∏ l, bregmanWeight (r l) =
          (bregmanWeight (r i) * bregmanWeight (r j)) * ∏ l ∈ rest, bregmanWeight (r l) := by
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj_mem]; ring
      have h2 : ∏ l, bregmanWeight (r' l) =
          (bregmanWeight (r' i) * bregmanWeight (r' j)) * ∏ l ∈ rest, bregmanWeight (r' l) := by
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj_mem]; ring
      have h3 : ∏ l ∈ rest, bregmanWeight (r' l) = ∏ l ∈ rest, bregmanWeight (r l) :=
        prod_congr rfl fun l hl ↦ by
          have hlj : l ≠ j := (mem_erase.mp hl).1
          have hli : l ≠ i := (mem_erase.mp (mem_of_mem_erase hl)).1
          rw [hr'_other l hli hlj]
      have hrest_pos : 0 < ∏ l ∈ rest, bregmanWeight (r l) :=
        prod_pos fun l _ ↦ bregmanWeight_pos (hr l)
      have hpair_lt : bregmanWeight (r i) * bregmanWeight (r j) <
          bregmanWeight (r' i) * bregmanWeight (r' j) := by
        rw [hr'_i, hr'_j]
        have hconc := bregmanWeight_strict_log_concave
          (m := r j + 1) (t := r i - (r j + 1)) (by have := hr j; omega) (by omega)
        have hm1 : r j + 1 + (r i - (r j + 1)) = r i := by omega
        have hm2 : r j + 1 - 1 = r j := by omega
        rwa [hm1, hm2] at hconc
      rw [h1, h2, h3]
      exact mul_lt_mul_of_pos_right hpair_lt hrest_pos
    rw [← hsum_eq]
    by_cases hbal' : ∀ l, r' l = k ∨ r' l = k + 1
    · rwa [← prod_bregmanWeight_eq_balanced_of_mem r' hbal']
    · exact lt_trans hprod_lt
        (ih _ hsq_lt r' rfl hr'_pos (hsum_eq.symm ▸ hlo) (hsum_eq.symm ▸ hhi) hbal')

/-- **Balanced-degree Brégman product inequality**: among positive degree sequences
`r : ι → ℕ` whose sum lies in `[k * |ι|, (k + 1) * |ι|]` (`k ≥ 1`), the product
`∏ i, bregmanWeight (r i)` is bounded above by the balanced product with degrees in `{k, k + 1}`. -/
theorem prod_bregmanWeight_le_balanced {ι : Type*} [Fintype ι] (r : ι → ℕ) {k : ℕ}
    (hk : 1 ≤ k) (hr : ∀ i, 0 < r i)
    (hlo : k * Fintype.card ι ≤ ∑ i, r i)
    (hhi : ∑ i, r i ≤ (k + 1) * Fintype.card ι) :
    ∏ i, bregmanWeight (r i) ≤
      bregmanWeight (k + 1) ^ (∑ i, r i - k * Fintype.card ι) *
        bregmanWeight k ^ ((k + 1) * Fintype.card ι - ∑ i, r i) := by
  by_cases hbal : ∀ i, r i = k ∨ r i = k + 1
  · exact le_of_eq (prod_bregmanWeight_eq_balanced_of_mem r hbal)
  · exact le_of_lt (prod_bregmanWeight_lt_balanced_of_not_mem hk _ r rfl hr hlo hhi hbal)

/-- **Balanced-degree Brégman product equality characterization**: under the hypotheses of
`Real.prod_bregmanWeight_le_balanced`, equality holds if and only if every `r i` lies in
`{k, k + 1}`. -/
theorem prod_bregmanWeight_eq_balanced_iff {ι : Type*} [Fintype ι] (r : ι → ℕ) {k : ℕ}
    (hk : 1 ≤ k) (hr : ∀ i, 0 < r i)
    (hlo : k * Fintype.card ι ≤ ∑ i, r i)
    (hhi : ∑ i, r i ≤ (k + 1) * Fintype.card ι) :
    ∏ i, bregmanWeight (r i) =
        bregmanWeight (k + 1) ^ (∑ i, r i - k * Fintype.card ι) *
          bregmanWeight k ^ ((k + 1) * Fintype.card ι - ∑ i, r i) ↔
      ∀ i, r i = k ∨ r i = k + 1 := by
  refine ⟨fun heq ↦ ?_, prod_bregmanWeight_eq_balanced_of_mem r⟩
  by_contra hnb
  exact (prod_bregmanWeight_lt_balanced_of_not_mem hk _ r rfl hr hlo hhi hnb).ne heq

end StrictLogConcavity

end Real

section RadhakrishnanEqualityCore

private lemma eq_of_prod_eq_of_le {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hfpos : ∀ x ∈ s, 0 < f x) (hle : ∀ x ∈ s, f x ≤ g x)
    (heq : ∏ x ∈ s, f x = ∏ x ∈ s, g x) : ∀ x ∈ s, f x = g x := by
  classical
  intro x hx
  by_contra hne
  have hlt : f x < g x := lt_of_le_of_ne (hle x hx) hne
  have hrest_pos : 0 < ∏ y ∈ s.erase x, f y :=
    prod_pos fun y hy ↦ hfpos y (mem_of_mem_erase hy)
  have hrest_le : ∏ y ∈ s.erase x, f y ≤ ∏ y ∈ s.erase x, g y :=
    prod_le_prod₀ (fun y hy ↦ (hfpos y (mem_of_mem_erase hy)).le)
      (fun y hy ↦ hle y (mem_of_mem_erase hy))
  have hprod_lt : ∏ y ∈ s, f y < ∏ y ∈ s, g y := by
    rw [← mul_prod_erase s f hx, ← mul_prod_erase s g hx]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hrest_pos)
      (mul_le_mul_of_nonneg_left hrest_le (lt_trans (hfpos x hx) hlt).le)
  exact hprod_lt.ne heq

private lemma card_pow_card_le_image_card_pow_mul_prod_fiber {α β : Type*} [DecidableEq β]
    (T : Finset α) (f : α → β) :
    (T.card : ℝ) ^ T.card ≤ ((T.image f).card : ℝ) ^ T.card *
      ∏ b ∈ T.image f, ((T.filter fun s ↦ f s = b).card : ℝ) ^
        (T.filter fun s ↦ f s = b).card := by
  by_cases hT : T.Nonempty
  · let B := T.image f
    let c : β → ℕ := fun b ↦ (T.filter fun s ↦ f s = b).card
    have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr hT)
    have hcpos : ∀ b ∈ B, (0 : ℝ) < c b := fun b hb ↦ by
      rcases mem_image.mp hb with ⟨s, hs, rfl⟩
      exact Nat.cast_pos.mpr (card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, rfl⟩⟩)
    have hsum : ∑ b ∈ B, (c b : ℝ) = T.card := by exact_mod_cast (card_eq_sum_card_image f T).symm
    let w : β → ℝ := fun b ↦ (c b : ℝ) / (T.card : ℝ)
    let z : β → ℝ := fun b ↦ ((c b : ℝ))⁻¹
    have hamgm := Real.geom_mean_le_arith_mean_weighted B w z (fun _ _ ↦ by positivity)
      (by rw [← sum_div, hsum, div_self hTpos.ne']) (fun _ _ ↦ by positivity)
    have hrhs : ∑ b ∈ B, w b * z b = (B.card : ℝ) / (T.card : ℝ) := by
      calc ∑ b ∈ B, w b * z b = ∑ _b ∈ B, (T.card : ℝ)⁻¹ := sum_congr rfl fun b hb ↦ by
              dsimp [w, z]
              rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (hcpos b hb).ne', one_mul]
        _ = (B.card : ℝ) / (T.card : ℝ) := by simp [div_eq_mul_inv]
    have hpow := pow_le_pow_left₀
      (prod_nonneg fun b _ ↦ Real.rpow_nonneg (by positivity : 0 ≤ z b) _) (hrhs ▸ hamgm) T.card
    have hlhs : (∏ b ∈ B, z b ^ w b) ^ T.card = (∏ b ∈ B, (c b : ℝ) ^ c b)⁻¹ := by
      rw [← prod_pow, ← prod_inv_distrib]
      refine prod_congr rfl fun b _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      dsimp [w, z]; rw [div_mul_cancel₀ _ hTpos.ne', Real.rpow_natCast, inv_pow]
    rwa [hlhs, div_pow, inv_eq_one_div,
      div_le_div_iff₀ (prod_pos fun b hb ↦ pow_pos (hcpos b hb) _) (pow_pos hTpos _),
      one_mul] at hpow
  · rw [not_nonempty_iff_eq_empty.mp hT]; simp

private noncomputable def remChoicesRel {N : ℕ} (R : Fin N → Fin N → Prop)
    (σ τ : Perm (Fin N)) (k : Fin N) : ℕ := by
  classical exact (univ.filter fun m : Fin N ↦ k ≤ m ∧ R (τ k) (σ (τ m))).card

private lemma card_image_le_remChoicesRel {N : ℕ} (R : Fin N → Fin N → Prop)
    (τ : Perm (Fin N)) {r : ℕ} (hr : r + 1 ≤ N) {T : Finset (Perm (Fin N))}
    (hTS : ∀ σ ∈ T, ∀ i : Fin N, R i (σ i))
    (hagree : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T, ∀ m : Fin N, (m : ℕ) < N - (r + 1) → σ₁ (τ m) = σ₂ (τ m))
    {σ : Perm (Fin N)} (hσ : σ ∈ T) :
    (T.image fun σ' : Perm (Fin N) ↦ σ' (τ ⟨N - (r + 1), by omega⟩)).card ≤
      remChoicesRel R σ τ ⟨N - (r + 1), by omega⟩ := by
  classical
  let k₀ : Fin N := ⟨N - (r + 1), by omega⟩
  unfold remChoicesRel
  refine card_le_card_of_injOn (fun b ↦ τ.symm (σ.symm b)) (fun b hb ↦ ?_)
    (fun _ _ _ _ h ↦ σ.symm.injective (τ.symm.injective h))
  rcases mem_image.mp (mem_coe.mp hb) with ⟨σ', hσ', rfl⟩
  refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, by simpa using hTS σ' hσ' (τ k₀)⟩)
  by_contra! hlt
  have heq := hagree σ' hσ' σ hσ (τ.symm (σ.symm (σ' (τ k₀)))) hlt
  simp only [apply_symm_apply] at heq
  exact hlt.ne (by simpa using congrArg τ.symm (σ'.injective heq))

private lemma card_pow_card_le_prod_remChoicesRel_aux {N : ℕ} (R : Fin N → Fin N → Prop)
    (τ : Perm (Fin N)) (r : ℕ) (hr : r ≤ N) (T : Finset (Perm (Fin N)))
    (hTS : ∀ σ ∈ T, ∀ i : Fin N, R i (σ i))
    (hagree : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T, ∀ m : Fin N, (m : ℕ) < N - r → σ₁ (τ m) = σ₂ (τ m)) :
    (T.card : ℝ) ^ T.card ≤
      ∏ σ ∈ T, ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
        (remChoicesRel R σ τ m : ℝ) := by
  induction r generalizing T with
  | zero =>
    have hle1 : T.card ≤ 1 := card_le_one.mpr fun σ₁ hσ₁ σ₂ hσ₂ ↦ Equiv.ext fun i ↦ by
      obtain ⟨m, rfl⟩ := τ.surjective i; exact hagree σ₁ hσ₁ σ₂ hσ₂ m (by simp)
    have hpow1 : (T.card : ℝ) ^ T.card = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h | h <;> simp [h]
    rw [hpow1, show univ.filter (fun m : Fin N ↦ N - 0 ≤ (m : ℕ)) = ∅ by ext; simp]; simp
  | succ r ih =>
    let k : ℕ := N - (r + 1)
    let k₀ : Fin N := ⟨k, by omega⟩
    let f : Perm (Fin N) → Fin N := fun σ ↦ σ (τ k₀)
    have himg : ((T.image f).card : ℝ) ^ T.card ≤ ∏ σ ∈ T, (remChoicesRel R σ τ k₀ : ℝ) := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun σ hσ ↦
        Nat.cast_le.mpr (card_image_le_remChoicesRel R τ hr hTS hagree hσ)
    have hfib : ∏ b ∈ T.image f,
        ((T.filter fun σ ↦ f σ = b).card : ℝ) ^ (T.filter fun σ ↦ f σ = b).card ≤
        ∏ σ ∈ T, ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
          (remChoicesRel R σ τ m : ℝ) := by
      rw [← prod_fiberwise_of_maps_to (g := f) (fun _ hσ ↦ mem_image_of_mem f hσ)]
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun b _ ↦
        ih (by omega) (T.filter fun σ ↦ f σ = b)
          (fun σ hσ ↦ hTS σ (mem_of_mem_filter _ hσ)) fun σ₁ hσ₁ σ₂ hσ₂ m hm ↦ ?_
      rw [mem_filter] at hσ₁ hσ₂
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : (m : ℕ) < k + 1)) with hlt | heq
      · exact hagree σ₁ hσ₁.1 σ₂ hσ₂.1 m hlt
      · have hmk : m = k₀ := Fin.ext heq; rw [hmk]; exact hσ₁.2.trans hσ₂.2.symm
    have hmul := mul_le_mul himg hfib (prod_nonneg fun _ _ ↦ by positivity)
      (prod_nonneg fun _ _ ↦ by positivity)
    rw [← prod_mul_distrib] at hmul
    refine (card_pow_card_le_image_card_pow_mul_prod_fiber T f).trans
      (hmul.trans (le_of_eq (prod_congr rfl fun σ _ ↦ ?_)))
    have hfilt : univ.filter (fun m : Fin N ↦ k ≤ (m : ℕ)) =
        insert k₀ (univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ))) := by
      ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k₀, k]; omega
    rw [hfilt, prod_insert (by simp only [mem_filter, mem_univ, true_and, not_le, k₀, k]; omega)]

private lemma card_pow_card_eq_prod_remChoicesRel_imp {N : ℕ} (R : Fin N → Fin N → Prop)
    (τ : Perm (Fin N)) (r : ℕ) (hr : r ≤ N) (T : Finset (Perm (Fin N))) (hT : T.Nonempty)
    (hTS : ∀ σ ∈ T, ∀ i : Fin N, R i (σ i))
    (hagree : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T, ∀ m : Fin N, (m : ℕ) < N - r → σ₁ (τ m) = σ₂ (τ m))
    (heq : (T.card : ℝ) ^ T.card =
      ∏ σ ∈ T, ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
        (remChoicesRel R σ τ m : ℝ)) :
    ∀ σ ∈ T, ∀ k m : Fin N, N - r ≤ (k : ℕ) → k ≤ m → R (τ k) (σ (τ m)) →
      ∃ σ' ∈ T, (∀ l : Fin N, l < k → σ' (τ l) = σ (τ l)) ∧ σ' (τ k) = σ (τ m) := by
  induction r generalizing T with
  | zero => intro _ _ k _ hk; omega
  | succ r ih =>
    classical
    let k : ℕ := N - (r + 1)
    let k₀ : Fin N := ⟨k, by omega⟩
    let f : Perm (Fin N) → Fin N := fun σ ↦ σ (τ k₀)
    have himg : ((T.image f).card : ℝ) ^ T.card ≤ ∏ σ ∈ T, (remChoicesRel R σ τ k₀ : ℝ) := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun σ hσ ↦
        Nat.cast_le.mpr (card_image_le_remChoicesRel R τ hr hTS hagree hσ)
    have hfib_le : ∀ b ∈ T.image f,
        ((T.filter fun σ ↦ f σ = b).card : ℝ) ^ (T.filter fun σ ↦ f σ = b).card ≤
          ∏ σ ∈ T.filter fun σ ↦ f σ = b,
            ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
              (remChoicesRel R σ τ m : ℝ) := fun b _ ↦
      card_pow_card_le_prod_remChoicesRel_aux R τ r (by omega) (T.filter fun σ ↦ f σ = b)
        (fun σ hσ ↦ hTS σ (mem_of_mem_filter _ hσ)) fun σ₁ hσ₁ σ₂ hσ₂ m hm ↦ by
          rw [mem_filter] at hσ₁ hσ₂
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : (m : ℕ) < k + 1)) with hlt | hm_eq
          · exact hagree σ₁ hσ₁.1 σ₂ hσ₂.1 m hlt
          · have hmk : m = k₀ := Fin.ext hm_eq; rw [hmk]; exact hσ₁.2.trans hσ₂.2.symm
    have hfib : ∏ b ∈ T.image f,
        ((T.filter fun σ ↦ f σ = b).card : ℝ) ^ (T.filter fun σ ↦ f σ = b).card ≤
        ∏ σ ∈ T, ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
          (remChoicesRel R σ τ m : ℝ) := by
      rw [← prod_fiberwise_of_maps_to (g := f) (fun _ hσ ↦ mem_image_of_mem f hσ)]
      exact prod_le_prod₀ (fun _ _ ↦ by positivity) hfib_le
    have hsplit : (∏ σ ∈ T, (remChoicesRel R σ τ k₀ : ℝ)) *
        (∏ σ ∈ T, ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
          (remChoicesRel R σ τ m : ℝ)) = (T.card : ℝ) ^ T.card := by
      rw [← prod_mul_distrib, heq]
      refine prod_congr rfl fun σ _ ↦ ?_
      have hfilt : univ.filter (fun m : Fin N ↦ k ≤ (m : ℕ)) =
          insert k₀ (univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ))) := by
        ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k₀, k]; omega
      rw [hfilt, prod_insert (by simp only [mem_filter, mem_univ, true_and, not_le, k₀, k]; omega)]
    have hBpos : 0 < ((T.image f).card : ℝ) ^ T.card :=
      pow_pos (Nat.cast_pos.mpr (card_pos.mpr (hT.image f))) _
    have hCpos : 0 < ∏ b ∈ T.image f,
        ((T.filter fun σ ↦ f σ = b).card : ℝ) ^ (T.filter fun σ ↦ f σ = b).card := by
      refine prod_pos fun b hb ↦ ?_
      rcases mem_image.mp hb with ⟨σ, hσ, rfl⟩
      have hfib_ne : (T.filter fun σ₁ ↦ f σ₁ = f σ).Nonempty := ⟨σ, mem_filter.mpr ⟨hσ, rfl⟩⟩
      exact pow_pos (Nat.cast_pos.mpr (card_pos.mpr hfib_ne)) _
    have hchain := card_pow_card_le_image_card_pow_mul_prod_fiber T f
    have himg_eq : ((T.image f).card : ℝ) ^ T.card = ∏ σ ∈ T, (remChoicesRel R σ τ k₀ : ℝ) := by
      by_contra hne
      have hlt := lt_of_le_of_ne himg hne
      have : (T.card : ℝ) ^ T.card < (T.card : ℝ) ^ T.card :=
        lt_of_le_of_lt hchain (lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hCpos)
          ((mul_le_mul_of_nonneg_left hfib (lt_trans hBpos hlt).le).trans_eq hsplit))
      exact lt_irrefl _ this
    have hfib_eq : ∏ b ∈ T.image f,
        ((T.filter fun σ ↦ f σ = b).card : ℝ) ^ (T.filter fun σ ↦ f σ = b).card =
        ∏ b ∈ T.image f, ∏ σ ∈ T.filter fun σ ↦ f σ = b,
          ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
            (remChoicesRel R σ τ m : ℝ) := by
      rw [prod_fiberwise_of_maps_to (g := f) (fun _ hσ ↦ mem_image_of_mem f hσ)]
      by_contra hne
      have hlt := lt_of_le_of_ne hfib hne
      have : (T.card : ℝ) ^ T.card < (T.card : ℝ) ^ T.card :=
        lt_of_le_of_lt hchain (lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hBpos)
          ((mul_le_mul_of_nonneg_right himg (lt_trans hCpos hlt).le).trans_eq hsplit))
      exact lt_irrefl _ this
    have hcard_eq : ∀ σ ∈ T, (T.image f).card = remChoicesRel R σ τ k₀ := fun σ hσ ↦ by
      have hreal := eq_of_prod_eq_of_le
        (fun _ _ ↦ Nat.cast_pos.mpr (card_pos.mpr (hT.image f)))
        (fun σ' hσ' ↦ Nat.cast_le.mpr (card_image_le_remChoicesRel R τ hr hTS hagree hσ'))
        (by rwa [prod_const]) σ hσ
      exact_mod_cast hreal
    have hfib_each : ∀ b ∈ T.image f,
        ((T.filter fun σ ↦ f σ = b).card : ℝ) ^ (T.filter fun σ ↦ f σ = b).card =
          ∏ σ ∈ T.filter fun σ ↦ f σ = b,
            ∏ m ∈ univ.filter (fun m : Fin N ↦ N - r ≤ (m : ℕ)),
              (remChoicesRel R σ τ m : ℝ) :=
      eq_of_prod_eq_of_le
        (fun b hb ↦ by
          rcases mem_image.mp hb with ⟨σ, hσ, rfl⟩
          have hfib_ne : (T.filter fun σ₁ ↦ f σ₁ = f σ).Nonempty := ⟨σ, mem_filter.mpr ⟨hσ, rfl⟩⟩
          exact pow_pos (Nat.cast_pos.mpr (card_pos.mpr hfib_ne)) _)
        hfib_le hfib_eq
    intro σ hσ j m hj hjm hR
    rcases eq_or_lt_of_le hj with hjeq | hjlt
    · have hjk : j = k₀ := Fin.ext hjeq.symm
      subst hjk
      let A : Finset (Fin N) := univ.filter fun m' : Fin N ↦ k₀ ≤ m' ∧ R (τ k₀) (σ (τ m'))
      have himg_sub : (T.image f).image (fun b ↦ τ.symm (σ.symm b)) ⊆ A := by
        intro m' hm'
        rcases mem_image.mp hm' with ⟨b, hb, rfl⟩
        rcases mem_image.mp hb with ⟨σ', hσ', rfl⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_, by simpa [f] using hTS σ' hσ' (τ k₀)⟩
        by_contra! hlt
        have heq' := hagree σ' hσ' σ hσ (τ.symm (σ.symm (σ' (τ k₀)))) hlt
        simp only [apply_symm_apply] at heq'
        exact hlt.ne (by simpa using congrArg τ.symm (σ'.injective heq'))
      have hcardA : ((T.image f).image (fun b ↦ τ.symm (σ.symm b))).card = A.card := by
        rw [card_image_of_injective _ (fun _ _ h ↦ σ.symm.injective (τ.symm.injective h))]
        exact hcard_eq σ hσ
      have hEqA : (T.image f).image (fun b ↦ τ.symm (σ.symm b)) = A :=
        eq_of_subset_of_card_le himg_sub (le_of_eq hcardA.symm)
      have hm_mem : m ∈ (T.image f).image (fun b ↦ τ.symm (σ.symm b)) :=
        hEqA.symm ▸ mem_filter.mpr ⟨mem_univ m, hjm, hR⟩
      rcases mem_image.mp hm_mem with ⟨b, hb, hbm⟩
      rcases mem_image.mp hb with ⟨σ', hσ', rfl⟩
      refine ⟨σ', hσ', fun l hl ↦ hagree σ' hσ' σ hσ l hl, ?_⟩
      have := congrArg (fun x ↦ σ (τ x)) hbm
      simpa [f] using this
    · let b := f σ
      have hb : b ∈ T.image f := mem_image_of_mem f hσ
      let Tb := T.filter fun σ' ↦ f σ' = b
      have hσTb : σ ∈ Tb := mem_filter.mpr ⟨hσ, rfl⟩
      have hagreeTb : ∀ σ₁ ∈ Tb, ∀ σ₂ ∈ Tb, ∀ l : Fin N, (l : ℕ) < N - r →
          σ₁ (τ l) = σ₂ (τ l) := fun σ₁ hσ₁ σ₂ hσ₂ l hl ↦ by
        rw [mem_filter] at hσ₁ hσ₂
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : (l : ℕ) < k + 1)) with hlt | hl_eq
        · exact hagree σ₁ hσ₁.1 σ₂ hσ₂.1 l hlt
        · have hlk : l = k₀ := Fin.ext hl_eq; rw [hlk]; exact hσ₁.2.trans hσ₂.2.symm
      obtain ⟨σ', hσ'Tb, h1, h2⟩ := ih (by omega) Tb ⟨σ, hσTb⟩
        (fun σ' hσ' ↦ hTS σ' (mem_of_mem_filter _ hσ')) hagreeTb (hfib_each b hb)
        σ hσTb j m (by omega) hjm hR
      exact ⟨σ', mem_of_mem_filter _ hσ'Tb, h1, h2⟩

private lemma prod_card_filter_le_eq_factorial {α : Type*} [LinearOrder α] (D : Finset α) :
    (∏ x ∈ D, (D.filter fun y ↦ x ≤ y).card) = D.card.factorial := by
  generalize hn : D.card = n
  induction n generalizing D with
  | zero => rw [card_eq_zero.mp hn]; rfl
  | succ n ih =>
    have hDne : D.Nonempty := card_pos.mp (hn ▸ Nat.succ_pos n)
    let a := D.min' hDne
    have ha : a ∈ D := D.min'_mem hDne
    rw [← prod_erase_mul _ _ ha, mul_comm, filter_true_of_mem (fun y hy ↦ D.min'_le y hy), hn]
    have hpe : (∏ x ∈ D.erase a, (D.filter fun y ↦ x ≤ y).card) =
        ∏ x ∈ D.erase a, ((D.erase a).filter fun y ↦ x ≤ y).card := by
      refine prod_congr rfl fun x hx ↦ congrArg card (by
        ext y; simp only [mem_filter, mem_erase, ne_eq]
        refine ⟨fun ⟨hyD, hxy⟩ ↦ ⟨⟨?_, hyD⟩, hxy⟩, fun ⟨⟨_, h⟩, hxy⟩ ↦ ⟨h, hxy⟩⟩
        rintro rfl
        exact (mem_erase.mp hx).1 (le_antisymm hxy (D.min'_le x (mem_of_mem_erase hx))))
    rw [hpe, ih (D.erase a) (by rw [card_erase_of_mem ha, hn, Nat.add_sub_cancel]),
      Nat.factorial_succ]

private lemma prod_remChoicesRel_eq_bregmanWeight_pow {N : ℕ} (R : Fin N → Fin N → Prop)
    [DecidableRel R] {σ : Perm (Fin N)} (hσ : ∀ i : Fin N, R i (σ i)) (i : Fin N) :
    (∏ τ : Perm (Fin N), (remChoicesRel R σ τ (τ.symm i) : ℝ)) =
      Real.bregmanWeight (univ.filter fun j : Fin N ↦ R i j).card ^
        Fintype.card (Perm (Fin N)) := by
  let C := univ.filter fun l : Fin N ↦ R i (σ l)
  let d := (univ.filter fun j : Fin N ↦ R i j).card
  have hiC : i ∈ C := mem_filter.mpr ⟨mem_univ i, hσ i⟩
  have hCcard : C.card = d := by
    simp only [C, d, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv σ fun _ ↦ Iff.rfl)
  have hdposNat : 0 < d := hCcard ▸ card_pos.mpr ⟨i, hiC⟩
  have hbij : (∏ τ : Perm (Fin N), remChoicesRel R σ τ (τ.symm i)) =
      ∏ π : Perm (Fin N), (C.filter fun l ↦ π i ≤ π l).card := by
    refine Fintype.prod_bijective (·⁻¹) inv_involutive.bijective _ _ fun τ ↦ ?_
    classical
    unfold remChoicesRel; rw [filter_filter]; simp only [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv τ fun _ ↦ by simp [and_comm])
  have heq : ∀ c ∈ C, (∏ π : Perm (Fin N), (C.filter fun l ↦ π i ≤ π l).card) =
      ∏ π : Perm (Fin N), (C.filter fun l ↦ π c ≤ π l).card := fun c hc ↦ by
    have hswap : ∀ l ∈ C, swap i c l ∈ C := fun l hl ↦ by
      by_cases hli : l = i
      · rwa [hli, swap_apply_left]
      · by_cases hlc : l = c
        · rwa [hlc, swap_apply_right]
        · rwa [swap_apply_of_ne_of_ne hli hlc]
    refine Fintype.prod_bijective (fun π ↦ π * swap i c)
      (Group.mulRight_bijective (swap i c)) _ _ fun π ↦ ?_
    simp only [Perm.mul_apply, swap_apply_right]
    refine card_bij (fun l _ ↦ swap i c l)
      (fun l hl ↦ by
        rw [mem_filter] at hl ⊢; exact ⟨hswap l hl.1, by simpa only [swap_apply_self] using hl.2⟩)
      (fun _ _ _ _ h ↦ (swap i c).injective h)
      (fun l hl ↦ ⟨swap i c l, by rw [mem_filter] at hl ⊢; exact ⟨hswap l hl.1, hl.2⟩,
        swap_apply_self i c l⟩)
  have hnat : (∏ τ : Perm (Fin N), remChoicesRel R σ τ (τ.symm i)) ^ d =
      d.factorial ^ Fintype.card (Perm (Fin N)) := by
    rw [hbij, ← hCcard, ← prod_const, prod_congr rfl heq, prod_comm]
    have hfac : ∀ π : Perm (Fin N),
        (∏ c ∈ C, (C.filter fun l ↦ π c ≤ π l).card) = C.card.factorial := fun π ↦ by
      have h := prod_card_filter_le_eq_factorial (C.map π.toEmbedding)
      rw [card_map, prod_map] at h; rw [← h]
      exact prod_congr rfl fun c _ ↦ by
        simp only [Equiv.toEmbedding_apply, filter_map, card_map, Function.comp_def]
    rw [prod_congr rfl fun π _ ↦ hfac π]; simp
  have hreal : ((∏ τ : Perm (Fin N), (remChoicesRel R σ τ (τ.symm i) : ℝ)) ^ d) =
      ((d.factorial : ℝ) ^ Fintype.card (Perm (Fin N))) := by exact_mod_cast hnat
  have hrpow := congrArg (fun x : ℝ ↦ x ^ (1 / (d : ℝ))) hreal
  rw [← Real.rpow_natCast, ← Real.rpow_mul (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hdposNat.ne'), Real.rpow_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm _ (1 / (d : ℝ)),
    Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast] at hrpow
  rwa [Real.bregmanWeight_of_pos hdposNat]

private lemma exists_perm_map_two {α : Type*} {x₁ x₂ y₁ y₂ : α}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) : ∃ τ : Perm α, τ x₁ = y₁ ∧ τ x₂ = y₂ := by
  classical
  let τ₁ : Perm α := swap x₁ y₁
  let a : α := τ₁.symm y₂
  have hax₁ : a ≠ x₁ := fun h ↦ by
    have : τ₁ a = τ₁ x₁ := congrArg τ₁ h
    simp only [a, τ₁, apply_symm_apply, swap_apply_left] at this
    exact hy this.symm
  refine ⟨(swap x₂ a).trans τ₁, ?_, ?_⟩
  · simp [τ₁, swap_apply_of_ne_of_ne hx hax₁.symm]
  · simp [a]

private lemma rectangular_of_card_perm_rel_eq_prod_bregmanWeight_fin {N : ℕ}
    (R : Fin N → Fin N → Prop) [DecidableRel R]
    (hne : ∃ σ : Perm (Fin N), ∀ i : Fin N, R i (σ i))
    (heq : ((univ.filter fun σ : Perm (Fin N) ↦ ∀ i : Fin N, R i (σ i)).card : ℝ) =
      ∏ i : Fin N, Real.bregmanWeight (univ.filter fun j : Fin N ↦ R i j).card) :
    ∀ i₁ i₂ j₁ j₂ : Fin N, R i₁ j₁ → R i₂ j₁ → R i₁ j₂ → R i₂ j₂ := by
  let S := univ.filter fun σ : Perm (Fin N) ↦ ∀ i : Fin N, R i (σ i)
  have hS : S.Nonempty := by
    rcases hne with ⟨σ, hσ⟩; exact ⟨σ, mem_filter.mpr ⟨mem_univ σ, hσ⟩⟩
  have hstep_le : ∀ τ : Perm (Fin N),
      (S.card : ℝ) ^ S.card ≤ ∏ σ ∈ S, ∏ k : Fin N, (remChoicesRel R σ τ k : ℝ) := fun τ ↦ by
    have h := card_pow_card_le_prod_remChoicesRel_aux R τ N le_rfl S
      (fun σ hσ ↦ (mem_filter.mp hσ).2) (fun _ _ _ _ m hm ↦ by omega)
    rwa [show univ.filter (fun m : Fin N ↦ N - N ≤ (m : ℕ)) = univ by ext; simp] at h
  have hprod_eq : ∏ _τ : Perm (Fin N), (S.card : ℝ) ^ S.card =
      ∏ τ : Perm (Fin N), ∏ σ ∈ S, ∏ k : Fin N, (remChoicesRel R σ τ k : ℝ) := by
    let B : ℝ := ∏ i : Fin N, Real.bregmanWeight (univ.filter fun j : Fin N ↦ R i j).card
    calc ∏ _τ : Perm (Fin N), (S.card : ℝ) ^ S.card
        = ((S.card : ℝ) ^ S.card) ^ Fintype.card (Perm (Fin N)) := by simp
      _ = (B ^ S.card) ^ Fintype.card (Perm (Fin N)) := by rw [show (S.card : ℝ) = B from heq]
      _ = ∏ _σ ∈ S, ∏ i : Fin N,
            Real.bregmanWeight (univ.filter fun j : Fin N ↦ R i j).card ^
              Fintype.card (Perm (Fin N)) := by
          simp only [B, prod_const, ← prod_pow, ← pow_mul, mul_comm S.card]
      _ = ∏ σ ∈ S, ∏ i : Fin N, ∏ τ : Perm (Fin N), (remChoicesRel R σ τ (τ.symm i) : ℝ) :=
          prod_congr rfl fun σ hσ ↦ prod_congr rfl fun i _ ↦
            (prod_remChoicesRel_eq_bregmanWeight_pow R (mem_filter.mp hσ).2 i).symm
      _ = ∏ σ ∈ S, ∏ τ : Perm (Fin N), ∏ i : Fin N, (remChoicesRel R σ τ (τ.symm i) : ℝ) :=
          prod_congr rfl fun _ _ ↦ prod_comm
      _ = ∏ τ : Perm (Fin N), ∏ σ ∈ S, ∏ i : Fin N, (remChoicesRel R σ τ (τ.symm i) : ℝ) :=
          prod_comm
      _ = ∏ τ : Perm (Fin N), ∏ σ ∈ S, ∏ k : Fin N, (remChoicesRel R σ τ k : ℝ) :=
          prod_congr rfl fun τ _ ↦ prod_congr rfl fun _ _ ↦
            (Fintype.prod_equiv τ _ _ fun _ ↦ by simp).symm
  have hstep_eq : ∀ τ : Perm (Fin N),
      (S.card : ℝ) ^ S.card = ∏ σ ∈ S, ∏ k : Fin N, (remChoicesRel R σ τ k : ℝ) := fun τ ↦
    eq_of_prod_eq_of_le (fun _ _ ↦ pow_pos (Nat.cast_pos.mpr (card_pos.mpr hS)) _)
      (fun τ' _ ↦ hstep_le τ') hprod_eq τ (mem_univ τ)
  have hext : ∀ (τ : Perm (Fin N)) (σ : Perm (Fin N)), σ ∈ S → ∀ (k m : Fin N),
      k ≤ m → R (τ k) (σ (τ m)) →
      ∃ σ' ∈ S, (∀ l : Fin N, l < k → σ' (τ l) = σ (τ l)) ∧ σ' (τ k) = σ (τ m) := by
    intro τ σ hσ k m hkm hR
    have hτ := hstep_eq τ
    rw [show (univ : Finset (Fin N)) = univ.filter (fun m : Fin N ↦ N - N ≤ (m : ℕ)) by
      ext; simp] at hτ
    exact card_pow_card_eq_prod_remChoicesRel_imp R τ N le_rfl S hS
      (fun σ' hσ' ↦ (mem_filter.mp hσ').2) (fun _ _ _ _ l hl ↦ by omega) hτ
      σ hσ k m (by omega) hkm hR
  have hcor1 : ∀ i j : Fin N, R i j → ∃ σ ∈ S, σ i = j := fun i j hRij ↦ by
    rcases hS with ⟨σ₀, hσ₀⟩
    let k₀ : Fin N := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
    let τ : Perm (Fin N) := swap k₀ i
    let m : Fin N := τ.symm (σ₀.symm j)
    have hτk : τ k₀ = i := swap_apply_left k₀ i
    have hσm : σ₀ (τ m) = j := by simp [m]
    obtain ⟨σ', hσ', _, hval⟩ := hext τ σ₀ hσ₀ k₀ m (Nat.zero_le _) (by rwa [hτk, hσm])
    exact ⟨σ', hσ', by rwa [hτk, hσm] at hval⟩
  have hcor2 : ∀ i i' j₁ j₂ : Fin N, i ≠ i' → j₁ ≠ j₂ → R i' j₁ → R i j₂ →
      ∃ σ ∈ S, σ i' = j₁ ∧ σ i = j₂ := fun i i' j₁ j₂ hne_i hne_j hR1 hR2 ↦ by
    have hN2 : 2 ≤ N := by
      have h := Fintype.one_lt_card_iff.mpr ⟨i, i', hne_i⟩
      simpa using Nat.succ_le_of_lt h
    obtain ⟨σ₀, hσ₀, hσ₀i'⟩ := hcor1 i' j₁ hR1
    let z0 : Fin N := ⟨0, by omega⟩
    let z1 : Fin N := ⟨1, by omega⟩
    obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_map_two (show z0 ≠ z1 by simp [z0, z1, Fin.ext_iff])
      hne_i.symm
    let m : Fin N := τ.symm (σ₀.symm j₂)
    have hm0 : m ≠ z0 := fun hm ↦ by
      have h1 : σ₀ (τ m) = σ₀ (τ z0) := congrArg (fun x ↦ σ₀ (τ x)) hm
      simp only [m, apply_symm_apply, hτ0, hσ₀i'] at h1
      exact hne_j h1.symm
    have hle : z1 ≤ m := by
      change 1 ≤ (m : ℕ)
      have : (m : ℕ) ≠ 0 := fun h ↦ hm0 (Fin.ext h)
      omega
    obtain ⟨σ', hσ', hpre, hval⟩ := hext τ σ₀ hσ₀ z1 m hle (by simpa [hτ1, m] using hR2)
    refine ⟨σ', hσ', ?_, by simpa [hτ1, m] using hval⟩
    have h0 := hpre z0 (by simp [z0, z1, Fin.lt_def])
    rwa [hτ0, hσ₀i'] at h0
  have hcor3 : ∀ σ ∈ S, ∀ i i' : Fin N, i ≠ i' → R i (σ i') → R i' (σ i) :=
      fun σ hσ i i' hne_i hRi ↦ by
    have hN2 : 2 ≤ N := by
      have h := Fintype.one_lt_card_iff.mpr ⟨i, i', hne_i⟩
      simpa using Nat.succ_le_of_lt h
    let k : Fin N := ⟨N - 2, by omega⟩
    let m : Fin N := ⟨N - 1, by omega⟩
    have hkm : k < m := by simp [k, m, Fin.lt_def]; omega
    obtain ⟨τ, hτk, hτm⟩ := exists_perm_map_two hkm.ne hne_i
    obtain ⟨σ', hσ', hpre, hval⟩ := hext τ σ hσ k m hkm.le (by rwa [hτk, hτm])
    rw [hτk, hτm] at hval
    let x : Fin N := σ'.symm (σ i)
    have hx : τ.symm x = m := by
      apply Fin.ext
      by_contra hne_m
      have hlt_or_eq : (τ.symm x : ℕ) < N - 2 ∨ (τ.symm x : ℕ) = N - 2 := by
        have := (τ.symm x).isLt; simp only [m] at hne_m; omega
      rcases hlt_or_eq with hlt | heqk
      · have h1 := hpre (τ.symm x) hlt
        simp only [apply_symm_apply, x] at h1
        have hxi : x = i := σ.injective h1.symm
        have : τ.symm x = k := by rw [hxi, ← hτk, symm_apply_apply]
        have : (τ.symm x : ℕ) = N - 2 := congrArg Fin.val this
        omega
      · have hxk : τ.symm x = k := Fin.ext heqk
        have hxi : x = i := by rw [← hτk, ← hxk, apply_symm_apply]
        have h1 : σ i = σ' i :=
          (apply_symm_apply σ' (σ i)).symm.trans (congrArg σ' hxi)
        exact hne_i (σ.injective (h1.trans hval))
    have hσ'i' : σ' i' = σ i := by
      have h1 : i' = x := by rw [← hτm, ← hx, apply_symm_apply]
      rw [h1]; simp [x]
    rw [← hσ'i']
    exact (mem_filter.mp hσ').2 i'
  intro i₁ i₂ j₁ j₂ h11 h21 h12
  by_cases hi : i₁ = i₂
  · rwa [← hi]
  · by_cases hj : j₁ = j₂
    · rwa [← hj]
    · obtain ⟨σ, hσ, hσ2, hσ1⟩ := hcor2 i₁ i₂ j₁ j₂ hi hj h21 h12
      have h := hcor3 σ hσ i₁ i₂ hi (by rwa [hσ2])
      rwa [hσ1] at h

private def rectSetoid {α β : Type*} (R : α → β → Prop) (f₀ : α ≃ β)
    (hf₀ : ∀ a, R a (f₀ a))
    (hrect : ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₁ → R a₁ b₂ → R a₂ b₂) : Setoid α where
  r a₁ a₂ := R a₁ (f₀ a₂)
  iseqv :=
    ⟨fun a ↦ hf₀ a,
     fun {a₁ a₂} h ↦ hrect a₁ a₂ (f₀ a₂) (f₀ a₁) h (hf₀ a₂) (hf₀ a₁),
     fun {a₁ a₂ a₃} h₁ h₂ ↦ hrect a₂ a₁ (f₀ a₂) (f₀ a₃) (hf₀ a₂) h₁ h₂⟩

private lemma card_subtype_eq_prod_bregmanWeight_of_rectangular {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R]
    (hne : ∃ f : α ≃ β, ∀ a, R a (f a))
    (hrect : ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₁ → R a₁ b₂ → R a₂ b₂) :
    (Fintype.card {f : α ≃ β // ∀ a : α, R a (f a)} : ℝ) =
      ∏ a : α, Real.bregmanWeight (univ.filter fun b : β ↦ R a b).card := by
  classical
  rcases hne with ⟨f₀, hf₀⟩
  let S : Setoid α := rectSetoid R f₀ hf₀ hrect
  let Q := Quotient S
  let C : Q → Type _ := fun q ↦ {a : α // Quotient.mk S a = q}
  have hrel : ∀ a b, R a b ↔ S.r a (f₀.symm b) := fun a b ↦ by
    change R a b ↔ R a (f₀ (f₀.symm b)); simp
  have heq_perm : Fintype.card {f : α ≃ β // ∀ a : α, R a (f a)} =
      Fintype.card ((q : Q) → Perm (C q)) := by
    let e1 : {f : α ≃ β // ∀ a : α, R a (f a)} ≃ {σ : Perm α // ∀ a : α, S.r a (σ a)} :=
      Equiv.subtypeEquiv
        ⟨fun f ↦ f.trans f₀.symm, fun σ ↦ σ.trans f₀,
         fun f ↦ by ext a; simp, fun σ ↦ by ext a; simp⟩
        fun f ↦ ⟨fun hf a ↦ (hrel a (f a)).mp (hf a),
          fun hσ a ↦ (hrel a (f a)).mpr (hσ a)⟩
    let toFam : {σ : Perm α // ∀ a : α, S.r a (σ a)} → ((q : Q) → Perm (C q)) :=
      fun ⟨σ, hσ⟩ q ↦
        ⟨fun x ↦ ⟨σ x.val, (Quotient.sound (S.symm (hσ x.val))).trans x.property⟩,
         fun y ↦ ⟨σ.symm y.val, (Quotient.sound (by
           have := hσ (σ.symm y.val); simpa using this)).trans y.property⟩,
         fun x ↦ Subtype.ext (σ.symm_apply_apply x.val),
         fun y ↦ Subtype.ext (σ.apply_symm_apply y.val)⟩
    let ofFam : ((q : Q) → Perm (C q)) → {σ : Perm α // ∀ a : α, S.r a (σ a)} := fun π ↦
      ⟨⟨fun a ↦ (π (Quotient.mk S a) ⟨a, rfl⟩).val,
        fun a ↦ ((π (Quotient.mk S a)).symm ⟨a, rfl⟩).val,
        fun a ↦ by
          have hq : Quotient.mk S (π (Quotient.mk S a) ⟨a, rfl⟩).val = Quotient.mk S a :=
            (π (Quotient.mk S a) ⟨a, rfl⟩).property
          have hcong : ∀ {q₁ q₂ : Q} (_ : q₁ = q₂) (x : α)
              (hx₁ : Quotient.mk S x = q₁) (hx₂ : Quotient.mk S x = q₂),
              ((π q₁).symm ⟨x, hx₁⟩).val = ((π q₂).symm ⟨x, hx₂⟩).val := fun h _ _ _ ↦ by
            subst h; rfl
          calc ((π (Quotient.mk S (π (Quotient.mk S a) ⟨a, rfl⟩).val)).symm
                  ⟨(π (Quotient.mk S a) ⟨a, rfl⟩).val, rfl⟩).val
              = ((π (Quotient.mk S a)).symm ⟨(π (Quotient.mk S a) ⟨a, rfl⟩).val, hq⟩).val :=
                  hcong hq _ rfl hq
            _ = ((π (Quotient.mk S a)).symm (π (Quotient.mk S a) ⟨a, rfl⟩)).val := rfl
            _ = a := by simp,
        fun a ↦ by
          have hq : Quotient.mk S ((π (Quotient.mk S a)).symm ⟨a, rfl⟩).val = Quotient.mk S a :=
            ((π (Quotient.mk S a)).symm ⟨a, rfl⟩).property
          have hcong : ∀ {q₁ q₂ : Q} (_ : q₁ = q₂) (x : α)
              (hx₁ : Quotient.mk S x = q₁) (hx₂ : Quotient.mk S x = q₂),
              (π q₁ ⟨x, hx₁⟩).val = (π q₂ ⟨x, hx₂⟩).val := fun h _ _ _ ↦ by
            subst h; rfl
          calc (π (Quotient.mk S ((π (Quotient.mk S a)).symm ⟨a, rfl⟩).val)
                  ⟨((π (Quotient.mk S a)).symm ⟨a, rfl⟩).val, rfl⟩).val
              = (π (Quotient.mk S a) ⟨((π (Quotient.mk S a)).symm ⟨a, rfl⟩).val, hq⟩).val :=
                  hcong hq _ rfl hq
            _ = (π (Quotient.mk S a) ((π (Quotient.mk S a)).symm ⟨a, rfl⟩)).val := rfl
            _ = a := by simp⟩,
       fun a ↦ Quotient.exact (π (Quotient.mk S a) ⟨a, rfl⟩).property.symm⟩
    have e2 : {σ : Perm α // ∀ a : α, S.r a (σ a)} ≃ ((q : Q) → Perm (C q)) :=
      ⟨toFam, ofFam,
       fun ⟨σ, hσ⟩ ↦ Subtype.ext (Equiv.ext fun a ↦ rfl),
       fun π ↦ funext fun q ↦ Equiv.ext fun ⟨a, ha⟩ ↦ Subtype.ext (by subst ha; rfl)⟩
    exact Fintype.card_congr (e1.trans e2)
  rw [heq_perm, Fintype.card_pi, Nat.cast_prod]
  have hdeg : ∀ a : α, (univ.filter fun b : β ↦ R a b).card =
      Fintype.card (C (Quotient.mk S a)) := fun a ↦ by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      ⟨fun ⟨b, hb⟩ ↦ ⟨f₀.symm b, Quotient.sound (S.symm ((hrel a b).mp hb))⟩,
       fun ⟨a', ha'⟩ ↦ ⟨f₀ a', (hrel a (f₀ a')).mpr (by
         simpa using Quotient.exact ha'.symm)⟩,
       fun ⟨b, _⟩ ↦ Subtype.ext (f₀.apply_symm_apply b),
       fun ⟨a', _⟩ ↦ Subtype.ext (f₀.symm_apply_apply a')⟩
  have hrhs : (∏ a : α, Real.bregmanWeight (univ.filter fun b : β ↦ R a b).card) =
      ∏ q : Q, (Fintype.card (Perm (C q)) : ℝ) := by
    rw [prod_congr rfl fun a _ ↦ congrArg Real.bregmanWeight (hdeg a),
      ← prod_fiberwise_of_maps_to (g := Quotient.mk S) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine prod_congr rfl fun q _ ↦ ?_
    have hcard_fib : (univ.filter fun a : α ↦ Quotient.mk S a = q).card = Fintype.card (C q) := by
      rw [Fintype.card_subtype]
    have hpos : 0 < Fintype.card (C q) := by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      exact Fintype.card_pos_iff.mpr ⟨⟨a, rfl⟩⟩
    rw [prod_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2], prod_const, hcard_fib,
      Real.bregmanWeight_of_pos hpos, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne'), Real.rpow_one, Fintype.card_perm]
  exact hrhs.symm

end RadhakrishnanEqualityCore

namespace Equiv

/-- **Brégman–Minc Equality Characterization (bijection form)**: for a relation
`R : α → β → Prop` between finite types admitting at least one valid bijection `f : α ≃ β`,
equality holds in the Brégman–Minc bound if and only if `R` is rectangular
(`∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₁ → R a₁ b₂ → R a₂ b₂`). -/
theorem card_subtype_eq_prod_bregmanWeight_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R]
    (hne : ∃ f : α ≃ β, ∀ a, R a (f a)) :
    (Fintype.card {f : α ≃ β // ∀ a : α, R a (f a)} : ℝ) =
        ∏ a : α, Real.bregmanWeight (univ.filter fun b : β ↦ R a b).card ↔
      ∀ a₁ a₂ b₁ b₂, R a₁ b₁ → R a₂ b₁ → R a₁ b₂ → R a₂ b₂ := by
  refine ⟨fun heq ↦ ?_, card_subtype_eq_prod_bregmanWeight_of_rectangular R hne⟩
  rcases hne with ⟨f₀, hf₀⟩
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr f₀
  obtain ⟨eα⟩ := Fintype.truncEquivFin α
  obtain ⟨eβ⟩ := Fintype.truncEquivFin β
  let eβ' : β ≃ Fin (Fintype.card α) := eβ.trans (finCongr hcard.symm)
  let R' : Fin (Fintype.card α) → Fin (Fintype.card α) → Prop :=
    fun i j ↦ R (eα.symm i) (eβ'.symm j)
  have hne' : ∃ σ : Perm (Fin (Fintype.card α)), ∀ i, R' i (σ i) :=
    ⟨(eα.symm.trans f₀).trans eβ', fun i ↦ by simpa [R'] using hf₀ (eα.symm i)⟩
  have hcard_eq : Fintype.card {f : α ≃ β // ∀ a : α, R a (f a)} =
      (univ.filter fun σ : Perm (Fin (Fintype.card α)) ↦ ∀ i, R' i (σ i)).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv
      ⟨fun f ↦ (eα.symm.trans f).trans eβ', fun σ ↦ (eα.trans σ).trans eβ'.symm,
       fun f ↦ by ext a; simp, fun σ ↦ by ext i; simp⟩ fun f ↦
      ⟨fun hf i ↦ by simpa [R'] using hf (eα.symm i),
       fun hf a ↦ by simpa [R'] using hf (eα a)⟩)
  have hprod_eq :
      (∏ i : Fin (Fintype.card α),
        Real.bregmanWeight (univ.filter fun j : Fin (Fintype.card α) ↦ R' i j).card) =
      ∏ a : α, Real.bregmanWeight (univ.filter fun b : β ↦ R a b).card := by
    refine Fintype.prod_equiv eα.symm _ _ fun i ↦ congrArg Real.bregmanWeight ?_
    simp only [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv eβ'.symm fun _ ↦ Iff.rfl)
  have hrect' := rectangular_of_card_perm_rel_eq_prod_bregmanWeight_fin R' hne'
    (by rw [← hcard_eq, hprod_eq]; exact heq)
  intro a₁ a₂ b₁ b₂ h11 h21 h12
  have h := hrect' (eα a₁) (eα a₂) (eβ' b₁) (eβ' b₂) (by simpa [R'] using h11)
    (by simpa [R'] using h21) (by simpa [R'] using h12)
  simpa [R'] using h

end Equiv

namespace Matrix

section BregmanPermanentEquality

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma nat_permanent_eq_card_perm {M : Matrix n n ℕ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.permanent = Fintype.card {σ : Perm n // ∀ i : n, M i (σ i) = 1} := by
  rw [← permanent_transpose, permanent, Fintype.card_subtype]
  have hsum : (∑ σ : Perm n, ∏ i : n, Mᵀ (σ i) i) =
      ∑ σ : Perm n, if ∀ i : n, M i (σ i) = 1 then (1 : ℕ) else 0 := by
    refine sum_congr rfl fun σ _ ↦ ?_
    simp only [transpose_apply]
    split_ifs with hσ
    · exact prod_eq_one fun i _ ↦ hσ i
    · push Not at hσ; rcases hσ with ⟨i, hi⟩
      have h0 : M i (σ i) = 0 := (hM i (σ i)).resolve_right hi
      exact prod_eq_zero (mem_univ i) h0
  rw [hsum, sum_boole]; simp

omit [DecidableEq n] in
private lemma nat_rowSupportCard_eq_filter_one {M : Matrix n n ℕ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (i : n) :
    M.rowSupportCard i = (univ.filter fun j : n ↦ M i j = 1).card := by
  rw [rowSupportCard_eq_card_filter]
  congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
  rcases hM i j with h | h <;> simp [h]

/-- **Brégman–Minc Permanent Equality Characterization (`ℕ` `{0, 1}`-matrix form)**: for a
`{0, 1}`-matrix `M : Matrix n n ℕ` with positive permanent,
`(M.permanent : ℝ) = ∏ i, Real.bregmanWeight (M.rowSupportCard i)` if and only if `M` is
rectangular (`M i₁ j₁ = 1 → M i₂ j₁ = 1 → M i₁ j₂ = 1 → M i₂ j₂ = 1`). -/
theorem nat_permanent_eq_prod_bregmanWeight_iff {M : Matrix n n ℕ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hpos : 0 < M.permanent) :
    (M.permanent : ℝ) = ∏ i : n, Real.bregmanWeight (M.rowSupportCard i) ↔
      ∀ i₁ i₂ j₁ j₂, M i₁ j₁ = 1 → M i₂ j₁ = 1 → M i₁ j₂ = 1 → M i₂ j₂ = 1 := by
  have hperm := nat_permanent_eq_card_perm hM
  rw [hperm] at hpos ⊢
  obtain ⟨⟨f₀, hf₀⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hprod : (∏ i : n, Real.bregmanWeight (M.rowSupportCard i)) =
      ∏ i : n, Real.bregmanWeight (univ.filter fun j : n ↦ M i j = 1).card :=
    prod_congr rfl fun i _ ↦ congrArg Real.bregmanWeight (nat_rowSupportCard_eq_filter_one hM i)
  rw [hprod]
  let : DecidableRel (fun i j : n ↦ M i j = 1) := fun _ _ ↦ inferInstance
  have hiff := Equiv.card_subtype_eq_prod_bregmanWeight_iff (fun i j : n ↦ M i j = 1) ⟨f₀, hf₀⟩
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ hiff
  · exact (congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr (Equiv.refl _))).trans h
  · exact (congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr (Equiv.refl _))).trans h

/-- **Brégman–Minc Permanent Equality Characterization (`ℤ` `{0, 1}`-matrix form)**: for a
`{0, 1}`-matrix `M : Matrix n n ℤ` with positive permanent,
`(M.permanent : ℝ) = ∏ i, Real.bregmanWeight (M.rowSupportCard i)` if and only if `M` is
rectangular (`M i₁ j₁ = 1 → M i₂ j₁ = 1 → M i₁ j₂ = 1 → M i₂ j₂ = 1`). -/
theorem int_permanent_eq_prod_bregmanWeight_iff {M : Matrix n n ℤ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hpos : 0 < M.permanent) :
    (M.permanent : ℝ) = ∏ i : n, Real.bregmanWeight (M.rowSupportCard i) ↔
      ∀ i₁ i₂ j₁ j₂, M i₁ j₁ = 1 → M i₂ j₁ = 1 → M i₁ j₂ = 1 → M i₂ j₂ = 1 := by
  let N : Matrix n n ℕ := M.map Int.toNat
  have hN : ∀ i j, N i j = 0 ∨ N i j = 1 := fun i j ↦ by
    rcases hM i j with h | h <;> simp [N, h]
  have hMN : M = N.map ((↑) : ℕ → ℤ) := by
    ext i j; rcases hM i j with h | h <;> simp [N, h]
  have hperm : M.permanent = (N.permanent : ℤ) := by
    rw [hMN]; simp [permanent]
  have hposN : 0 < N.permanent := by omega
  have hsupp : ∀ i, M.rowSupportCard i = N.rowSupportCard i := fun i ↦ by
    rw [rowSupportCard_eq_card_filter, rowSupportCard_eq_card_filter]
    congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
    rcases hM i j with h | h <;> simp [N, h]
  have h1 : ∀ i j, M i j = 1 ↔ N i j = 1 := fun i j ↦ by
    rcases hM i j with h | h <;> simp [N, h]
  rw [hperm, Int.cast_natCast,
    prod_congr rfl fun i _ ↦ congrArg Real.bregmanWeight (hsupp i),
    nat_permanent_eq_prod_bregmanWeight_iff hN hposN]
  simp only [h1]

omit [DecidableEq n] in
private lemma card_filter_rowSupportCard_eq_mul_classes {M : Matrix n n ℕ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) {f₀ : Perm n} (hf₀ : ∀ i, M i (f₀ i) = 1)
    (hrect : ∀ i₁ i₂ j₁ j₂, M i₁ j₁ = 1 → M i₂ j₁ = 1 → M i₁ j₂ = 1 → M i₂ j₂ = 1) (d : ℕ)
    [Fintype (Quotient (rectSetoid (fun i j : n ↦ M i j = 1) f₀ hf₀ hrect))]
    [DecidableEq (Quotient (rectSetoid (fun i j : n ↦ M i j = 1) f₀ hf₀ hrect))] :
    let S := rectSetoid (fun i j : n ↦ M i j = 1) f₀ hf₀ hrect
    (univ.filter fun i : n ↦ M.rowSupportCard i = d).card =
      d * (univ.filter fun q : Quotient S ↦
        (univ.filter fun i : n ↦ Quotient.mk S i = q).card = d).card := by
  intro S
  have hsupp : ∀ i : n, M.rowSupportCard i =
      (univ.filter fun i' : n ↦ Quotient.mk S i' = Quotient.mk S i).card := fun i ↦ by
    rw [nat_rowSupportCard_eq_filter_one hM i]
    refine card_bij (fun j _ ↦ f₀.symm j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ f₀.symm.injective h) (fun i' hi' ↦ ?_)
    · rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, Quotient.sound (S.symm ?_)⟩
      change M i (f₀ (f₀.symm j)) = 1; simpa using hj.2
    · rw [mem_filter] at hi'
      refine ⟨f₀ i', mem_filter.mpr ⟨mem_univ _, Quotient.exact hi'.2.symm⟩, f₀.symm_apply_apply i'⟩
  let Q_d : Finset (Quotient S) :=
    univ.filter fun q : Quotient S ↦ (univ.filter fun i : n ↦ Quotient.mk S i = q).card = d
  have hmaps : ∀ i ∈ univ.filter (fun i : n ↦ M.rowSupportCard i = d),
      Quotient.mk S i ∈ Q_d := fun i hi ↦ by
    rw [mem_filter] at hi ⊢
    exact ⟨mem_univ _, by rw [← hsupp i]; exact hi.2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ q ∈ Q_d,
      ((univ.filter fun i : n ↦ M.rowSupportCard i = d).filter
        fun i : n ↦ Quotient.mk S i = q).card = d := fun q hq ↦ by
    have hq_card := (mem_filter.mp hq).2
    rw [← hq_card]
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hi; rw [hsupp i, hi, hq_card]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

/-- **Block-size divisibility for rectangular `{0, 1}`-matrices**: in a rectangular `{0, 1}`-matrix
`M : Matrix n n ℕ` with positive permanent, every degree `d` divides the number of rows having
row-support cardinality `d`. -/
theorem dvd_card_filter_rowSupportCard_of_rectangular {M : Matrix n n ℕ}
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hpos : 0 < M.permanent)
    (hrect : ∀ i₁ i₂ j₁ j₂, M i₁ j₁ = 1 → M i₂ j₁ = 1 → M i₁ j₂ = 1 → M i₂ j₂ = 1) (d : ℕ) :
    d ∣ (univ.filter fun i : n ↦ M.rowSupportCard i = d).card := by
  classical
  rw [nat_permanent_eq_card_perm hM] at hpos
  obtain ⟨⟨f₀, hf₀⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨_, card_filter_rowSupportCard_eq_mul_classes hM hf₀ hrect d⟩

/-- **Uniqueness up to row/column permutation for rectangular `{0, 1}`-matrices**: two rectangular
`{0, 1}`-matrices `M₁, M₂ : Matrix n n ℕ` with positive permanent and identical row-support-
cardinality multiplicities are permutation equivalent (`M₂ = M₁.submatrix e₁ e₂`). -/
theorem exists_submatrix_eq_of_rectangular_of_rowSupportCard_eq {M₁ M₂ : Matrix n n ℕ}
    (hM₁ : ∀ i j, M₁ i j = 0 ∨ M₁ i j = 1) (hM₂ : ∀ i j, M₂ i j = 0 ∨ M₂ i j = 1)
    (hpos₁ : 0 < M₁.permanent) (hpos₂ : 0 < M₂.permanent)
    (hrect₁ : ∀ i₁ i₂ j₁ j₂, M₁ i₁ j₁ = 1 → M₁ i₂ j₁ = 1 → M₁ i₁ j₂ = 1 → M₁ i₂ j₂ = 1)
    (hrect₂ : ∀ i₁ i₂ j₁ j₂, M₂ i₁ j₁ = 1 → M₂ i₂ j₁ = 1 → M₂ i₁ j₂ = 1 → M₂ i₂ j₂ = 1)
    (hdist : ∀ d : ℕ, (univ.filter fun i : n ↦ M₁.rowSupportCard i = d).card =
      (univ.filter fun i : n ↦ M₂.rowSupportCard i = d).card) :
    ∃ e₁ e₂ : Perm n, M₂ = M₁.submatrix e₁ e₂ := by
  classical
  rw [nat_permanent_eq_card_perm hM₁] at hpos₁
  rw [nat_permanent_eq_card_perm hM₂] at hpos₂
  obtain ⟨⟨f₁, hf₁⟩⟩ := Fintype.card_pos_iff.mp hpos₁
  obtain ⟨⟨f₂, hf₂⟩⟩ := Fintype.card_pos_iff.mp hpos₂
  let S₁ := rectSetoid (fun i j : n ↦ M₁ i j = 1) f₁ hf₁ hrect₁
  let S₂ := rectSetoid (fun i j : n ↦ M₂ i j = 1) f₂ hf₂ hrect₂
  let sz₁ : Quotient S₁ → ℕ := fun q ↦ (univ.filter fun i : n ↦ Quotient.mk S₁ i = q).card
  let sz₂ : Quotient S₂ → ℕ := fun q ↦ (univ.filter fun i : n ↦ Quotient.mk S₂ i = q).card
  have hsz₁_pos : ∀ q, 0 < sz₁ q := fun q ↦ by
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  have hsz₂_pos : ∀ q, 0 < sz₂ q := fun q ↦ by
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  have hclass_eq : ∀ d : ℕ,
      Fintype.card {q : Quotient S₂ // sz₂ q = d} =
        Fintype.card {q : Quotient S₁ // sz₁ q = d} := fun d ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hd : d = 0
    · subst hd
      have h1 : (univ.filter fun q : Quotient S₁ ↦ sz₁ q = 0).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun q _ ↦ (hsz₁_pos q).ne')
      have h2 : (univ.filter fun q : Quotient S₂ ↦ sz₂ q = 0).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun q _ ↦ (hsz₂_pos q).ne')
      rw [h1, h2]
    · have h1 := card_filter_rowSupportCard_eq_mul_classes hM₁ hf₁ hrect₁ d
      have h2 := card_filter_rowSupportCard_eq_mul_classes hM₂ hf₂ hrect₂ d
      have hmul : d * (univ.filter fun q : Quotient S₂ ↦ sz₂ q = d).card =
          d * (univ.filter fun q : Quotient S₁ ↦ sz₁ q = d).card := by
        simpa [sz₁, sz₂, S₁, S₂] using h2.symm.trans ((hdist d).symm.trans h1)
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) hmul
  let φd : ∀ d : ℕ, {q : Quotient S₂ // sz₂ q = d} ≃ {q : Quotient S₁ // sz₁ q = d} :=
    fun d ↦ Fintype.equivOfCardEq (hclass_eq d)
  let φ : Quotient S₂ ≃ Quotient S₁ :=
    ⟨fun q₂ ↦ (φd (sz₂ q₂) ⟨q₂, rfl⟩).val,
     fun q₁ ↦ ((φd (sz₁ q₁)).symm ⟨q₁, rfl⟩).val,
     fun q₂ ↦ by
       have hsz : sz₁ (φd (sz₂ q₂) ⟨q₂, rfl⟩).val = sz₂ q₂ := (φd (sz₂ q₂) ⟨q₂, rfl⟩).property
       have hcong : ∀ {d₁ d₂ : ℕ} (_ : d₁ = d₂) (x : Quotient S₁)
           (hx₁ : sz₁ x = d₁) (hx₂ : sz₁ x = d₂),
           ((φd d₁).symm ⟨x, hx₁⟩).val = ((φd d₂).symm ⟨x, hx₂⟩).val := fun h _ _ _ ↦ by
         subst h; rfl
       calc ((φd (sz₁ (φd (sz₂ q₂) ⟨q₂, rfl⟩).val)).symm
               ⟨(φd (sz₂ q₂) ⟨q₂, rfl⟩).val, rfl⟩).val
           = ((φd (sz₂ q₂)).symm ⟨(φd (sz₂ q₂) ⟨q₂, rfl⟩).val, hsz⟩).val :=
               hcong hsz _ rfl hsz
         _ = ((φd (sz₂ q₂)).symm (φd (sz₂ q₂) ⟨q₂, rfl⟩)).val := rfl
         _ = q₂ := by simp,
     fun q₁ ↦ by
       have hsz : sz₂ ((φd (sz₁ q₁)).symm ⟨q₁, rfl⟩).val = sz₁ q₁ :=
         ((φd (sz₁ q₁)).symm ⟨q₁, rfl⟩).property
       have hcong : ∀ {d₁ d₂ : ℕ} (_ : d₁ = d₂) (x : Quotient S₂)
           (hx₁ : sz₂ x = d₁) (hx₂ : sz₂ x = d₂),
           (φd d₁ ⟨x, hx₁⟩).val = (φd d₂ ⟨x, hx₂⟩).val := fun h _ _ _ ↦ by
         subst h; rfl
       calc (φd (sz₂ ((φd (sz₁ q₁)).symm ⟨q₁, rfl⟩).val)
               ⟨((φd (sz₁ q₁)).symm ⟨q₁, rfl⟩).val, rfl⟩).val
           = (φd (sz₁ q₁) ⟨((φd (sz₁ q₁)).symm ⟨q₁, rfl⟩).val, hsz⟩).val :=
               hcong hsz _ rfl hsz
         _ = (φd (sz₁ q₁) ((φd (sz₁ q₁)).symm ⟨q₁, rfl⟩)).val := rfl
         _ = q₁ := by simp⟩
  have hφ_sz : ∀ q₂ : Quotient S₂, sz₁ (φ q₂) = sz₂ q₂ := fun q₂ ↦ (φd (sz₂ q₂) ⟨q₂, rfl⟩).property
  let ψ : ∀ q₂ : Quotient S₂,
      {i : n // Quotient.mk S₂ i = q₂} ≃ {i : n // Quotient.mk S₁ i = φ q₂} := fun q₂ ↦
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (hφ_sz q₂).symm)
  let σ₂ : n ≃ Σ q₂ : Quotient S₂, {i : n // Quotient.mk S₂ i = q₂} :=
    (Equiv.sigmaFiberEquiv (Quotient.mk S₂)).symm
  let σ₁ : (Σ q₁ : Quotient S₁, {i : n // Quotient.mk S₁ i = q₁}) ≃ n :=
    Equiv.sigmaFiberEquiv (Quotient.mk S₁)
  let e₁ : Perm n := (σ₂.trans (Equiv.sigmaCongr φ ψ)).trans σ₁
  have he₁_q : ∀ i : n, Quotient.mk S₁ (e₁ i) = φ (Quotient.mk S₂ i) := fun i ↦ by
    change Quotient.mk S₁ (ψ (Quotient.mk S₂ i) ⟨i, rfl⟩).val = φ (Quotient.mk S₂ i)
    exact (ψ (Quotient.mk S₂ i) ⟨i, rfl⟩).property
  let e₂ : Perm n := f₂.symm.trans (e₁.trans f₁)
  refine ⟨e₁, e₂, ?_⟩
  ext i j
  have hiff : M₂ i j = 1 ↔ M₁ (e₁ i) (e₂ j) = 1 := by
    have h1 : M₂ i j = 1 ↔ S₂.r i (f₂.symm j) := by
      change M₂ i j = 1 ↔ M₂ i (f₂ (f₂.symm j)) = 1; simp
    have h2 : M₁ (e₁ i) (e₂ j) = 1 ↔ S₁.r (e₁ i) (e₁ (f₂.symm j)) := by
      change M₁ (e₁ i) (f₁ (e₁ (f₂.symm j))) = 1 ↔ M₁ (e₁ i) (f₁ (e₁ (f₂.symm j))) = 1; rfl
    rw [h1, h2]
    constructor
    · intro h
      refine Quotient.exact ?_
      rw [he₁_q i, he₁_q (f₂.symm j), Quotient.sound h]
    · intro h
      have hq : φ (Quotient.mk S₂ i) = φ (Quotient.mk S₂ (f₂.symm j)) := by
        rw [← he₁_q i, ← he₁_q (f₂.symm j)]; exact Quotient.sound h
      exact Quotient.exact (φ.injective hq)
  change M₂ i j = M₁ (e₁ i) (e₂ j)
  rcases hM₂ i j with h2 | h2 <;> rcases hM₁ (e₁ i) (e₂ j) with h1 | h1
  · rw [h2, h1]
  · exact False.elim (by have := hiff.mpr h1; omega)
  · exact False.elim (by have := hiff.mp h2; omega)
  · rw [h2, h1]

end BregmanPermanentEquality

end Matrix
