/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Dobrushin Ergodicity Coefficient: Rank-One Kernel, Convexity, and Seneta's Spectral Bound

This module develops structural, convex-analytic, and spectral properties of
`Matrix.dobrushinCoeff` (`PaperLib.LinearAlgebra.Matrix.DobrushinSpan`) on finite-state
row-stochastic matrices (`Matrix.rowStochastic`):

1. **Identity matrix and total-variation representation**:
   `Matrix.half_sum_abs_sub_eq_one_sub_sum_min`, `Matrix.half_sum_abs_sub_eq_sup'_set`,
   `Matrix.dobrushinCoeff_eq_sup'_half_sum_abs_sub`,
   `Matrix.half_sum_abs_sub_le_dobrushinCoeff`,
   `Matrix.dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le`, and `Matrix.dobrushinCoeff_one`.
2. **Zero kernel and rank-one characterization**:
   `Matrix.dobrushinCoeff_eq_zero_iff_rows_eq` and `Matrix.dobrushinCoeff_eq_zero_iff_rank_eq_one`.
3. **Convexity on row-stochastic matrices**:
   `Matrix.dobrushinCoeff_convex_comb_le`, `Matrix.convexOn_dobrushinCoeff`, and
   `Matrix.dobrushinCoeff_sum_smul_le`.
4. **Seneta's spectral bound**:
   `Matrix.norm_le_dobrushinCoeff_of_mulVec_eq_smul`,
   `Matrix.norm_le_dobrushinCoeff_of_mem_spectrum_ne_one`,
   `Matrix.one_le_dobrushinCoeff_of_two_le_rootMultiplicity`,
   `Matrix.norm_le_dobrushinCoeff_of_subdominant_root`,
   `Matrix.sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff`, and
   `Matrix.one_sub_dobrushinCoeff_le_one_sub_sSup_subdominant_eigenvalue_norm`.
5. **Finite-state spectral witnesses**:
   `Matrix.subdominant_eigenvalue_lt_dobrushinCoeff_fin_three_witness` and
   `Matrix.subdominant_eigenvalue_eq_dobrushinCoeff_fin_two_witness`.

## Main declarations

* `Matrix.half_sum_abs_sub_eq_one_sub_sum_min`, `Matrix.half_sum_abs_sub_eq_sup'_set`,
  `Matrix.dobrushinCoeff_eq_sup'_half_sum_abs_sub`,
  `Matrix.half_sum_abs_sub_le_dobrushinCoeff`,
  `Matrix.dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le`, `Matrix.dobrushinCoeff_one`
* `Matrix.dobrushinCoeff_eq_zero_iff_rows_eq`, `Matrix.dobrushinCoeff_eq_zero_iff_rank_eq_one`
* `Matrix.dobrushinCoeff_convex_comb_le`, `Matrix.convexOn_dobrushinCoeff`,
  `Matrix.dobrushinCoeff_sum_smul_le`
* `Matrix.norm_le_dobrushinCoeff_of_mulVec_eq_smul`,
  `Matrix.norm_le_dobrushinCoeff_of_mem_spectrum_ne_one`,
  `Matrix.one_le_dobrushinCoeff_of_two_le_rootMultiplicity`,
  `Matrix.norm_le_dobrushinCoeff_of_subdominant_root`,
  `Matrix.sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff`,
  `Matrix.one_sub_dobrushinCoeff_le_one_sub_sSup_subdominant_eigenvalue_norm`
* `Matrix.subdominant_eigenvalue_lt_dobrushinCoeff_fin_three_witness`,
  `Matrix.subdominant_eigenvalue_eq_dobrushinCoeff_fin_two_witness`

## References

* Przemysław Rola, *An equality condition for the Dobrushin bound on attention rollout and how
  often it holds in trained transformers*, arXiv:2610.05558 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Identity matrix and total-variation representation -/

section TvRepresentation

variable {ι : Type*} [Fintype ι]

/-- Set-supremum formula for the total-variation distance between two finite real functions with
equal total sum: `(1 / 2 : ℝ) * ∑ k, |p k - q k| = sup_{S} |∑ k ∈ S, (p k - q k)|`. -/
theorem half_sum_abs_sub_eq_sup'_set {p q : ι → ℝ} (heq : ∑ k : ι, p k = ∑ k : ι, q k) :
    (1 / 2 : ℝ) * ∑ k : ι, |p k - q k| =
      Finset.univ.sup' Finset.univ_nonempty (fun S : Finset ι ↦ |∑ k ∈ S, (p k - q k)|) := by
  classical
  have hzero : ∑ k : ι, (p k - q k) = 0 := by
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have hcompl (S : Finset ι) : ∑ k ∈ Sᶜ, (p k - q k) = -∑ k ∈ S, (p k - q k) := by
    have hsum := Finset.sum_add_sum_compl S (fun k ↦ p k - q k)
    linarith [hzero]
  have hle (S : Finset ι) : |∑ k ∈ S, (p k - q k)| ≤ (1 / 2 : ℝ) * ∑ k : ι, |p k - q k| := by
    have h2 : 2 * |∑ k ∈ S, (p k - q k)| ≤ ∑ k : ι, |p k - q k| := by
      calc 2 * |∑ k ∈ S, (p k - q k)|
        _ = |∑ k ∈ S, (p k - q k)| + |∑ k ∈ Sᶜ, (p k - q k)| := by
            rw [hcompl S, abs_neg]; ring
        _ ≤ (∑ k ∈ S, |p k - q k|) + (∑ k ∈ Sᶜ, |p k - q k|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ k : ι, |p k - q k| := Finset.sum_add_sum_compl S (fun k ↦ |p k - q k|)
    linarith
  let S₀ : Finset ι := Finset.univ.filter (fun k ↦ q k ≤ p k)
  have hS₀_pos : ∑ k ∈ S₀, |p k - q k| = ∑ k ∈ S₀, (p k - q k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hk).2)
  have hS₀_neg : ∑ k ∈ S₀ᶜ, |p k - q k| = -∑ k ∈ S₀ᶜ, (p k - q k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : ¬q k ≤ p k := fun hle' ↦
      (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle'⟩)
    exact abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hk'))
  have hS₀_nonneg : 0 ≤ ∑ k ∈ S₀, (p k - q k) :=
    Finset.sum_nonneg fun k hk ↦ sub_nonneg.mpr (Finset.mem_filter.mp hk).2
  have hge : (1 / 2 : ℝ) * ∑ k : ι, |p k - q k| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun S : Finset ι ↦ |∑ k ∈ S, (p k - q k)|) := by
    have hhalf : (1 / 2 : ℝ) * ∑ k : ι, |p k - q k| = |∑ k ∈ S₀, (p k - q k)| := by
      have htot : ∑ k : ι, |p k - q k| = 2 * |∑ k ∈ S₀, (p k - q k)| := by
        rw [← Finset.sum_add_sum_compl S₀ (fun k ↦ |p k - q k|), hS₀_pos, hS₀_neg,
          hcompl S₀, neg_neg, abs_of_nonneg hS₀_nonneg]
        ring
      linarith
    rw [hhalf]
    exact Finset.le_sup' (f := fun S : Finset ι ↦ |∑ k ∈ S, (p k - q k)|) (Finset.mem_univ S₀)
  exact le_antisymm hge (Finset.sup'_le _ _ fun S _ ↦ hle S)

variable [DecidableEq ι]

/-- Pairwise overlap formula for row total-variation distance: for any row-stochastic matrix `P`
and rows `i, j`, `(1 / 2 : ℝ) * ∑ k, |P i k - P j k| = 1 - ∑ k, min (P i k) (P j k)`. -/
theorem half_sum_abs_sub_eq_one_sub_sum_min {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (i j : ι) :
    (1 / 2 : ℝ) * ∑ k : ι, |P i k - P j k| = 1 - ∑ k : ι, min (P i k) (P j k) := by
  have hpoint (k : ι) : |P i k - P j k| = P i k + P j k - 2 * min (P i k) (P j k) := by
    rcases le_total (P i k) (P j k) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_row_of_mem_rowStochastic hP i, sum_row_of_mem_rowStochastic hP j]
  ring

variable [Nonempty ι]

/-- For a row-stochastic matrix `P`, `dobrushinCoeff P` equals the maximum pairwise row
total-variation distance `max_{i, j} (1 / 2) * ∑ k, |P i k - P j k|`. -/
theorem dobrushinCoeff_eq_sup'_half_sum_abs_sub
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    dobrushinCoeff P = Finset.univ.sup' Finset.univ_nonempty
      (fun ij : ι × ι ↦ (1 / 2 : ℝ) * ∑ k : ι, |P ij.1 k - P ij.2 k|) := by
  rw [dobrushinCoeff_eq_sup']
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun ij _ ↦ ?_
  exact (half_sum_abs_sub_eq_one_sub_sum_min hP ij.1 ij.2).symm

/-- Every pair of rows of a row-stochastic matrix `P` has total-variation distance at most
`dobrushinCoeff P`. -/
theorem half_sum_abs_sub_le_dobrushinCoeff {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (i j : ι) :
    (1 / 2 : ℝ) * ∑ k : ι, |P i k - P j k| ≤ dobrushinCoeff P := by
  rw [dobrushinCoeff_eq_sup'_half_sum_abs_sub hP]
  exact Finset.le_sup'
    (f := fun ij : ι × ι ↦ (1 / 2 : ℝ) * ∑ k : ι, |P ij.1 k - P ij.2 k|)
    (Finset.mem_univ (i, j))

/-- For a row-stochastic matrix `P`, `dobrushinCoeff P ≤ c` if and only if every pair of rows has
total-variation distance at most `c`. -/
theorem dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) {c : ℝ} :
    dobrushinCoeff P ≤ c ↔ ∀ i j : ι, (1 / 2 : ℝ) * ∑ k : ι, |P i k - P j k| ≤ c := by
  rw [dobrushinCoeff_eq_sup'_half_sum_abs_sub hP, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ij _ ↦ h ij.1 ij.2⟩

/-- On a nontrivial finite index type (`[Nontrivial ι]`), the identity matrix has Dobrushin
coefficient `1`. -/
@[simp, grind =]
theorem dobrushinCoeff_one [Nontrivial ι] : dobrushinCoeff (1 : Matrix ι ι ℝ) = 1 := by
  refine le_antisymm (dobrushinCoeff_le_one (Submonoid.one_mem _)) ?_
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine (le_of_eq ?_).trans (half_sum_abs_sub_le_dobrushinCoeff (Submonoid.one_mem _) i j)
  rw [half_sum_abs_sub_eq_one_sub_sum_min (Submonoid.one_mem _) i j]
  have hmin (k : ι) : min ((1 : Matrix ι ι ℝ) i k) ((1 : Matrix ι ι ℝ) j k) = 0 := by
    by_cases hik : i = k
    · subst hik; simp [hij.symm]
    · rw [Matrix.one_apply_ne hik]
      exact min_eq_left (nonneg_of_mem_rowStochastic (Submonoid.one_mem _))
  simp [hmin]

end TvRepresentation

/-! ### 2. Zero characterization and rank-one equivalence -/

section RankOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A row-stochastic matrix `P` has `dobrushinCoeff P = 0` if and only if all rows of `P`
coincide. -/
theorem dobrushinCoeff_eq_zero_iff_rows_eq {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    dobrushinCoeff P = 0 ↔ ∀ i j : ι, P i = P j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ le_antisymm
    ((dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le hP).mpr fun i j ↦ by simp [h i j])
    (dobrushinCoeff_nonneg hP)⟩
  have hle : (1 / 2 : ℝ) * ∑ k : ι, |P i k - P j k| ≤ 0 :=
    h ▸ half_sum_abs_sub_le_dobrushinCoeff hP i j
  have hsum0 : ∑ k : ι, |P i k - P j k| = 0 := by
    have hnonneg : 0 ≤ ∑ k : ι, |P i k - P j k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    linarith
  have hall : ∀ k ∈ Finset.univ, |P i k - P j k| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg _).mp hsum0
  ext k
  exact sub_eq_zero.mp (abs_eq_zero.mp (hall k (Finset.mem_univ k)))

/-- A row-stochastic matrix `P` on a nonempty finite state space satisfies `dobrushinCoeff P = 0` if
and only if `P.rank = 1`. -/
theorem dobrushinCoeff_eq_zero_iff_rank_eq_one {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    dobrushinCoeff P = 0 ↔ P.rank = 1 := by
  constructor
  · intro hd
    have hrows := (dobrushinCoeff_eq_zero_iff_rows_eq hP).mp hd
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hvec : P = Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (P i₀) := by
      ext i j
      simp [Matrix.vecMulVec_apply, congrFun (hrows i i₀) j]
    have hle : P.rank ≤ 1 := by
      rw [hvec]; exact Matrix.rank_vecMulVec_le _ _
    have hne0 : P ≠ 0 := by
      intro hz
      have hsum := sum_row_of_mem_rowStochastic hP i₀
      have hp0 : ∀ j : ι, P i₀ j = 0 := fun j ↦ by
        simpa using congrFun (congrFun hz i₀) j
      simp [hp0] at hsum
    have hpos : 0 < P.rank := by
      refine Nat.pos_of_ne_zero fun hr ↦ hne0 ?_
      rw [← finrank_span_range_row] at hr
      ext i j
      have hspan : Submodule.span ℝ (Set.range P.row) = ⊥ :=
        Submodule.finrank_eq_zero.mp hr
      have hmem : P.row i ∈ Submodule.span ℝ (Set.range P.row) :=
        Submodule.subset_span ⟨i, rfl⟩
      rw [hspan, Submodule.mem_bot] at hmem
      simpa using congrFun hmem j
    omega
  · intro hrank
    rw [← finrank_span_range_row] at hrank
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hrow0 : P.row i₀ ≠ 0 := by
      intro h0
      have hsum := sum_row_of_mem_rowStochastic hP i₀
      have : ∀ k, P i₀ k = 0 := fun k ↦ congrFun h0 k
      simp [this] at hsum
    let S := Submodule.span ℝ (Set.range P.row)
    have hle : Submodule.span ℝ ({P.row i₀} : Set (ι → ℝ)) ≤ S :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨i₀, rfl⟩))
    have hfin1 : Module.finrank ℝ ↥(Submodule.span ℝ ({P.row i₀} : Set (ι → ℝ))) = 1 :=
      finrank_span_singleton hrow0
    have heqS : Submodule.span ℝ ({P.row i₀} : Set (ι → ℝ)) = S :=
      Submodule.eq_of_le_of_finrank_eq hle (hfin1.trans hrank.symm)
    refine (dobrushinCoeff_eq_zero_iff_rows_eq hP).mpr fun i j ↦ ?_
    have hrow_eq (m : ι) : P.row m = P.row i₀ := by
      have hm : P.row m ∈ Submodule.span ℝ ({P.row i₀} : Set (ι → ℝ)) := by
        rw [heqS]; exact Submodule.subset_span ⟨m, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      have hsum_eq : ∑ k : ι, (c • P.row i₀) k = ∑ k : ι, P.row m k :=
        congrArg (∑ k : ι, · k) hc
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, row_apply,
        sum_row_of_mem_rowStochastic hP] at hsum_eq
      rw [← hc, show c = 1 by linarith, one_smul]
    ext k
    exact congrFun ((hrow_eq i).trans (hrow_eq j).symm) k

end RankOne

/-! ### 3. Convexity on row-stochastic matrices -/

section Convexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Binary convexity inequality for `Matrix.dobrushinCoeff` on `rowStochastic ℝ ι`. -/
theorem dobrushinCoeff_convex_comb_le {P Q : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hQ : Q ∈ rowStochastic ℝ ι)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    dobrushinCoeff (a • P + b • Q) ≤ a * dobrushinCoeff P + b * dobrushinCoeff Q := by
  rw [dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le (convex_rowStochastic hP hQ ha hb hab)]
  intro i j
  calc (1 / 2 : ℝ) * ∑ k : ι, |(a • P + b • Q) i k - (a • P + b • Q) j k|
    _ = (1 / 2 : ℝ) * ∑ k : ι, |a * (P i k - P j k) + b * (Q i k - Q j k)| := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring_nf
    _ ≤ (1 / 2 : ℝ) * ∑ k : ι, (a * |P i k - P j k| + b * |Q i k - Q j k|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]))
          (by norm_num)
    _ = a * ((1 / 2 : ℝ) * ∑ k : ι, |P i k - P j k|) +
          b * ((1 / 2 : ℝ) * ∑ k : ι, |Q i k - Q j k|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ a * dobrushinCoeff P + b * dobrushinCoeff Q :=
        add_le_add (mul_le_mul_of_nonneg_left (half_sum_abs_sub_le_dobrushinCoeff hP i j) ha)
          (mul_le_mul_of_nonneg_left (half_sum_abs_sub_le_dobrushinCoeff hQ i j) hb)

/-- `Matrix.dobrushinCoeff` is a convex function on the set of row-stochastic matrices
`rowStochastic ℝ ι`. -/
theorem convexOn_dobrushinCoeff :
    ConvexOn ℝ (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) dobrushinCoeff :=
  ⟨convex_rowStochastic, fun _ hP _ hQ _ _ ha hb hab ↦
    dobrushinCoeff_convex_comb_le hP hQ ha hb hab⟩

/-- Finite-sum convexity inequality for `Matrix.dobrushinCoeff` on row-stochastic matrices. -/
theorem dobrushinCoeff_sum_smul_le {η : Type*} {s : Finset η} {w : η → ℝ}
    (hw : ∀ h ∈ s, 0 ≤ w h) (hsum : ∑ h ∈ s, w h = 1) {P : η → Matrix ι ι ℝ}
    (hP : ∀ h ∈ s, P h ∈ rowStochastic ℝ ι) :
    dobrushinCoeff (∑ h ∈ s, w h • P h) ≤ ∑ h ∈ s, w h * dobrushinCoeff (P h) := by
  have hstoch : ∑ h ∈ s, w h • P h ∈ rowStochastic ℝ ι := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.sum_apply]
      exact Finset.sum_nonneg fun h hh ↦
        mul_nonneg (hw h hh) (nonneg_of_mem_rowStochastic (hP h hh))
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      calc ∑ h ∈ s, ∑ k : ι, w h * P h i k
        _ = ∑ h ∈ s, w h * ∑ k : ι, P h i k :=
            Finset.sum_congr rfl fun h _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ h ∈ s, w h := Finset.sum_congr rfl fun h hh ↦ by
            rw [sum_row_of_mem_rowStochastic (hP h hh) i, mul_one]
        _ = 1 := hsum
  rw [dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le hstoch]
  intro i j
  calc (1 / 2 : ℝ) * ∑ k : ι, |(∑ h ∈ s, w h • P h) i k - (∑ h ∈ s, w h • P h) j k|
    _ = (1 / 2 : ℝ) * ∑ k : ι, |∑ h ∈ s, w h * (P h i k - P h j k)| := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
          mul_sub]
    _ ≤ (1 / 2 : ℝ) * ∑ k : ι, ∑ h ∈ s, w h * |P h i k - P h j k| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun h hh ↦ by
            rw [abs_mul, abs_of_nonneg (hw h hh)])) (by norm_num)
    _ = ∑ h ∈ s, w h * ((1 / 2 : ℝ) * ∑ k : ι, |P h i k - P h j k|) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [← Finset.mul_sum]; ring
    _ ≤ ∑ h ∈ s, w h * dobrushinCoeff (P h) :=
        Finset.sum_le_sum fun h hh ↦
          mul_le_mul_of_nonneg_left (half_sum_abs_sub_le_dobrushinCoeff (hP h hh) i j) (hw h hh)

end Convexity

/-! ### 4. Seneta's spectral bound -/

section SenetaSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Seneta's spectral bound (eigenvector form)**: any eigenvalue `μ ∈ ℂ` of a row-stochastic
matrix `P` with a non-constant complex eigenvector `z` satisfies `‖μ‖ ≤ dobrushinCoeff P`. -/
theorem norm_le_dobrushinCoeff_of_mulVec_eq_smul {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) {μ : ℂ} {z : ι → ℂ}
    (hz : ∃ i j : ι, z i ≠ z j) (heig : (P.map Complex.ofReal) *ᵥ z = μ • z) :
    ‖μ‖ ≤ dobrushinCoeff P := by
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ij : ι × ι ↦ ‖z ij.1 - z ij.2‖)
  obtain ⟨⟨i₀, j₀⟩, _, hij₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ij : ι × ι ↦ ‖z ij.1 - z ij.2‖)
  have hD_eq : D = ‖z i₀ - z j₀‖ := hij₀
  have hD_pos : 0 < D := by
    rcases hz with ⟨i, j, hij⟩
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr hij)).trans_le
      (Finset.le_sup' (f := fun ij : ι × ι ↦ ‖z ij.1 - z ij.2‖) (Finset.mem_univ (i, j)))
  have hle_D (k m : ι) : ‖z k - z m‖ ≤ D :=
    Finset.le_sup' (f := fun ij : ι × ι ↦ ‖z ij.1 - z ij.2‖) (Finset.mem_univ (k, m))
  let p : ι → ℝ := fun k ↦ P i₀ k - min (P i₀ k) (P j₀ k)
  let q : ι → ℝ := fun m ↦ P j₀ m - min (P i₀ m) (P j₀ m)
  set s : ℝ := (1 / 2 : ℝ) * ∑ k : ι, |P i₀ k - P j₀ k|
  have hp_nonneg (k : ι) : 0 ≤ p k := sub_nonneg.mpr (min_le_left _ _)
  have hq_nonneg (m : ι) : 0 ≤ q m := sub_nonneg.mpr (min_le_right _ _)
  have hp_sum : ∑ k : ι, p k = s := by
    simp only [p, Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hP i₀, s,
      half_sum_abs_sub_eq_one_sub_sum_min hP i₀ j₀]
  have hq_sum : ∑ m : ι, q m = s := by
    simp only [q, Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hP j₀, s,
      half_sum_abs_sub_eq_one_sub_sum_min hP i₀ j₀]
  have hpq_sub (k : ι) : p k - q k = P i₀ k - P j₀ k :=
    sub_sub_sub_cancel_right (P i₀ k) (P j₀ k) (min (P i₀ k) (P j₀ k))
  have hs_nonneg : 0 ≤ s :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
  have hs_le : s ≤ dobrushinCoeff P := half_sum_abs_sub_le_dobrushinCoeff hP i₀ j₀
  have hμz : μ * (z i₀ - z j₀) = ∑ k : ι, ((p k - q k : ℝ) : ℂ) * z k := by
    have hi₀ := congrFun heig i₀
    have hj₀ := congrFun heig j₀
    simp only [Pi.smul_apply, smul_eq_mul] at hi₀ hj₀
    rw [mul_sub, ← hi₀, ← hj₀]
    simp only [mulVec, dotProduct, map_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpq_sub k, Complex.ofReal_sub, sub_mul]
  by_cases hs0 : s = 0
  · have hsum0 : ∑ k : ι, |P i₀ k - P j₀ k| = 0 := by
      have hnonneg : 0 ≤ ∑ k : ι, |P i₀ k - P j₀ k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      have hs' : (1 / 2 : ℝ) * ∑ k : ι, |P i₀ k - P j₀ k| = 0 := hs0
      linarith
    have hall : ∀ k ∈ Finset.univ, |P i₀ k - P j₀ k| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg _).mp hsum0
    have hμz0 : μ * (z i₀ - z j₀) = 0 := by
      rw [hμz]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : P i₀ k = P j₀ k := sub_eq_zero.mp (abs_eq_zero.mp (hall k (Finset.mem_univ k)))
      rw [hpq_sub, hk, sub_self, Complex.ofReal_zero, zero_mul]
    have hz_ne : z i₀ - z j₀ ≠ 0 := fun h ↦ hD_pos.ne' (by rw [hD_eq, h, norm_zero])
    have hμ0 : μ = 0 := (mul_eq_zero.mp hμz0).resolve_right hz_ne
    rw [hμ0, norm_zero]
    exact dobrushinCoeff_nonneg hP
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    have hprod_sum : ∑ x : ι × ι, p x.1 * q x.2 = s * s := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hq_sum, ← Finset.sum_mul, hp_sum]
    have hident : (s : ℂ) * (μ * (z i₀ - z j₀)) =
        ∑ x : ι × ι, (p x.1 : ℂ) * (q x.2 : ℂ) * (z x.1 - z x.2) := by
      have h1 : (∑ k : ι, ∑ m : ι, (p k : ℂ) * (q m : ℂ) * z k) =
          (s : ℂ) * ∑ k : ι, (p k : ℂ) * z k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ∑ m : ι, (p k : ℂ) * (q m : ℂ) * z k
          _ = (∑ m : ι, (q m : ℂ)) * ((p k : ℂ) * z k) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = (s : ℂ) * ((p k : ℂ) * z k) := by rw [← Complex.ofReal_sum, hq_sum]
      have h2 : (∑ k : ι, ∑ m : ι, (p k : ℂ) * (q m : ℂ) * z m) =
          (s : ℂ) * ∑ m : ι, (q m : ℂ) * z m := by
        calc ∑ k : ι, ∑ m : ι, (p k : ℂ) * (q m : ℂ) * z m
          _ = ∑ k : ι, (p k : ℂ) * ∑ m : ι, (q m : ℂ) * z m :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ = (∑ k : ι, (p k : ℂ)) * ∑ m : ι, (q m : ℂ) * z m := (Finset.sum_mul ..).symm
          _ = (s : ℂ) * ∑ m : ι, (q m : ℂ) * z m := by rw [← Complex.ofReal_sum, hp_sum]
      calc (s : ℂ) * (μ * (z i₀ - z j₀))
        _ = (s : ℂ) * ∑ k : ι, ((p k : ℂ) * z k - (q k : ℂ) * z k) := by
            rw [hμz]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Complex.ofReal_sub, sub_mul]
        _ = (∑ k : ι, ∑ m : ι, (p k : ℂ) * (q m : ℂ) * z k) -
              (∑ k : ι, ∑ m : ι, (p k : ℂ) * (q m : ℂ) * z m) := by
            rw [Finset.sum_sub_distrib, mul_sub, h1, h2]
        _ = ∑ x : ι × ι, (p x.1 : ℂ) * (q x.2 : ℂ) * (z x.1 - z x.2) := by
            rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hnorm_ineq : (s * D) * ‖μ‖ ≤ (s * D) * dobrushinCoeff P := by
      calc (s * D) * ‖μ‖
        _ = ‖(s : ℂ) * (μ * (z i₀ - z j₀))‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, ← hD_eq]
            ring
        _ ≤ ∑ x : ι × ι, ‖(p x.1 : ℂ) * (q x.2 : ℂ) * (z x.1 - z x.2)‖ := by
            rw [hident]; exact norm_sum_le _ _
        _ = ∑ x : ι × ι, p x.1 * q x.2 * ‖z x.1 - z x.2‖ :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (hp_nonneg x.1), Real.norm_of_nonneg (hq_nonneg x.2)]
        _ ≤ ∑ x : ι × ι, p x.1 * q x.2 * D :=
            Finset.sum_le_sum fun x _ ↦
              mul_le_mul_of_nonneg_left (hle_D x.1 x.2)
                (mul_nonneg (hp_nonneg x.1) (hq_nonneg x.2))
        _ = (s * s) * D := by rw [← Finset.sum_mul, hprod_sum]
        _ = (s * D) * s := by ring
        _ ≤ (s * D) * dobrushinCoeff P :=
            mul_le_mul_of_nonneg_left hs_le (mul_pos hs_pos hD_pos).le
    exact le_of_mul_le_mul_left hnorm_ineq (mul_pos hs_pos hD_pos)

/-- Every complex eigenvalue `μ ≠ 1` of a row-stochastic matrix `P` satisfies
`‖μ‖ ≤ dobrushinCoeff P`. -/
theorem norm_le_dobrushinCoeff_of_mem_spectrum_ne_one {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (P.map Complex.ofReal)) (hne : μ ≠ 1) :
    ‖μ‖ ≤ dobrushinCoeff P := by
  obtain ⟨z, hz_ne, heig⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  refine norm_le_dobrushinCoeff_of_mulVec_eq_smul hP ?_ heig
  by_contra! hconst
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, z i₀ ≠ 0 := Function.ne_iff.mp hz_ne
  have hrow : ((P.map Complex.ofReal) *ᵥ z) i₀ = z i₀ := by
    simp only [mulVec, dotProduct, map_apply, hconst _ i₀, ← Finset.sum_mul]
    rw [← Complex.ofReal_sum, sum_row_of_mem_rowStochastic hP i₀, Complex.ofReal_one, one_mul]
  have heig_i₀ := congrFun heig i₀
  simp only [Pi.smul_apply, smul_eq_mul, hrow] at heig_i₀
  exact hne (mul_right_cancel₀ hi₀ (by simpa using heig_i₀.symm))

/-- If `1` has algebraic multiplicity at least `2` in the complex characteristic polynomial of a
row-stochastic matrix `P`, then `1 ≤ dobrushinCoeff P`. -/
theorem one_le_dobrushinCoeff_of_two_le_rootMultiplicity {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) (hm : 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1) :
    1 ≤ dobrushinCoeff P := by
  have hrm : (P.map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) =
      P.charpoly.rootMultiplicity (1 : ℝ) := by
    rw [show (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map P Complex.ofRealHom, ← map_one Complex.ofRealHom]
    exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1).symm
  rw [hrm] at hm
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let Q : Matrix ι ι ℝ := Matrix.of fun i j ↦ if j = i₀ then 1 else if i = j then 1 else 0
  let R : Matrix ι ι ℝ := Matrix.of fun i k ↦
    if i = i₀ then (if k = i₀ then 1 else 0)
    else (if k = i then 1 else 0) - (if k = i₀ then 1 else 0)
  have hRQ : R * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi; subst hj; simp [R, Q]
    · subst hi; simp [R, Q, hj, Ne.symm hj]
    · subst hj; simp [R, Q, hi, Finset.sum_sub_distrib]
    · have hterm (k : ι) : R i k * Q k j =
          (if k = i then (if k = j then 1 else 0) else 0) -
            (if k = i₀ then (if k = j then 1 else 0) else 0) := by
        simp only [R, Q, Matrix.of_apply, hi, hj, ↓reduceIte]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib]
      simp [Ne.symm hj]
  have hQR : Q * R = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ι)).mp hRQ
  let e : {a : ι // a = i₀} ⊕ {a : ι // a ≠ i₀} ≃ ι := Equiv.sumCompl (· = i₀)
  let M₁₂ : Matrix {a : ι // a = i₀} {a : ι // a ≠ i₀} ℝ :=
    Matrix.of fun _ j ↦ P i₀ j.val
  let B : Matrix {a : ι // a ≠ i₀} {a : ι // a ≠ i₀} ℝ :=
    Matrix.of fun i j ↦ P i.val j.val - P i₀ j.val
  have hre : Matrix.reindex e.symm e.symm (R * P * Q) =
      Matrix.fromBlocks (1 : Matrix {a : ι // a = i₀} {a : ι // a = i₀} ℝ) M₁₂ 0 B := by
    ext a b
    have hRPQ (x y : ι) : (R * P * Q) x y = ∑ k : ι, R x k * (P *ᵥ Q.col y) k := by
      rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, mulVec, dotProduct]
    have hQcol_i₀ : P *ᵥ Q.col i₀ = fun _ ↦ 1 := by
      ext r; simp [Q, mulVec, dotProduct, sum_row_of_mem_rowStochastic hP r]
    have hQcol_ne {y : ι} (hy : y ≠ i₀) : P *ᵥ Q.col y = fun r ↦ P r y := by
      ext r; simp [Q, mulVec, dotProduct, hy]
    rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Subtype.ext_iff, e, Equiv.sumCompl_apply_inl]
      rw [hRPQ, hb, hQcol_i₀, show (if a = i₀ then (1 : ℝ) else 0) = 1 by simp [ha]]
      simp [R, ha]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, M₁₂, Matrix.of_apply, e, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr]
      rw [hRPQ, hQcol_ne hb]
      simp [R, ha]
    · have hb' : b = i₀ := hb
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e, Equiv.sumCompl_apply_inr,
        Equiv.sumCompl_apply_inl]
      rw [hRPQ, hb', hQcol_i₀]
      simp [R, ha, Finset.sum_sub_distrib]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂, B, Matrix.of_apply, e, Equiv.sumCompl_apply_inr]
      rw [hRPQ, hQcol_ne hb]
      simp [R, ha, sub_mul, Finset.sum_sub_distrib]
  have hchar : P.charpoly = (Polynomial.X - Polynomial.C 1) * B.charpoly := by
    have h1 : P.charpoly = (R * P * Q).charpoly := by
      rw [Matrix.charpoly_mul_comm (R * P) Q, ← Matrix.mul_assoc Q R P, hQR, Matrix.one_mul]
    have h2 : (R * P * Q).charpoly =
        (Matrix.reindex e.symm e.symm (R * P * Q)).charpoly :=
      (Matrix.charpoly_reindex e.symm (R * P * Q)).symm
    have h3 : (1 : Matrix {a : ι // a = i₀} {a : ι // a = i₀} ℝ).charpoly =
        Polynomial.X - Polynomial.C 1 := by
      let : Unique {a : ι // a = i₀} := ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨_, ha⟩ ↦ Subtype.ext ha⟩
      change ((Matrix.scalar {a : ι // a = i₀} Polynomial.X) -
        (1 : Matrix {a : ι // a = i₀} {a : ι // a = i₀} ℝ).map Polynomial.C).det =
          Polynomial.X - Polynomial.C 1
      rw [Matrix.det_unique]
      simp
    rw [h1, h2, hre, Matrix.charpoly_fromBlocks_zero₂₁, h3]
  have hBroot : B.charpoly.IsRoot (1 : ℝ) := by
    have hne0 : (Polynomial.X - Polynomial.C (1 : ℝ)) * B.charpoly ≠ 0 := by
      rw [← hchar]; exact P.charpoly_monic.ne_zero
    rw [hchar, Polynomial.rootMultiplicity_mul hne0, Polynomial.rootMultiplicity_X_sub_C] at hm
    simp only [↓reduceIte] at hm
    exact (Polynomial.rootMultiplicity_pos B.charpoly_monic.ne_zero).mp (by omega)
  obtain ⟨u, hu_ne, hBu⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (mem_spectrum_iff_isRoot_charpoly.mpr hBroot)
  let w : ι → ℝ := fun i ↦ if h : i = i₀ then 0 else u ⟨i, h⟩
  set c : ℝ := (P *ᵥ w) i₀
  have hw_eq (i : ι) : (P *ᵥ w) i = w i + c := by
    by_cases hi : i = i₀
    · subst hi; simp [w, c]
    · have hsub : (P *ᵥ w) i - (P *ᵥ w) i₀ = (B *ᵥ u) ⟨i, hi⟩ := by
        simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul, B, Matrix.of_apply]
        have h0 : (P i i₀ - P i₀ i₀) * w i₀ = 0 := by simp [w]
        rw [← Finset.add_sum_erase Finset.univ (fun x ↦ (P i x - P i₀ x) * w x)
          (Finset.mem_univ i₀), h0, zero_add]
        refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
          (fun y _ ↦ ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩, rfl⟩)
          fun x hx ↦ ?_
        have hxi : x ≠ i₀ := (Finset.mem_erase.mp hx).1
        simp only [w, hxi, ↓reduceDIte]
      have hBu_i := congrFun hBu ⟨i, hi⟩
      simp only [Pi.smul_apply, smul_eq_mul, one_mul] at hBu_i
      have hwi : w i = u ⟨i, hi⟩ := by simp [w, hi]
      linarith
  rcases lt_trichotomy c 0 with hc | hc | hc
  · obtain ⟨kmin, _, hkmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    have hle_w (j : ι) : w kmin ≤ w j := hkmin ▸ Finset.inf'_le w (Finset.mem_univ j)
    have hP_ge : w kmin ≤ (P *ᵥ w) kmin := by
      calc w kmin = ∑ j : ι, P kmin j * w kmin := by
            rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP kmin, one_mul]
        _ ≤ ∑ j : ι, P kmin j * w j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hle_w j) (nonneg_of_mem_rowStochastic hP)
        _ = (P *ᵥ w) kmin := rfl
    linarith [hw_eq kmin]
  · have heig_real : P *ᵥ w = (1 : ℝ) • w := by ext i; rw [hw_eq i, hc, add_zero, one_smul]
    have heig_c : (P.map Complex.ofReal) *ᵥ (fun i ↦ (w i : ℂ)) =
        (1 : ℂ) • (fun i ↦ (w i : ℂ)) := by
      ext i
      have hi := congrFun heig_real i
      simp only [mulVec, dotProduct, map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      simpa [mulVec, dotProduct] using congrArg Complex.ofReal hi
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu_ne
    have hne : (w j.val : ℂ) ≠ (w i₀ : ℂ) := by
      intro heq
      have hre : w j.val = w i₀ := Complex.ofReal_injective heq
      have h1 : w j.val = u j := by simp [w, j.property]
      have h2 : w i₀ = 0 := by simp [w]
      rw [h1, h2] at hre
      exact hj hre
    simpa using norm_le_dobrushinCoeff_of_mulVec_eq_smul hP ⟨j.val, i₀, hne⟩ heig_c
  · obtain ⟨kmax, _, hkmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    have hge_w (j : ι) : w j ≤ w kmax := hkmax ▸ Finset.le_sup' w (Finset.mem_univ j)
    have hP_le : (P *ᵥ w) kmax ≤ w kmax := by
      calc (P *ᵥ w) kmax = ∑ j : ι, P kmax j * w j := rfl
        _ ≤ ∑ j : ι, P kmax j * w kmax :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hge_w j) (nonneg_of_mem_rowStochastic hP)
        _ = w kmax := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP kmax, one_mul]
    linarith [hw_eq kmax]

/-- **Seneta's spectral bound (pointwise subdominant-root form)**: every subdominant complex
eigenvalue `μ` of a row-stochastic matrix `P` (either `μ ≠ 1` a root of
`(P.map Complex.ofReal).charpoly`, or `μ = 1` with algebraic multiplicity at least `2`) satisfies
`‖μ‖ ≤ dobrushinCoeff P`. -/
theorem norm_le_dobrushinCoeff_of_subdominant_root {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) {μ : ℂ}
    (hμ : (μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
      (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) :
    ‖μ‖ ≤ dobrushinCoeff P := by
  rcases hμ with ⟨hne, hr⟩ | ⟨rfl, hm⟩
  · exact norm_le_dobrushinCoeff_of_mem_spectrum_ne_one hP
      (mem_spectrum_iff_isRoot_charpoly.mpr hr) hne
  · simpa using one_le_dobrushinCoeff_of_two_le_rootMultiplicity hP hm

/-- **Seneta's spectral bound**: for any row-stochastic matrix `P` on a nonempty finite state
space, the supremum of subdominant eigenvalue moduli is at most `dobrushinCoeff P`. -/
theorem sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff {P : Matrix ι ι ℝ}
    (hP : P ∈ rowStochastic ℝ ι) :
    sSup {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
      r = ‖μ‖} ≤ dobrushinCoeff P :=
  Real.sSup_le (by rintro _ ⟨μ, hμ, rfl⟩; exact norm_le_dobrushinCoeff_of_subdominant_root hP hμ)
    (dobrushinCoeff_nonneg hP)

/-- Lower bound on the absolute spectral gap: for any row-stochastic matrix `P`,
`1 - dobrushinCoeff P` is at most `1` minus the supremum of subdominant eigenvalue moduli. -/
theorem one_sub_dobrushinCoeff_le_one_sub_sSup_subdominant_eigenvalue_norm
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    1 - dobrushinCoeff P ≤
      1 - sSup {r : ℝ | ∃ μ : ℂ,
        ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
          (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
        r = ‖μ‖} :=
  sub_le_sub_left (sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff hP) 1

end SenetaSpectral

/-! ### 5. Finite-state spectral witnesses -/

section Witnesses

/-- Non-reversible `3 × 3` row-stochastic witness demonstrating strict inequality in Seneta's
spectral bound: the subdominant eigenvalue modulus supremum is `0 < 1 / 4 = dobrushinCoeff P`. -/
theorem subdominant_eigenvalue_lt_dobrushinCoeff_fin_three_witness :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ,
      P ∈ rowStochastic ℝ (Fin 3) ∧
      sSup {r : ℝ | ∃ μ : ℂ,
        ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
          (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
        r = ‖μ‖} = 0 ∧
      dobrushinCoeff P = 1 / 4 ∧
      sSup {r : ℝ | ∃ μ : ℂ,
        ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
          (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
        r = ‖μ‖} < dobrushinCoeff P := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 2 then (if j = 0 then 1 / 4 else if j = 1 then 3 / 4 else 0)
    else (if j = 2 then 0 else 1 / 2)
  have hP : P ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [P]⟩
  have htv02 : (1 / 2 : ℝ) * ∑ k : Fin 3, |P 0 k - P 2 k| = 1 / 4 := by
    rw [Fin.sum_univ_three]; norm_num [P]
  have hdob : dobrushinCoeff P = 1 / 4 := by
    refine le_antisymm ?_ (htv02 ▸ half_sum_abs_sub_le_dobrushinCoeff hP 0 2)
    rw [dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le hP]
    intro i j
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [P]
  have hchar : (P.map Complex.ofReal).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) := by
    rw [show (P.map Complex.ofReal).charpoly =
      ((Matrix.scalar (Fin 3) Polynomial.X) -
        (P.map Complex.ofReal).map Polynomial.C).det from rfl]
    rw [Matrix.det_fin_three]
    have h02 : P 0 2 = 0 := by simp [P]
    have h12 : P 1 2 = 0 := by simp [P]
    have h22 : P 2 2 = 0 := by simp [P]
    have h00 : P 0 0 = 1 / 2 := by simp [P]
    have h01 : P 0 1 = 1 / 2 := by simp [P]
    have h10 : P 1 0 = 1 / 2 := by simp [P]
    have h11 : P 1 1 = 1 / 2 := by simp [P]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      h02, h12, h22, h00, h01, h10, h11, Complex.ofReal_zero, Polynomial.C_0, sub_zero]
    have hdiag : (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 ∧ (2 : Fin 3) = 2 ∧
        (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2 ∧
        (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
    simp only [hdiag, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero]
    have hhalf : Polynomial.C ((1 / 2 : ℝ) : ℂ) + Polynomial.C ((1 / 2 : ℝ) : ℂ) =
        Polynomial.C 1 := by
      rw [← Polynomial.C_add, ← Complex.ofReal_add]
      norm_num
    calc _ = Polynomial.X ^ 3 - Polynomial.X ^ 2 *
          (Polynomial.C ((1 / 2 : ℝ) : ℂ) + Polynomial.C ((1 / 2 : ℝ) : ℂ)) := by ring
      _ = Polynomial.X ^ 3 - Polynomial.X ^ 2 * Polynomial.C 1 := by rw [hhalf]
      _ = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) := by ring
  have hsec : sSup {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
      r = ‖μ‖} = 0 := by
    refine le_antisymm ?_ (Real.sSup_nonneg fun _ ⟨μ, _, h⟩ ↦ h ▸ norm_nonneg μ)
    refine Real.sSup_le ?_ le_rfl
    rintro _ ⟨μ, ⟨hne, hr⟩ | ⟨rfl, hm⟩, rfl⟩
    · rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hr
      rcases hr with rfl | rfl
      · simp
      · exact absurd rfl hne
    · have hne0 : (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 : ℂ))) ≠ 0 := by
        rw [← hchar]; exact (P.map Complex.ofReal).charpoly_monic.ne_zero
      rw [hchar, Polynomial.rootMultiplicity_mul hne0, Polynomial.rootMultiplicity_X_sub_C] at hm
      simp only [↓reduceIte] at hm
      have hx : Polynomial.rootMultiplicity (1 : ℂ) (Polynomial.X ^ 2) = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp)
      omega
  exact ⟨P, hP, hsec, hdob, by linarith⟩

/-- Explicit `2 × 2` equality witness for Seneta's spectral bound: the lazy flip chain has
subdominant eigenvalue modulus `1 / 2 = dobrushinCoeff F`. -/
theorem subdominant_eigenvalue_eq_dobrushinCoeff_fin_two_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4)
    F ∈ rowStochastic ℝ (Fin 2) ∧
    sSup {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ (F.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (F.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
      r = ‖μ‖} = 1 / 2 ∧
    dobrushinCoeff F = 1 / 2 := by
  intro F
  have hmem : F ∈ rowStochastic ℝ (Fin 2) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [F],
     fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [F]⟩
  have htv : (1 / 2 : ℝ) * ∑ k : Fin 2, |F 0 k - F 1 k| = 1 / 2 := by
    rw [Fin.sum_univ_two]; norm_num [F]
  have hdob : dobrushinCoeff F = 1 / 2 := by
    refine le_antisymm ?_ (htv ▸ half_sum_abs_sub_le_dobrushinCoeff hmem 0 1)
    rw [dobrushinCoeff_le_iff_forall_half_sum_abs_sub_le hmem]
    intro i j
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [F]
  have hchar : (F.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) *
        (Polynomial.X - Polynomial.C ((1 / 2 : ℝ) : ℂ)) := by
    rw [show (F.map Complex.ofReal).charpoly =
      ((Matrix.scalar (Fin 2) Polynomial.X) -
        (F.map Complex.ofReal).map Polynomial.C).det from rfl]
    rw [Matrix.det_fin_two]
    have h00 : F 0 0 = 3 / 4 := by simp [F]
    have h01 : F 0 1 = 1 / 4 := by simp [F]
    have h10 : F 1 0 = 1 / 4 := by simp [F]
    have h11 : F 1 1 = 3 / 4 := by simp [F]
    have hdiag : (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧
        (0 : Fin 2) ≠ 1 ∧ (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
      h00, h01, h10, h11, hdiag, ↓reduceIte, zero_sub]
    have h1 : Polynomial.C ((3 / 4 : ℝ) : ℂ) + Polynomial.C ((1 / 4 : ℝ) : ℂ) =
        Polynomial.C (1 : ℂ) := by
      rw [← Polynomial.C_add, ← Complex.ofReal_add]; norm_num
    have h2 : Polynomial.C ((3 / 4 : ℝ) : ℂ) - Polynomial.C ((1 / 4 : ℝ) : ℂ) =
        Polynomial.C ((1 / 2 : ℝ) : ℂ) := by
      rw [← Polynomial.C_sub, ← Complex.ofReal_sub]; norm_num
    calc _ = (Polynomial.X - Polynomial.C ((3 / 4 : ℝ) : ℂ) - Polynomial.C ((1 / 4 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((3 / 4 : ℝ) : ℂ) + Polynomial.C ((1 / 4 : ℝ) : ℂ)) := by
            ring
      _ = (Polynomial.X - (Polynomial.C ((3 / 4 : ℝ) : ℂ) + Polynomial.C ((1 / 4 : ℝ) : ℂ))) *
          (Polynomial.X - (Polynomial.C ((3 / 4 : ℝ) : ℂ) - Polynomial.C ((1 / 4 : ℝ) : ℂ))) := by
            ring
      _ = (Polynomial.X - Polynomial.C (1 : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 / 2 : ℝ) : ℂ)) := by rw [h1, h2]
  have hroot : (F.map Complex.ofReal).charpoly.IsRoot ((1 / 2 : ℝ) : ℂ) := by
    rw [hchar, Polynomial.IsRoot.def]; simp
  have hmem_half : (1 / 2 : ℝ) ∈ {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ (F.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (F.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
      r = ‖μ‖} := by
    refine ⟨((1 / 2 : ℝ) : ℂ), Or.inl ⟨by norm_num, hroot⟩, ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hbdd : BddAbove {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ (F.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (F.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
      r = ‖μ‖} :=
    ⟨dobrushinCoeff F, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ norm_le_dobrushinCoeff_of_subdominant_root hmem hμ⟩
  have hsec : sSup {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ (F.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (F.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧
      r = ‖μ‖} = 1 / 2 :=
    le_antisymm ((sSup_subdominant_eigenvalue_norm_le_dobrushinCoeff hmem).trans_eq hdob)
      (le_csSup hbdd hmem_half)
  exact ⟨hmem, hsec, hdob⟩

end Witnesses

end Matrix
