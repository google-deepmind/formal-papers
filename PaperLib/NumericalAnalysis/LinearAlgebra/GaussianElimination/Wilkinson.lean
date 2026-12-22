/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Hadamard's Inequality, Wilkinson's Complete-Pivoting Bound, and Real q-Pochhammer Bounds

This module establishes Hadamard's determinant inequality over `ℝ` and `ℂ`, Wilkinson's
quasi-polynomial complete-pivoting growth bound `2 * √n * n ^ (log n / 4)`, and quantitative real
monotonicity and positivity estimates for finite and infinite $q$-Pochhammer products.

## Main definitions

* `Matrix.wilkinsonBound`: Wilkinson's exact complete-pivoting upper bound
  `√n * √(∏ m ∈ Finset.Icc 2 n, (m : ℝ) ^ (1 / ((m : ℝ) - 1)))`.

## Main results

* `Matrix.norm_det_le_prod_col_euclidNorm`, `Matrix.norm_det_le_rpow_mul_pow`,
  `Matrix.norm_det_le_rpow_mul_geMaxNorm_pow`: Hadamard's determinant inequality over `RCLike`
  fields (`ℝ`, `ℂ`), both column-wise and in uniform entrywise max-norm form.
* `Matrix.wilkinsonBound_def`, `Matrix.wilkinsonBound_zero`, `Matrix.wilkinsonBound_one`,
  `Matrix.wilkinsonBound_pos`, `Matrix.wilkinsonBound_mono`: defining identity, boundary values,
  positivity, and monotonicity of `Matrix.wilkinsonBound`.
* `Matrix.norm_lastPivot_div_le_wilkinsonBound`, `Matrix.growthFactor_le_wilkinsonBound`,
  `Matrix.growthFactorSup_completePivotedSet_le_wilkinsonBound`,
  `Matrix.wilkinsonBound_le_two_mul_sqrt_mul_rpow`,
  `Matrix.growthFactorSup_completePivotedSet_le_wilkinson`: Wilkinson's bound on
  `Matrix.completePivotedSet` and its elementary quasi-polynomial enclosure
  `2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4)`.
* `NumericalAnalysis.qPochhammer_pos_of_lt_one`,
  `NumericalAnalysis.qPochhammer_pos_of_nonneg_of_lt_one`,
  `NumericalAnalysis.qPochhammer_le_one_of_nonneg`,
  `NumericalAnalysis.qPochhammer_antitone_of_le_one`,
  `NumericalAnalysis.qPochhammer_two_mul_eps_four_bounds`,
  `NumericalAnalysis.qPochhammerInf_ge_exp_of_nonneg`,
  `NumericalAnalysis.qPochhammerInf_pos_of_nonneg`,
  `NumericalAnalysis.qPochhammerInf_le_qPochhammer`,
  `NumericalAnalysis.qPochhammerInf_div_one_sub_eq_shift`,
  `NumericalAnalysis.qPochhammerInf_inv_two_bounds`: real positivity, monotonicity, exponential
  lower bounds, and extrapolation bounds for finite and infinite real $q$-Pochhammer products.

## References

* J. H. Wilkinson, *Error Analysis of Direct Methods of Matrix Inversion*, Journal of the ACM 8
  (1961), 281–330, `doi:10.1145/321075.321076`.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, Philadelphia, PA,
  2002, `doi:10.1137/1.9780898718027`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
* Alan Edelman, John Urschel, *Some New Results on the Maximum Growth Factor in Gaussian
  Elimination*, arXiv:2303.04892 (2023) (source licensed under CC BY 4.0).

## Tags

Gaussian elimination, complete pivoting, Hadamard inequality, Wilkinson bound, growth factor,
q-Pochhammer
-/

/-! ### Section 1: Hadamard Determinant Inequality -/

namespace Matrix

section Hadamard

/-- Hadamard's determinant inequality over `ℝ` and `ℂ`: the norm of the determinant of an
`n × n` matrix is at most the product of the Euclidean `ℓ²`-norms of its columns. -/
public theorem norm_det_le_prod_col_euclidNorm {n : ℕ} {K : Type*} [RCLike K]
    (A : Matrix (Fin n) (Fin n) K) :
    ‖A.det‖ ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) K
  let v : Fin n → EuclideanSpace K (Fin n) := fun j ↦ WithLp.toLp 2 fun i ↦ A i j
  have hmat : b.toBasis.toMatrix v = A := by
    ext i j
    simp [b, v, Module.Basis.toMatrix_apply]
  have hdet : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply, hmat]
  have hnorm : ∀ j : Fin n, ‖v j‖ = Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) := fun j ↦ by
    rw [EuclideanSpace.norm_eq]
  simpa only [hdet, hnorm] using b.norm_det_le_prod_norm v

/-- Uniform Hadamard determinant inequality over `ℝ` and `ℂ`: if every entry of an `n × n`
matrix `A` has norm at most `M` (`0 ≤ M`), then `‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * M ^ n`. -/
public theorem norm_det_le_rpow_mul_pow {n : ℕ} {K : Type*} [RCLike K]
    {A : Matrix (Fin n) (Fin n) K} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * M ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [Matrix.det_isEmpty]
  · have hcol : ∀ j : Fin n, Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) ≤ Real.sqrt n * M := by
      intro j
      calc Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, M ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
        _ = Real.sqrt ((n : ℝ) * M ^ 2) := by simp
        _ = Real.sqrt n * M := by
            rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM]
    calc ‖A.det‖ ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin n, ‖A i j‖ ^ 2) :=
          norm_det_le_prod_col_euclidNorm A
      _ ≤ ∏ _j : Fin n, (Real.sqrt n * M) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun j _ ↦ hcol j
      _ = (Real.sqrt n) ^ n * M ^ n := by
          simp [mul_pow]
      _ = (n : ℝ) ^ ((n : ℝ) / 2) * M ^ n := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) n,
            ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 2
          ring

/-- Entrywise max-norm Hadamard inequality: for any `n × n` matrix `A` over `ℝ` or `ℂ`,
`‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * (geMaxNorm A) ^ n`. -/
public theorem norm_det_le_rpow_mul_geMaxNorm_pow {n : ℕ} {K : Type*} [RCLike K]
    (A : Matrix (Fin n) (Fin n) K) :
    ‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * (geMaxNorm A) ^ n :=
  norm_det_le_rpow_mul_pow (geMaxNorm_nonneg A) (norm_apply_le_geMaxNorm A)

end Hadamard

/-! ### Section 2: Wilkinson Complete-Pivoting Bound -/

section WilkinsonBound

/-- Wilkinson's exact complete-pivoting growth-factor upper bound
`√n * √(∏ m ∈ Finset.Icc 2 n, (m : ℝ) ^ (1 / ((m : ℝ) - 1)))`. -/
@[expose] public noncomputable def wilkinsonBound (n : ℕ) : ℝ :=
  Real.sqrt n * Real.sqrt (∏ m ∈ Finset.Icc 2 n, (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)))

private lemma wilkinsonProd_pos (n : ℕ) :
    0 < ∏ m ∈ Finset.Icc 2 n, (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)) :=
  Finset.prod_pos fun m hm ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)) _

private lemma sum_log_wilkinsonProd (n : ℕ) :
    (∑ m ∈ Finset.Icc 2 n, Real.log ((m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)))) =
      ∑ m ∈ Finset.Icc 2 n, Real.log m / ((m : ℝ) - 1) := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  rw [Real.log_rpow (Nat.cast_pos.mpr (by omega))]
  ring

/-- Explicit defining formula for `wilkinsonBound`. -/
public theorem wilkinsonBound_def (n : ℕ) :
    wilkinsonBound n =
      Real.sqrt n * Real.sqrt (∏ m ∈ Finset.Icc 2 n, (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1))) :=
  rfl

/-- At `n = 0`, `wilkinsonBound 0 = 0`. -/
@[simp, grind =]
public theorem wilkinsonBound_zero : wilkinsonBound 0 = 0 := by
  simp [wilkinsonBound_def]

/-- At `n = 1`, `wilkinsonBound 1 = 1`. -/
@[simp, grind =]
public theorem wilkinsonBound_one : wilkinsonBound 1 = 1 := by
  simp [wilkinsonBound_def]

/-- For `0 < n`, `wilkinsonBound n` is strictly positive. -/
public theorem wilkinsonBound_pos {n : ℕ} (hn : 0 < n) : 0 < wilkinsonBound n := by
  rw [wilkinsonBound_def]
  exact mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (Real.sqrt_pos.mpr (wilkinsonProd_pos n))

/-- Monotonicity of `wilkinsonBound` on `1 ≤ k ≤ n`. -/
public theorem wilkinsonBound_mono {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    wilkinsonBound k ≤ wilkinsonBound n := by
  rw [wilkinsonBound_def, wilkinsonBound_def]
  refine mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkn)) (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.le_trans hk hkn))).le
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.Icc_subset_Icc_right hkn)
    (fun m _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _) fun m hm _ ↦ ?_
  have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m))
    (div_nonneg zero_le_one (by exact_mod_cast (by omega : 0 ≤ (m : ℤ) - 1)))

private def geTrailing {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (k m : ℕ) (hkm : k + m = n) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ geIter A k ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩

private lemma geIter_geTrailing {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (k m : ℕ) (hkm : k + m = n) : ∀ (t : ℕ) (i j : Fin m),
    geIter (geTrailing A k m hkm) t i j =
      geIter A (k + t) ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩
  | 0, _, _ => rfl
  | t + 1, i, j => by
      have ih := geIter_geTrailing A k m hkm t; by_cases ht : t < m
      · have hkt : k + t < n := by omega
        by_cases hij : t < i.val ∧ t < j.val
        · rw [geIter_succ, geStep_apply_of_lt (hk := ht) _ hij.1 hij.2, ← add_assoc, geIter_succ,
            geStep_apply_of_lt (hk := hkt) _ (Nat.add_lt_add_left hij.1 k)
              (Nat.add_lt_add_left hij.2 k), ih i j, ih i ⟨t, ht⟩, ih ⟨t, ht⟩ j,
            ih ⟨t, ht⟩ ⟨t, ht⟩]
        · rcases not_and_or.mp hij with hi | hj
          · rw [geIter_succ, geStep_apply_of_le_left _ _ (not_lt.mp hi), ← add_assoc, geIter_succ,
              geStep_apply_of_le_left _ _ (Nat.add_le_add_left (not_lt.mp hi) k), ih i j]
          · rw [geIter_succ, geStep_apply_of_le_right _ _ (not_lt.mp hj), ← add_assoc, geIter_succ,
              geStep_apply_of_le_right _ _ (Nat.add_le_add_left (not_lt.mp hj) k), ih i j]
      · rw [geIter_succ, geStep_of_le _ (not_lt.mp ht), ← add_assoc, geIter_succ,
          geStep_of_le _ (by omega), ih i j]

private lemma sum_Icc_sub_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a - 1 ≤ b) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc a b, (f (m - 1) - f m) = f (a - 1) - f b := by
  induction b, hab using Nat.le_induction with
  | base =>
      have hemp : Finset.Icc a (a - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
  | succ b hba ih =>
      have hab' : a ≤ b + 1 := by omega
      have hsub : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      simp only [Nat.add_sub_cancel]
      ring

/-- For any completely pivoted matrix `A ∈ completePivotedSet n Set.univ` with `0 < n`, the ratio
of the last pivot norm to the first pivot norm satisfies `‖A^{(n-1)}_{n-1,n-1}‖ / ‖A_{0,0}‖ ≤
wilkinsonBound n`. -/
public theorem norm_lastPivot_div_le_wilkinsonBound {n : ℕ} {K : Type*} [RCLike K] (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ completePivotedSet n Set.univ) :
    ‖geIter A (n - 1) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩‖ / ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ ≤ wilkinsonBound n := by
  -- Step 1: set up positive pivot magnitudes `piv r`, reversed logs `x j`, and prefix sums `S m`.
  have hpiv : HasNonzeroPivots A := hasNonzeroPivots_of_mem_completePivotedSet hA
  let piv : ℕ → ℝ := fun r ↦ if hr : r < n then ‖geIter A r ⟨r, hr⟩ ⟨r, hr⟩‖ else 1
  have hpiv_pos : ∀ r, 0 < piv r := fun r ↦ by
    by_cases hr : r < n
    · simp only [piv, hr, ↓reduceDIte, norm_pos_iff]
      exact hpiv ⟨r, hr⟩
    · simp [piv, hr]
  let x : ℕ → ℝ := fun j ↦ Real.log (piv (n - j))
  let S : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Icc 1 m, x j
  have hS_step : ∀ m, 1 ≤ m → S m = S (m - 1) + x m := fun m hm ↦ by
    have hins : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [S, hins]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  -- Step 2: apply Hadamard's inequality to each trailing `m × m` submatrix of `A^(n - m)`.
  have hS_bound : ∀ m, 1 ≤ m → m ≤ n →
      S m ≤ ((m : ℝ) / 2) * Real.log m + (m : ℝ) * x m := by
    intro m hm1 hmn
    let r := n - m
    have hrn : r < n := by omega
    have hrm : r + m = n := Nat.sub_add_cancel hmn
    let T := geTrailing A r m hrm
    have hT_piv : HasNonzeroPivots T := fun t ↦ by
      rw [geIter_geTrailing]
      exact hpiv ⟨r + t.val, by omega⟩
    have hT_det : ‖T.det‖ = ∏ t : Fin m, piv (r + t.val) := by
      rw [det_eq_prod_pivots hT_piv, norm_prod]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [geIter_geTrailing]
      have hrt : r + t.val < n := by omega
      simp [piv, hrt]
    have hT_had : ‖T.det‖ ≤ (m : ℝ) ^ ((m : ℝ) / 2) * (piv r) ^ m := by
      refine norm_det_le_rpow_mul_pow (hpiv_pos r).le fun i j ↦ ?_
      simp only [T, geTrailing, Matrix.of_apply, piv, hrn, ↓reduceDIte]
      exact hA.2.2 ⟨r, hrn⟩ ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩
        (Nat.le_add_right r i.val) (Nat.le_add_right r j.val)
    have hprod_eq : ∏ t : Fin m, piv (r + t.val) = ∏ j ∈ Finset.Icc 1 m, piv (n - j) := by
      refine Finset.prod_bij (fun t _ ↦ m - t.val)
        (fun t _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun t₁ _ t₂ _ h ↦ Fin.ext (by omega))
        (fun j hj ↦ ⟨⟨m - j, by have := (Finset.mem_Icc.mp hj).1; omega⟩,
          Finset.mem_univ _, by simp only; have := (Finset.mem_Icc.mp hj).2; omega⟩)
        (fun t _ ↦ by congr 1; have := t.isLt; omega)
    have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 m, piv (n - j) :=
      Finset.prod_pos fun j _ ↦ hpiv_pos (n - j)
    rw [hT_det, hprod_eq] at hT_had
    have hlog := Real.log_le_log hprod_pos hT_had
    have hrpow_pos : 0 < (m : ℝ) ^ ((m : ℝ) / 2) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm1) _
    have hpow_pos : 0 < (piv r) ^ m := pow_pos (hpiv_pos r) m
    rw [Real.log_prod (fun j _ ↦ (hpiv_pos (n - j)).ne'),
      Real.log_mul hrpow_pos.ne' hpow_pos.ne',
      Real.log_rpow (Nat.cast_pos.mpr hm1), Real.log_pow] at hlog
    simpa [S, x, r] using hlog
  -- Step 3: telescope `S (m - 1) / (m - 1) - S m / m` for `2 ≤ m ≤ n`.
  have htel_term : ∀ m ∈ Finset.Icc 2 n,
      S (m - 1) / ((m : ℝ) - 1) - S m / (m : ℝ) ≤ Real.log m / (2 * ((m : ℝ) - 1)) := by
    intro m hm
    obtain ⟨hm2, hmn⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by exact_mod_cast (by omega : 0 < (m : ℤ) - 1)
    have hbound := hS_bound m (by omega) hmn
    rw [hS_step m (by omega)] at hbound
    have hmul : (m : ℝ) * S (m - 1) ≤ ((m : ℝ) - 1) * S m + ((m : ℝ) / 2) * Real.log m := by
      rw [hS_step m (by omega)]
      nlinarith
    rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne', div_le_div_iff₀ (mul_pos hm1_pos hm_pos)
      (mul_pos two_pos hm1_pos)]
    nlinarith
  have htel : S 1 - S n / n ≤ (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 2 n, Real.log m / ((m : ℝ) - 1) := by
    have hsum := Finset.sum_le_sum htel_term
    have htel_eq : ∑ m ∈ Finset.Icc 2 n, (S (m - 1) / ((m : ℝ) - 1) - S m / (m : ℝ)) =
        S 1 / (1 : ℕ) - S n / (n : ℕ) := by
      rw [← sum_Icc_sub_eq (a := 2) (b := n) (by decide) (by omega) fun k ↦ S k / (k : ℝ)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [htel_eq, Nat.cast_one, div_one] at hsum
    refine hsum.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm1_ne : ((m : ℝ) - 1) ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) - 1 ≠ 0)
    field_simp [hm1_ne]
  -- Step 4: combine with the `m = n` bound and exponentiate to `wilkinsonBound n`.
  have hSn : S n / n ≤ x n + Real.log n / 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    linarith [hS_bound n hn le_rfl]
  have hx1_eq : S 1 = x 1 := by simp [S]
  have hdiff : x 1 - x n ≤
      Real.log n / 2 + (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 2 n, Real.log m / ((m : ℝ) - 1) := by
    linarith
  have hlog_lhs : Real.log (piv (n - 1) / piv 0) = x 1 - x n := by
    rw [Real.log_div (hpiv_pos (n - 1)).ne' (hpiv_pos 0).ne']
    simp [x]
  have hprod_wpos := wilkinsonProd_pos n
  have hlog_rhs : Real.log (wilkinsonBound n) =
      Real.log n / 2 + (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 2 n, Real.log m / ((m : ℝ) - 1) := by
    rw [wilkinsonBound_def, Real.log_mul (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      (Real.sqrt_pos.mpr hprod_wpos).ne', Real.log_sqrt (Nat.cast_nonneg n),
      Real.log_sqrt hprod_wpos.le,
      Real.log_prod fun m hm ↦ (Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)) _).ne',
      sum_log_wilkinsonProd n]
    ring
  have hle_exp := Real.exp_le_exp.mpr (hlog_lhs.symm ▸ hlog_rhs.symm ▸ hdiff)
  rw [Real.exp_log (div_pos (hpiv_pos (n - 1)) (hpiv_pos 0)),
    Real.exp_log (wilkinsonBound_pos hn)] at hle_exp
  simpa [piv, Nat.sub_lt hn zero_lt_one, hn] using hle_exp

/-- Complete-pivoting growth factor bound: for `0 < n` and `A ∈ completePivotedSet n Set.univ`,
`growthFactor A ≤ wilkinsonBound n`. -/
public theorem growthFactor_le_wilkinsonBound {n : ℕ} {K : Type*} [RCLike K] (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ completePivotedSet n Set.univ) :
    growthFactor A ≤ wilkinsonBound n := by
  have hp0 : 0 < ‖A ⟨0, hn⟩ ⟨0, hn⟩‖ :=
    norm_pos_iff.mpr (hasNonzeroPivots_of_mem_completePivotedSet hA ⟨0, hn⟩)
  rw [growthFactor_eq_sup_pivots_div hn hA, div_le_iff₀ hp0]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ciSup_le fun k ↦ ?_
  rw [← div_le_iff₀ hp0]
  let B := A.submatrix (Fin.castLE k.isLt) (Fin.castLE k.isLt)
  have hB : B ∈ completePivotedSet (k.val + 1) (Set.univ : Set K) :=
    submatrix_castLE_mem_completePivotedSet k.isLt hA
  have hBk := norm_lastPivot_div_le_wilkinsonBound (Nat.succ_pos k.val) hB
  have hlast : geIter B ((k.val + 1) - 1) ⟨(k.val + 1) - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
      ⟨(k.val + 1) - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ = geIter A k.val k k := by
    simp only [Nat.add_sub_cancel, B, geIter_submatrix_castLE, Matrix.submatrix_apply]
    rfl
  have hfirst : B ⟨0, Nat.succ_pos k.val⟩ ⟨0, Nat.succ_pos k.val⟩ = A ⟨0, hn⟩ ⟨0, hn⟩ := rfl
  rw [hlast, hfirst] at hBk
  exact le_trans hBk (wilkinsonBound_mono (Nat.succ_pos k.val) k.isLt)

/-- Supremum growth factor bound over `completePivotedSet n Set.univ`: for `0 < n`,
`growthFactorSup (completePivotedSet n Set.univ) ≤ wilkinsonBound n`. -/
public theorem growthFactorSup_completePivotedSet_le_wilkinsonBound {n : ℕ} {K : Type*} [RCLike K]
    (hn : 0 < n) :
    growthFactorSup (completePivotedSet n (Set.univ : Set K)) ≤ wilkinsonBound n :=
  growthFactorSup_le (wilkinsonBound_pos hn).le fun _ hA ↦ growthFactor_le_wilkinsonBound hn hA

private lemma log_seven_bounds :
    1.6094379123 + 1 / 3 < Real.log 7 ∧ Real.log 7 < 1.6094379126 + 12 / 35 := by
  have h1 := Real.sum_range_le_log_div (x := 1 / 6) (by norm_num) (by norm_num) 1
  have h2 := Real.log_div_le_sum_range_add (x := 1 / 6) (by norm_num) (by norm_num) 1
  have hlog : Real.log ((1 + (1 / 6 : ℝ)) / (1 - 1 / 6)) = Real.log 7 - Real.log 5 := by
    rw [show (1 + (1 / 6 : ℝ)) / (1 - 1 / 6) = 7 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  rw [hlog, Finset.sum_range_one] at h1 h2
  norm_num at h1 h2
  exact ⟨by linarith [Real.log_five_gt_d9], by linarith [Real.log_five_lt_d9]⟩

private lemma log_div_antitoneOn_Ici_six :
    AntitoneOn (fun x : ℝ ↦ Real.log x / x) (Set.Ici 6) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x : ℝ ↦ (x⁻¹ * x - Real.log x * 1) /
      x ^ 2) (convex_Ici 6) ?_ ?_ ?_
  · exact (Real.continuousOn_log.mono fun x hx ↦
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6) hx).ne').div
      continuousOn_id fun x hx ↦ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6) hx).ne'
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : x ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 6) hx).ne'
    exact ((Real.hasDerivAt_log hx0).div (hasDerivAt_id x) hx0).hasDerivWithinAt
  · intro x hx
    have hx6 : 6 < x := by simpa [interior_Ici] using hx
    have hx_pos : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 6) hx6
    have hexp : Real.exp 1 ≤ x := le_trans Real.exp_one_lt_three.le (by linarith)
    have hlog1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hnum : x⁻¹ * x - Real.log x * 1 ≤ 0 := by
      rw [inv_mul_cancel₀ hx_pos.ne', mul_one]
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg x)

private lemma log_div_le_integral_log_div {m : ℕ} (hm : 8 ≤ m) :
    Real.log ((m : ℝ) - 1) / ((m : ℝ) - 1) ≤
      ((Real.log ((m : ℝ) - 1)) ^ 2 - (Real.log ((m : ℝ) - 2)) ^ 2) / 2 := by
  let a : ℝ := (m : ℝ) - 2
  let b : ℝ := (m : ℝ) - 1
  have ha6 : 6 ≤ a := by dsimp [a]; exact_mod_cast (by omega : (6 : ℤ) ≤ m - 2)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba1 : b - a = 1 := by dsimp [a, b]; ring
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log x / x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine (Real.continuousOn_log.mono fun x hx ↦ ?_).div continuousOn_id fun x hx ↦ ?_
    · exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6) (le_trans ha6 hx.1)).ne'
    · exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6) (le_trans ha6 hx.1)).ne'
  have hint_eq : ∫ x in a..b, Real.log x / x = ((Real.log b) ^ 2 - (Real.log a) ^ 2) / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2 / 2) (Real.log x / x) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx0 : x ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6) (le_trans ha6 hx.1)).ne'
      have hd := ((Real.hasDerivAt_log hx0).pow 2).div_const 2
      convert hd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    ring
  have hint_le : ∫ _x in a..b, (Real.log b / b) ≤ ∫ x in a..b, Real.log x / x := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      hcont.intervalIntegrable fun x hx ↦ ?_
    exact log_div_antitoneOn_Ici_six (le_trans ha6 hx.1) (le_trans ha6 (le_trans hx.1 hx.2)) hx.2
  rw [intervalIntegral.integral_const, hba1, one_smul, hint_eq] at hint_le
  exact hint_le

private lemma sum_log_div_sub_one_le {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ Finset.Icc 2 n, Real.log m / ((m : ℝ) - 1) ≤
      2 * Real.log 2 + (Real.log n) ^ 2 / 2 := by
  -- Step 1: evaluate the finite prefix `m ≤ 7` and dispose of cases `n ≤ 7`.
  have hlog2_l := Real.log_two_gt_d9
  have hlog2_u := Real.log_two_lt_d9
  have hlog3_l := Real.log_three_gt_d9
  have hlog3_u := Real.log_three_lt_d9
  have hlog5_l := Real.log_five_gt_d9
  have hlog5_u := Real.log_five_lt_d9
  obtain ⟨hlog7_l, hlog7_u⟩ := log_seven_bounds
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by norm_num [← Real.log_rpow]
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hF7 : ∑ m ∈ Finset.Icc (2 : ℕ) 7, Real.log m / ((m : ℝ) - 1) =
      (28 / 15 : ℝ) * Real.log 2 + (7 / 10 : ℝ) * Real.log 3 + (1 / 4 : ℝ) * Real.log 5 +
        Real.log 7 / 6 := by
    have hIcc7 : Finset.Icc (2 : ℕ) 7 = {2, 3, 4, 5, 6, 7} := by decide
    rw [hIcc7, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [hlog4, hlog6]
    ring
  rcases Nat.lt_or_ge n 8 with hn8 | hn8
  · interval_cases n
    · rw [Finset.Icc_eq_empty_of_lt (by decide : 1 < 2), Finset.sum_empty]
      positivity
    · have hIcc : Finset.Icc (2 : ℕ) 2 = {2} := by decide
      rw [hIcc, Finset.sum_singleton]
      norm_num
      nlinarith
    · have hIcc : Finset.Icc (2 : ℕ) 3 = {2, 3} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
      nlinarith
    · have hIcc : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [hlog4]
      nlinarith
    · have hIcc : Finset.Icc (2 : ℕ) 5 = {2, 3, 4, 5} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [hlog4]
      nlinarith
    · have hIcc : Finset.Icc (2 : ℕ) 6 = {2, 3, 4, 5, 6} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [hlog4, hlog6]
      nlinarith
    · rw [hF7]
      nlinarith
  -- Step 2: for `n ≥ 8`, split `[2, n]` into `[2, 7]` and `[8, n]` and decompose each tail term.
  · have hsplit : Finset.Icc 2 n = Finset.Icc 2 7 ∪ Finset.Icc 8 n := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 2 7) (Finset.Icc 8 n) :=
      Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
        have h1 := (Finset.mem_Icc.mp hm1).2
        have h2 := (Finset.mem_Icc.mp hm2).1
        omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsplit_term : ∀ m ∈ Finset.Icc 8 n,
        Real.log m / ((m : ℝ) - 1) =
          Real.log ((m : ℝ) - 1) / ((m : ℝ) - 1) +
            Real.log (1 + 1 / ((m : ℝ) - 1)) / ((m : ℝ) - 1) := by
      intro m hm
      have hm8 := (Finset.mem_Icc.mp hm).1
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by exact_mod_cast (by omega : 0 < (m : ℤ) - 1)
      have hfac : (m : ℝ) = ((m : ℝ) - 1) * (1 + 1 / ((m : ℝ) - 1)) := by
        field_simp [hm1_pos.ne']; ring
      conv_lhs => arg 1; rw [hfac, Real.log_mul hm1_pos.ne' (by positivity)]
      ring
    rw [Finset.sum_congr rfl hsplit_term, Finset.sum_add_distrib]
    -- Step 3: bound the main tail sum via `log x / x` integral comparison and telescoping.
    have hsum1 : ∑ m ∈ Finset.Icc 8 n, Real.log ((m : ℝ) - 1) / ((m : ℝ) - 1) ≤
        ((Real.log n) ^ 2 - (Real.log 6) ^ 2) / 2 := by
      have h1 := Finset.sum_le_sum fun m (hm : m ∈ Finset.Icc 8 n) ↦
        log_div_le_integral_log_div (Finset.mem_Icc.mp hm).1
      have htel : ∑ m ∈ Finset.Icc 8 n,
          (((Real.log ((m : ℝ) - 1)) ^ 2 - (Real.log ((m : ℝ) - 2)) ^ 2) / 2) =
          ((Real.log ((n : ℝ) - 1)) ^ 2 - (Real.log 6) ^ 2) / 2 := by
        have hneg : ∀ m ∈ Finset.Icc 8 n,
            ((Real.log ((m : ℝ) - 1)) ^ 2 - (Real.log ((m : ℝ) - 2)) ^ 2) / 2 =
              -(((Real.log (((m - 1 : ℕ) : ℝ) - 1)) ^ 2 / 2) -
                ((Real.log ((m : ℝ) - 1)) ^ 2 / 2)) := by
          intro m hm
          have hm8 := (Finset.mem_Icc.mp hm).1
          rw [Nat.cast_sub (by omega), Nat.cast_one, sub_sub, one_add_one_eq_two]
          ring
        rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib,
          sum_Icc_sub_eq (a := 8) (b := n) (by decide) (by omega)
            fun k ↦ (Real.log ((k : ℝ) - 1)) ^ 2 / 2]
        norm_num
        ring
      rw [htel] at h1
      have hn1_ge : (1 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (by omega : (1 : ℤ) ≤ n - 1)
      have hn1_le : (n : ℝ) - 1 ≤ n := by linarith
      have hlog_sq : (Real.log ((n : ℝ) - 1)) ^ 2 ≤ (Real.log n) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg hn1_ge) (Real.log_le_log (by linarith) hn1_le) 2
      linarith
    -- Step 4: bound the remainder tail by `1 / 6` and combine numerical estimates.
    have hsum2 : ∑ m ∈ Finset.Icc 8 n, Real.log (1 + 1 / ((m : ℝ) - 1)) / ((m : ℝ) - 1) ≤
        1 / 6 := by
      have hterm : ∀ m ∈ Finset.Icc 8 n,
          Real.log (1 + 1 / ((m : ℝ) - 1)) / ((m : ℝ) - 1) ≤
            1 / (((m - 1 : ℕ) : ℝ) - 1) - 1 / ((m : ℝ) - 1) := by
        intro m hm
        have hm8 := (Finset.mem_Icc.mp hm).1
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by exact_mod_cast (by omega : 0 < (m : ℤ) - 1)
        have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by exact_mod_cast (by omega : 0 < (m : ℤ) - 2)
        have hlog_le : Real.log (1 + 1 / ((m : ℝ) - 1)) ≤ 1 / ((m : ℝ) - 1) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((m : ℝ) - 1))]
        have hle1 : Real.log (1 + 1 / ((m : ℝ) - 1)) / ((m : ℝ) - 1) ≤ 1 / ((m : ℝ) - 1) ^ 2 := by
          calc Real.log (1 + 1 / ((m : ℝ) - 1)) / ((m : ℝ) - 1)
              ≤ (1 / ((m : ℝ) - 1)) / ((m : ℝ) - 1) :=
                div_le_div_of_nonneg_right hlog_le hm1_pos.le
            _ = 1 / ((m : ℝ) - 1) ^ 2 := by field_simp [hm1_pos.ne']
        have hle2 : 1 / ((m : ℝ) - 1) ^ 2 ≤ 1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1) := by
          have heq : 1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1) =
              1 / (((m : ℝ) - 2) * ((m : ℝ) - 1)) := by
            field_simp [hm2_pos.ne', hm1_pos.ne']; ring
          rw [heq]
          refine one_div_le_one_div_of_le (mul_pos hm2_pos hm1_pos) ?_
          nlinarith
        rw [Nat.cast_sub (by omega), Nat.cast_one, sub_sub, one_add_one_eq_two]
        linarith
      have h2 := Finset.sum_le_sum hterm
      rw [sum_Icc_sub_eq (a := 8) (b := n) (by decide) (by omega)
        fun k ↦ 1 / ((k : ℝ) - 1)] at h2
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by exact_mod_cast (by omega : 0 < (n : ℤ) - 1)
      have h6 : (1 : ℝ) / (((8 - 1 : ℕ) : ℝ) - 1) = 1 / 6 := by norm_num
      rw [h6] at h2
      linarith [div_pos one_pos hn1_pos]
    rw [hlog6] at hsum1
    rw [hF7]
    nlinarith [hlog2_l, hlog3_l]

/-- Elementary quasi-polynomial upper bound on Wilkinson's complete-pivoting bound: for all
`0 < n`, `wilkinsonBound n ≤ 2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4)`. -/
public theorem wilkinsonBound_le_two_mul_sqrt_mul_rpow {n : ℕ} (hn : 0 < n) :
    wilkinsonBound n ≤ 2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_pos := wilkinsonProd_pos n
  have hlog_le : Real.log (Real.sqrt (∏ m ∈ Finset.Icc 2 n, (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)))) ≤
      Real.log (2 * (n : ℝ) ^ (Real.log n / 4)) := by
    rw [Real.log_sqrt hprod_pos.le,
      Real.log_prod fun m hm ↦ (Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)) _).ne',
      sum_log_wilkinsonProd n,
      Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos]
    linarith [sum_log_div_sub_one_le hn]
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (Real.sqrt_pos.mpr hprod_pos),
    Real.exp_log (mul_pos two_pos (Real.rpow_pos_of_pos hn_pos _))] at hexp
  rw [wilkinsonBound_def]
  calc Real.sqrt n * Real.sqrt (∏ m ∈ Finset.Icc 2 n, (m : ℝ) ^ ((1 : ℝ) / ((m : ℝ) - 1)))
      ≤ Real.sqrt n * (2 * (n : ℝ) ^ (Real.log n / 4)) :=
        mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg n)
    _ = 2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4) := by ring

/-- Wilkinson's quasi-polynomial growth bound for complete pivoting over `ℝ` and `ℂ`: for `0 < n`,
`growthFactorSup (completePivotedSet n Set.univ) ≤ 2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4)`. -/
public theorem growthFactorSup_completePivotedSet_le_wilkinson {n : ℕ} {K : Type*} [RCLike K]
    (hn : 0 < n) :
    growthFactorSup (completePivotedSet n (Set.univ : Set K)) ≤
      2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4) :=
  le_trans (growthFactorSup_completePivotedSet_le_wilkinsonBound hn)
    (wilkinsonBound_le_two_mul_sqrt_mul_rpow hn)

end WilkinsonBound

end Matrix

/-! ### Section 3: Real q-Pochhammer Positivity and Monotonicity -/

namespace NumericalAnalysis

section RealQPochhammer

open TauCeti (qPochhammer qPochhammer_def qPochhammer_add qPochhammer_succ'
  qPochhammerInf qPochhammerInf_eq_mul_shift tendsto_qPochhammer)

/-- Strict positivity of the finite real $q$-Pochhammer product `qPochhammer a q m` when
`a * q ^ j < 1` for all `j < m`. -/
public theorem qPochhammer_pos_of_lt_one {a q : ℝ} {m : ℕ}
    (hlt : ∀ j < m, a * q ^ j < 1) : 0 < qPochhammer a q m := by
  rw [qPochhammer_def]
  exact Finset.prod_pos fun j hj ↦ sub_pos.mpr (hlt j (Finset.mem_range.mp hj))

/-- Strict positivity of the finite real $q$-Pochhammer product `qPochhammer a q m` when
`0 ≤ a`, `0 ≤ q`, and `a * q ^ j < 1` for all `j < m`. -/
public theorem qPochhammer_pos_of_nonneg_of_lt_one {a q : ℝ} {m : ℕ} :
    0 ≤ a → 0 ≤ q → (∀ j < m, a * q ^ j < 1) → 0 < qPochhammer a q m :=
  fun _ _ hlt ↦ qPochhammer_pos_of_lt_one hlt

/-- Unit upper bound `qPochhammer a q m ≤ 1` when `0 ≤ a`, `0 ≤ q`, and `a * q ^ j ≤ 1`
for all `j < m`. -/
public theorem qPochhammer_le_one_of_nonneg {a q : ℝ} {m : ℕ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hle : ∀ j < m, a * q ^ j ≤ 1) : qPochhammer a q m ≤ 1 := by
  rw [qPochhammer_def]
  calc ∏ j ∈ Finset.range m, (1 - a * q ^ j)
      ≤ ∏ _j ∈ Finset.range m, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr (hle j (Finset.mem_range.mp hj)))
          fun j _ ↦ sub_le_self 1 (mul_nonneg ha (pow_nonneg hq j))
    _ = 1 := by simp

/-- Antitonicity of the finite real $q$-Pochhammer product: if `0 ≤ a`, `0 ≤ q`, and
`a * q ^ j ≤ 1` for all `j < m`, then
`qPochhammer a q s ≤ qPochhammer a q r` for `r ≤ s ≤ m`. -/
public theorem qPochhammer_antitone_of_le_one {a q : ℝ} {m r s : ℕ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hle : ∀ j < m, a * q ^ j ≤ 1) (hrs : r ≤ s) (hsm : s ≤ m) :
    qPochhammer a q s ≤ qPochhammer a q r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [qPochhammer_add]
  have hr_nonneg : 0 ≤ qPochhammer a q r := by
    rw [qPochhammer_def]
    exact Finset.prod_nonneg fun j hj ↦
      sub_nonneg.mpr (hle j (lt_of_lt_of_le (Finset.mem_range.mp hj) (le_trans hrs hsm)))
  have hd_le : qPochhammer (a * q ^ r) q d ≤ 1 := by
    refine qPochhammer_le_one_of_nonneg (mul_nonneg ha (pow_nonneg hq r)) hq fun j hj ↦ ?_
    rw [mul_assoc, ← pow_add]
    exact hle (r + j) (lt_of_lt_of_le (Nat.add_lt_add_left hj r) hsm)
  exact mul_le_of_le_one_right hr_nonneg hd_le

/-- Strict unit-interval bounds `0 < qPochhammer (2 * ε) 4 n < 1` for `0 < n` and
`0 < ε < 2 ^ (-(2 * n - 1))`. -/
public theorem qPochhammer_two_mul_eps_four_bounds {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < (2 : ℝ) ^ (-(2 * (n : ℤ) - 1))) :
    0 < qPochhammer (2 * ε) 4 n ∧ qPochhammer (2 * ε) 4 n < 1 := by
  have hzpow : (2 : ℝ) ^ (-(2 * (n : ℤ) - 1)) = ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
    rw [show (-(2 * (n : ℤ) - 1) : ℤ) = -((2 * n - 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
  rw [hzpow] at hε1
  have hε2 : ε * (2 : ℝ) ^ (2 * n - 1) < 1 := by
    simpa using mul_lt_mul_of_pos_right hε1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1))
  have hlt : ∀ j < n, 2 * ε * (4 : ℝ) ^ j < 1 := by
    intro j hj
    have h4 : (4 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * (n - 1)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * ε * (4 : ℝ) ^ j ≤ 2 * ε * (2 : ℝ) ^ (2 * (n - 1)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ε * (2 : ℝ) ^ (2 * n - 1) := by
          rw [mul_comm 2 ε, mul_assoc, ← pow_succ', show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
      _ < 1 := hε2
  refine ⟨qPochhammer_pos_of_nonneg_of_lt_one (by positivity) (by norm_num) hlt, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [qPochhammer_succ']
  have hm_le : qPochhammer (2 * ε * 4) 4 m ≤ 1 :=
    qPochhammer_le_one_of_nonneg (by positivity) (by norm_num) fun j hj ↦ by
      rw [mul_assoc, ← pow_succ']
      exact (hlt (j + 1) (Nat.add_lt_add_right hj 1)).le
  exact (mul_le_of_le_one_right (by linarith [hlt 0 hn]) hm_le).trans_lt (by linarith)

/-- Exponential lower bound `Real.exp (-a / ((1 - a) * (1 - q))) ≤ qPochhammerInf a q` for
real `0 ≤ a < 1` and `0 ≤ q < 1`. -/
public theorem qPochhammerInf_ge_exp_of_nonneg {a q : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) : Real.exp (-a / ((1 - a) * (1 - q))) ≤ qPochhammerInf a q := by
  have ha1_pos : 0 < 1 - a := sub_pos.mpr ha₁
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq₁
  have hterm : ∀ j : ℕ, Real.exp (-(a * q ^ j / (1 - a))) ≤ 1 - a * q ^ j := fun j ↦ by
    set x := a * q ^ j
    have hx0 : 0 ≤ x := mul_nonneg ha₀ (pow_nonneg hq₀ j)
    have hxa : x ≤ a := mul_le_of_le_one_right ha₀ (pow_le_one₀ hq₀ hq₁.le)
    have hx1 : 0 < 1 - x := by linarith
    have hexp_inv : (1 - x)⁻¹ ≤ Real.exp (x / (1 - x)) := by
      simpa only [show x / (1 - x) + 1 = (1 - x)⁻¹ by field_simp [hx1.ne']; ring] using
        Real.add_one_le_exp (x / (1 - x))
    have h1x : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ hx1 hexp_inv
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) h1x
    exact div_le_div_of_nonneg_left hx0 ha1_pos (by linarith)
  have hfin : ∀ m : ℕ, Real.exp (-a / ((1 - a) * (1 - q))) ≤ qPochhammer a q m := fun m ↦ by
    have hgeom : ∑ j ∈ Finset.range m, q ^ j ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq₁.ne]
      have hqm : 0 ≤ q ^ m := pow_nonneg hq₀ m
      rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      exact div_le_div_of_nonneg_right (by linarith) hq1_pos.le
    have hexp_le : -a / ((1 - a) * (1 - q)) ≤
        ∑ j ∈ Finset.range m, -(a * q ^ j / (1 - a)) := by
      have hsum_eq : (∑ j ∈ Finset.range m, -(a * q ^ j / (1 - a))) =
          -(a / (1 - a)) * ∑ j ∈ Finset.range m, q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hdiv_eq : -a / ((1 - a) * (1 - q)) = -(a / (1 - a)) * (1 / (1 - q)) := by
        field_simp [ha1_pos.ne', hq1_pos.ne']
      rw [hsum_eq, hdiv_eq]
      exact mul_le_mul_of_nonpos_left hgeom (neg_nonpos.mpr (div_nonneg ha₀ ha1_pos.le))
    calc Real.exp (-a / ((1 - a) * (1 - q)))
        ≤ Real.exp (∑ j ∈ Finset.range m, -(a * q ^ j / (1 - a))) := Real.exp_le_exp.mpr hexp_le
      _ = ∏ j ∈ Finset.range m, Real.exp (-(a * q ^ j / (1 - a))) := Real.exp_sum _ _
      _ ≤ ∏ j ∈ Finset.range m, (1 - a * q ^ j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ hterm j
      _ = qPochhammer a q m := (qPochhammer_def a q m).symm
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq₀]
  exact ge_of_tendsto (tendsto_qPochhammer hqnorm a) (Filter.Eventually.of_forall hfin)

/-- Strict positivity of the real infinite $q$-Pochhammer product `TauCeti.qPochhammerInf a q`
for `0 ≤ a < 1` and `0 ≤ q < 1`. -/
theorem qPochhammerInf_pos_of_nonneg {a q : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) : 0 < qPochhammerInf a q :=
  lt_of_lt_of_le (Real.exp_pos _) (qPochhammerInf_ge_exp_of_nonneg ha₀ ha₁ hq₀ hq₁)

/-- Comparison between infinite and finite real $q$-Pochhammer products:
`TauCeti.qPochhammerInf a q ≤ TauCeti.qPochhammer a q m` for `0 ≤ a < 1`, `0 ≤ q < 1`, and
`m : ℕ`. -/
theorem qPochhammerInf_le_qPochhammer {a q : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) (m : ℕ) : qPochhammerInf a q ≤ qPochhammer a q m := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq₀]
  refine le_of_tendsto (tendsto_qPochhammer hqnorm a) ?_
  refine Filter.eventually_atTop.mpr ⟨m, fun s hms ↦ ?_⟩
  exact qPochhammer_antitone_of_le_one ha₀ hq₀
    (fun j _ ↦ (mul_le_of_le_one_right ha₀ (pow_le_one₀ hq₀ hq₁.le)).trans ha₁.le) hms le_rfl

/-- Quotient shift identity `(a; q)_∞ / (1 - a) = (a q; q)_∞` for `‖q‖ < 1` and `a ≠ 1` in a
complete normed field. -/
theorem qPochhammerInf_div_one_sub_eq_shift {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {a : 𝕜} (ha : a ≠ 1) :
    qPochhammerInf a q / (1 - a) = qPochhammerInf (a * q) q := by
  rw [qPochhammerInf_eq_mul_shift hq a, mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha.symm)]

/-- Extrapolation factor positivity and finite-vs-infinite bounds at `a = 1 / k`, `q = 1 / 2` for
integers `k ≥ 2` and `m : ℕ`. -/
theorem qPochhammerInf_inv_two_bounds {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    0 < qPochhammerInf (1 / (k : ℝ)) (1 / 2) / (1 - 1 / (k : ℝ)) ∧
      qPochhammerInf (1 / (k : ℝ)) (1 / 2) / (1 - 1 / (k : ℝ)) =
        qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) ∧
      qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) ≤
        qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) m ∧
      qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) m =
        qPochhammer (1 / (k : ℝ)) (1 / 2) (m + 1) / (1 - 1 / (k : ℝ)) ∧
      qPochhammer (1 / (k : ℝ)) (1 / 2) (m + 1) / (1 - 1 / (k : ℝ)) ≤ 1 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have ha0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have ha1 : 1 / (2 * (k : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1k1 : (1 / (k : ℝ)) ≠ 1 := by
    apply ne_of_lt; rw [div_lt_one hk_pos]; linarith
  have hsub_ne : (1 - 1 / (k : ℝ)) ≠ 0 := sub_ne_zero.mpr h1k1.symm
  have hmul : (1 / (k : ℝ)) * (1 / 2) = 1 / (2 * (k : ℝ)) := by ring
  have hshift_inf :
      qPochhammerInf (1 / (k : ℝ)) (1 / 2) / (1 - 1 / (k : ℝ)) =
        qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) := by
    rw [qPochhammerInf_div_one_sub_eq_shift (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) h1k1, hmul]
  have hshift_fin :
      qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) m =
        qPochhammer (1 / (k : ℝ)) (1 / 2) (m + 1) / (1 - 1 / (k : ℝ)) := by
    rw [qPochhammer_succ', hmul, mul_div_cancel_left₀ _ hsub_ne]
  have hpos_inf : 0 < qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) :=
    qPochhammerInf_pos_of_nonneg ha0 ha1 (by norm_num) (by norm_num)
  have hle_fin :
      qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) ≤
        qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) m :=
    qPochhammerInf_le_qPochhammer ha0 ha1 (by norm_num) (by norm_num) m
  have hle_one : qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) m ≤ 1 :=
    qPochhammer_le_one_of_nonneg ha0 (by norm_num) fun j _ ↦
      (mul_le_of_le_one_right ha0 (pow_le_one₀ (by norm_num) (by norm_num))).trans ha1.le
  refine ⟨hshift_inf.symm ▸ hpos_inf, hshift_inf, hle_fin, hshift_fin,
    hshift_fin ▸ hle_one⟩

end RealQPochhammer

end NumericalAnalysis

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses over `ℝ` -/

namespace Matrix

section Witnesses

/-- Concrete `[Nontrivial]` Hadamard and Wilkinson equality witness: `!![1, 1; 1, -1]` belongs
to `completePivotedSet 2 Set.univ`, attains Hadamard equality `‖A.det‖ = 2`, and attains
`growthFactor A = wilkinsonBound 2 = 2`. -/
theorem hadamard_two_det_and_wilkinson_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    A ∈ completePivotedSet 2 (Set.univ : Set ℝ) ∧
      ‖A.det‖ = 2 ∧
      (∏ j : Fin 2, Real.sqrt (∑ i : Fin 2, ‖A i j‖ ^ 2)) = 2 ∧
      wilkinsonBound 2 = 2 ∧
      growthFactor A = wilkinsonBound 2 := by
  intro A
  have hA1 : geIter A 1 = !![1, 1; 1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, geIter_succ, geStep_apply]; norm_num
  have hmem : A ∈ completePivotedSet 2 (Set.univ : Set ℝ) := by
    refine ⟨by simp [A, Matrix.det_fin_two]; norm_num, fun _ _ ↦ Set.mem_univ _,
      fun k i j hik hjk ↦ ?_⟩
    fin_cases k
    · fin_cases i <;> fin_cases j <;> simp [A]
    · have hi : i = 1 := by fin_cases i <;> [exact absurd hik (by decide); rfl]
      have hj : j = 1 := by fin_cases j <;> [exact absurd hjk (by decide); rfl]
      subst hi; subst hj; exact le_rfl
  have hdet : ‖A.det‖ = 2 := by
    simp [A, Matrix.det_fin_two]; norm_num
  have hcol : (∏ j : Fin 2, Real.sqrt (∑ i : Fin 2, ‖A i j‖ ^ 2)) = 2 := by
    simp [Fin.prod_univ_two, Fin.sum_univ_two, A]
    norm_num
  have hw2 : wilkinsonBound 2 = 2 := by
    have hIcc : Finset.Icc (2 : ℕ) 2 = {2} := by decide
    rw [wilkinsonBound_def, hIcc]
    norm_num
  have hgf : growthFactor A = 2 := by
    have hsup : (⨆ k : Fin 2, ‖geIter A k k k‖) = 2 := le_antisymm
      (ciSup_le fun k ↦ by fin_cases k <;> simp [A, hA1])
      (le_trans (by simp [hA1]) (le_ciSup (Set.finite_range _).bddAbove (1 : Fin 2)))
    rw [growthFactor_eq_sup_pivots_div (by decide : 0 < 2) hmem, hsup]
    simp [A]
  exact ⟨hmem, hdet, hcol, hw2, hgf.trans hw2.symm⟩

/-- Concrete `[Nontrivial]` infinite real $q$-Pochhammer witness:
`0 < TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ≤ 21 / 32`. -/
theorem qPochhammerInf_one_fourth_one_half_witness :
    0 < TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ∧
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ≤ 21 / 32 := by
  have hb := NumericalAnalysis.qPochhammerInf_inv_two_bounds (k := 2) (by decide) 2
  have hq_eq : TauCeti.qPochhammer (1 / (2 * ((2 : ℕ) : ℝ))) (1 / 2) 2 = 21 / 32 := by
    rw [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hpos : 0 < TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) := by
    have h := hb.1
    rw [hb.2.1, show (1 / (2 * ((2 : ℕ) : ℝ)) : ℝ) = 1 / 4 by norm_num] at h
    exact h
  have hle : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 2) ≤ 21 / 32 := by
    have h := hb.2.2.1
    rw [hq_eq, show (1 / (2 * ((2 : ℕ) : ℝ)) : ℝ) = 1 / 4 by norm_num] at h
    exact h
  exact ⟨hpos, hle⟩

end Witnesses

end Matrix
