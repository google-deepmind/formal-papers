/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Chebyshev Vandermonde Conditioning and Discrete Collocation Stability

This module develops a reusable spectral and conditioning calculus for real square matrices with
strictly positive orthogonal columns (`Aᵀ * A = Matrix.diagonal d` with `∀ i, 0 < d i`), applies it
to the $n \times n$ first-kind Chebyshev Vandermonde collocation matrix `chebyshevVandermonde n`
at the Chebyshev–Gauss zeros `Polynomial.chebyshevTZero n`, proves exact discrete column
orthogonality, unitary normalization, exact singular values, the dimension-independent spectral
condition number $\kappa_2(V_n) = \sqrt{2}$ for $n \ge 2$ (and $1$ for $n = 1$), discrete Parseval
energy identities, collocation perturbation stability, and separation against ill-conditioned
monomial Vandermonde matrices. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.Chebyshev.chebyshevVandermonde`: the $n \times n$ first-kind Chebyshev Vandermonde
  (discrete cosine collocation) matrix $(V_n)_{j, k} = T_k(x_j)$ at the first-kind Chebyshev zeros
  `Polynomial.chebyshevTZero n`.
* `Polynomial.Chebyshev.chebyshevOrthonormalMatrix`: the unitarily normalized Chebyshev collocation
  matrix $Q_n = V_n \mathrm{diag}(n^{-1/2}, (n/2)^{-1/2}, \dots, (n/2)^{-1/2})$.

## Main results

* `Matrix.mul_diagonal_inv_sqrt_mem_unitaryGroup`,
  `Matrix.inv_eq_diagonal_inv_mul_transpose_of_transpose_mul_self`,
  `Matrix.isUnit_of_transpose_mul_self_eq_diagonal`,
  `Matrix.det_sq_eq_prod_of_transpose_mul_self`,
  `Matrix.abs_det_eq_sqrt_prod_of_transpose_mul_self`,
  `Matrix.l2_opNorm_eq_pi_norm_sqrt_of_transpose_mul_self`,
  `Matrix.l2_opNorm_inv_eq_pi_norm_inv_sqrt_of_transpose_mul_self`,
  `Matrix.l2CondNumber_le_sqrt_div_of_transpose_mul_self`,
  `Matrix.l2CondNumber_eq_sqrt_div_of_transpose_mul_self`,
  `Matrix.singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_perm`,
  `Matrix.singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_of_antitone`,
  `Matrix.singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_of_monotone`,
  `Matrix.l2_opNorm_and_l2CondNumber_of_transpose_mul_self_eq_diagonal_of_antitone`:
  orthogonal-column factorization, explicit inverse, singular values, spectral norms, and condition
  number bounds for real square matrices satisfying `Aᵀ * A = Matrix.diagonal d`.
* `Polynomial.Chebyshev.sum_eval_T_sq_chebyshevTZero`,
  `Polynomial.Chebyshev.transpose_chebyshevVandermonde_mul_self`,
  `Polynomial.Chebyshev.isUnit_chebyshevVandermonde`,
  `Polynomial.Chebyshev.abs_det_chebyshevVandermonde`,
  `Polynomial.Chebyshev.chebyshevOrthonormalMatrix_mem_unitaryGroup`,
  `Polynomial.Chebyshev.chebyshevVandermonde_eq_orthonormal_mul_diagonal`,
  `Polynomial.Chebyshev.inv_chebyshevVandermonde_eq`,
  `Polynomial.Chebyshev.inv_chebyshevVandermonde_mulVec_apply`: exact discrete column orthogonality,
  invertibility, determinant, unitary normalization, and explicit discrete cosine transform inverse.
* `Polynomial.Chebyshev.singularValues_toEuclideanLin_chebyshevVandermonde`,
  `Polynomial.Chebyshev.l2_opNorm_chebyshevVandermonde`,
  `Polynomial.Chebyshev.l2_opNorm_inv_chebyshevVandermonde_one`,
  `Polynomial.Chebyshev.l2_opNorm_inv_chebyshevVandermonde`,
  `Polynomial.Chebyshev.l2CondNumber_chebyshevVandermonde_one`,
  `Polynomial.Chebyshev.l2CondNumber_chebyshevVandermonde`,
  `Polynomial.Chebyshev.l2CondNumber_chebyshevVandermonde_le`: exact singular values, spectral
  norms, and the dimension-independent condition number $\kappa_2(V_n) = \sqrt{2}$ for $n \ge 2$.
* `Polynomial.Chebyshev.existsUnique_chebyshev_coeff_of_eval_eq`,
  `Polynomial.Chebyshev.existsUnique_poly_degree_lt_of_eval_chebyshevTZero_eq`,
  `Polynomial.Chebyshev.sum_sq_chebyshevVandermonde_mulVec`,
  `Polynomial.Chebyshev.norm_chebyshev_coeff_le`,
  `Polynomial.Chebyshev.norm_chebyshev_eval_sandwich`,
  `Polynomial.Chebyshev.div_norm_sub_chebyshevVandermonde_sandwich`,
  `Polynomial.Chebyshev.isUnit_chebyshevVandermonde_add_of_norm_lt`,
  `Polynomial.Chebyshev.norm_sub_ge_sqrt_div_two_of_det_add_chebyshevVandermonde_eq_zero`,
  `Polynomial.Chebyshev.existsUnique_chebyshev_perturbation_and_div_norm_le`: unique Chebyshev
  collocation interpolation, discrete Parseval energy identities, and forward perturbation
  stability.
* `Polynomial.Chebyshev.l2CondNumber_chebyshevVandermonde_three_lt_vandermonde`,
  `Polynomial.Chebyshev.exists_vandermonde_two_lt_l2CondNumber`: strict conditioning separation
  against monomial Vandermonde matrices.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, 2002,
  doi:10.1201/9781420036114.
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, Society for Industrial and Applied
  Mathematics, 1997, doi:10.1137/1.9780898719574.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Society for Industrial and
  Applied Mathematics, 2013.
* Stephan Mohr, Yuji Nakatsukasa, Carolina Urzúa-Torres, *Full operator preconditioning and the
  accuracy of solving linear systems*, arXiv:2105.07963 (2021) (source licensed under CC BY
  4.0).

## Tags

Chebyshev polynomials, Vandermonde matrix, condition number, collocation, discrete cosine transform
-/

public section

namespace Matrix

/-! ### General orthogonal-column spectral, norm, and conditioning API -/

section OrthogonalColumns
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Column-normalization of a real square matrix `A` satisfying `Aᵀ * A = diagonal d` with
`∀ i, 0 < d i` produces a matrix in `Matrix.unitaryGroup ι ℝ`. -/
theorem mul_diagonal_inv_sqrt_mem_unitaryGroup {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) (hd : ∀ i, 0 < d i) :
    A * diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) ∈ unitaryGroup ι ℝ := by
  rw [mem_unitaryGroup_iff']
  let Dinv : Matrix ι ι ℝ := diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  have hstar : star (A * Dinv) = Dinv * Aᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  calc
    star (A * Dinv) * (A * Dinv) = Dinv * (Aᵀ * A) * Dinv := by
      rw [hstar]; simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹) := by
      rw [hGram, diagonal_mul_diagonal, diagonal_mul_diagonal]
    _ = 1 := by
      rw [← diagonal_one]
      refine congrArg diagonal (funext fun i ↦ ?_)
      have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd i).le
      have hne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
      calc
        (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹
          = (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i) * Real.sqrt (d i)) * (Real.sqrt (d i))⁻¹ := by
            rw [hsq]
        _ = ((Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) *
            (Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, mul_one]

private lemma mul_diagonal_inv_sqrt_mul_diagonal_sqrt (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    A * diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * diagonal (fun i ↦ Real.sqrt (d i)) = A := by
  rw [Matrix.mul_assoc, diagonal_mul_diagonal]
  have h1 : (fun i : ι ↦ (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = fun _ ↦ 1 :=
    funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  rw [h1, diagonal_one, Matrix.mul_one]

private lemma diagonal_inv_mul_transpose_mul_self {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) (hd : ∀ i, d i ≠ 0) :
    diagonal (fun i ↦ (d i)⁻¹) * Aᵀ * A = 1 := by
  rw [Matrix.mul_assoc, hGram, diagonal_mul_diagonal]
  have h1 : (fun i : ι ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel₀ (hd i)
  rw [h1, diagonal_one]

/-- Explicit inverse formula for any real square matrix satisfying `Aᵀ * A = diagonal d` with
nonzero column-norm squares `d i ≠ 0`: `A⁻¹ = diagonal (fun i ↦ (d i)⁻¹) * Aᵀ`. -/
theorem inv_eq_diagonal_inv_mul_transpose_of_transpose_mul_self {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) (hd : ∀ i, d i ≠ 0) :
    A⁻¹ = diagonal (fun i ↦ (d i)⁻¹) * Aᵀ :=
  Matrix.inv_eq_left_inv (diagonal_inv_mul_transpose_mul_self hGram hd)

/-- Every real square matrix satisfying `Aᵀ * A = diagonal d` with `∀ i, d i ≠ 0` is a unit. -/
theorem isUnit_of_transpose_mul_self_eq_diagonal {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) (hd : ∀ i, d i ≠ 0) : IsUnit A :=
  isUnit_iff_exists_inv.mpr ⟨diagonal (fun i ↦ (d i)⁻¹) * Aᵀ, by
    rw [mul_eq_one_comm]
    exact diagonal_inv_mul_transpose_mul_self hGram hd⟩

/-- Squared determinant identity for a real matrix satisfying `Aᵀ * A = diagonal d`. -/
theorem det_sq_eq_prod_of_transpose_mul_self {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) : A.det ^ 2 = ∏ i : ι, d i := by
  have hdet := congrArg det hGram
  rw [det_mul, det_transpose, det_diagonal, ← pow_two] at hdet
  exact hdet

/-- Exact absolute determinant identity `|A.det| = √(∏ i, d i)` when `Aᵀ * A = diagonal d`. -/
theorem abs_det_eq_sqrt_prod_of_transpose_mul_self {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) :
    |A.det| = Real.sqrt (∏ i : ι, d i) := by
  rw [← Real.sqrt_sq_eq_abs, det_sq_eq_prod_of_transpose_mul_self hGram]

end OrthogonalColumns

section OrthogonalColumnsNorms
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact `ℓ₂` operator norm of `A : Matrix ι ι ℝ` satisfying `Aᵀ * A = diagonal d` (`0 ≤ d i`):
`‖A‖ = ‖fun i ↦ Real.sqrt (d i)‖`. -/
theorem l2_opNorm_eq_pi_norm_sqrt_of_transpose_mul_self {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) (hd : ∀ i, 0 ≤ d i) :
    ‖A‖ = ‖fun i ↦ Real.sqrt (d i)‖ := by
  have hsq : ‖A‖ ^ 2 = ‖d‖ := by
    rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hGram,
      l2_opNorm_diagonal]
  refine (sq_eq_sq₀ (norm_nonneg A) (norm_nonneg _)).mp ?_
  rw [hsq]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hd i), ← Real.sq_sqrt (hd i)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
        norm_le_pi_norm (fun j ↦ Real.sqrt (d j)) i) 2
  · have hsqrt : ‖fun i ↦ Real.sqrt (d i)‖ ≤ Real.sqrt ‖d‖ := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self (d i)).trans (by simpa using norm_le_pi_norm d i))
    exact (pow_le_pow_left₀ (norm_nonneg _) hsqrt 2).trans_eq (Real.sq_sqrt (norm_nonneg d))

/-- Exact `ℓ₂` operator norm of `A⁻¹` for `A : Matrix ι ι ℝ` satisfying `Aᵀ * A = diagonal d`
with `∀ i, 0 < d i`: `‖A⁻¹‖ = ‖fun i ↦ (Real.sqrt (d i))⁻¹‖`. -/
theorem l2_opNorm_inv_eq_pi_norm_inv_sqrt_of_transpose_mul_self {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) (hd : ∀ i, 0 < d i) :
    ‖A⁻¹‖ = ‖fun i ↦ (Real.sqrt (d i))⁻¹‖ := by
  let U : unitaryGroup ι ℝ :=
    ⟨A * diagonal (fun i ↦ (Real.sqrt (d i))⁻¹), mul_diagonal_inv_sqrt_mem_unitaryGroup hGram hd⟩
  let D : Matrix ι ι ℝ := diagonal fun i ↦ Real.sqrt (d i)
  let Dinv : Matrix ι ι ℝ := diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  have hA : A = (U : Matrix ι ι ℝ) * D :=
    (mul_diagonal_inv_sqrt_mul_diagonal_sqrt A hd).symm
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : ι ↦ Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = fun _ ↦ 1 :=
      funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
    rw [h1, diagonal_one]
  have hAinv : A⁻¹ = Dinv * ((star U : unitaryGroup ι ℝ) : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      A * (Dinv * ((star U : unitaryGroup ι ℝ) : Matrix ι ι ℝ))
        = (U : Matrix ι ι ℝ) * (D * Dinv) * ((star U : unitaryGroup ι ℝ) : Matrix ι ι ℝ) := by
          rw [hA]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hDDinv, Matrix.mul_one, Unitary.coe_star, Unitary.mul_star_self_of_mem U.property]
  rw [hAinv]
  change ‖Dinv * ((⟨(star U : Matrix ι ι ℝ), (star U).property⟩ : unitary (Matrix ι ι ℝ)) :
      Matrix ι ι ℝ)‖ = _
  rw [CStarRing.norm_mul_coe_unitary, l2_opNorm_diagonal]

/-- Spectral norm upper bound `‖A‖ ≤ √M` whenever `Aᵀ * A = diagonal d` and `0 ≤ d i ≤ M`. -/
theorem l2_opNorm_le_sqrt_of_transpose_mul_self {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) (hd0 : ∀ i, 0 ≤ d i) {M : ℝ}
    (hdM : ∀ i, d i ≤ M) : ‖A‖ ≤ Real.sqrt M := by
  rw [l2_opNorm_eq_pi_norm_sqrt_of_transpose_mul_self hGram hd0]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg M)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hdM i)

/-- Inverse spectral norm upper bound `‖A⁻¹‖ ≤ (√m)⁻¹` whenever
`Aᵀ * A = diagonal d` and `0 < m ≤ d i`. -/
theorem l2_opNorm_inv_le_inv_sqrt_of_transpose_mul_self {A : Matrix ι ι ℝ}
    {d : ι → ℝ} (hGram : Aᵀ * A = diagonal d) {m : ℝ} (hm : 0 < m) (hdm : ∀ i, m ≤ d i) :
    ‖A⁻¹‖ ≤ (Real.sqrt m)⁻¹ := by
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hm (hdm i)
  rw [l2_opNorm_inv_eq_pi_norm_inv_sqrt_of_transpose_mul_self hGram hd_pos]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg m))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt (hdm i))

/-- Condition-number upper bound `A.l2CondNumber ≤ √(M / m)` on `[Nonempty ι]` whenever
`Aᵀ * A = diagonal d` and `0 < m ≤ d i ≤ M`. -/
theorem l2CondNumber_le_sqrt_div_of_transpose_mul_self [Nonempty ι] {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) {m M : ℝ} (hm : 0 < m) (hdm : ∀ i, m ≤ d i)
    (hdM : ∀ i, d i ≤ M) : A.l2CondNumber ≤ Real.sqrt (M / m) := by
  have hd0 : ∀ i, 0 ≤ d i := fun i ↦ (lt_of_lt_of_le hm (hdm i)).le
  have hM : 0 ≤ M := by
    inhabit ι
    exact (hd0 default).trans (hdM default)
  have hnorm : ‖A‖ ≤ Real.sqrt M := l2_opNorm_le_sqrt_of_transpose_mul_self hGram hd0 hdM
  have hinv : ‖A⁻¹‖ ≤ (Real.sqrt m)⁻¹ :=
    l2_opNorm_inv_le_inv_sqrt_of_transpose_mul_self hGram hm hdm
  rw [A.l2CondNumber_def, Real.sqrt_div hM, div_eq_mul_inv]
  exact mul_le_mul hnorm hinv (norm_nonneg _) (Real.sqrt_nonneg M)

/-- Exact condition number `A.l2CondNumber = √(M / m)` when `Aᵀ * A = diagonal d`,
`0 < m ≤ d i ≤ M`, and both bounds `m` and `M` are attained. -/
theorem l2CondNumber_eq_sqrt_div_of_transpose_mul_self {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hGram : Aᵀ * A = diagonal d) {m M : ℝ} (hm : 0 < m) (hdm : ∀ i, m ≤ d i)
    (hdM : ∀ i, d i ≤ M) (hi_min : ∃ i, d i = m) (hi_max : ∃ i, d i = M) :
    A.l2CondNumber = Real.sqrt (M / m) := by
  obtain ⟨i_min, hmin⟩ := hi_min
  obtain ⟨i_max, hmax⟩ := hi_max
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le hm (hdm i)
  have hd0 : ∀ i, 0 ≤ d i := fun i ↦ (hd_pos i).le
  have hM : 0 ≤ M := (hd0 i_max).trans_eq hmax
  have hnorm_eq : ‖A‖ = Real.sqrt M := by
    refine le_antisymm (l2_opNorm_le_sqrt_of_transpose_mul_self hGram hd0 hdM) ?_
    rw [l2_opNorm_eq_pi_norm_sqrt_of_transpose_mul_self hGram hd0]
    have hle := norm_le_pi_norm (fun i ↦ Real.sqrt (d i)) i_max
    rwa [hmax, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg M)] at hle
  have hinv_eq : ‖A⁻¹‖ = (Real.sqrt m)⁻¹ := by
    refine le_antisymm (l2_opNorm_inv_le_inv_sqrt_of_transpose_mul_self hGram hm hdm) ?_
    rw [l2_opNorm_inv_eq_pi_norm_inv_sqrt_of_transpose_mul_self hGram hd_pos]
    have hle := norm_le_pi_norm (fun i ↦ (Real.sqrt (d i))⁻¹) i_min
    rwa [hmin, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg m))] at hle
  rw [A.l2CondNumber_def, hnorm_eq, hinv_eq, Real.sqrt_div hM, div_eq_mul_inv]

end OrthogonalColumnsNorms

section OrthogonalColumnsSingularValues
open scoped Matrix.Norms.L2Operator

private lemma permMatrix_inv_mul_diagonal_mul_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v : Fin n → ℝ) :
    (Equiv.Perm.permMatrix ℝ σ⁻¹) * diagonal v * (Equiv.Perm.permMatrix ℝ σ) =
      diagonal (fun i ↦ v (σ⁻¹ i)) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
  have hL : ∀ k : Fin n,
      (Equiv.Perm.permMatrix ℝ σ⁻¹) i k = if k = σ⁻¹ i then (1 : ℝ) else 0 := fun k ↦ by
    simp [PEquiv.toMatrix_apply, eq_comm]
  have hR : ∀ k : Fin n,
      (diagonal v * Equiv.Perm.permMatrix ℝ σ) k j = if σ k = j then v k else 0 := fun k ↦ by
    rw [Matrix.diagonal_mul]
    simp [PEquiv.toMatrix_apply]
  simp_rw [hL, hR, boole_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Exact singular values of a matrix `A : Matrix (Fin n) (Fin n) ℝ` with `Aᵀ * A = diagonal d`,
`∀ i, 0 < d i`, and any column-sorting permutation `σ` with `Antitone (d ∘ σ)`. -/
theorem singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_perm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hGram : Aᵀ * A = diagonal d)
    (hd : ∀ i, 0 < d i) {σ : Equiv.Perm (Fin n)} (hanti : Antitone (d ∘ σ)) (i : Fin n) :
    (toEuclideanLin A).singularValues i = Real.sqrt (d (σ i)) := by
  let U : unitaryGroup (Fin n) ℝ :=
    ⟨A * diagonal (fun j ↦ (Real.sqrt (d j))⁻¹), mul_diagonal_inv_sqrt_mem_unitaryGroup hGram hd⟩
  let P : unitaryGroup (Fin n) ℝ := ⟨Equiv.Perm.permMatrix ℝ σ, permMatrix_mem_unitary σ⟩
  let Pinv : unitaryGroup (Fin n) ℝ :=
    ⟨Equiv.Perm.permMatrix ℝ σ⁻¹, permMatrix_mem_unitary σ⁻¹⟩
  have hdiag :
      (Pinv : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun j ↦ Real.sqrt (d (σ j))) *
        (P : Matrix (Fin n) (Fin n) ℝ) = diagonal (fun j ↦ Real.sqrt (d j)) := by
    change Equiv.Perm.permMatrix ℝ σ⁻¹ * diagonal (fun j ↦ Real.sqrt (d (σ j))) *
        Equiv.Perm.permMatrix ℝ σ = _
    rw [permMatrix_inv_mul_diagonal_mul_permMatrix σ (fun j ↦ Real.sqrt (d (σ j)))]
    refine congrArg diagonal (funext fun j ↦ ?_)
    simp
  have hfac :
      A = ((U * Pinv : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        diagonal (fun j ↦ Real.sqrt (d (σ j))) * P := by
    calc
      A = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun j ↦ Real.sqrt (d j)) :=
          (mul_diagonal_inv_sqrt_mul_diagonal_sqrt A hd).symm
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * ((Pinv : Matrix (Fin n) (Fin n) ℝ) *
            diagonal (fun j ↦ Real.sqrt (d (σ j))) * (P : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [hdiag]
      _ = ((U * Pinv : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
            diagonal (fun j ↦ Real.sqrt (d (σ j))) * P := by
          simp only [Submonoid.coe_mul, Matrix.mul_assoc]
  exact singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A
    (fun j ↦ Real.sqrt (d (σ j))) (fun j ↦ Real.sqrt_nonneg _)
    (fun j k hjk ↦ Real.sqrt_le_sqrt (hanti hjk)) (U * Pinv) P hfac i

/-- Exact singular values of a matrix `A : Matrix (Fin n) (Fin n) ℝ` with `Aᵀ * A = diagonal d`,
`∀ i, 0 < d i`, and `Antitone d`: `(toEuclideanLin A).singularValues i = Real.sqrt (d i)`. -/
theorem singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_of_antitone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hGram : Aᵀ * A = diagonal d)
    (hd : ∀ i, 0 < d i) (hanti : Antitone d) (i : Fin n) :
    (toEuclideanLin A).singularValues i = Real.sqrt (d i) :=
  singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_perm hGram hd
    (σ := Equiv.refl (Fin n)) hanti i

/-- Exact singular values of a matrix `A : Matrix (Fin n) (Fin n) ℝ` with `Aᵀ * A = diagonal d`,
`∀ i, 0 < d i`, and `Monotone d`: `(toEuclideanLin A).singularValues i = Real.sqrt (d i.rev)`. -/
theorem singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_of_monotone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hGram : Aᵀ * A = diagonal d)
    (hd : ∀ i, 0 < d i) (hmono : Monotone d) (i : Fin n) :
    (toEuclideanLin A).singularValues i = Real.sqrt (d i.rev) := by
  have hanti : Antitone (d ∘ Fin.revPerm) := fun a b hab ↦
    hmono (Fin.rev_le_rev.mpr hab)
  simpa only [Fin.revPerm_apply] using
    singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_perm hGram hd hanti i

/-- Exact spectral norms and condition number for `A : Matrix (Fin n) (Fin n) ℝ` (`[NeZero n]`)
satisfying `Aᵀ * A = diagonal d`, `∀ i, 0 < d i`, and `Antitone d`. -/
theorem l2_opNorm_and_l2CondNumber_of_transpose_mul_self_eq_diagonal_of_antitone {n : ℕ}
    [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hGram : Aᵀ * A = diagonal d)
    (hd : ∀ i, 0 < d i) (hanti : Antitone d) :
    ‖A‖ = Real.sqrt (d 0) ∧
      ‖A⁻¹‖ = (Real.sqrt (d ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩))⁻¹ ∧
      A.l2CondNumber = Real.sqrt (d 0 / d ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) := by
  have hunit : IsUnit A :=
    isUnit_of_transpose_mul_self_eq_diagonal hGram fun i ↦ (hd i).ne'
  obtain ⟨-, hnorm, hinv, hcond⟩ := l2_opNorm_and_l2CondNumber_eq_singularValues hunit
  have hs0 : (toEuclideanLin A).singularValues 0 = Real.sqrt (d 0) := by
    simpa using singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_of_antitone
      hGram hd hanti 0
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hslast : (toEuclideanLin A).singularValues (n - 1) = Real.sqrt (d i_last) := by
    convert singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_of_antitone
      hGram hd hanti i_last
  rw [hs0] at hnorm hcond
  rw [hslast] at hinv hcond
  refine ⟨hnorm, hinv, ?_⟩
  rw [hcond, Real.sqrt_div (hd 0).le]

end OrthogonalColumnsSingularValues
end Matrix

namespace Polynomial.Chebyshev

open scoped Matrix

/-! ### Chebyshev Vandermonde matrix and normalized orthogonal factor -/

/-- The $n \times n$ first-kind Chebyshev Vandermonde (DCT collocation) matrix
$(V_n)_{j, k} = T_k(x_j)$, where $x_j = \cos\bigl(\frac{(2j + 1)\pi}{2n}\bigr)$ is the $j$-th
first-kind Chebyshev zero `Polynomial.chebyshevTZero n j`. -/
@[expose]
noncomputable def chebyshevVandermonde (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (j k : Fin n) ↦ (T ℝ (k : ℕ)).eval (chebyshevTZero n j)

/-- Definitional expansion of `Polynomial.Chebyshev.chebyshevVandermonde`. -/
theorem chebyshevVandermonde_def (n : ℕ) :
    chebyshevVandermonde n =
      Matrix.of fun (j k : Fin n) ↦ (T ℝ (k : ℕ)).eval (chebyshevTZero n j) := rfl

/-- Entry formula for `Polynomial.Chebyshev.chebyshevVandermonde`. -/
@[simp, grind =]
theorem chebyshevVandermonde_apply (n : ℕ) (j k : Fin n) :
    chebyshevVandermonde n j k = (T ℝ (k : ℕ)).eval (chebyshevTZero n j) := rfl

/-- Trigonometric cosine formula for the entries of `Polynomial.Chebyshev.chebyshevVandermonde`. -/
theorem chebyshevVandermonde_eq_cos (n : ℕ) (j k : Fin n) :
    chebyshevVandermonde n j k =
      Real.cos ((k : ℝ) * ((2 * (j : ℝ) + 1) / (2 * (n : ℝ)) * Real.pi)) := by
  rw [chebyshevVandermonde_apply, chebyshevTZero_def, T_real_cos]
  simp

/-- The $0$-th column of `chebyshevVandermonde n` (`[NeZero n]`) is identically `1`. -/
theorem chebyshevVandermonde_col_zero {n : ℕ} [NeZero n] (j : Fin n) :
    chebyshevVandermonde n j 0 = 1 := by
  simp [chebyshevVandermonde_apply]

/-- Action of `chebyshevVandermonde n` on a coefficient vector `c : Fin n → ℝ`: the $j$-th entry
evaluates the Chebyshev expansion $\sum_{k=0}^{n-1} c_k T_k$ at `chebyshevTZero n j`. -/
theorem chebyshevVandermonde_mulVec_apply (n : ℕ) (c : Fin n → ℝ) (j : Fin n) :
    (chebyshevVandermonde n *ᵥ c) j =
      (∑ k : Fin n, Polynomial.C (c k) * T ℝ (k : ℕ)).eval (chebyshevTZero n j) := by
  simp only [Matrix.mulVec, dotProduct, chebyshevVandermonde_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, mul_comm (c _)]

/-- The unitarily normalized Chebyshev Vandermonde matrix
$Q_n = V_n \mathrm{diag}(n^{-1/2}, (n/2)^{-1/2}, \dots, (n/2)^{-1/2})$. -/
@[expose]
noncomputable def chebyshevOrthonormalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  chebyshevVandermonde n *
    Matrix.diagonal (fun k : Fin n ↦ Real.sqrt (if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2))⁻¹

/-- Definitional expansion of `Polynomial.Chebyshev.chebyshevOrthonormalMatrix`. -/
theorem chebyshevOrthonormalMatrix_def (n : ℕ) :
    chebyshevOrthonormalMatrix n = chebyshevVandermonde n *
      Matrix.diagonal (fun k : Fin n ↦
        (Real.sqrt (if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2))⁻¹) := rfl

/-- Entry formula for `Polynomial.Chebyshev.chebyshevOrthonormalMatrix`. -/
@[simp, grind =]
theorem chebyshevOrthonormalMatrix_apply (n : ℕ) (j k : Fin n) :
    chebyshevOrthonormalMatrix n j k =
      (T ℝ k).eval (chebyshevTZero n j) /
        Real.sqrt (if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2) := by
  simp [chebyshevOrthonormalMatrix_def, Matrix.mul_diagonal, div_eq_mul_inv]

/-! ### Exact column orthogonality, invertibility, and DCT inverse -/

private lemma chebyshevGramDiag_pos {n : ℕ} (hn : 0 < n) (k : Fin n) :
    0 < if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2 := by
  split_ifs
  · exact Nat.cast_pos.mpr hn
  · exact half_pos (Nat.cast_pos.mpr hn)

private lemma chebyshevGramDiag_antitone (n : ℕ) :
    Antitone (fun k : Fin n ↦ if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2) := by
  intro i j hij
  by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0
  · simp [hi, hj]
  · simp only [hi, ↓reduceIte, hj]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  · have : (j : ℕ) ≠ 0 := fun hj0 ↦ hi (Nat.eq_zero_of_le_zero (hj0 ▸ hij))
    exact False.elim (this hj)
  · simp [hi, hj]

/-- Exact discrete squared $L^2$ sum of `T ℝ k` over the `n` first-kind Chebyshev zeros
`chebyshevTZero n`: for `k < n`, the sum equals `n` when `k = 0` and `n / 2` when `0 < k`. -/
theorem sum_eval_T_sq_chebyshevTZero {n k : ℕ} (hk : k < n) :
    ∑ j : Fin n, ((T ℝ k).eval (chebyshevTZero n j)) ^ 2 =
      if k = 0 then (n : ℝ) else (n : ℝ) / 2 := by
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hdeg : (T ℝ k * T ℝ k).degree < (2 * n : ℕ) := by
    have hk_deg : (T ℝ k).degree = (k : ℕ) := by simp [degree_T]
    have hmul : (T ℝ k * T ℝ k).degree ≤ (T ℝ k).degree + (T ℝ k).degree :=
      Polynomial.degree_mul_le _ _
    rw [hk_deg] at hmul
    refine hmul.trans_lt ?_
    exact_mod_cast (show k + k < 2 * n by omega)
  have hquad := (integral_eq_sumZeroes hn_ne hdeg).trans (chebyshevT_sumZeroes_eq hn_ne hdeg)
  simp_rw [Polynomial.eval_mul, ← pow_two] at hquad
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, ↓reduceIte]
    have hint : ∫ x, (T ℝ (0 : ℕ)).eval x ^ 2 ∂measureT = Real.pi := by
      simpa only [pow_two, Nat.cast_zero] using integral_eval_T_real_mul_self_measureT_zero
    rw [hint] at hquad
    field_simp [hpi_ne, hnR_ne] at hquad ⊢
    push_cast at hquad
    exact hquad.symm
  · simp only [hk0, ↓reduceIte]
    have hint : ∫ x, (T ℝ k).eval x ^ 2 ∂measureT = Real.pi / 2 := by
      simpa only [pow_two] using integral_T_real_mul_self_measureT_of_ne_zero hk0
    rw [hint] at hquad
    field_simp [hpi_ne, hnR_ne] at hquad ⊢
    linarith

/-- **Exact column orthogonality of `chebyshevVandermonde n`**:
`(chebyshevVandermonde n)ᵀ * chebyshevVandermonde n` is the diagonal matrix with `0`-th entry `n`
and remaining diagonal entries `n / 2`. -/
theorem transpose_chebyshevVandermonde_mul_self (n : ℕ) :
    (chebyshevVandermonde n)ᵀ * chebyshevVandermonde n =
      Matrix.diagonal (fun k : Fin n ↦ if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.transpose_apply, chebyshevVandermonde_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    simpa only [pow_two] using sum_eval_T_sq_chebyshevTZero i.isLt
  · simp only [hij, ↓reduceIte]
    exact sum_chebyshevT_discrete_orthogonality i.isLt j.isLt (Fin.val_ne_of_ne hij)

/-- `chebyshevVandermonde n` is nonsingular (`IsUnit`) for every `n : ℕ`. -/
theorem isUnit_chebyshevVandermonde (n : ℕ) : IsUnit (chebyshevVandermonde n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isUnit_of_subsingleton _
  · exact Matrix.isUnit_of_transpose_mul_self_eq_diagonal
      (transpose_chebyshevVandermonde_mul_self n)
      fun k ↦ (chebyshevGramDiag_pos hn k).ne'

/-- Exact absolute determinant of `chebyshevVandermonde n`:
`|(chebyshevVandermonde n).det| = √(n ^ n / 2 ^ (n - 1))` for all `n : ℕ`. -/
theorem abs_det_chebyshevVandermonde (n : ℕ) :
    |(chebyshevVandermonde n).det| = Real.sqrt ((n : ℝ) ^ n / 2 ^ (n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.det_isEmpty]
  · rw [Matrix.abs_det_eq_sqrt_prod_of_transpose_mul_self
        (transpose_chebyshevVandermonde_mul_self n)]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [div_pow, mul_div_assoc', ← pow_succ', Nat.succ_sub_one]

/-- The column-normalized Chebyshev matrix `chebyshevOrthonormalMatrix n` is orthogonal
(`∈ Matrix.unitaryGroup (Fin n) ℝ`) for every `n : ℕ`. -/
theorem chebyshevOrthonormalMatrix_mem_unitaryGroup (n : ℕ) :
    chebyshevOrthonormalMatrix n ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Matrix.mem_unitaryGroup_iff]
    exact Subsingleton.elim _ _
  · exact Matrix.mul_diagonal_inv_sqrt_mem_unitaryGroup
      (transpose_chebyshevVandermonde_mul_self n) (chebyshevGramDiag_pos hn)

/-- Polar-orthogonal factorization of `chebyshevVandermonde n`:
`V_n = Q_n * diag(√n, √(n/2), ..., √(n/2))`. -/
theorem chebyshevVandermonde_eq_orthonormal_mul_diagonal (n : ℕ) :
    chebyshevVandermonde n = chebyshevOrthonormalMatrix n *
      Matrix.diagonal (fun k : Fin n ↦
        Real.sqrt (if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2)) := by
  ext j k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 j
  · have hpos := chebyshevGramDiag_pos hn k
    have hne : Real.sqrt (if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    simp [chebyshevOrthonormalMatrix_def, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ hne]

/-- **Explicit DCT inverse of `chebyshevVandermonde n`**:
`(chebyshevVandermonde n)⁻¹ = diag(n⁻¹, 2/n, ..., 2/n) * (chebyshevVandermonde n)ᵀ`. -/
theorem inv_chebyshevVandermonde_eq (n : ℕ) :
    (chebyshevVandermonde n)⁻¹ =
      Matrix.diagonal (fun k : Fin n ↦ if (k : ℕ) = 0 then (n : ℝ)⁻¹ else 2 / (n : ℝ)) *
        (chebyshevVandermonde n)ᵀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · rw [Matrix.inv_eq_diagonal_inv_mul_transpose_of_transpose_mul_self
        (transpose_chebyshevVandermonde_mul_self n) fun k ↦ (chebyshevGramDiag_pos hn k).ne']
    congr 2
    funext k
    split_ifs <;> simp [inv_div]

/-- Entrywise Discrete Chebyshev Transform (DCT) coefficient recovery formula:
`((chebyshevVandermonde n)⁻¹ *ᵥ y) k` equals `w_k * ∑ j, T_k(x_j) y_j` with `w_0 = n⁻¹` and
`w_k = 2 / n` for `k ≥ 1`. -/
theorem inv_chebyshevVandermonde_mulVec_apply {n : ℕ} (y : Fin n → ℝ) (k : Fin n) :
    ((chebyshevVandermonde n)⁻¹ *ᵥ y) k =
      (if (k : ℕ) = 0 then (n : ℝ)⁻¹ else 2 / (n : ℝ)) *
        ∑ j : Fin n, (T ℝ k).eval (chebyshevTZero n j) * y j := by
  rw [inv_chebyshevVandermonde_eq n, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, chebyshevVandermonde_apply]

/-! ### Exact singular values, spectral norms, and `l2CondNumber = √2` -/

section ChebyshevConditioning
open scoped Matrix.Norms.L2Operator

/-- **Exact singular values of `chebyshevVandermonde n`**:
`σ_0(V_n) = √n` and `σ_k(V_n) = √(n / 2)` for `1 ≤ k < n`. -/
theorem singularValues_toEuclideanLin_chebyshevVandermonde (n : ℕ) (k : Fin n) :
    (Matrix.toEuclideanLin (chebyshevVandermonde n)).singularValues k =
      if (k : ℕ) = 0 then Real.sqrt n else Real.sqrt ((n : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 k
  · have hsing := Matrix.singularValues_toEuclideanLin_of_transpose_mul_self_eq_diagonal_of_antitone
      (transpose_chebyshevVandermonde_mul_self n) (chebyshevGramDiag_pos hn)
      (chebyshevGramDiag_antitone n) k
    rw [hsing]
    split_ifs <;> rfl

/-- Exact Euclidean spectral norm `‖chebyshevVandermonde n‖ = √n` for every `n : ℕ`. -/
theorem l2_opNorm_chebyshevVandermonde (n : ℕ) :
    ‖chebyshevVandermonde n‖ = Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : chebyshevVandermonde 0 = 0 := Subsingleton.elim _ _
    simp [h0]
  · have : NeZero n := ⟨hn.ne'⟩
    have hspec :=
      Matrix.l2_opNorm_and_l2CondNumber_of_transpose_mul_self_eq_diagonal_of_antitone
        (transpose_chebyshevVandermonde_mul_self n) (chebyshevGramDiag_pos hn)
        (chebyshevGramDiag_antitone n)
    simpa using hspec.1

/-- Exact inverse spectral norm `‖(chebyshevVandermonde 1)⁻¹‖ = 1` at `n = 1`. -/
theorem l2_opNorm_inv_chebyshevVandermonde_one :
    ‖(chebyshevVandermonde 1)⁻¹‖ = 1 := by
  have hspec :=
    Matrix.l2_opNorm_and_l2CondNumber_of_transpose_mul_self_eq_diagonal_of_antitone
      (transpose_chebyshevVandermonde_mul_self 1) (chebyshevGramDiag_pos Nat.one_pos)
      (chebyshevGramDiag_antitone 1)
  have hinv := hspec.2.1
  simp only [↓reduceIte, Nat.cast_one, Real.sqrt_one, inv_one] at hinv
  exact hinv

/-- Exact inverse spectral norm `‖(chebyshevVandermonde n)⁻¹‖ = √(2 / n)` for all `n ≥ 2`. -/
theorem l2_opNorm_inv_chebyshevVandermonde {n : ℕ} (hn : 2 ≤ n) :
    ‖(chebyshevVandermonde n)⁻¹‖ = Real.sqrt (2 / (n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hspec :=
    Matrix.l2_opNorm_and_l2CondNumber_of_transpose_mul_self_eq_diagonal_of_antitone
      (transpose_chebyshevVandermonde_mul_self n) (chebyshevGramDiag_pos hn_pos)
      (chebyshevGramDiag_antitone n)
  have hlast_ne : n - 1 ≠ 0 := by omega
  have hinv := hspec.2.1
  simp only [hlast_ne, ↓reduceIte] at hinv
  rw [hinv, ← Real.sqrt_inv, inv_div]

/-- Exact spectral condition number `(chebyshevVandermonde 1).l2CondNumber = 1` at `n = 1`. -/
theorem l2CondNumber_chebyshevVandermonde_one :
    (chebyshevVandermonde 1).l2CondNumber = 1 := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_chebyshevVandermonde 1,
    l2_opNorm_inv_chebyshevVandermonde_one]
  norm_num

/-- **Dimension-independent Chebyshev Vandermonde conditioning**: for every `n ≥ 2`,
`(chebyshevVandermonde n).l2CondNumber = √2`. -/
theorem l2CondNumber_chebyshevVandermonde {n : ℕ} (hn : 2 ≤ n) :
    (chebyshevVandermonde n).l2CondNumber = Real.sqrt 2 := by
  have hn_pos : 0 < n := by omega
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [Matrix.l2CondNumber_def, l2_opNorm_chebyshevVandermonde n,
    l2_opNorm_inv_chebyshevVandermonde hn, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  congr 1
  field_simp [hnR_ne]

/-- Universal condition-number bound `(chebyshevVandermonde n).l2CondNumber ≤ √2` for all `n`. -/
theorem l2CondNumber_chebyshevVandermonde_le (n : ℕ) :
    (chebyshevVandermonde n).l2CondNumber ≤ Real.sqrt 2 := by
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
    have h0 : chebyshevVandermonde 0 = 0 := Subsingleton.elim _ _
    rw [h0, Matrix.l2CondNumber_zero]
    exact Real.sqrt_nonneg 2
  · rw [l2CondNumber_chebyshevVandermonde_one]
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  · exact (l2CondNumber_chebyshevVandermonde hn2).le

end ChebyshevConditioning

/-! ### Collocation interpolation, discrete Parseval energy, and perturbation stability -/

section ChebyshevCollocationStability
open scoped Matrix.Norms.L2Operator

/-- **Unique Chebyshev expansion at first-kind zeros**: for any nodal data `y : Fin n → ℝ`, there
exists a unique coefficient vector `c : Fin n → ℝ` such that
`(∑ k : Fin n, Polynomial.C (c k) * T ℝ k).eval (chebyshevTZero n j) = y j` for all `j : Fin n`. -/
theorem existsUnique_chebyshev_coeff_of_eval_eq {n : ℕ} (y : Fin n → ℝ) :
    ∃! c : Fin n → ℝ, ∀ j : Fin n,
      (∑ k : Fin n, Polynomial.C (c k) * T ℝ (k : ℕ)).eval (chebyshevTZero n j) = y j := by
  have hunit := isUnit_chebyshevVandermonde n
  have hdet := (chebyshevVandermonde n).isUnit_iff_isUnit_det.mp hunit
  let c₀ : Fin n → ℝ := (chebyshevVandermonde n)⁻¹ *ᵥ y
  refine ⟨c₀, fun j ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← chebyshevVandermonde_mulVec_apply]
    have hmul : chebyshevVandermonde n *ᵥ c₀ = y := by
      simp [c₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]
    exact congr_fun hmul j
  · have hVc : chebyshevVandermonde n *ᵥ c = y :=
      _root_.funext fun j ↦ (chebyshevVandermonde_mulVec_apply n c j).trans (hc j)
    calc
      c = (chebyshevVandermonde n)⁻¹ *ᵥ (chebyshevVandermonde n *ᵥ c) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = c₀ := by rw [hVc]

/-- **Unique polynomial collocation at `chebyshevTZero n`**: for every `n : ℕ` and nodal data
`y : Fin n → ℝ`, there exists a unique polynomial `p : ℝ[X]` with `p.degree < n` satisfying
`p.eval (chebyshevTZero n j) = y j` for all `j : Fin n`. -/
theorem existsUnique_poly_degree_lt_of_eval_chebyshevTZero_eq {n : ℕ} (y : Fin n → ℝ) :
    ∃! p : ℝ[X], p.degree < n ∧ ∀ j : Fin n, p.eval (chebyshevTZero n j) = y j := by
  obtain ⟨c₀, hc₀_eval, -⟩ := existsUnique_chebyshev_coeff_of_eval_eq y
  let p₀ : ℝ[X] := ∑ k : Fin n, Polynomial.C (c₀ k) * T ℝ (k : ℕ)
  have hp₀_deg : p₀.degree < n := by
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ ↦ ?_
      calc
        (Polynomial.C (c₀ k) * T ℝ (k : ℕ)).degree
          ≤ (Polynomial.C (c₀ k)).degree + (T ℝ (k : ℕ)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + ((k : ℕ) : WithBot ℕ) := by
            rw [degree_T]
            exact add_le_add Polynomial.degree_C_le (by simp)
        _ < (n : WithBot ℕ) := by
            rw [zero_add]
            exact_mod_cast k.isLt
  refine ⟨p₀, ⟨hp₀_deg, hc₀_eval⟩, fun p ⟨hp_deg, hp_eval⟩ ↦ ?_⟩
  by_contra hne
  have hdiff_ne : p - p₀ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : (p - p₀).degree < n :=
    (Polynomial.degree_sub_le p p₀).trans_lt (max_lt hp_deg hp₀_deg)
  let rootsFin : Finset ℝ := Finset.univ.image (chebyshevTZero n)
  have hcard : rootsFin.card = n := by
    rw [Finset.card_image_of_injective Finset.univ (strictAnti_chebyshevTZero n).injective,
      Finset.card_fin]
  have hsub : rootsFin.val ⊆ (p - p₀).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨j, -, rfl⟩ := hx
    rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot, Polynomial.eval_sub, hp_eval j,
      hc₀_eval j, sub_self]
  have hle_nat : n ≤ (p - p₀).natDegree := by
    calc
      n = rootsFin.card := hcard.symm
      _ ≤ (p - p₀).roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset rootsFin.nodup).mpr hsub)
      _ ≤ (p - p₀).natDegree := Polynomial.card_roots' (p - p₀)
  have hbot : (n : WithBot ℕ) ≤ (p - p₀).degree := by
    rw [Polynomial.degree_eq_natDegree hdiff_ne]
    exact_mod_cast hle_nat
  exact not_lt_of_ge hbot hdiff_deg

/-- **Discrete Chebyshev Parseval energy identity**: for all `c : Fin n → ℝ`,
`∑ j, (chebyshevVandermonde n *ᵥ c) j ^ 2 = n * c_0 ^ 2 + (n / 2) * ∑_{k ≥ 1} c_k ^ 2`. -/
theorem sum_sq_chebyshevVandermonde_mulVec (n : ℕ) (c : Fin n → ℝ) :
    ∑ j : Fin n, (chebyshevVandermonde n *ᵥ c) j ^ 2 =
      ∑ k : Fin n, (if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2) * c k ^ 2 := by
  have hvec :
      (chebyshevVandermonde n *ᵥ c) ᵥ* chebyshevVandermonde n =
        (chebyshevVandermonde n)ᵀ *ᵥ (chebyshevVandermonde n *ᵥ c) := by
    rw [← Matrix.transpose_transpose (chebyshevVandermonde n), Matrix.vecMul_transpose,
      Matrix.transpose_transpose]
  have hdot :
      (chebyshevVandermonde n *ᵥ c) ⬝ᵥ (chebyshevVandermonde n *ᵥ c) =
        c ⬝ᵥ (((chebyshevVandermonde n)ᵀ * chebyshevVandermonde n) *ᵥ c) := by
    calc
      (chebyshevVandermonde n *ᵥ c) ⬝ᵥ (chebyshevVandermonde n *ᵥ c)
        = ((chebyshevVandermonde n *ᵥ c) ᵥ* chebyshevVandermonde n) ⬝ᵥ c := by
            rw [Matrix.dotProduct_mulVec]
      _ = ((chebyshevVandermonde n)ᵀ *ᵥ (chebyshevVandermonde n *ᵥ c)) ⬝ᵥ c := by
            rw [hvec]
      _ = c ⬝ᵥ (((chebyshevVandermonde n)ᵀ * chebyshevVandermonde n) *ᵥ c) := by
            rw [Matrix.mulVec_mulVec, dotProduct_comm]
  rw [transpose_chebyshevVandermonde_mul_self n] at hdot
  simpa only [dotProduct, Matrix.mulVec_diagonal, mul_assoc, ← pow_two, mul_comm (c _)] using hdot

/-- Euclidean coefficient stability bound for Chebyshev collocation:
for `1 ≤ n`, `‖(chebyshevVandermonde n)⁻¹ *ᵥ y‖₂ ≤ √(2 / n) * ‖y‖₂`. -/
theorem norm_chebyshev_coeff_le {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((chebyshevVandermonde n)⁻¹ *ᵥ y)‖ ≤
      Real.sqrt (2 / (n : ℝ)) * ‖WithLp.toLp 2 y‖ := by
  have hmul : ‖WithLp.toLp 2 ((chebyshevVandermonde n)⁻¹ *ᵥ y)‖ ≤
      ‖(chebyshevVandermonde n)⁻¹‖ * ‖WithLp.toLp 2 y‖ :=
    (chebyshevVandermonde n)⁻¹.l2_opNorm_mulVec y
  have hinv_le : ‖(chebyshevVandermonde n)⁻¹‖ ≤ Real.sqrt (2 / (n : ℝ)) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [l2_opNorm_inv_chebyshevVandermonde_one]
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 / ((1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by norm_num)
    · exact (l2_opNorm_inv_chebyshevVandermonde hn2).le
  exact hmul.trans (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))

private lemma norm_toLp_sq_eq_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ k : Fin n, v k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Two-sided discrete Chebyshev Parseval energy sandwich: for all `n : ℕ` and `c : Fin n → ℝ`,
`√(n / 2) * ‖c‖₂ ≤ ‖chebyshevVandermonde n *ᵥ c‖₂ ≤ √n * ‖c‖₂`. -/
theorem norm_chebyshev_eval_sandwich (n : ℕ) (c : Fin n → ℝ) :
    Real.sqrt ((n : ℝ) / 2) * ‖WithLp.toLp 2 c‖ ≤
        ‖WithLp.toLp 2 (chebyshevVandermonde n *ᵥ c)‖ ∧
      ‖WithLp.toLp 2 (chebyshevVandermonde n *ᵥ c)‖ ≤
        Real.sqrt n * ‖WithLp.toLp 2 c‖ := by
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsum := sum_sq_chebyshevVandermonde_mulVec n c
  have hlow_sum : ((n : ℝ) / 2) * ∑ k : Fin n, c k ^ 2 ≤
      ∑ j : Fin n, (chebyshevVandermonde n *ᵥ c) j ^ 2 := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : (n : ℝ) / 2 ≤ if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2 := by
      split_ifs <;> linarith
    exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg (c k))
  have hhigh_sum : ∑ j : Fin n, (chebyshevVandermonde n *ᵥ c) j ^ 2 ≤
      (n : ℝ) * ∑ k : Fin n, c k ^ 2 := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : (if (k : ℕ) = 0 then (n : ℝ) else (n : ℝ) / 2) ≤ (n : ℝ) := by
      split_ifs <;> linarith
    exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg (c k))
  refine ⟨?_, ?_⟩
  · rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity), norm_toLp_sq_eq_sum_sq, norm_toLp_sq_eq_sum_sq]
    exact hlow_sum
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt hn_nonneg, norm_toLp_sq_eq_sum_sq, norm_toLp_sq_eq_sum_sq]
    exact hhigh_sum

/-- **Two-sided Chebyshev collocation residual–error conditioning sandwich**: for `n ≥ 2`, if
`V_n c = y ≠ 0`, then for every `c_hat : EuclideanSpace ℝ (Fin n)`,
`(√2)⁻¹ * (‖y - V_n c_hat‖ / ‖y‖) ≤ ‖c - c_hat‖ / ‖c‖ ≤ √2 * (‖y - V_n c_hat‖ / ‖y‖)`. -/
theorem div_norm_sub_chebyshevVandermonde_sandwich {n : ℕ} (hn : 2 ≤ n)
    {c y : EuclideanSpace ℝ (Fin n)} (hc : (chebyshevVandermonde n).toEuclideanLin c = y)
    (hy : y ≠ 0) (c_hat : EuclideanSpace ℝ (Fin n)) :
    (Real.sqrt 2)⁻¹ * (‖y - (chebyshevVandermonde n).toEuclideanLin c_hat‖ / ‖y‖) ≤
        ‖c - c_hat‖ / ‖c‖ ∧
      ‖c - c_hat‖ / ‖c‖ ≤
        Real.sqrt 2 * (‖y - (chebyshevVandermonde n).toEuclideanLin c_hat‖ / ‖y‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := Matrix.div_norm_sub_sandwich_l2CondNumber (isUnit_chebyshevVandermonde n) hc hy c_hat
  rwa [l2CondNumber_chebyshevVandermonde hn] at h

/-- **Perturbed Chebyshev collocation nonsingularity**: for `n ≥ 2`, any perturbation `ΔV` with
`‖ΔV‖ < √(n / 2)` keeps `chebyshevVandermonde n + ΔV` nonsingular. -/
theorem isUnit_chebyshevVandermonde_add_of_norm_lt {n : ℕ} (hn : 2 ≤ n)
    {ΔV : Matrix (Fin n) (Fin n) ℝ} (hΔV : ‖ΔV‖ < Real.sqrt ((n : ℝ) / 2)) :
    IsUnit (chebyshevVandermonde n + ΔV) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hprod : ‖(chebyshevVandermonde n)⁻¹‖ * ‖ΔV‖ < 1 := by
    rw [l2_opNorm_inv_chebyshevVandermonde hn]
    have hinv_pos : 0 < Real.sqrt (2 / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    calc
      Real.sqrt (2 / (n : ℝ)) * ‖ΔV‖
        < Real.sqrt (2 / (n : ℝ)) * Real.sqrt ((n : ℝ) / 2) :=
          mul_lt_mul_of_pos_left hΔV hinv_pos
      _ = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have h1 : (2 / (n : ℝ)) * ((n : ℝ) / 2) = 1 := by field_simp [hn_pos.ne']
          rw [h1, Real.sqrt_one]
  exact Matrix.isUnit_add_of_l2_opNorm_inv_mul_lt_one (isUnit_chebyshevVandermonde n) hprod

/-- **Exact singularity-distance lower bound for `chebyshevVandermonde n`**: for `n ≥ 2`, any
matrix perturbation `ΔV` making `chebyshevVandermonde n + ΔV` singular satisfies
`√(n / 2) ≤ ‖ΔV‖`. -/
theorem norm_sub_ge_sqrt_div_two_of_det_add_chebyshevVandermonde_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {ΔV : Matrix (Fin n) (Fin n) ℝ} (hdet : (chebyshevVandermonde n + ΔV).det = 0) :
    Real.sqrt ((n : ℝ) / 2) ≤ ‖ΔV‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := Matrix.inv_l2_opNorm_inv_le_of_det_add_eq_zero (isUnit_chebyshevVandermonde n) hdet
  rwa [l2_opNorm_inv_chebyshevVandermonde hn, ← Real.sqrt_inv, inv_div] at h

/-- **Perturbed Chebyshev collocation forward sensitivity**: for `n ≥ 2`, if `V_n c = y ≠ 0` and
`√2 * ‖ΔV‖ < √n`, then `V_n + ΔV` is nonsingular and for every `Δy` there exists a unique `Δc`
solving `(V_n + ΔV)(c + Δc) = y + Δy` with relative error bounded via `κ_2(V_n) = √2`. -/
theorem existsUnique_chebyshev_perturbation_and_div_norm_le {n : ℕ} (hn : 2 ≤ n)
    {ΔV : Matrix (Fin n) (Fin n) ℝ} {c y : EuclideanSpace ℝ (Fin n)}
    (hc : (chebyshevVandermonde n).toEuclideanLin c = y) (hy : y ≠ 0)
    (hΔV : Real.sqrt 2 * ‖ΔV‖ < Real.sqrt n) (Δy : EuclideanSpace ℝ (Fin n)) :
    IsUnit (chebyshevVandermonde n + ΔV) ∧
      0 < 1 - Real.sqrt 2 * (‖ΔV‖ / Real.sqrt n) ∧
      ∃! Δc : EuclideanSpace ℝ (Fin n),
        (chebyshevVandermonde n + ΔV).toEuclideanLin (c + Δc) = y + Δy ∧
          ‖Δc‖ / ‖c‖ ≤ (Real.sqrt 2 / (1 - Real.sqrt 2 * (‖ΔV‖ / Real.sqrt n))) *
            (‖ΔV‖ / Real.sqrt n + ‖Δy‖ / ‖y‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcond_lt : (chebyshevVandermonde n).l2CondNumber * ‖ΔV‖ < ‖chebyshevVandermonde n‖ := by
    rwa [l2CondNumber_chebyshevVandermonde hn, l2_opNorm_chebyshevVandermonde n]
  have h := Matrix.existsUnique_add_perturbation_and_div_norm_le_l2CondNumber
    (isUnit_chebyshevVandermonde n) hc hy hcond_lt Δy
  rwa [l2CondNumber_chebyshevVandermonde hn, l2_opNorm_chebyshevVandermonde n] at h

end ChebyshevCollocationStability

/-! ### Small-dimension witnesses and monomial Vandermonde separation -/

section ChebyshevCollocationWitnesses
open scoped Matrix.Norms.L2Operator

private lemma norm_toLp_finTwo (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_finThree (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma norm_toLp_le_opNorm_mul_of_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {v w : Fin n → ℝ} (hMv : M *ᵥ v = w) :
    ‖WithLp.toLp 2 w‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ :=
  hMv ▸ M.l2_opNorm_mulVec v

/-- **Sharpness of `n ≥ 2` in `l2CondNumber_chebyshevVandermonde`**: at `n = 1`,
`chebyshevVandermonde 1 = 1` and `(chebyshevVandermonde 1).l2CondNumber = 1 ≠ √2`. -/
theorem chebyshevVandermonde_one_condNumber_witness :
    chebyshevVandermonde 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (chebyshevVandermonde 1).l2CondNumber = 1 ∧
      (chebyshevVandermonde 1).l2CondNumber ≠ Real.sqrt 2 := by
  have hmat : chebyshevVandermonde 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext j k
    fin_cases j; fin_cases k
    simp [chebyshevVandermonde_apply]
  have hcond : (chebyshevVandermonde 1).l2CondNumber = 1 := l2CondNumber_chebyshevVandermonde_one
  have hne : (1 : ℝ) ≠ Real.sqrt 2 := fun h ↦ by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    norm_num at hsq
  exact ⟨hmat, hcond, hcond ▸ hne⟩

/-- Explicit $2 \times 2$ evaluation of `chebyshevVandermonde 2` at $\pm \sqrt{2}/2$. -/
theorem chebyshevVandermonde_two :
    chebyshevVandermonde 2 =
      Matrix.of ![![1, Real.sqrt 2 / 2], ![1, -(Real.sqrt 2 / 2)]] := by
  have hx0 : chebyshevTZero 2 0 = Real.sqrt 2 / 2 := by
    rw [chebyshevTZero_def]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, Nat.cast_ofNat]
    rw [show (1 : ℝ) / (2 * 2) * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hx1 : chebyshevTZero 2 1 = -(Real.sqrt 2 / 2) := by
    rw [chebyshevTZero_def]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 * 1 + 1 : ℝ) / (2 * 2) * Real.pi = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  ext j k
  fin_cases j <;> fin_cases k <;> simp [chebyshevVandermonde_apply, hx0, hx1]

/-- Explicit $2 \times 2$ orthogonal Hadamard-like evaluation of `chebyshevOrthonormalMatrix 2`. -/
theorem chebyshevOrthonormalMatrix_two :
    chebyshevOrthonormalMatrix 2 =
      Matrix.of ![![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹],
        ![(Real.sqrt 2)⁻¹, -((Real.sqrt 2)⁻¹)]] := by
  have hhalf : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    norm_num
  rw [chebyshevOrthonormalMatrix_def, chebyshevVandermonde_two]
  ext j k
  fin_cases j <;> fin_cases k <;> simp [Matrix.mul_diagonal, hhalf]

/-- **Same-grid separation at `n = 3`**: on the exact same Chebyshev zero grid `chebyshevTZero 3`,
the Chebyshev Vandermonde matrix satisfies `(chebyshevVandermonde 3).l2CondNumber = √2`, whereas
the monomial Vandermonde matrix `Matrix.vandermonde (chebyshevTZero 3)` is nonsingular yet satisfies
`(5 / 3) * √3 ≤ (Matrix.vandermonde (chebyshevTZero 3)).l2CondNumber`, strictly worse than `√2`. -/
theorem l2CondNumber_chebyshevVandermonde_three_lt_vandermonde :
    IsUnit (Matrix.vandermonde (chebyshevTZero 3)) ∧
      (chebyshevVandermonde 3).l2CondNumber = Real.sqrt 2 ∧
      (5 / 3 : ℝ) * Real.sqrt 3 ≤ (Matrix.vandermonde (chebyshevTZero 3)).l2CondNumber ∧
      (chebyshevVandermonde 3).l2CondNumber <
        (Matrix.vandermonde (chebyshevTZero 3)).l2CondNumber := by
  -- Step 1: Verify nonsingularity and evaluate the three Chebyshev zeros `±√3 / 2, 0`.
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vandermonde (chebyshevTZero 3)
  have hM_unit : IsUnit M :=
    M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr (strictAnti_chebyshevTZero 3).injective))
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_unit
  have hx0 : chebyshevTZero 3 0 = Real.sqrt 3 / 2 := by
    rw [chebyshevTZero_def]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, Nat.cast_ofNat]
    rw [show (1 : ℝ) / (2 * 3) * Real.pi = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hx1 : chebyshevTZero 3 1 = 0 := by
    rw [chebyshevTZero_def]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 * 1 + 1 : ℝ) / (2 * 3) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hx2 : chebyshevTZero 3 2 = -(Real.sqrt 3 / 2) := by
    rw [chebyshevTZero_def]
    simp only [Fin.val_two, Nat.cast_ofNat]
    rw [show (2 * 2 + 1 : ℝ) / (2 * 3) * Real.pi = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  -- Step 2: Lower-bound `‖M‖ ≥ √3` on the first standard basis vector `e₀`.
  have hM_e0 : M *ᵥ ![1, 0, 0] = ![1, 1, 1] := by
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnorm_M : Real.sqrt 3 ≤ ‖M‖ := by
    have hv := norm_toLp_le_opNorm_mul_of_mulVec hM_e0
    rw [norm_toLp_finThree, norm_toLp_finThree] at hv
    norm_num at hv
    exact hv
  -- Step 3: Lower-bound `‖M⁻¹‖ ≥ 5 / 3` using `M (-3/4, 0, 1)ᵀ = (0, -3/4, 0)ᵀ`.
  have hv_act : M *ᵥ ![-(3 / 4 : ℝ), 0, 1] = ![0, -(3 / 4 : ℝ), 0] := by
    have h0 : (M *ᵥ ![-(3 / 4 : ℝ), 0, 1]) 0 = 0 := by
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vandermonde_apply,
        hx0, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, pow_zero, pow_one, mul_zero, add_zero]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h1 : (M *ᵥ ![-(3 / 4 : ℝ), 0, 1]) 1 = -(3 / 4 : ℝ) := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx1]
    have h2 : (M *ᵥ ![-(3 / 4 : ℝ), 0, 1]) 2 = 0 := by
      have hv0 : (![-(3 / 4 : ℝ), 0, 1] : Fin 3 → ℝ) 0 = -(3 / 4 : ℝ) := rfl
      have hv1 : (![-(3 / 4 : ℝ), 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
      have hv2 : (![-(3 / 4 : ℝ), 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vandermonde_apply,
        hx2, Fin.val_zero, Fin.val_one, Fin.val_two, hv0, hv1, hv2, pow_zero, pow_one, mul_zero,
        add_zero]
      rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hMinv_act : M⁻¹ *ᵥ ![0, -(3 / 4 : ℝ), 0] = ![-(3 / 4 : ℝ), 0, 1] := by
    rw [← hv_act, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec]
  have hnorm_Minv : (5 / 3 : ℝ) ≤ ‖M⁻¹‖ := by
    have hv := norm_toLp_le_opNorm_mul_of_mulVec hMinv_act
    rw [norm_toLp_finThree, norm_toLp_finThree] at hv
    have hL : Real.sqrt ((-(3 / 4 : ℝ)) ^ 2 + 0 ^ 2 + 1 ^ 2) = 5 / 4 := by
      rw [show (-(3 / 4 : ℝ)) ^ 2 + 0 ^ 2 + 1 ^ 2 = (5 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hR : Real.sqrt (0 ^ 2 + (-(3 / 4 : ℝ)) ^ 2 + 0 ^ 2) = 3 / 4 := by
      rw [show (0 : ℝ) ^ 2 + (-(3 / 4 : ℝ)) ^ 2 + 0 ^ 2 = (3 / 4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hL, hR] at hv
    linarith
  -- Step 4: Combine the norm lower bounds and compare `(5 / 3) * √3` with `√2`.
  have hcond_M : (5 / 3 : ℝ) * Real.sqrt 3 ≤ M.l2CondNumber := by
    rw [M.l2CondNumber_def, mul_comm (5 / 3 : ℝ) (Real.sqrt 3)]
    exact mul_le_mul hnorm_M hnorm_Minv (by positivity) (norm_nonneg M)
  have hcheb : (chebyshevVandermonde 3).l2CondNumber = Real.sqrt 2 :=
    l2CondNumber_chebyshevVandermonde (by norm_num)
  have hlt : Real.sqrt 2 < (5 / 3 : ℝ) * Real.sqrt 3 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg 2) (by positivity), Real.sq_sqrt (by norm_num), mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨hM_unit, hcheb, hcond_M, hcheb ▸ hlt.trans_le hcond_M⟩

/-- **Unbounded monomial Vandermonde conditioning vs. uniform Chebyshev conditioning**:
while `(chebyshevVandermonde n).l2CondNumber ≤ √2` uniformly for all `n : ℕ`, for every `C : ℝ`
there exists `ε > 0` such that the $2 \times 2$ monomial Vandermonde matrix
`Matrix.vandermonde ![0, ε]` is nonsingular yet satisfies
`C < (Matrix.vandermonde ![0, ε]).l2CondNumber`. -/
theorem exists_vandermonde_two_lt_l2CondNumber (C : ℝ) :
    (∀ n : ℕ, (chebyshevVandermonde n).l2CondNumber ≤ Real.sqrt 2) ∧
      ∃ ε : ℝ, 0 < ε ∧ IsUnit (Matrix.vandermonde ![(0 : ℝ), ε]) ∧
        C < (Matrix.vandermonde ![(0 : ℝ), ε]).l2CondNumber := by
  refine ⟨l2CondNumber_chebyshevVandermonde_le, ?_⟩
  -- Step 1: Set `ε = (max C 0 + 1)⁻¹ > 0` and verify nonsingularity of `M = vandermonde ![0, ε]`.
  let t : ℝ := max C 0 + 1
  have ht_pos : 0 < t := by dsimp [t]; linarith [le_max_right C 0]
  have hCt : C < t := by dsimp [t]; linarith [le_max_left C 0]
  let ε : ℝ := t⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr ht_pos
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vandermonde ![(0 : ℝ), ε]
  have hinj : Function.Injective ![(0 : ℝ), ε] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij.symm) hε_pos.ne'
    · exact absurd (by simpa using hij) hε_pos.ne'
    · rfl
  have hM_unit : IsUnit M :=
    M.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj))
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_unit
  -- Step 2: Lower-bound `‖M‖ ≥ √2 > 1` on `e₀ = (1, 0)ᵀ`.
  have hM_e0 : M *ᵥ ![1, 0] = ![1, 1] := by
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm_M : Real.sqrt 2 ≤ ‖M‖ := by
    have hv := norm_toLp_le_opNorm_mul_of_mulVec hM_e0
    rw [norm_toLp_finTwo, norm_toLp_finTwo] at hv
    norm_num at hv
    exact hv
  -- Step 3: Lower-bound `‖M⁻¹‖ ≥ t` using `M (1, -t)ᵀ = (1, 0)ᵀ`.
  have hv_act : M *ᵥ ![1, -t] = ![1, 0] := by
    have h0 : (M *ᵥ ![1, -t]) 0 = 1 := by
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (M *ᵥ ![1, -t]) 1 = 0 := by
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vandermonde_apply,
        Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one,
        mul_one, ε]
      rw [mul_neg, inv_mul_cancel₀ ht_pos.ne']
      norm_num
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hMinv_act : M⁻¹ *ᵥ ![1, 0] = ![1, -t] := by
    rw [← hv_act, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec]
  have ht_le_Minv : t ≤ ‖M⁻¹‖ := by
    have hv := norm_toLp_le_opNorm_mul_of_mulVec hMinv_act
    rw [norm_toLp_finTwo, norm_toLp_finTwo] at hv
    have h1_eq : Real.sqrt (1 ^ 2 + 0 ^ 2) = 1 := by norm_num
    rw [h1_eq, mul_one] at hv
    have htle : t ≤ Real.sqrt (1 ^ 2 + (-t) ^ 2) :=
      calc
        t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
        _ ≤ Real.sqrt (1 ^ 2 + (-t) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    exact htle.trans hv
  -- Step 4: Multiply the two norm bounds to conclude `C < M.l2CondNumber`.
  have h1_lt_M : 1 < ‖M‖ :=
    (show (1 : ℝ) < Real.sqrt 2 by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_le hnorm_M
  refine ⟨ε, hε_pos, hM_unit, ?_⟩
  rw [M.l2CondNumber_def]
  calc
    C < t := hCt
    _ = 1 * t := (one_mul t).symm
    _ < ‖M‖ * t := mul_lt_mul_of_pos_right h1_lt_M ht_pos
    _ ≤ ‖M‖ * ‖M⁻¹‖ := mul_le_mul_of_nonneg_left ht_le_Minv (norm_nonneg M)

end ChebyshevCollocationWitnesses

end Polynomial.Chebyshev
