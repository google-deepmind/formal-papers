module

public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance

import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Weinstein–Aronszajn Secular Master Equation and Deterministic Eigenvector Alignment

When a base noise matrix `S : Matrix p p 𝕜` is multiplicatively colored on both sides by
`Matrix.spikedColoring σSq θ v`, every non-bulk eigenvalue of the resulting spiked sample matrix
`Matrix.spikedSampleMatrix σSq θ v S = L * S * L` is governed by a deterministic rational secular
equation in the resolvent quadratic form `star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v)`. This module proves the
rank-one Weinstein–Aronszajn determinant identity, the secular master equation away from the bulk
spectrum of `S`, the exact one-dimensional outlier eigenspace parameterization and cosine-squared
alignment formula, the real-parameter resolvent quadratic form derivative for Hermitian `S`, and
concrete `Fin 2` non-vacuity and non-tautology witnesses.

## Main declarations

* `Matrix.det_one_add_vecMulVec_star`: rank-one determinant identity
  `(1 + vecMulVec w (star v)).det = 1 + star v ⬝ᵥ w`.
* `Matrix.spikedSampleMatrix`, `Matrix.spikedSecularFun`: multiplicative spiked sample matrix
  `L * S * L` and rational secular function `(1 + θ) + θ z ⟨v, (S - z • 1)⁻¹ v⟩`.
* `Matrix.det_mul_spikedCovariance_sub_smul_one`,
  `Matrix.inv_spikedColoring_one_mul_spikedSampleMatrix_mul`,
  `Matrix.charpoly_spikedSampleMatrix_one`, `Matrix.det_spikedSampleMatrix_one_sub_smul_one`:
  similarity reduction to `S * spikedCovariance 1 θ v` and determinant factorization.
* `Matrix.notMem_spectrum_iff_isUnit_sub_smul_one`,
  `Matrix.mem_spectrum_iff_det_sub_smul_one_eq_zero`,
  `Matrix.tfae_mem_spectrum_spikedSampleMatrix`, `Matrix.spikedSecularFun_eq_zero_iff`:
  three-way equivalence between outlier spectrum membership, vanishing shifted determinant, and
  vanishing secular function.
* `Matrix.eq_smul_of_spikedSampleMatrix_mulVec_eq`,
  `Matrix.star_dotProduct_ne_zero_of_spikedSampleMatrix_mulVec_eq`,
  `Matrix.spikedSecularFun_eq_zero_of_spikedSampleMatrix_mulVec_eq`,
  `Matrix.ne_zero_and_spikedSampleMatrix_mulVec_of_spikedSecularFun_eq_zero`:
  exact one-dimensional eigenspace parameterization by `(spikedColoring 1 θ v)⁻¹ * R_S(λ) *ᵥ v`.
* `Matrix.mul_sub_pos_of_spikedSampleMatrix_mulVec_eq`,
  `Matrix.norm_star_dotProduct_sq_of_spikedSampleMatrix_mulVec_eq`:
  positivity of the alignment denominator and exact formula for `‖star v ⬝ᵥ u‖ ^ 2`.
* `Matrix.IsHermitian.hasDerivAt_re_star_dotProduct_inv_sub_smul_one_mulVec`,
  `Matrix.IsHermitian.norm_star_dotProduct_sq_eq_div_deriv`:
  derivative of the real-parameter resolvent quadratic form `z ↦ Re ⟨v, (S - z • 1)⁻¹ v⟩`.
-/

public section

open Filter Topology Unitary
open scoped Matrix ComplexOrder

namespace Matrix

/-! ### Rank-one Weinstein–Aronszajn determinant identity -/

section SylvesterRankOne

variable {𝕜 p : Type*} [CommRing 𝕜] [Star 𝕜] [Fintype p] [DecidableEq p]

/-- Rank-one Weinstein–Aronszajn determinant identity: for any vectors `v, w : p → 𝕜` over a
commutative ring with `Star`, `det (1 + vecMulVec w (star v)) = 1 + star v ⬝ᵥ w`. -/
theorem det_one_add_vecMulVec_star (v w : p → 𝕜) :
    (1 + vecMulVec w (star v)).det = 1 + star v ⬝ᵥ w := by
  have h : (1 : Matrix p p 𝕜) + vecMulVec w (star v) = 1 - vecMulVec (-w) (star v) := by
    rw [neg_vecMulVec, sub_neg_eq_add]
  rw [h, TauCeti.det_one_sub_vecMulVec, dotProduct_neg, sub_neg_eq_add]

end SylvesterRankOne

/-! ### Multiplicative spiked sample matrix and secular function -/

section SampleMatrix

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p]

/-- Multiplicative spiked sample matrix `L(σSq, θ, v) * S * L(σSq, θ, v)`, obtained by two-sided
symmetric coloring of a base sample matrix `S` by `Matrix.spikedColoring σSq θ v`. -/
noncomputable def spikedSampleMatrix (σSq θ : ℝ) (v : p → 𝕜) (S : Matrix p p 𝕜) : Matrix p p 𝕜 :=
  spikedColoring σSq θ v * S * spikedColoring σSq θ v

/-- Definitional expansion of `Matrix.spikedSampleMatrix`. -/
theorem spikedSampleMatrix_def (σSq θ : ℝ) (v : p → 𝕜) (S : Matrix p p 𝕜) :
    spikedSampleMatrix σSq θ v S = spikedColoring σSq θ v * S * spikedColoring σSq θ v :=
  (rfl)

/-- With zero spike amplitude `θ = 0`, `Matrix.spikedSampleMatrix` rescales `S` by
`(Real.sqrt σSq : 𝕜) ^ 2`. -/
@[simp, grind =]
theorem spikedSampleMatrix_zero_spike (σSq : ℝ) (v : p → 𝕜) (S : Matrix p p 𝕜) :
    spikedSampleMatrix σSq 0 v S = (Real.sqrt σSq : 𝕜) ^ 2 • S := by
  classical
  rw [spikedSampleMatrix_def, spikedColoring_zero_spike, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]

/-- When `0 ≤ σSq`, `Matrix.spikedSampleMatrix σSq 0 v S` reduces to `(σSq : 𝕜) • S`. -/
theorem spikedSampleMatrix_zero_spike_of_nonneg {σSq : ℝ} (hσ : 0 ≤ σSq) (v : p → 𝕜)
    (S : Matrix p p 𝕜) :
    spikedSampleMatrix σSq 0 v S = (σSq : 𝕜) • S := by
  rw [spikedSampleMatrix_zero_spike, ← RCLike.ofReal_pow, Real.sq_sqrt hσ]

/-- Along the zero spike vector, `Matrix.spikedSampleMatrix` rescales `S` by
`(Real.sqrt σSq : 𝕜) ^ 2`. -/
@[simp, grind =]
theorem spikedSampleMatrix_zero_vec (σSq θ : ℝ) (S : Matrix p p 𝕜) :
    spikedSampleMatrix σSq θ (0 : p → 𝕜) S = (Real.sqrt σSq : 𝕜) ^ 2 • S := by
  classical
  rw [spikedSampleMatrix_def, spikedColoring_zero_vec, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]

/-- When `0 ≤ σSq`, `Matrix.spikedSampleMatrix σSq θ 0 S` reduces to `(σSq : 𝕜) • S`. -/
theorem spikedSampleMatrix_zero_vec_of_nonneg {σSq : ℝ} (hσ : 0 ≤ σSq) (θ : ℝ)
    (S : Matrix p p 𝕜) :
    spikedSampleMatrix σSq θ (0 : p → 𝕜) S = (σSq : 𝕜) • S := by
  rw [spikedSampleMatrix_zero_vec, ← RCLike.ofReal_pow, Real.sq_sqrt hσ]

/-- Coloring the zero matrix yields the zero matrix. -/
@[simp]
theorem spikedSampleMatrix_zero (σSq θ : ℝ) (v : p → 𝕜) :
    spikedSampleMatrix σSq θ v 0 = 0 := by simp [spikedSampleMatrix_def]

/-- Two-sided coloring by `Matrix.spikedColoring` preserves Hermitian matrices. -/
theorem isHermitian_spikedSampleMatrix (σSq θ : ℝ) (v : p → 𝕜) {S : Matrix p p 𝕜}
    (hS : S.IsHermitian) :
    (spikedSampleMatrix σSq θ v S).IsHermitian := by
  have h : spikedSampleMatrix σSq θ v S =
      spikedColoring σSq θ v * S * (spikedColoring σSq θ v)ᴴ := by
    rw [spikedSampleMatrix_def, (isHermitian_spikedColoring σSq θ v).eq]
  rw [h]
  exact isHermitian_mul_mul_conjTranspose (spikedColoring σSq θ v) hS

/-- Two-sided coloring by `Matrix.spikedColoring` preserves positive semidefiniteness. -/
theorem posSemidef_spikedSampleMatrix (σSq θ : ℝ) (v : p → 𝕜) {S : Matrix p p 𝕜}
    (hS : S.PosSemidef) :
    (spikedSampleMatrix σSq θ v S).PosSemidef := by
  have h : spikedSampleMatrix σSq θ v S =
      spikedColoring σSq θ v * S * (spikedColoring σSq θ v)ᴴ := by
    rw [spikedSampleMatrix_def, (isHermitian_spikedColoring σSq θ v).eq]
  rw [h]
  exact hS.mul_mul_conjTranspose_same (spikedColoring σSq θ v)

end SampleMatrix

section SecularDefs

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

/-- At `S = 1`, when `0 ≤ σSq`, `0 ≤ σSq + θ`, and `∑ i, ‖v i‖ ^ 2 = 1`,
`Matrix.spikedSampleMatrix σSq θ v 1` recovers `Matrix.spikedCovariance σSq θ v`. -/
theorem spikedSampleMatrix_one {σSq θ : ℝ} {v : p → 𝕜} (hσ : 0 ≤ σSq) (hσθ : 0 ≤ σSq + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    spikedSampleMatrix σSq θ v 1 = spikedCovariance σSq θ v := by
  rw [spikedSampleMatrix_def, Matrix.mul_one, spikedColoring_mul_self hσ hσθ hv]

/-- The unit-noise spiked secular function
`ℳ(S, θ, v; z) = (1 + θ) + θ z (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v))`, where `(S - z • 1)⁻¹` denotes
the classical matrix inverse when `S - z • 1` is invertible and `0` when singular. -/
noncomputable def spikedSecularFun (S : Matrix p p 𝕜) (θ : ℝ) (v : p → 𝕜) (z : 𝕜) : 𝕜 :=
  (1 + (θ : 𝕜)) + (θ : 𝕜) * z * (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v))

/-- Definitional expansion of `Matrix.spikedSecularFun`. -/
theorem spikedSecularFun_def (S : Matrix p p 𝕜) (θ : ℝ) (v : p → 𝕜) (z : 𝕜) :
    spikedSecularFun S θ v z =
      (1 + (θ : 𝕜)) + (θ : 𝕜) * z * (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v)) :=
  (rfl)

/-- At zero spike amplitude `θ = 0`, `Matrix.spikedSecularFun` is identically `1`. -/
@[simp, grind =]
theorem spikedSecularFun_zero_spike (S : Matrix p p 𝕜) (v : p → 𝕜) (z : 𝕜) :
    spikedSecularFun S 0 v z = 1 := by simp [spikedSecularFun_def]

/-- Along the zero vector, `Matrix.spikedSecularFun` equals `1 + θ`. -/
@[simp, grind =]
theorem spikedSecularFun_zero_vec (S : Matrix p p 𝕜) (θ : ℝ) (z : 𝕜) :
    spikedSecularFun S θ 0 z = 1 + (θ : 𝕜) := by simp [spikedSecularFun_def]

/-- At spectral parameter `z = 0`, `Matrix.spikedSecularFun` equals `1 + θ`. -/
@[simp, grind =]
theorem spikedSecularFun_at_zero (S : Matrix p p 𝕜) (θ : ℝ) (v : p → 𝕜) :
    spikedSecularFun S θ v 0 = 1 + (θ : 𝕜) := by simp [spikedSecularFun_def]

/-- When `S - z • 1` is not a unit, its nonsingular inverse vanishes and `Matrix.spikedSecularFun`
reduces to `1 + θ`. -/
theorem spikedSecularFun_of_not_isUnit {S : Matrix p p 𝕜} {z : 𝕜} (h : ¬ IsUnit (S - z • 1))
    (θ : ℝ) (v : p → 𝕜) :
    spikedSecularFun S θ v z = 1 + (θ : 𝕜) := by
  have hinv : (S - z • 1)⁻¹ = 0 :=
    nonsing_inv_apply_not_isUnit _ ((isUnit_iff_isUnit_det _).not.mp h)
  simp [spikedSecularFun_def, hinv]

end SecularDefs

/-! ### Spectrum–invertibility bridge and Weinstein–Aronszajn secular master equation -/

section SpectrumBridge

/-- For any square matrix `M` over a commutative ring, `z ∉ spectrum 𝕜 M` holds if and only if
`M - z • 1` is a unit in `Matrix p p 𝕜`. -/
theorem notMem_spectrum_iff_isUnit_sub_smul_one {𝕜 p : Type*} [CommRing 𝕜] [Fintype p]
    [DecidableEq p] (M : Matrix p p 𝕜) (z : 𝕜) :
    z ∉ spectrum 𝕜 M ↔ IsUnit (M - z • 1) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
  exact ⟨fun h ↦ neg_sub (z • 1) M ▸ h.neg, fun h ↦ neg_sub M (z • 1) ▸ h.neg⟩

/-- For any square matrix `M` over a field, `z ∈ spectrum 𝕜 M` holds if and only if
`(M - z • 1).det = 0`. -/
theorem mem_spectrum_iff_det_sub_smul_one_eq_zero {𝕜 p : Type*} [Field 𝕜] [Fintype p]
    [DecidableEq p] (M : Matrix p p 𝕜) (z : 𝕜) :
    z ∈ spectrum 𝕜 M ↔ (M - z • 1).det = 0 := by
  rw [← not_iff_not, notMem_spectrum_iff_isUnit_sub_smul_one, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, ne_eq]

end SpectrumBridge

section SecularMaster

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

/-- Weinstein–Aronszajn determinant factorization: when `∑ i, ‖v i‖ ^ 2 = 1` and `S - z • 1` is
invertible, `(S * spikedCovariance 1 θ v - z • 1).det = (S - z • 1).det * spikedSecularFun S θ v z`
for every `θ : ℝ`. -/
theorem det_mul_spikedCovariance_sub_smul_one {S : Matrix p p 𝕜} {v : p → 𝕜} {z : 𝕜} (θ : ℝ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hS : IsUnit (S - z • 1)) :
    (S * spikedCovariance 1 θ v - z • 1).det = (S - z • 1).det * spikedSecularFun S θ v z := by
  set A : Matrix p p 𝕜 := S - z • 1
  set w : p → 𝕜 := (θ : 𝕜) • (v + z • (A⁻¹ *ᵥ v))
  have hAAinv : A * A⁻¹ = 1 := mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hS)
  have hAw : A *ᵥ w = (θ : 𝕜) • (S *ᵥ v) := by
    dsimp only [w, A]
    rw [mulVec_smul, mulVec_add, sub_mulVec, smul_mulVec, one_mulVec, mulVec_smul,
      mulVec_mulVec, hAAinv, one_mulVec, sub_add_cancel]
  have hfac : S * spikedCovariance 1 θ v - z • 1 = A * (1 + vecMulVec w (star v)) := by
    rw [spikedCovariance_def, RCLike.ofReal_one, one_smul, mul_add, Matrix.mul_one,
      Matrix.mul_smul, mul_vecMulVec, ← smul_vecMulVec, ← hAw, ← mul_vecMulVec, mul_add,
      Matrix.mul_one]
    dsimp only [A]; abel
  have hvv : star v ⬝ᵥ v = 1 := by
    rw [star_dotProduct_self_eq_sum_norm_sq, hv, RCLike.ofReal_one]
  rw [hfac, det_mul, det_one_add_vecMulVec_star]
  congr 1; dsimp only [w, A]
  rw [spikedSecularFun_def, dotProduct_smul, dotProduct_add, dotProduct_smul, hvv, smul_eq_mul,
    smul_eq_mul]
  ring

/-- At unit bulk variance, `Matrix.spikedColoring 1 θ v` is invertible whenever `0 < 1 + θ` and
`∑ i, ‖v i‖ ^ 2 = 1`. -/
theorem isUnit_spikedColoring_one {θ : ℝ} {v : p → 𝕜} (hθ : 0 < 1 + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    IsUnit (spikedColoring 1 θ v) := by
  rw [spikedColoring_def]
  refine isUnit_spikedCovariance (by simp) ?_
  rw [hv, mul_one, add_sub_cancel]
  exact (Real.sqrt_pos.mpr hθ).ne'

/-- Similarity identity conjugating `Matrix.spikedSampleMatrix 1 θ v S` by
`Matrix.spikedColoring 1 θ v` into `S * Matrix.spikedCovariance 1 θ v`. -/
theorem inv_spikedColoring_one_mul_spikedSampleMatrix_mul {θ : ℝ} {v : p → 𝕜} (hθ : 0 < 1 + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (S : Matrix p p 𝕜) :
    (spikedColoring 1 θ v)⁻¹ * spikedSampleMatrix 1 θ v S * spikedColoring 1 θ v =
      S * spikedCovariance 1 θ v := by
  set L : Matrix p p 𝕜 := spikedColoring 1 θ v
  have hLinvL : L⁻¹ * L = 1 :=
    nonsing_inv_mul L ((isUnit_iff_isUnit_det L).mp (isUnit_spikedColoring_one hθ hv))
  calc
    L⁻¹ * spikedSampleMatrix 1 θ v S * L
      = (L⁻¹ * L) * S * (L * L) := by
        rw [spikedSampleMatrix_def]; dsimp only [L]; simp only [Matrix.mul_assoc]
    _ = S * spikedCovariance 1 θ v := by
        rw [hLinvL, Matrix.one_mul, spikedColoring_mul_self zero_le_one hθ.le hv]

/-- When `0 < 1 + θ` and `∑ i, ‖v i‖ ^ 2 = 1`, `Matrix.spikedSampleMatrix 1 θ v S` and
`S * Matrix.spikedCovariance 1 θ v` have identical characteristic polynomials. -/
theorem charpoly_spikedSampleMatrix_one {θ : ℝ} {v : p → 𝕜} (hθ : 0 < 1 + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (S : Matrix p p 𝕜) :
    (spikedSampleMatrix 1 θ v S).charpoly = (S * spikedCovariance 1 θ v).charpoly := by
  let u : (Matrix p p 𝕜)ˣ := (isUnit_spikedColoring_one hθ hv).unit
  have hconj : (u : Matrix p p 𝕜)⁻¹ * spikedSampleMatrix 1 θ v S * (u : Matrix p p 𝕜) =
      S * spikedCovariance 1 θ v :=
    inv_spikedColoring_one_mul_spikedSampleMatrix_mul hθ hv S
  rw [← hconj, charpoly_units_conj']

/-- When `0 < 1 + θ` and `∑ i, ‖v i‖ ^ 2 = 1`, `Matrix.spikedSampleMatrix 1 θ v S` and
`S * Matrix.spikedCovariance 1 θ v` have identical shifted determinants at every `z : 𝕜`. -/
theorem det_spikedSampleMatrix_one_sub_smul_one {θ : ℝ} {v : p → 𝕜} (hθ : 0 < 1 + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (S : Matrix p p 𝕜) (z : 𝕜) :
    (spikedSampleMatrix 1 θ v S - z • 1).det = (S * spikedCovariance 1 θ v - z • 1).det := by
  set L : Matrix p p 𝕜 := spikedColoring 1 θ v
  have hLinvL : L⁻¹ * L = 1 :=
    nonsing_inv_mul L ((isUnit_iff_isUnit_det L).mp (isUnit_spikedColoring_one hθ hv))
  have hshift : L⁻¹ * (spikedSampleMatrix 1 θ v S - z • 1) * L =
      S * spikedCovariance 1 θ v - z • 1 := by
    rw [mul_sub, sub_mul, inv_spikedColoring_one_mul_spikedSampleMatrix_mul hθ hv S,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hLinvL]
  rw [← hshift, det_mul, det_mul, mul_right_comm, ← det_mul, hLinvL, det_one, one_mul]

/-- Shifted determinant factorization for `Matrix.spikedSampleMatrix 1 θ v S` away from the
spectrum of `S`. -/
theorem det_spikedSampleMatrix_one_sub_smul_one_eq {S : Matrix p p 𝕜} {θ : ℝ} {v : p → 𝕜} {z : 𝕜}
    (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hS : IsUnit (S - z • 1)) :
    (spikedSampleMatrix 1 θ v S - z • 1).det = (S - z • 1).det * spikedSecularFun S θ v z := by
  rw [det_spikedSampleMatrix_one_sub_smul_one hθ hv S z,
    det_mul_spikedCovariance_sub_smul_one θ hv hS]

/-- When `0 < 1 + θ`, `∑ i, ‖v i‖ ^ 2 = 1`, and `IsUnit (S - z • 1)`, the shifted determinant of
`Matrix.spikedSampleMatrix 1 θ v S` vanishes iff `Matrix.spikedSecularFun S θ v z = 0`. -/
theorem det_spikedSampleMatrix_one_sub_smul_one_eq_zero_iff {S : Matrix p p 𝕜} {θ : ℝ}
    {v : p → 𝕜} {z : 𝕜} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hS : IsUnit (S - z • 1)) :
    (spikedSampleMatrix 1 θ v S - z • 1).det = 0 ↔ spikedSecularFun S θ v z = 0 := by
  have hdet_ne : (S - z • 1).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hS).ne_zero
  rw [det_spikedSampleMatrix_one_sub_smul_one_eq hθ hv hS, mul_eq_zero, or_iff_right hdet_ne]

/-- Secular master equation (`IsUnit` form): for `0 < 1 + θ`, `∑ i, ‖v i‖ ^ 2 = 1`, and
`IsUnit (S - z • 1)`, `z` belongs to the spectrum of `Matrix.spikedSampleMatrix 1 θ v S` if and
only if `Matrix.spikedSecularFun S θ v z = 0`. -/
theorem mem_spectrum_spikedSampleMatrix_one_iff {S : Matrix p p 𝕜} {θ : ℝ} {v : p → 𝕜} {z : 𝕜}
    (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hS : IsUnit (S - z • 1)) :
    z ∈ spectrum 𝕜 (spikedSampleMatrix 1 θ v S) ↔ spikedSecularFun S θ v z = 0 := by
  rw [mem_spectrum_iff_det_sub_smul_one_eq_zero,
    det_spikedSampleMatrix_one_sub_smul_one_eq_zero_iff hθ hv hS]

/-- Three-way secular equivalence (`IsUnit` form): when `0 < 1 + θ`, `∑ i, ‖v i‖ ^ 2 = 1`, and
`IsUnit (S - z • 1)`, membership `z ∈ spectrum 𝕜 (spikedSampleMatrix 1 θ v S)`, vanishing shifted
determinant, and vanishing `Matrix.spikedSecularFun S θ v z` are all equivalent. -/
theorem tfae_mem_spectrum_spikedSampleMatrix {S : Matrix p p 𝕜} {θ : ℝ} {v : p → 𝕜} {z : 𝕜}
    (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hS : IsUnit (S - z • 1)) :
    List.TFAE [z ∈ spectrum 𝕜 (spikedSampleMatrix 1 θ v S),
      (spikedSampleMatrix 1 θ v S - z • 1).det = 0,
      spikedSecularFun S θ v z = 0] := by
  have h12 := mem_spectrum_iff_det_sub_smul_one_eq_zero (spikedSampleMatrix 1 θ v S) z
  have h23 := det_spikedSampleMatrix_one_sub_smul_one_eq_zero_iff hθ hv hS
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    h12, h23, iff_self, and_self]

/-- Shifted determinant vanishing equivalence under `z ∉ spectrum 𝕜 S`. -/
theorem det_spikedSampleMatrix_one_sub_smul_one_eq_zero_iff_of_notMem {S : Matrix p p 𝕜} {θ : ℝ}
    {v : p → 𝕜} {z : 𝕜} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hz : z ∉ spectrum 𝕜 S) :
    (spikedSampleMatrix 1 θ v S - z • 1).det = 0 ↔ spikedSecularFun S θ v z = 0 :=
  det_spikedSampleMatrix_one_sub_smul_one_eq_zero_iff hθ hv
    ((notMem_spectrum_iff_isUnit_sub_smul_one S z).mp hz)

/-- Secular master equation (`z ∉ spectrum 𝕜 S` form). -/
theorem mem_spectrum_spikedSampleMatrix_one_iff_of_notMem {S : Matrix p p 𝕜} {θ : ℝ} {v : p → 𝕜}
    {z : 𝕜} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hz : z ∉ spectrum 𝕜 S) :
    z ∈ spectrum 𝕜 (spikedSampleMatrix 1 θ v S) ↔ spikedSecularFun S θ v z = 0 :=
  mem_spectrum_spikedSampleMatrix_one_iff hθ hv
    ((notMem_spectrum_iff_isUnit_sub_smul_one S z).mp hz)

/-- Three-way secular equivalence (`z ∉ spectrum 𝕜 S` form). -/
theorem tfae_mem_spectrum_spikedSampleMatrix_of_notMem {S : Matrix p p 𝕜} {θ : ℝ} {v : p → 𝕜}
    {z : 𝕜} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hz : z ∉ spectrum 𝕜 S) :
    List.TFAE [z ∈ spectrum 𝕜 (spikedSampleMatrix 1 θ v S),
      (spikedSampleMatrix 1 θ v S - z • 1).det = 0,
      spikedSecularFun S θ v z = 0] :=
  tfae_mem_spectrum_spikedSampleMatrix hθ hv
    ((notMem_spectrum_iff_isUnit_sub_smul_one S z).mp hz)

/-- Whenever `θ ≠ 0`, `spikedSecularFun S θ v z = 0` is equivalent to the master potential equation
`-z * (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v)) = 1 + (θ : 𝕜)⁻¹`. -/
theorem spikedSecularFun_eq_zero_iff (S : Matrix p p 𝕜) {θ : ℝ} (hθ : θ ≠ 0) (v : p → 𝕜)
    (z : 𝕜) :
    spikedSecularFun S θ v z = 0 ↔
      -z * (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v)) = 1 + (θ : 𝕜)⁻¹ := by
  have hθK : (θ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hθ
  rw [spikedSecularFun_def]
  constructor
  · intro h
    apply mul_left_cancel₀ (neg_ne_zero.mpr hθK)
    calc
      -(θ : 𝕜) * (-z * (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v)))
        = (θ : 𝕜) * z * (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v)) := by ring
      _ = -(1 + (θ : 𝕜)) := eq_neg_of_add_eq_zero_right h
      _ = -(θ : 𝕜) * (1 + (θ : 𝕜)⁻¹) := by field_simp [hθK]; ring
  · intro h
    calc
      1 + (θ : 𝕜) + (θ : 𝕜) * z * (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v))
        = 1 + (θ : 𝕜) - (θ : 𝕜) * (-z * (star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v))) := by ring
      _ = 1 + (θ : 𝕜) - (θ : 𝕜) * (1 + (θ : 𝕜)⁻¹) := by rw [h]
      _ = 0 := by field_simp [hθK]; ring

/-- When `θ ≠ 0` and `z ≠ 0`, `spikedSecularFun S θ v z = 0` isolates the resolvent quadratic form
as `star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v) = -(1 + θ) / (θ * z)`. -/
theorem spikedSecularFun_eq_zero_iff_dotProduct_eq (S : Matrix p p 𝕜) {θ : ℝ} {z : 𝕜}
    (hθ : θ ≠ 0) (hz : z ≠ 0) (v : p → 𝕜) :
    spikedSecularFun S θ v z = 0 ↔
      star v ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ v) = -(1 + (θ : 𝕜)) / ((θ : 𝕜) * z) := by
  have hθK : (θ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hθ
  have hmul : (θ : 𝕜) * z ≠ 0 := mul_ne_zero hθK hz
  rw [spikedSecularFun_def]
  constructor
  · intro h; rw [eq_div_iff hmul]; linear_combination h
  · intro h; rw [h]; field_simp [hmul]; ring

end SecularMaster

/-! ### Deterministic outlier eigenspace and exact cosine-squared alignment -/

section EigenvectorAlignment

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

private lemma inv_spikedColoring_one_sub_mulVec {θ : ℝ} {v : p → 𝕜} (hθ : 0 < 1 + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (u : p → 𝕜) :
    ((spikedColoring 1 θ v)⁻¹ - spikedColoring 1 θ v) *ᵥ u =
      (-((θ / Real.sqrt (1 + θ) : ℝ) : 𝕜) * (star v ⬝ᵥ u)) • v := by
  have hsq : Real.sqrt (1 + θ) ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hcoef : -((θ / Real.sqrt (1 + θ) : ℝ) : 𝕜) =
      (((Real.sqrt (1 + θ))⁻¹ - 1 : ℝ) : 𝕜) - (((Real.sqrt (1 + θ) - 1 : ℝ) : 𝕜)) := by
    have hmul : Real.sqrt (1 + θ) * Real.sqrt (1 + θ) = 1 + θ := Real.mul_self_sqrt hθ.le
    have hreal : -(θ / Real.sqrt (1 + θ)) =
        (Real.sqrt (1 + θ))⁻¹ - 1 - (Real.sqrt (1 + θ) - 1) := by
      field_simp [hsq]; linarith
    exact_mod_cast hreal
  rw [sub_mulVec, inv_spikedColoring zero_lt_one hθ hv, spikedColoring_def,
    spikedCovariance_mulVec, spikedCovariance_mulVec, Real.sqrt_one, inv_one]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, RCLike.ofReal_one, one_smul, smul_eq_mul]
  rw [hcoef]; ring

private lemma isHermitian_inv_spikedColoring_one {θ : ℝ} {v : p → 𝕜} (hθ : 0 < 1 + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (spikedColoring 1 θ v)⁻¹.IsHermitian := by
  rw [inv_spikedColoring zero_lt_one hθ hv]
  exact isHermitian_spikedCovariance _ _ _

private lemma inv_spikedColoring_one_mul_self {θ : ℝ} {v : p → 𝕜} (hθ : 0 < 1 + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    (spikedColoring 1 θ v)⁻¹ * (spikedColoring 1 θ v)⁻¹ =
      spikedCovariance 1 (-θ / (1 + θ)) v := by
  have hsq : Real.sqrt (1 + θ) ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hmul : Real.sqrt (1 + θ) * Real.sqrt (1 + θ) = 1 + θ := Real.mul_self_sqrt hθ.le
  rw [inv_spikedColoring zero_lt_one hθ hv, spikedCovariance_mul_spikedCovariance, hv, mul_one,
    Real.sqrt_one, inv_one, one_mul]
  congr 1; field_simp [hsq]; nlinarith

private lemma sum_norm_inv_spikedColoring_one_mulVec_sq {θ : ℝ} {v : p → 𝕜} (hθ : 0 < 1 + θ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) (y : p → 𝕜) :
    ∑ i, ‖((spikedColoring 1 θ v)⁻¹ *ᵥ y) i‖ ^ 2 =
      ∑ i, ‖y i‖ ^ 2 - (θ / (1 + θ)) * ‖star v ⬝ᵥ y‖ ^ 2 := by
  set L : Matrix p p 𝕜 := spikedColoring 1 θ v
  have hswap : star y ⬝ᵥ v = star (star v ⬝ᵥ y) := by rw [star_dotProduct, dotProduct_comm]
  have hnorm_ip : (star v ⬝ᵥ y) * (star y ⬝ᵥ v) = ((‖star v ⬝ᵥ y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hswap, mul_comm, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  apply RCLike.ofReal_injective (K := 𝕜)
  calc
    ((∑ i, ‖(L⁻¹ *ᵥ y) i‖ ^ 2 : ℝ) : 𝕜)
      = star (L⁻¹ *ᵥ y) ⬝ᵥ (L⁻¹ *ᵥ y) := (star_dotProduct_self_eq_sum_norm_sq _).symm
    _ = star y ⬝ᵥ ((L⁻¹ * L⁻¹) *ᵥ y) := by
        rw [star_mulVec, ← dotProduct_mulVec, (isHermitian_inv_spikedColoring_one hθ hv).eq,
          mulVec_mulVec]
    _ = star y ⬝ᵥ (spikedCovariance 1 (-θ / (1 + θ)) v *ᵥ y) := by
        rw [inv_spikedColoring_one_mul_self hθ hv]
    _ = ((∑ i, ‖y i‖ ^ 2 - (θ / (1 + θ)) * ‖star v ⬝ᵥ y‖ ^ 2 : ℝ) : 𝕜) := by
        rw [spikedCovariance_mulVec, RCLike.ofReal_one, one_smul, dotProduct_add, dotProduct_smul,
          star_dotProduct_self_eq_sum_norm_sq, smul_eq_mul, mul_assoc, hnorm_ip]
        push_cast; ring

/-- Every vector `u` satisfying `spikedSampleMatrix 1 θ v S *ᵥ u = (lam : 𝕜) • u` at a parameter
`lam : ℝ` outside the spectrum of `S` lies in the span of
`((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v`, with explicit scalar coefficient
`-(lam * θ / √(1 + θ)) * (star v ⬝ᵥ u)`. -/
theorem eq_smul_of_spikedSampleMatrix_mulVec_eq {S : Matrix p p 𝕜} {θ : ℝ} {v u : p → 𝕜}
    {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hS : IsUnit (S - (lam : 𝕜) • 1))
    (hu : spikedSampleMatrix 1 θ v S *ᵥ u = (lam : 𝕜) • u) :
    u = (-((lam * θ / Real.sqrt (1 + θ) : ℝ) : 𝕜) * (star v ⬝ᵥ u)) •
      (((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v) := by
  set L : Matrix p p 𝕜 := spikedColoring 1 θ v
  set R : Matrix p p 𝕜 := (S - (lam : 𝕜) • 1)⁻¹
  have hLinvL : L⁻¹ * L = 1 :=
    nonsing_inv_mul L ((isUnit_iff_isUnit_det L).mp (isUnit_spikedColoring_one hθ hv))
  have hRS : R * (S - (lam : 𝕜) • 1) = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS)
  have hSLu : S *ᵥ (L *ᵥ u) = (lam : 𝕜) • (L⁻¹ *ᵥ u) := by
    have hmul := congrArg (L⁻¹ *ᵥ ·) hu
    rw [spikedSampleMatrix_def] at hmul; dsimp only [L] at hmul
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLinvL, Matrix.one_mul,
      ← mulVec_mulVec, mulVec_smul] at hmul
    exact hmul
  have hshift : (S - (lam : 𝕜) • 1) *ᵥ (L *ᵥ u) =
      (-((lam * θ / Real.sqrt (1 + θ) : ℝ) : 𝕜) * (star v ⬝ᵥ u)) • v := by
    calc
      (S - (lam : 𝕜) • 1) *ᵥ (L *ᵥ u)
        = S *ᵥ (L *ᵥ u) - (lam : 𝕜) • (L *ᵥ u) := by rw [sub_mulVec, smul_mulVec, one_mulVec]
      _ = (lam : 𝕜) • ((L⁻¹ - L) *ᵥ u) := by rw [hSLu, sub_mulVec, smul_sub]
      _ = (-((lam * θ / Real.sqrt (1 + θ) : ℝ) : 𝕜) * (star v ⬝ᵥ u)) • v := by
          rw [inv_spikedColoring_one_sub_mulVec hθ hv u, smul_smul]; congr 1; push_cast; ring
  have hres := congrArg ((L⁻¹ * R) *ᵥ ·) hshift
  rw [mulVec_smul] at hres
  calc
    u = (L⁻¹ * R) *ᵥ ((S - (lam : 𝕜) • 1) *ᵥ (L *ᵥ u)) := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc L⁻¹ R, hRS, Matrix.mul_one, hLinvL,
        one_mulVec]
    _ = (-((lam * θ / Real.sqrt (1 + θ) : ℝ) : 𝕜) * (star v ⬝ᵥ u)) • ((L⁻¹ * R) *ᵥ v) := hres

/-- Any nonzero eigenvector `u` of `Matrix.spikedSampleMatrix 1 θ v S` at `lam : ℝ` outside the
spectrum of `S` has nonzero inner product `star v ⬝ᵥ u ≠ 0` with the spike direction `v`. -/
theorem star_dotProduct_ne_zero_of_spikedSampleMatrix_mulVec_eq {S : Matrix p p 𝕜} {θ : ℝ}
    {v u : p → 𝕜} {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hS : IsUnit (S - (lam : 𝕜) • 1))
    (hu : spikedSampleMatrix 1 θ v S *ᵥ u = (lam : 𝕜) • u) (hu_ne : u ≠ 0) :
    star v ⬝ᵥ u ≠ 0 := by
  intro h0; apply hu_ne
  rw [eq_smul_of_spikedSampleMatrix_mulVec_eq hθ hv hS hu, h0, mul_zero, zero_smul]

/-- Any nonzero eigenvector `u` of `Matrix.spikedSampleMatrix 1 θ v S` at `lam : ℝ` outside the
spectrum of `S` forces `Matrix.spikedSecularFun S θ v (lam : 𝕜) = 0`. -/
theorem spikedSecularFun_eq_zero_of_spikedSampleMatrix_mulVec_eq {S : Matrix p p 𝕜} {θ : ℝ}
    {v u : p → 𝕜} {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hS : IsUnit (S - (lam : 𝕜) • 1))
    (hu : spikedSampleMatrix 1 θ v S *ᵥ u = (lam : 𝕜) • u) (hu_ne : u ≠ 0) :
    spikedSecularFun S θ v (lam : 𝕜) = 0 := by
  rw [← mem_spectrum_spikedSampleMatrix_one_iff hθ hv hS]
  by_contra hnot
  have hU : IsUnit (spikedSampleMatrix 1 θ v S - (lam : 𝕜) • 1) :=
    (notMem_spectrum_iff_isUnit_sub_smul_one _ _).mp hnot
  have hzero : (spikedSampleMatrix 1 θ v S - (lam : 𝕜) • 1) *ᵥ u = 0 := by
    rw [sub_mulVec, hu, smul_mulVec, one_mulVec, sub_self]
  apply hu_ne
  calc
    u = ((spikedSampleMatrix 1 θ v S - (lam : 𝕜) • 1)⁻¹ *
          (spikedSampleMatrix 1 θ v S - (lam : 𝕜) • 1)) *ᵥ u := by
      rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hU), one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hzero, mulVec_zero]

/-- Whenever `0 < 1 + θ`, `∑ i, ‖v i‖ ^ 2 = 1`, and `S - (lam : 𝕜) • 1` is invertible, the
candidate outlier eigenvector `((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v` is
nonzero. -/
theorem inv_spikedColoring_one_mul_inv_sub_smul_one_mulVec_ne_zero {S : Matrix p p 𝕜} {θ : ℝ}
    {v : p → 𝕜} {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hS : IsUnit (S - (lam : 𝕜) • 1)) :
    ((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v ≠ 0 := by
  set L : Matrix p p 𝕜 := spikedColoring 1 θ v
  set R : Matrix p p 𝕜 := (S - (lam : 𝕜) • 1)⁻¹
  have hLLinv : L * L⁻¹ = 1 :=
    mul_nonsing_inv L ((isUnit_iff_isUnit_det L).mp (isUnit_spikedColoring_one hθ hv))
  have hSR : (S - (lam : 𝕜) • 1) * R = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS)
  intro hw
  have hv0 : v = 0 := by
    calc
      v = ((S - (lam : 𝕜) • 1) * (L * (L⁻¹ * R))) *ᵥ v := by
        rw [← Matrix.mul_assoc L, hLLinv, Matrix.one_mul, hSR, one_mulVec]
      _ = (S - (lam : 𝕜) • 1) *ᵥ (L *ᵥ ((L⁻¹ * R) *ᵥ v)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = 0 := by rw [hw, mulVec_zero, mulVec_zero]
  rw [hv0] at hv; simp at hv

/-- Conversely, whenever `Matrix.spikedSecularFun S θ v (lam : 𝕜) = 0` at `lam : ℝ` with
`IsUnit (S - (lam : 𝕜) • 1)`, `w := ((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v`
satisfies the eigenvalue equation `spikedSampleMatrix 1 θ v S *ᵥ w = (lam : 𝕜) • w`. -/
theorem spikedSampleMatrix_mulVec_inv_spikedColoring_one_mul_inv {S : Matrix p p 𝕜} {θ : ℝ}
    {v : p → 𝕜} {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hS : IsUnit (S - (lam : 𝕜) • 1)) (hsec : spikedSecularFun S θ v (lam : 𝕜) = 0) :
    spikedSampleMatrix 1 θ v S *ᵥ
        (((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v) =
      (lam : 𝕜) • (((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v) := by
  set L : Matrix p p 𝕜 := spikedColoring 1 θ v
  set R : Matrix p p 𝕜 := (S - (lam : 𝕜) • 1)⁻¹
  set w : p → 𝕜 := (L⁻¹ * R) *ᵥ v
  have hθ_ne : θ ≠ 0 := by rintro rfl; simp at hsec
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    have h1θK : ((1 + θ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hθ.ne'
    rw [RCLike.ofReal_add, RCLike.ofReal_one] at h1θK
    rw [RCLike.ofReal_zero, spikedSecularFun_at_zero] at hsec
    exact h1θK hsec
  have hlamK_ne : (lam : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hlam_ne
  have hLLinv : L * L⁻¹ = 1 :=
    mul_nonsing_inv L ((isUnit_iff_isUnit_det L).mp (isUnit_spikedColoring_one hθ hv))
  have hSR : (S - (lam : 𝕜) • 1) * R = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS)
  have hRv : star v ⬝ᵥ (R *ᵥ v) = -(1 + (θ : 𝕜)) / ((θ : 𝕜) * (lam : 𝕜)) :=
    (spikedSecularFun_eq_zero_iff_dotProduct_eq S hθ_ne hlamK_ne v).mp hsec
  have hLinvv : L⁻¹ *ᵥ v = (((Real.sqrt (1 + θ))⁻¹ : ℝ) : 𝕜) • v := by
    rw [inv_spikedColoring zero_lt_one hθ hv, spikedCovariance_mulVec_self, hv, mul_one,
      Real.sqrt_one, inv_one, add_sub_cancel]
  have hvw : star v ⬝ᵥ w = -((Real.sqrt (1 + θ) / (θ * lam) : ℝ) : 𝕜) := by
    have hsq : Real.sqrt (1 + θ) ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
    have hmul : Real.sqrt (1 + θ) * Real.sqrt (1 + θ) = 1 + θ := Real.mul_self_sqrt hθ.le
    have hw_eq : w = L⁻¹ *ᵥ (R *ᵥ v) := (mulVec_mulVec v L⁻¹ R).symm
    rw [hw_eq, ← (isHermitian_inv_spikedColoring_one hθ hv).eq, dotProduct_mulVec,
      ← star_mulVec, hLinvv, star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_dotProduct,
      smul_eq_mul, hRv]
    have hreal : (Real.sqrt (1 + θ))⁻¹ * (-(1 + θ) / (θ * lam)) =
        -(Real.sqrt (1 + θ) / (θ * lam)) := by
      field_simp [hsq, hθ_ne, hlam_ne]; linarith
    rw [← RCLike.ofReal_neg, ← hreal]; push_cast; ring
  have hLw : L *ᵥ w = R *ᵥ v := by
    dsimp only [w]; rw [mulVec_mulVec, ← Matrix.mul_assoc, hLLinv, Matrix.one_mul]
  have hdiff : (lam : 𝕜) • ((L⁻¹ - L) *ᵥ w) = v := by
    have hsq : Real.sqrt (1 + θ) ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
    rw [inv_spikedColoring_one_sub_mulVec hθ hv w, hvw, smul_smul]
    suffices h1 : (lam : 𝕜) * (-((θ / Real.sqrt (1 + θ) : ℝ) : 𝕜) *
        -((Real.sqrt (1 + θ) / (θ * lam) : ℝ) : 𝕜)) = 1 by rw [h1, one_smul]
    have hreal : lam * (-(θ / Real.sqrt (1 + θ)) * -(Real.sqrt (1 + θ) / (θ * lam))) = 1 := by
      field_simp [hsq, hθ_ne, hlam_ne]
    exact_mod_cast hreal
  have hSLw : S *ᵥ (L *ᵥ w) = (lam : 𝕜) • (L⁻¹ *ᵥ w) := by
    have h1 : (S - (lam : 𝕜) • 1) *ᵥ (L *ᵥ w) = (lam : 𝕜) • ((L⁻¹ - L) *ᵥ w) := by
      rw [hLw, mulVec_mulVec, hSR, one_mulVec, hdiff]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_mulVec, smul_sub, sub_left_inj] at h1
    exact h1
  rw [spikedSampleMatrix_def]
  change (L * S * L) *ᵥ w = (lam : 𝕜) • w
  rw [← mulVec_mulVec, ← mulVec_mulVec, hSLw, mulVec_smul, mulVec_mulVec, hLLinv, one_mulVec]

/-- Bundled converse of deterministic eigenvector characterization: when
`spikedSecularFun S θ v (lam : 𝕜) = 0`, `((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v`
is a nonzero eigenvector of `spikedSampleMatrix 1 θ v S` with eigenvalue `lam`. -/
theorem ne_zero_and_spikedSampleMatrix_mulVec_of_spikedSecularFun_eq_zero {S : Matrix p p 𝕜}
    {θ : ℝ} {v : p → 𝕜} {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hS : IsUnit (S - (lam : 𝕜) • 1)) (hsec : spikedSecularFun S θ v (lam : 𝕜) = 0) :
    ((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v ≠ 0 ∧
      spikedSampleMatrix 1 θ v S *ᵥ
          (((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v) =
        (lam : 𝕜) • (((spikedColoring 1 θ v)⁻¹ * (S - (lam : 𝕜) • 1)⁻¹) *ᵥ v) :=
  ⟨inv_spikedColoring_one_mul_inv_sub_smul_one_mulVec_ne_zero hθ hv hS,
    spikedSampleMatrix_mulVec_inv_spikedColoring_one_mul_inv hθ hv hS hsec⟩

private lemma mul_norm_star_dotProduct_sq_eq {S : Matrix p p 𝕜} {θ : ℝ} {v u : p → 𝕜} {lam : ℝ}
    (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hS : IsUnit (S - (lam : 𝕜) • 1))
    (hu_norm : ∑ i, ‖u i‖ ^ 2 = 1)
    (hu : spikedSampleMatrix 1 θ v S *ᵥ u = (lam : 𝕜) • u) :
    θ * (θ * lam ^ 2 * (∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2) - (1 + θ)) *
        ‖star v ⬝ᵥ u‖ ^ 2 =
      1 + θ := by
  set y : p → 𝕜 := (S - (lam : 𝕜) • 1)⁻¹ *ᵥ v
  set w : p → 𝕜 := (spikedColoring 1 θ v)⁻¹ *ᵥ y
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hu_norm
  have hcol := eq_smul_of_spikedSampleMatrix_mulVec_eq hθ hv hS hu
  have hθ_ne : θ ≠ 0 := by rintro rfl; apply hu_ne; simpa using hcol
  have hlam_ne : lam ≠ 0 := by rintro rfl; apply hu_ne; simpa using hcol
  have hsec : spikedSecularFun S θ v (lam : 𝕜) = 0 :=
    spikedSecularFun_eq_zero_of_spikedSampleMatrix_mulVec_eq hθ hv hS hu hu_ne
  have hvy_eq : star v ⬝ᵥ y = -(((1 + θ) / (θ * lam) : ℝ) : 𝕜) := by
    rw [(spikedSecularFun_eq_zero_iff_dotProduct_eq S hθ_ne
      (RCLike.ofReal_ne_zero.mpr hlam_ne) v).mp hsec]
    push_cast; ring
  have hvy_norm : ‖star v ⬝ᵥ y‖ ^ 2 = ((1 + θ) / (θ * lam)) ^ 2 := by
    rw [hvy_eq, norm_neg, RCLike.norm_ofReal, sq_abs]
  have hw_norm : ∑ i, ‖w i‖ ^ 2 =
      (θ * lam ^ 2 * (∑ i, ‖y i‖ ^ 2) - (1 + θ)) / (θ * lam ^ 2) := by
    dsimp only [w]
    rw [sum_norm_inv_spikedColoring_one_mulVec_sq hθ hv y, hvy_norm]
    have h1θ : 1 + θ ≠ 0 := hθ.ne'
    field_simp [h1θ, hθ_ne, hlam_ne]
  set c : 𝕜 := -((lam * θ / Real.sqrt (1 + θ) : ℝ) : 𝕜) * (star v ⬝ᵥ u)
  have hu_cw : u = c • w := by rw [hcol]; dsimp only [c, w, y]; rw [← mulVec_mulVec]
  have hc_norm : ‖c‖ ^ 2 = (lam ^ 2 * θ ^ 2 / (1 + θ)) * ‖star v ⬝ᵥ u‖ ^ 2 := by
    dsimp only [c]
    rw [norm_mul, norm_neg, RCLike.norm_ofReal, mul_pow, sq_abs, div_pow, mul_pow,
      Real.sq_sqrt hθ.le]
  have h1 : 1 = ‖c‖ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
    calc
      1 = ∑ i, ‖u i‖ ^ 2 := hu_norm.symm
      _ = ∑ i, ‖(c • w) i‖ ^ 2 := by rw [hu_cw]
      _ = ‖c‖ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
          simp_rw [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [hc_norm, hw_norm] at h1
  have h1θ : 1 + θ ≠ 0 := hθ.ne'
  field_simp [h1θ, hθ_ne, hlam_ne] at h1; linarith

/-- Strict positivity of the alignment denominator
`θ * (θ * lam ^ 2 * ∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2 - (1 + θ))` for every unit
eigenvector `u` of `Matrix.spikedSampleMatrix 1 θ v S` at `lam : ℝ` outside the spectrum of `S`. -/
theorem mul_sub_pos_of_spikedSampleMatrix_mulVec_eq {S : Matrix p p 𝕜} {θ : ℝ} {v u : p → 𝕜}
    {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hS : IsUnit (S - (lam : 𝕜) • 1)) (hu_norm : ∑ i, ‖u i‖ ^ 2 = 1)
    (hu : spikedSampleMatrix 1 θ v S *ᵥ u = (lam : 𝕜) • u) :
    0 < θ * (θ * lam ^ 2 * (∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2) - (1 + θ)) := by
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hu_norm
  have hvu_pos : 0 < ‖star v ⬝ᵥ u‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr
      (star_dotProduct_ne_zero_of_spikedSampleMatrix_mulVec_eq hθ hv hS hu hu_ne)) 2
  have hprod := mul_norm_star_dotProduct_sq_eq hθ hv hS hu_norm hu
  exact pos_of_mul_pos_left (hprod.symm ▸ hθ) hvu_pos.le

/-- Exact deterministic cosine-squared alignment formula: for any unit eigenvector `u` of
`Matrix.spikedSampleMatrix 1 θ v S` at `lam : ℝ` with `IsUnit (S - (lam : 𝕜) • 1)`,
`‖star v ⬝ᵥ u‖ ^ 2 = (1 + θ) / (θ * (θ * lam ^ 2 * ‖R_S(lam) v‖₂² - (1 + θ)))`. -/
theorem norm_star_dotProduct_sq_of_spikedSampleMatrix_mulVec_eq {S : Matrix p p 𝕜} {θ : ℝ}
    {v u : p → 𝕜} {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hS : IsUnit (S - (lam : 𝕜) • 1)) (hu_norm : ∑ i, ‖u i‖ ^ 2 = 1)
    (hu : spikedSampleMatrix 1 θ v S *ᵥ u = (lam : 𝕜) • u) :
    ‖star v ⬝ᵥ u‖ ^ 2 =
      (1 + θ) / (θ * (θ * lam ^ 2 * (∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2) - (1 + θ))) := by
  have hden_pos := mul_sub_pos_of_spikedSampleMatrix_mulVec_eq hθ hv hS hu_norm hu
  rw [eq_div_iff hden_pos.ne', mul_comm]
  exact mul_norm_star_dotProduct_sq_eq hθ hv hS hu_norm hu

/-- For Hermitian `S` and real `lam`, the squared Euclidean norm of `(S - (lam : 𝕜) • 1)⁻¹ *ᵥ v`
equals the quadratic form `star v ⬝ᵥ (((S - (lam : 𝕜) • 1)⁻¹ ^ 2) *ᵥ v)`. -/
theorem IsHermitian.star_dotProduct_sq_inv_sub_smul_one_mulVec {S : Matrix p p 𝕜}
    (hS : S.IsHermitian) (v : p → 𝕜) (lam : ℝ) :
    star v ⬝ᵥ (((S - (lam : 𝕜) • 1)⁻¹ ^ 2) *ᵥ v) =
      ((∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2 : ℝ) : 𝕜) := by
  have hR_herm : ((S - (lam : 𝕜) • 1)⁻¹)ᴴ = (S - (lam : 𝕜) • 1)⁻¹ := by
    rw [hS.conjTranspose_inv_sub_smul_one, RCLike.conj_ofReal]
  rw [← star_dotProduct_self_eq_sum_norm_sq, star_mulVec, ← dotProduct_mulVec, hR_herm,
    mulVec_mulVec, ← sq]

end EigenvectorAlignment

/-! ### Real-parameter resolvent quadratic form derivative -/

section ResolventDerivative

variable {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]

private lemma star_dotProduct_inv_sub_smul_one_mulVec_eq_sum {S : Matrix p p 𝕜}
    (hS : S.IsHermitian) (v : p → 𝕜) {z : ℝ} (hz : (z : 𝕜) ∉ spectrum 𝕜 S) :
    star v ⬝ᵥ ((S - (z : 𝕜) • 1)⁻¹ *ᵥ v) =
      ((∑ k, ‖((hS.eigenvectorUnitary : Matrix p p 𝕜)ᴴ *ᵥ v) k‖ ^ 2 *
        (hS.eigenvalues k - z)⁻¹ : ℝ) : 𝕜) := by
  let U : Matrix p p 𝕜 := hS.eigenvectorUnitary
  let c : p → 𝕜 := Uᴴ *ᵥ v
  have hstarc : star c = star v ᵥ* U := by
    dsimp only [c]; rw [star_mulVec, conjTranspose_conjTranspose]
  rw [hS.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hz, conjStarAlgAut_apply]
  change star v ⬝ᵥ ((U * diagonal (fun k ↦ ((hS.eigenvalues k : 𝕜) - (z : 𝕜))⁻¹) * Uᴴ) *ᵥ v) = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← hstarc, dotProduct,
    RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulVec_diagonal]
  change star (c k) * (((hS.eigenvalues k : 𝕜) - (z : 𝕜))⁻¹ * c k) = _
  have hinv : ((hS.eigenvalues k : 𝕜) - (z : 𝕜))⁻¹ =
      (((hS.eigenvalues k - z)⁻¹ : ℝ) : 𝕜) := by
    rw [← RCLike.ofReal_sub, ← RCLike.ofReal_inv]
  rw [hinv, ← mul_assoc, mul_right_comm (star (c k)), RCLike.star_def, RCLike.conj_mul]
  push_cast; ring

private lemma sum_norm_inv_sub_smul_one_mulVec_sq_eq_sum {S : Matrix p p 𝕜}
    (hS : S.IsHermitian) (v : p → 𝕜) {lam : ℝ} (hlam : (lam : 𝕜) ∉ spectrum 𝕜 S) :
    ∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2 =
      ∑ k, ‖((hS.eigenvectorUnitary : Matrix p p 𝕜)ᴴ *ᵥ v) k‖ ^ 2 *
        ((hS.eigenvalues k - lam)⁻¹) ^ 2 := by
  let U : Matrix p p 𝕜 := hS.eigenvectorUnitary
  let c : p → 𝕜 := Uᴴ *ᵥ v
  let d : p → 𝕜 := diagonal (fun k ↦ ((hS.eigenvalues k : 𝕜) - (lam : 𝕜))⁻¹) *ᵥ c
  have hUd : (S - (lam : 𝕜) • 1)⁻¹ *ᵥ v = U *ᵥ d := by
    rw [hS.inv_sub_smul_one_eq_conjStarAlgAut_diagonal hlam, conjStarAlgAut_apply]
    change (U * diagonal (fun k ↦ ((hS.eigenvalues k : 𝕜) - (lam : 𝕜))⁻¹) * Uᴴ) *ᵥ v = U *ᵥ d
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hUU : Uᴴ * U = 1 := star_mul_self_of_mem hS.eigenvectorUnitary.property
  have hisom : ∑ i, ‖(U *ᵥ d) i‖ ^ 2 = ∑ k, ‖d k‖ ^ 2 := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [← star_dotProduct_self_eq_sum_norm_sq, ← star_dotProduct_self_eq_sum_norm_sq,
      star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hUU, one_mulVec]
  rw [hUd, hisom]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [d]
  rw [mulVec_diagonal, norm_mul, mul_pow, ← RCLike.ofReal_sub, ← RCLike.ofReal_inv,
    RCLike.norm_ofReal, sq_abs, mul_comm]

private lemma eventually_ofReal_notMem_spectrum {S : Matrix p p 𝕜} (hS : S.IsHermitian)
    {lam : ℝ} (hlam : (lam : 𝕜) ∉ spectrum 𝕜 S) :
    ∀ᶠ z : ℝ in 𝓝 lam, (z : 𝕜) ∉ spectrum 𝕜 S := by
  have hne (k : p) : hS.eigenvalues k ≠ lam := by
    rintro rfl
    exact hlam (hS.spectrum_eq_image_range ▸ Set.mem_image_of_mem _ (Set.mem_range_self k))
  have hall : ∀ᶠ z : ℝ in 𝓝 lam, ∀ k : p, z ≠ hS.eigenvalues k :=
    Filter.eventually_all.mpr fun k ↦ eventually_ne_nhds (hne k).symm
  refine hall.mono fun z hz hmem ↦ ?_
  rw [hS.spectrum_eq_image_range] at hmem
  rcases hmem with ⟨_, ⟨k, rfl⟩, hk⟩
  exact hz k (RCLike.ofReal_injective hk).symm

private lemma hasDerivAt_eigenbasis_resolvent_sum {S : Matrix p p 𝕜} (hS : S.IsHermitian)
    (v : p → 𝕜) {lam : ℝ} (hlam : (lam : 𝕜) ∉ spectrum 𝕜 S) :
    HasDerivAt
      (fun z : ℝ ↦ ∑ k, ‖((hS.eigenvectorUnitary : Matrix p p 𝕜)ᴴ *ᵥ v) k‖ ^ 2 *
        (hS.eigenvalues k - z)⁻¹)
      (∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2) lam := by
  have hne (k : p) : hS.eigenvalues k ≠ lam := by
    rintro rfl
    exact hlam (hS.spectrum_eq_image_range ▸ Set.mem_image_of_mem _ (Set.mem_range_self k))
  rw [sum_norm_inv_sub_smul_one_mulVec_sq_eq_sum hS v hlam]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hsub : HasDerivAt (fun z : ℝ ↦ hS.eigenvalues k - z) (0 - 1) lam :=
    (hasDerivAt_const lam (hS.eigenvalues k)).sub (hasDerivAt_id' lam)
  rw [zero_sub] at hsub
  have hinv := hsub.inv (sub_ne_zero.mpr (hne k))
  have heq : -(-1 : ℝ) / (hS.eigenvalues k - lam) ^ 2 = ((hS.eigenvalues k - lam)⁻¹) ^ 2 := by
    rw [inv_pow]; ring
  rw [heq] at hinv
  exact hinv.const_mul _

/-- Off the spectrum of a Hermitian matrix `S`, the `𝕜`-valued resolvent quadratic form
`z ↦ star v ⬝ᵥ ((S - (z : 𝕜) • 1)⁻¹ *ᵥ v)` on `ℝ` has derivative
`∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2` at `lam`. -/
theorem IsHermitian.hasDerivAt_star_dotProduct_inv_sub_smul_one_mulVec {S : Matrix p p 𝕜}
    (hS : S.IsHermitian) (v : p → 𝕜) {lam : ℝ} (hU : IsUnit (S - (lam : 𝕜) • 1)) :
    HasDerivAt (fun z : ℝ ↦ star v ⬝ᵥ ((S - (z : 𝕜) • 1)⁻¹ *ᵥ v))
      (((∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2 : ℝ) : 𝕜)) lam := by
  have hlam : (lam : 𝕜) ∉ spectrum 𝕜 S :=
    (notMem_spectrum_iff_isUnit_sub_smul_one S (lam : 𝕜)).mpr hU
  have hK := (RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt lam
    (hasDerivAt_eigenbasis_resolvent_sum hS v hlam)
  refine hK.congr_of_eventuallyEq ?_
  exact (eventually_ofReal_notMem_spectrum hS hlam).mono fun z hz ↦
    star_dotProduct_inv_sub_smul_one_mulVec_eq_sum hS v hz

/-- Real-parameter resolvent quadratic form derivative (`IsUnit` form): for Hermitian `S` and
`lam : ℝ` with `IsUnit (S - (lam : 𝕜) • 1)`, the map
`z ↦ RCLike.re (star v ⬝ᵥ ((S - (z : 𝕜) • 1)⁻¹ *ᵥ v))` has derivative
`∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2` at `lam`. -/
theorem IsHermitian.hasDerivAt_re_star_dotProduct_inv_sub_smul_one_mulVec {S : Matrix p p 𝕜}
    (hS : S.IsHermitian) (v : p → 𝕜) {lam : ℝ} (hU : IsUnit (S - (lam : 𝕜) • 1)) :
    HasDerivAt (fun z : ℝ ↦ RCLike.re (star v ⬝ᵥ ((S - (z : 𝕜) • 1)⁻¹ *ᵥ v)))
      (∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2) lam := by
  have hlam : (lam : 𝕜) ∉ spectrum 𝕜 S :=
    (notMem_spectrum_iff_isUnit_sub_smul_one S (lam : 𝕜)).mpr hU
  refine (hasDerivAt_eigenbasis_resolvent_sum hS v hlam).congr_of_eventuallyEq ?_
  refine (eventually_ofReal_notMem_spectrum hS hlam).mono fun z hz ↦ ?_
  dsimp only
  rw [star_dotProduct_inv_sub_smul_one_mulVec_eq_sum hS v hz, RCLike.ofReal_re]

/-- Real-parameter resolvent quadratic form derivative (`(lam : 𝕜) ∉ spectrum 𝕜 S` form). -/
theorem IsHermitian.hasDerivAt_re_star_dotProduct_inv_sub_smul_one_mulVec_of_notMem
    {S : Matrix p p 𝕜} (hS : S.IsHermitian) (v : p → 𝕜) {lam : ℝ}
    (hlam : (lam : 𝕜) ∉ spectrum 𝕜 S) :
    HasDerivAt (fun z : ℝ ↦ RCLike.re (star v ⬝ᵥ ((S - (z : 𝕜) • 1)⁻¹ *ᵥ v)))
      (∑ i, ‖((S - (lam : 𝕜) • 1)⁻¹ *ᵥ v) i‖ ^ 2) lam :=
  hS.hasDerivAt_re_star_dotProduct_inv_sub_smul_one_mulVec v
    ((notMem_spectrum_iff_isUnit_sub_smul_one S (lam : 𝕜)).mp hlam)

/-- Resolvent-derivative formulation of eigenvector alignment for Hermitian `S`: every unit
eigenvector `u` of `Matrix.spikedSampleMatrix 1 θ v S` at `lam : ℝ` outside the spectrum of `S`
satisfies `‖star v ⬝ᵥ u‖ ^ 2 = (1 + θ) / (θ * (θ * lam ^ 2 * g'_S(lam) - (1 + θ)))`, where
`g_S(z) = RCLike.re (star v ⬝ᵥ ((S - (z : 𝕜) • 1)⁻¹ *ᵥ v))`. -/
theorem IsHermitian.norm_star_dotProduct_sq_eq_div_deriv {S : Matrix p p 𝕜} (hS : S.IsHermitian)
    {θ : ℝ} {v u : p → 𝕜} {lam : ℝ} (hθ : 0 < 1 + θ) (hv : ∑ i, ‖v i‖ ^ 2 = 1)
    (hU : IsUnit (S - (lam : 𝕜) • 1)) (hu_norm : ∑ i, ‖u i‖ ^ 2 = 1)
    (hu : spikedSampleMatrix 1 θ v S *ᵥ u = (lam : 𝕜) • u) :
    ‖star v ⬝ᵥ u‖ ^ 2 =
      (1 + θ) /
        (θ * (θ * lam ^ 2 *
          deriv (fun z : ℝ ↦ RCLike.re (star v ⬝ᵥ ((S - (z : 𝕜) • 1)⁻¹ *ᵥ v))) lam -
            (1 + θ))) := by
  rw [(hS.hasDerivAt_re_star_dotProduct_inv_sub_smul_one_mulVec v hU).deriv]
  exact norm_star_dotProduct_sq_of_spikedSampleMatrix_mulVec_eq hθ hv hU hu_norm hu

end ResolventDerivative

/-! ### Non-vacuity and non-tautology witnesses on `Fin 2` -/

section FinTwoWitnesses

private lemma one_sub_two_smul_fin_two_eq :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 : ℝ) • 1 = -1 := by
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
    smul_eq_mul]; split_ifs <;> norm_num

private lemma isUnit_one_sub_two_smul_fin_two :
    IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 : ℝ) • 1) := by
  rw [one_sub_two_smul_fin_two_eq]; exact isUnit_one.neg

private lemma inv_one_sub_two_smul_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 : ℝ) • 1)⁻¹ = -1 := by
  refine inv_eq_right_inv ?_
  rw [one_sub_two_smul_fin_two_eq, neg_mul_neg, Matrix.mul_one]

private lemma one_sub_three_smul_fin_two_eq :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - (3 : ℝ) • 1 = (-2 : ℝ) • 1 := by
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

private lemma isUnit_one_sub_three_smul_fin_two :
    IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (3 : ℝ) • 1) := by
  refine (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [one_sub_three_smul_fin_two_eq, det_smul, det_one, Fintype.card_fin]; norm_num

private lemma inv_one_sub_three_smul_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (3 : ℝ) • 1)⁻¹ = (-2⁻¹ : ℝ) • 1 := by
  refine inv_eq_right_inv ?_
  rw [one_sub_three_smul_fin_two_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

/-- Positive `Fin 2` secular root witness: for `S = 1`, `v = Pi.single 0 1`, and `θ = 1`, the
outlier eigenvalue `lam = 2` satisfies `spikedSecularFun 1 1 (Pi.single 0 1) 2 = 0`. -/
theorem spikedSecularFun_fin_two_two_eq_zero :
    spikedSecularFun (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Pi.single 0 1) (2 : ℝ) = 0 := by
  rw [spikedSecularFun_def, inv_one_sub_two_smul_fin_two]
  simp [Fin.sum_univ_two, dotProduct]; norm_num

/-- Positive `Fin 2` spectral witness: `2 ∈ spectrum ℝ (spikedSampleMatrix 1 1 v 1)`. -/
theorem mem_spectrum_spikedSampleMatrix_fin_two_two :
    (2 : ℝ) ∈ spectrum ℝ
      (spikedSampleMatrix 1 1 (Pi.single 0 (1 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hv : ∑ i : Fin 2, ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) i‖ ^ 2 = 1 := by
    simp [Fin.sum_univ_two]
  rw [mem_spectrum_spikedSampleMatrix_one_iff (by norm_num) hv isUnit_one_sub_two_smul_fin_two]
  exact spikedSecularFun_fin_two_two_eq_zero

/-- Negative `Fin 2` secular non-root witness: for `S = 1`, `v = Pi.single 0 1`, and `θ = 1`, at
`lam = 3` (`IsUnit (1 - 3 • 1)`), `spikedSecularFun 1 1 (Pi.single 0 1) 3 ≠ 0`. -/
theorem spikedSecularFun_fin_two_three_ne_zero :
    spikedSecularFun (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (Pi.single 0 1) (3 : ℝ) ≠ 0 := by
  rw [spikedSecularFun_def, inv_one_sub_three_smul_fin_two]
  simp [Fin.sum_univ_two, dotProduct]; norm_num

/-- Negative `Fin 2` spectral witness: `3 ∉ spectrum ℝ (spikedSampleMatrix 1 1 v 1)`. -/
theorem notMem_spectrum_spikedSampleMatrix_fin_two_three :
    (3 : ℝ) ∉ spectrum ℝ
      (spikedSampleMatrix 1 1 (Pi.single 0 (1 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hv : ∑ i : Fin 2, ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) i‖ ^ 2 = 1 := by
    simp [Fin.sum_univ_two]
  rw [mem_spectrum_spikedSampleMatrix_one_iff (by norm_num) hv isUnit_one_sub_three_smul_fin_two]
  exact spikedSecularFun_fin_two_three_ne_zero

/-- Active existential witness on `Fin 2` simultaneously satisfying all hypotheses of the secular
master equation and deterministic eigenvector alignment at `S = 1`, `v = Pi.single 0 1`, `θ = 1`,
and `lam = 2`. -/
theorem exists_spikedSecularFun_eq_zero_fin_two :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (v u : Fin 2 → ℝ) (θ lam : ℝ),
      S.IsHermitian ∧ 0 < 1 + θ ∧ θ ≠ 0 ∧ lam ≠ 0 ∧
      (∑ i, ‖v i‖ ^ 2 = 1) ∧ (∑ i, ‖u i‖ ^ 2 = 1) ∧
      IsUnit (S - lam • 1) ∧
      spikedSampleMatrix 1 θ v S *ᵥ u = lam • u ∧
      spikedSecularFun S θ v lam = 0 := by
  let v : Fin 2 → ℝ := Pi.single 0 1
  have hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by simp [v, Fin.sum_univ_two]
  refine ⟨1, v, v, 1, 2, isHermitian_one, by norm_num, one_ne_zero, two_ne_zero, hv, hv,
    isUnit_one_sub_two_smul_fin_two, ?_, spikedSecularFun_fin_two_two_eq_zero⟩
  rw [spikedSampleMatrix_one zero_le_one (by norm_num) hv, spikedCovariance_mulVec_self, hv]
  norm_num

/-- Active existential non-tautology witness on `Fin 2` where `S - lam • 1` is invertible and
`spikedSecularFun S θ v lam ≠ 0`. -/
theorem exists_isUnit_and_spikedSecularFun_ne_zero_fin_two :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (θ lam : ℝ),
      0 < 1 + θ ∧ (∑ i, ‖v i‖ ^ 2 = 1) ∧ IsUnit (S - lam • 1) ∧
      spikedSecularFun S θ v lam ≠ 0 := by
  refine ⟨1, Pi.single 0 1, 1, 3, by norm_num, by simp [Fin.sum_univ_two],
    isUnit_one_sub_three_smul_fin_two, spikedSecularFun_fin_two_three_ne_zero⟩

end FinTwoWitnesses

end Matrix
