module
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Data.Fintype.Perm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Weighted Tensor Norms, Symmetrization, and Higher-Order Secant Updates

Reusable finite-dimensional multilinear tensor theory for higher-order secant and quasi-Newton
optimization methods on `EuclideanSpace ℝ ι`:

1. **Weighted tensors and weighted operator-norm comparisons**: pullback `weightedTensor T W` of a
   `p`-multilinear form `T` along a matrix `W`, algebraic and composition laws, the induced
   weighted operator norm `weightedOpNorm T W`, and two-sided spectral/condition-number
   comparisons against `‖T‖` when `W.PosDef`.
2. **Symmetrization**: permutation action `permAct`, the symmetry predicate `IsSymmetricTensor`,
   explicit averaging `symmetrizeTensor`, operator-norm nonexpansiveness
   (`‖symmetrizeTensor T‖ ≤ ‖T‖`), and contraction onto symmetric tensors
   (`‖symmetrizeTensor A - T‖ ≤ ‖A - T‖`).
3. **Tensor Frobenius inner product and orthonormal-basis invariance**: `tensorFrobInner`,
   `tensorFrobNorm`, bilinearity, definiteness, Pythagorean identity, and full invariance under
   arbitrary orthonormal bases (`tensorFrobInner_eq_sum_onb`) and orthogonal matrices.
4. **Rank-1 orthogonal projection and HOSU least-change optimality**: the projection matrix
   `secantProjMatrix`, the higher-order secant update `hosuUpdate`, symmetry preservation, the
   higher-order secant equation `(hosuUpdate T₀ Ttilde W s).curryLeft s = Ttilde.curryLeft s`,
   scale invariance in `s`, weighted operator-norm non-increase, Frobenius Pythagorean identity
   and unique least-change optimality (following Welzel 2024), and exact specialization to the
   classical `p = 2` Powell–Symmetric–Broyden (PSB) update.
5. **Nontrivial `Fin 2` witnesses**: non-diagonal `W.PosDef`, non-axis `s`, and nonzero symmetric
   tensors demonstrating strict contraction, exact Frobenius optimality, sharp attainment of the
   condition-number comparison bound, and failure without `W.PosDef`.

## Main declarations

- `Optimization.weightedTensor`, `Optimization.weightedOpNorm`,
  `Optimization.minEigenvalue_pow_mul_opNorm_le_weightedOpNorm`,
  `Optimization.weightedOpNorm_le_maxEigenvalue_pow_mul_opNorm`,
  `Optimization.opNorm_le_cond_pow_mul_of_weightedOpNorm_le`.
- `Optimization.permAct`, `Optimization.IsSymmetricTensor`, `Optimization.symmetrizeTensor`,
  `Optimization.norm_symmetrizeTensor_le`, `Optimization.norm_symmetrizeTensor_sub_le`.
- `Optimization.tensorFrobInner`, `Optimization.tensorFrobNorm`,
  `Optimization.tensorFrobInner_eq_sum_onb`, `Optimization.tensorFrobInner_weighted_unitary`.
- `Optimization.secantProjMatrix`, `Optimization.hosuUpdate`,
  `Optimization.isSymmetricTensor_hosuUpdate`, `Optimization.hosuUpdate_curryLeft_self`,
  `Optimization.hosuUpdate_smul`, `Optimization.weightedOpNorm_hosuUpdate_sub_le`,
  `Optimization.tensorFrobNorm_weighted_hosuUpdate_pythagoras`,
  `Optimization.tensorFrobNorm_weighted_hosuUpdate_le_and_unique`,
  `Optimization.hosuUpdate_fin_two_psb`.
- `Optimization.bilinearTensor`, `Optimization.weightedSecant_hosuUpdate_witness_fin_two`,
  `Optimization.weightedOpNorm_sharp_cond_witness_fin_two`,
  `Optimization.weightedOpNorm_not_posDef_failure_witness_fin_two`.
## References
* Coralia Cartis, Sadok Jerad, Karl Welzel, *On Global Rates for Regularization
  Methods based on Secant Derivative Approximations*, arXiv:2509.07580 (2026) (CC BY 4.0). -/

@[expose] public section

open Finset
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Weighted Tensors and Weighted Operator-Norm Comparisons -/

section WeightedTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- Pullback of a continuous `p`-multilinear form `T` on `EuclideanSpace ℝ ι` along a matrix
`W : Matrix ι ι ℝ`, given by `(u₁, …, uₚ) ↦ T (W u₁, …, W uₚ)`. -/
noncomputable def weightedTensor
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (W : Matrix ι ι ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ :=
  T.compContinuousLinearMap fun _ ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W

theorem weightedTensor_def
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedTensor T W =
      T.compContinuousLinearMap fun _ ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W := rfl

@[simp, grind =] theorem weightedTensor_apply
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (W : Matrix ι ι ℝ) (v : Fin p → EuclideanSpace ℝ ι) :
    weightedTensor T W v = T fun i ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W (v i) := rfl

@[simp, grind =] theorem weightedTensor_one
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    weightedTensor T (1 : Matrix ι ι ℝ) = T := by ext v; simp [weightedTensor_apply]

theorem weightedTensor_mul
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W₁ W₂ : Matrix ι ι ℝ) :
    weightedTensor (weightedTensor T W₁) W₂ = weightedTensor T (W₁ * W₂) := by
  ext v; simp [weightedTensor_apply, map_mul]

@[simp, grind =] theorem weightedTensor_zero (W : Matrix ι ι ℝ) :
    weightedTensor (0 : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) W = 0 :=
  by ext v; simp

theorem weightedTensor_add
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedTensor (T₁ + T₂) W = weightedTensor T₁ W + weightedTensor T₂ W := by ext v; simp

theorem weightedTensor_sub
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedTensor (T₁ - T₂) W = weightedTensor T₁ W - weightedTensor T₂ W := by ext v; simp

theorem weightedTensor_neg
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedTensor (-T) W = -weightedTensor T W := by ext v; simp

theorem weightedTensor_smul (c : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedTensor (c • T) W = c • weightedTensor T W := by ext v; simp

theorem weightedTensor_inv_cancel
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : IsUnit W) : weightedTensor (weightedTensor T W) W⁻¹ = T := by
  rw [weightedTensor_mul, Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW),
    weightedTensor_one]

theorem weightedTensor_cancel_inv
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : IsUnit W) : weightedTensor (weightedTensor T W⁻¹) W = T := by
  rw [weightedTensor_mul, Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hW),
    weightedTensor_one]

/-- The weighted operator norm `‖weightedTensor T W‖` of a continuous `p`-multilinear form `T`
with respect to the weight matrix `W`. -/
noncomputable def weightedOpNorm
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    ℝ := ‖weightedTensor T W‖

theorem weightedOpNorm_def
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedOpNorm T W = ‖weightedTensor T W‖ := rfl

theorem weightedOpNorm_nonneg
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    0 ≤ weightedOpNorm T W := norm_nonneg _

@[simp, grind =] theorem weightedOpNorm_zero (W : Matrix ι ι ℝ) :
    weightedOpNorm (0 : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) W = 0 :=
  by simp [weightedOpNorm_def]

@[simp, grind =] theorem weightedOpNorm_one
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    weightedOpNorm T (1 : Matrix ι ι ℝ) = ‖T‖ := by simp [weightedOpNorm_def]

theorem weightedOpNorm_neg
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedOpNorm (-T) W = weightedOpNorm T W := by simp [weightedOpNorm_def, weightedTensor_neg]

theorem weightedOpNorm_smul (c : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedOpNorm (c • T) W = |c| * weightedOpNorm T W := by
  simp [weightedOpNorm_def, weightedTensor_smul, norm_smul]

theorem weightedOpNorm_sub_comm
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedOpNorm (T₁ - T₂) W = weightedOpNorm (T₂ - T₁) W := by
  rw [weightedOpNorm_def, weightedTensor_sub, norm_sub_rev, ← weightedTensor_sub,
    ← weightedOpNorm_def]

theorem weightedOpNorm_le_opNorm_mul_toEuclideanCLM_pow
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) (W : Matrix ι ι ℝ) :
    weightedOpNorm T W ≤ ‖T‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W‖ ^ p := by
  rw [weightedOpNorm_def, weightedTensor_def]
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    T.norm_compContinuousLinearMap_le (fun _ : Fin p ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W)

section WeightedNormComparison

open scoped Matrix.Norms.L2Operator

/-- Upper bound `weightedOpNorm T W ≤ ‖T‖ * ‖W‖ ^ p` in terms of the Euclidean matrix operator
norm `‖W‖`. -/
theorem weightedOpNorm_le_opNorm_mul_l2OpNorm_pow
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (W : Matrix ι ι ℝ) : weightedOpNorm T W ≤ ‖T‖ * ‖W‖ ^ p := by
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
    weightedOpNorm_le_opNorm_mul_toEuclideanCLM_pow T W

variable [Nonempty ι]

/-- **Weighted operator-norm upper bound**: for `W.PosDef`,
`weightedOpNorm T W ≤ λ_max(W)^p * ‖T‖`. -/
theorem weightedOpNorm_le_maxEigenvalue_pow_mul_opNorm
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    weightedOpNorm T W ≤ hW.isHermitian.maxEigenvalue ^ p * ‖T‖ := by
  calc weightedOpNorm T W ≤ ‖T‖ * ‖W‖ ^ p := weightedOpNorm_le_opNorm_mul_l2OpNorm_pow T W
    _ = hW.isHermitian.maxEigenvalue ^ p * ‖T‖ := by
        rw [hW.posSemidef.l2_opNorm_eq_maxEigenvalue, mul_comm]

/-- **Unweighted-from-weighted operator-norm bound**: for `W.PosDef`,
`‖T‖ ≤ λ_min(W)⁻¹ ^ p * weightedOpNorm T W`. -/
theorem opNorm_le_inv_minEigenvalue_pow_mul_weightedOpNorm
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    ‖T‖ ≤ hW.isHermitian.minEigenvalue⁻¹ ^ p * weightedOpNorm T W := by
  have hrec : T = weightedTensor (weightedTensor T W) W⁻¹ :=
    (weightedTensor_inv_cancel T hW.isUnit).symm
  calc ‖T‖ = weightedOpNorm (weightedTensor T W) W⁻¹ := by rw [weightedOpNorm_def, ← hrec]
    _ ≤ ‖weightedTensor T W‖ * ‖W⁻¹‖ ^ p := weightedOpNorm_le_opNorm_mul_l2OpNorm_pow _ _
    _ = hW.isHermitian.minEigenvalue⁻¹ ^ p * weightedOpNorm T W := by
        rw [hW.l2_opNorm_inv_eq_inv_minEigenvalue, weightedOpNorm_def, mul_comm]

/-- **Weighted operator-norm lower bound**: for `W.PosDef`,
`λ_min(W)^p * ‖T‖ ≤ weightedOpNorm T W`. -/
theorem minEigenvalue_pow_mul_opNorm_le_weightedOpNorm
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    hW.isHermitian.minEigenvalue ^ p * ‖T‖ ≤ weightedOpNorm T W := by
  have hlam : 0 < hW.isHermitian.minEigenvalue := hW.minEigenvalue_pos
  have hmul := mul_le_mul_of_nonneg_left
    (opNorm_le_inv_minEigenvalue_pow_mul_weightedOpNorm T hW) (pow_nonneg hlam.le p)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul] at hmul

/-- **Inverse-weight upper bound on `weightedOpNorm T W⁻¹`**:
`weightedOpNorm T W⁻¹ ≤ λ_min(W)⁻¹ ^ p * ‖T‖`. -/
theorem weightedOpNorm_inv_le_inv_minEigenvalue_pow_mul
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    weightedOpNorm T W⁻¹ ≤ hW.isHermitian.minEigenvalue⁻¹ ^ p * ‖T‖ := by
  calc weightedOpNorm T W⁻¹ ≤ ‖T‖ * ‖W⁻¹‖ ^ p := weightedOpNorm_le_opNorm_mul_l2OpNorm_pow T W⁻¹
    _ = hW.isHermitian.minEigenvalue⁻¹ ^ p * ‖T‖ := by
        rw [hW.l2_opNorm_inv_eq_inv_minEigenvalue, mul_comm]

/-- **Inverse-weight lower bound**: for `W.PosDef`,
`λ_min(W)^p * weightedOpNorm T W⁻¹ ≤ ‖T‖`. -/
theorem minEigenvalue_pow_mul_weightedOpNorm_inv_le
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    hW.isHermitian.minEigenvalue ^ p * weightedOpNorm T W⁻¹ ≤ ‖T‖ := by
  have hlam : 0 < hW.isHermitian.minEigenvalue := hW.minEigenvalue_pos
  have hmul := mul_le_mul_of_nonneg_left
    (weightedOpNorm_inv_le_inv_minEigenvalue_pow_mul T hW) (pow_nonneg hlam.le p)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul] at hmul

/-- **Unweighted operator-norm bound from `W⁻¹`**: for `W.PosDef`,
`‖T‖ ≤ λ_max(W)^p * weightedOpNorm T W⁻¹`. -/
theorem opNorm_le_maxEigenvalue_pow_mul_weightedOpNorm_inv
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    ‖T‖ ≤ hW.isHermitian.maxEigenvalue ^ p * weightedOpNorm T W⁻¹ := by
  have hrec : T = weightedTensor (weightedTensor T W⁻¹) W :=
    (weightedTensor_cancel_inv T hW.isUnit).symm
  calc ‖T‖ = weightedOpNorm (weightedTensor T W⁻¹) W := by rw [weightedOpNorm_def, ← hrec]
    _ ≤ ‖weightedTensor T W⁻¹‖ * ‖W‖ ^ p := weightedOpNorm_le_opNorm_mul_l2OpNorm_pow _ _
    _ = hW.isHermitian.maxEigenvalue ^ p * weightedOpNorm T W⁻¹ := by
        rw [hW.posSemidef.l2_opNorm_eq_maxEigenvalue, weightedOpNorm_def, mul_comm]

/-- **Condition-number norm comparison**: if `weightedOpNorm T₂ W ≤ weightedOpNorm T₁ W` for
`W.PosDef`, then `‖T₂‖ ≤ (λ_max(W) / λ_min(W))^p * ‖T₁‖`. -/
theorem opNorm_le_cond_pow_mul_of_weightedOpNorm_le
    {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ}
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (hle : weightedOpNorm T₂ W ≤ weightedOpNorm T₁ W) :
    ‖T₂‖ ≤ (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) ^ p * ‖T₁‖ := by
  have hc : 0 ≤ hW.isHermitian.minEigenvalue⁻¹ ^ p :=
    pow_nonneg (inv_nonneg.mpr hW.minEigenvalue_pos.le) p
  calc ‖T₂‖ ≤ hW.isHermitian.minEigenvalue⁻¹ ^ p * weightedOpNorm T₂ W :=
        opNorm_le_inv_minEigenvalue_pow_mul_weightedOpNorm T₂ hW
    _ ≤ hW.isHermitian.minEigenvalue⁻¹ ^ p * weightedOpNorm T₁ W := mul_le_mul_of_nonneg_left hle hc
    _ ≤ hW.isHermitian.minEigenvalue⁻¹ ^ p * (hW.isHermitian.maxEigenvalue ^ p * ‖T₁‖) :=
        mul_le_mul_of_nonneg_left (weightedOpNorm_le_maxEigenvalue_pow_mul_opNorm T₁ hW) hc
    _ = (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) ^ p * ‖T₁‖ := by
        rw [← mul_assoc, ← mul_pow, div_eq_mul_inv, mul_comm hW.isHermitian.maxEigenvalue]

/-- **Condition-number norm comparison in `L2Operator` norm**: if
`weightedOpNorm T₂ W ≤ weightedOpNorm T₁ W`, then `‖T₂‖ ≤ (‖W‖ * ‖W⁻¹‖)^p * ‖T₁‖`. -/
theorem opNorm_le_l2_cond_pow_mul_of_weightedOpNorm_le
    {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ}
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (hle : weightedOpNorm T₂ W ≤ weightedOpNorm T₁ W) :
    ‖T₂‖ ≤ (‖W‖ * ‖W⁻¹‖) ^ p * ‖T₁‖ := by
  simpa only [hW.l2_opNorm_mul_l2_opNorm_inv] using
    opNorm_le_cond_pow_mul_of_weightedOpNorm_le hW hle

/-- **Inverse-weight condition-number comparison**: if `weightedOpNorm T₂ W⁻¹ ≤ weightedOpNorm
T₁ W⁻¹` for `W.PosDef`, then `‖T₂‖ ≤ (λ_max(W) / λ_min(W))^p * ‖T₁‖`. -/
theorem opNorm_le_cond_pow_mul_of_weightedOpNorm_inv_le
    {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ}
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (hle : weightedOpNorm T₂ W⁻¹ ≤ weightedOpNorm T₁ W⁻¹) :
    ‖T₂‖ ≤ (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) ^ p * ‖T₁‖ := by
  have hc : 0 ≤ hW.isHermitian.maxEigenvalue ^ p :=
    pow_nonneg (hW.minEigenvalue_pos.le.trans hW.isHermitian.minEigenvalue_le_maxEigenvalue) p
  calc ‖T₂‖ ≤ hW.isHermitian.maxEigenvalue ^ p * weightedOpNorm T₂ W⁻¹ :=
        opNorm_le_maxEigenvalue_pow_mul_weightedOpNorm_inv T₂ hW
    _ ≤ hW.isHermitian.maxEigenvalue ^ p * weightedOpNorm T₁ W⁻¹ := mul_le_mul_of_nonneg_left hle hc
    _ ≤ hW.isHermitian.maxEigenvalue ^ p * (hW.isHermitian.minEigenvalue⁻¹ ^ p * ‖T₁‖) :=
        mul_le_mul_of_nonneg_left (weightedOpNorm_inv_le_inv_minEigenvalue_pow_mul T₁ hW) hc
    _ = (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) ^ p * ‖T₁‖ := by
        rw [← mul_assoc, ← mul_pow, div_eq_mul_inv]

end WeightedNormComparison

end WeightedTensor

/-! ### Section 2: Tensor Symmetrization -/

section Symmetrization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

/-- Permutation action on continuous `p`-multilinear forms: `(permAct σ T) v = T (v ∘ σ)`. -/
noncomputable def permAct (σ : Equiv.Perm (Fin p))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ := T.domDomCongr σ

theorem permAct_def (σ : Equiv.Perm (Fin p))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) : permAct σ T = T.domDomCongr σ := rfl

@[simp, grind =] theorem permAct_apply (σ : Equiv.Perm (Fin p))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (v : Fin p → E) :
    permAct σ T v = T (v ∘ σ) := rfl

@[simp, grind =] theorem permAct_one (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    permAct 1 T = T := by ext v; rfl

theorem permAct_mul (σ τ : Equiv.Perm (Fin p))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    permAct (σ * τ) T = permAct σ (permAct τ T) := by ext v; simp [permAct_apply, Function.comp_def]

@[simp, grind =] theorem norm_permAct (σ : Equiv.Perm (Fin p))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) : ‖permAct σ T‖ = ‖T‖ :=
  ContinuousMultilinearMap.norm_domDomCongr ℝ E ℝ σ T

@[simp, grind =] theorem permAct_zero (σ : Equiv.Perm (Fin p)) :
    permAct σ (0 : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) = 0 := by ext v; simp

theorem permAct_add (σ : Equiv.Perm (Fin p))
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    permAct σ (T₁ + T₂) = permAct σ T₁ + permAct σ T₂ := by ext v; simp

theorem permAct_sub (σ : Equiv.Perm (Fin p))
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    permAct σ (T₁ - T₂) = permAct σ T₁ - permAct σ T₂ := by ext v; simp

theorem permAct_neg (σ : Equiv.Perm (Fin p))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) : permAct σ (-T) = -permAct σ T := by
  ext v; simp

theorem permAct_smul (σ : Equiv.Perm (Fin p)) (c : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    permAct σ (c • T) = c • permAct σ T := by ext v; simp

/-- A continuous `p`-multilinear form `T` is symmetric if `T (v ∘ σ) = T v` for every
permutation `σ : Equiv.Perm (Fin p)` and tuple `v : Fin p → E`. -/
def IsSymmetricTensor (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), T (v ∘ σ) = T v

theorem isSymmetricTensor_def (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    IsSymmetricTensor T ↔ ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), T (v ∘ σ) = T v := Iff.rfl

theorem isSymmetricTensor_iff_permAct (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    IsSymmetricTensor T ↔ ∀ σ : Equiv.Perm (Fin p), permAct σ T = T :=
  ⟨fun h σ ↦ ContinuousMultilinearMap.ext (h σ), fun h σ v ↦ congrArg (fun f ↦ f v) (h σ)⟩

@[simp, grind =] theorem isSymmetricTensor_zero :
    IsSymmetricTensor (0 : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) := fun _ _ ↦ rfl

theorem IsSymmetricTensor.add {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ}
    (h₁ : IsSymmetricTensor T₁) (h₂ : IsSymmetricTensor T₂) : IsSymmetricTensor (T₁ + T₂) :=
  fun σ v ↦ by simp [h₁ σ v, h₂ σ v]

theorem IsSymmetricTensor.sub {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ}
    (h₁ : IsSymmetricTensor T₁) (h₂ : IsSymmetricTensor T₂) : IsSymmetricTensor (T₁ - T₂) :=
  fun σ v ↦ by simp [h₁ σ v, h₂ σ v]

theorem IsSymmetricTensor.neg {T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ}
    (h : IsSymmetricTensor T) : IsSymmetricTensor (-T) := fun σ v ↦ by simp [h σ v]

theorem IsSymmetricTensor.smul {T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ}
    (h : IsSymmetricTensor T) (c : ℝ) : IsSymmetricTensor (c • T) := fun σ v ↦ by simp [h σ v]

theorem IsSymmetricTensor.weightedTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ}
    (hT : IsSymmetricTensor T) (W : Matrix ι ι ℝ) : IsSymmetricTensor (weightedTensor T W) :=
  fun σ v ↦ hT σ fun i ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W (v i)

/-- A symmetric `(p + 1)`-tensor with `T.curryLeft v = 0` vanishes on any tuple having a multiple
`c • v` in any coordinate. -/
theorem IsSymmetricTensor.apply_eq_zero_of_curryLeft_eq_zero
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ}
    (hT : IsSymmetricTensor T) {v : E} (hv : T.curryLeft v = 0)
    (m : Fin (p + 1) → E) (r : Fin (p + 1)) (c : ℝ) (hm : m r = c • v) : T m = 0 := by
  let σ : Equiv.Perm (Fin (p + 1)) := Equiv.swap 0 r
  have hm0 : (m ∘ σ) 0 = c • v := by simp [σ, hm]
  have hcons : m ∘ σ = Fin.cons (c • v) (Fin.tail (m ∘ σ)) := by
    ext k; refine Fin.cases hm0 (fun _ ↦ rfl) k
  calc T m = T (m ∘ σ) := (hT σ m).symm
    _ = T (Fin.cons (c • v) (Fin.tail (m ∘ σ))) := congrArg T hcons
    _ = c * T.curryLeft v (Fin.tail (m ∘ σ)) := by
        change T.curryLeft (c • v) (Fin.tail (m ∘ σ)) = _; simp [map_smul]
    _ = 0 := by simp [hv]

/-- Symmetrization of a continuous `p`-multilinear form:
`symmetrizeTensor T = (p!)⁻¹ • ∑ σ, T.domDomCongr σ`. -/
noncomputable def symmetrizeTensor (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ :=
  ((p.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin p), T.domDomCongr σ

theorem symmetrizeTensor_def (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    symmetrizeTensor T = ((p.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin p), T.domDomCongr σ := rfl

theorem symmetrizeTensor_apply (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ)
    (v : Fin p → E) :
    symmetrizeTensor T v = (p.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), T (v ∘ σ) := by
  simp only [symmetrizeTensor_def, smul_apply, sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply, smul_eq_mul, Function.comp_def]

@[simp, grind =] theorem symmetrizeTensor_zero :
    symmetrizeTensor (0 : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) = 0 := by
  ext v; simp [symmetrizeTensor_apply]

theorem symmetrizeTensor_add (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    symmetrizeTensor (T₁ + T₂) = symmetrizeTensor T₁ + symmetrizeTensor T₂ := by
  ext v; simp [symmetrizeTensor_apply, Finset.sum_add_distrib, mul_add]

theorem symmetrizeTensor_sub (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    symmetrizeTensor (T₁ - T₂) = symmetrizeTensor T₁ - symmetrizeTensor T₂ := by
  ext v; simp [symmetrizeTensor_apply, Finset.sum_sub_distrib, mul_sub]

theorem symmetrizeTensor_neg (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    symmetrizeTensor (-T) = -symmetrizeTensor T := by ext v; simp [symmetrizeTensor_apply]

theorem symmetrizeTensor_smul (c : ℝ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    symmetrizeTensor (c • T) = c • symmetrizeTensor T := by
  ext v; simp [symmetrizeTensor_apply, ← Finset.mul_sum]; ring

/-- Operator-norm nonexpansiveness of symmetrization: `‖symmetrizeTensor T‖ ≤ ‖T‖`. -/
theorem norm_symmetrizeTensor_le (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    ‖symmetrizeTensor T‖ ≤ ‖T‖ := by
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  rw [symmetrizeTensor_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac.le)]
  calc (p.factorial : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin p), T.domDomCongr σ‖
      ≤ (p.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), ‖T.domDomCongr σ‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hfac.le)
    _ = (p.factorial : ℝ)⁻¹ * ((p.factorial : ℝ) * ‖T‖) := by
        simp [ContinuousMultilinearMap.norm_domDomCongr, Fintype.card_perm]
    _ = ‖T‖ := by rw [← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul]

/-- The symmetrization of any continuous `p`-multilinear form is symmetric. -/
theorem isSymmetricTensor_symmetrizeTensor
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    IsSymmetricTensor (symmetrizeTensor T) := fun τ v ↦ by
  simp only [symmetrizeTensor_apply]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ by simp [Function.comp_def]

/-- Symmetrization acts as the identity on symmetric tensors. -/
theorem IsSymmetricTensor.symmetrizeTensor_eq_self
    {T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ}
    (hT : IsSymmetricTensor T) : symmetrizeTensor T = T := by
  have hfac : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  ext v; rw [symmetrizeTensor_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin p), T (v ∘ σ) = (p.factorial : ℝ) * T v := by
    simp_rw [hT _ v]; simp [Fintype.card_perm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

@[simp, grind =] theorem symmetrizeTensor_idem
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) :
    symmetrizeTensor (symmetrizeTensor T) = symmetrizeTensor T :=
  (isSymmetricTensor_symmetrizeTensor T).symmetrizeTensor_eq_self

/-- Best symmetric approximation in operator norm: if `T` is symmetric, then
`‖symmetrizeTensor A - T‖ ≤ ‖A - T‖`. -/
theorem norm_symmetrizeTensor_sub_le
    {A T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ}
    (hT : IsSymmetricTensor T) : ‖symmetrizeTensor A - T‖ ≤ ‖A - T‖ := by
  calc ‖symmetrizeTensor A - T‖
      = ‖symmetrizeTensor A - symmetrizeTensor T‖ := by rw [hT.symmetrizeTensor_eq_self]
    _ = ‖symmetrizeTensor (A - T)‖ := by rw [symmetrizeTensor_sub]
    _ ≤ ‖A - T‖ := norm_symmetrizeTensor_le (A - T)

end Symmetrization

/-! ### Section 3: Tensor Frobenius Inner Product, Norm, and Basis Invariance -/

section TensorFrobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- Frobenius inner product of two continuous `p`-multilinear forms on `EuclideanSpace ℝ ι`,
defined by summing products over all coordinate-basis `p`-tuples. -/
noncomputable def tensorFrobInner
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) : ℝ :=
  ∑ f : Fin p → ι,
    T₁ (fun r ↦ EuclideanSpace.single (f r) 1) * T₂ (fun r ↦ EuclideanSpace.single (f r) 1)

theorem tensorFrobInner_def
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T₁ T₂ = ∑ f : Fin p → ι,
      T₁ (fun r ↦ EuclideanSpace.single (f r) 1) * T₂ (fun r ↦ EuclideanSpace.single (f r) 1) :=
  rfl

theorem tensorFrobInner_comm
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T₁ T₂ = tensorFrobInner T₂ T₁ := by simp only [tensorFrobInner_def, mul_comm]

@[simp, grind =] theorem tensorFrobInner_zero_left
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner 0 T = 0 := by simp [tensorFrobInner_def]

@[simp, grind =] theorem tensorFrobInner_zero_right
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T 0 = 0 := by simp [tensorFrobInner_def]

theorem tensorFrobInner_add_left
    (T₁ T₂ T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner (T₁ + T₂) T₃ = tensorFrobInner T₁ T₃ + tensorFrobInner T₂ T₃ := by
  simp only [tensorFrobInner_def, add_apply, add_mul, Finset.sum_add_distrib]

theorem tensorFrobInner_add_right
    (T₁ T₂ T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T₁ (T₂ + T₃) = tensorFrobInner T₁ T₂ + tensorFrobInner T₁ T₃ := by
  rw [tensorFrobInner_comm, tensorFrobInner_add_left, tensorFrobInner_comm T₂,
    tensorFrobInner_comm T₃]

theorem tensorFrobInner_sub_left
    (T₁ T₂ T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner (T₁ - T₂) T₃ = tensorFrobInner T₁ T₃ - tensorFrobInner T₂ T₃ := by
  simp only [tensorFrobInner_def, sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem tensorFrobInner_sub_right
    (T₁ T₂ T₃ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T₁ (T₂ - T₃) = tensorFrobInner T₁ T₂ - tensorFrobInner T₁ T₃ := by
  rw [tensorFrobInner_comm, tensorFrobInner_sub_left, tensorFrobInner_comm T₂,
    tensorFrobInner_comm T₃]

theorem tensorFrobInner_neg_left
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner (-T₁) T₂ = -tensorFrobInner T₁ T₂ := by simp [tensorFrobInner_def]

theorem tensorFrobInner_neg_right
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T₁ (-T₂) = -tensorFrobInner T₁ T₂ := by simp [tensorFrobInner_def]

theorem tensorFrobInner_smul_left (c : ℝ)
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner (c • T₁) T₂ = c * tensorFrobInner T₁ T₂ := by
  simp [tensorFrobInner_def, Finset.mul_sum, mul_assoc]

theorem tensorFrobInner_smul_right (c : ℝ)
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T₁ (c • T₂) = c * tensorFrobInner T₁ T₂ := by
  rw [tensorFrobInner_comm, tensorFrobInner_smul_left, tensorFrobInner_comm]

theorem tensorFrobInner_self_nonneg
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    0 ≤ tensorFrobInner T T := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma eq_sum_single_euclideanSpace (x : EuclideanSpace ℝ ι) :
    x = ∑ i : ι, x.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

private lemma apply_eq_sum_single
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (v : Fin p → EuclideanSpace ℝ ι) :
    T v = ∑ f : Fin p → ι,
      (∏ r : Fin p, (v r).ofLp (f r)) * T (fun r ↦ EuclideanSpace.single (f r) 1) := by
  have hv : v = fun r ↦ ∑ i ∈ (Finset.univ : Finset ι),
      (v r).ofLp i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun r ↦ eq_sum_single_euclideanSpace (v r)
  conv_lhs => rw [hv]
  change T.toMultilinearMap _ = _
  rw [T.toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [T.toMultilinearMap.map_smul_univ, smul_eq_mul]; rfl

theorem tensorFrobInner_self_eq_zero_iff
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hzero : ∀ f : Fin p → ι, T (fun r ↦ EuclideanSpace.single (f r) 1) = 0 := by
    have hsum : ∑ f : Fin p → ι, T (fun r ↦ EuclideanSpace.single (f r) 1) ^ 2 = 0 := by
      simpa only [tensorFrobInner_def, sq] using h
    exact fun f ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum f (Finset.mem_univ f))
  ext v; rw [apply_eq_sum_single T v]; simp [hzero]

/-- Frobenius norm of a continuous `p`-multilinear form on `EuclideanSpace ℝ ι`. -/
noncomputable def tensorFrobNorm
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) : ℝ :=
  Real.sqrt (tensorFrobInner T T)

theorem tensorFrobNorm_def (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobNorm T = Real.sqrt (tensorFrobInner T T) := rfl

theorem tensorFrobNorm_nonneg
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    0 ≤ tensorFrobNorm T := Real.sqrt_nonneg _

theorem sq_tensorFrobNorm (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobNorm T ^ 2 = tensorFrobInner T T := Real.sq_sqrt (tensorFrobInner_self_nonneg T)

@[simp, grind =] theorem tensorFrobNorm_zero :
    tensorFrobNorm (0 : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) = 0 :=
  by simp [tensorFrobNorm_def]

@[simp, grind =] theorem tensorFrobNorm_neg
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobNorm (-T) = tensorFrobNorm T := by
  simp [tensorFrobNorm_def, tensorFrobInner_neg_left, tensorFrobInner_neg_right]

theorem tensorFrobNorm_smul (c : ℝ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobNorm (c • T) = |c| * tensorFrobNorm T := by
  rw [tensorFrobNorm_def, tensorFrobInner_smul_left, tensorFrobInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, tensorFrobNorm_def]

theorem tensorFrobNorm_eq_zero_iff
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobNorm T = 0 ↔ T = 0 := by
  rw [← tensorFrobInner_self_eq_zero_iff, tensorFrobNorm_def,
    Real.sqrt_eq_zero (tensorFrobInner_self_nonneg T)]

theorem sq_tensorFrobNorm_add_of_inner_eq_zero
    {T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ}
    (h : tensorFrobInner T₁ T₂ = 0) :
    tensorFrobNorm (T₁ + T₂) ^ 2 = tensorFrobNorm T₁ ^ 2 + tensorFrobNorm T₂ ^ 2 := by
  rw [sq_tensorFrobNorm, sq_tensorFrobNorm, sq_tensorFrobNorm,
    tensorFrobInner_add_left, tensorFrobInner_add_right, tensorFrobInner_add_right,
    h, tensorFrobInner_comm T₂ T₁, h]; ring

private lemma parseval_onb_coords {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (i₁ i₂ : ι) :
    ∑ j : κ, (b j).ofLp i₁ * (b j).ofLp i₂ = if i₁ = i₂ then 1 else 0 := by
  have he : ∀ j : κ, (b j).ofLp i₁ * (b j).ofLp i₂ =
      ⟪EuclideanSpace.single i₁ (1 : ℝ), b j⟫ *
        ⟪b j, EuclideanSpace.single i₂ (1 : ℝ)⟫ := fun j ↦ by
    rw [EuclideanSpace.inner_single_left, real_inner_comm, EuclideanSpace.inner_single_left]; simp
  simp_rw [he, b.sum_inner_mul_inner, EuclideanSpace.inner_single_left]; simp

private lemma single_slot_onb_sum {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι))
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (u₁ u₂ : Fin p → EuclideanSpace ℝ ι) (r₀ : Fin p) :
    ∑ j : κ, T₁ (Function.update u₁ r₀ (b j)) * T₂ (Function.update u₂ r₀ (b j)) =
      ∑ i : ι, T₁ (Function.update u₁ r₀ (EuclideanSpace.single i 1)) *
        T₂ (Function.update u₂ r₀ (EuclideanSpace.single i 1)) := by
  let L₁ := T₁.toContinuousLinearMap u₁ r₀; let L₂ := T₂.toContinuousLinearMap u₂ r₀
  have hexp : ∀ (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (j : κ),
      L (b j) = ∑ i : ι, (b j).ofLp i * L (EuclideanSpace.single i 1) := fun L j ↦ by
    conv_lhs => rw [eq_sum_single_euclideanSpace (b j)]
    simp [map_sum, map_smul, smul_eq_mul]
  change ∑ j : κ, L₁ (b j) * L₂ (b j) =
    ∑ i : ι, L₁ (EuclideanSpace.single i 1) * L₂ (EuclideanSpace.single i 1)
  calc ∑ j : κ, L₁ (b j) * L₂ (b j)
      = ∑ j : κ, ∑ i₁ : ι, ∑ i₂ : ι, ((b j).ofLp i₁ * (b j).ofLp i₂) *
          (L₁ (EuclideanSpace.single i₁ 1) * L₂ (EuclideanSpace.single i₂ 1)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hexp L₁ j, hexp L₂ j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i₁ : ι, ∑ i₂ : ι, (∑ j : κ, (b j).ofLp i₁ * (b j).ofLp i₂) *
          (L₁ (EuclideanSpace.single i₁ 1) * L₂ (EuclideanSpace.single i₂ 1)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
    _ = ∑ i : ι, L₁ (EuclideanSpace.single i 1) * L₂ (EuclideanSpace.single i 1) := by
          simp_rw [parseval_onb_coords b]; simp

private def splitFinAt (r₀ : Fin p) : (Fin p → ι) ≃ (ι × ({r : Fin p // r ≠ r₀} → ι)) where
  toFun f := (f r₀, fun r ↦ f r.val)
  invFun q r := if h : r = r₀ then q.1 else q.2 ⟨r, h⟩
  left_inv f := funext fun r ↦ by by_cases h : r = r₀ <;> simp [h]
  right_inv q := Prod.ext (by simp) (funext fun x ↦ by simp [x.property])

private lemma sum_onb_prefix_eq (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    ∀ k : ℕ, k ≤ p →
      ∑ f : Fin p → ι,
        T₁ (fun r ↦ if r.val < k then b (f r) else EuclideanSpace.single (f r) 1) *
          T₂ (fun r ↦ if r.val < k then b (f r) else EuclideanSpace.single (f r) 1) =
        tensorFrobInner T₁ T₂ := by
  intro k hk; induction k with
  | zero => simp [tensorFrobInner_def]
  | succ k ih =>
      have hk_lt : k < p := Nat.lt_of_succ_le hk
      let r₀ : Fin p := ⟨k, hk_lt⟩
      let slot (m : ℕ) (f : Fin p → ι) (r : Fin p) : EuclideanSpace ℝ ι :=
        if r.val < m then b (f r) else EuclideanSpace.single (f r) 1
      let rest (g : {r : Fin p // r ≠ r₀} → ι) (r : Fin p) : EuclideanSpace ℝ ι :=
        if h : r = r₀ then 0 else
          if r.val < k then b (g ⟨r, h⟩) else EuclideanSpace.single (g ⟨r, h⟩) 1
      have hsplit : ∀ (m : ℕ) (φ : ι → EuclideanSpace ℝ ι),
          (∀ i g, slot m ((splitFinAt r₀).symm (i, g)) = Function.update (rest g) r₀ (φ i)) →
          ∑ f : Fin p → ι, T₁ (slot m f) * T₂ (slot m f) =
            ∑ g : {r : Fin p // r ≠ r₀} → ι, ∑ i : ι,
              T₁ (Function.update (rest g) r₀ (φ i)) *
                T₂ (Function.update (rest g) r₀ (φ i)) := fun m φ hφ ↦ by
        rw [Fintype.sum_equiv (splitFinAt r₀) _ (fun q ↦
          T₁ (slot m ((splitFinAt r₀).symm q)) * T₂ (slot m ((splitFinAt r₀).symm q)))
          (fun _ ↦ by simp), Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hφ i g]
      calc ∑ f : Fin p → ι, T₁ (slot (k + 1) f) * T₂ (slot (k + 1) f)
          = ∑ g : {r : Fin p // r ≠ r₀} → ι, ∑ i : ι,
              T₁ (Function.update (rest g) r₀ (b i)) * T₂ (Function.update (rest g) r₀ (b i)) :=
            hsplit (k + 1) b fun i g ↦ funext fun r ↦ by
              by_cases hr : r = r₀
              · subst hr; simp [slot, splitFinAt, r₀]
              · have hne : r.val ≠ k := fun heq ↦ hr (Fin.ext heq)
                simp [slot, rest, splitFinAt, hr, le_iff_lt_or_eq, hne]
        _ = ∑ g : {r : Fin p // r ≠ r₀} → ι, ∑ i : ι,
              T₁ (Function.update (rest g) r₀ (EuclideanSpace.single i 1)) *
                T₂ (Function.update (rest g) r₀ (EuclideanSpace.single i 1)) :=
              Finset.sum_congr rfl fun g _ ↦ single_slot_onb_sum b T₁ T₂ (rest g) (rest g) r₀
        _ = ∑ f : Fin p → ι, T₁ (slot k f) * T₂ (slot k f) :=
              (hsplit k (fun i ↦ EuclideanSpace.single i 1) fun i g ↦ funext fun r ↦ by
                by_cases hr : r = r₀
                · subst hr; simp [slot, splitFinAt, r₀]
                · simp [slot, rest, splitFinAt, hr]).symm
        _ = tensorFrobInner T₁ T₂ := ih hk_lt.le

/-- **Orthonormal-basis invariance of the tensor Frobenius inner product**: for any orthonormal
basis `b` of `EuclideanSpace ℝ ι`,
`tensorFrobInner T₁ T₂ = ∑ f : Fin p → κ, T₁ (b ∘ f) * T₂ (b ∘ f)`. -/
theorem tensorFrobInner_eq_sum_onb {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι))
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobInner T₁ T₂ = ∑ f : Fin p → κ, T₁ (b ∘ f) * T₂ (b ∘ f) := by
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b.toBasis, finrank_euclideanSpace]
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard.symm
  let b' : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := b.reindex e.symm
  have hsum := (sum_onb_prefix_eq b' T₁ T₂ p le_rfl).symm
  have hcongr : ∑ f : Fin p → ι, T₁ (b' ∘ f) * T₂ (b' ∘ f) =
      ∑ f : Fin p → κ, T₁ (b ∘ f) * T₂ (b ∘ f) :=
    Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ e) _ _ fun f ↦ by simp [b', Function.comp_def]
  rw [← hcongr, hsum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hfn : (fun r : Fin p ↦ if r.val < p then b' (f r) else EuclideanSpace.single (f r) 1) =
      b' ∘ f := funext fun r ↦ by simp [r.isLt]
  rw [hfn]

/-- Orthonormal-basis representation of the squared tensor Frobenius norm. -/
theorem sq_tensorFrobNorm_eq_sum_onb {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ) :
    tensorFrobNorm T ^ 2 = ∑ f : Fin p → κ, T (b ∘ f) ^ 2 := by
  rw [sq_tensorFrobNorm, tensorFrobInner_eq_sum_onb b T T]; simp_rw [sq]

/-- Orthogonal-invariance of the tensor Frobenius inner product. -/
theorem tensorFrobInner_weighted_unitary
    (T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (U : Matrix.unitaryGroup ι ℝ) :
    tensorFrobInner (weightedTensor T₁ U) (weightedTensor T₂ U) = tensorFrobInner T₁ T₂ := by
  let b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) :=
    (EuclideanSpace.basisFun ι ℝ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
  have hb : ∀ j : ι, b j = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (U : Matrix ι ι ℝ)
      (EuclideanSpace.single j 1) := fun j ↦ by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [b, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [tensorFrobInner_eq_sum_onb b T₁ T₂]
  simp only [tensorFrobInner_def, weightedTensor_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [Function.comp_def, hb]

/-- Orthogonal-invariance of the tensor Frobenius norm. -/
theorem tensorFrobNorm_weighted_unitary
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (U : Matrix.unitaryGroup ι ℝ) :
    tensorFrobNorm (weightedTensor T U) = tensorFrobNorm T := by
  rw [tensorFrobNorm_def, tensorFrobInner_weighted_unitary T T U, ← tensorFrobNorm_def]

end TensorFrobenius

/-! ### Section 4: Rank-1 Orthogonal Projection and HOSU Least-Change Theorem -/

section SecantProjectionAndHOSU

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rank-1 orthogonal projection matrix onto the orthogonal complement of `v`:
`1 - (‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v.ofLp v.ofLp`. At `v = 0`, this evaluates to `1`. -/
noncomputable def secantProjMatrix (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 - (‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v.ofLp v.ofLp

theorem secantProjMatrix_def (v : EuclideanSpace ℝ ι) :
    secantProjMatrix v = 1 - (‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v.ofLp v.ofLp := rfl

@[simp, grind =] theorem secantProjMatrix_apply (v : EuclideanSpace ℝ ι) (i j : ι) :
    secantProjMatrix v i j =
      (1 : Matrix ι ι ℝ) i j - (‖v‖ ^ 2)⁻¹ * (v.ofLp i * v.ofLp j) := by
  simp [secantProjMatrix_def, Matrix.vecMulVec_apply]

@[simp, grind =] theorem secantProjMatrix_zero :
    secantProjMatrix (0 : EuclideanSpace ℝ ι) = 1 := by ext i j; simp

theorem isSymm_secantProjMatrix (v : EuclideanSpace ℝ ι) : (secantProjMatrix v).IsSymm := by
  ext i j; simp [Matrix.one_apply, eq_comm, mul_comm]

theorem isHermitian_secantProjMatrix (v : EuclideanSpace ℝ ι) :
    (secantProjMatrix v).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_secantProjMatrix v)

theorem secantProjMatrix_smul (v : EuclideanSpace ℝ ι) {α : ℝ} (hα : α ≠ 0) :
    secantProjMatrix (α • v) = secantProjMatrix v := by
  ext i j; simp only [secantProjMatrix_apply, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [pow_ne_zero 2 hα]

theorem secantProjMatrix_toEuclideanCLM_apply (v x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v) x =
      x - (⟪v, x⟫ / ‖v‖ ^ 2) • v := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.ofLp_toEuclideanCLM, secantProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    show v.ofLp ⬝ᵥ x.ofLp = ⟪v, x⟫ by simp [PiLp.inner_apply, dotProduct, mul_comm]]
  simp [smul_smul, div_eq_inv_mul]

theorem secantProjMatrix_toEuclideanCLM_self {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v) v = 0 := by
  rw [secantProjMatrix_toEuclideanCLM_apply, real_inner_self_eq_norm_sq,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)), one_smul, sub_self]

theorem secantProjMatrix_toEuclideanCLM_of_inner_eq_zero {v x : EuclideanSpace ℝ ι}
    (hvx : ⟪v, x⟫ = 0) : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v) x = x := by
  rw [secantProjMatrix_toEuclideanCLM_apply, hvx, zero_div, zero_smul, sub_zero]

theorem secantProjMatrix_mul_self (v : EuclideanSpace ℝ ι) :
    secantProjMatrix v * secantProjMatrix v = secantProjMatrix v := by
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [map_mul]
  change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v) x) =
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v) x
  by_cases hv : v = 0
  · subst hv; simp
  · conv_lhs => arg 2; rw [secantProjMatrix_toEuclideanCLM_apply]
    rw [map_sub, map_smul, secantProjMatrix_toEuclideanCLM_self hv, smul_zero, sub_zero]

/-- The orthogonal projection matrix `secantProjMatrix v` has Euclidean operator norm at most
`1` for every `v` (including `v = 0`). -/
theorem norm_secantProjMatrix_toEuclideanCLM_le_one (v : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, secantProjMatrix_toEuclideanCLM_apply]
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      (real_inner_comm x v).symm,
      show ‖x‖ ^ 2 - 2 * ((⟪v, x⟫ / ‖v‖ ^ 2) * ⟪v, x⟫) + (⟪v, x⟫ / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 =
        ‖x‖ ^ 2 - ⟪v, x⟫ ^ 2 / ‖v‖ ^ 2 by field_simp [hnv]; ring]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))

open scoped Matrix.Norms.L2Operator in
theorem l2_opNorm_secantProjMatrix_le_one (v : EuclideanSpace ℝ ι) : ‖secantProjMatrix v‖ ≤ 1 := by
  simpa only [← Matrix.l2_opNorm_toEuclideanCLM] using norm_secantProjMatrix_toEuclideanCLM_le_one v

section HOSUUpdate

variable {p : ℕ}

/-- **Higher-Order Secant Update (HOSU)**: given a prior `p`-tensor `T₀`, a target tensor
`Ttilde` encoding the secant condition along `s`, a positive-definite weight matrix `W`, and a
nonzero step `s`, produces the minimal weighted-Frobenius modification of `T₀` matching
`Ttilde.curryLeft s`. -/
noncomputable def hosuUpdate
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (W : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ :=
  Ttilde + weightedTensor (weightedTensor (T₀ - Ttilde) W)
    (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s) * W⁻¹)

theorem hosuUpdate_def
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (W : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) :
    hosuUpdate T₀ Ttilde W s = Ttilde + weightedTensor (weightedTensor (T₀ - Ttilde) W)
      (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s) * W⁻¹) := rfl

@[simp, grind =] theorem hosuUpdate_self
    (T₀ : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (W : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) : hosuUpdate T₀ T₀ W s = T₀ := by
  simp [hosuUpdate_def]

theorem hosuUpdate_sub_eq
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (W : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) :
    hosuUpdate T₀ Ttilde W s - Ttilde = weightedTensor (weightedTensor (T₀ - Ttilde) W)
      (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s) * W⁻¹) := by
  simp [hosuUpdate_def]

theorem weightedTensor_hosuUpdate_sub
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (s : EuclideanSpace ℝ ι) :
    weightedTensor (hosuUpdate T₀ Ttilde W s - Ttilde) W =
      weightedTensor (weightedTensor (T₀ - Ttilde) W)
        (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s)) := by
  rw [hosuUpdate_sub_eq, weightedTensor_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit), Matrix.mul_one]

theorem weightedTensor_hosuUpdate_sub_self
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (s : EuclideanSpace ℝ ι) :
    weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W =
      weightedTensor (weightedTensor (T₀ - Ttilde) W)
        (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s)) -
      weightedTensor (T₀ - Ttilde) W := by
  rw [show hosuUpdate T₀ Ttilde W s - T₀ = (hosuUpdate T₀ Ttilde W s - Ttilde) - (T₀ - Ttilde)
    by abel, weightedTensor_sub, weightedTensor_hosuUpdate_sub T₀ Ttilde hW s]

/-- `hosuUpdate` preserves symmetry whenever `T₀` and `Ttilde` are symmetric. -/
theorem isSymmetricTensor_hosuUpdate
    {T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ}
    (hT₀ : IsSymmetricTensor T₀) (hTtilde : IsSymmetricTensor Ttilde)
    (W : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) : IsSymmetricTensor (hosuUpdate T₀ Ttilde W s) :=
  hTtilde.add (((hT₀.sub hTtilde).weightedTensor W).weightedTensor _)

/-- **Scale invariance of HOSU** (Welzel 2024): scaling `s` by any nonzero `α`
leaves `hosuUpdate` unchanged. -/
theorem hosuUpdate_smul
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    (W : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) {α : ℝ} (hα : α ≠ 0) :
    hosuUpdate T₀ Ttilde W (α • s) = hosuUpdate T₀ Ttilde W s := by
  simp only [hosuUpdate_def, map_smul, secantProjMatrix_smul _ hα]

/-- **Higher-order secant equation**: for `p + 1 ≥ 1`, `W.PosDef`, and `s ≠ 0`,
`(hosuUpdate T₀ Ttilde W s).curryLeft s = Ttilde.curryLeft s`. -/
theorem hosuUpdate_curryLeft_self
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) {s : EuclideanSpace ℝ ι} (hs : s ≠ 0) :
    (hosuUpdate T₀ Ttilde W s).curryLeft s = Ttilde.curryLeft s := by
  have hmul : W * W⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit)
  have hv_ne : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s ≠ 0 := fun h0 ↦ hs <| by
    have hcomp : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s) = s := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hmul,
        map_one]; rfl
    rw [h0, map_zero] at hcomp; exact hcomp.symm
  ext u
  rw [ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.curryLeft_apply,
    hosuUpdate_def, add_apply, weightedTensor_apply]
  have hzero : (weightedTensor (T₀ - Ttilde) W) (fun i ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s) * W⁻¹)
      (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ ι) s u i)) = 0 := by
    refine ContinuousMultilinearMap.map_coord_zero _ 0 ?_
    rw [Fin.cons_zero, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact secantProjMatrix_toEuclideanCLM_self hv_ne
  rw [hzero, add_zero]

/-- **Weighted operator-norm non-increase**: for `W.PosDef`,
`weightedOpNorm (hosuUpdate T₀ Ttilde W s - Ttilde) W ≤ weightedOpNorm (T₀ - Ttilde) W`. -/
theorem weightedOpNorm_hosuUpdate_sub_le
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (s : EuclideanSpace ℝ ι) :
    weightedOpNorm (hosuUpdate T₀ Ttilde W s - Ttilde) W ≤ weightedOpNorm (T₀ - Ttilde) W := by
  rw [weightedOpNorm_def, weightedTensor_hosuUpdate_sub T₀ Ttilde hW s, ← weightedOpNorm_def]
  calc weightedOpNorm (weightedTensor (T₀ - Ttilde) W)
          (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s))
      ≤ ‖weightedTensor (T₀ - Ttilde) W‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
          (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s))‖ ^ p :=
        weightedOpNorm_le_opNorm_mul_toEuclideanCLM_pow _ _
    _ ≤ ‖weightedTensor (T₀ - Ttilde) W‖ * (1 : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_secantProjMatrix_toEuclideanCLM_le_one _) p)
          (norm_nonneg _)
    _ = weightedOpNorm (T₀ - Ttilde) W := by simp [weightedOpNorm_def]

/-- **Condition-number operator-norm bound for HOSU**: for `[Nonempty ι]` and `W.PosDef`,
`‖hosuUpdate T₀ Ttilde W s - Ttilde‖ ≤ (λ_max(W) / λ_min(W))^p * ‖T₀ - Ttilde‖`. -/
theorem opNorm_hosuUpdate_sub_le_cond_pow [Nonempty ι]
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ ι) ℝ)
    {W : Matrix ι ι ℝ} (hW : W.PosDef) (s : EuclideanSpace ℝ ι) :
    ‖hosuUpdate T₀ Ttilde W s - Ttilde‖ ≤
      (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) ^ p * ‖T₀ - Ttilde‖ :=
  opNorm_le_cond_pow_mul_of_weightedOpNorm_le hW (weightedOpNorm_hosuUpdate_sub_le T₀ Ttilde hW s)

/-- **Weighted Frobenius Pythagorean identity for HOSU** (Welzel 2024):
for any symmetric tensor `T` satisfying the secant condition `T.curryLeft s = Ttilde.curryLeft s`,
`‖(T - T₀)[W]‖_F^2 = ‖(hosuUpdate T₀ Ttilde W s - T₀)[W]‖_F^2 +
  ‖(T - hosuUpdate T₀ Ttilde W s)[W]‖_F^2`. -/
theorem tensorFrobNorm_weighted_hosuUpdate_pythagoras
    {T₀ Ttilde T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ EuclideanSpace ℝ ι) ℝ}
    {W : Matrix ι ι ℝ} (hW : W.PosDef) {s : EuclideanSpace ℝ ι} (hs : s ≠ 0)
    (hT₀ : IsSymmetricTensor T₀) (hTtilde : IsSymmetricTensor Ttilde)
    (hT : IsSymmetricTensor T) (hsec : T.curryLeft s = Ttilde.curryLeft s) :
    tensorFrobNorm (weightedTensor (T - T₀) W) ^ 2 =
      tensorFrobNorm (weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W) ^ 2 +
        tensorFrobNorm (weightedTensor (T - hosuUpdate T₀ Ttilde W s) W) ^ 2 := by
  let Tplus := hosuUpdate T₀ Ttilde W s
  let A := weightedTensor (Tplus - T₀) W; let B := weightedTensor (T - Tplus) W
  rw [show weightedTensor (T - T₀) W = A + B by rw [← weightedTensor_add]; congr 1; abel]
  refine sq_tensorFrobNorm_add_of_inner_eq_zero ?_
  let v : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W⁻¹ s
  have hmul : W * W⁻¹ = 1 :=
    Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit)
  have hWv : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W v = s := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hmul,
      map_one]; rfl
  have hv_ne : v ≠ 0 := fun h0 ↦ hs <| by rw [← hWv, h0, map_zero]
  let e₀ : EuclideanSpace ℝ ι := ‖v‖⁻¹ • v
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have horth_e₀ : Orthonormal ℝ ((↑) : ({e₀} : Set (EuclideanSpace ℝ ι)) → EuclideanSpace ℝ ι) :=
    orthonormal_iff_ite.mpr fun x y ↦ by
      have heq : x = y := Subtype.ext (x.property.trans y.property.symm); subst heq
      simp only [↓reduceIte, real_inner_self_eq_norm_sq]; rw [x.property, he₀_norm, one_pow]
  obtain ⟨u, b, hsub, hb⟩ := horth_e₀.exists_orthonormalBasis_extension
  let j₀ : u := ⟨e₀, hsub (Set.mem_singleton e₀)⟩
  have hb_j₀ : b j₀ = e₀ := by simp [hb, j₀]
  have hB_symm : IsSymmetricTensor B :=
    (hT.sub (isSymmetricTensor_hosuUpdate hT₀ hTtilde W s)).weightedTensor W
  have hB_curry : B.curryLeft v = 0 := by
    ext m
    have hcons : (fun i : Fin (p + 1) ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W
          (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ ι) v m i)) =
        Fin.cons (α := fun _ ↦ EuclideanSpace ℝ ι) s
          (fun i : Fin p ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W (m i)) := by
      ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; simp [hWv]
    change (weightedTensor (T - Tplus) W) (Fin.cons v m) = 0
    rw [weightedTensor_apply, hcons, sub_apply,
      ← ContinuousMultilinearMap.curryLeft_apply T s,
      ← ContinuousMultilinearMap.curryLeft_apply Tplus s, hsec,
      hosuUpdate_curryLeft_self T₀ Ttilde hW hs, sub_self]
  rw [tensorFrobInner_eq_sum_onb b A B]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  by_cases hf : ∃ r : Fin (p + 1), f r = j₀
  · obtain ⟨r, hr⟩ := hf
    rw [hB_symm.apply_eq_zero_of_curryLeft_eq_zero hB_curry (b ∘ f) r (‖v‖⁻¹)
      (by simp [hr, hb_j₀]; rfl), mul_zero]
  · push Not at hf
    have hproj : ∀ r : Fin (p + 1),
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v) (b (f r)) = b (f r) := fun r ↦
      secantProjMatrix_toEuclideanCLM_of_inner_eq_zero <| by
        have horth : ⟪b j₀, b (f r)⟫ = 0 := b.orthonormal.2 (hf r).symm
        rw [hb_j₀] at horth; change ⟪‖v‖⁻¹ • v, b (f r)⟫ = 0 at horth; rw [inner_smul_left] at horth
        exact (mul_eq_zero.mp (by simpa using horth)).resolve_left
          (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne))
    have hAr : A (b ∘ f) = 0 := by
      change (weightedTensor (Tplus - T₀) W) (b ∘ f) = 0
      rw [weightedTensor_hosuUpdate_sub_self T₀ Ttilde hW s]
      simp only [sub_apply, weightedTensor_apply, Function.comp_def]
      change ((T₀ - Ttilde) fun i ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix v) (b (f i)))) -
        ((T₀ - Ttilde) fun i ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) W (b (f i))) = 0
      simp_rw [hproj, sub_self]
    rw [hAr, zero_mul]

/-- **HOSU least-change Frobenius inequality**: among all symmetric tensors `T` satisfying
`T.curryLeft s = Ttilde.curryLeft s`, `hosuUpdate T₀ Ttilde W s` minimizes
`tensorFrobNorm (weightedTensor (T - T₀) W)`. -/
theorem tensorFrobNorm_weighted_hosuUpdate_le
    {T₀ Ttilde T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ EuclideanSpace ℝ ι) ℝ}
    {W : Matrix ι ι ℝ} (hW : W.PosDef) {s : EuclideanSpace ℝ ι} (hs : s ≠ 0)
    (hT₀ : IsSymmetricTensor T₀) (hTtilde : IsSymmetricTensor Ttilde)
    (hT : IsSymmetricTensor T) (hsec : T.curryLeft s = Ttilde.curryLeft s) :
    tensorFrobNorm (weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W) ≤
      tensorFrobNorm (weightedTensor (T - T₀) W) := by
  have hpyth := tensorFrobNorm_weighted_hosuUpdate_pythagoras hW hs hT₀ hTtilde hT hsec
  refine (sq_le_sq₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)).mp ?_
  linarith [sq_nonneg (tensorFrobNorm (weightedTensor (T - hosuUpdate T₀ Ttilde W s) W))]

/-- **Uniqueness of the HOSU Frobenius minimizer**: equality holds in the least-change inequality
iff `T = hosuUpdate T₀ Ttilde W s`. -/
theorem tensorFrobNorm_weighted_hosuUpdate_eq_iff
    {T₀ Ttilde T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ EuclideanSpace ℝ ι) ℝ}
    {W : Matrix ι ι ℝ} (hW : W.PosDef) {s : EuclideanSpace ℝ ι} (hs : s ≠ 0)
    (hT₀ : IsSymmetricTensor T₀) (hTtilde : IsSymmetricTensor Ttilde)
    (hT : IsSymmetricTensor T) (hsec : T.curryLeft s = Ttilde.curryLeft s) :
    tensorFrobNorm (weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W) =
        tensorFrobNorm (weightedTensor (T - T₀) W) ↔
      T = hosuUpdate T₀ Ttilde W s := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := tensorFrobNorm_weighted_hosuUpdate_pythagoras hW hs hT₀ hTtilde hT hsec
  have hsq : tensorFrobNorm (weightedTensor (T - hosuUpdate T₀ Ttilde W s) W) ^ 2 = 0 := by
    rw [heq] at hpyth; linarith
  have hzero : weightedTensor (T - hosuUpdate T₀ Ttilde W s) W = 0 :=
    (tensorFrobNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hsq)
  exact sub_eq_zero.mp <| by
    calc T - hosuUpdate T₀ Ttilde W s
        = weightedTensor (weightedTensor (T - hosuUpdate T₀ Ttilde W s) W) W⁻¹ :=
          (weightedTensor_inv_cancel _ hW.isUnit).symm
      _ = 0 := by rw [hzero, weightedTensor_zero]

/-- **Combined HOSU Frobenius least-change optimality and uniqueness**, following Welzel (2024). -/
theorem tensorFrobNorm_weighted_hosuUpdate_le_and_unique
    {T₀ Ttilde T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ EuclideanSpace ℝ ι) ℝ}
    {W : Matrix ι ι ℝ} (hW : W.PosDef) {s : EuclideanSpace ℝ ι} (hs : s ≠ 0)
    (hT₀ : IsSymmetricTensor T₀) (hTtilde : IsSymmetricTensor Ttilde)
    (hT : IsSymmetricTensor T) (hsec : T.curryLeft s = Ttilde.curryLeft s) :
    tensorFrobNorm (weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W) ≤
        tensorFrobNorm (weightedTensor (T - T₀) W) ∧
      (tensorFrobNorm (weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W) =
          tensorFrobNorm (weightedTensor (T - T₀) W) ↔
        T = hosuUpdate T₀ Ttilde W s) :=
  ⟨tensorFrobNorm_weighted_hosuUpdate_le hW hs hT₀ hTtilde hT hsec,
    tensorFrobNorm_weighted_hosuUpdate_eq_iff hW hs hT₀ hTtilde hT hsec⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma cmm_fin_two_sub_smul
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ)
    (u w s : EuclideanSpace ℝ ι) (a b : ℝ) :
    A ![u - a • s, w - b • s] =
      A ![u, w] - a * A ![s, w] - b * A ![u, s] + (a * b) * A ![s, s] := by
  have hfst : ∀ x₁ x₂ y : EuclideanSpace ℝ ι, ∀ c : ℝ,
      A ![x₁ - c • x₂, y] = A ![x₁, y] - c * A ![x₂, y] := fun x₁ x₂ y c ↦ by
    rw [show ![x₁ - c • x₂, y] = Function.update ![x₁, y] 0 (x₁ - c • x₂) from
          funext fun i ↦ by fin_cases i <;> rfl, A.map_update_sub,
      show Function.update ![x₁, y] 0 x₁ = ![x₁, y] from funext fun i ↦ by fin_cases i <;> rfl,
      show Function.update ![x₁, y] 0 (c • x₂) = Function.update ![x₂, y] 0 (c • x₂) from
          funext fun i ↦ by fin_cases i <;> rfl, A.map_update_smul,
      show Function.update ![x₂, y] 0 x₂ = ![x₂, y] from funext fun i ↦ by fin_cases i <;> rfl,
      smul_eq_mul]
  have hsnd : ∀ x y₁ y₂ : EuclideanSpace ℝ ι, ∀ c : ℝ,
      A ![x, y₁ - c • y₂] = A ![x, y₁] - c * A ![x, y₂] := fun x y₁ y₂ c ↦ by
    rw [show ![x, y₁ - c • y₂] = Function.update ![x, y₁] 1 (y₁ - c • y₂) from
          funext fun i ↦ by fin_cases i <;> rfl, A.map_update_sub,
      show Function.update ![x, y₁] 1 y₁ = ![x, y₁] from funext fun i ↦ by fin_cases i <;> rfl,
      show Function.update ![x, y₁] 1 (c • y₂) = Function.update ![x, y₂] 1 (c • y₂) from
          funext fun i ↦ by fin_cases i <;> rfl, A.map_update_smul,
      show Function.update ![x, y₂] 1 y₂ = ![x, y₂] from funext fun i ↦ by fin_cases i <;> rfl,
      smul_eq_mul]
  rw [hfst u s (w - b • s) a, hsnd u w s b, hsnd s w s b]; ring

/-- **PSB scalar-form specialization (`p = 2`, `W = 1`)**: for `W = 1`, `hosuUpdate` reduces
pointwise to the two-term symmetric Powell–Symmetric–Broyden rank-2 correction. -/
theorem hosuUpdate_fin_two_one_apply
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ)
    (s u w : EuclideanSpace ℝ ι) :
    hosuUpdate T₀ Ttilde 1 s ![u, w] = T₀ ![u, w] +
      (⟪s, u⟫ / ‖s‖ ^ 2) * (Ttilde ![s, w] - T₀ ![s, w]) +
      (⟪s, w⟫ / ‖s‖ ^ 2) * (Ttilde ![u, s] - T₀ ![u, s]) -
      (⟪s, u⟫ * ⟪s, w⟫ / ‖s‖ ^ 4) * (Ttilde ![s, s] - T₀ ![s, s]) := by
  rw [hosuUpdate_def, add_apply, weightedTensor_one, weightedTensor_apply]
  have hproj_id : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹ s) *
        (1 : Matrix ι ι ℝ)⁻¹) = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (secantProjMatrix s) := by
    rw [inv_one, mul_one, map_one]; rfl
  have hvec : (fun i : Fin 2 ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (secantProjMatrix (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹ s) *
        (1 : Matrix ι ι ℝ)⁻¹) (![u, w] i)) =
      ![u - (⟪s, u⟫ / ‖s‖ ^ 2) • s, w - (⟪s, w⟫ / ‖s‖ ^ 2) • s] := funext fun i ↦ by
    rw [hproj_id]; fin_cases i
    · exact secantProjMatrix_toEuclideanCLM_apply s u
    · exact secantProjMatrix_toEuclideanCLM_apply s w
  rw [hvec, cmm_fin_two_sub_smul]; simp only [sub_apply]
  rw [div_mul_div_comm, show (‖s‖ ^ 2) * (‖s‖ ^ 2) = ‖s‖ ^ 4 by ring]; ring

/-- **Classical `p = 2` Powell–Symmetric–Broyden (PSB) matrix update**: when `T₀` is induced by a
symmetric matrix `B₀` (`T₀ ![u, w] = ⟪u, B₀ w⟫`) and `Ttilde` satisfies the secant conditions
`Ttilde ![s, w] = ⟪y, w⟫` and `Ttilde ![u, s] = ⟪u, y⟫`, `hosuUpdate T₀ Ttilde 1 s` equals the
bilinear form of `B₀ + ‖s‖⁻² (r sᵀ + s rᵀ) - (⟪r, s⟫ / ‖s‖⁴) s sᵀ` with `r = y - B₀ s`. -/
theorem hosuUpdate_fin_two_psb
    {B₀ : Matrix ι ι ℝ} (hB₀ : B₀.IsSymm)
    (T₀ Ttilde : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ)
    (s y u w : EuclideanSpace ℝ ι)
    (hT₀ : ∀ x₁ x₂, T₀ ![x₁, x₂] = ⟪x₁, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ x₂⟫)
    (hTtilde_l : ∀ x₂, Ttilde ![s, x₂] = ⟪y, x₂⟫)
    (hTtilde_r : ∀ x₁, Ttilde ![x₁, s] = ⟪x₁, y⟫) :
    let r : EuclideanSpace ℝ ι := y - Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ s
    let B_psb : Matrix ι ι ℝ :=
      B₀ + (‖s‖ ^ 2)⁻¹ • (Matrix.vecMulVec r.ofLp s.ofLp + Matrix.vecMulVec s.ofLp r.ofLp) -
        (⟪r, s⟫ / ‖s‖ ^ 4) • Matrix.vecMulVec s.ofLp s.ofLp
    hosuUpdate T₀ Ttilde 1 s ![u, w] = ⟪u, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B_psb w⟫ := by
  dsimp only; set r : EuclideanSpace ℝ ι := y - Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ s
  have hdot : ∀ a b : EuclideanSpace ℝ ι, a.ofLp ⬝ᵥ b.ofLp = ⟪a, b⟫ := fun a b ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hsymm : ∀ a b : EuclideanSpace ℝ ι,
      ⟪a, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ b⟫ =
        ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ a, b⟫ := fun a b ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, hB₀.eq]
  have hBr : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (B₀ + (‖s‖ ^ 2)⁻¹ • (Matrix.vecMulVec r.ofLp s.ofLp + Matrix.vecMulVec s.ofLp r.ofLp) -
        (⟪r, s⟫ / ‖s‖ ^ 4) • Matrix.vecMulVec s.ofLp s.ofLp) w =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ w +
        (‖s‖ ^ 2)⁻¹ • (⟪s, w⟫ • r + ⟪r, w⟫ • s) - (⟪r, s⟫ / ‖s‖ ^ 4) • (⟪s, w⟫ • s) := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul, op_smul_eq_smul,
      hdot s w, hdot r w]; simp
  rw [hBr, inner_sub_right, inner_add_right, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_smul_right,
    hosuUpdate_fin_two_one_apply, hT₀ u w, hTtilde_l w, hT₀ s w, hTtilde_r u, hT₀ u s,
    hTtilde_l s, hT₀ s s, hsymm s w, hsymm s s,
    ← inner_sub_left y (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ s) w,
    ← inner_sub_right u y (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ s),
    ← inner_sub_left y (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ s) s, real_inner_comm s u]
  change ⟪u, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ w⟫ + ⟪s, u⟫ / ‖s‖ ^ 2 * ⟪r, w⟫ +
      ⟪s, w⟫ / ‖s‖ ^ 2 * ⟪u, r⟫ - ⟪s, u⟫ * ⟪s, w⟫ / ‖s‖ ^ 4 * ⟪r, s⟫ =
    ⟪u, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B₀ w⟫ +
      (‖s‖ ^ 2)⁻¹ * (⟪s, w⟫ * ⟪u, r⟫ + ⟪r, w⟫ * ⟪s, u⟫) -
      ⟪r, s⟫ / ‖s‖ ^ 4 * (⟪s, w⟫ * ⟪s, u⟫)
  simp only [div_eq_mul_inv]; ring

end HOSUUpdate

end SecantProjectionAndHOSU

/-! ### Section 5: Nontrivial `Fin 2` Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Bilinear `2`-tensor on `EuclideanSpace ℝ ι` associated to a matrix `M : Matrix ι ι ℝ`,
given by `(v₀, v₁) ↦ ⟪v₀, M v₁⟫`. -/
noncomputable def bilinearTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ ⟪v 0, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M (v 1)⟫
      map_update_add' := fun v i x y ↦ by fin_cases i <;> simp [inner_add_left, inner_add_right]
      map_update_smul' := fun v i c x ↦ by
        fin_cases i <;> simp [inner_smul_left, inner_smul_right] }
    ‖M‖ fun v ↦ by
      rw [Real.norm_eq_abs, Fin.prod_univ_two]
      calc |⟪v 0, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M (v 1)⟫|
          = ‖⟪v 0, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M (v 1)⟫‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v 0‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M (v 1)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v 0‖ * (‖M‖ * ‖v 1‖) := by
            gcongr; simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M).le_opNorm (v 1)
        _ = ‖M‖ * (‖v 0‖ * ‖v 1‖) := by ring

@[simp, grind =] theorem bilinearTensor_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : Fin 2 → EuclideanSpace ℝ ι) :
    bilinearTensor M v = ⟪v 0, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M (v 1)⟫ := rfl

theorem bilinearTensor_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : Matrix ι ι ℝ) :
    bilinearTensor M₁ - bilinearTensor M₂ = bilinearTensor (M₁ - M₂) := by
  ext v; simp [map_sub, inner_sub_right]

theorem weightedTensor_bilinearTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M A : Matrix ι ι ℝ) : weightedTensor (bilinearTensor M) A = bilinearTensor (Aᵀ * M * A) := by
  ext v
  rw [weightedTensor_apply, bilinearTensor_apply, bilinearTensor_apply,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, map_mul, map_mul]; rfl

theorem norm_bilinearTensor {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ‖bilinearTensor M‖ = ‖M‖ := by
  refine le_antisymm (MultilinearMap.mkContinuous_norm_le _ (norm_nonneg M) _) ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  set y : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M x
  by_cases hy : y = 0
  · change ‖y‖ ≤ _; rw [hy, norm_zero]; positivity
  · let u : EuclideanSpace ℝ ι := ‖y‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    have huy : ⟪u, y⟫ = ‖y‖ := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq]
      simp [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    have hbd := (bilinearTensor M).le_opNorm ![u, x]
    rw [bilinearTensor_apply, Real.norm_eq_abs] at hbd
    calc ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M x‖ = ‖y‖ := rfl
      _ = |⟪u, y⟫| := by rw [huy, abs_of_nonneg (norm_nonneg y)]
      _ ≤ ‖bilinearTensor M‖ * ∏ i : Fin 2, ‖![u, x] i‖ := hbd
      _ = ‖bilinearTensor M‖ * ‖x‖ := by simp [hu_norm, Fin.prod_univ_two]

theorem isSymmetricTensor_bilinearTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) : IsSymmetricTensor (bilinearTensor M) := fun σ v ↦ by
  have hsymm : ∀ a b : EuclideanSpace ℝ ι, ⟪a, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M b⟫ =
      ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M a, b⟫ := fun a b ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  rcases h01 (σ 0) with h0 | h0 <;> rcases h01 (σ 1) with h1 | h1
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  · simp [Function.comp_def, h0, h1]
  · simp only [Function.comp_def, bilinearTensor_apply, h0, h1]; rw [hsymm, real_inner_comm]
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

theorem sq_tensorFrobNorm_bilinearTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : tensorFrobNorm (bilinearTensor M) ^ 2 = ∑ i : ι, ∑ j : ι, M i j ^ 2 := by
  rw [sq_tensorFrobNorm, tensorFrobInner_def]
  let e : (Fin 2 → ι) ≃ ι × ι :=
    { toFun := fun f ↦ (f 0, f 1), invFun := fun p i ↦ if i = 0 then p.1 else p.2,
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl,
      right_inv := fun p ↦ by ext <;> rfl }
  have hterm : ∀ f : Fin 2 → ι, (bilinearTensor M fun r ↦ EuclideanSpace.single (f r) 1) *
      (bilinearTensor M fun r ↦ EuclideanSpace.single (f r) 1) = M (e f).1 (e f).2 ^ 2 := fun f ↦ by
    have hev : (bilinearTensor M fun r ↦ EuclideanSpace.single (f r) 1) = M (f 0) (f 1) := by
      rw [bilinearTensor_apply, EuclideanSpace.inner_single_left, Matrix.ofLp_toEuclideanCLM]
      simp [EuclideanSpace.single]
    rw [hev, sq]; rfl
  simp_rw [hterm]
  rw [Fintype.sum_equiv e _ (fun p ↦ M p.1 p.2 ^ 2) (fun _ ↦ rfl), Fintype.sum_prod_type]

private lemma fin_two_l2_opNorm_eq_trace {a b d : ℝ} (htr : 0 ≤ a + d)
    (hdet : a * d - b * b = 0) : ‖Matrix.of ![![a, b], ![b, d]]‖ = a + d := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, d]]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hH := Matrix.isHermitian_iff_isSymm.mpr hM
  have hMtr : M.trace = a + d := by simp [M, Matrix.trace_fin_two]
  have hMdet : M.det = 0 := by simp [M, Matrix.det_fin_two, hdet]
  rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue,
    Matrix.minEigenvalue_fin_two_of_isSymm hM, Matrix.maxEigenvalue_fin_two_of_isSymm hM,
    hMdet, mul_zero, sub_zero, Real.sqrt_sq (hMtr ▸ htr), sub_self, zero_div, abs_zero,
    show (M.trace + M.trace) / 2 = M.trace by ring, abs_of_nonneg (hMtr ▸ htr),
    max_eq_right (hMtr ▸ htr), hMtr]

private lemma fin_two_posDef_of_bisymm {a c : ℝ} (hc : 0 ≤ c) (hca : c < a) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![c, a]]
    ∃ hW : W.PosDef, hW.isHermitian.minEigenvalue = a - c ∧
      hW.isHermitian.maxEigenvalue = a + c := by
  dsimp only; set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, c], ![c, a]]
  have hWs : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hH := Matrix.isHermitian_iff_isSymm.mpr hWs
  have htr : W.trace = 2 * a := by simp [W, Matrix.trace_fin_two]; ring
  have hdet : W.det = a ^ 2 - c ^ 2 := by simp [W, Matrix.det_fin_two]; ring
  have hdisc : W.trace ^ 2 - 4 * W.det = (2 * c) ^ 2 := by rw [htr, hdet]; ring
  exact ⟨hH.posDef_iff_minEigenvalue_pos.mpr <| by
      rw [Matrix.minEigenvalue_fin_two_of_isSymm hWs, hdisc, Real.sqrt_sq (by linarith), htr]
      linarith,
    by rw [Matrix.minEigenvalue_fin_two_of_isSymm hWs, hdisc, Real.sqrt_sq (by linarith), htr]
       ring,
    by rw [Matrix.maxEigenvalue_fin_two_of_isSymm hWs, hdisc, Real.sqrt_sq (by linarith), htr]
       ring⟩

/-- **Nontrivial HOSU contraction and Frobenius optimality witness on `Fin 2`**: for
`W = ![![2, 1], ![1, 2]]`, non-axis `s = ![1, 2]`, and nonzero symmetric `2`-tensors `T₀`, `Ttilde`,
`hosuUpdate T₀ Ttilde W s` preserves symmetry, satisfies `.curryLeft s = Ttilde.curryLeft s`,
strictly contracts `weightedOpNorm` (`1 < 5`), and satisfies the exact Pythagoras identity
`25 = 24 + 1` and strict Frobenius optimality against `Ttilde`. -/
theorem weightedSecant_hosuUpdate_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let T₀ := bilinearTensor (Matrix.of ![![(1 : ℝ), 0], ![0, 2]])
    let Ttilde := bilinearTensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    ∃ _hW : W.PosDef,
      W 0 1 ≠ 0 ∧ s.ofLp 0 ≠ 0 ∧ s.ofLp 1 ≠ 0 ∧ T₀ ≠ 0 ∧ Ttilde ≠ 0 ∧
      IsSymmetricTensor (hosuUpdate T₀ Ttilde W s) ∧
      (hosuUpdate T₀ Ttilde W s).curryLeft s = Ttilde.curryLeft s ∧
      weightedOpNorm (hosuUpdate T₀ Ttilde W s - Ttilde) W = 1 ∧
      weightedOpNorm (T₀ - Ttilde) W = 5 ∧
      weightedOpNorm (hosuUpdate T₀ Ttilde W s - Ttilde) W < weightedOpNorm (T₀ - Ttilde) W ∧
      tensorFrobNorm (weightedTensor (Ttilde - T₀) W) ^ 2 =
        tensorFrobNorm (weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W) ^ 2 +
          tensorFrobNorm (weightedTensor (Ttilde - hosuUpdate T₀ Ttilde W s) W) ^ 2 ∧
      tensorFrobNorm (weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W) <
        tensorFrobNorm (weightedTensor (Ttilde - T₀) W) := by
  dsimp only; set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  set M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  set T₀ := bilinearTensor M₀; set Ttilde := bilinearTensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  obtain ⟨hW, -, -⟩ := fin_two_posDef_of_bisymm (a := 2) (c := 1) (by norm_num) (by norm_num)
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h0; simp [s] at this
  have hT₀ : IsSymmetricTensor T₀ :=
    isSymmetricTensor_bilinearTensor (by ext i j; fin_cases i <;> fin_cases j <;> simp [M₀])
  have hTt : IsSymmetricTensor Ttilde :=
    isSymmetricTensor_bilinearTensor (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hT₀_ne : T₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun T : ContinuousMultilinearMap ℝ _ ℝ ↦
      T ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1]) h0
    simp [T₀, M₀, EuclideanSpace.inner_single_left, EuclideanSpace.single] at this
  have hTt_ne : Ttilde ≠ 0 := fun h0 ↦ by
    have := congrArg (fun T : ContinuousMultilinearMap ℝ _ ℝ ↦
      T ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1]) h0
    simp [Ttilde] at this
  let Winv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2 / 3, -1 / 3], ![-1 / 3, 2 / 3]]
  have hWinv_eq : W⁻¹ = Winv := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Winv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hv_eq : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W⁻¹ s =
      EuclideanSpace.single (1 : Fin 2) 1 := by
    apply WithLp.ofLp_injective 2; rw [Matrix.ofLp_toEuclideanCLM, hWinv_eq]
    ext i; fin_cases i <;> simp [Winv, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  have hP₀ : secantProjMatrix (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) W⁻¹ s) = P₀ := by
    rw [hv_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [secantProjMatrix_apply, P₀]
  let A_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 4]]
  let B_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  have hw_sub : weightedTensor (T₀ - Ttilde) W = bilinearTensor A_mat := by
    rw [show T₀ - Ttilde = bilinearTensor (M₀ - 1) from bilinearTensor_sub M₀ 1,
      weightedTensor_bilinearTensor, show Wᵀ * (M₀ - 1) * W = A_mat by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [W, M₀, A_mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num]
  have hB_mat : P₀ᵀ * A_mat * P₀ = B_mat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₀, A_mat, B_mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hw_upd : weightedTensor (hosuUpdate T₀ Ttilde W s - Ttilde) W = bilinearTensor B_mat := by
    rw [weightedTensor_hosuUpdate_sub T₀ Ttilde hW s, hP₀, hw_sub,
      weightedTensor_bilinearTensor, hB_mat]
  have hw_diff : weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W =
      bilinearTensor (B_mat - A_mat) := by
    rw [weightedTensor_hosuUpdate_sub_self T₀ Ttilde hW s, hP₀, hw_sub,
      weightedTensor_bilinearTensor, hB_mat, bilinearTensor_sub]
  have hnorm_sub : weightedOpNorm (T₀ - Ttilde) W = 5 := by
    rw [weightedOpNorm_def, hw_sub, norm_bilinearTensor,
      fin_two_l2_opNorm_eq_trace (a := 1) (b := 2) (d := 4) (by norm_num) (by norm_num)]; norm_num
  have hnorm_upd : weightedOpNorm (hosuUpdate T₀ Ttilde W s - Ttilde) W = 1 := by
    rw [weightedOpNorm_def, hw_upd, norm_bilinearTensor,
      fin_two_l2_opNorm_eq_trace (a := 1) (b := 0) (d := 0) (by norm_num) (by norm_num)]; norm_num
  have hfrob_sub : tensorFrobNorm (weightedTensor (Ttilde - T₀) W) ^ 2 = 25 := by
    rw [show Ttilde - T₀ = -(T₀ - Ttilde) by abel, weightedTensor_neg, tensorFrobNorm_neg,
      hw_sub, sq_tensorFrobNorm_bilinearTensor, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A_mat]; norm_num
  have hfrob_upd : tensorFrobNorm (weightedTensor (hosuUpdate T₀ Ttilde W s - T₀) W) ^ 2 = 24 := by
    rw [hw_diff, sq_tensorFrobNorm_bilinearTensor, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [A_mat, B_mat]; norm_num
  refine ⟨hW, by simp [W], by simp, by simp, hT₀_ne, hTt_ne,
    isSymmetricTensor_hosuUpdate hT₀ hTt W s, hosuUpdate_curryLeft_self T₀ Ttilde hW hs_ne,
    hnorm_upd, hnorm_sub, by rw [hnorm_upd, hnorm_sub]; norm_num,
    tensorFrobNorm_weighted_hosuUpdate_pythagoras hW hs_ne hT₀ hTt hTt rfl,
    (sq_lt_sq₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)).mp
      (by rw [hfrob_upd, hfrob_sub]; norm_num)⟩

/-- **Sharp condition-number and eigenvalue-scaling witness on `Fin 2`**: on the non-diagonal
positive-definite matrix `W = ![![3 / 2, 1], ![1, 3 / 2]]` (`λ_min = 1 / 2`, `λ_max = 5 / 2`),
eigenvector-aligned symmetric `2`-tensors attain exact equality in both spectral norm bounds
and in `‖T₂‖ = (λ_max / λ_min) ^ 2 * ‖T₁‖` while `weightedOpNorm T₂ W = weightedOpNorm T₁ W`,
showing necessity of `minEigenvalue` / condition-number scaling. -/
theorem weightedOpNorm_sharp_cond_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 2, 1], ![1, 3 / 2]]
    let T₁ := bilinearTensor (Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]])
    let T₂ := bilinearTensor (Matrix.of ![![(25 / 2 : ℝ), -25 / 2], ![-25 / 2, 25 / 2]])
    let T₃ := bilinearTensor (Matrix.of ![![(1 / 2 : ℝ), -1 / 2], ![-1 / 2, 1 / 2]])
    ∃ hW : W.PosDef,
      W 0 1 ≠ 0 ∧ ‖T₁‖ = 1 ∧
      weightedOpNorm T₁ W = hW.isHermitian.maxEigenvalue ^ 2 * ‖T₁‖ ∧
      ‖T₁‖ < weightedOpNorm T₁ W ∧ ‖T₃‖ = 1 ∧
      weightedOpNorm T₃ W = hW.isHermitian.minEigenvalue ^ 2 * ‖T₃‖ ∧
      weightedOpNorm T₃ W < ‖T₃‖ ∧
      weightedOpNorm T₂ W = weightedOpNorm T₁ W ∧
      ‖T₂‖ = (hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue) ^ 2 * ‖T₁‖ ∧
      ‖T₁‖ < ‖T₂‖ := by
  dsimp only; set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 2, 1], ![1, 3 / 2]]
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]
  set M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![25 / 2, -25 / 2], ![-25 / 2, 25 / 2]]
  set M₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]]
  set T₁ := bilinearTensor M₁; set T₂ := bilinearTensor M₂; set T₃ := bilinearTensor M₃
  obtain ⟨hW, hmin, hmax⟩ :=
    fin_two_posDef_of_bisymm (a := 3 / 2) (c := 1) (by norm_num) (by norm_num)
  norm_num at hmin hmax
  have hnM₁ : ‖M₁‖ = 1 := by
    rw [fin_two_l2_opNorm_eq_trace (a := 1 / 2) (b := 1 / 2) (d := 1 / 2)
      (by norm_num) (by norm_num)]; norm_num
  have hnM₂ : ‖M₂‖ = 25 := by
    rw [fin_two_l2_opNorm_eq_trace (a := 25 / 2) (b := -25 / 2) (d := 25 / 2)
      (by norm_num) (by norm_num)]; norm_num
  have hnM₃ : ‖M₃‖ = 1 := by
    rw [fin_two_l2_opNorm_eq_trace (a := 1 / 2) (b := -1 / 2) (d := 1 / 2)
      (by norm_num) (by norm_num)]; norm_num
  have hnT₁ : ‖T₁‖ = 1 := (norm_bilinearTensor M₁).trans hnM₁
  have hnT₂ : ‖T₂‖ = 25 := (norm_bilinearTensor M₂).trans hnM₂
  have hnT₃ : ‖T₃‖ = 1 := (norm_bilinearTensor M₃).trans hnM₃
  have hwT₁ : weightedOpNorm T₁ W = 25 / 4 := by
    rw [weightedOpNorm_def, weightedTensor_bilinearTensor, show Wᵀ * M₁ * W = (25 / 4 : ℝ) • M₁ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, M₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      norm_bilinearTensor, norm_smul, hnM₁]; norm_num
  have hwT₂ : weightedOpNorm T₂ W = 25 / 4 := by
    rw [weightedOpNorm_def, weightedTensor_bilinearTensor, show Wᵀ * M₂ * W = (1 / 4 : ℝ) • M₂ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, M₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      norm_bilinearTensor, norm_smul, hnM₂]; norm_num
  have hwT₃ : weightedOpNorm T₃ W = 1 / 4 := by
    rw [weightedOpNorm_def, weightedTensor_bilinearTensor, show Wᵀ * M₃ * W = (1 / 4 : ℝ) • M₃ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, M₃, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      norm_bilinearTensor, norm_smul, hnM₃]; norm_num
  refine ⟨hW, by simp [W], hnT₁, by rw [hwT₁, hmax, hnT₁]; norm_num,
    by rw [hnT₁, hwT₁]; norm_num, hnT₃, by rw [hwT₃, hmin, hnT₃]; norm_num,
    by rw [hwT₃, hnT₃]; norm_num, hwT₂.trans hwT₁.symm,
    by rw [hnT₂, hmax, hmin, hnT₁]; norm_num, by rw [hnT₁, hnT₂]; norm_num⟩

/-- **Failure of weighted-norm domination without `PosDef`**: for the singular PSD matrix
`W = ![![1, 1], ![1, 1]]`, the nonzero symmetric `2`-tensor `T` associated to
`![![1, -1], ![-1, 1]]` satisfies `weightedTensor T W = 0` (`weightedOpNorm T W = 0`), yet
`‖T‖ = 2 > 0`, so no constant `C` satisfies `‖T‖ ≤ C * weightedOpNorm T W`. -/
theorem weightedOpNorm_not_posDef_failure_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let T := bilinearTensor (Matrix.of ![![(1 : ℝ), -1], ![-1, 1]])
    ¬ W.PosDef ∧ T ≠ 0 ∧ ‖T‖ = 2 ∧ weightedOpNorm T W = 0 ∧
      ∀ C : ℝ, ¬ (‖T‖ ≤ C * weightedOpNorm T W) := by
  dsimp only; set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
  set T := bilinearTensor M
  have hnotpd : ¬ W.PosDef := fun hpd ↦ by
    have hdet := hpd.det_pos; have : W.det = 0 := by simp [W, Matrix.det_fin_two]
    linarith
  have hnT : ‖T‖ = 2 := by
    rw [norm_bilinearTensor, fin_two_l2_opNorm_eq_trace (a := 1) (b := -1) (d := 1)
      (by norm_num) (by norm_num)]; norm_num
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hn0 : ‖T‖ = 0 := by rw [h0, norm_zero]
    linarith
  have hw0 : weightedOpNorm T W = 0 := by
    rw [weightedOpNorm_def, weightedTensor_bilinearTensor, show Wᵀ * M * W = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W, M, Matrix.mul_apply, Fin.sum_univ_two],
      norm_bilinearTensor, norm_zero]
  exact ⟨hnotpd, hT_ne, hnT, hw0, fun C hle ↦ by rw [hnT, hw0, mul_zero] at hle; linarith⟩

end Witnesses

end Optimization
