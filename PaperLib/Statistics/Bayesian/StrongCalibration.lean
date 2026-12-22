module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Quantile

/-!
# Strong Calibration of Multivariate Gaussian Approximations

This module develops the linear-algebraic and probabilistic theory of **strong calibration** for
possibly singular multivariate Gaussian approximations on finite-dimensional Euclidean spaces:

1. **Orthonormal-column congruences (`Matrix.IsOrthonormalCols`)**: building on
   `Matrix.IsOrthonormalCols` from `PaperLib.LinearAlgebra.TensorProduct.ModeProduct`, the
   projection identity `Qᵀ * Q = 1`, injectivity of `Q.toEuclideanLin`, and strict positive
   definiteness of congruences `Qᵀ * Σ * Q` when `Σ` is positive semidefinite and
   `LinearMap.ker Σ.toLin' ≤ LinearMap.ker Qᵀ.toLin'` (or `LinearMap.range Q.toLin' ≤
   LinearMap.range Σ.toLin'`).
2. **Orthonormal range–nullspace bases (`Matrix.IsRangeNullBasis`)**: decomposition of a symmetric
   matrix `Σ : Matrix p p ℝ` via complementary orthonormal bases `(R, N)` with `Rᵀ * R = 1`,
   `Nᵀ * N = 1`, `Rᵀ * N = 0`, `R * Rᵀ + N * Nᵀ = 1`, `Σ * N = 0`, and
   `LinearMap.ker Σ.toLin' ≤ LinearMap.ker Rᵀ.toLin'`; strict positive definiteness of `Rᵀ * Σ * R`,
   spectral reconstruction `R * (Rᵀ * Σ * R) * Rᵀ = Σ`, and spectral existence
   `Matrix.PosSemidef.exists_isRangeNullBasis` via `Matrix.IsHermitian.eigenvectorBasis`.
3. **Strong calibration (`ProbabilityTheory.IsStronglyCalibrated`)**: a predictor `(uBar, ΣBar)` is
   strongly calibrated for `uStar` under `P` if for every range–nullspace basis `(R, N)` of `ΣBar`,
   the whitened range projection `((CFC.sqrt (Rᵀ * ΣBar * R))⁻¹ * Rᵀ) (uBar - uStar)` has standard
   multivariate normal law `multivariateGaussian 0 1` while the nullspace projection
   `Nᵀ (uBar - uStar)` vanishes `P`-almost surely.
4. **Basis invariance and distributional characterizations**: equivalence with
   `HasLaw (fun ω ↦ uBar ω - uStar ω) (multivariateGaussian 0 ΣBar) P` for any positive-semidefinite
   `ΣBar` (`ProbabilityTheory.isStronglyCalibrated_iff_sub_hasLaw`), sufficiency of a single
   range–nullspace basis (`ProbabilityTheory.isStronglyCalibrated_of_rangeNullBasis`), target–mean
   symmetry (`ProbabilityTheory.isStronglyCalibrated_symm`), full-rank inverse-square-root
   equivalence (`ProbabilityTheory.isStronglyCalibrated_iff_invSqrt_sub_hasLaw_one`), and
   directional standard normal and uniform probability-integral-transform marginals
   (`ProbabilityTheory.hasLaw_inner_sub_of_isStronglyCalibrated`,
   `ProbabilityTheory.hasLaw_cdf_inner_sub_of_isStronglyCalibrated`,
   `ProbabilityTheory.isUniform_cdf_inner_sub_of_isStronglyCalibrated`).
5. **Linear pushforwards, Gaussian marginalization, and idempotent precision approximations**:
   strong-calibration preservation under affine maps
   (`ProbabilityTheory.IsStronglyCalibrated.toEuclideanLin_comp`) and independent centered Gaussian
   perturbations (`ProbabilityTheory.IsStronglyCalibrated.add_indep_gaussian`), marginal law of
   binding a linear-Gaussian kernel against a multivariate Gaussian
   (`ProbabilityTheory.bind_linearGaussianKernel_multivariateGaussian`), and automatic strong
   calibration of symmetric `G`-idempotent precision approximations
   (`ProbabilityTheory.isStronglyCalibrated_precisionApprox_of_idempotent`).
6. **Concrete `Fin 2` witnesses**: positive singular, positive-definite anisotropic, and negative
   calibration witnesses (`ProbabilityTheory.exists_singular_isStronglyCalibrated_fin_two`,
   `ProbabilityTheory.exists_posDef_isStronglyCalibrated_fin_two`,
   `ProbabilityTheory.exists_not_isStronglyCalibrated_fin_two`).

## Main declarations

* `Matrix.IsOrthonormalCols.transpose_mul_self`,
  `Matrix.IsOrthonormalCols.toEuclideanLin_injective`,
  `Matrix.IsOrthonormalCols.posDef_transpose_mul_mul`,
  `Matrix.IsOrthonormalCols.posDef_transpose_mul_mul_of_range_le`.
* `Matrix.IsRangeNullBasis`, `Matrix.isRangeNullBasis_def`, `Matrix.isRangeNullBasis_iff`,
  `Matrix.IsRangeNullBasis.ker_eq_range_null`, `Matrix.IsRangeNullBasis.posDef_range`,
  `Matrix.IsRangeNullBasis.range_mul_transpose_self`, `Matrix.IsRangeNullBasis.range_eq_range`,
  `Matrix.PosSemidef.exists_isRangeNullBasis`.
* `ProbabilityTheory.IsStronglyCalibrated`, `ProbabilityTheory.isStronglyCalibrated_def`,
  `ProbabilityTheory.isStronglyCalibrated_iff`,
  `ProbabilityTheory.isStronglyCalibrated_iff_sub_hasLaw`,
  `ProbabilityTheory.isStronglyCalibrated_of_rangeNullBasis`,
  `ProbabilityTheory.isStronglyCalibrated_symm`,
  `ProbabilityTheory.isStronglyCalibrated_iff_invSqrt_sub_hasLaw_one`,
  `ProbabilityTheory.hasLaw_inner_sub_of_isStronglyCalibrated`,
  `ProbabilityTheory.hasLaw_cdf_inner_sub_of_isStronglyCalibrated`,
  `ProbabilityTheory.isUniform_cdf_inner_sub_of_isStronglyCalibrated`.
* `ProbabilityTheory.IsStronglyCalibrated.toEuclideanLin_comp`,
  `ProbabilityTheory.IsStronglyCalibrated.add_indep_gaussian`,
  `ProbabilityTheory.bind_linearGaussianKernel_multivariateGaussian`,
  `ProbabilityTheory.isStronglyCalibrated_precisionApprox_of_idempotent`.
* `ProbabilityTheory.exists_singular_isStronglyCalibrated_fin_two`,
  `ProbabilityTheory.exists_posDef_isStronglyCalibrated_fin_two`,
  `ProbabilityTheory.exists_not_isStronglyCalibrated_fin_two`.

## References

* Disha Hegde, Mohamed Adil, Jon Cockayne, *Calibrated Computation-Aware Gaussian Processes*,
  arXiv:2410.08796 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Matrix

/-! ### 1. Orthonormal Columns and Positive-Definite Congruences -/

section OrthonormalCols

/-- Extract `Qᵀ * Q = 1` from `Q.IsOrthonormalCols`. -/
theorem IsOrthonormalCols.transpose_mul_self {p r R : Type*} [Fintype p] [DecidableEq r]
    [Semiring R] {Q : Matrix p r R} (hQ : Q.IsOrthonormalCols) : Qᵀ * Q = 1 :=
  Matrix.isOrthonormalCols_iff.mp hQ

/-- The Euclidean linear map of a matrix with orthonormal columns is injective. -/
theorem IsOrthonormalCols.toEuclideanLin_injective {p r : Type*} [Fintype p]
    [Fintype r] [DecidableEq r] {Q : Matrix p r ℝ} (hQ : Q.IsOrthonormalCols) :
    Function.Injective Q.toEuclideanLin := by
  intro x y hxy
  apply WithLp.ofLp_injective 2
  apply hQ.mulVec_injective
  simpa only [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hxy

/-- If `Q` has orthonormal columns, `S` is positive semidefinite, and
`LinearMap.ker S.toLin' ≤ LinearMap.ker Qᵀ.toLin'`, then `Qᵀ * S * Q` is positive definite. -/
theorem IsOrthonormalCols.posDef_transpose_mul_mul
    {p r : Type*} [Fintype p] [Finite r] [DecidableEq p] [DecidableEq r]
    {Q : Matrix p r ℝ} (hQ : Q.IsOrthonormalCols)
    {S : Matrix p p ℝ} (hS : S.PosSemidef)
    (hker : LinearMap.ker S.toLin' ≤ LinearMap.ker Qᵀ.toLin') :
    (Qᵀ * S * Q).PosDef := by
  let _ : Fintype r := Fintype.ofFinite r
  have hpsd : (Qᵀ * S * Q).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.conjTranspose_mul_mul_same Q
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hnn : 0 ≤ star x ⬝ᵥ ((Qᵀ * S * Q) *ᵥ x) := hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnn (Ne.symm fun hzero ↦ hx ?_)
  have hv0 : star (Q *ᵥ x) ⬝ᵥ (S *ᵥ (Q *ᵥ x)) = 0 := by
    simpa only [Matrix.star_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc] using hzero
  have hSv : S *ᵥ (Q *ᵥ x) = 0 := hS.dotProduct_mulVec_zero_iff.mp hv0
  have hQtv : Qᵀ *ᵥ (Q *ᵥ x) = 0 := hker hSv
  calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (Qᵀ * Q) *ᵥ x := by rw [hQ.transpose_mul_self]
    _ = Qᵀ *ᵥ (Q *ᵥ x) := (Matrix.mulVec_mulVec x Qᵀ Q).symm
    _ = 0 := hQtv

/-- Range-subspace variant of `IsOrthonormalCols.posDef_transpose_mul_mul`: if `Q` has orthonormal
columns, `S` is positive semidefinite, and `LinearMap.range Q.toLin' ≤ LinearMap.range S.toLin'`,
then `Qᵀ * S * Q` is positive definite. -/
theorem IsOrthonormalCols.posDef_transpose_mul_mul_of_range_le
    {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p] [DecidableEq r]
    {Q : Matrix p r ℝ} (hQ : Q.IsOrthonormalCols)
    {S : Matrix p p ℝ} (hS : S.PosSemidef)
    (hrange : LinearMap.range Q.toLin' ≤ LinearMap.range S.toLin') :
    (Qᵀ * S * Q).PosDef := by
  refine hQ.posDef_transpose_mul_mul hS fun v hv ↦ ?_
  have hmem : Q *ᵥ (Qᵀ *ᵥ v) ∈ LinearMap.range Q.toLin' := ⟨Qᵀ *ᵥ v, rfl⟩
  obtain ⟨u, hu⟩ := hrange hmem
  have hSv : S *ᵥ v = 0 := hv
  have hSsymm : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hQu : Q *ᵥ (Qᵀ *ᵥ v) = S *ᵥ u := hu.symm
  have hdot : (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = 0 := by
    calc (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v)
        = (v ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ v)) := (Matrix.dotProduct_mulVec v Q (Qᵀ *ᵥ v)).symm
      _ = v ⬝ᵥ (S *ᵥ u) := by rw [hQu]
      _ = (v ᵥ* S) ⬝ᵥ u := Matrix.dotProduct_mulVec v S u
      _ = (S *ᵥ v) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose, hSsymm]
      _ = 0 := by rw [hSv, zero_dotProduct]
  simpa only [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply, star_trivial] using
    (dotProduct_self_star_eq_zero (v := Qᵀ *ᵥ v)).mp hdot

end OrthonormalCols

/-! ### 2. Orthonormal Range–Nullspace Bases -/

section RangeNullBasis

/-- A pair `(R, N)` is an **orthonormal range–nullspace basis** for `S : Matrix p p ℝ` if `R` and
`N` have mutually orthogonal orthonormal columns spanning `ℝ^p` (`R * Rᵀ + N * Nᵀ = 1`) such that
the columns of `N` lie in the nullspace of `S` (`S * N = 0`) and `ker S ≤ ker Rᵀ` (so `N` spans
the full nullspace of `S`). -/
def IsRangeNullBasis {p r q : Type*} [Fintype p] [Fintype r] [Fintype q]
    [DecidableEq p] [DecidableEq r] [DecidableEq q]
    (S : Matrix p p ℝ) (R : Matrix p r ℝ) (N : Matrix p q ℝ) : Prop :=
  Rᵀ * R = 1 ∧ Nᵀ * N = 1 ∧ Rᵀ * N = 0 ∧ R * Rᵀ + N * Nᵀ = 1 ∧ S * N = 0 ∧
    LinearMap.ker S.toLin' ≤ LinearMap.ker Rᵀ.toLin'

/-- Unfolding equation for `Matrix.IsRangeNullBasis`. -/
theorem isRangeNullBasis_def {p r q : Type*} [Fintype p] [Fintype r] [Fintype q]
    [DecidableEq p] [DecidableEq r] [DecidableEq q]
    (S : Matrix p p ℝ) (R : Matrix p r ℝ) (N : Matrix p q ℝ) :
    IsRangeNullBasis S R N =
      (Rᵀ * R = 1 ∧ Nᵀ * N = 1 ∧ Rᵀ * N = 0 ∧ R * Rᵀ + N * Nᵀ = 1 ∧ S * N = 0 ∧
        LinearMap.ker S.toLin' ≤ LinearMap.ker Rᵀ.toLin') :=
  rfl

/-- Equivalence characterization of `Matrix.IsRangeNullBasis`. -/
@[simp, grind =]
theorem isRangeNullBasis_iff {p r q : Type*} [Fintype p] [Fintype r] [Fintype q]
    [DecidableEq p] [DecidableEq r] [DecidableEq q]
    {S : Matrix p p ℝ} {R : Matrix p r ℝ} {N : Matrix p q ℝ} :
    IsRangeNullBasis S R N ↔
      Rᵀ * R = 1 ∧ Nᵀ * N = 1 ∧ Rᵀ * N = 0 ∧ R * Rᵀ + N * Nᵀ = 1 ∧ S * N = 0 ∧
        LinearMap.ker S.toLin' ≤ LinearMap.ker Rᵀ.toLin' :=
  Iff.rfl

namespace IsRangeNullBasis

variable {p r q : Type*} [Fintype p] [Fintype r] [Fintype q]
  [DecidableEq p] [DecidableEq r] [DecidableEq q]
  {S : Matrix p p ℝ} {R : Matrix p r ℝ} {N : Matrix p q ℝ}

/-- The range-basis matrix `R` has orthonormal columns. -/
theorem isOrthonormalCols_left (h : IsRangeNullBasis S R N) : R.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr h.1

/-- The nullspace-basis matrix `N` has orthonormal columns. -/
theorem isOrthonormalCols_right (h : IsRangeNullBasis S R N) : N.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr h.2.1

/-- Orthogonality `Rᵀ * N = 0`. -/
theorem transpose_mul_null (h : IsRangeNullBasis S R N) : Rᵀ * N = 0 :=
  h.2.2.1

/-- Orthogonality `Nᵀ * R = 0`. -/
theorem null_mul_transpose (h : IsRangeNullBasis S R N) : Nᵀ * R = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose h.transpose_mul_null

/-- Completeness of the orthogonal projections `R * Rᵀ + N * Nᵀ = 1`. -/
theorem add_proj_eq_one (h : IsRangeNullBasis S R N) : R * Rᵀ + N * Nᵀ = 1 :=
  h.2.2.2.1

/-- Nullspace annihilation `S * N = 0`. -/
theorem mul_null (h : IsRangeNullBasis S R N) : S * N = 0 :=
  h.2.2.2.2.1

/-- Kernel inclusion `LinearMap.ker S.toLin' ≤ LinearMap.ker Rᵀ.toLin'`. -/
theorem ker_le_ker_transpose (h : IsRangeNullBasis S R N) :
    LinearMap.ker S.toLin' ≤ LinearMap.ker Rᵀ.toLin' :=
  h.2.2.2.2.2

/-- The kernel of `S.toLin'` coincides with the range of `N.toLin'`. -/
theorem ker_eq_range_null (h : IsRangeNullBasis S R N) :
    LinearMap.ker S.toLin' = LinearMap.range N.toLin' := by
  apply le_antisymm
  · intro v hv
    have hRtv : Rᵀ *ᵥ v = 0 := h.ker_le_ker_transpose hv
    have hRRtv : (R * Rᵀ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec v R Rᵀ, hRtv, Matrix.mulVec_zero]
    refine ⟨Nᵀ *ᵥ v, ?_⟩
    calc N.toLin' (Nᵀ *ᵥ v)
        = (N * Nᵀ) *ᵥ v := Matrix.mulVec_mulVec v N Nᵀ
      _ = (R * Rᵀ) *ᵥ v + (N * Nᵀ) *ᵥ v := by rw [hRRtv, zero_add]
      _ = (R * Rᵀ + N * Nᵀ) *ᵥ v := (Matrix.add_mulVec (R * Rᵀ) (N * Nᵀ) v).symm
      _ = v := by rw [h.add_proj_eq_one, Matrix.one_mulVec]
  · rintro _ ⟨u, rfl⟩
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec u S N, h.mul_null, Matrix.zero_mulVec]

/-- Construct `IsRangeNullBasis` from `LinearMap.ker S.toLin' ≤ LinearMap.range N.toLin'`. -/
theorem of_ker_le_range (hRR : Rᵀ * R = 1) (hNN : Nᵀ * N = 1) (hRN : Rᵀ * N = 0)
    (hI : R * Rᵀ + N * Nᵀ = 1) (hSN : S * N = 0)
    (hker : LinearMap.ker S.toLin' ≤ LinearMap.range N.toLin') :
    IsRangeNullBasis S R N := by
  refine ⟨hRR, hNN, hRN, hI, hSN, fun v hv ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hker hv
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec u Rᵀ N, hRN, Matrix.zero_mulVec]

/-- Construct `IsRangeNullBasis` for a positive-semidefinite matrix from `(Rᵀ * S * R).PosDef`. -/
theorem of_posDef_range (hRR : Rᵀ * R = 1) (hNN : Nᵀ * N = 1) (hRN : Rᵀ * N = 0)
    (hI : R * Rᵀ + N * Nᵀ = 1) (hSN : S * N = 0)
    (hPos : (Rᵀ * S * R).PosDef) :
    IsRangeNullBasis S R N := by
  refine ⟨hRR, hNN, hRN, hI, hSN, fun v hv ↦ ?_⟩
  set y : r → ℝ := Rᵀ *ᵥ v
  have hSv : S *ᵥ v = 0 := hv
  have hv_decomp : v = R *ᵥ y + N *ᵥ (Nᵀ *ᵥ v) := by
    calc v = (R * Rᵀ + N * Nᵀ) *ᵥ v := by rw [hI, Matrix.one_mulVec]
      _ = R *ᵥ y + N *ᵥ (Nᵀ *ᵥ v) := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec v R Rᵀ, ← Matrix.mulVec_mulVec v N Nᵀ]
  have hSRy : (S * R) *ᵥ y = 0 := by
    calc (S * R) *ᵥ y
        = S *ᵥ (R *ᵥ y) + (S * N) *ᵥ (Nᵀ *ᵥ v) := by
          rw [hSN, Matrix.zero_mulVec, add_zero, Matrix.mulVec_mulVec y S R]
      _ = S *ᵥ (R *ᵥ y) + S *ᵥ (N *ᵥ (Nᵀ *ᵥ v)) := by
          rw [Matrix.mulVec_mulVec (Nᵀ *ᵥ v) S N]
      _ = S *ᵥ (R *ᵥ y + N *ᵥ (Nᵀ *ᵥ v)) := (Matrix.mulVec_add S _ _).symm
      _ = 0 := by rw [← hv_decomp, hSv]
  have hy0 : y = 0 := by
    by_contra hyne
    have hpos := hPos.dotProduct_mulVec_pos hyne
    have hzero : star y ⬝ᵥ ((Rᵀ * S * R) *ᵥ y) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec y Rᵀ (S * R), hSRy, Matrix.mulVec_zero,
        dotProduct_zero]
    linarith
  exact hy0

/-- For a positive-semidefinite matrix `S`, the reduced matrix `Rᵀ * S * R` is positive
definite. -/
theorem posDef_range (h : IsRangeNullBasis S R N) (hS : S.PosSemidef) :
    (Rᵀ * S * R).PosDef :=
  h.isOrthonormalCols_left.posDef_transpose_mul_mul hS h.ker_le_ker_transpose

/-- For a symmetric matrix `S`, `R * (Rᵀ * S * R) * Rᵀ = S`. -/
theorem range_mul_transpose_self (h : IsRangeNullBasis S R N) (hS : S.IsSymm) :
    R * (Rᵀ * S * R) * Rᵀ = S := by
  have hRRt : R * Rᵀ = 1 - N * Nᵀ := eq_sub_of_add_eq h.add_proj_eq_one
  have hNtS : Nᵀ * S = 0 := by
    rw [← hS.eq, ← Matrix.transpose_mul, h.mul_null, Matrix.transpose_zero]
  calc R * (Rᵀ * S * R) * Rᵀ
      = (R * Rᵀ) * S * (R * Rᵀ) := by simp only [Matrix.mul_assoc]
    _ = (1 - N * Nᵀ) * S * (1 - N * Nᵀ) := by rw [hRRt]
    _ = (S - N * (Nᵀ * S)) * (1 - N * Nᵀ) := by
        rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = S * (1 - N * Nᵀ) := by rw [hNtS, Matrix.mul_zero, sub_zero]
    _ = S - (S * N) * Nᵀ := by
        rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = S := by rw [h.mul_null, Matrix.zero_mul, sub_zero]

/-- For a positive-semidefinite matrix `S`,
`LinearMap.range S.toLin' = LinearMap.range R.toLin'`. -/
theorem range_eq_range (h : IsRangeNullBasis S R N) (hS : S.PosSemidef) :
    LinearMap.range S.toLin' = LinearMap.range R.toLin' := by
  have hPos : (Rᵀ * S * R).PosDef := h.posDef_range hS
  have hdet : IsUnit (Rᵀ * S * R).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨(Rᵀ * S * R) *ᵥ (Rᵀ *ᵥ v), ?_⟩
    calc R.toLin' ((Rᵀ * S * R) *ᵥ (Rᵀ *ᵥ v))
        = (R * (Rᵀ * S * R)) *ᵥ (Rᵀ *ᵥ v) :=
          Matrix.mulVec_mulVec (Rᵀ *ᵥ v) R (Rᵀ * S * R)
      _ = (R * (Rᵀ * S * R) * Rᵀ) *ᵥ v :=
          Matrix.mulVec_mulVec v (R * (Rᵀ * S * R)) Rᵀ
      _ = S.toLin' v := by rw [h.range_mul_transpose_self hS.isHermitian.isSymm]; rfl
  · rintro _ ⟨x, rfl⟩
    set z : r → ℝ := (Rᵀ * S * R)⁻¹ *ᵥ x
    refine ⟨R *ᵥ z, ?_⟩
    calc S.toLin' (R *ᵥ z)
        = (R * (Rᵀ * S * R) * Rᵀ) *ᵥ (R *ᵥ z) := by
          conv_lhs =>
            rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply,
              ← h.range_mul_transpose_self hS.isHermitian.isSymm]
      _ = (R * (Rᵀ * S * R) * Rᵀ * R) *ᵥ z :=
          Matrix.mulVec_mulVec z (R * (Rᵀ * S * R) * Rᵀ) R
      _ = (R * ((Rᵀ * S * R) * (Rᵀ * R))) *ᵥ z := by simp only [Matrix.mul_assoc]
      _ = (R * (Rᵀ * S * R)) *ᵥ z := by
          rw [h.isOrthonormalCols_left.transpose_mul_self, Matrix.mul_one]
      _ = R *ᵥ ((Rᵀ * S * R) *ᵥ ((Rᵀ * S * R)⁻¹ *ᵥ x)) :=
          (Matrix.mulVec_mulVec z R (Rᵀ * S * R)).symm
      _ = R *ᵥ (((Rᵀ * S * R) * (Rᵀ * S * R)⁻¹) *ᵥ x) := by
          rw [Matrix.mulVec_mulVec x (Rᵀ * S * R) (Rᵀ * S * R)⁻¹]
      _ = R.toLin' x := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
          rfl

/-- Canonical range–nullspace basis `(1, 0)` of a positive-definite matrix `S`. -/
theorem posDef_identity {S : Matrix p p ℝ} (hS : S.PosDef) :
    IsRangeNullBasis S (1 : Matrix p p ℝ) (0 : Matrix p Empty ℝ) := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  refine ⟨by simp, ?_, ?_, by simp, ?_, fun v hv ↦ ?_⟩
  · ext i
    exact i.elim
  · ext _ j
    exact j.elim
  · ext _ j
    exact j.elim
  · have hSv : S *ᵥ v = 0 := hv
    have hv0 : v = 0 := by
      calc v = (S⁻¹ * S) *ᵥ v := by rw [Matrix.nonsing_inv_mul S hdet, Matrix.one_mulVec]
        _ = S⁻¹ *ᵥ (S *ᵥ v) := (Matrix.mulVec_mulVec v S⁻¹ S).symm
        _ = 0 := by rw [hSv, Matrix.mulVec_zero]
    simp [hv0]

end IsRangeNullBasis

/-- Every real positive-semidefinite matrix admits an orthonormal range–nullspace basis `(R, N)`
constructed from its spectral decomposition (`Matrix.IsHermitian.eigenvectorBasis`). -/
theorem PosSemidef.exists_isRangeNullBasis {p : Type*} [Fintype p] [DecidableEq p]
    {S : Matrix p p ℝ} (hS : S.PosSemidef) :
    ∃ (r q : ℕ) (R : Matrix p (Fin r) ℝ) (N : Matrix p (Fin q) ℝ),
      S.IsRangeNullBasis R N := by
  classical
  set hH : S.IsHermitian := hS.isHermitian
  set U : Matrix p p ℝ := (hH.eigenvectorUnitary : Matrix p p ℝ)
  set μ : p → ℝ := hH.eigenvalues
  let PosIdx := {j : p // 0 < μ j}
  let ZeroIdx := {j : p // μ j = 0}
  let r : ℕ := Fintype.card PosIdx
  let q : ℕ := Fintype.card ZeroIdx
  let ePos : PosIdx ≃ Fin r := Fintype.equivFin PosIdx
  let eZero : ZeroIdx ≃ Fin q := Fintype.equivFin ZeroIdx
  let R : Matrix p (Fin r) ℝ := Matrix.of fun i k ↦ U i (ePos.symm k).val
  let N : Matrix p (Fin q) ℝ := Matrix.of fun i l ↦ U i (eZero.symm l).val
  have hUtU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUtU_apply : ∀ a b : p, ∑ i : p, U i a * U i b = (1 : Matrix p p ℝ) a b := fun a b ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hUtU a) b
  have hUUt_apply : ∀ a b : p, ∑ j : p, U a j * U b j = (1 : Matrix p p ℝ) a b := fun a b ↦ by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hUUt a) b
  have hEig : ∀ (i j : p), (∑ i' : p, S i i' * U i' j) = μ j * U i j := fun i j ↦ by
    have hmul := congrFun (hH.mulVec_eigenvectorBasis j) i
    simpa only [Matrix.mulVec, dotProduct, hH.eigenvectorUnitary_apply, Pi.smul_apply,
      smul_eq_mul, U, μ] using hmul
  have hμ_nn : ∀ j : p, 0 ≤ μ j := fun j ↦ hS.eigenvalues_nonneg j
  refine ⟨r, q, R, N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply,
      hUtU_apply (ePos.symm k₁).val (ePos.symm k₂).val, Matrix.one_apply,
      Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]
  · ext l₁ l₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, N, Matrix.of_apply,
      hUtU_apply (eZero.symm l₁).val (eZero.symm l₂).val, Matrix.one_apply,
      Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq]
  · ext k l
    have hne : (ePos.symm k).val ≠ (eZero.symm l).val := by
      intro heq
      have hpos : 0 < μ (ePos.symm k).val := (ePos.symm k).property
      have hzero : μ (eZero.symm l).val = 0 := (eZero.symm l).property
      linarith [heq ▸ hpos]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, R, N, Matrix.of_apply,
      hUtU_apply (ePos.symm k).val (eZero.symm l).val, Matrix.one_apply_ne hne, Matrix.zero_apply]
  · ext i₁ i₂
    have hsumPos : (∑ k : Fin r, R i₁ k * R i₂ k) =
        ∑ j ∈ Finset.univ.filter (fun j : p ↦ 0 < μ j), U i₁ j * U i₂ j := by
      refine Finset.sum_bij' (fun k _ ↦ (ePos.symm k).val)
        (fun j hj ↦ ePos ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ePos.symm k).property⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun k _ ↦ by simp)
        (fun j hj ↦ by simp) (fun k _ ↦ by simp [R])
    have hfilterZero : Finset.univ.filter (fun j : p ↦ μ j = 0) =
        Finset.univ.filter (fun j : p ↦ ¬ (0 < μ j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨le_of_eq, fun hj ↦ le_antisymm hj (hμ_nn j)⟩
    have hsumZero : (∑ l : Fin q, N i₁ l * N i₂ l) =
        ∑ j ∈ Finset.univ.filter (fun j : p ↦ ¬ (0 < μ j)), U i₁ j * U i₂ j := by
      rw [← hfilterZero]
      refine Finset.sum_bij' (fun l _ ↦ (eZero.symm l).val)
        (fun j hj ↦ eZero ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eZero.symm l).property⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun l _ ↦ by simp)
        (fun j hj ↦ by simp) (fun l _ ↦ by simp [N])
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsumPos, hsumZero, Finset.sum_filter_add_sum_filter_not, hUUt_apply i₁ i₂]
  · ext i l
    simp only [Matrix.mul_apply, N, Matrix.of_apply, hEig i (eZero.symm l).val,
      (eZero.symm l).property, zero_mul, Matrix.zero_apply]
  · intro v hv
    ext k
    set j : p := (ePos.symm k).val
    have hpos : 0 < μ j := (ePos.symm k).property
    have hSv : S *ᵥ v = 0 := hv
    have hSsymm : Sᵀ = S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
    have hmul0 : μ j * (Rᵀ *ᵥ v) k = 0 := by
      calc μ j * (Rᵀ *ᵥ v) k
          = μ j * ∑ i : p, U i j * v i := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, R, Matrix.of_apply, j]
        _ = ∑ i : p, (μ j * U i j) * v i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = ∑ i : p, (∑ i' : p, S i i' * U i' j) * v i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hEig i j]
        _ = ∑ i' : p, U i' j * (∑ i : p, Sᵀ i' i * v i) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.transpose_apply]
            ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun i' _ ↦ ?_
            have hi' : ∑ i : p, Sᵀ i' i * v i = 0 := by
              have hrow := congrFun hSv i'
              simpa only [Matrix.mulVec, dotProduct, hSsymm, Pi.zero_apply] using hrow
            rw [hi', mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'

end RangeNullBasis

end Matrix

namespace ProbabilityTheory

/-! ### 3. Strong Calibration Definition and Basis-Invariance Characterizations -/

section StrongCalibration

/-- A predictor `(uBar, SigmaBar)` is **strongly calibrated** for `uStar` under `P` if for every
orthonormal range–nullspace basis `(R, N)` of `SigmaBar`, the standardized range projection
`((CFC.sqrt (Rᵀ * SigmaBar * R))⁻¹ * Rᵀ) (uBar - uStar)` has standard multivariate normal law
`multivariateGaussian 0 1` while the nullspace projection `Nᵀ (uBar - uStar)` vanishes `P`-almost
surely. -/
def IsStronglyCalibrated {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    (P : Measure Ω) (uStar uBar : Ω → EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) : Prop :=
  ∀ (r q : ℕ) (R : Matrix p (Fin r) ℝ) (N : Matrix p (Fin q) ℝ),
    SigmaBar.IsRangeNullBasis R N →
      HasLaw
        (fun ω ↦ ((CFC.sqrt (Rᵀ * SigmaBar * R))⁻¹ * Rᵀ).toEuclideanLin (uBar ω - uStar ω))
        (multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)) P ∧
      ∀ᵐ ω ∂P, Nᵀ.toEuclideanLin (uBar ω - uStar ω) = 0

/-- Unfolding equation for `ProbabilityTheory.IsStronglyCalibrated`. -/
theorem isStronglyCalibrated_def {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    (P : Measure Ω) (uStar uBar : Ω → EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) :
    IsStronglyCalibrated P uStar uBar SigmaBar =
      (∀ (r q : ℕ) (R : Matrix p (Fin r) ℝ) (N : Matrix p (Fin q) ℝ),
        SigmaBar.IsRangeNullBasis R N →
          HasLaw
            (fun ω ↦ ((CFC.sqrt (Rᵀ * SigmaBar * R))⁻¹ * Rᵀ).toEuclideanLin (uBar ω - uStar ω))
            (multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)) P ∧
          ∀ᵐ ω ∂P, Nᵀ.toEuclideanLin (uBar ω - uStar ω) = 0) :=
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsStronglyCalibrated`. -/
@[simp, grind =]
theorem isStronglyCalibrated_iff {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    {P : Measure Ω} {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ} :
    IsStronglyCalibrated P uStar uBar SigmaBar ↔
      ∀ (r q : ℕ) (R : Matrix p (Fin r) ℝ) (N : Matrix p (Fin q) ℝ),
        SigmaBar.IsRangeNullBasis R N →
          HasLaw
            (fun ω ↦ ((CFC.sqrt (Rᵀ * SigmaBar * R))⁻¹ * Rᵀ).toEuclideanLin (uBar ω - uStar ω))
            (multivariateGaussian 0 (1 : Matrix (Fin r) (Fin r) ℝ)) P ∧
          ∀ᵐ ω ∂P, Nᵀ.toEuclideanLin (uBar ω - uStar ω) = 0 :=
  Iff.rfl

private lemma inv_sqrt_symm {r : Type*} [Fintype r] [DecidableEq r] (S : Matrix r r ℝ) :
    (CFC.sqrt S)⁻¹ᵀ = (CFC.sqrt S)⁻¹ := by
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [Matrix.transpose_nonsing_inv, hsymm]

private lemma inv_sqrt_mul_self_mul_inv_sqrt {r : Type*} [Fintype r] [DecidableEq r]
    {S : Matrix r r ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1 := by
  have hunit : IsUnit (CFC.sqrt S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  set C := CFC.sqrt S
  have hsq : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  calc C⁻¹ * S * C⁻¹ = C⁻¹ * (C * C) * C⁻¹ := by rw [hsq]
    _ = (C⁻¹ * C) * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul C hunit, Matrix.mul_nonsing_inv C hunit, Matrix.mul_one]

private lemma hasLaw_sub_of_rangeNullBasis
    {Ω p r q : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
    {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hSigma : SigmaBar.PosSemidef)
    {R : Matrix p r ℝ} {N : Matrix p q ℝ} (hRNB : SigmaBar.IsRangeNullBasis R N)
    (hrange : HasLaw
      (fun ω ↦ ((CFC.sqrt (Rᵀ * SigmaBar * R))⁻¹ * Rᵀ).toEuclideanLin (uBar ω - uStar ω))
      (multivariateGaussian 0 (1 : Matrix r r ℝ)) P)
    (hnull : ∀ᵐ ω ∂P, Nᵀ.toEuclideanLin (uBar ω - uStar ω) = 0) :
    HasLaw (fun ω ↦ uBar ω - uStar ω) (multivariateGaussian 0 SigmaBar) P := by
  set S_R : Matrix r r ℝ := Rᵀ * SigmaBar * R
  set C_R : Matrix r r ℝ := CFC.sqrt S_R
  have hSR : S_R.PosDef := hRNB.posDef_range hSigma
  have hunit : IsUnit C_R.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hSR.isStrictlyPositive.isUnit_cfcSqrt S_R)
  let Y : Ω → EuclideanSpace ℝ r := fun ω ↦ (C_R⁻¹ * Rᵀ).toEuclideanLin (uBar ω - uStar ω)
  have hmap :
      HasLaw (fun ω ↦ (R * C_R).toEuclideanLin (Y ω))
        (multivariateGaussian 0 ((R * C_R) * (1 : Matrix r r ℝ) * (R * C_R)ᵀ)) P := by
    have haff :
        HasLaw (fun y : EuclideanSpace ℝ r ↦ (R * C_R).toEuclideanLin y + 0)
          (multivariateGaussian ((R * C_R).toEuclideanLin 0 + 0)
            ((R * C_R) * (1 : Matrix r r ℝ) * (R * C_R)ᵀ))
          (multivariateGaussian 0 (1 : Matrix r r ℝ)) :=
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian
        0 Matrix.PosSemidef.one (R * C_R) 0⟩
    simpa only [add_zero, map_zero] using haff.fun_comp hrange
  have hcov : (R * C_R) * (1 : Matrix r r ℝ) * (R * C_R)ᵀ = SigmaBar := by
    calc (R * C_R) * (1 : Matrix r r ℝ) * (R * C_R)ᵀ
        = R * (C_R * C_Rᵀ) * Rᵀ := by
          rw [Matrix.mul_one, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = R * S_R * Rᵀ := by rw [hSR.posSemidef.sqrt_mul_transpose_sqrt]
      _ = SigmaBar := hRNB.range_mul_transpose_self hSigma.isHermitian.isSymm
  rw [hcov] at hmap
  refine hmap.congr ?_
  filter_upwards [hnull] with ω hNω
  have hCR_mul : C_R * (C_R⁻¹ * Rᵀ) = Rᵀ := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C_R hunit, Matrix.one_mul]
  have hR_apply : R.toEuclideanLin (C_R.toEuclideanLin (Y ω)) =
      (R * Rᵀ).toEuclideanLin (uBar ω - uStar ω) := by
    have h1 : C_R.toEuclideanLin (Y ω) = Rᵀ.toEuclideanLin (uBar ω - uStar ω) := by
      have hcomp := DFunLike.congr_fun
        (Matrix.toLpLin_mul 2 2 2 C_R (C_R⁻¹ * Rᵀ)) (uBar ω - uStar ω)
      simpa only [Y, LinearMap.comp_apply, hCR_mul] using hcomp.symm
    have hcomp2 := DFunLike.congr_fun (Matrix.toLpLin_mul 2 2 2 R Rᵀ) (uBar ω - uStar ω)
    rw [h1]
    simpa only [LinearMap.comp_apply] using hcomp2.symm
  have hRC_apply : (R * C_R).toEuclideanLin (Y ω) =
      R.toEuclideanLin (C_R.toEuclideanLin (Y ω)) := by
    have hcomp := DFunLike.congr_fun (Matrix.toLpLin_mul 2 2 2 R C_R) (Y ω)
    simpa only [LinearMap.comp_apply] using hcomp
  have hN_apply : (N * Nᵀ).toEuclideanLin (uBar ω - uStar ω) = 0 := by
    have hcomp := DFunLike.congr_fun (Matrix.toLpLin_mul 2 2 2 N Nᵀ) (uBar ω - uStar ω)
    simp only [LinearMap.comp_apply, hNω, map_zero] at hcomp
    exact hcomp
  calc uBar ω - uStar ω
      = (1 : Matrix p p ℝ).toEuclideanLin (uBar ω - uStar ω) := by simp
    _ = (R * Rᵀ + N * Nᵀ).toEuclideanLin (uBar ω - uStar ω) := by rw [hRNB.add_proj_eq_one]
    _ = (R * Rᵀ).toEuclideanLin (uBar ω - uStar ω) +
          (N * Nᵀ).toEuclideanLin (uBar ω - uStar ω) := by simp [map_add]
    _ = (R * C_R).toEuclideanLin (Y ω) := by rw [← hR_apply, ← hRC_apply, hN_apply, add_zero]

/-- **Basis invariance of strong calibration.** For a positive-semidefinite covariance matrix
`SigmaBar`, `(uBar, SigmaBar)` is strongly calibrated for `uStar` under `P` if and only if
`uBar - uStar` has centered multivariate Gaussian law `multivariateGaussian 0 SigmaBar`. -/
theorem isStronglyCalibrated_iff_sub_hasLaw
    {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hSigma : SigmaBar.PosSemidef) :
    IsStronglyCalibrated P uStar uBar SigmaBar ↔
      HasLaw (fun ω ↦ uBar ω - uStar ω) (multivariateGaussian 0 SigmaBar) P := by
  constructor
  · intro hcal
    obtain ⟨r, q, R, N, hRNB⟩ := hSigma.exists_isRangeNullBasis
    exact hasLaw_sub_of_rangeNullBasis hSigma hRNB (hcal r q R N hRNB).1 (hcal r q R N hRNB).2
  · intro hZ r q R N hRNB
    set S_R : Matrix (Fin r) (Fin r) ℝ := Rᵀ * SigmaBar * R
    have hSR : S_R.PosDef := hRNB.posDef_range hSigma
    set W : Matrix (Fin r) p ℝ := (CFC.sqrt S_R)⁻¹ * Rᵀ
    refine ⟨?_, ?_⟩
    · have haff :
          HasLaw (fun x : EuclideanSpace ℝ p ↦ W.toEuclideanLin x + 0)
            (multivariateGaussian (W.toEuclideanLin 0 + 0) (W * SigmaBar * Wᵀ))
            (multivariateGaussian 0 SigmaBar) :=
        ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hSigma W 0⟩
      have hcov : W * SigmaBar * Wᵀ = (1 : Matrix (Fin r) (Fin r) ℝ) := by
        calc W * SigmaBar * Wᵀ
            = (CFC.sqrt S_R)⁻¹ * (Rᵀ * SigmaBar * R) * (CFC.sqrt S_R)⁻¹ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
              simp only [W, Matrix.mul_assoc]
          _ = (CFC.sqrt S_R)⁻¹ * S_R * (CFC.sqrt S_R)⁻¹ := by rw [inv_sqrt_symm]
          _ = 1 := inv_sqrt_mul_self_mul_inv_sqrt hSR
      rw [hcov, add_zero, map_zero] at haff
      simpa only [add_zero] using haff.fun_comp hZ
    · have haffN :
          HasLaw (fun x : EuclideanSpace ℝ p ↦ Nᵀ.toEuclideanLin x + 0)
            (multivariateGaussian (Nᵀ.toEuclideanLin 0 + 0) (Nᵀ * SigmaBar * Nᵀᵀ))
            (multivariateGaussian 0 SigmaBar) :=
        ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hSigma Nᵀ 0⟩
      have hcovN : Nᵀ * SigmaBar * Nᵀᵀ = (0 : Matrix (Fin q) (Fin q) ℝ) := by
        rw [Matrix.transpose_transpose, Matrix.mul_assoc, hRNB.mul_null, Matrix.mul_zero]
      rw [hcovN, add_zero, map_zero, TauCeti.Probability.multivariateGaussian_zero_right] at haffN
      have hdirac :
          HasLaw (fun ω ↦ Nᵀ.toEuclideanLin (uBar ω - uStar ω)) (Measure.dirac 0) P := by
        simpa only [add_zero] using haffN.fun_comp hZ
      exact hdirac.ae_eq_of_dirac

/-- Single-basis sufficiency: if `SigmaBar` is positive semidefinite and `(R, N)` is any
orthonormal range–nullspace basis of `SigmaBar`, then satisfying the range Gaussianity and
nullspace vanishing conditions for that single `(R, N)` implies
`IsStronglyCalibrated P uStar uBar SigmaBar`. -/
theorem isStronglyCalibrated_of_rangeNullBasis
    {Ω p r q : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
    {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hSigma : SigmaBar.PosSemidef)
    {R : Matrix p r ℝ} {N : Matrix p q ℝ} (hRNB : SigmaBar.IsRangeNullBasis R N)
    (hrange : HasLaw
      (fun ω ↦ ((CFC.sqrt (Rᵀ * SigmaBar * R))⁻¹ * Rᵀ).toEuclideanLin (uBar ω - uStar ω))
      (multivariateGaussian 0 (1 : Matrix r r ℝ)) P)
    (hnull : ∀ᵐ ω ∂P, Nᵀ.toEuclideanLin (uBar ω - uStar ω) = 0) :
    IsStronglyCalibrated P uStar uBar SigmaBar :=
  (isStronglyCalibrated_iff_sub_hasLaw hSigma).mpr
    (hasLaw_sub_of_rangeNullBasis hSigma hRNB hrange hnull)

/-- Symmetry of strong calibration between `uStar` and `uBar`. -/
theorem isStronglyCalibrated_symm
    {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hSigma : SigmaBar.PosSemidef) :
    IsStronglyCalibrated P uStar uBar SigmaBar ↔ IsStronglyCalibrated P uBar uStar SigmaBar := by
  rw [isStronglyCalibrated_iff_sub_hasLaw hSigma, isStronglyCalibrated_iff_sub_hasLaw hSigma]
  have hneg : ∀ (f g : Ω → EuclideanSpace ℝ p),
      HasLaw (fun ω ↦ f ω - g ω) (multivariateGaussian 0 SigmaBar) P →
        HasLaw (fun ω ↦ g ω - f ω) (multivariateGaussian 0 SigmaBar) P := by
    intro f g hfg
    have haff :
        HasLaw (fun x : EuclideanSpace ℝ p ↦ (-1 : Matrix p p ℝ).toEuclideanLin x + 0)
          (multivariateGaussian ((-1 : Matrix p p ℝ).toEuclideanLin 0 + 0)
            ((-1 : Matrix p p ℝ) * SigmaBar * (-1 : Matrix p p ℝ)ᵀ))
          (multivariateGaussian 0 SigmaBar) :=
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hSigma (-1) 0⟩
    have hcov : (-1 : Matrix p p ℝ) * SigmaBar * (-1 : Matrix p p ℝ)ᵀ = SigmaBar := by simp
    rw [hcov, add_zero, map_zero] at haff
    have hcomp := haff.fun_comp hfg
    refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [neg_sub]
  exact ⟨hneg uBar uStar, hneg uStar uBar⟩

/-- Full-rank characterization: when `SigmaBar` is positive definite, `(uBar, SigmaBar)` is
strongly calibrated for `uStar` under `P` if and only if `(CFC.sqrt SigmaBar)⁻¹ (uBar - uStar)`
has standard multivariate normal law `multivariateGaussian 0 (1 : Matrix p p ℝ)`. -/
theorem isStronglyCalibrated_iff_invSqrt_sub_hasLaw_one
    {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ} (hSigma : SigmaBar.PosDef) :
    IsStronglyCalibrated P uStar uBar SigmaBar ↔
      HasLaw (fun ω ↦ (CFC.sqrt SigmaBar)⁻¹.toEuclideanLin (uBar ω - uStar ω))
        (multivariateGaussian 0 (1 : Matrix p p ℝ)) P := by
  constructor
  · intro hcal
    have hZ := (isStronglyCalibrated_iff_sub_hasLaw hSigma.posSemidef).mp hcal
    have haff :
        HasLaw (fun x : EuclideanSpace ℝ p ↦ (CFC.sqrt SigmaBar)⁻¹.toEuclideanLin x + 0)
          (multivariateGaussian ((CFC.sqrt SigmaBar)⁻¹.toEuclideanLin 0 + 0)
            ((CFC.sqrt SigmaBar)⁻¹ * SigmaBar * (CFC.sqrt SigmaBar)⁻¹ᵀ))
          (multivariateGaussian 0 SigmaBar) :=
      ⟨by fun_prop,
        TauCeti.Probability.map_affine_multivariateGaussian 0 hSigma.posSemidef
          (CFC.sqrt SigmaBar)⁻¹ 0⟩
    have hcov : (CFC.sqrt SigmaBar)⁻¹ * SigmaBar * (CFC.sqrt SigmaBar)⁻¹ᵀ =
        (1 : Matrix p p ℝ) := by
      rw [inv_sqrt_symm]
      exact inv_sqrt_mul_self_mul_inv_sqrt hSigma
    rw [hcov, add_zero, map_zero] at haff
    simpa only [add_zero] using haff.fun_comp hZ
  · intro hW
    have hRNB := Matrix.IsRangeNullBasis.posDef_identity hSigma
    refine isStronglyCalibrated_of_rangeNullBasis hSigma.posSemidef hRNB ?_ ?_
    · simpa only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] using hW
    · exact Filter.Eventually.of_forall fun ω ↦ Subsingleton.elim _ _

/-- **Directional scalar standardization under strong calibration.** If `(uBar, SigmaBar)` is
strongly calibrated for `uStar` under `P`, `SigmaBar` is positive semidefinite, and `w` satisfies
`0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ`, then
`⟪w, uBar - uStar⟫_ℝ / √⟪w, SigmaBar.toEuclideanLin w⟫_ℝ` has standard normal law
`gaussianReal 0 1`. -/
theorem hasLaw_inner_sub_of_isStronglyCalibrated
    {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosSemidef)
    (w : EuclideanSpace ℝ p) (hw : 0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ) :
    HasLaw (fun ω ↦ ⟪w, uBar ω - uStar ω⟫_ℝ / √(⟪w, SigmaBar.toEuclideanLin w⟫_ℝ))
      (gaussianReal 0 1) P := by
  have hZ := (isStronglyCalibrated_iff_sub_hasLaw hSigma).mp hcal
  set v : ℝ := ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ
  set q : EuclideanSpace ℝ p := (√v)⁻¹ • w
  have hmap :
      HasLaw (fun x : EuclideanSpace ℝ p ↦ ⟪q, x⟫_ℝ) (gaussianReal 0 1)
        (multivariateGaussian 0 SigmaBar) := by
    have hq0 : ⟪q, (0 : EuclideanSpace ℝ p)⟫_ℝ = 0 := inner_zero_right q
    have hqv : ⟪q, SigmaBar.toEuclideanLin q⟫_ℝ = 1 := by
      have hsqrt_sq : √v * √v = v := Real.mul_self_sqrt hw.le
      simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]
      change (√v)⁻¹ * ((√v)⁻¹ * v) = 1
      rw [← mul_assoc, ← mul_inv, hsqrt_sq, inv_mul_cancel₀ hw.ne']
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.map_inner_multivariateGaussian 0 q hSigma, hq0, hqv, Real.toNNReal_one]
  have hcomp := hmap.fun_comp hZ
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [q, real_inner_smul_left, inv_mul_eq_div]

/-- **Probability integral transform under strong calibration.** Pushing forward the directional
z-score `⟪w, uBar - uStar⟫_ℝ / √⟪w, SigmaBar.toEuclideanLin w⟫_ℝ` through the standard normal CDF
`cdf (gaussianReal 0 1)` yields Lebesgue measure restricted to `[0, 1]`. -/
theorem hasLaw_cdf_inner_sub_of_isStronglyCalibrated
    {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosSemidef)
    (w : EuclideanSpace ℝ p) (hw : 0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ) :
    HasLaw
      (fun ω ↦ cdf (gaussianReal 0 1)
        (⟪w, uBar ω - uStar ω⟫_ℝ / √(⟪w, SigmaBar.toEuclideanLin w⟫_ℝ)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  have hz := hasLaw_inner_sub_of_isStronglyCalibrated hcal hSigma w hw
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hcdf :
      HasLaw (cdf (gaussianReal 0 1)) (volume.restrict (Set.Icc (0 : ℝ) 1))
        (gaussianReal 0 1) :=
    ⟨(cdf (gaussianReal 0 1)).mono.measurable.aemeasurable,
      MeasureTheory.Measure.cdf_map_eq_volume_restrict (gaussianReal 0 1)⟩
  exact hcdf.fun_comp hz

/-- `MeasureTheory.pdf.IsUniform` formulation of `hasLaw_cdf_inner_sub_of_isStronglyCalibrated`. -/
theorem isUniform_cdf_inner_sub_of_isStronglyCalibrated
    {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosSemidef)
    (w : EuclideanSpace ℝ p) (hw : 0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ) :
    MeasureTheory.pdf.IsUniform
      (fun ω ↦ cdf (gaussianReal 0 1)
        (⟪w, uBar ω - uStar ω⟫_ℝ / √(⟪w, SigmaBar.toEuclideanLin w⟫_ℝ)))
      (Set.Icc (0 : ℝ) 1) P := by
  rw [MeasureTheory.pdf.IsUniform, ProbabilityTheory.cond, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul]
  exact hasLaw_cdf_inner_sub_of_isStronglyCalibrated hcal hSigma w hw

end StrongCalibration

/-! ### 4. Linear-Gaussian Kernel Marginalization, Pushforwards, and Idempotent Precision -/

section MarginalCalibration

/-- **Linear pushforward of strong calibration.** If `(uBar, SigmaBar)` is strongly calibrated for
`uStar` under `P` with positive-semidefinite `SigmaBar`, then for any matrix `T : Matrix q p ℝ` and
vector `c : EuclideanSpace ℝ q`, `(c + T uBar, T * SigmaBar * Tᵀ)` has positive-semidefinite
covariance and is strongly calibrated for `c + T uStar` under `P`. -/
theorem IsStronglyCalibrated.toEuclideanLin_comp
    {Ω p q : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosSemidef)
    (T : Matrix q p ℝ) (c : EuclideanSpace ℝ q) :
    (T * SigmaBar * Tᵀ).PosSemidef ∧
      IsStronglyCalibrated P
        (fun ω ↦ c + T.toEuclideanLin (uStar ω))
        (fun ω ↦ c + T.toEuclideanLin (uBar ω))
        (T * SigmaBar * Tᵀ) := by
  have hT_psd : (T * SigmaBar * Tᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigma.mul_mul_conjTranspose_same T
  refine ⟨hT_psd, ?_⟩
  rw [isStronglyCalibrated_iff_sub_hasLaw hT_psd]
  have hZ := (isStronglyCalibrated_iff_sub_hasLaw hSigma).mp hcal
  have haff :
      HasLaw (fun x : EuclideanSpace ℝ p ↦ T.toEuclideanLin x + 0)
        (multivariateGaussian (T.toEuclideanLin 0 + 0) (T * SigmaBar * Tᵀ))
        (multivariateGaussian 0 SigmaBar) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hSigma T 0⟩
  rw [map_zero, add_zero] at haff
  refine (haff.fun_comp hZ).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [add_zero, add_sub_add_left_eq_sub, map_sub]

/-- **Strong calibration under addition of an independent centered Gaussian residual.** If
`(uBar, SigmaBar)` is strongly calibrated for `uStar` under `P` with `SigmaBar.PosSemidef`, and
`ε : Ω → EuclideanSpace ℝ p` has law `multivariateGaussian 0 C` (`C.PosSemidef`) independently of
`uBar - uStar`, then `(uBar, SigmaBar + C)` is strongly calibrated for `uStar + ε` under `P`. -/
theorem IsStronglyCalibrated.add_indep_gaussian
    {Ω p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]
    {P : Measure Ω} {uStar uBar ε : Ω → EuclideanSpace ℝ p} {SigmaBar C : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosSemidef)
    (hC : C.PosSemidef) (hε : HasLaw ε (multivariateGaussian 0 C) P)
    (hindep : IndepFun (fun ω ↦ uBar ω - uStar ω) ε P) :
    (SigmaBar + C).PosSemidef ∧
      IsStronglyCalibrated P (fun ω ↦ uStar ω + ε ω) uBar (SigmaBar + C) := by
  have hsum_psd : (SigmaBar + C).PosSemidef := hSigma.add hC
  refine ⟨hsum_psd, ?_⟩
  rw [isStronglyCalibrated_iff_sub_hasLaw hsum_psd]
  have hZ := (isStronglyCalibrated_iff_sub_hasLaw hSigma).mp hcal
  have hneg_ε : HasLaw (fun ω ↦ -ε ω) (multivariateGaussian 0 C) P := by
    have haff :
        HasLaw (fun x : EuclideanSpace ℝ p ↦ (-1 : Matrix p p ℝ).toEuclideanLin x + 0)
          (multivariateGaussian ((-1 : Matrix p p ℝ).toEuclideanLin 0 + 0)
            ((-1 : Matrix p p ℝ) * C * (-1 : Matrix p p ℝ)ᵀ))
          (multivariateGaussian 0 C) :=
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hC (-1) 0⟩
    have hcov : (-1 : Matrix p p ℝ) * C * (-1 : Matrix p p ℝ)ᵀ = C := by simp
    rw [hcov, map_zero, add_zero] at haff
    refine (haff.fun_comp hε).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp
  have hind_neg : IndepFun (fun ω ↦ uBar ω - uStar ω) (fun ω ↦ -ε ω) P :=
    hindep.comp measurable_id measurable_neg
  have hsum := hind_neg.hasLaw_add_multivariateGaussian_zero hZ hneg_ε hSigma hC
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  abel

/-- **Gaussian marginalization of a linear-Gaussian kernel.** Binding the affine-mean Gaussian
kernel `v ↦ multivariateGaussian (m₀ + A.toEuclideanLin v) CBar` against
`multivariateGaussian vBar Cm` yields `multivariateGaussian (m₀ + A.toEuclideanLin vBar)
(CBar + A * Cm * Aᵀ)`. -/
theorem bind_linearGaussianKernel_multivariateGaussian
    {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
    (vBar : EuclideanSpace ℝ d) {Cm : Matrix d d ℝ} (hCm : Cm.PosSemidef)
    (m₀ : EuclideanSpace ℝ m) (A : Matrix m d ℝ) {CBar : Matrix m m ℝ} (hCBar : CBar.PosSemidef) :
    (multivariateGaussian vBar Cm).bind
        (fun v ↦ multivariateGaussian (m₀ + A.toEuclideanLin v) CBar) =
      multivariateGaussian (m₀ + A.toEuclideanLin vBar) (CBar + A * Cm * Aᵀ) := by
  let μ₁ : Measure (EuclideanSpace ℝ d) := multivariateGaussian vBar Cm
  let μ₂ : Measure (EuclideanSpace ℝ m) := multivariateGaussian 0 CBar
  let P' : Measure (EuclideanSpace ℝ d × EuclideanSpace ℝ m) := μ₁.prod μ₂
  let φ : EuclideanSpace ℝ d × EuclideanSpace ℝ m → EuclideanSpace ℝ m :=
    fun p ↦ (m₀ + A.toEuclideanLin p.1) + p.2
  have hmean_meas : Measurable (fun v : EuclideanSpace ℝ d ↦ m₀ + A.toEuclideanLin v) := by
    fun_prop
  have hκ_meas : Measurable (fun v ↦ multivariateGaussian (m₀ + A.toEuclideanLin v) CBar) :=
    measurable_multivariateGaussian.comp (hmean_meas.prodMk measurable_const)
  have hφ_meas : Measurable φ := by fun_prop
  have hbind : μ₁.bind (fun v ↦ multivariateGaussian (m₀ + A.toEuclideanLin v) CBar) =
      P'.map φ := by
    ext s hs
    rw [Measure.bind_apply hs hκ_meas.aemeasurable, Measure.map_apply hφ_meas hs,
      Measure.prod_apply (hs.preimage hφ_meas)]
    refine lintegral_congr fun v ↦ ?_
    have hshift :
        (multivariateGaussian 0 CBar).map
            (fun ε : EuclideanSpace ℝ m ↦
              (1 : Matrix m m ℝ).toEuclideanLin ε + (m₀ + A.toEuclideanLin v)) =
          multivariateGaussian (m₀ + A.toEuclideanLin v) CBar := by
      simpa only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, map_zero, zero_add,
        Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using
        TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ m) hCBar 1 (m₀ + A.toEuclideanLin v)
    have hpre : (fun ε : EuclideanSpace ℝ m ↦
        (1 : Matrix m m ℝ).toEuclideanLin ε + (m₀ + A.toEuclideanLin v)) ⁻¹' s =
        Prod.mk v ⁻¹' (φ ⁻¹' s) := by
      ext ε
      simp [φ, add_comm]
    rw [← hshift, Measure.map_apply (by fun_prop) hs, hpre]
  have hFst : HasLaw (Prod.fst : EuclideanSpace ℝ d × EuclideanSpace ℝ m → EuclideanSpace ℝ d)
      μ₁ P' :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hSnd : HasLaw (Prod.snd : EuclideanSpace ℝ d × EuclideanSpace ℝ m → EuclideanSpace ℝ m)
      μ₂ P' :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hindFstSnd : IndepFun
      (Prod.fst : EuclideanSpace ℝ d × EuclideanSpace ℝ m → EuclideanSpace ℝ d)
      (Prod.snd : EuclideanSpace ℝ d × EuclideanSpace ℝ m → EuclideanSpace ℝ m) P' :=
    (indepFun_iff_hasLaw_prodMk_prod hFst hSnd).mpr HasLaw.id
  have hX : HasLaw (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ m ↦ m₀ + A.toEuclideanLin p.1)
      (multivariateGaussian (m₀ + A.toEuclideanLin vBar) (A * Cm * Aᵀ)) P' := by
    have haff :
        HasLaw (fun v : EuclideanSpace ℝ d ↦ A.toEuclideanLin v + m₀)
          (multivariateGaussian (A.toEuclideanLin vBar + m₀) (A * Cm * Aᵀ)) μ₁ :=
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian vBar hCm A m₀⟩
    simpa only [add_comm] using haff.fun_comp hFst
  have hind : IndepFun
      (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ m ↦ m₀ + A.toEuclideanLin p.1)
      (fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ m ↦ p.2) P' :=
    hindFstSnd.comp hmean_meas measurable_id
  have hsum : HasLaw φ
      (multivariateGaussian ((m₀ + A.toEuclideanLin vBar) + 0) (A * Cm * Aᵀ + CBar)) P' :=
    hind.hasLaw_add_multivariateGaussian hX hSnd
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hCm.mul_mul_conjTranspose_same A) hCBar
  rw [hbind, hsum.map_eq, add_zero, add_comm (A * Cm * Aᵀ) CBar]

/-- **Automatic strong calibration of symmetric idempotent precision approximations.** If
`G⁻¹ (y - mObs)` has law `multivariateGaussian 0 G⁻¹` for positive-definite `G`, and `D` is
symmetric with `D * G * D = D` (such as a subspace projection `R * (Rᵀ * G * R)⁻¹ * Rᵀ`), then
`G⁻¹ - D` is positive semidefinite and `D (y - mObs)` is strongly calibrated for `G⁻¹ (y - mObs)`
with covariance `G⁻¹ - D`. -/
theorem isStronglyCalibrated_precisionApprox_of_idempotent
    {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    {P : Measure Ω} {y : Ω → EuclideanSpace ℝ d} {mObs : EuclideanSpace ℝ d}
    {G D : Matrix d d ℝ} (hG : G.PosDef) (hDsymm : D.IsSymm) (hDidem : D * G * D = D)
    (hy : HasLaw (fun ω ↦ G⁻¹.toEuclideanLin (y ω - mObs)) (multivariateGaussian 0 G⁻¹) P) :
    (G⁻¹ - D).PosSemidef ∧
      IsStronglyCalibrated P
        (fun ω ↦ G⁻¹.toEuclideanLin (y ω - mObs))
        (fun ω ↦ D.toEuclideanLin (y ω - mObs)) (G⁻¹ - D) := by
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGsymm : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  have hDG_idem : (D * G - 1) * G⁻¹ * (D * G - 1)ᵀ = G⁻¹ - D := by
    calc (D * G - 1) * G⁻¹ * (D * G - 1)ᵀ
        = (D * G * G⁻¹ - G⁻¹) * (Gᵀ * Dᵀ - 1) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_mul,
            Matrix.transpose_one]
      _ = (D - G⁻¹) * (G * D - 1) := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv G hGdet, Matrix.mul_one, hGsymm, hDsymm.eq]
      _ = D * G * D - D - G⁻¹ * G * D + G⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc, Matrix.mul_one]
          abel
      _ = G⁻¹ - D := by
          rw [hDidem, Matrix.nonsing_inv_mul G hGdet, Matrix.one_mul]
          abel
  have hCm_psd : (G⁻¹ - D).PosSemidef := by
    rw [← hDG_idem]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.inv.posSemidef.mul_mul_conjTranspose_same (D * G - 1)
  refine ⟨hCm_psd, ?_⟩
  rw [isStronglyCalibrated_iff_sub_hasLaw hCm_psd]
  have haff :
      HasLaw (fun x : EuclideanSpace ℝ d ↦ (D * G - 1).toEuclideanLin x + 0)
        (multivariateGaussian ((D * G - 1).toEuclideanLin 0 + 0)
          ((D * G - 1) * G⁻¹ * (D * G - 1)ᵀ))
        (multivariateGaussian 0 G⁻¹) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hG.inv.posSemidef
      (D * G - 1) 0⟩
  rw [hDG_idem, add_zero, map_zero] at haff
  have hcomp := haff.fun_comp hy
  refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlin : (D * G - 1).toEuclideanLin (G⁻¹.toEuclideanLin (y ω - mObs)) =
      D.toEuclideanLin (y ω - mObs) - G⁻¹.toEuclideanLin (y ω - mObs) := by
    have hmat : (D * G - 1) * G⁻¹ = D - G⁻¹ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hGdet, Matrix.mul_one,
        Matrix.one_mul]
    have h1 := DFunLike.congr_fun
      (Matrix.toLpLin_mul 2 2 2 (D * G - 1) G⁻¹) (y ω - mObs)
    have h2 : (D * G - 1).toEuclideanLin (G⁻¹.toEuclideanLin (y ω - mObs)) =
        (D - G⁻¹).toEuclideanLin (y ω - mObs) := by
      simpa only [LinearMap.comp_apply, hmat] using h1.symm
    rw [h2]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  dsimp only
  rw [add_zero, hlin]

end MarginalCalibration

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

private def rankOneDiagFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

private lemma posSemidef_rankOneDiagFinTwo : rankOneDiagFinTwo.PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

private lemma not_posDef_rankOneDiagFinTwo : ¬ rankOneDiagFinTwo.PosDef := by
  intro h
  have hpos := h.dotProduct_mulVec_pos (x := Pi.single 1 (1 : ℝ)) (by simp)
  simp [rankOneDiagFinTwo] at hpos

private def anisoPosDefFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 2]

private lemma posDef_anisoPosDefFinTwo : anisoPosDefFinTwo.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- **Positive singular `Fin 2` witness**: there exists a probability space `(Ω, P)`, random
vectors `uStar uBar : Ω → EuclideanSpace ℝ (Fin 2)`, and a nonzero singular positive-semidefinite
covariance matrix `SigmaBar` (`SigmaBar.PosSemidef`, `¬ SigmaBar.PosDef`, `SigmaBar ≠ 0`) such that
`(uBar, SigmaBar)` is strongly calibrated for `uStar` under `P`. -/
theorem exists_singular_isStronglyCalibrated_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (uStar uBar : Ω → EuclideanSpace ℝ (Fin 2)) (SigmaBar : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧ SigmaBar.PosSemidef ∧ ¬ SigmaBar.PosDef ∧ SigmaBar ≠ 0 ∧
        IsStronglyCalibrated P uStar uBar SigmaBar := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance,
    multivariateGaussian 0 rankOneDiagFinTwo, (fun _ ↦ 0), id, rankOneDiagFinTwo,
    inferInstance, posSemidef_rankOneDiagFinTwo, not_posDef_rankOneDiagFinTwo, ?_, ?_⟩
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [rankOneDiagFinTwo] at h00
  · rw [isStronglyCalibrated_iff_sub_hasLaw posSemidef_rankOneDiagFinTwo]
    simpa only [sub_zero] using
      (HasLaw.id : HasLaw id (multivariateGaussian 0 rankOneDiagFinTwo)
        (multivariateGaussian 0 rankOneDiagFinTwo))

/-- **Positive-definite anisotropic `Fin 2` witness**: there exists a probability space `(Ω, P)`,
nonzero mean `uStar`, random vector `uBar`, and anisotropic positive-definite covariance matrix
`SigmaBar : Matrix (Fin 2) (Fin 2) ℝ` such that `(uBar, SigmaBar)` is strongly calibrated for
`uStar` under `P`. -/
theorem exists_posDef_isStronglyCalibrated_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (uStar uBar : Ω → EuclideanSpace ℝ (Fin 2)) (SigmaBar : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧ SigmaBar.PosDef ∧
        IsStronglyCalibrated P uStar uBar SigmaBar := by
  let m₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance,
    multivariateGaussian m₀ anisoPosDefFinTwo, (fun _ ↦ m₀), id, anisoPosDefFinTwo,
    inferInstance, posDef_anisoPosDefFinTwo, ?_⟩
  rw [isStronglyCalibrated_iff_sub_hasLaw posDef_anisoPosDefFinTwo.posSemidef]
  have haff :
      HasLaw
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x + (-m₀))
        (multivariateGaussian ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin m₀ + (-m₀))
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) * anisoPosDefFinTwo *
            (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ))
        (multivariateGaussian m₀ anisoPosDefFinTwo) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian
      m₀ posDef_anisoPosDefFinTwo.posSemidef 1 (-m₀)⟩
  simpa only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, add_neg_cancel, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one, ← sub_eq_add_neg] using haff

/-- **Negative `Fin 2` witness**: there exists a probability space `(Ω, P)`, random vectors
`uStar uBar : Ω → EuclideanSpace ℝ (Fin 2)`, and a positive-definite covariance matrix `SigmaBar`
such that `(uBar, SigmaBar)` fails `IsStronglyCalibrated P uStar uBar SigmaBar`. -/
theorem exists_not_isStronglyCalibrated_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (uStar uBar : Ω → EuclideanSpace ℝ (Fin 2)) (SigmaBar : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧ SigmaBar.PosDef ∧
        ¬ IsStronglyCalibrated P uStar uBar SigmaBar := by
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance,
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ), (fun _ ↦ 0), id, anisoPosDefFinTwo,
    inferInstance, posDef_anisoPosDefFinTwo, ?_⟩
  intro hcal
  have hlaw := (isStronglyCalibrated_iff_sub_hasLaw posDef_anisoPosDefFinTwo.posSemidef).mp hcal
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map id =
      multivariateGaussian 0 anisoPosDefFinTwo := by
    simpa only [sub_zero] using hlaw.map_eq
  rw [Measure.map_id] at hmap
  have hcov := congrArg TauCeti.covMatrix hmap
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
    TauCeti.Probability.covMatrix_multivariateGaussian 0
      posDef_anisoPosDefFinTwo.posSemidef] at hcov
  have h11 := congrFun (congrFun hcov 1) 1
  simp [anisoPosDefFinTwo] at h11

end Witnesses

end ProbabilityTheory
