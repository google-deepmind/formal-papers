module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Statistics.Multivariate.HotellingT2
public import TauCeti.Probability.Distributions.Wishart.Agreement

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Multivariate Gaussian Linear Regression: Estimators and Fixed-Design Calibration

This module develops the estimators, orthogonal projection algebra, and exact finite-sample
Fisher--Snedecor calibration for fixed-design multivariate Gaussian linear regression, building on
Hotelling's $T^2$ calibration (`PaperLib.Statistics.Multivariate.HotellingT2`). For joint
random-design calibration and two-dimensional separation witnesses, see
`PaperLib.Statistics.Multivariate.MultivariateRegressionJoint`.

## Main declarations

* `ProbabilityTheory.multivariateRegressionDesign`,
  `ProbabilityTheory.multivariateRegressionResponse`,
  `ProbabilityTheory.multivariateRegressionOLS`,
  `ProbabilityTheory.multivariateRegressionSampleCov`,
  `ProbabilityTheory.multivariateRegressionPredStat`.
* `ProbabilityTheory.multivariateRegressionOLS_eq_mul_pinv`,
  `ProbabilityTheory.multivariateRegressionSampleCov_eq_pinv`,
  `ProbabilityTheory.multivariateRegressionSampleCov_isHermitian`,
  `ProbabilityTheory.multivariateRegressionSampleCov_posSemidef`.
* `ProbabilityTheory.ae_posDef_samplePredCov_of_posDef_mul_transpose`,
  `ProbabilityTheory.hasLaw_multivariateRegressionPredStat`,
  `ProbabilityTheory.measureReal_multivariateRegressionPredEllipsoid_eq`.

## References

* András Sasfi, Alberto Padoan, Ivan Markovsky, Florian Dörfler, *Gaussian behaviors and
  stochastic data-driven control*, arXiv:2607.15949 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace Kronecker

namespace ProbabilityTheory

/-! ### 1. Multivariate Linear Regression Estimators and Prediction Statistic -/

section Definitions

/-- Predictor block $X \in \mathbb{R}^{d \times D}$ extracted from a joint sample matrix
$W \in \mathbb{R}^{(d + p) \times D}$. -/
def multivariateRegressionDesign {d p D : ℕ}
    (W : Matrix (Fin d ⊕ Fin p) (Fin D) ℝ) : Matrix (Fin d) (Fin D) ℝ :=
  W.submatrix Sum.inl id

/-- Response block $Y \in \mathbb{R}^{p \times D}$ extracted from a joint sample matrix
$W \in \mathbb{R}^{(d + p) \times D}$. -/
def multivariateRegressionResponse {d p D : ℕ}
    (W : Matrix (Fin d ⊕ Fin p) (Fin D) ℝ) : Matrix (Fin p) (Fin D) ℝ :=
  W.submatrix Sum.inr id

/-- Ordinary least-squares regression coefficient matrix
$\widehat{M} = Y X^\top (X X^\top)^{-1}$. -/
def multivariateRegressionOLS {d p D : ℕ}
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ) :
    Matrix (Fin p) (Fin d) ℝ :=
  Y * Xᵀ * (X * Xᵀ)⁻¹

/-- Sample residual covariance estimator
$\widehat{\Sigma} = \frac{1}{D} Y (I_D - X^\top (X X^\top)^{-1} X) Y^\top$. -/
def multivariateRegressionSampleCov {d p D : ℕ}
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 / (D : ℝ)) • (Y * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * Yᵀ)

/-- Finite-sample calibrated Hotelling $T^2$ prediction statistic
$\frac{D - (d + p) + 1}{D p}
\frac{\langle y_0 - \widehat{M} x_0, \widehat{\Sigma}^{-1} (y_0 - \widehat{M} x_0) \rangle}
{1 + \langle x_0, (X X^\top)^{-1} x_0 \rangle}$. -/
def multivariateRegressionPredStat (d p D : ℕ)
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (((D - (d + p) + 1 : ℕ) : ℝ) / ((D : ℝ) * p)) *
    (⟪y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀,
      (multivariateRegressionSampleCov X Y)⁻¹.toEuclideanLin
        (y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀)⟫ /
      (1 + ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫))

@[simp, grind =]
theorem multivariateRegressionDesign_apply {d p D : ℕ}
    (W : Matrix (Fin d ⊕ Fin p) (Fin D) ℝ) (i : Fin d) (j : Fin D) :
    multivariateRegressionDesign W i j = W (Sum.inl i) j := rfl

@[simp, grind =]
theorem multivariateRegressionResponse_apply {d p D : ℕ}
    (W : Matrix (Fin d ⊕ Fin p) (Fin D) ℝ) (i : Fin p) (j : Fin D) :
    multivariateRegressionResponse W i j = W (Sum.inr i) j := rfl

theorem multivariateRegressionOLS_def {d p D : ℕ}
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ) :
    multivariateRegressionOLS X Y = Y * Xᵀ * (X * Xᵀ)⁻¹ := rfl

@[simp]
theorem multivariateRegressionOLS_apply {d p D : ℕ}
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ) (i : Fin p) (j : Fin d) :
    multivariateRegressionOLS X Y i j = (Y * Xᵀ * (X * Xᵀ)⁻¹) i j := rfl

theorem multivariateRegressionSampleCov_def {d p D : ℕ}
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ) :
    multivariateRegressionSampleCov X Y =
      (1 / (D : ℝ)) • (Y * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * Yᵀ) := rfl

@[simp]
theorem multivariateRegressionSampleCov_apply {d p D : ℕ}
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ) (i j : Fin p) :
    multivariateRegressionSampleCov X Y i j =
      (1 / (D : ℝ)) *
        (Y * ((1 : Matrix (Fin D) (Fin D) ℝ) - Xᵀ * (X * Xᵀ)⁻¹ * X) * Yᵀ) i j := rfl

theorem multivariateRegressionPredStat_def (d p D : ℕ)
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin p)) :
    multivariateRegressionPredStat d p D X Y x₀ y₀ =
      (((D - (d + p) + 1 : ℕ) : ℝ) / ((D : ℝ) * p)) *
        (⟪y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀,
          (multivariateRegressionSampleCov X Y)⁻¹.toEuclideanLin
            (y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀)⟫ /
          (1 + ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫)) := rfl

end Definitions

/-! ### 2. Orthogonal Projection Algebra and Pseudoinverse Equivalence -/

section ProjectionAlgebra

private lemma vecMul_injective_of_posDef_mul_transpose {d D : ℕ}
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef) :
    Function.Injective X.vecMul := by
  intro v₁ v₂ hv
  have hsub : (v₁ - v₂) ᵥ* X = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply, sub_eq_zero]
    exact congrFun hv j
  have h0 : star (v₁ - v₂) ⬝ᵥ ((X * Xᵀ) *ᵥ (v₁ - v₂)) = 0 := by
    have hmul : (X * Xᵀ) *ᵥ (v₁ - v₂) = 0 := by
      rw [← Matrix.vecMul_transpose]
      simp [Matrix.transpose_mul, ← Matrix.vecMul_vecMul, hsub]
    simp [hmul]
  by_contra hne
  exact (hX.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)).ne' h0

/-- When $X X^\top \succ 0$, the OLS estimator `multivariateRegressionOLS X Y` equals
$Y X^\dagger$. -/
theorem multivariateRegressionOLS_eq_mul_pinv {d p D : ℕ}
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef) (Y : Matrix (Fin p) (Fin D) ℝ) :
    multivariateRegressionOLS X Y = Y * X.pinv := by
  have hinj : Function.Injective X.vecMul := vecMul_injective_of_posDef_mul_transpose hX
  rw [multivariateRegressionOLS_def, Matrix.pinv_eq_of_vecMul_injective hinj, Matrix.mul_assoc]
  rfl

/-- When $X X^\top \succ 0$, `multivariateRegressionSampleCov X Y` equals
$\frac{1}{D} Y (I_D - X^\dagger X) Y^\top$. -/
theorem multivariateRegressionSampleCov_eq_pinv {d p D : ℕ}
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef) (Y : Matrix (Fin p) (Fin D) ℝ) :
    multivariateRegressionSampleCov X Y = (1 / (D : ℝ)) • (Y * (1 - X.pinv * X) * Yᵀ) := by
  have hinj : Function.Injective X.vecMul := vecMul_injective_of_posDef_mul_transpose hX
  rw [multivariateRegressionSampleCov_def, Matrix.pinv_eq_of_vecMul_injective hinj]
  rfl

/-- Symmetry (real Hermitianness) of `multivariateRegressionSampleCov X Y`. -/
theorem multivariateRegressionSampleCov_isHermitian {d p D : ℕ}
    (X : Matrix (Fin d) (Fin D) ℝ) (Y : Matrix (Fin p) (Fin D) ℝ) :
    (multivariateRegressionSampleCov X Y).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    multivariateRegressionSampleCov_def, Matrix.transpose_smul]
  congr 1
  have hXXT : (X * Xᵀ)ᵀ = X * Xᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hinvT : ((X * Xᵀ)⁻¹)ᵀ = (X * Xᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hXXT]
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose, hinvT, Matrix.mul_assoc]

/-- Existence of an orthonormal complement basis $U \in \mathbb{R}^{(D - d) \times D}$ to the row
space of $X$ whenever $X X^\top \succ 0$ and $d \le D$. -/
theorem exists_orthonormal_complement_matrix {d D : ℕ} (hd : d ≤ D)
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef) :
    ∃ U : Matrix (Fin (D - d)) (Fin D) ℝ,
      U * Uᵀ = 1 ∧ X * Uᵀ = 0 ∧ Uᵀ * U = 1 - Xᵀ * (X * Xᵀ)⁻¹ * X := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin D)) := LinearMap.range Xᵀ.toEuclideanLin
  have hinjXT : Function.Injective Xᵀ.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : Xᵀ *ᵥ v.ofLp = 0 := by
      ext k
      have hk := congrArg (fun z : EuclideanSpace ℝ (Fin D) ↦ z k) hv
      simpa [Matrix.toLpLin_apply] using hk
    have h0 : star v.ofLp ⬝ᵥ ((X * Xᵀ) *ᵥ v.ofLp) = 0 := by
      rw [← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero, dotProduct_zero]
    by_contra hv0
    have hof : v.ofLp ≠ 0 := fun h ↦ hv0 (WithLp.ofLp_injective _ h)
    exact (hX.dotProduct_mulVec_pos hof).ne' h0
  have hfinV : Module.finrank ℝ V = d := by
    rw [LinearMap.finrank_range_of_inj hinjXT, finrank_euclideanSpace_fin]
  have hadd := V.finrank_add_finrank_orthogonal
  rw [hfinV, finrank_euclideanSpace_fin] at hadd
  have hfinVo : Module.finrank ℝ Vᗮ = D - d := by omega
  let b : OrthonormalBasis (Fin (D - d)) ℝ Vᗮ :=
    (stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hfinVo)
  let U : Matrix (Fin (D - d)) (Fin D) ℝ := Matrix.of fun r k ↦ (b r : EuclideanSpace ℝ (Fin D)) k
  have hXUT : X * Uᵀ = 0 := by
    ext i r
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.zero_apply]
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have hinner : ⟪Xᵀ.toEuclideanLin ei, (b r : EuclideanSpace ℝ (Fin D))⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ ei) (b r).property
    have hsum : ⟪Xᵀ.toEuclideanLin ei, (b r : EuclideanSpace ℝ (Fin D))⟫ =
        ∑ k : Fin D, X i k * (b r : EuclideanSpace ℝ (Fin D)) k := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [ei, Matrix.toLpLin_apply, mul_comm]
    rwa [← hsum]
  refine ⟨U, ?_, hXUT, ?_⟩
  · ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∑ x : Fin D, (b r : EuclideanSpace ℝ (Fin D)) x *
        (b s : EuclideanSpace ℝ (Fin D)) x = ⟪b r, b s⟫ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1]
    exact orthonormal_iff_ite.mp b.orthonormal r s
  · apply Matrix.toEuclideanLin.injective
    ext v k
    have hv_decomp : v = V.starProjection v + Vᗮ.starProjection v :=
      (Submodule.starProjection_add_starProjection_orthogonal v).symm
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin d),
        V.starProjection v = Xᵀ.toEuclideanLin w := by
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Submodule.starProjection_apply_mem V v)
      exact ⟨w, hw.symm⟩
    have toEuclideanLin_mul_apply : ∀ {a b c : ℕ} (M₁ : Matrix (Fin a) (Fin b) ℝ)
        (M₂ : Matrix (Fin b) (Fin c) ℝ) (z : EuclideanSpace ℝ (Fin c)),
        (M₁ * M₂).toEuclideanLin z = M₁.toEuclideanLin (M₂.toEuclideanLin z) := by
      intro a b c M₁ M₂ z
      ext r
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hU_mul_XT : U * Xᵀ = 0 := by
      rw [← Matrix.transpose_transpose U, ← Matrix.transpose_mul, hXUT, Matrix.transpose_zero]
    have hXXT_inv : (X * Xᵀ)⁻¹ * (X * Xᵀ) = 1 :=
      Matrix.nonsing_inv_mul _ hX.det_pos.ne'.isUnit
    have h1_v1 : (Uᵀ * U).toEuclideanLin (Xᵀ.toEuclideanLin w) = 0 := by
      rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, hU_mul_XT, Matrix.mul_zero, map_zero]
      rfl
    have h2_v1 : (1 - Xᵀ * (X * Xᵀ)⁻¹ * X).toEuclideanLin (Xᵀ.toEuclideanLin w) = 0 := by
      have hassoc : (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * Xᵀ = 0 := by
        calc (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * Xᵀ
            = Xᵀ - Xᵀ * ((X * Xᵀ)⁻¹ * (X * Xᵀ)) := by
                rw [Matrix.sub_mul, Matrix.one_mul]
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hXXT_inv, Matrix.mul_one, sub_self]
      rw [← toEuclideanLin_mul_apply, hassoc, map_zero]
      rfl
    set v2 : EuclideanSpace ℝ (Fin D) := Vᗮ.starProjection v
    have hv2_mem : v2 ∈ Vᗮ := Submodule.starProjection_apply_mem Vᗮ v
    have hX_v2 : X.toEuclideanLin v2 = 0 := by
      ext i
      let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
      have h0 : ⟪Xᵀ.toEuclideanLin ei, v2⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ ei) hv2_mem
      have h1 : ⟪Xᵀ.toEuclideanLin ei, v2⟫ = (X.toEuclideanLin v2) i := by
        rw [PiLp.inner_apply]
        simp [ei, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
      simpa using h1.symm.trans h0
    have h2_v2 : (1 - Xᵀ * (X * Xᵀ)⁻¹ * X).toEuclideanLin v2 = v2 := by
      have hsub : (1 - Xᵀ * (X * Xᵀ)⁻¹ * X).toEuclideanLin v2 =
          (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin v2 -
            (Xᵀ * (X * Xᵀ)⁻¹).toEuclideanLin (X.toEuclideanLin v2) := by
        rw [map_sub, ← toEuclideanLin_mul_apply]
        rfl
      rw [hsub, hX_v2, map_zero, sub_zero]
      ext j
      simp
    have h1_v2 : (Uᵀ * U).toEuclideanLin v2 = v2 := by
      have hrepr := (b.sum_repr (⟨v2, hv2_mem⟩ : Vᗮ)).symm
      simp_rw [OrthonormalBasis.repr_apply_apply b] at hrepr
      have hcoe_repr : v2 = ∑ r : Fin (D - d),
          ⟪(b r : EuclideanSpace ℝ (Fin D)), v2⟫ • (b r : EuclideanSpace ℝ (Fin D)) := by
        have hc := congrArg (Subtype.val : Vᗮ → EuclideanSpace ℝ (Fin D)) hrepr
        simpa [Submodule.coe_inner] using hc
      conv_rhs => rw [hcoe_repr]
      ext j
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, U, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    conv_lhs => rw [hv_decomp, hw, map_add, h1_v1, zero_add, h1_v2]
    conv_rhs => rw [hv_decomp, hw, map_add, h2_v1, zero_add, h2_v2]

/-- Residual projection identity for linear model $Y = M X + E$ when $X X^\top \succ 0$:
$Y (I_D - X^\top (X X^\top)^{-1} X) Y^\top = E (I_D - X^\top (X X^\top)^{-1} X) E^\top$. -/
theorem residual_eq_noise_proj {d p D : ℕ}
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef)
    (M : Matrix (Fin p) (Fin d) ℝ) (E : Matrix (Fin p) (Fin D) ℝ) :
    let Y := M * X + E
    Y * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * Yᵀ = E * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * Eᵀ := by
  intro Y
  set P : Matrix (Fin D) (Fin D) ℝ := 1 - Xᵀ * (X * Xᵀ)⁻¹ * X
  have hXXT : (X * Xᵀ) * (X * Xᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hX.det_pos.ne'.isUnit
  have hXP : X * P = 0 := by
    calc X * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X)
        = X - ((X * Xᵀ) * (X * Xᵀ)⁻¹) * X := by
            rw [Matrix.mul_sub, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hXXT, Matrix.one_mul, sub_self]
  have hPT : Pᵀ = P := by
    have hinvT : ((X * Xᵀ)⁻¹)ᵀ = (X * Xᵀ)⁻¹ := hX.posSemidef.inv.isHermitian.eq
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hinvT, Matrix.mul_assoc]
  have hPXt : P * Xᵀ = 0 := by
    have ht := congrArg Matrix.transpose hXP
    rwa [Matrix.transpose_mul, hPT, Matrix.transpose_zero] at ht
  calc (M * X + E) * P * (M * X + E)ᵀ
      = (M * (X * P) + E * P) * (Xᵀ * Mᵀ + Eᵀ) := by
          rw [Matrix.add_mul, Matrix.mul_assoc M X P, Matrix.transpose_add, Matrix.transpose_mul]
    _ = (E * P) * (Xᵀ * Mᵀ) + (E * P) * Eᵀ := by
          rw [hXP, Matrix.mul_zero, zero_add, Matrix.mul_add]
    _ = E * (P * Xᵀ) * Mᵀ + E * P * Eᵀ := by
          simp only [Matrix.mul_assoc]
    _ = E * P * Eᵀ := by
          rw [hPXt, Matrix.mul_zero, Matrix.zero_mul, zero_add]

/-- Prediction error decomposition $y_0 - \widehat{M} x_0 = e_0 - E X^\top (X X^\top)^{-1} x_0$
for $Y = M X + E$ and $y_0 = M x_0 + e_0$ when $X X^\top \succ 0$. -/
private lemma predErr_eq_noise_diff {d p D : ℕ}
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef)
    (M : Matrix (Fin p) (Fin d) ℝ) (E : Matrix (Fin p) (Fin D) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (e₀ : EuclideanSpace ℝ (Fin p)) :
    let Y := M * X + E
    let y₀ := M.toEuclideanLin x₀ + e₀
    y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀ =
      e₀ - (E * Xᵀ * (X * Xᵀ)⁻¹).toEuclideanLin x₀ := by
  intro Y y₀
  have hXXT : (X * Xᵀ) * (X * Xᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hX.det_pos.ne'.isUnit
  have hOLS : multivariateRegressionOLS X Y = M + E * Xᵀ * (X * Xᵀ)⁻¹ := by
    rw [multivariateRegressionOLS_def]
    calc (M * X + E) * Xᵀ * (X * Xᵀ)⁻¹
        = M * ((X * Xᵀ) * (X * Xᵀ)⁻¹) + E * Xᵀ * (X * Xᵀ)⁻¹ := by
            rw [Matrix.add_mul, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = M + E * Xᵀ * (X * Xᵀ)⁻¹ := by rw [hXXT, Matrix.mul_one]
  have hlin : (M + E * Xᵀ * (X * Xᵀ)⁻¹).toEuclideanLin x₀ =
      M.toEuclideanLin x₀ + (E * Xᵀ * (X * Xᵀ)⁻¹).toEuclideanLin x₀ := by
    ext i
    simp [Matrix.toLpLin_apply]
  rw [hOLS, hlin]
  dsimp only [y₀]
  abel

/-- Positive semidefiniteness of `multivariateRegressionSampleCov X Y`
whenever $X X^\top \succ 0$. -/
theorem multivariateRegressionSampleCov_posSemidef {d p D : ℕ}
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef) (Y : Matrix (Fin p) (Fin D) ℝ) :
    (multivariateRegressionSampleCov X Y).PosSemidef := by
  rw [multivariateRegressionSampleCov_def]
  set P : Matrix (Fin D) (Fin D) ℝ := 1 - Xᵀ * (X * Xᵀ)⁻¹ * X
  have hXXT : (X * Xᵀ) * (X * Xᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hX.det_pos.ne'.isUnit
  have hinvT : ((X * Xᵀ)⁻¹)ᵀ = (X * Xᵀ)⁻¹ := hX.posSemidef.inv.isHermitian.eq
  have hPT : Pᵀ = P := by
    simp only [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hinvT, Matrix.mul_assoc]
  have hPP : P * P = P := by
    calc (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X)
        = P - P * Xᵀ * (X * Xᵀ)⁻¹ * X := by
            rw [Matrix.mul_sub, Matrix.mul_one]
            simp only [P, Matrix.mul_assoc]
      _ = P := by
            have hPXt : P * Xᵀ = 0 := by
              have hXP : X * P = 0 := by
                calc X * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X)
                    = X - ((X * Xᵀ) * (X * Xᵀ)⁻¹) * X := by
                        rw [Matrix.mul_sub, Matrix.mul_one]
                        simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hXXT, Matrix.one_mul, sub_self]
              have ht := congrArg Matrix.transpose hXP
              rwa [Matrix.transpose_mul, hPT, Matrix.transpose_zero] at ht
            rw [hPXt, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hGram : Y * P * Yᵀ = (Y * P) * (Y * P)ᴴ := by
    have hPconj : Pᴴ = P := hPT
    calc Y * P * Yᵀ
        = Y * (P * Pᴴ) * Yᵀ := by rw [hPconj, hPP]
      _ = (Y * P) * (Y * P)ᴴ := by
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hPT,
            Matrix.mul_assoc]
  rw [hGram]
  exact (Matrix.posSemidef_self_mul_conjTranspose (Y * P)).smul (by positivity)

end ProjectionAlgebra

/-! ### 3. Stacking Independent Multivariate Gaussians and Fixed-Design Calibration -/

section StackingAndCalibration

private def piLpProdEquiv (ι : Type*) (p : ℕ) [Fintype ι] :
    PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin p)) ≃L[ℝ] EuclideanSpace ℝ (ι × Fin p) where
  toFun x := WithLp.toLp 2 fun ij : ι × Fin p ↦ x ij.1 ij.2
  invFun y := WithLp.toLp 2 fun i : ι ↦ WithLp.toLp 2 fun j : Fin p ↦ y (i, j)
  left_inv x := by ext i j; rfl
  right_inv y := by ext ⟨i, j⟩; rfl
  map_add' x y := by ext ⟨i, j⟩; rfl
  map_smul' c x := by ext ⟨i, j⟩; rfl
  continuous_toFun := LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun x : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin p)) ↦
         WithLp.toLp 2 fun ij : ι × Fin p ↦ x ij.1 ij.2
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin p)) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin p))
  continuous_invFun := LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun y : EuclideanSpace ℝ (ι × Fin p) ↦
         WithLp.toLp 2 fun i : ι ↦ WithLp.toLp 2 fun j : Fin p ↦ y (i, j)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℝ (ι × Fin p) →ₗ[ℝ] PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin p)))

private lemma inner_piLpProdEquiv (ι : Type*) (p : ℕ) [Fintype ι]
    (x y : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin p))) :
    ⟪piLpProdEquiv ι p x, piLpProdEquiv ι p y⟫ = ⟪x, y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, piLpProdEquiv,
    Fintype.sum_prod_type]
  rfl

private lemma inv_smul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℝ) (ha : a ≠ 0) (A : Matrix n n ℝ) : (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  · have hA' : ¬ IsUnit (a • A) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, IsUnit.mul_iff, not_and_or]
      exact Or.inr (fun h ↦ hA ((Matrix.isUnit_iff_isUnit_det A).mpr h))
    rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_non_unit _ hA', Ring.inverse_non_unit _ hA, smul_zero]

/-- Linear pushforward of a centered multivariate Gaussian law. -/
theorem hasLaw_matrix_toEuclideanLin {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (L : Matrix κ ι ℝ) :
    HasLaw (fun ω ↦ L.toEuclideanLin (X ω)) (multivariateGaussian 0 (L * S * Lᵀ)) P := by
  have hAff : HasLaw (fun z : EuclideanSpace ℝ ι ↦ L.toEuclideanLin z + 0)
      (multivariateGaussian (L.toEuclideanLin 0 + 0) (L * S * Lᵀ))
      (multivariateGaussian 0 S) :=
    ⟨(L.toEuclideanLin.continuous_of_finiteDimensional.measurable.add_const 0).aemeasurable,
      map_affine_multivariateGaussian 0 hS L 0⟩
  simpa only [map_zero, add_zero, Function.comp_def] using hAff.comp hX

/-- Stacking an independent family of centered `multivariateGaussian 0 S` vectors yields
`multivariateGaussian 0 ((1 : Matrix ι ι ℝ) ⊗ₖ S)`. -/
theorem hasLaw_stack_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (X : ι → Ω → EuclideanSpace ℝ (Fin p))
    (hXIndep : iIndepFun X P)
    (hXLaw : ∀ t, HasLaw (X t) (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun ti : ι × Fin p ↦ X ti.1 ω ti.2)
      (multivariateGaussian 0 ((1 : Matrix ι ι ℝ) ⊗ₖ S)) P := by
  let X' : ι → Ω → EuclideanSpace ℝ (Fin p) := fun t ↦ (hXLaw t).aemeasurable.mk (X t)
  have hX'Meas : ∀ t, Measurable (X' t) := fun t ↦ (hXLaw t).aemeasurable.measurable_mk
  have hX'ae : ∀ t, X t =ᵐ[P] X' t := fun t ↦ (hXLaw t).aemeasurable.ae_eq_mk
  have hX'Indep : iIndepFun X' P := hXIndep.congr hX'ae
  have hX'Law : ∀ t, HasLaw (X' t) (multivariateGaussian 0 S) P :=
    fun t ↦ (hXLaw t).congr (hX'ae t).symm
  let XStack : Ω → EuclideanSpace ℝ (ι × Fin p) :=
    fun ω ↦ WithLp.toLp 2 fun ti : ι × Fin p ↦ X ti.1 ω ti.2
  let X'Stack : Ω → EuclideanSpace ℝ (ι × Fin p) :=
    fun ω ↦ WithLp.toLp 2 fun ti : ι × Fin p ↦ X' ti.1 ω ti.2
  let X'Pi : Ω → PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin p)) :=
    fun ω ↦ WithLp.toLp 2 fun t : ι ↦ X' t ω
  let e := piLpProdEquiv ι p
  have hX'PiMeas : Measurable X'Pi :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin p))).measurable.comp
      (measurable_pi_iff.mpr hX'Meas)
  have hX'StackMeas : Measurable X'Stack := e.continuous.measurable.comp hX'PiMeas
  have hae_stack : X'Stack =ᵐ[P] XStack := by
    have hall : ∀ᵐ ω ∂P, ∀ t : ι, X t ω = X' t ω := ae_all_iff.mpr hX'ae
    filter_upwards [hall] with ω hω
    ext ⟨t, i⟩
    exact congrArg (fun u : EuclideanSpace ℝ (Fin p) ↦ u i) (hω t).symm
  suffices h : HasLaw X'Stack (multivariateGaussian 0 ((1 : Matrix ι ι ℝ) ⊗ₖ S)) P from
    h.congr hae_stack.symm
  refine ⟨hX'StackMeas.aemeasurable, ?_⟩
  have hProb1 : IsProbabilityMeasure (P.map X'Stack) :=
    (Measure.isProbabilityMeasure_map_iff hX'StackMeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext z
  have hChar1 : charFun (P.map X'Stack) z = charFun (P.map X'Pi) (e.symm z) := by
    change charFun (P.map (e ∘ X'Pi)) z = _
    rw [← Measure.map_map e.continuous.measurable hX'PiMeas, charFun_apply, charFun_apply,
      integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have hinner : ⟪e u, z⟫ = ⟪u, e.symm z⟫ := by
      conv_lhs => rw [← e.apply_symm_apply z]
      exact inner_piLpProdEquiv ι p u (e.symm z)
    rw [hinner]
  have hCharPi : charFun (P.map X'Pi) (e.symm z) =
      ∏ t : ι, charFun (P.map (X' t)) (e.symm z t) :=
    (iIndepFun_iff_charFun_pi (fun t ↦ (hX'Meas t).aemeasurable)).mp hX'Indep (e.symm z)
  rw [hChar1, hCharPi, charFun_multivariateGaussian (Matrix.PosSemidef.one.kronecker hS)]
  have hTerm (t : ι) : charFun (P.map (X' t)) (e.symm z t) =
      Complex.exp (- (((e.symm z t ⬝ᵥ S *ᵥ e.symm z t : ℝ) : ℂ) / 2)) := by
    rw [(hX'Law t).map_eq, charFun_multivariateGaussian hS]
    simp
  simp_rw [hTerm, ← Complex.exp_sum]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]
  congr 3
  have heSymm (t : ι) (j : Fin p) : (e.symm z t) j = z (t, j) := rfl
  simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, heSymm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single t (fun s _ hs ↦ by simp [Ne.symm hs])
    (fun h ↦ absurd (Finset.mem_univ t) h)]
  simp

/-- Unstacking a centered `multivariateGaussian 0 ((1 : Matrix ι ι ℝ) ⊗ₖ S)` vector into its
`ι` coordinate blocks produces an independent family of `multivariateGaussian 0 S` vectors. -/
theorem iIndepFun_unstack_of_hasLaw_kronecker {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω → EuclideanSpace ℝ (ι × Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 ((1 : Matrix ι ι ℝ) ⊗ₖ S)) P) :
    iIndepFun (fun t ω ↦ WithLp.toLp 2 fun j : Fin p ↦ W ω (t, j)) P ∧
      ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 fun j : Fin p ↦ W ω (t, j))
        (multivariateGaussian 0 S) P := by
  let W' : Ω → EuclideanSpace ℝ (ι × Fin p) := hW.aemeasurable.mk W
  have hW'Meas : Measurable W' := hW.aemeasurable.measurable_mk
  have hW'ae : W =ᵐ[P] W' := hW.aemeasurable.ae_eq_mk
  have hW' : HasLaw W' (multivariateGaussian 0 ((1 : Matrix ι ι ℝ) ⊗ₖ S)) P :=
    hW.congr hW'ae.symm
  let e := piLpProdEquiv ι p
  let X' : ι → Ω → EuclideanSpace ℝ (Fin p) :=
    fun t ω ↦ WithLp.toLp 2 fun j : Fin p ↦ W' ω (t, j)
  have hX'Meas : ∀ t, Measurable (X' t) := fun t ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ (PiLp.continuous_apply 2 _ (t, j)).measurable.comp hW'Meas)
  have hX'Law : ∀ t, HasLaw (X' t) (multivariateGaussian 0 S) P := by
    intro t
    let Pt : Matrix (Fin p) (ι × Fin p) ℝ :=
      Matrix.of fun i (s, j) ↦ if t = s ∧ i = j then 1 else 0
    have hPtW : X' t = fun ω ↦ Pt.toEuclideanLin (W' ω) := by
      ext ω i
      simp only [X', Pt, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single t (fun s _ hs ↦ by simp [Ne.symm hs])
        (fun h ↦ absurd (Finset.mem_univ t) h)]
      simp
    have hcov : Pt * ((1 : Matrix ι ι ℝ) ⊗ₖ S) * Ptᵀ = S := by
      ext i j
      simp only [Pt, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
      rw [Finset.sum_eq_single t (fun s _ hs ↦ by
        simp [Ne.symm hs]) (fun h ↦ absurd (Finset.mem_univ t) h)]
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by
        simp [Ne.symm hk]) (fun h ↦ absurd (Finset.mem_univ j) h)]
      rw [Finset.sum_eq_single t (fun s _ hs ↦ by
        simp [Ne.symm hs]) (fun h ↦ absurd (Finset.mem_univ t) h)]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by
        simp [Ne.symm hk]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    have haff := hasLaw_matrix_toEuclideanLin (Matrix.PosSemidef.one.kronecker hS) hW' Pt
    rwa [hcov, ← hPtW] at haff
  have hX'Indep : iIndepFun X' P := by
    rw [iIndepFun_iff_charFun_pi (fun t ↦ (hX'Meas t).aemeasurable)]
    intro z
    have hstack : (fun ω ↦ WithLp.toLp 2 fun t : ι ↦ X' t ω) = e.symm ∘ W' := by
      ext ω t j
      rfl
    rw [hstack, ← Measure.map_map e.symm.continuous.measurable hW'Meas, hW'.map_eq, charFun_apply,
      integral_map e.symm.continuous.measurable.aemeasurable (by fun_prop)]
    have hinner : (∫ x : EuclideanSpace ℝ (ι × Fin p),
        Complex.exp (⟪e.symm x, z⟫ * Complex.I) ∂multivariateGaussian 0
          ((1 : Matrix ι ι ℝ) ⊗ₖ S)) =
        charFun (multivariateGaussian 0 ((1 : Matrix ι ι ℝ) ⊗ₖ S)) (e z) := by
      rw [charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hi : ⟪e.symm x, z⟫ = ⟪x, e z⟫ := by
        have h1 : ⟪e.symm x, z⟫ = ⟪z, e.symm x⟫ := real_inner_comm _ _
        have h2 : ⟪x, e z⟫ = ⟪e z, x⟫ := real_inner_comm _ _
        rw [h1, h2]
        conv_rhs => rw [← e.apply_symm_apply x]
        exact (inner_piLpProdEquiv ι p z (e.symm x)).symm
      rw [hi]
    rw [hinner, charFun_multivariateGaussian (Matrix.PosSemidef.one.kronecker hS)]
    have hTerm (t : ι) : charFun (P.map (X' t)) (z t) =
        Complex.exp (- (((z t ⬝ᵥ S *ᵥ z t : ℝ) : ℂ) / 2)) := by
      rw [(hX'Law t).map_eq, charFun_multivariateGaussian hS]
      simp
    simp_rw [hTerm, ← Complex.exp_sum]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum]
    congr 3
    have hez (t : ι) (j : Fin p) : (e z) (t, j) = z t j := rfl
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, hez]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single t (fun s _ hs ↦ by simp [Ne.symm hs])
      (fun h ↦ absurd (Finset.mem_univ t) h)]
    simp
  have hae_coord : ∀ t, X' t =ᵐ[P] fun ω ↦ WithLp.toLp 2 fun j : Fin p ↦ W ω (t, j) := by
    intro t
    filter_upwards [hW'ae] with ω hω
    ext j
    exact (congrArg (fun u : EuclideanSpace ℝ (ι × Fin p) ↦ u (t, j)) hω).symm
  exact ⟨hX'Indep.congr hae_coord, fun t ↦ (hX'Law t).congr (hae_coord t).symm⟩

/-- **Almost-sure positive definiteness of sample residual covariance (fixed design)**:
for fixed $X \in \mathbb{R}^{d \times D}$ with $X X^\top \succ 0$ and $d + p \le D$, if
$Y = M X + E$ with $E_{\cdot, 0}, \dots, E_{\cdot, D-1} \stackrel{\text{i.i.d.}}{\sim}
\mathcal{N}_p(0, S)$ ($S \succ 0$), then `multivariateRegressionSampleCov X Y` is
almost surely positive definite. -/
theorem ae_posDef_samplePredCov_of_posDef_mul_transpose {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d p D : ℕ} (hd : d + p ≤ D)
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (M : Matrix (Fin p) (Fin d) ℝ)
    (E : Fin D → Ω → EuclideanSpace ℝ (Fin p))
    (hindep : iIndepFun E P)
    (hE : ∀ k, HasLaw (E k) (multivariateGaussian 0 S) P) :
    let Y : Ω → Matrix (Fin p) (Fin D) ℝ :=
      fun ω ↦ M * X + Matrix.of fun i k ↦ E k ω i
    ∀ᵐ ω ∂P, (multivariateRegressionSampleCov X (Y ω)).PosDef := by
  intro Y
  by_cases hp0 : p = 0
  · subst hp0
    refine ae_of_all P fun ω ↦ ⟨?_, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
    exact Matrix.isHermitian_iff_isSelfAdjoint.mp
      (multivariateRegressionSampleCov_isHermitian X (Y ω))
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hdD : d ≤ D := le_trans (Nat.le_add_right d p) hd
  obtain ⟨U, hUUT, _, hUTU⟩ := exists_orthonormal_complement_matrix hdD hX
  let E_stack : Ω → EuclideanSpace ℝ (Fin D × Fin p) :=
    fun ω ↦ WithLp.toLp 2 fun kp : Fin D × Fin p ↦ E kp.1 ω kp.2
  have hE_stack : HasLaw E_stack (multivariateGaussian 0 ((1 : Matrix (Fin D) (Fin D) ℝ) ⊗ₖ S)) P :=
    hasLaw_stack_iIndepFun hS.posSemidef E hindep hE
  let B : Matrix (Fin (D - d) × Fin p) (Fin D × Fin p) ℝ :=
    Matrix.of fun (r, i) (k, j) ↦ if i = j then U r k else 0
  let Etilde_stack : Ω → EuclideanSpace ℝ (Fin (D - d) × Fin p) :=
    fun ω ↦ B.toEuclideanLin (E_stack ω)
  have hB_cov : B * ((1 : Matrix (Fin D) (Fin D) ℝ) ⊗ₖ S) * Bᵀ =
      (1 : Matrix (Fin (D - d)) (Fin (D - d)) ℝ) ⊗ₖ S := by
    ext ⟨r, i⟩ ⟨s, j⟩
    simp only [B, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have h1 : ∀ (k : Fin D) (j' : Fin p), (∑ x : Fin D, ∑ x_1 : Fin p,
        (if i = x_1 then U r x else 0) * ((if x = k then (1 : ℝ) else 0) * S x_1 j')) =
        U r k * S i j' := by
      intro k j'
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single i (fun x_1 _ hx₁ ↦ by simp [Ne.symm hx₁])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [ite_true, one_mul]
    have h2 : ∀ k : Fin D,
        (∑ j' : Fin p, (U r k * S i j') * (if j = j' then U s k else 0)) =
        U r k * S i j * U s k := by
      intro k
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj'])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [ite_true]
    simp_rw [h1, h2]
    have hUrs : (∑ k : Fin D, U r k * U s k) = if r = s then 1 else 0 := by
      have h := congrArg (fun M : Matrix (Fin (D - d)) (Fin (D - d)) ℝ ↦ M r s) hUUT
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    have hsum_k : (∑ k : Fin D, U r k * S i j * U s k) =
        (∑ k : Fin D, U r k * U s k) * S i j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_k, hUrs]
  have hEtilde_stack_law : HasLaw Etilde_stack
      (multivariateGaussian 0 ((1 : Matrix (Fin (D - d)) (Fin (D - d)) ℝ) ⊗ₖ S)) P := by
    have h :=
      hasLaw_matrix_toEuclideanLin (Matrix.PosSemidef.one.kronecker hS.posSemidef) hE_stack B
    rwa [hB_cov] at h
  obtain ⟨hEtilde_indep, hEtilde_law⟩ :=
    iIndepFun_unstack_of_hasLaw_kronecker hS.posSemidef hEtilde_stack_law
  let W_gram : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun ω ↦ wishartGram (fun r : Fin (D - d) ↦ WithLp.toLp 2 fun i : Fin p ↦ Etilde_stack ω (r, i))
  have hp_le_Dd : p ≤ D - d := by omega
  have hW_gram_law : HasLaw W_gram (wishartGramMeasure (D - d) S) P :=
    hasLaw_wishartGram_gaussian hEtilde_law hEtilde_indep
  have hae_gram : ∀ᵐ ω ∂P, (W_gram ω : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    hW_gram_law.ae_iff (measurableSet_posDefMatrix p).mem |>.mpr
      (ae_posDef_wishartGramMeasure hS hp_le_Dd)
  filter_upwards [hae_gram] with ω hω
  let Emat : Matrix (Fin p) (Fin D) ℝ := Matrix.of fun i k ↦ E k ω i
  have hres := residual_eq_noise_proj hX M Emat
  have hcoe : (W_gram ω : Matrix (Fin p) (Fin p) ℝ) = Emat * (Uᵀ * U) * Ematᵀ := by
    ext i j
    simp only [W_gram, coe_wishartGram, Etilde_stack, B, E_stack, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.of_apply]
    have hterm : ∀ (r : Fin (D - d)) (m : Fin p),
        (∑ x : Fin D, ∑ x_1 : Fin p,
          (if m = x_1 then U r x else 0) * (E x ω).ofLp x_1) =
        ∑ k : Fin D, U r k * (E k ω).ofLp m := by
      intro r m
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single m (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁])
        (fun h ↦ absurd (Finset.mem_univ m) h)]
      simp only [ite_true]
    simp_rw [hterm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Emat, Matrix.of_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hcoe, hUTU] at hω
  have hcov_eq : multivariateRegressionSampleCov X (Y ω) =
      (1 / (D : ℝ)) • (Emat * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * Ematᵀ) := by
    change multivariateRegressionSampleCov X (M * X + Emat) = _
    rw [multivariateRegressionSampleCov_def, hres]
  rw [hcov_eq]
  exact hω.smul (by positivity)

/-- **Fixed-design exact $F_{p, D - (d + p) + 1}$ calibration of multivariate Gaussian linear
regression**: for fixed predictor matrix $X \in \mathbb{R}^{d \times D}$ with $X X^\top \succ 0$ and
$d + p \le D$, if $Y = M X + E$ and $y_0 = M x_0 + e_0$ with $e_0, E_{\cdot, 0}, \dots,
E_{\cdot, D-1} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}_p(0, S)$ ($S \succ 0$), then
`multivariateRegressionPredStat d p D X Y x₀ y₀` has law
`fisherSnedecorMeasure p (D - (d + p) + 1)`.
-/
theorem hasLaw_multivariateRegressionPredStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d p D : ℕ} (hp : 1 ≤ p) (hd : d + p ≤ D)
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (M : Matrix (Fin p) (Fin d) ℝ)
    (E : Fin D → Ω → EuclideanSpace ℝ (Fin p))
    (e₀ : Ω → EuclideanSpace ℝ (Fin p))
    (hindep : iIndepFun (fun k ↦ Option.elim k e₀ E) P)
    (he₀ : HasLaw e₀ (multivariateGaussian 0 S) P)
    (hE : ∀ k, HasLaw (E k) (multivariateGaussian 0 S) P)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let Y : Ω → Matrix (Fin p) (Fin D) ℝ :=
      fun ω ↦ M * X + Matrix.of fun i k ↦ E k ω i
    let y₀ : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ M.toEuclideanLin x₀ + e₀ ω
    HasLaw (fun ω ↦ multivariateRegressionPredStat d p D X (Y ω) x₀ (y₀ ω))
      (TauCeti.Probability.fisherSnedecorMeasure p ((D - (d + p) + 1 : ℕ) : ℝ)) P := by
  intro Y y₀
  have hdD : d ≤ D := le_trans (Nat.le_add_right d p) hd
  obtain ⟨U, hUUT, hXUT, hUTU⟩ := exists_orthonormal_complement_matrix hdD hX
  have hlaw_all : ∀ k : Option (Fin D),
      HasLaw (Option.elim k e₀ E) (multivariateGaussian 0 S) P :=
    fun k ↦ match k with
      | none => he₀
      | some k' => hE k'
  let W_stack : Ω → EuclideanSpace ℝ (Option (Fin D) × Fin p) :=
    fun ω ↦ WithLp.toLp 2 fun kp : Option (Fin D) × Fin p ↦ Option.elim kp.1 e₀ E ω kp.2
  have hW_stack : HasLaw W_stack
      (multivariateGaussian 0 ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S)) P :=
    hasLaw_stack_iIndepFun hS.posSemidef (fun k ↦ Option.elim k e₀ E) hindep hlaw_all
  let v : EuclideanSpace ℝ (Fin D) := (Xᵀ * (X * Xᵀ)⁻¹).toEuclideanLin x₀
  have hv_norm_sq : ⟪v, v⟫ = ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫ := by
    have hadj : (Xᵀ * (X * Xᵀ)⁻¹).toEuclideanLin.adjoint =
        ((X * Xᵀ)⁻¹ * X).toEuclideanLin := by
      have hT : (Xᵀ * (X * Xᵀ)⁻¹)ᵀ = (X * Xᵀ)⁻¹ * X := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose,
          ← Matrix.conjTranspose_eq_transpose_of_trivial, hX.posSemidef.inv.isHermitian.eq]
      simpa [hT] using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (Xᵀ * (X * Xᵀ)⁻¹)).symm
    have hXXT : (X * Xᵀ) * (X * Xᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hX.det_pos.ne'.isUnit
    have hprod : ((X * Xᵀ)⁻¹ * X) * (Xᵀ * (X * Xᵀ)⁻¹) = (X * Xᵀ)⁻¹ := by
      calc ((X * Xᵀ)⁻¹ * X) * (Xᵀ * (X * Xᵀ)⁻¹)
          = (X * Xᵀ)⁻¹ * ((X * Xᵀ) * (X * Xᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (X * Xᵀ)⁻¹ := by rw [hXXT, Matrix.mul_one]
    calc ⟪v, v⟫
        = ⟪x₀, (Xᵀ * (X * Xᵀ)⁻¹).toEuclideanLin.adjoint v⟫ :=
            (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫ := by
            rw [hadj, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hprod]
  let lev : ℝ := 1 + ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫
  have hlev_pos : 0 < lev := by
    have hnn : 0 ≤ ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫ := by
      rw [← hv_norm_sq]
      exact real_inner_self_nonneg
    linarith
  let c : ℝ := (√lev)⁻¹
  have hc_sq : c ^ 2 * lev = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hlev_pos.le, inv_mul_cancel₀ hlev_pos.ne']
  let A : Matrix (Fin p) (Option (Fin D) × Fin p) ℝ :=
    Matrix.of fun i (k, j) ↦ if i = j then Option.elim k c (fun k' ↦ -c * v k') else 0
  let B : Matrix (Fin (D - d) × Fin p) (Option (Fin D) × Fin p) ℝ :=
    Matrix.of fun (r, i) (k, j) ↦ if i = j then Option.elim k 0 (fun k' ↦ U r k') else 0
  let Z : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ A.toEuclideanLin (W_stack ω)
  let Etilde_stack : Ω → EuclideanSpace ℝ (Fin (D - d) × Fin p) :=
    fun ω ↦ B.toEuclideanLin (W_stack ω)
  have hS_block : ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hS.posSemidef
  have hA_cov : A * ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S) * Aᵀ = S := by
    ext i j
    simp only [A, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Fintype.sum_option,
      Option.elim_none, Option.elim_some, Option.some.injEq, ite_true]
    have hnone : ∀ j' : Fin p,
        (∑ x_1 : Fin p, (if i = x_1 then c else 0) * (1 * S x_1 j')) = c * S i j' := by
      intro j'
      rw [Finset.sum_eq_single i (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [ite_true, one_mul]
    have hsome : ∀ (k : Fin D) (j' : Fin p), (∑ x : Fin D, ∑ x_1 : Fin p,
        (if i = x_1 then -c * v x else 0) * ((if x = k then (1 : ℝ) else 0) * S x_1 j')) =
        -c * v k * S i j' := by
      intro k j'
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single i (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [ite_true, one_mul]
    have hright_none :
        (∑ j' : Fin p, (c * S i j') * (if j = j' then c else 0)) = c * S i j * c := by
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj'])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [ite_true]
    have hright_some : ∀ k : Fin D,
        (∑ j' : Fin p, (-c * v k * S i j') * (if j = j' then -c * v k else 0)) =
        -c * v k * S i j * (-c * v k) := by
      intro k
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj'])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [ite_true]
    have hzero_l : ∀ (x : Fin D) (j' : Fin p),
        (∑ x_1 : Fin p, (if i = x_1 then -c * v x else 0) *
          ((if (some x : Option (Fin D)) = none then (1 : ℝ) else 0) * S x_1 j')) = 0 := by
      intro x j'
      simp
    have hzero_r : ∀ (k : Fin D) (j' : Fin p),
        (∑ x_1 : Fin p, (if i = x_1 then c else 0) *
          ((if (none : Option (Fin D)) = some k then (1 : ℝ) else 0) * S x_1 j')) = 0 := by
      intro k j'
      simp
    simp only [hzero_l, hzero_r, Finset.sum_const_zero, add_zero, zero_add]
    simp_rw [hnone, hsome, hright_none, hright_some]
    have hsum_v : ∑ k : Fin D, (-c * v k) * (-c * v k) = c ^ 2 * ⟪v, v⟫ := by
      rw [PiLp.inner_apply]
      simp_rw [show ∀ k : Fin D, (-c * v k) * (-c * v k) = c ^ 2 * (v k * v k) by
        intro k; ring, ← Finset.mul_sum]
      rfl
    have hsum_k : (∑ x : Fin D, -c * v x * S i j * (-c * v x)) =
        (∑ k : Fin D, (-c * v k) * (-c * v k)) * S i j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_k, hsum_v]
    calc c * S i j * c + c ^ 2 * ⟪v, v⟫ * S i j
        = (c ^ 2 * (1 + ⟪v, v⟫)) * S i j := by ring
      _ = (c ^ 2 * lev) * S i j := by rw [hv_norm_sq]
      _ = S i j := by rw [hc_sq, one_mul]
  have hB_cov : B * ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S) * Bᵀ =
      (1 : Matrix (Fin (D - d)) (Fin (D - d)) ℝ) ⊗ₖ S := by
    ext ⟨r, i⟩ ⟨s, j⟩
    simp only [B, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Fintype.sum_option,
      Option.elim_none, Option.elim_some, Option.some.injEq]
    have hzero_l : ∀ (x : Fin D) (j' : Fin p),
        (∑ x_1 : Fin p, (if i = x_1 then U r x else 0) *
          ((if (some x : Option (Fin D)) = none then (1 : ℝ) else 0) * S x_1 j')) = 0 := by
      intro x j'
      simp
    have hzero_r : ∀ (k : Fin D) (j' : Fin p),
        (∑ x_1 : Fin p, (if i = x_1 then (0 : ℝ) else 0) *
          ((if (none : Option (Fin D)) = some k then (1 : ℝ) else 0) * S x_1 j')) = 0 := by
      intro k j'
      simp
    simp only [hzero_l, hzero_r, Finset.sum_const_zero, add_zero, zero_add]
    have hsome : ∀ (k : Fin D) (j' : Fin p), (∑ x : Fin D, ∑ x_1 : Fin p,
        (if i = x_1 then U r x else 0) * ((if x = k then (1 : ℝ) else 0) * S x_1 j')) =
        U r k * S i j' := by
      intro k j'
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single i (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [ite_true, one_mul]
    have hright : ∀ k : Fin D,
        (∑ j' : Fin p, (U r k * S i j') * (if j = j' then U s k else 0)) =
        U r k * S i j * U s k := by
      intro k
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj'])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [ite_true]
    simp_rw [hsome, hright]
    have hUrs : (∑ k : Fin D, U r k * U s k) = if r = s then 1 else 0 := by
      have h := congrArg (fun M : Matrix (Fin (D - d)) (Fin (D - d)) ℝ ↦ M r s) hUUT
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    have hsum_k : (∑ k : Fin D, U r k * S i j * U s k) =
        (∑ k : Fin D, U r k * U s k) * S i j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_k, hUrs]
    split_ifs <;> simp
  have hAB_cov : A * ((1 : Matrix (Option (Fin D)) (Option (Fin D)) ℝ) ⊗ₖ S) * Bᵀ = 0 := by
    ext i ⟨s, j⟩
    simp only [A, B, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Fintype.sum_option,
      Option.elim_none, Option.elim_some, Option.some.injEq, Matrix.zero_apply]
    have hzero_l : ∀ (x : Fin D) (j' : Fin p),
        (∑ x_1 : Fin p, (if i = x_1 then -c * v x else 0) *
          ((if (some x : Option (Fin D)) = none then (1 : ℝ) else 0) * S x_1 j')) = 0 := by
      intro x j'
      simp
    have hzero_r : ∀ (k : Fin D) (j' : Fin p),
        (∑ x_1 : Fin p, (if i = x_1 then c else 0) *
          ((if (none : Option (Fin D)) = some k then (1 : ℝ) else 0) * S x_1 j')) = 0 := by
      intro k j'
      simp
    have hzero_rn : ∀ j' : Fin p, (if j = j' then (0 : ℝ) else 0) = 0 := by
      intro j'
      simp
    simp only [hzero_l, hzero_r, hzero_rn, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have hsome : ∀ (k : Fin D) (j' : Fin p), (∑ x : Fin D, ∑ x_1 : Fin p,
        (if i = x_1 then -c * v x else 0) * ((if x = k then (1 : ℝ) else 0) * S x_1 j')) =
        -c * v k * S i j' := by
      intro k j'
      rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single i (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp only [ite_true, one_mul]
    have hright : ∀ k : Fin D,
        (∑ j' : Fin p, (-c * v k * S i j') * (if j = j' then U s k else 0)) =
        -c * v k * S i j * U s k := by
      intro k
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj'])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp only [ite_true]
    simp_rw [hsome, hright]
    have hvU : ∑ k : Fin D, v k * U s k = 0 := by
      have hUX : ∀ i : Fin d, (∑ k : Fin D, X i k * U s k) = 0 := by
        intro i
        have hi := congrArg (fun M : Matrix (Fin d) (Fin (D - d)) ℝ ↦ M i s) hXUT
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using hi
      have hvk : ∀ k : Fin D, v k = ∑ i : Fin d, X i k * ((X * Xᵀ)⁻¹ *ᵥ x₀.ofLp) i := by
        intro k
        simp only [v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hvk, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfac : (∑ k : Fin D, X i k * ((X * Xᵀ)⁻¹ *ᵥ x₀.ofLp) i * U s k) =
          ((X * Xᵀ)⁻¹ *ᵥ x₀.ofLp) i * (∑ k : Fin D, X i k * U s k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfac, hUX i, mul_zero]
    have hsum_k : (∑ k : Fin D, -c * v k * S i j * U s k) =
        (-c * S i j) * ∑ k : Fin D, v k * U s k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_k, hvU, mul_zero]
  have hZ_law : HasLaw Z (multivariateGaussian 0 S) P := by
    have h := hasLaw_matrix_toEuclideanLin hS_block hW_stack A
    rwa [hA_cov] at h
  have hEtilde_stack_law : HasLaw Etilde_stack
      (multivariateGaussian 0 ((1 : Matrix (Fin (D - d)) (Fin (D - d)) ℝ) ⊗ₖ S)) P := by
    have h := hasLaw_matrix_toEuclideanLin hS_block hW_stack B
    rwa [hB_cov] at h
  have hZE_indep : IndepFun Z Etilde_stack P :=
    (indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS_block hW_stack A B).mpr hAB_cov
  let Etilde : Fin (D - d) → Ω → EuclideanSpace ℝ (Fin p) :=
    fun r ω ↦ WithLp.toLp 2 fun i : Fin p ↦ Etilde_stack ω (r, i)
  obtain ⟨hEtilde_indep, hEtilde_law⟩ :=
    iIndepFun_unstack_of_hasLaw_kronecker hS.posSemidef hEtilde_stack_law
  let W_gram : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun ω ↦ wishartGram (fun r : Fin (D - d) ↦ Etilde r ω)
  have hp_le_Dd : p ≤ D - d := by omega
  have hW_gram_law : HasLaw W_gram (nonsingularWishartMeasure ((D - d : ℕ) : ℝ) S) P :=
    hasLaw_wishartGram_gaussian_nonsingularWishartMeasure hS hp_le_Dd hEtilde_law hEtilde_indep
  have hW_gram_meas :
      Measurable (fun x : EuclideanSpace ℝ (Fin (D - d) × Fin p) ↦
        wishartGram (fun r : Fin (D - d) ↦ WithLp.toLp 2 fun i : Fin p ↦ x (r, i))) :=
    measurable_wishartGram.comp (measurable_pi_iff.mpr fun r ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 _ (r, i)).measurable))
  have hZW_indep : IndepFun Z W_gram P :=
    hZE_indep.comp measurable_id hW_gram_meas
  have hT2 := hasLaw_hotellingT2_of_indep hp hp_le_Dd hS hZW_indep hZ_law hW_gram_law
  have hD_pos : (0 : ℝ) < D := by
    have : 1 ≤ D := by omega
    exact Nat.cast_pos.mpr this
  have hdeg_eq : ((D - d : ℕ) : ℝ) - p + 1 = ((D - (d + p) + 1 : ℕ) : ℝ) := by
    have h1 : d ≤ D := le_trans (Nat.le_add_right d p) hd
    have h2 : d + p ≤ D := hd
    rw [Nat.cast_sub h1, Nat.cast_add (D - (d + p)) 1, Nat.cast_sub h2, Nat.cast_add d p,
      Nat.cast_one]
    ring
  have hstat_eq : ∀ ω,
      (((D - (d + p) + 1 : ℕ) : ℝ) / p) *
          ⟪Z ω, (W_gram ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ =
        multivariateRegressionPredStat d p D X (Y ω) x₀ (y₀ ω) := by
    intro ω
    let Emat : Matrix (Fin p) (Fin D) ℝ := Matrix.of fun i k ↦ E k ω i
    have hZ_eq : Z ω = c • (y₀ ω - (multivariateRegressionOLS X (Y ω)).toEuclideanLin x₀) := by
      have herr := predErr_eq_noise_diff hX M Emat x₀ (e₀ ω)
      change Z ω = c • (y₀ ω - (multivariateRegressionOLS X (M * X + Emat)).toEuclideanLin x₀)
      rw [herr]
      ext i
      simp only [Z, A, W_stack, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.of_apply, Fintype.sum_option, Option.elim_none,
        Option.elim_some, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hnone : (∑ x : Fin p, (if i = x then c else 0) * (e₀ ω).ofLp x) = c * (e₀ ω).ofLp i := by
        rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [ite_true]
      have hsome : ∀ k : Fin D, (∑ x : Fin p, (if i = x then -c * v k else 0) * (E k ω).ofLp x) =
          -c * v k * (E k ω).ofLp i := by
        intro k
        rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [ite_true]
      rw [hnone]
      simp_rw [hsome]
      have hsumE : ∑ k : Fin D, -c * v k * (E k ω).ofLp i =
          -c * ((Emat * Xᵀ * (X * Xᵀ)⁻¹) *ᵥ x₀.ofLp) i := by
        rw [Matrix.mulVec, dotProduct]
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Emat, Matrix.of_apply]
        have hrhs : (∑ l : Fin d, (∑ m : Fin d, (∑ k : Fin D, (E k ω).ofLp i * X m k) *
            (X * Xᵀ)⁻¹ m l) * x₀.ofLp l) =
            ∑ k : Fin D, (∑ l : Fin d, (∑ m : Fin d, X m k * (X * Xᵀ)⁻¹ m l) * x₀.ofLp l) *
              (E k ω).ofLp i := by
          have h1 : ∀ l : Fin d, (∑ m : Fin d, (∑ k : Fin D, (E k ω).ofLp i * X m k) *
              (X * Xᵀ)⁻¹ m l) =
              ∑ k : Fin D, (∑ m : Fin d, X m k * (X * Xᵀ)⁻¹ m l) * (E k ω).ofLp i := by
            intro l
            have h1a : ∀ m : Fin d, (∑ k : Fin D, (E k ω).ofLp i * X m k) * (X * Xᵀ)⁻¹ m l =
                ∑ k : Fin D, (X m k * (X * Xᵀ)⁻¹ m l) * (E k ω).ofLp i := by
              intro m
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            simp_rw [h1a]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul ..).symm
          simp_rw [h1, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hrhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hvk : v k = ∑ l : Fin d, (∑ m : Fin d, X m k * (X * Xᵀ)⁻¹ m l) * x₀ l := rfl
        rw [hvk]
        ring
      rw [hsumE, Matrix.mulVec, dotProduct]
      ring
    have hW_eq : (W_gram ω : Matrix (Fin p) (Fin p) ℝ) =
        (D : ℝ) • multivariateRegressionSampleCov X (Y ω) := by
      have hres := residual_eq_noise_proj hX M Emat
      have hcoe : (W_gram ω : Matrix (Fin p) (Fin p) ℝ) = Emat * (Uᵀ * U) * Ematᵀ := by
        ext i j
        simp only [W_gram, coe_wishartGram, Etilde, Etilde_stack, B, W_stack, Matrix.sum_apply,
          Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Matrix.of_apply, Fintype.sum_option, Option.elim_none,
          Option.elim_some]
        have hterm : ∀ (r : Fin (D - d)) (m : Fin p),
            (∑ x : Fin p, (if m = x then (0 : ℝ) else 0) * (e₀ ω).ofLp x) +
              (∑ x : Fin D, ∑ x_1 : Fin p,
                (if m = x_1 then U r x else 0) * (E x ω).ofLp x_1) =
            ∑ k : Fin D, U r k * (E k ω).ofLp m := by
          intro r m
          simp only [ite_self, zero_mul, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single m (fun x₁ _ hx₁ ↦ by simp [Ne.symm hx₁])
            (fun h ↦ absurd (Finset.mem_univ m) h)]
          simp only [ite_true]
        simp_rw [hterm]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Emat, Matrix.of_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [hcoe, hUTU]
      change Emat * (1 - Xᵀ * (X * Xᵀ)⁻¹ * X) * Ematᵀ =
        (D : ℝ) • multivariateRegressionSampleCov X (M * X + Emat)
      rw [← hres, multivariateRegressionSampleCov_def, smul_smul,
        mul_one_div_cancel hD_pos.ne', one_smul]
    set err := y₀ ω - (multivariateRegressionOLS X (Y ω)).toEuclideanLin x₀
    set Shat := multivariateRegressionSampleCov X (Y ω)
    have hquad : ⟪Z ω, (W_gram ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ =
        (1 / ((D : ℝ) * lev)) * ⟪err, Shat⁻¹.toEuclideanLin err⟫ := by
      rw [hZ_eq, hW_eq, inv_smul_matrix (D : ℝ) hD_pos.ne' Shat]
      have hsmul_lin : ((D : ℝ)⁻¹ • Shat⁻¹).toEuclideanLin (c • err) =
          ((D : ℝ)⁻¹ * c) • Shat⁻¹.toEuclideanLin err := by
        ext i
        simp [Matrix.toLpLin_apply]
        ring
      rw [hsmul_lin, inner_smul_left, inner_smul_right, conj_trivial]
      have hcoeff : c * ((D : ℝ)⁻¹ * c) = 1 / ((D : ℝ) * lev) := by
        calc c * ((D : ℝ)⁻¹ * c) = (D : ℝ)⁻¹ * c ^ 2 := by ring
          _ = (D : ℝ)⁻¹ * lev⁻¹ := by
                dsimp [c]
                rw [inv_pow, Real.sq_sqrt hlev_pos.le]
          _ = 1 / ((D : ℝ) * lev) := by
                field_simp [hD_pos.ne', hlev_pos.ne']
      rw [← mul_assoc, hcoeff]
    rw [hquad, multivariateRegressionPredStat_def]
    have h1lev : (1 + ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫) ≠ 0 := hlev_pos.ne'
    dsimp only [err, Shat, lev]
    field_simp [hD_pos.ne', h1lev]
  rw [hdeg_eq] at hT2
  exact hT2.congr (ae_of_all P fun ω ↦ (hstat_eq ω).symm)

/-- Pointwise equivalence between the regression prediction ellipsoid inequality and the
normalized Fisher--Snedecor prediction statistic bound when $X X^\top \succ 0$. -/
theorem mem_predEllipsoid_iff_predStat_le {d p D : ℕ} (hp : 1 ≤ p) (hd : d + p ≤ D)
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef)
    (Y : Matrix (Fin p) (Fin D) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin p)) (q : ℝ) :
    ⟪y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀,
        (multivariateRegressionSampleCov X Y)⁻¹.toEuclideanLin
          (y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀)⟫ ≤
      ((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) *
        (1 + ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫) * q ↔
      multivariateRegressionPredStat d p D X Y x₀ y₀ ≤ q := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((D - (d + p) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let lev : ℝ := 1 + ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫
  have hlev_pos : 0 < lev := by
    have hnn : 0 ≤ ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial,
        dotProduct_comm] using hX.posSemidef.inv.dotProduct_mulVec_nonneg x₀.ofLp
    linarith
  rw [multivariateRegressionPredStat_def]
  change _ ≤ ((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) * lev * q ↔
    (((D - (d + p) + 1 : ℕ) : ℝ) / ((D : ℝ) * p)) * (_ / lev) ≤ q
  constructor
  · intro h
    calc
      (((D - (d + p) + 1 : ℕ) : ℝ) / ((D : ℝ) * p)) *
          (⟪y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀,
            (multivariateRegressionSampleCov X Y)⁻¹.toEuclideanLin
              (y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀)⟫ / lev)
          ≤ (((D - (d + p) + 1 : ℕ) : ℝ) / ((D : ℝ) * p)) *
              ((((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) * lev * q) / lev) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right h hlev_pos.le) (by positivity)
      _ = q := by field_simp [hp_pos.ne', hD_pos.ne', hden_pos.ne', hlev_pos.ne']
  · intro h
    calc
      ⟪y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀,
          (multivariateRegressionSampleCov X Y)⁻¹.toEuclideanLin
            (y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀)⟫
          = ((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) * lev *
              ((((D - (d + p) + 1 : ℕ) : ℝ) / ((D : ℝ) * p)) *
                (⟪y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀,
                  (multivariateRegressionSampleCov X Y)⁻¹.toEuclideanLin
                    (y₀ - (multivariateRegressionOLS X Y).toEuclideanLin x₀)⟫ / lev)) := by
            field_simp [hp_pos.ne', hD_pos.ne', hden_pos.ne', hlev_pos.ne']
      _ ≤ ((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) * lev * q :=
            mul_le_mul_of_nonneg_left h (by positivity)

/-- **Fixed-design exact $(1 - \varepsilon)$ prediction ellipsoid coverage**: under the hypotheses
of `hasLaw_multivariateRegressionPredStat`, for every significance level $\varepsilon \in (0, 1)$,
the prediction ellipsoid has exact probability $1 - \varepsilon$. -/
theorem measureReal_multivariateRegressionPredEllipsoid_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d p D : ℕ} (hp : 1 ≤ p) (hd : d + p ≤ D)
    {X : Matrix (Fin d) (Fin D) ℝ} (hX : (X * Xᵀ).PosDef)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (M : Matrix (Fin p) (Fin d) ℝ)
    (E : Fin D → Ω → EuclideanSpace ℝ (Fin p))
    (e₀ : Ω → EuclideanSpace ℝ (Fin p))
    (hindep : iIndepFun (fun k ↦ Option.elim k e₀ E) P)
    (he₀ : HasLaw e₀ (multivariateGaussian 0 S) P)
    (hE : ∀ k, HasLaw (E k) (multivariateGaussian 0 S) P)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let Y : Ω → Matrix (Fin p) (Fin D) ℝ :=
      fun ω ↦ M * X + Matrix.of fun i k ↦ E k ω i
    let y₀ : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ M.toEuclideanLin x₀ + e₀ ω
    P.real {ω | ⟪y₀ ω - (multivariateRegressionOLS X (Y ω)).toEuclideanLin x₀,
        (multivariateRegressionSampleCov X (Y ω))⁻¹.toEuclideanLin
          (y₀ ω - (multivariateRegressionOLS X (Y ω)).toEuclideanLin x₀)⟫ ≤
        ((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) *
          (1 + ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫) *
          (TauCeti.Probability.fisherSnedecorMeasure p
            ((D - (d + p) + 1 : ℕ) : ℝ)).quantile (1 - ε)} = 1 - ε := by
  intro Y y₀
  have hlaw := hasLaw_multivariateRegressionPredStat hp hd hX hS M E e₀ hindep he₀ hE x₀
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hden_pos : (0 : ℝ) < ((D - (d + p) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let μF := fisherSnedecorMeasure p ((D - (d + p) + 1 : ℕ) : ℝ)
  let _ : IsProbabilityMeasure μF := isProbabilityMeasure_fisherSnedecorMeasure hp_pos hden_pos
  let _ : NullSingletonClass μF := by
    dsimp [μF]
    rw [fisherSnedecorMeasure_eq_withDensity]
    infer_instance
  set q := μF.quantile (1 - ε)
  have hset : {ω | ⟪y₀ ω - (multivariateRegressionOLS X (Y ω)).toEuclideanLin x₀,
        (multivariateRegressionSampleCov X (Y ω))⁻¹.toEuclideanLin
          (y₀ ω - (multivariateRegressionOLS X (Y ω)).toEuclideanLin x₀)⟫ ≤
        ((D : ℝ) * p / ((D - (d + p) + 1 : ℕ) : ℝ)) *
          (1 + ⟪x₀, (X * Xᵀ)⁻¹.toEuclideanLin x₀⟫) * q} =
      {ω | multivariateRegressionPredStat d p D X (Y ω) x₀ (y₀ ω) ≤ q} := by
    ext ω
    exact mem_predEllipsoid_iff_predStat_le hp hd hX (Y ω) x₀ (y₀ ω) q
  rw [hset, hlaw.measureReal_eq (p := fun t : ℝ ↦ t ≤ q) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real]
  exact Measure.cdf_quantile_of_noAtoms μF (sub_pos.mpr hε.2) (sub_lt_self 1 hε.1)

end StackingAndCalibration

end ProbabilityTheory
