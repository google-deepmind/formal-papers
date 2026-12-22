module

public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Symmetrization.MeanWidthBounds
public import TauCeti.Probability.Distributions.Uniform.Sphere.Norm

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Mean Norm, $MM^*$ Product, Spherical–Gaussian Identities, and Volume Bounds

This module develops the mean norm $M(K)$, the scale- and polarity-invariant $MM^*$ product
$\ell(K) = M(K) M^*(K)$, spherical–Gaussian radial-angular factorization (degrees $1$ and $3$) and
Gaussian norm expectation bounds, the polar-coordinate Jensen lower bound $M(K) \ge r(K)^{-1}$ and
universal lower bound $\ell(K) \ge 1$, and translation monotonicity of $M(K)$ and $\ell(K)$ for
origin-symmetric convex bodies on finite-dimensional real inner product spaces.

## Main declarations

- **Linear-equivalence adjoint and polarity**:
  `ConvexBody.adjointLinearEquiv`, `ConvexBody.adjointLinearEquiv_def`,
  `ConvexBody.adjointLinearEquiv_apply`, `ConvexBody.adjointLinearEquiv_symm`,
  `ConvexBody.det_adjointLinearEquiv`, `ConvexBody.zero_mem_interior_map_linearEquiv`,
  `ConvexBody.polarBody_map_linearEquiv`, `ConvexBody.innerSupportFun_map_linearEquiv`.
- **Mean norm and $MM^*$ product**:
  `ConvexBody.meanNorm`, `ConvexBody.meanNorm_def`, `ConvexBody.meanNorm_nonneg`,
  `ConvexBody.meanNorm_polarBody_eq_meanRadius`, `ConvexBody.meanRadius_polarBody_eq_meanNorm`,
  `ConvexBody.meanNorm_closedBall`, `ConvexBody.meanNorm_smul_of_pos`,
  `ConvexBody.meanNorm_antitone`, `ConvexBody.meanNorm_map_linearIsometryEquiv`,
  `ConvexBody.meanNorm_map_linearEquiv`, `ConvexBody.mmStarProduct`,
  `ConvexBody.mmStarProduct_def`, `ConvexBody.mmStarProduct_nonneg`,
  `ConvexBody.mmStarProduct_smul_of_pos`, `ConvexBody.mmStarProduct_polarBody`,
  `ConvexBody.mmStarProduct_map_linearIsometryEquiv`, `ConvexBody.mmStarProduct_closedBall`.
- **Spherical–Gaussian integral identities and Gaussian norm bounds**:
  `ConvexBody.integral_stdGaussian_eq_integral_norm_mul_uniformSphere`,
  `ConvexBody.integral_innerSupportFun_stdGaussian_eq`,
  `ConvexBody.integral_gauge_stdGaussian_eq`,
  `ConvexBody.integral_stdGaussian_posHomog3`,
  `ConvexBody.integral_norm_cube_stdGaussian_eq`,
  `ConvexBody.integrable_stdGaussian_norm_pow`,
  `ConvexBody.integrable_exp_neg_mul_norm_sq`,
  `ConvexBody.integral_norm_stdGaussian_le_sqrt_finrank`,
  `ConvexBody.sqrt_finrank_div_two_le_integral_norm_stdGaussian`,
  `ConvexBody.sqrt_finrank_div_three_le_integral_norm_stdGaussian`.
- **Polar-coordinate dual volume lower bound and $1 \le \ell(K)$**:
  `ConvexBody.inv_volumeRadius_le_meanNorm`, `ConvexBody.one_le_mmStarProduct`.
- **Translation monotonicity for origin-symmetric bodies**:
  `ConvexBody.meanNorm_le_meanNorm_vadd`, `ConvexBody.mmStarProduct_le_mmStarProduct_vadd`.

## References

* Pierre Bizeul, *Optimal MM* bounds for convex bodies*, arXiv:2607.29458 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Linear-equivalence adjoint and polarity under `GL(E)` -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma det_adjoint_eq_self (f : E →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose]
  simp

/-- The adjoint of a linear equivalence $T \colon E \simeq_{\mathbb{R}} E$ on a finite-dimensional
real inner product space, bundled explicitly as a linear equivalence with inverse
$(T^{-1})^*$. -/
def adjointLinearEquiv (T : E ≃ₗ[ℝ] E) : E ≃ₗ[ℝ] E where
  toLinearMap := LinearMap.adjoint T.toLinearMap
  invFun := LinearMap.adjoint T.symm.toLinearMap
  left_inv x := by
    apply ext_inner_left ℝ
    intro y
    change ⟪y, LinearMap.adjoint T.symm.toLinearMap (LinearMap.adjoint T.toLinearMap x)⟫ = ⟪y, x⟫
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, T.apply_symm_apply]
  right_inv x := by
    apply ext_inner_left ℝ
    intro y
    change ⟪y, LinearMap.adjoint T.toLinearMap (LinearMap.adjoint T.symm.toLinearMap x)⟫ = ⟪y, x⟫
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, T.symm_apply_apply]

/-- Definitional unfolding of `ConvexBody.adjointLinearEquiv`. -/
theorem adjointLinearEquiv_def (T : E ≃ₗ[ℝ] E) :
    (adjointLinearEquiv T).toLinearMap = LinearMap.adjoint T.toLinearMap := rfl

@[simp, grind =]
theorem adjointLinearEquiv_apply (T : E ≃ₗ[ℝ] E) (x : E) :
    adjointLinearEquiv T x = LinearMap.adjoint T.toLinearMap x := rfl

@[simp, grind =]
theorem adjointLinearEquiv_symm (T : E ≃ₗ[ℝ] E) :
    (adjointLinearEquiv T).symm = adjointLinearEquiv T.symm := rfl

@[simp, grind =]
theorem det_adjointLinearEquiv (T : E ≃ₗ[ℝ] E) :
    LinearMap.det (adjointLinearEquiv T).toLinearMap = LinearMap.det T.toLinearMap :=
  det_adjoint_eq_self T.toLinearMap

/-- Applying a linear equivalence preserves $0 \in \mathrm{int}(K)$. -/
theorem zero_mem_interior_map_linearEquiv (T : E ≃ₗ[ℝ] E) {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (K.map T.toContinuousLinearEquiv.toContinuousLinearMap : Set E) := by
  rw [coe_map]
  change (0 : E) ∈ interior (T.toContinuousLinearEquiv.toHomeomorph '' (K : Set E))
  rw [← T.toContinuousLinearEquiv.toHomeomorph.image_interior]
  exact ⟨0, hK, T.map_zero⟩

/-- Polarity of the linear image of an origin-interior convex body:
$(T(K))^\circ = (T^{-1})^*(K^\circ)$. -/
theorem polarBody_map_linearEquiv (T : E ≃ₗ[ℝ] E) (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).polarBody
        (zero_mem_interior_map_linearEquiv T hK) =
      (K.polarBody hK).map
        (adjointLinearEquiv T.symm).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext y
  constructor
  · intro hy
    refine mem_map.mpr ⟨adjointLinearEquiv T y, mem_polarBody.mpr fun x hx ↦ ?_,
      (adjointLinearEquiv T).symm_apply_apply y⟩
    rw [adjointLinearEquiv_apply, LinearMap.adjoint_inner_right]
    exact mem_polarBody.mp hy (T x) (mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hy
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hy
    refine mem_polarBody.mpr fun z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    change ⟪T x, LinearMap.adjoint T.symm.toLinearMap w⟫ ≤ 1
    rw [LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap, T.symm_apply_apply]
    exact mem_polarBody.mp hw x hx

/-- Support function of the linear image `K.map T`: $h_{T K}(x) = h_K(T^* x)$. -/
theorem innerSupportFun_map_linearEquiv (T : E ≃ₗ[ℝ] E) (K : ConvexBody E) (x : E) :
    (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).innerSupportFun x =
      K.innerSupportFun (LinearMap.adjoint T.toLinearMap x) := by
  rw [innerSupportFun_def, innerSupportFun_def, coe_map]
  congr 1
  ext r
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    change ⟪y, LinearMap.adjoint T.toLinearMap x⟫ = ⟪T.toLinearMap y, x⟫
    exact LinearMap.adjoint_inner_right T.toLinearMap y x
  · rintro ⟨y, hy, rfl⟩
    refine ⟨T y, ⟨y, hy, rfl⟩, ?_⟩
    change ⟪T.toLinearMap y, x⟫ = ⟪y, LinearMap.adjoint T.toLinearMap x⟫
    exact (LinearMap.adjoint_inner_right T.toLinearMap y x).symm

end Helpers

/-! ### Section 1: Mean norm $M(K)$ and $MM^*$ product $\ell(K)$ -/

section MeanNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **mean norm** $M(K) = \int_{\mathbb{S}^{n-1}} \|u\|_K \, d\sigma(u)$ of a convex body $K$,
defined via the Minkowski gauge `gauge (K : Set E)` integrated against
`TauCeti.Probability.uniformSphereMeasure E`. -/
def meanNorm (K : ConvexBody E) : ℝ :=
  ∫ θ : sphere (0 : E) 1, gauge (K : Set E) θ.val ∂TauCeti.Probability.uniformSphereMeasure E

/-- Definitional unfolding of `ConvexBody.meanNorm`. -/
theorem meanNorm_def (K : ConvexBody E) :
    K.meanNorm =
      ∫ θ : sphere (0 : E) 1, gauge (K : Set E) θ.val
        ∂TauCeti.Probability.uniformSphereMeasure E := rfl

/-- The mean norm of every convex body is nonnegative. -/
theorem meanNorm_nonneg (K : ConvexBody E) : 0 ≤ K.meanNorm :=
  integral_nonneg fun _ ↦ gauge_nonneg _

/-- Gauge–support polarity duality: $(K^\circ).\mathrm{meanNorm} = K.\mathrm{meanRadius}$ for any
convex body $K$ containing $0$ in its interior. -/
@[simp, grind =]
theorem meanNorm_polarBody_eq_meanRadius (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.polarBody hK).meanNorm = K.meanRadius := by
  rw [meanNorm_def, meanRadius_def]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ K.gauge_polarBody_eq_innerSupportFun hK θ.val)

/-- Dual gauge–support polarity identity: $(K^\circ).\mathrm{meanRadius} = K.\mathrm{meanNorm}$ for
any convex body $K$ containing $0$ in its interior. -/
@[simp, grind =]
theorem meanRadius_polarBody_eq_meanNorm (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.polarBody hK).meanRadius = K.meanNorm := by
  rw [meanRadius_def, meanNorm_def]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ (K.gauge_eq_innerSupportFun_polarBody hK θ.val).symm)

@[simp, grind =]
theorem meanNorm_closedBall [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    (closedBall (0 : E) _ hr.le).meanNorm = r⁻¹ := by
  rw [← meanRadius_polarBody_eq_meanNorm _ (zero_mem_interior_closedBall hr),
    polarBody_closedBall hr, meanRadius_closedBall (inv_nonneg.mpr hr.le)]

/-- Positive scaling law for `ConvexBody.meanNorm`: $M(c \cdot K) = c^{-1} M(K)$ for $c > 0$. -/
theorem meanNorm_smul_of_pos {c : ℝ} (hc : 0 < c) (K : ConvexBody E) :
    (c • K).meanNorm = c⁻¹ * K.meanNorm := by
  rw [meanNorm_def, meanNorm_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [coe_smul, gauge_smul_left_of_nonneg hc.le, Pi.smul_apply, smul_eq_mul]

/-- Antitonicity of `ConvexBody.meanNorm` under inclusion of origin-interior convex bodies:
$K \le L \implies M(L) \le M(K)$. -/
theorem meanNorm_antitone {K L : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hKL : K ≤ L) : L.meanNorm ≤ K.meanNorm := by
  have hL : (0 : E) ∈ interior (L : Set E) := interior_mono hKL hK
  rw [← meanRadius_polarBody_eq_meanNorm L hL, ← meanRadius_polarBody_eq_meanNorm K hK]
  exact meanRadius_le_of_le ((polarBody_le_polarBody_iff hL hK).mpr hKL)

@[simp, grind =]
theorem meanNorm_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    (K.map f.toLinearIsometry.toContinuousLinearMap).meanNorm = K.meanNorm := by
  rw [meanNorm_def, meanNorm_def]
  have hf_sph (x : E) (hx : x ∈ sphere (0 : E) 1) : f x ∈ sphere (0 : E) 1 := by
    simpa using hx
  have hfs_sph (x : E) (hx : x ∈ sphere (0 : E) 1) : f.symm x ∈ sphere (0 : E) 1 := by
    simpa using hx
  let e : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 :=
    { toFun := Subtype.map f.symm hfs_sph
      invFun := Subtype.map f hf_sph
      left_inv := fun x ↦ Subtype.ext (f.apply_symm_apply x.val)
      right_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.val)
      measurable_toFun := f.symm.continuous.measurable.subtype_map hfs_sph
      measurable_invFun := f.continuous.measurable.subtype_map hf_sph }
  have hmap := e.measurableEmbedding.integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure E)
    (g := fun θ : sphere (0 : E) 1 ↦ gauge (K : Set E) θ.val)
  have hpres : (TauCeti.Probability.uniformSphereMeasure E).map e =
      TauCeti.Probability.uniformSphereMeasure E := f.symm.map_uniformSphereMeasure
  rw [hpres] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Subtype.map_coe]
  rw [coe_map]
  have himg : (f.toLinearIsometry.toContinuousLinearMap : E → E) '' (K : Set E) =
      f.symm.toLinearEquiv.toLinearMap ⁻¹' (K : Set E) := by
    ext y
    simp only [mem_image, mem_preimage, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨f.symm y, hy, f.apply_symm_apply y⟩⟩
  rw [himg]
  exact LinearMap.gauge_preimage f.symm.toLinearEquiv.toLinearMap (K : Set E) θ.val

/-- Mean norm of a linear image $T(K)$ in terms of the mean radius of $(T^{-1})^*(K^\circ)$:
$M(T K) = M^*((T^{-1})^* K^\circ)$. -/
theorem meanNorm_map_linearEquiv (T : E ≃ₗ[ℝ] E) (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearEquiv.toContinuousLinearMap).meanNorm =
      ((K.polarBody hK).map
        (adjointLinearEquiv T.symm).toContinuousLinearEquiv.toContinuousLinearMap).meanRadius := by
  rw [← meanRadius_polarBody_eq_meanNorm _ (zero_mem_interior_map_linearEquiv T hK),
    polarBody_map_linearEquiv]

/-- The scale- and polarity-invariant **$MM^*$ product** $\ell(K) = M(K) M^*(K)$ of a convex body
$K$. -/
def mmStarProduct (K : ConvexBody E) : ℝ :=
  K.meanNorm * K.meanRadius

/-- Definitional unfolding of `ConvexBody.mmStarProduct`. -/
theorem mmStarProduct_def (K : ConvexBody E) :
    K.mmStarProduct = K.meanNorm * K.meanRadius := rfl

/-- The $MM^*$ product of every convex body is nonnegative. -/
theorem mmStarProduct_nonneg (K : ConvexBody E) : 0 ≤ K.mmStarProduct :=
  mul_nonneg K.meanNorm_nonneg K.meanRadius_nonneg

/-- Scale invariance of `ConvexBody.mmStarProduct`: $\ell(c \cdot K) = \ell(K)$ for $c > 0$. -/
theorem mmStarProduct_smul_of_pos {c : ℝ} (hc : 0 < c) (K : ConvexBody E) :
    (c • K).mmStarProduct = K.mmStarProduct := by
  rw [mmStarProduct_def, mmStarProduct_def, meanNorm_smul_of_pos hc,
    meanRadius_smul_of_nonneg hc.le]
  field_simp [hc.ne']

/-- Polarity invariance of `ConvexBody.mmStarProduct`: $\ell(K^\circ) = \ell(K)$ when
$0 \in \mathrm{int}(K)$. -/
@[simp, grind =]
theorem mmStarProduct_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.polarBody hK).mmStarProduct = K.mmStarProduct := by
  rw [mmStarProduct_def, mmStarProduct_def, meanNorm_polarBody_eq_meanRadius,
    meanRadius_polarBody_eq_meanNorm, mul_comm]

@[simp, grind =]
theorem mmStarProduct_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    (K.map f.toLinearIsometry.toContinuousLinearMap).mmStarProduct = K.mmStarProduct := by
  rw [mmStarProduct_def, mmStarProduct_def, meanNorm_map_linearIsometryEquiv,
    meanRadius_map_linearIsometryEquiv]

@[simp, grind =]
theorem mmStarProduct_closedBall [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    (closedBall (0 : E) _ hr.le).mmStarProduct = 1 := by
  rw [mmStarProduct_def, meanNorm_closedBall hr, meanRadius_closedBall hr.le,
    inv_mul_cancel₀ hr.ne']

/-! ### Section 2: Spherical–Gaussian integral identities and Gaussian norm bounds -/

private lemma integral_norm_stdGaussian_eq_chiMeasure :
    ∫ x : E, ‖x‖ ∂stdGaussian E =
      ∫ r : ℝ, r ∂TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1 := by
  rw [← TauCeti.Probability.stdGaussian_map_norm E]
  exact (integral_map measurable_norm.aemeasurable aestronglyMeasurable_id).symm

/-- **Spherical–Gaussian radial-angular factorization**: for any positively $1$-homogeneous
function $f \colon E \to \mathbb{R}$ whose restriction to the unit sphere is a.e. strongly
measurable under `uniformSphereMeasure E`, the standard Gaussian integral of $f$ equals
$(\int_E \|x\|\,d\gamma_n) \cdot \int_{\mathbb{S}^{n-1}} f(\theta)\,d\sigma(\theta)$. -/
theorem integral_stdGaussian_eq_integral_norm_mul_uniformSphere {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable (fun θ : sphere (0 : E) 1 ↦ f θ.val)
      (TauCeti.Probability.uniformSphereMeasure E))
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r * f x) :
    ∫ x, f x ∂stdGaussian E =
      (∫ x : E, ‖x‖ ∂stdGaussian E) *
        ∫ θ : sphere (0 : E) 1, f θ.val ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [integral_norm_stdGaussian_eq_chiMeasure]
  simpa only [smul_eq_mul] using
    TauCeti.Probability.integral_stdGaussian_of_posHomog hf_meas
      fun hr x ↦ by simpa only [smul_eq_mul] using hf_homog hr x

/-- Gaussian–spherical identity for the support function:
$\int_E h_K(x)\,d\gamma_n(x) = (\int_E \|x\|\,d\gamma_n(x)) \cdot M^*(K)$. -/
theorem integral_innerSupportFun_stdGaussian_eq (K : ConvexBody E) :
    ∫ x, K.innerSupportFun x ∂stdGaussian E =
      (∫ x : E, ‖x‖ ∂stdGaussian E) * K.meanRadius :=
  integral_stdGaussian_eq_integral_norm_mul_uniformSphere
    K.continuous_innerSupportFun_on_sphere.aestronglyMeasurable
    fun hr x ↦ K.innerSupportFun_smul_of_nonneg x hr.le

/-- Gaussian–spherical identity for the Minkowski gauge of an origin-interior convex body:
$\int_E \|x\|_K\,d\gamma_n(x) = (\int_E \|x\|\,d\gamma_n(x)) \cdot M(K)$. -/
theorem integral_gauge_stdGaussian_eq (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    ∫ x, gauge (K : Set E) x ∂stdGaussian E =
      (∫ x : E, ‖x‖ ∂stdGaussian E) * K.meanNorm := by
  rw [← meanRadius_polarBody_eq_meanNorm K hK,
    ← integral_innerSupportFun_stdGaussian_eq (K.polarBody hK)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ K.gauge_eq_innerSupportFun_polarBody hK x)

/-- Upper bound on the expected Euclidean norm of a standard Gaussian vector:
$\int_E \|x\|\,d\gamma_n(x) \le \sqrt{\dim_{\mathbb{R}} E}$. -/
theorem integral_norm_stdGaussian_le_sqrt_finrank :
    ∫ x : E, ‖x‖ ∂stdGaussian E ≤ Real.sqrt (Module.finrank ℝ E) := by
  rw [integral_norm_stdGaussian_eq_chiMeasure]
  simpa using TauCeti.Probability.integral_id_chiMeasure_le
    (k := (Module.finrank ℝ E : ℝ)) zero_le_one

/-- Lower bound $\sqrt{\dim_{\mathbb{R}} E / 2} \le \int_E \|x\|\,d\gamma_n(x)$ in positive
dimension (`[Nontrivial E]`). -/
theorem sqrt_finrank_div_two_le_integral_norm_stdGaussian [Nontrivial E] :
    Real.sqrt ((Module.finrank ℝ E : ℝ) / 2) ≤ ∫ x : E, ‖x‖ ∂stdGaussian E := by
  rw [integral_norm_stdGaussian_eq_chiMeasure]
  have hd1 : (1 : ℝ) ≤ Module.finrank ℝ E := Nat.one_le_cast.mpr Module.finrank_pos
  simpa using TauCeti.Probability.mul_sqrt_div_two_le_integral_id_chiMeasure hd1 zero_le_one

/-- Lower bound $\sqrt{\dim_{\mathbb{R}} E / 3} \le \int_E \|x\|\,d\gamma_n(x)$ in positive
dimension (`[Nontrivial E]`). -/
theorem sqrt_finrank_div_three_le_integral_norm_stdGaussian [Nontrivial E] :
    Real.sqrt ((Module.finrank ℝ E : ℝ) / 3) ≤ ∫ x : E, ‖x‖ ∂stdGaussian E := by
  refine (Real.sqrt_le_sqrt ?_).trans sqrt_finrank_div_two_le_integral_norm_stdGaussian
  have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  linarith

/-- Third Euclidean norm moment of a standard Gaussian vector in positive dimension:
$\int_E \|x\|^3\,d\gamma_n(x) = (\dim_{\mathbb{R}} E + 1) \int_E \|x\|\,d\gamma_n(x)$. -/
theorem integral_norm_cube_stdGaussian_eq [Nontrivial E] :
    ∫ x : E, ‖x‖ ^ 3 ∂stdGaussian E =
      ((Module.finrank ℝ E : ℝ) + 1) * ∫ x : E, ‖x‖ ∂stdGaussian E := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hc3 : ∫ x : E, ‖x‖ ^ 3 ∂stdGaussian E =
      ∫ r : ℝ, r ^ 3 ∂TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1 := by
    rw [← TauCeti.Probability.stdGaussian_map_norm E]
    exact (integral_map measurable_norm.aemeasurable
      (measurable_id.pow_const 3).aestronglyMeasurable).symm
  rw [hc3, integral_norm_stdGaussian_eq_chiMeasure,
    TauCeti.Probability.integral_pow_chiMeasure hd one_pos 3,
    TauCeti.Probability.integral_id_chiMeasure hd.le one_pos]
  have hshift : ((Module.finrank ℝ E : ℝ) + (3 : ℕ)) / 2 =
      ((Module.finrank ℝ E : ℝ) + 1) / 2 + 1 := by push_cast; ring
  have h2 : (2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hshift, Real.Gamma_add_one (by positivity), h2]
  ring

/-- **Degree-$3$ spherical–Gaussian factorization**: for any positively $3$-homogeneous function
$f \colon E \to \mathbb{R}$ whose restriction to the unit sphere is a.e. strongly measurable under
`uniformSphereMeasure E`, the standard Gaussian integral of $f$ equals the third Gaussian norm
moment times the uniform spherical integral of $f$. -/
theorem integral_stdGaussian_posHomog3 [Nontrivial E] {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable (fun u : sphere (0 : E) 1 ↦ f u)
      (TauCeti.Probability.uniformSphereMeasure E))
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r ^ 3 * f x) :
    ∫ x, f x ∂stdGaussian E =
      (∫ x : E, ‖x‖ ^ 3 ∂stdGaussian E) *
        ∫ u : sphere (0 : E) 1, f u ∂TauCeti.Probability.uniformSphereMeasure E := by
  have hf0 : f 0 = 0 := by
    have h := hf_homog two_pos (0 : E)
    rw [smul_zero] at h
    linarith
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv)⟩
  have hdecomp (x : E) : f x = ‖x‖ ^ 3 • f (TauCeti.sphereDirection e x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hf0]
    · conv_lhs => rw [← TauCeti.norm_smul_sphereDirection e x]
      rw [smul_eq_mul]
      exact hf_homog (norm_pos_iff.2 hx) _
  set Φ : E → sphere (0 : E) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)
  have hΦ : Measurable Φ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
  have hprod_meas : AEStronglyMeasurable (fun z : sphere (0 : E) 1 × ℝ ↦ z.2 ^ 3 • f z.1)
      ((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)) :=
    (measurable_snd.pow_const 3).aestronglyMeasurable.smul hf_meas.comp_fst
  rw [integral_congr_ae (ae_of_all _ hdecomp)]
  have hmap : ∫ x, ‖x‖ ^ 3 • f (TauCeti.sphereDirection e x) ∂stdGaussian E =
      ∫ z, z.2 ^ 3 • f z.1 ∂(stdGaussian E).map Φ :=
    (integral_map hΦ.aemeasurable
      (by rw [TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e]
          exact hprod_meas)).symm
  rw [hmap, TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e, ← integral_prod_swap]
  have hprod := integral_prod_smul (μ := TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)
    (ν := TauCeti.Probability.uniformSphereMeasure E)
    (fun r : ℝ ↦ r ^ 3) (fun u : sphere (0 : E) 1 ↦ f u)
  have hc3 : ∫ x : E, ‖x‖ ^ 3 ∂stdGaussian E =
      ∫ r : ℝ, r ^ 3 ∂TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1 := by
    rw [← TauCeti.Probability.stdGaussian_map_norm E]
    exact (integral_map measurable_norm.aemeasurable
      (measurable_id.pow_const 3).aestronglyMeasurable).symm
  rw [hc3, ← smul_eq_mul, ← hprod]
  rfl

/-- Every positive integer power of the Euclidean norm is integrable under `stdGaussian E`. -/
theorem integrable_stdGaussian_norm_pow {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun x : E ↦ ‖x‖ ^ k) (stdGaussian E) := by
  have : IsProbabilityMeasure (stdGaussian E) := inferInstance
  have hmem : MemLp (id : E → E) (k : ℝ≥0∞) (stdGaussian E) :=
    IsGaussian.memLp_id (stdGaussian E) (k : ℝ≥0∞) (by simp)
  simpa using hmem.integrable_norm_pow hk

/-- Every Gaussian-decay kernel $\exp(-\alpha \|x\|^2)$ with $\alpha > 0$ is Lebesgue integrable on
a finite-dimensional real inner product space. -/
theorem integrable_exp_neg_mul_norm_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : E ↦ Real.exp (-α * ‖x‖ ^ 2)) (volume : Measure E) := by
  set c : ℝ := Real.sqrt (2 * α)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let S : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E c hc.ne'
  have hS_det : LinearMap.det S.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' S).ne_zero
  have hgauss_int : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) (volume : Measure E) := by
    have h1 : Integrable (fun _ : E ↦ (1 : ℝ)) (stdGaussian E) := integrable_const 1
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E, integrable_withDensity_iff
      (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    have hconst : (0 : ℝ) < (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
    refine (h1.const_mul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))⁻¹).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity :
      0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))]
    field_simp [hconst.ne']
  have hpre := (S.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).measurableEmbedding
    |>.integrable_map_iff (μ := (volume : Measure E)) (g := fun y : E ↦ Real.exp (-‖y‖ ^ 2 / 2))
  have hmap_vol : Measure.map S (volume : Measure E) =
      ENNReal.ofReal |(LinearMap.det S.toLinearMap)⁻¹| • (volume : Measure E) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E)) hS_det
  rw [show (S.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv : E → E) = S from rfl,
    hmap_vol, integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hS_det))).ne' ENNReal.ofReal_ne_top] at hpre
  refine (hpre.mp hgauss_int).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply, S]
  rw [LinearEquiv.smulOfNeZero_apply, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  have hcsq : c ^ 2 = 2 * α := Real.sq_sqrt (by positivity : 0 ≤ 2 * α)
  rw [hcsq]
  congr 1
  ring

/-! ### Section 3: Dual volume lower bound and $1 \le \ell(K)$ -/

/-- **Polar-coordinate Jensen lower bound**: for any convex body $K$ with $0 \in \mathrm{int}(K)$
in a nontrivial finite-dimensional real inner product space, $r(K)^{-1} \le M(K)$. -/
theorem inv_volumeRadius_le_meanNorm [Nontrivial E] (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    K.volumeRadius⁻¹ ≤ K.meanNorm := by
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
  have hd_sub : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E := Nat.sub_add_cancel hd
  set σ := TauCeti.Probability.uniformSphereMeasure E
  have hg_cont : Continuous (fun u : sphere (0 : E) 1 ↦ gauge (K : Set E) u.val) := by
    have heq : (fun u : sphere (0 : E) 1 ↦ gauge (K : Set E) u.val) =
        fun u ↦ (K.polarBody hK).innerSupportFun u.val :=
      funext fun u ↦ K.gauge_eq_innerSupportFun_polarBody hK u.val
    rw [heq]
    exact (K.polarBody hK).continuous_innerSupportFun_on_sphere
  have hg_pos (u : sphere (0 : E) 1) : 0 < gauge (K : Set E) u.val := by
    refine (ConvexBody.gauge_pos_iff hK).mpr fun h0 ↦ ?_
    have h1 := norm_eq_of_mem_sphere u
    simp [h0] at h1
  have hvol_K : volume.real (K : Set E) =
      (Module.finrank ℝ E : ℝ)⁻¹ *
        ∫ u : sphere (0 : E) 1, (gauge (K : Set E) u.val) ^ (-(Module.finrank ℝ E : ℤ))
          ∂(volume : Measure E).toSphere := by
    have hint : Integrable ((K : Set E).indicator (fun _ ↦ (1 : ℝ))) (volume : Measure E) :=
      (integrableOn_const K.isCompact.measure_lt_top.ne).integrable_indicator
        K.isClosed.measurableSet
    rw [← integral_indicator_one K.isClosed.measurableSet]
    change ∫ x, (K : Set E).indicator (fun _ ↦ (1 : ℝ)) x ∂(volume : Measure E) = _
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    set g := gauge (K : Set E) u.val
    have hg : 0 < g := hg_pos u
    have hfun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        t ^ (Module.finrank ℝ E - 1) • (K : Set E).indicator (fun _ ↦ (1 : ℝ)) (t • u.val) =
          (Iic g⁻¹).indicator (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1)) t := by
      have hm : t • u.val ∈ (K : Set E) ↔ t ≤ g⁻¹ := by
        have h1 := ConvexBody.gauge_le_iff_mem_smul hK one_pos (x := t • u.val)
        rw [one_smul, gauge_smul_of_nonneg ht.out.le, smul_eq_mul] at h1
        rw [← h1]
        exact ⟨fun h ↦ by
            have h2 := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hg.le)
            rwa [mul_inv_cancel_right₀ hg.ne', one_mul] at h2,
          fun h ↦ by
            have h2 := mul_le_mul_of_nonneg_right h hg.le
            rwa [inv_mul_cancel₀ hg.ne'] at h2⟩
      by_cases htg : t ≤ g⁻¹
      · rw [indicator_of_mem (hm.mpr htg), indicator_of_mem htg, smul_eq_mul, mul_one]
      · rw [indicator_of_notMem (mt hm.mp htg), indicator_of_notMem htg, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, ← intervalIntegral.integral_of_le (inv_nonneg.mpr hg.le), integral_pow,
      hd_sub, show ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) by
        exact_mod_cast hd_sub,
      zero_pow hd.ne', sub_zero, div_eq_inv_mul, zpow_neg, zpow_natCast, inv_pow]
  have hvol_B : volume.real (Metric.closedBall (0 : E) 1) =
      (Module.finrank ℝ E : ℝ)⁻¹ * (volume : Measure E).toSphere.real Set.univ := by
    have hint : Integrable ((Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)))
        (volume : Measure E) :=
      (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne).integrable_indicator
        isClosed_closedBall.measurableSet
    rw [← integral_indicator_one isClosed_closedBall.measurableSet]
    change ∫ x, (Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)) x
      ∂(volume : Measure E) = _
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
    have hray (u : sphere (0 : E) 1) :
        ∫ t in Ioi (0 : ℝ), t ^ (Module.finrank ℝ E - 1) •
            (Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)) (t • u.val) =
          (Module.finrank ℝ E : ℝ)⁻¹ := by
      have hfun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
          t ^ (Module.finrank ℝ E - 1) •
              (Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)) (t • u.val) =
            (Iic (1 : ℝ)).indicator (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1)) t := by
        have hm : t • u.val ∈ Metric.closedBall (0 : E) 1 ↔ t ≤ 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.out.le,
            norm_eq_of_mem_sphere u, mul_one]
        by_cases ht1 : t ≤ 1
        · rw [indicator_of_mem (hm.mpr ht1), indicator_of_mem ht1, smul_eq_mul, mul_one]
        · rw [indicator_of_notMem (mt hm.mp ht1), indicator_of_notMem ht1, smul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Iic,
        Ioi_inter_Iic, ← intervalIntegral.integral_of_le zero_le_one, integral_pow, hd_sub,
        show ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) by
          exact_mod_cast hd_sub,
        one_pow, zero_pow hd.ne', sub_zero, one_div]
    simp_rw [hray]
    rw [integral_const, Measure.real, smul_eq_mul, mul_comm]
  have hratio : volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1) =
      ∫ u : sphere (0 : E) 1, (gauge (K : Set E) u.val) ^ (-(Module.finrank ℝ E : ℤ)) ∂σ := by
    rw [hvol_K, hvol_B, mul_div_mul_left _ _ (inv_ne_zero hd_pos.ne'),
      show σ = ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere from
        TauCeti.Probability.uniformSphereMeasure_def E,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← Measure.real, div_eq_inv_mul]
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  have : Nonempty (sphere (0 : E) 1) := ⟨⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩⟩
  obtain ⟨u₀, _, hu₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg_cont.continuousOn
  set c : ℝ := gauge (K : Set E) u₀.val
  have hc_pos : 0 < c := hg_pos u₀
  have hconv : ConvexOn ℝ (Ici c) (fun t : ℝ ↦ t ^ (-(Module.finrank ℝ E : ℤ))) :=
    (convexOn_zpow (-(Module.finrank ℝ E : ℤ))).subset (Ici_subset_Ioi.mpr hc_pos) (convex_Ici c)
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ (-(Module.finrank ℝ E : ℤ))) (Ici c) :=
    (continuousOn_zpow₀ _).mono fun t ht ↦ (lt_of_lt_of_le hc_pos ht).ne'
  have hint_g : Integrable (fun u : sphere (0 : E) 1 ↦ gauge (K : Set E) u.val) σ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pow : Integrable
      (fun u : sphere (0 : E) 1 ↦ (gauge (K : Set E) u.val) ^ (-(Module.finrank ℝ E : ℤ))) σ :=
    (hcont_pow.comp_continuous hg_cont fun u ↦ hu₀_min (mem_univ u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hjensen := hconv.map_integral_le hcont_pow isClosed_Ici
    (ae_of_all _ fun u ↦ hu₀_min (mem_univ u)) hint_g hint_pow
  rw [← meanNorm_def, ← hratio] at hjensen
  have hM_pos : 0 < K.meanNorm :=
    lt_of_lt_of_le hc_pos <| by
      calc c = ∫ _ : sphere (0 : E) 1, c ∂σ := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ K.meanNorm := integral_mono (integrable_const c) hint_g fun u ↦ hu₀_min (mem_univ u)
  have hvr_pos : 0 < K.volumeRadius := by
    have hvolK_pos : 0 < volume.real (K : Set E) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos
        ((isOpen_interior.measure_pos volume ⟨0, hK⟩).trans_le (measure_mono interior_subset)).ne'
        K.isCompact.measure_lt_top.ne
    have hvolB_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos
        ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
          (measure_mono Metric.ball_subset_closedBall)).ne'
        Metric.isBounded_closedBall.measure_lt_top.ne
    exact Real.rpow_pos_of_pos (div_pos hvolK_pos hvolB_pos) _
  have hvr_pow : K.volumeRadius ^ Module.finrank ℝ E =
      volume.real (K : Set E) / volume.real (Metric.closedBall (0 : E) 1) := by
    rw [volumeRadius_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg measureReal_nonneg measureReal_nonneg),
      inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← hvr_pow] at hjensen
  exact (inv_le_comm₀ hvr_pos hM_pos).mpr (le_of_pow_le_pow_left₀ hd.ne' hvr_pos.le hjensen)

/-- **Universal lower bound on the $MM^*$ product**: $1 \le \ell(K)$ for every convex body $K$ with
$0 \in \mathrm{int}(K)$ in a nontrivial finite-dimensional real inner product space, proved by
multiplying `inv_volumeRadius_le_meanNorm` with Urysohn's inequality
`ConvexBody.volumeRadius_le_meanRadius`. -/
theorem one_le_mmStarProduct [Nontrivial E] (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    1 ≤ K.mmStarProduct := by
  have hvr_pos : 0 < K.volumeRadius := by
    have hvolK_pos : 0 < volume.real (K : Set E) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos
        ((isOpen_interior.measure_pos volume ⟨0, hK⟩).trans_le (measure_mono interior_subset)).ne'
        K.isCompact.measure_lt_top.ne
    have hvolB_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos
        ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
          (measure_mono Metric.ball_subset_closedBall)).ne'
        Metric.isBounded_closedBall.measure_lt_top.ne
    exact Real.rpow_pos_of_pos (div_pos hvolK_pos hvolB_pos) _
  calc (1 : ℝ) = K.volumeRadius⁻¹ * K.volumeRadius := (inv_mul_cancel₀ hvr_pos.ne').symm
    _ ≤ K.meanNorm * K.meanRadius :=
        mul_le_mul (K.inv_volumeRadius_le_meanNorm hK) K.volumeRadius_le_meanRadius
          hvr_pos.le K.meanNorm_nonneg
    _ = K.mmStarProduct := rfl

/-! ### Section 4: Translation monotonicity for origin-symmetric convex bodies -/

/-- **Translation monotonicity of the mean norm**: if $K$ is origin-symmetric and
$0 \in \mathrm{int}(b +ᵥ K)$, then $M(K) \le M(b +ᵥ K)$. -/
theorem meanNorm_le_meanNorm_vadd {K : ConvexBody E} (hK_sym : K.IsOriginSymmetric) {b : E}
    (hb : (0 : E) ∈ interior ((b +ᵥ K : ConvexBody E) : Set E)) :
    K.meanNorm ≤ (b +ᵥ K).meanNorm := by
  have hb_set : (0 : E) ∈ interior (b +ᵥ (K : Set E)) := by simpa [coe_vadd] using hb
  have hneg_b : -b ∈ interior (K : Set E) := by
    rw [interior_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_zero] at hb_set
    exact hb_set
  have hK_int : (0 : E) ∈ interior (K : Set E) := by
    have hpos_b : b ∈ interior (K : Set E) := by
      have himg : (Homeomorph.neg E) '' (K : Set E) = (K : Set E) := by
        simpa [Set.image_neg_eq_neg] using hK_sym.neg_coe
      have hneg := (Homeomorph.neg E).image_interior (K : Set E)
      rw [himg] at hneg
      rw [← hneg]
      exact ⟨-b, hneg_b, neg_neg b⟩
    have hmid : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • (-b) = 0 := by module
    rw [← hmid]
    exact K.convex.interior hpos_b hneg_b (by norm_num) (by norm_num) (by norm_num)
  set σ := TauCeti.Probability.uniformSphereMeasure E
  have hpt (u : sphere (0 : E) 1) :
      gauge (K : Set E) u.val ≤
        (gauge ((b +ᵥ K : ConvexBody E) : Set E) u.val +
          gauge ((b +ᵥ K : ConvexBody E) : Set E) (-u.val)) / 2 := by
    have hu : u.val ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
    set g₁ := gauge ((b +ᵥ K : ConvexBody E) : Set E) u.val
    set g₂ := gauge ((b +ᵥ K : ConvexBody E) : Set E) (-u.val)
    have hg₁ : 0 < g₁ := (ConvexBody.gauge_pos_iff hb).mpr hu
    have hg₂ : 0 < g₂ := (ConvexBody.gauge_pos_iff hb).mpr (neg_ne_zero.mpr hu)
    set r₁ := g₁⁻¹
    set r₂ := g₂⁻¹
    have hr₁ : 0 < r₁ := inv_pos.mpr hg₁
    have hr₂ : 0 < r₂ := inv_pos.mpr hg₂
    have hmem₁ : r₁ • u.val ∈ (b +ᵥ K : ConvexBody E) := by
      have h1 := (ConvexBody.gauge_le_iff_mem_smul hb one_pos (x := r₁ • u.val)).mp
      rw [one_smul] at h1
      exact h1 (by rw [gauge_smul_of_nonneg hr₁.le, smul_eq_mul, inv_mul_cancel₀ hg₁.ne'])
    have hmem₂ : r₂ • (-u.val) ∈ (b +ᵥ K : ConvexBody E) := by
      have h2 := (ConvexBody.gauge_le_iff_mem_smul hb one_pos (x := r₂ • (-u.val))).mp
      rw [one_smul] at h2
      exact h2 (by rw [gauge_smul_of_nonneg hr₂.le, smul_eq_mul, inv_mul_cancel₀ hg₂.ne'])
    have hx₁ : r₁ • u.val - b ∈ K := by
      have h := mem_vadd.mp hmem₁
      simpa [sub_eq_add_neg, add_comm] using h
    have hx₂ : r₂ • u.val + b ∈ K := by
      have h := mem_vadd.mp hmem₂
      have hneg := hK_sym.neg_mem h
      convert hneg using 1
      module
    have hmid : ((r₁ + r₂) / 2) • u.val ∈ K := by
      have heq : ((r₁ + r₂) / 2) • u.val =
          (1 / 2 : ℝ) • (r₁ • u.val - b) + (1 / 2 : ℝ) • (r₂ • u.val + b) := by module
      rw [heq]
      exact K.convex hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
    have hgauge_mid : gauge (K : Set E) (((r₁ + r₂) / 2) • u.val) ≤ 1 := by
      have h1 := (ConvexBody.gauge_le_iff_mem_smul hK_int one_pos
        (x := ((r₁ + r₂) / 2) • u.val)).mpr
      rw [one_smul] at h1
      exact h1 hmid
    rw [gauge_smul_of_nonneg (by positivity), smul_eq_mul] at hgauge_mid
    have hgK_le : gauge (K : Set E) u.val ≤ 2 / (r₁ + r₂) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hhm : 2 / (r₁ + r₂) ≤ (g₁ + g₂) / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have h1 : r₁ * g₁ = 1 := inv_mul_cancel₀ hg₁.ne'
      have h2 : r₂ * g₂ = 1 := inv_mul_cancel₀ hg₂.ne'
      have hprod : (g₁ + g₂) * (r₁ + r₂) = 2 + r₁ * g₂ + r₂ * g₁ := by
        calc (g₁ + g₂) * (r₁ + r₂) = r₁ * g₁ + r₂ * g₂ + r₁ * g₂ + r₂ * g₁ := by ring
          _ = 2 + r₁ * g₂ + r₂ * g₁ := by rw [h1, h2]; ring
      have hge2 : 2 ≤ r₁ * g₂ + r₂ * g₁ := by
        have hmul : (r₁ * g₂) * (r₂ * g₁) = 1 := by
          calc (r₁ * g₂) * (r₂ * g₁) = (r₁ * g₁) * (r₂ * g₂) := by ring
            _ = 1 := by rw [h1, h2, mul_one]
        nlinarith [sq_nonneg (r₁ * g₂ - 1),
          mul_nonneg (sq_nonneg (r₁ * g₂ - 1)) (mul_pos hr₂ hg₁).le]
      linarith
    exact hgK_le.trans hhm
  have hint_K : Integrable (fun u : sphere (0 : E) 1 ↦ gauge (K : Set E) u.val) σ := by
    have heq : (fun u : sphere (0 : E) 1 ↦ gauge (K : Set E) u.val) =
        fun u ↦ (K.polarBody hK_int).innerSupportFun u.val :=
      funext fun u ↦ K.gauge_eq_innerSupportFun_polarBody hK_int u.val
    rw [heq]
    exact (K.polarBody hK_int).integrable_innerSupportFun_uniformSphereMeasure
  have hint_b : Integrable
      (fun u : sphere (0 : E) 1 ↦ gauge ((b +ᵥ K : ConvexBody E) : Set E) u.val) σ := by
    have heq : (fun u : sphere (0 : E) 1 ↦ gauge ((b +ᵥ K : ConvexBody E) : Set E) u.val) =
        fun u ↦ ((b +ᵥ K).polarBody hb).innerSupportFun u.val :=
      funext fun u ↦ (b +ᵥ K).gauge_eq_innerSupportFun_polarBody hb u.val
    rw [heq]
    exact ((b +ᵥ K).polarBody hb).integrable_innerSupportFun_uniformSphereMeasure
  have hint_b_neg : Integrable
      (fun u : sphere (0 : E) 1 ↦ gauge ((b +ᵥ K : ConvexBody E) : Set E) (-u.val)) σ := by
    have heq : (fun u : sphere (0 : E) 1 ↦ gauge ((b +ᵥ K : ConvexBody E) : Set E) (-u.val)) =
        fun u ↦ ((b +ᵥ K).polarBody hb).innerSupportFun (-u.val) :=
      funext fun u ↦ (b +ᵥ K).gauge_eq_innerSupportFun_polarBody hb (-u.val)
    rw [heq]
    exact (((b +ᵥ K).polarBody hb).continuous_innerSupportFun.comp
      continuous_subtypeVal.neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hneg_eq : ∫ u : sphere (0 : E) 1,
      gauge ((b +ᵥ K : ConvexBody E) : Set E) (-u.val) ∂σ = (b +ᵥ K).meanNorm := by
    let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    set g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun x hx ↦ by simpa using hx
    have hg : Measurable g := f.continuous.measurable.subtype_map _
    have hpres : σ.map g = σ := f.map_uniformSphereMeasure
    have hmap := integral_map (μ := σ) hg.aemeasurable
      (f := fun u : sphere (0 : E) 1 ↦ gauge ((b +ᵥ K : ConvexBody E) : Set E) u.val)
      (by rw [hpres]; exact hint_b.aestronglyMeasurable)
    rw [hpres] at hmap
    exact hmap.symm
  have hint_le : ∫ u : sphere (0 : E) 1, gauge (K : Set E) u.val ∂σ ≤
      ∫ u : sphere (0 : E) 1,
        (gauge ((b +ᵥ K : ConvexBody E) : Set E) u.val +
          gauge ((b +ᵥ K : ConvexBody E) : Set E) (-u.val)) / 2 ∂σ :=
    integral_mono hint_K ((hint_b.add hint_b_neg).div_const 2) hpt
  rw [integral_div, integral_add hint_b hint_b_neg, ← meanNorm_def, ← meanNorm_def,
    hneg_eq] at hint_le
  linarith

/-- Translating an origin-symmetric convex body $K$ so that $0 \in \mathrm{int}(b +ᵥ K)$ cannot
decrease its $MM^*$ product: $\ell(K) \le \ell(b +ᵥ K)$. -/
theorem mmStarProduct_le_mmStarProduct_vadd {K : ConvexBody E} (hK_sym : K.IsOriginSymmetric)
    {b : E} (hb : (0 : E) ∈ interior ((b +ᵥ K : ConvexBody E) : Set E)) :
    K.mmStarProduct ≤ (b +ᵥ K).mmStarProduct := by
  have hvadd_eq : b +ᵥ K = singleton b + K := by
    apply SetLike.coe_injective
    rw [coe_vadd, coe_add, coe_singleton, Set.singleton_add]
    rfl
  rw [mmStarProduct_def, mmStarProduct_def, hvadd_eq, meanRadius_translate, ← hvadd_eq]
  exact mul_le_mul_of_nonneg_right (meanNorm_le_meanNorm_vadd hK_sym hb) K.meanRadius_nonneg

end MeanNorm

end ConvexBody
