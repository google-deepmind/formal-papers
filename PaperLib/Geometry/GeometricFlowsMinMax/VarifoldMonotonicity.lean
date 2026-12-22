module

public import PaperLib.MeasureTheory.Geometric.Varifold

import PaperLib.MeasureTheory.Geometric.VarifoldExcess
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Allard's Monotonicity Formula and Gaussian Self-Shrinker Functionals

Allard's smoothed and sharp radial monotonicity theory for stationary `k`-varifolds and
Colding–Minicozzi's Gaussian `F`-functional for mean-curvature-flow self-shrinkers on finite
dimensional real inner product spaces:

- **Smoothed radial fields and Gaussian `F`-functionals**: `varifoldRadialField`,
  `smoothedVarifoldMassRatio`, `gaussianVarifoldWeight`, `gaussianAreaFunctional`.
- **Radial divergence and compact vanishing**: `tangentialDivergence_radial_smul`,
  `tangentialDivergence_sub_const`, `varifoldWeight_univ_eq_zero_and_eq_zero`.
- **Allard's smoothed and sharp monotonicity formulas**: `hasDerivAt_smoothedVarifoldMassRatio`,
  `monotoneOn_smoothedVarifoldMassRatio`, `monotoneOn_varifoldVolumeRatio`,
  `monotoneOn_varifoldRealVolumeRatio`, and unconditional density limit, finiteness, and USC on `Ω`.
- **Gaussian weighted first variation, self-shrinkers, and witnesses**:
  `tangentialDivergence_gaussianVarifoldWeight_smul`, `integral_gaussianVarifoldWeight_div`,
  `integral_gaussianVarifoldWeight_of_selfShrinker`, `gaussianAreaFunctional_flatPlaneVarifold`
  (`≤ 1`, `= 1 ↔ x₀ ∈ W`), and `strictAntiOn_varifoldRealVolumeRatio_dirac`.

## Main declarations

- `MeasureTheory.varifoldRadialField`, `MeasureTheory.smoothedVarifoldMassRatio`,
  `MeasureTheory.gaussianVarifoldWeight`, `MeasureTheory.gaussianAreaFunctional`
- `MeasureTheory.tangentialDivergence_radial_smul`, `MeasureTheory.tangentialDivergence_sub_const`,
  `MeasureTheory.IsStationaryVarifoldOn.varifoldWeight_univ_eq_zero_and_eq_zero`
- `MeasureTheory.IsStationaryVarifoldOn.hasDerivAt_smoothedVarifoldMassRatio`,
  `MeasureTheory.IsStationaryVarifoldOn.monotoneOn_smoothedVarifoldMassRatio`,
  `MeasureTheory.IsStationaryVarifoldOn.monotoneOn_varifoldVolumeRatio`,
  `MeasureTheory.IsStationaryVarifoldOn.monotoneOn_varifoldRealVolumeRatio`,
  `MeasureTheory.IsStationaryVarifoldOn.tendsto_varifoldVolumeRatio`,
  `MeasureTheory.IsStationaryVarifoldOn.varifoldLowerDensity_lt_top`,
  `MeasureTheory.IsStationaryVarifoldOn.upperSemicontinuousOn_varifoldLowerDensity`,
  `MeasureTheory.IsStationaryVarifoldOn.upperSemicontinuousOn_toReal_varifoldLowerDensity`
- `MeasureTheory.tangentialDivergence_gaussianVarifoldWeight_smul`,
  `MeasureTheory.HasGeneralizedMeanCurvatureOn.integral_gaussianVarifoldWeight_div`,
  `MeasureTheory.HasGeneralizedMeanCurvatureOn.integral_gaussianVarifoldWeight_of_selfShrinker`,
  `MeasureTheory.gaussianAreaFunctional_flatPlaneVarifold`,
  `MeasureTheory.gaussianAreaFunctional_flatPlaneVarifold_eq_one_iff`,
  `MeasureTheory.strictAntiOn_varifoldRealVolumeRatio_dirac`

## References

* Otis Chodosh, Kyeongsu Choi, Christos Mantoulidis, Felix Schulze, *Mean curvature flow with
  generic low-entropy initial data*, arXiv:2102.11978 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Metric Module Topology
open scoped InnerProductSpace ENNReal NNReal

namespace MeasureTheory

/-! ### Smoothed Radial Test Fields, Mass Ratios, and Gaussian `F`-Functionals -/

section RadialFieldDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Allard's smoothed radial test field `X_{η, x₀, r}(x) = η(‖x - x₀‖^2 / r^2) • (x - x₀)`. -/
noncomputable def varifoldRadialField (η : ℝ → ℝ) (x₀ : E) (r : ℝ) (x : E) : E :=
  η (‖x - x₀‖ ^ 2 / r ^ 2) • (x - x₀)

theorem varifoldRadialField_def (η : ℝ → ℝ) (x₀ : E) (r : ℝ) :
    varifoldRadialField η x₀ r = fun x ↦ η (‖x - x₀‖ ^ 2 / r ^ 2) • (x - x₀) := rfl

theorem varifoldRadialField_apply (η : ℝ → ℝ) (x₀ : E) (r : ℝ) (x : E) :
    varifoldRadialField η x₀ r x = η (‖x - x₀‖ ^ 2 / r ^ 2) • (x - x₀) := rfl

@[simp, grind =] theorem varifoldRadialField_self (η : ℝ → ℝ) (x₀ : E) (r : ℝ) :
    varifoldRadialField η x₀ r x₀ = 0 := by simp [varifoldRadialField_apply]

@[simp, grind =] theorem varifoldRadialField_zero (x₀ : E) (r : ℝ) :
    varifoldRadialField 0 x₀ r = 0 := by ext x; simp [varifoldRadialField_apply]

@[simp, grind =] theorem varifoldRadialField_smul (c : ℝ) (η : ℝ → ℝ) (x₀ : E) (r : ℝ) :
    varifoldRadialField (c • η) x₀ r = c • varifoldRadialField η x₀ r := by
  ext x; simp [varifoldRadialField_apply, mul_smul]
end RadialFieldDefs

section SmoothedMassRatioDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Allard's smoothed radial mass ratio `Θ_η(V, k, x₀, r) = (r ^ k)⁻¹ * ∫ p, η(...) dV(p)`. -/
noncomputable def smoothedVarifoldMassRatio (η : ℝ → ℝ) (V : Measure (E × (E →L[ℝ] E)))
    (k : ℕ) (x₀ : E) (r : ℝ) : ℝ := (r ^ k)⁻¹ * ∫ p, η (‖p.1 - x₀‖ ^ 2 / r ^ 2) ∂V

theorem smoothedVarifoldMassRatio_def (η : ℝ → ℝ) (V : Measure (E × (E →L[ℝ] E)))
    (k : ℕ) (x₀ : E) (r : ℝ) : smoothedVarifoldMassRatio η V k x₀ r =
      (r ^ k)⁻¹ * ∫ p, η (‖p.1 - x₀‖ ^ 2 / r ^ 2) ∂V := rfl

@[simp, grind =] theorem smoothedVarifoldMassRatio_zero_left (V : Measure (E × (E →L[ℝ] E)))
    (k : ℕ) (x₀ : E) (r : ℝ) : smoothedVarifoldMassRatio 0 V k x₀ r = 0 := by
  simp [smoothedVarifoldMassRatio_def]

@[simp, grind =] theorem smoothedVarifoldMassRatio_zero_right (η : ℝ → ℝ) (k : ℕ) (x₀ : E)
    (r : ℝ) : smoothedVarifoldMassRatio η (0 : Measure (E × (E →L[ℝ] E))) k x₀ r = 0 := by
  simp [smoothedVarifoldMassRatio_def]

@[simp, grind =] theorem smoothedVarifoldMassRatio_smul_left (c : ℝ) (η : ℝ → ℝ)
    (V : Measure (E × (E →L[ℝ] E))) (k : ℕ) (x₀ : E) (r : ℝ) :
    smoothedVarifoldMassRatio (c • η) V k x₀ r = c * smoothedVarifoldMassRatio η V k x₀ r := by
  simp only [smoothedVarifoldMassRatio_def, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring

@[simp, grind =] theorem smoothedVarifoldMassRatio_smul_right (η : ℝ → ℝ) (c : ℝ≥0)
    (V : Measure (E × (E →L[ℝ] E))) (k : ℕ) (x₀ : E) (r : ℝ) :
    smoothedVarifoldMassRatio η (c • V) k x₀ r =
      (c : ℝ) * smoothedVarifoldMassRatio η V k x₀ r := by
  simp only [smoothedVarifoldMassRatio_def, integral_smul_nnreal_measure, NNReal.smul_def,
    smul_eq_mul]; ring

/-- For `0 < r`, `smoothedVarifoldMassRatio` agrees with `r ^ (-(k : ℝ)) * ∫ p, η(...) dV(p)`. -/
theorem smoothedVarifoldMassRatio_eq_rpow_mul (η : ℝ → ℝ) (V : Measure (E × (E →L[ℝ] E)))
    (k : ℕ) (x₀ : E) {r : ℝ} (hr : 0 < r) : smoothedVarifoldMassRatio η V k x₀ r =
      r ^ (-(k : ℝ)) * ∫ p, η (‖p.1 - x₀‖ ^ 2 / r ^ 2) ∂V := by
  rw [smoothedVarifoldMassRatio_def, Real.rpow_neg hr.le, Real.rpow_natCast]

/-- Nonnegativity of `smoothedVarifoldMassRatio` for nonnegative `η` and `0 ≤ r`. -/
theorem smoothedVarifoldMassRatio_nonneg {η : ℝ → ℝ} (hη : ∀ s, 0 ≤ η s)
    (V : Measure (E × (E →L[ℝ] E))) (k : ℕ) (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ smoothedVarifoldMassRatio η V k x₀ r :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hr k)) (integral_nonneg fun _ ↦ hη _)
end SmoothedMassRatioDefs

section GaussianDefs
variable {E : Type*} [NormedAddCommGroup E]

/-- Backward heat / Gaussian spatial weight `Φ_{x₀, σ}(x) = exp(-‖x - x₀‖^2 / (4σ))`. -/
noncomputable def gaussianVarifoldWeight (x₀ : E) (σ : ℝ) (x : E) : ℝ :=
  Real.exp (-‖x - x₀‖ ^ 2 / (4 * σ))

theorem gaussianVarifoldWeight_def (x₀ : E) (σ : ℝ) :
    gaussianVarifoldWeight x₀ σ = fun x ↦ Real.exp (-‖x - x₀‖ ^ 2 / (4 * σ)) := rfl

theorem gaussianVarifoldWeight_apply (x₀ : E) (σ : ℝ) (x : E) :
    gaussianVarifoldWeight x₀ σ x = Real.exp (-‖x - x₀‖ ^ 2 / (4 * σ)) := rfl

@[simp, grind =] theorem gaussianVarifoldWeight_self (x₀ : E) (σ : ℝ) :
    gaussianVarifoldWeight x₀ σ x₀ = 1 := by simp [gaussianVarifoldWeight_apply]

/-- `gaussianVarifoldWeight` is strictly positive everywhere. -/
theorem gaussianVarifoldWeight_pos (x₀ : E) (σ : ℝ) (x : E) : 0 < gaussianVarifoldWeight x₀ σ x :=
  Real.exp_pos _

/-- `gaussianVarifoldWeight` is nonnegative everywhere. -/
theorem gaussianVarifoldWeight_nonneg (x₀ : E) (σ : ℝ) (x : E) :
    0 ≤ gaussianVarifoldWeight x₀ σ x := Real.exp_nonneg _

/-- Continuity of `gaussianVarifoldWeight x₀ σ`. -/
@[continuity, fun_prop] theorem continuous_gaussianVarifoldWeight (x₀ : E) (σ : ℝ) :
    Continuous (gaussianVarifoldWeight x₀ σ) :=
  Real.continuous_exp.comp ((((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _)

/-- For `0 < σ`, `gaussianVarifoldWeight x₀ σ x = 1` if and only if `x = x₀`. -/
@[simp, grind =] theorem gaussianVarifoldWeight_eq_one_iff {x₀ : E} {σ : ℝ} (hσ : 0 < σ) {x : E} :
    gaussianVarifoldWeight x₀ σ x = 1 ↔ x = x₀ := by
  have h4σ : (4 * σ) ≠ 0 := by positivity
  rw [gaussianVarifoldWeight_apply, Real.exp_eq_one_iff, div_eq_zero_iff, or_iff_left h4σ,
    neg_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
end GaussianDefs

section GaussianAreaDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Colding–Minicozzi's Gaussian `k`-area functional `F^k_{x₀, σ}(V)`. -/
noncomputable def gaussianAreaFunctional (k : ℕ) (x₀ : E) (σ : ℝ)
    (V : Measure (E × (E →L[ℝ] E))) : ℝ :=
  (4 * Real.pi * σ) ^ (-(k : ℝ) / 2) * ∫ x, gaussianVarifoldWeight x₀ σ x ∂varifoldWeight k V

theorem gaussianAreaFunctional_def (k : ℕ) (x₀ : E) (σ : ℝ) (V : Measure (E × (E →L[ℝ] E))) :
    gaussianAreaFunctional k x₀ σ V = (4 * Real.pi * σ) ^ (-(k : ℝ) / 2) *
      ∫ x, gaussianVarifoldWeight x₀ σ x ∂varifoldWeight k V := rfl

@[simp, grind =] theorem gaussianAreaFunctional_zero (k : ℕ) (x₀ : E) (σ : ℝ) :
    gaussianAreaFunctional k x₀ σ (0 : Measure (E × (E →L[ℝ] E))) = 0 := by
  simp [gaussianAreaFunctional_def]

@[simp, grind =] theorem gaussianAreaFunctional_smul (k : ℕ) (x₀ : E) (σ : ℝ) (c : ℝ≥0)
    (V : Measure (E × (E →L[ℝ] E))) :
    gaussianAreaFunctional k x₀ σ (c • V) = (c : ℝ) * gaussianAreaFunctional k x₀ σ V := by
  simp only [gaussianAreaFunctional_def, varifoldWeight_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]; ring

/-- Nonnegativity of `gaussianAreaFunctional` for `0 ≤ σ`. -/
theorem gaussianAreaFunctional_nonneg (k : ℕ) (x₀ : E) {σ : ℝ} (hσ : 0 ≤ σ)
    (V : Measure (E × (E →L[ℝ] E))) : 0 ≤ gaussianAreaFunctional k x₀ σ V :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (integral_nonneg fun x ↦ gaussianVarifoldWeight_nonneg x₀ σ x)
end GaussianAreaDefs

/-! ### Radial Tangential Divergence and Vanishing of Compact Stationary Varifolds -/

section RadialDivergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal norm decomposition `‖P v‖ ^ 2 + ‖P.orthCompl v‖ ^ 2 = ‖v‖ ^ 2` for `P ∈ Gr_k(E)`. -/
theorem norm_apply_sq_add_norm_orthCompl_sq {k : ℕ} {P : E →L[ℝ] E}
    (hP : P ∈ projectionGrassmannian E k) (v : E) : ‖P v‖ ^ 2 + ‖P.orthCompl v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian hP,
    ContinuousLinearMap.starProjection_orthCompl]
  exact (Submodule.norm_sq_eq_add_norm_sq_starProjection v _).symm

/-- Tangential divergence of `z ↦ ψ(‖z - x₀‖^2) • (z - x₀)` along `P ∈ Gr_k(E)`. -/
theorem tangentialDivergence_radial_smul {k : ℕ} {P : E →L[ℝ] E}
    (hP : P ∈ projectionGrassmannian E k) {ψ : ℝ → ℝ} (x₀ x : E)
    (hψ : DifferentiableAt ℝ ψ (‖x - x₀‖ ^ 2)) :
    tangentialDivergence P (fun z ↦ ψ (‖z - x₀‖ ^ 2) • (z - x₀)) x =
      (k : ℝ) * ψ (‖x - x₀‖ ^ 2) + 2 * deriv ψ (‖x - x₀‖ ^ 2) * ‖P (x - x₀)‖ ^ 2 := by
  let y : E := x - x₀
  have hsa : IsSelfAdjoint P := isSelfAdjoint_of_mem_projectionGrassmannian hP
  have hid : IsIdempotentElem P := isIdempotentElem_of_mem_projectionGrassmannian hP
  have hPPy : P (P y) = P y := congr($hid.eq y)
  have hinner : ⟪y, P y⟫_ℝ = ‖P y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (P y), ← P.adjoint_inner_right y (P y), hsa.adjoint_eq, hPPy]
  have hsub : HasFDerivAt (fun z : E ↦ z - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hnorm : HasFDerivAt (fun z : E ↦ ‖z - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) x :=
    hsub.norm_sq.congr_fderiv (by ext v; simp [y, two_smul])
  have hcomp : HasFDerivAt (fun z : E ↦ ψ (‖z - x₀‖ ^ 2))
      ((2 * deriv ψ (‖y‖ ^ 2)) • innerSL ℝ y) x :=
    (hψ.hasDerivAt.comp_hasFDerivAt x hnorm).congr_fderiv (by ext v; simp; ring)
  have hdY : HasFDerivAt (fun z ↦ ψ (‖z - x₀‖ ^ 2) • (z - x₀)) _ x := hcomp.smul hsub
  have hsmul : ((2 * deriv ψ (‖y‖ ^ 2)) • innerSL ℝ y).smulRight y =
      (2 * deriv ψ (‖y‖ ^ 2)) • (innerSL ℝ y).smulRight y := by ext v; simp [mul_smul]
  have htr : (P.comp ((innerSL ℝ y).smulRight y)).toLinearMap =
      (innerSL ℝ y).toLinearMap.smulRight (P y) := by ext v; simp
  rw [tangentialDivergence_def, hdY.fderiv, hsmul, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    trace_of_mem_projectionGrassmannian hP, htr, LinearMap.trace_smulRight,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, hinner]; ring

/-- Scaled radial tangential divergence for `varifoldRadialField η x₀ r` at any scale `r : ℝ`. -/
theorem tangentialDivergence_varifoldRadialField {k : ℕ} {P : E →L[ℝ] E}
    (hP : P ∈ projectionGrassmannian E k) {η : ℝ → ℝ} (x₀ : E) (r : ℝ) (x : E)
    (hη : DifferentiableAt ℝ η (‖x - x₀‖ ^ 2 / r ^ 2)) :
    tangentialDivergence P (varifoldRadialField η x₀ r) x = (k : ℝ) * η (‖x - x₀‖ ^ 2 / r ^ 2) +
      2 * (r ^ 2)⁻¹ * deriv η (‖x - x₀‖ ^ 2 / r ^ 2) * ‖P (x - x₀)‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦ η (s / r ^ 2)
  have hdψ : HasDerivAt ψ (deriv η (‖x - x₀‖ ^ 2 / r ^ 2) * (r ^ 2)⁻¹) (‖x - x₀‖ ^ 2) :=
    hη.hasDerivAt.comp (‖x - x₀‖ ^ 2)
      (by simpa [div_eq_mul_inv] using (hasDerivAt_id (‖x - x₀‖ ^ 2)).mul_const (r ^ 2)⁻¹)
  rw [varifoldRadialField_def]
  change tangentialDivergence P (fun z ↦ ψ (‖z - x₀‖ ^ 2) • (z - x₀)) x = _
  rw [tangentialDivergence_radial_smul hP x₀ x hdψ.differentiableAt, hdψ.deriv]; ring

/-- Tangential divergence of `z ↦ z - x₀` along `P ∈ Gr_k(E)` equals `k`. -/
theorem tangentialDivergence_sub_const {k : ℕ} {P : E →L[ℝ] E}
    (hP : P ∈ projectionGrassmannian E k) (x₀ x : E) :
    tangentialDivergence P (fun z ↦ z - x₀) x = k := by
  simpa using tangentialDivergence_radial_smul hP x₀ x (differentiableAt_const (1 : ℝ))
end RadialDivergence

section CompactStationaryVanishing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Non-existence of nontrivial compactly supported stationary `k`-varifolds on `E` (`1 ≤ k`,
`0 ≤ R`, `varifoldWeight k V (closedBall 0 R)ᶜ = 0`). -/
theorem IsStationaryVarifoldOn.varifoldWeight_univ_eq_zero_and_eq_zero {k : ℕ}
    {V : Measure (E × (E →L[ℝ] E))} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R)
    (hV : IsStationaryVarifoldOn k univ V)
    (hsupp : varifoldWeight k V (closedBall (0 : E) R)ᶜ = 0) :
    varifoldWeight k V univ = 0 ∧ V = 0 := by
  rcases isStationaryVarifoldOn_iff.mp hV with ⟨hvar, hstat⟩
  let χ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let X : E → E := fun z ↦ χ z • z
  have hX : IsC1CompactlySupportedOn univ X := isC1CompactlySupportedOn_iff.mpr
    ⟨(χ.contDiff : ContDiff ℝ 1 χ).smul contDiff_id,
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 2))
        ((subset_tsupport X).trans ((tsupport_smul_subset_left χ id).trans χ.tsupport_eq.subset)),
      subset_univ _⟩
  let S : Set (E × (E →L[ℝ] E)) := closedBall (0 : E) R ×ˢ projectionGrassmannian E k
  have hS_null : V Sᶜ = 0 := by
    classical
    have hsub : Sᶜ ⊆ ((closedBall (0 : E) R)ᶜ ×ˢ projectionGrassmannian E k) ∪
        (univ ×ˢ projectionGrassmannian E k)ᶜ := fun ⟨z, P⟩ hzP ↦
      if hP : P ∈ projectionGrassmannian E k then Or.inl ⟨fun hz ↦ hzP ⟨hz, hP⟩, hP⟩
      else Or.inr fun h ↦ hP h.2
    have h1 : V ((closedBall (0 : E) R)ᶜ ×ˢ projectionGrassmannian E k) = 0 := by
      rw [← varifoldWeight_apply V isClosed_closedBall.measurableSet.compl]; exact hsupp
    exact nonpos_iff_eq_zero.mp (((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
      (by rw [h1, hvar.compl_univ_prod_eq_zero, add_zero]))
  have hV_lt_top : V univ < ⊤ := by
    rw [(union_compl_self S).symm]; refine lt_of_le_of_lt (measure_union_le S Sᶜ) ?_
    rw [hS_null, add_zero]
    exact hvar.measure_prod_lt_top (isCompact_closedBall 0 R) (subset_univ _)
  have hae : (fun p : E × (E →L[ℝ] E) ↦ tangentialDivergence p.2 X p.1) =ᵐ[V] fun _ ↦ (k : ℝ) := by
    filter_upwards [ae_iff.mpr hS_null] with ⟨z, P⟩ ⟨hz, hP⟩
    have heq : X =ᶠ[𝓝 z] fun y ↦ y - 0 := (χ.eventuallyEq_one_of_mem_ball
      (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))).mono fun y hy ↦ by
        simp [X, hy]
    rw [tangentialDivergence_def, heq.fderiv_eq, ← tangentialDivergence_def,
      tangentialDivergence_sub_const hP]
  have hfv := hstat hX
  rw [varifoldFirstVariation_def, integral_congr_ae hae, integral_const, Measure.real_def,
    smul_eq_mul] at hfv
  have hV0 : V = 0 := Measure.measure_univ_eq_zero.mp ((ENNReal.toReal_eq_zero_iff (V univ)).mp
    ((mul_eq_zero.mp hfv).resolve_right (Nat.cast_ne_zero.mpr (by omega))) |>.resolve_right
      hV_lt_top.ne)
  exact ⟨by simp [hV0], hV0⟩
end CompactStationaryVanishing

/-! ### Allard's Smoothed and Sharp Monotonicity Formulas -/

private lemma integrable_of_isCompact_support {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {Ω K : Set E} {V : Measure (E × (E →L[ℝ] E))} (hV : IsVarifoldOn k Ω V)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {f : E × (E →L[ℝ] E) → ℝ} (hf : Continuous f)
    (hzero : ∀ p, p.1 ∉ K → f p = 0) : Integrable f V := by
  let S : Set (E × (E →L[ℝ] E)) := K ×ˢ projectionGrassmannian E k
  have hS_comp : IsCompact S := hK.prod isCompact_projectionGrassmannian
  refine ((hf.continuousOn.integrableOn_of_subset_isCompact hS_comp
    hS_comp.isClosed.measurableSet Subset.rfl (hV.measure_prod_lt_top hK hKΩ).ne
    |>.integrable_indicator hS_comp.isClosed.measurableSet).congr ?_)
  filter_upwards [ae_iff.mpr hV.compl_univ_prod_eq_zero] with p hp
  by_cases hxp : p.1 ∈ K
  · exact indicator_of_mem (show p ∈ S from ⟨hxp, hp.2⟩) f
  · rw [indicator_of_notMem (fun hS : p ∈ S ↦ hxp hS.1), hzero p hxp]

section AllardMonotonicity
private noncomputable def smoothBallCutoff (m : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (((m : ℝ) + 3) * (1 - s) - 1)

private lemma contDiff_smoothBallCutoff (m : ℕ) : ContDiff ℝ 1 (smoothBallCutoff m) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const)

private lemma smoothBallCutoff_eq_zero_of_ge (m : ℕ) {s : ℝ}
    (hs : 1 - 1 / ((m : ℝ) + 3) ≤ s) : smoothBallCutoff m s = 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have h1 : 1 - s ≤ 1 / ((m : ℝ) + 3) := sub_le_comm.mp hs
  exact Real.smoothTransition.zero_of_nonpos (calc
    ((m : ℝ) + 3) * (1 - s) - 1 ≤ ((m : ℝ) + 3) * (1 / ((m : ℝ) + 3)) - 1 := by gcongr
    _ = 0 := by field_simp; ring)

private lemma exists_cutoff_threshold_smoothBallCutoff (m : ℕ) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ s, θ ≤ s → smoothBallCutoff m s = 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  exact ⟨1 - 1 / ((m : ℝ) + 3),
    ⟨sub_pos.mpr ((div_lt_one hm).mpr (by linarith)), sub_lt_self 1 (by positivity)⟩,
    fun _ hs ↦ smoothBallCutoff_eq_zero_of_ge m hs⟩

private lemma deriv_smoothBallCutoff_nonpos (m : ℕ) (s : ℝ) : deriv (smoothBallCutoff m) s ≤ 0 :=
  Antitone.deriv_nonpos fun _ _ hs ↦ Real.smoothTransition.monotone
    (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) + 3 by positivity])

private lemma monotone_smoothBallCutoff_nat (s : ℝ) :
    Monotone fun m : ℕ ↦ smoothBallCutoff m s := fun m₁ m₂ hm ↦ by
  dsimp only; by_cases hs : 1 ≤ s
  · have h0 (n : ℕ) := smoothBallCutoff_eq_zero_of_ge n
      ((sub_le_self 1 (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 3))).trans hs)
    rw [h0 m₁, h0 m₂]
  · exact Real.smoothTransition.monotone
      (by nlinarith [sub_pos.mpr (not_le.mp hs), (Nat.cast_le (α := ℝ)).mpr hm])

private lemma eventuallyEq_smoothBallCutoff (s : ℝ) :
    (fun m : ℕ ↦ smoothBallCutoff m s) =ᶠ[atTop] fun _ ↦ (Iio (1 : ℝ)).indicator 1 s := by
  by_cases hs : s < 1
  · obtain ⟨M, hM⟩ := exists_nat_ge (2 / (1 - s))
    have hmul : 2 ≤ (M : ℝ) * (1 - s) := (div_le_iff₀ (sub_pos.mpr hs)).mp hM
    filter_upwards [eventually_ge_atTop M] with m hm
    rw [indicator_of_mem hs, Pi.one_apply]
    exact Real.smoothTransition.one_of_one_le
      (by nlinarith [sub_pos.mpr hs, (Nat.cast_le (α := ℝ)).mpr hm])
  · filter_upwards with m; rw [indicator_of_notMem hs]
    exact smoothBallCutoff_eq_zero_of_ge m
      ((sub_le_self 1 (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 3))).trans (not_lt.mp hs))

private lemma iSup_ofReal_smoothBallCutoff (s : ℝ) :
    (⨆ m : ℕ, ENNReal.ofReal (smoothBallCutoff m s)) = (Iio (1 : ℝ)).indicator 1 s := by
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_const_nhds.congr' (eventuallyEq_smoothBallCutoff s).symm)
  rw [tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hm ↦
    ENNReal.ofReal_le_ofReal (monotone_smoothBallCutoff_nat s hm)) ht]
  by_cases hs : s < 1 <;> simp [hs]

private lemma hasDerivAt_integral_cutoff_radial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} (hvar : IsVarifoldOn k Ω V)
    {x₀ : E} {R : ℝ} (hsub : closedBall x₀ R ⊆ Ω) {η : ℝ → ℝ} (hη_c1 : ContDiff ℝ 1 η)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη0 : ∀ s, θ ≤ s → η s = 0) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    Integrable (fun p : E × (E →L[ℝ] E) ↦ η (‖p.1 - x₀‖ ^ 2 / r ^ 2)) V ∧
      Integrable (fun p : E × (E →L[ℝ] E) ↦
        -2 * (r ^ 3)⁻¹ * ‖p.1 - x₀‖ ^ 2 * deriv η (‖p.1 - x₀‖ ^ 2 / r ^ 2)) V ∧
      HasDerivAt (fun s ↦ ∫ p, η (‖p.1 - x₀‖ ^ 2 / s ^ 2) ∂V)
        (∫ p, -2 * (r ^ 3)⁻¹ * ‖p.1 - x₀‖ ^ 2 * deriv η (‖p.1 - x₀‖ ^ 2 / r ^ 2) ∂V) r := by
  have hr0 : 0 < r := hr.1
  have hsqrt_pos : 0 < √θ := Real.sqrt_pos.mpr hθ0
  let r₁ : ℝ := r / 2; let r₂ : ℝ := R / √θ
  have hr₁_pos : 0 < r₁ := half_pos hr0
  have hr_lt_r₂ : r < r₂ := (lt_div_iff₀ hsqrt_pos).mpr
    (by nlinarith [hr0.trans_le hr.2, hr.2, Real.sqrt_lt_sqrt hθ0.le hθ1, Real.sqrt_one])
  let F : ℝ → E × (E →L[ℝ] E) → ℝ := fun s p ↦ η (‖p.1 - x₀‖ ^ 2 / s ^ 2)
  let F' : ℝ → E × (E →L[ℝ] E) → ℝ :=
    fun s p ↦ -2 * (s ^ 3)⁻¹ * ‖p.1 - x₀‖ ^ 2 * deriv η (‖p.1 - x₀‖ ^ 2 / s ^ 2)
  have hF_cont (s : ℝ) : Continuous (F s) :=
    hη_c1.continuous.comp (((continuous_fst.sub continuous_const).norm.pow 2).div_const (s ^ 2))
  have hF'_cont (s : ℝ) : Continuous (F' s) :=
    (continuous_const.mul ((continuous_fst.sub continuous_const).norm.pow 2)).mul
      ((hη_c1.continuous_deriv le_rfl).comp
        (((continuous_fst.sub continuous_const).norm.pow 2).div_const (s ^ 2)))
  have hout_θ {s : ℝ} (hs : s < r₂) {p : E × (E →L[ℝ] E)} (hp : p.1 ∉ closedBall x₀ R)
      (hs0 : 0 < s) : θ < ‖p.1 - x₀‖ ^ 2 / s ^ 2 := by
    have hR_lt : R < ‖p.1 - x₀‖ := not_le.mp (by simpa [mem_closedBall, dist_eq_norm] using hp)
    have hmul_lt : √θ * s < ‖p.1 - x₀‖ := ((lt_div_iff₀' hsqrt_pos).mp hs).trans hR_lt
    rw [lt_div_iff₀ (pow_pos hs0 2)]
    calc θ * s ^ 2 = (√θ * s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hθ0.le]
      _ < ‖p.1 - x₀‖ ^ 2 := pow_lt_pow_left₀ hmul_lt (by positivity) (by norm_num)
  have hFr_int : Integrable (F r) V :=
    integrable_of_isCompact_support hvar (isCompact_closedBall x₀ R) hsub (hF_cont r)
      fun p hp ↦ hη0 _ (hout_θ hr_lt_r₂ hp hr0).le
  obtain ⟨M_d, hM_d⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 θ) (hη_c1.continuous_deriv le_rfl).continuousOn
  let M : ℝ := max M_d 0
  have hderiv_bound {u : ℝ} (hu : 0 ≤ u) : ‖deriv η u‖ ≤ M :=
    if huθ : u ≤ θ then (hM_d u ⟨hu, huθ⟩).trans (le_max_left M_d 0)
    else by
      rw [(EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds (not_le.mp huθ))
        fun v hv ↦ hη0 v hv.le)).trans (deriv_const _ _), norm_zero]
      exact le_max_right M_d 0
  let K : Set (E × (E →L[ℝ] E)) := closedBall x₀ R ×ˢ projectionGrassmannian E k
  have hK_fin : V K < ⊤ := hvar.measure_prod_lt_top (isCompact_closedBall x₀ R) hsub
  have hdom_int : Integrable (K.indicator fun _ ↦ 2 * (r₁ ^ 3)⁻¹ * R ^ 2 * M) V :=
    (integrableOn_const hK_fin.ne).integrable_indicator
      (isClosed_closedBall.prod isClosed_projectionGrassmannian).measurableSet
  have h_bound : ∀ᵐ p ∂V, ∀ s ∈ Ioo r₁ r₂,
      ‖F' s p‖ ≤ K.indicator (fun _ ↦ 2 * (r₁ ^ 3)⁻¹ * R ^ 2 * M) p := by
    filter_upwards [ae_iff.mpr hvar.compl_univ_prod_eq_zero] with p hp s hs
    have hs0 : 0 < s := hr₁_pos.trans hs.1
    by_cases hxp : p.1 ∈ closedBall x₀ R
    · rw [indicator_of_mem (show p ∈ K from ⟨hxp, hp.2⟩)]
      have hnorm_le : ‖p.1 - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hxp
      have hinv_le := inv_anti₀ (pow_pos hr₁_pos 3) (pow_le_pow_left₀ hr₁_pos.le hs.1.le 3)
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hd_le := hderiv_bound (show 0 ≤ ‖p.1 - x₀‖ ^ 2 / s ^ 2 by positivity)
      dsimp only [F']; rw [norm_mul, norm_mul, norm_mul,
        Real.norm_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), neg_neg,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]; gcongr
    · rw [indicator_of_notMem (fun hK : p ∈ K ↦ hxp hK.1)]
      simp [F', (EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds (hout_θ hs.2 hxp hs0))
        fun v hv ↦ hη0 v hv.le)).trans (deriv_const _ _)]
  have h_diff : ∀ᵐ p ∂V, ∀ s ∈ Ioo r₁ r₂, HasDerivAt (F · p) (F' s p) s :=
    Eventually.of_forall fun p s hs ↦ by
      have hs0 : 0 < s := hr₁_pos.trans hs.1
      have hd_arg : HasDerivAt (fun t : ℝ ↦ ‖p.1 - x₀‖ ^ 2 / t ^ 2)
          (-2 * (s ^ 3)⁻¹ * ‖p.1 - x₀‖ ^ 2) s := by
        refine ((((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0.ne')).const_mul
          (‖p.1 - x₀‖ ^ 2)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
        field_simp [hs0.ne']; ring
      exact ((hη_c1.differentiable one_ne_zero _).hasDerivAt.comp s hd_arg).congr_deriv
        (by dsimp only [F']; ring)
  obtain ⟨hF'r_int, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (half_lt_self hr0) hr_lt_r₂)
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    hFr_int (hF'_cont r).aestronglyMeasurable h_bound hdom_int h_diff
  exact ⟨hFr_int, hF'r_int, hd_int⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `varifoldRadialField η x₀ r` is `C^1_c(Ω)` for `r ∈ Ioc 0 R` (`closedBall x₀ R ⊆ Ω`). -/
theorem isC1CompactlySupportedOn_varifoldRadialField {Ω : Set E} {x₀ : E} {R : ℝ}
    (hsub : closedBall x₀ R ⊆ Ω) {η : ℝ → ℝ} (hη_c1 : ContDiff ℝ 1 η)
    (hη_supp : ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ s, θ ≤ s → η s = 0) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    IsC1CompactlySupportedOn Ω (varifoldRadialField η x₀ r) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hη0⟩ := hη_supp
  have hr0 : 0 < r := hr.1
  have hc1 : ContDiff ℝ 1 (varifoldRadialField η x₀ r) := by
    rw [varifoldRadialField_def]
    exact (hη_c1.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2))).smul
      (contDiff_id.sub contDiff_const)
  have hsupp_sub : Function.support (varifoldRadialField η x₀ r) ⊆ closedBall x₀ (√θ * r) := by
    intro x hx; rw [mem_closedBall, dist_eq_norm]; by_contra hlt
    have hsq : θ * r ^ 2 ≤ ‖x - x₀‖ ^ 2 := (by rw [mul_pow, Real.sq_sqrt hθ0.le] :
      θ * r ^ 2 = (√θ * r) ^ 2).trans_le (pow_le_pow_left₀ (by positivity) (not_le.mp hlt).le 2)
    exact hx (by rw [varifoldRadialField_apply, hη0 _ ((le_div_iff₀ (pow_pos hr0 2)).mpr hsq),
      zero_smul])
  have hsqrt_le : √θ * r ≤ R := by nlinarith [Real.sqrt_le_one.mpr hθ1.le, hr0, hr.2]
  exact isC1CompactlySupportedOn_iff.mpr ⟨hc1,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (√θ * r)) hsupp_sub,
    (closure_minimal hsupp_sub isClosed_closedBall).trans
      ((closedBall_subset_closedBall hsqrt_le).trans hsub)⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Allard's smoothed radial monotonicity identity on `Ioc 0 R` (`closedBall x₀ R ⊆ Ω`). -/
theorem IsStationaryVarifoldOn.hasDerivAt_smoothedVarifoldMassRatio {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V) {x₀ : E} {R : ℝ}
    (hsub : closedBall x₀ R ⊆ Ω) {η : ℝ → ℝ} (hη_c1 : ContDiff ℝ 1 η)
    (hη_supp : ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ s, θ ≤ s → η s = 0) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivAt (smoothedVarifoldMassRatio η V k x₀) (-2 * (r ^ (k + 3))⁻¹ *
      ∫ p, deriv η (‖p.1 - x₀‖ ^ 2 / r ^ 2) * ‖p.2.orthCompl (p.1 - x₀)‖ ^ 2 ∂V) r := by
  rcases isStationaryVarifoldOn_iff.mp hV with ⟨hvar, hstat⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hη0⟩ := hη_supp
  have hr0 : 0 < r := hr.1
  obtain ⟨hFr_int, hF'r_int, hd_int⟩ :=
    hasDerivAt_integral_cutoff_radial hvar hsub hη_c1 hθ0 hθ1 hη0 hr
  have hd_pow : HasDerivAt (fun s : ℝ ↦ (s ^ k)⁻¹) (-(k : ℝ) * (r ^ (k + 1))⁻¹) r := by
    refine ((hasDerivAt_pow k r).inv (pow_ne_zero k hr0.ne')).congr_deriv ?_
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; field_simp [hr0.ne']; ring
  have hd_prod : HasDerivAt (smoothedVarifoldMassRatio η V k x₀)
      (-(k : ℝ) * (r ^ (k + 1))⁻¹ * (∫ p, η (‖p.1 - x₀‖ ^ 2 / r ^ 2) ∂V) + (r ^ k)⁻¹ *
        ∫ p, -2 * (r ^ 3)⁻¹ * ‖p.1 - x₀‖ ^ 2 * deriv η (‖p.1 - x₀‖ ^ 2 / r ^ 2) ∂V) r := by
    rw [funext (smoothedVarifoldMassRatio_def η V k x₀)]; exact hd_pow.mul hd_int
  have hX_rad := isC1CompactlySupportedOn_varifoldRadialField hsub hη_c1 ⟨θ, ⟨hθ0, hθ1⟩, hη0⟩ hr
  have hfv0 : ∫ p, tangentialDivergence p.2 (varifoldRadialField η x₀ r) p.1 ∂V = 0 := by
    rw [← varifoldFirstVariation_def]; exact hstat hX_rad
  have hae_eq : (fun p : E × (E →L[ℝ] E) ↦
        -(k : ℝ) * (r ^ (k + 1))⁻¹ * η (‖p.1 - x₀‖ ^ 2 / r ^ 2) +
          (r ^ k)⁻¹ * (-2 * (r ^ 3)⁻¹ * ‖p.1 - x₀‖ ^ 2 * deriv η (‖p.1 - x₀‖ ^ 2 / r ^ 2)) +
          (r ^ (k + 1))⁻¹ * tangentialDivergence p.2 (varifoldRadialField η x₀ r) p.1) =ᵐ[V]
      fun p ↦ (-2 * (r ^ (k + 3))⁻¹) *
        (deriv η (‖p.1 - x₀‖ ^ 2 / r ^ 2) * ‖p.2.orthCompl (p.1 - x₀)‖ ^ 2) := by
    filter_upwards [ae_iff.mpr hvar.compl_univ_prod_eq_zero] with ⟨x, P⟩ ⟨_, hP⟩
    have hdiv := tangentialDivergence_varifoldRadialField hP x₀ r x
      (hη_c1.differentiable one_ne_zero _)
    have hpyth : ‖x - x₀‖ ^ 2 - ‖P (x - x₀)‖ ^ 2 = ‖P.orthCompl (x - x₀)‖ ^ 2 := by
      linarith [norm_apply_sq_add_norm_orthCompl_sq hP (x - x₀)]
    dsimp only; rw [hdiv]
    calc -(k : ℝ) * (r ^ (k + 1))⁻¹ * η (‖x - x₀‖ ^ 2 / r ^ 2) +
          (r ^ k)⁻¹ * (-2 * (r ^ 3)⁻¹ * ‖x - x₀‖ ^ 2 * deriv η (‖x - x₀‖ ^ 2 / r ^ 2)) +
          (r ^ (k + 1))⁻¹ * ((k : ℝ) * η (‖x - x₀‖ ^ 2 / r ^ 2) +
            2 * (r ^ 2)⁻¹ * deriv η (‖x - x₀‖ ^ 2 / r ^ 2) * ‖P (x - x₀)‖ ^ 2)
        = -2 * (r ^ (k + 3))⁻¹ * deriv η (‖x - x₀‖ ^ 2 / r ^ 2) *
            (‖x - x₀‖ ^ 2 - ‖P (x - x₀)‖ ^ 2) := by field_simp [hr0.ne']; ring
      _ = (-2 * (r ^ (k + 3))⁻¹) *
            (deriv η (‖x - x₀‖ ^ 2 / r ^ 2) * ‖P.orthCompl (x - x₀)‖ ^ 2) := by rw [hpyth]; ring
  have h1 := hFr_int.const_mul (-(k : ℝ) * (r ^ (k + 1))⁻¹)
  have h2 := hF'r_int.const_mul ((r ^ k)⁻¹)
  refine hd_prod.congr_deriv ?_; symm
  rw [← integral_const_mul, ← integral_congr_ae hae_eq,
    integral_add (h1.fun_add h2)
      ((hvar.integrable_tangentialDivergence hX_rad).const_mul ((r ^ (k + 1))⁻¹)),
    integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul, hfv0, mul_zero,
    add_zero]

/-- Monotonicity of Allard's smoothed radial mass ratio on `Ioc 0 R` for nonincreasing `η`. -/
theorem IsStationaryVarifoldOn.monotoneOn_smoothedVarifoldMassRatio {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V) {x₀ : E} {R : ℝ}
    (hsub : closedBall x₀ R ⊆ Ω) {η : ℝ → ℝ} (hη_c1 : ContDiff ℝ 1 η)
    (hη_supp : ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ s, θ ≤ s → η s = 0) (hη_nonpos : ∀ s, deriv η s ≤ 0) :
    MonotoneOn (smoothedVarifoldMassRatio η V k x₀) (Ioc 0 R) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 R)
    (fun _ hr ↦ (hV.hasDerivAt_smoothedVarifoldMassRatio hsub hη_c1 hη_supp hr).continuousAt
      |>.continuousWithinAt)
    (fun _ hr ↦ (hV.hasDerivAt_smoothedVarifoldMassRatio hsub hη_c1 hη_supp
      (interior_subset hr)).hasDerivWithinAt)
    fun _ hr ↦ mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (inv_nonneg.mpr (pow_nonneg (interior_subset hr).1.le _)))
      (integral_nonpos fun _ ↦ mul_nonpos_of_nonpos_of_nonneg (hη_nonpos _) (sq_nonneg _))

/-- Sharp unconditional Allard monotonicity in `ℝ≥0∞` on `Ioo 0 R` (`closedBall x₀ R ⊆ Ω`). -/
theorem IsStationaryVarifoldOn.monotoneOn_varifoldVolumeRatio {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V) {x₀ : E} {R : ℝ}
    (hsub : closedBall x₀ R ⊆ Ω) : MonotoneOn (varifoldVolumeRatio k V x₀) (Ioo 0 R) := by
  have hvar : IsVarifoldOn k Ω V := (isStationaryVarifoldOn_iff.mp hV).1
  have hsup_eq {r : ℝ} (hr : r ∈ Ioo 0 R) :
      (⨆ m : ℕ, ENNReal.ofReal (smoothedVarifoldMassRatio (smoothBallCutoff m) V k x₀ r)) =
        (ENNReal.ofReal (r ^ k))⁻¹ * varifoldWeight k V (ball x₀ r) := by
    have hr0 : 0 < r := hr.1
    let g : ℕ → E × (E →L[ℝ] E) → ℝ≥0∞ :=
      fun m p ↦ ENNReal.ofReal (smoothBallCutoff m (‖p.1 - x₀‖ ^ 2 / r ^ 2))
    have hg_meas (m : ℕ) : Measurable (g m) := ENNReal.measurable_ofReal.comp
      ((contDiff_smoothBallCutoff m).continuous.measurable.comp
        (((continuous_fst.sub continuous_const).norm.pow 2).div_const (r ^ 2)).measurable)
    have hterm (m : ℕ) : ENNReal.ofReal (smoothedVarifoldMassRatio (smoothBallCutoff m) V k x₀ r) =
        (ENNReal.ofReal (r ^ k))⁻¹ * ∫⁻ p, g m p ∂V := by
      obtain ⟨θ, ⟨hθ0, hθ1⟩, hη0⟩ := exists_cutoff_threshold_smoothBallCutoff m
      have hint : Integrable
          (fun p : E × (E →L[ℝ] E) ↦ smoothBallCutoff m (‖p.1 - x₀‖ ^ 2 / r ^ 2)) V :=
        integrable_of_isCompact_support hvar (isCompact_closedBall x₀ R) hsub
          ((contDiff_smoothBallCutoff m).continuous.comp
            (((continuous_fst.sub continuous_const).norm.pow 2).div_const (r ^ 2))) fun p hp ↦ by
          have hR_lt : R < ‖p.1 - x₀‖ :=
            not_le.mp (by simpa [mem_closedBall, dist_eq_norm] using hp)
          have hsqrt_le : √θ * r ≤ R := by nlinarith [Real.sqrt_le_one.mpr hθ1.le, hr0, hr.2]
          have hsq : θ * r ^ 2 ≤ ‖p.1 - x₀‖ ^ 2 := (by rw [mul_pow, Real.sq_sqrt hθ0.le] :
            θ * r ^ 2 = (√θ * r) ^ 2).trans_le
              (pow_le_pow_left₀ (by positivity) (hsqrt_le.trans hR_lt.le) 2)
          exact hη0 _ ((le_div_iff₀ (pow_pos hr0 2)).mpr hsq)
      rw [smoothedVarifoldMassRatio_def, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (pow_pos hr0 k), ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ Real.smoothTransition.nonneg _)]
    have hpt (p : E × (E →L[ℝ] E)) :
        (⨆ m : ℕ, g m p) = (ball x₀ r ×ˢ (univ : Set (E →L[ℝ] E))).indicator 1 p := by
      dsimp only [g]; rw [iSup_ofReal_smoothBallCutoff]
      have hiff : ‖p.1 - x₀‖ ^ 2 / r ^ 2 < 1 ↔ p ∈ ball x₀ r ×ˢ (univ : Set (E →L[ℝ] E)) := by
        rw [div_lt_one (pow_pos hr0 2)]
        simp only [mem_prod, mem_univ, and_true, mem_ball, dist_eq_norm]
        exact ⟨lt_of_pow_lt_pow_left₀ 2 hr0.le,
          fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) (by omega)⟩
      by_cases hp : p ∈ ball x₀ r ×ˢ (univ : Set (E →L[ℝ] E))
      · rw [indicator_of_mem hp, indicator_of_mem (hiff.mpr hp)]; rfl
      · rw [indicator_of_notMem hp, indicator_of_notMem (mt hiff.mp hp)]
    have hmeas_ball : MeasurableSet (ball x₀ r ×ˢ (univ : Set (E →L[ℝ] E))) :=
      isOpen_ball.measurableSet.prod MeasurableSet.univ
    have hV_ball : V (ball x₀ r ×ˢ univ) = varifoldWeight k V (ball x₀ r) := by
      rw [varifoldWeight_apply V isOpen_ball.measurableSet,
        ← show (ball x₀ r ×ˢ (univ : Set (E →L[ℝ] E))) ∩ (univ ×ˢ projectionGrassmannian E k) =
          ball x₀ r ×ˢ projectionGrassmannian E k by ext ⟨_, _⟩; simp,
        ← Measure.restrict_apply hmeas_ball, hvar.restrict_univ_prod_eq_self]
    simp_rw [hterm]
    rw [← ENNReal.mul_iSup, ← lintegral_iSup hg_meas
      (fun _ _ hm _ ↦ ENNReal.ofReal_le_ofReal (monotone_smoothBallCutoff_nat _ hm))]
    simp_rw [hpt]; rw [lintegral_indicator_one hmeas_ball, hV_ball]
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hsup_le : (ENNReal.ofReal (r₁ ^ k))⁻¹ * varifoldWeight k V (ball x₀ r₁) ≤
      (ENNReal.ofReal (r₂ ^ k))⁻¹ * varifoldWeight k V (ball x₀ r₂) := by
    rw [← hsup_eq hr₁, ← hsup_eq hr₂]
    exact iSup_mono fun m ↦ ENNReal.ofReal_le_ofReal
      (hV.monotoneOn_smoothedVarifoldMassRatio hsub (contDiff_smoothBallCutoff m)
        (exists_cutoff_threshold_smoothBallCutoff m) (deriv_smoothBallCutoff_nonpos m)
        (Ioo_subset_Ioc_self hr₁) (Ioo_subset_Ioc_self hr₂) hr₁₂)
  let ω := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hfmt (r : ℝ) : varifoldVolumeRatio k V x₀ r =
      ω⁻¹ * ((ENNReal.ofReal (r ^ k))⁻¹ * varifoldWeight k V (ball x₀ r)) := by
    rw [varifoldVolumeRatio_def, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (measure_ball_pos volume
      (0 : EuclideanSpace ℝ (Fin k)) one_pos).ne') (Or.inl measure_ball_lt_top.ne)]; ring
  rw [hfmt r₁, hfmt r₂]; gcongr

/-- Sharp unconditional Allard monotonicity in `ℝ` on `Ioo 0 R` (`closedBall x₀ R ⊆ Ω`). -/
theorem IsStationaryVarifoldOn.monotoneOn_varifoldRealVolumeRatio {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V) {x₀ : E} {R : ℝ}
    (hsub : closedBall x₀ R ⊆ Ω) : MonotoneOn (varifoldRealVolumeRatio k V x₀) (Ioo 0 R) := by
  have hvar : IsVarifoldOn k Ω V := (isStationaryVarifoldOn_iff.mp hV).1
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hfin₂ := (hvar.varifoldVolumeRatio_lt_top hr₂.1
    ((closedBall_subset_closedBall hr₂.2.le).trans hsub)).1
  rw [varifoldRealVolumeRatio_def, varifoldRealVolumeRatio_def]
  exact ENNReal.toReal_mono hfin₂.ne (hV.monotoneOn_varifoldVolumeRatio hsub hr₁ hr₂ hr₁₂)

/-- Unconditional existence of the `k`-dimensional varifold density limit as `r → 0⁺` on `Ω`. -/
theorem IsStationaryVarifoldOn.tendsto_varifoldVolumeRatio {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V) {x : E} (hx : x ∈ Ω) :
    Tendsto (varifoldVolumeRatio k V x) (𝓝[>] 0) (𝓝 (varifoldLowerDensity k V x)) :=
  tendsto_varifoldVolumeRatio_of_monotoneOn
    (isVarifoldOn_iff.mp (isStationaryVarifoldOn_iff.mp hV).1).1
    (fun _ _ _ _ hRU ↦ hV.monotoneOn_varifoldVolumeRatio hRU) hx

/-- Unconditional finiteness `varifoldLowerDensity k V x < ⊤` at every `x ∈ Ω`. -/
theorem IsStationaryVarifoldOn.varifoldLowerDensity_lt_top {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V) {x : E} (hx : x ∈ Ω) :
    varifoldLowerDensity k V x < ⊤ := by
  have hvar : IsVarifoldOn k Ω V := (isStationaryVarifoldOn_iff.mp hV).1
  exact hvar.varifoldLowerDensity_lt_top_of_monotoneOn (isVarifoldOn_iff.mp hvar).1 Subset.rfl
    (fun _ _ _ _ hRU ↦ hV.monotoneOn_varifoldVolumeRatio hRU) hx

/-- Unconditional upper semicontinuity of `varifoldLowerDensity k V` on `Ω`. -/
theorem IsStationaryVarifoldOn.upperSemicontinuousOn_varifoldLowerDensity {k : ℕ} {Ω : Set E}
    {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V) :
    UpperSemicontinuousOn (varifoldLowerDensity k V) Ω :=
  upperSemicontinuousOn_varifoldLowerDensity_of_monotoneOn
    (isVarifoldOn_iff.mp (isStationaryVarifoldOn_iff.mp hV).1).1
    (fun _ _ _ _ hRU ↦ hV.monotoneOn_varifoldVolumeRatio hRU)

/-- Unconditional real-valued upper semicontinuity of `x ↦ (varifoldLowerDensity k V x).toReal`. -/
theorem IsStationaryVarifoldOn.upperSemicontinuousOn_toReal_varifoldLowerDensity {k : ℕ}
    {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} (hV : IsStationaryVarifoldOn k Ω V) :
    UpperSemicontinuousOn (fun x ↦ (varifoldLowerDensity k V x).toReal) Ω := by
  have hvar : IsVarifoldOn k Ω V := (isStationaryVarifoldOn_iff.mp hV).1
  exact hvar.upperSemicontinuousOn_toReal_varifoldLowerDensity_of_monotoneOn
    (isVarifoldOn_iff.mp hvar).1 Subset.rfl
    (fun _ _ _ _ hRU ↦ hV.monotoneOn_varifoldVolumeRatio hRU)
end AllardMonotonicity

/-! ### Gaussian Weighted First Variation, Self-Shrinkers, and Witnesses -/

section GaussianFirstVariation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiff_gaussianVarifoldWeight {n : ℕ∞} (x₀ : E) (σ : ℝ) :
    ContDiff ℝ n (gaussianVarifoldWeight x₀ σ) := by
  rw [gaussianVarifoldWeight_def]
  exact Real.contDiff_exp.comp ((((contDiff_id.sub contDiff_const).norm_sq ℝ).neg).div_const _)

private lemma hasFDerivAt_gaussianVarifoldWeight (x₀ : E) {σ : ℝ} (hσ : 0 < σ) (x : E) :
    HasFDerivAt (gaussianVarifoldWeight x₀ σ)
      (-(gaussianVarifoldWeight x₀ σ x / (2 * σ)) • innerSL ℝ (x - x₀)) x := by
  have hnorm : HasFDerivAt (fun z : E ↦ ‖z - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - x₀)) x :=
    ((hasFDerivAt_id x).sub_const x₀).norm_sq.congr_fderiv (by ext v; simp [two_smul])
  have harg : HasFDerivAt (fun z : E ↦ -‖z - x₀‖ ^ 2 / (4 * σ))
      ((-(1 / (2 * σ))) • innerSL ℝ (x - x₀)) x :=
    ((hnorm.const_mul (-(1 / (4 * σ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)).congr_fderiv
        (by ext v; simp only [smul_apply, smul_eq_mul]; field_simp [hσ.ne']; ring)
  rw [gaussianVarifoldWeight_def]
  exact ((Real.hasDerivAt_exp _).comp_hasFDerivAt x harg).congr_fderiv
    (by ext v; simp only [smul_apply, smul_eq_mul]; ring)

/-- Multiplying `X ∈ C^1_c(Ω; E)` by `gaussianVarifoldWeight x₀ σ` preserves `C^1_c(Ω; E)`. -/
theorem IsC1CompactlySupportedOn.gaussianVarifoldWeight_smul {Ω : Set E} (x₀ : E) (σ : ℝ)
    {X : E → E} (hX : IsC1CompactlySupportedOn Ω X) :
    IsC1CompactlySupportedOn Ω (fun x ↦ gaussianVarifoldWeight x₀ σ x • X x) := by
  rcases isC1CompactlySupportedOn_iff.mp hX with ⟨hX_c1, hX_supp, hX_Ω⟩
  exact isC1CompactlySupportedOn_iff.mpr ⟨(contDiff_gaussianVarifoldWeight x₀ σ).smul hX_c1,
    hX_supp.smul_left, (tsupport_smul_subset_right _ X).trans hX_Ω⟩

variable [FiniteDimensional ℝ E]

/-- Gaussian product rule for tangential divergence along `P ∈ Gr_k(E)` (`0 < σ`). -/
theorem tangentialDivergence_gaussianVarifoldWeight_smul {k : ℕ} {P : E →L[ℝ] E}
    (hP : P ∈ projectionGrassmannian E k) (x₀ : E) {σ : ℝ} (hσ : 0 < σ) {X : E → E} {x : E}
    (hX : DifferentiableAt ℝ X x) :
    tangentialDivergence P (fun z ↦ gaussianVarifoldWeight x₀ σ z • X z) x =
      gaussianVarifoldWeight x₀ σ x *
        (tangentialDivergence P X x - (1 / (2 * σ)) * ⟪P (x - x₀), X x⟫_ℝ) := by
  have hsa : IsSelfAdjoint P := isSelfAdjoint_of_mem_projectionGrassmannian hP
  have hdProd : HasFDerivAt (fun z ↦ gaussianVarifoldWeight x₀ σ z • X z) _ x :=
    (hasFDerivAt_gaussianVarifoldWeight x₀ hσ x).smul hX.hasFDerivAt
  have hsmul : (-(gaussianVarifoldWeight x₀ σ x / (2 * σ)) • innerSL ℝ (x - x₀)).smulRight (X x) =
      (-(gaussianVarifoldWeight x₀ σ x / (2 * σ))) •
        (innerSL ℝ (x - x₀)).smulRight (X x) := by ext v; simp [mul_smul]
  have htr : (P.comp ((innerSL ℝ (x - x₀)).smulRight (X x))).toLinearMap =
      (innerSL ℝ (x - x₀)).toLinearMap.smulRight (P (X x)) := by ext v; simp
  have hinner : ⟪x - x₀, P (X x)⟫_ℝ = ⟪P (x - x₀), X x⟫_ℝ := by
    rw [← P.adjoint_inner_left (X x) (x - x₀), hsa.adjoint_eq]
  rw [tangentialDivergence_def, hdProd.fderiv, hsmul, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← tangentialDivergence_def, htr, LinearMap.trace_smulRight, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, hinner]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- Gaussian weighted first-variation identity under `HasGeneralizedMeanCurvatureOn k Ω V H`. -/
theorem HasGeneralizedMeanCurvatureOn.integral_gaussianVarifoldWeight_div
    {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} {H : E → E}
    (hH : HasGeneralizedMeanCurvatureOn k Ω V H) (x₀ : E) {σ : ℝ} (hσ : 0 < σ)
    {X : E → E} (hX : IsC1CompactlySupportedOn Ω X) :
    ∫ p, gaussianVarifoldWeight x₀ σ p.1 * tangentialDivergence p.2 X p.1 ∂V =
      ∫ p, gaussianVarifoldWeight x₀ σ p.1 *
        ⟪(1 / (2 * σ)) • p.2 (p.1 - x₀) - H p.1, X p.1⟫_ℝ ∂V := by
  rcases hasGeneralizedMeanCurvatureOn_iff.mp hH with ⟨hvar, hmc⟩
  rcases isC1CompactlySupportedOn_iff.mp hX with ⟨hX_c1, hX_supp, hX_Ω⟩
  let Y : E → E := fun z ↦ gaussianVarifoldWeight x₀ σ z • X z
  obtain ⟨hint_HY, hfv_Y⟩ := hmc (hX.gaussianVarifoldWeight_smul x₀ σ)
  have hw_eq : varifoldWeight k V = Measure.map Prod.fst V := hvar.varifoldWeight_eq_map_fst
  have haesm_HY : AEStronglyMeasurable (fun x ↦ ⟪H x, Y x⟫_ℝ) (Measure.map Prod.fst V) :=
    hw_eq ▸ hint_HY.aestronglyMeasurable
  have hint_HX : Integrable (fun p : E × (E →L[ℝ] E) ↦
      gaussianVarifoldWeight x₀ σ p.1 * ⟪H p.1, X p.1⟫_ℝ) V :=
    ((integrable_map_measure haesm_HY measurable_fst.aemeasurable).mp (hw_eq ▸ hint_HY)).congr
      (Eventually.of_forall fun _ ↦ by simp [Y, inner_smul_right])
  have hint_map_eq : ∫ x, ⟪H x, Y x⟫_ℝ ∂varifoldWeight k V =
      ∫ p, gaussianVarifoldWeight x₀ σ p.1 * ⟪H p.1, X p.1⟫_ℝ ∂V := by
    rw [hw_eq, integral_map measurable_fst.aemeasurable haesm_HY]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Y, inner_smul_right])
  have hint_div : Integrable (fun p : E × (E →L[ℝ] E) ↦
      gaussianVarifoldWeight x₀ σ p.1 * tangentialDivergence p.2 X p.1) V :=
    integrable_of_isCompact_support hvar hX_supp.isCompact hX_Ω
      (((continuous_gaussianVarifoldWeight x₀ σ).comp continuous_fst).mul
        (continuous_tangentialDivergence hX_c1))
      fun _ hp ↦ by simp [tangentialDivergence_def, fderiv_of_notMem_tsupport ℝ hp]
  have hint_drift : Integrable (fun p : E × (E →L[ℝ] E) ↦
      gaussianVarifoldWeight x₀ σ p.1 * ((1 / (2 * σ)) * ⟪p.2 (p.1 - x₀), X p.1⟫_ℝ)) V :=
    integrable_of_isCompact_support hvar hX_supp.isCompact hX_Ω
      (((continuous_gaussianVarifoldWeight x₀ σ).comp continuous_fst).mul
        (continuous_const.mul (continuous_inner.comp
          ((isBoundedBilinearMap_apply.continuous.comp
            (continuous_snd.prodMk (continuous_fst.sub continuous_const))).prodMk
            (hX_c1.continuous.comp continuous_fst)))))
      fun _ hp ↦ by simp [image_eq_zero_of_notMem_tsupport hp]
  have hae_Y : (fun p : E × (E →L[ℝ] E) ↦ tangentialDivergence p.2 Y p.1) =ᵐ[V]
      fun p ↦ gaussianVarifoldWeight x₀ σ p.1 * tangentialDivergence p.2 X p.1 -
        gaussianVarifoldWeight x₀ σ p.1 * ((1 / (2 * σ)) * ⟪p.2 (p.1 - x₀), X p.1⟫_ℝ) := by
    filter_upwards [ae_iff.mpr hvar.compl_univ_prod_eq_zero] with ⟨x, P⟩ ⟨_, hP⟩
    rw [tangentialDivergence_gaussianVarifoldWeight_smul hP x₀ hσ
      (hX_c1.differentiable one_ne_zero x)]; ring
  have hlhs : varifoldFirstVariation V Y =
      (∫ p, gaussianVarifoldWeight x₀ σ p.1 * tangentialDivergence p.2 X p.1 ∂V) -
        ∫ p, gaussianVarifoldWeight x₀ σ p.1 * ((1 / (2 * σ)) * ⟪p.2 (p.1 - x₀), X p.1⟫_ℝ) ∂V := by
    rw [varifoldFirstVariation_def, integral_congr_ae hae_Y, integral_sub hint_div hint_drift]
  have hrhs_split : ∫ p, gaussianVarifoldWeight x₀ σ p.1 *
        ⟪(1 / (2 * σ)) • p.2 (p.1 - x₀) - H p.1, X p.1⟫_ℝ ∂V =
      (∫ p, gaussianVarifoldWeight x₀ σ p.1 * ((1 / (2 * σ)) * ⟪p.2 (p.1 - x₀), X p.1⟫_ℝ) ∂V) -
        ∫ p, gaussianVarifoldWeight x₀ σ p.1 * ⟪H p.1, X p.1⟫_ℝ ∂V := by
    rw [← integral_sub hint_drift hint_HX]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [inner_sub_left, inner_smul_left]; simp only [conj_trivial]; ring)
  linarith [hfv_Y, hint_map_eq, hlhs, hrhs_split]

/-- Self-shrinker weighted first variation (`H p.1 = -(1 / (2 * σ)) • p.2.orthCompl (p.1 - x₀)`). -/
theorem HasGeneralizedMeanCurvatureOn.integral_gaussianVarifoldWeight_of_selfShrinker
    {k : ℕ} {Ω : Set E} {V : Measure (E × (E →L[ℝ] E))} {H : E → E}
    (hH : HasGeneralizedMeanCurvatureOn k Ω V H) (x₀ : E) {σ : ℝ} (hσ : 0 < σ)
    (hshrink : ∀ᵐ p ∂V, H p.1 = -(1 / (2 * σ)) • p.2.orthCompl (p.1 - x₀))
    {X : E → E} (hX : IsC1CompactlySupportedOn Ω X) :
    (∀ᵐ p ∂V, (1 / (2 * σ)) • p.2 (p.1 - x₀) - H p.1 = (1 / (2 * σ)) • (p.1 - x₀)) ∧
      ∫ p, gaussianVarifoldWeight x₀ σ p.1 * tangentialDivergence p.2 X p.1 ∂V =
        ∫ p, gaussianVarifoldWeight x₀ σ p.1 * ⟪(1 / (2 * σ)) • (p.1 - x₀), X p.1⟫_ℝ ∂V := by
  have hae : ∀ᵐ p ∂V, (1 / (2 * σ)) • p.2 (p.1 - x₀) - H p.1 = (1 / (2 * σ)) • (p.1 - x₀) :=
    hshrink.mono fun _ hp ↦ by
      rw [hp, ContinuousLinearMap.orthCompl_apply, neg_smul, sub_neg_eq_add, ← smul_add,
        add_sub_cancel]
  refine ⟨hae, ?_⟩; rw [hH.integral_gaussianVarifoldWeight_div x₀ hσ hX]
  exact integral_congr_ae (hae.mono fun _ hp ↦ by dsimp only; rw [hp])
end GaussianFirstVariation

section FlatPlaneGaussianAndDirac
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact Gaussian `F`-functional of `flatPlaneVarifold k W` (`Module.finrank ℝ W = k`, `0 < σ`). -/
theorem gaussianAreaFunctional_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) (x₀ : E) {σ : ℝ} (hσ : 0 < σ) :
    gaussianAreaFunctional k x₀ σ (flatPlaneVarifold k W) =
      Real.exp (-‖(W.starProjection : E →L[ℝ] E).orthCompl x₀‖ ^ 2 / (4 * σ)) := by
  let P : E →L[ℝ] E := W.starProjection
  have hP : P ∈ projectionGrassmannian E k := starProjection_mem_projectionGrassmannian_iff.mpr hW
  let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
  let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp eW.toLinearIsometry
  have hrange : range Φ = (W : Set E) := Set.ext fun x ↦
    ⟨by rintro ⟨u, rfl⟩; exact (eW u).property, fun hx ↦ ⟨eW.symm ⟨x, hx⟩, by simp [Φ]⟩⟩
  have hmeas_W : μHE[k].restrict (W : Set E) =
      Measure.map Φ (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    rw [← hrange, ← Φ.isometry.map_euclideanHausdorffMeasure,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  let u₀ : EuclideanSpace ℝ (Fin k) := eW.symm ⟨P x₀, W.starProjection_apply_mem x₀⟩
  have hpt (u : EuclideanSpace ℝ (Fin k)) : gaussianVarifoldWeight x₀ σ (Φ u) =
      Real.exp (-(4 * σ)⁻¹ * ‖u - u₀‖ ^ 2) * Real.exp (-‖P.orthCompl x₀‖ ^ 2 / (4 * σ)) := by
    have hPΦ : P (Φ u) = Φ u := Submodule.starProjection_eq_self_iff.mpr (eW u).property
    have hnorm_tan : ‖P (Φ u - x₀)‖ ^ 2 = ‖u - u₀‖ ^ 2 := by
      rw [map_sub, hPΦ, show P x₀ = Φ u₀ by simp [Φ, u₀], ← map_sub, Φ.norm_map]
    have hnorm_orth : ‖P.orthCompl (Φ u - x₀)‖ ^ 2 = ‖P.orthCompl x₀‖ ^ 2 := by
      rw [map_sub, ContinuousLinearMap.orthCompl_apply, hPΦ, sub_self, zero_sub, norm_neg]
    rw [gaussianVarifoldWeight_apply, ← norm_apply_sq_add_norm_orthCompl_sq hP (Φ u - x₀),
      hnorm_tan, hnorm_orth, ← Real.exp_add]; congr 1; ring
  have hgauss : ∫ v : EuclideanSpace ℝ (Fin k), Real.exp (-(4 * σ)⁻¹ * ‖v‖ ^ 2) =
      (4 * Real.pi * σ) ^ ((k : ℝ) / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < (4 * σ)⁻¹),
      finrank_euclideanSpace_fin]; congr 1; field_simp [hσ.ne']
  rw [gaussianAreaFunctional_def, varifoldWeight_flatPlaneVarifold W hW, hmeas_W,
    integral_map Φ.continuous.aemeasurable
      (continuous_gaussianVarifoldWeight x₀ σ).aestronglyMeasurable]
  simp_rw [hpt]
  rw [integral_mul_const, integral_sub_right_eq_self
    (fun v : EuclideanSpace ℝ (Fin k) ↦ Real.exp (-(4 * σ)⁻¹ * ‖v‖ ^ 2)) u₀, hgauss, ← mul_assoc,
    ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * σ),
    show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- Upper bound `gaussianAreaFunctional k x₀ σ (flatPlaneVarifold k W) ≤ 1` (`0 < σ`). -/
theorem gaussianAreaFunctional_flatPlaneVarifold_le_one {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) (x₀ : E) {σ : ℝ} (hσ : 0 < σ) :
    gaussianAreaFunctional k x₀ σ (flatPlaneVarifold k W) ≤ 1 := by
  rw [gaussianAreaFunctional_flatPlaneVarifold W hW x₀ hσ, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Equality `gaussianAreaFunctional k x₀ σ (flatPlaneVarifold k W) = 1 ↔ x₀ ∈ W` (`0 < σ`). -/
theorem gaussianAreaFunctional_flatPlaneVarifold_eq_one_iff {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) (x₀ : E) {σ : ℝ} (hσ : 0 < σ) :
    gaussianAreaFunctional k x₀ σ (flatPlaneVarifold k W) = 1 ↔ x₀ ∈ W := by
  have h4σ : (4 * σ) ≠ 0 := by positivity
  rw [gaussianAreaFunctional_flatPlaneVarifold W hW x₀ hσ, Real.exp_eq_one_iff, div_eq_zero_iff,
    or_iff_left h4σ, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero,
    ContinuousLinearMap.orthCompl_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- Negative witness: `Measure.dirac (x₀, P₀)` (`1 ≤ k`, `P₀ ∈ Gr_k(E)`) is `StrictAntiOn`. -/
theorem strictAntiOn_varifoldRealVolumeRatio_dirac {k : ℕ} (hk : 1 ≤ k) (x₀ : E)
    {P₀ : E →L[ℝ] E} (hP₀ : P₀ ∈ projectionGrassmannian E k) :
    StrictAntiOn (varifoldRealVolumeRatio k (Measure.dirac (x₀, P₀)) x₀) (Ioi 0) :=
  fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    have heval {r : ℝ} (hr : 0 < r) :
        varifoldRealVolumeRatio k (Measure.dirac (x₀, P₀)) x₀ r =
          ((volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal * r ^ k)⁻¹ := by
      rw [varifoldRealVolumeRatio_def, varifoldVolumeRatio_def,
        (isVarifoldOn_dirac isOpen_univ (mem_univ x₀) hP₀).2,
        Measure.dirac_apply_of_mem (mem_ball_self hr), ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le k), one_div]
    rw [heval hr₁, heval hr₂]
    have hω_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k)) one_pos).ne'
        measure_ball_lt_top.ne
    exact inv_strictAnti₀ (mul_pos hω_pos (pow_pos hr₁ k))
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr₁₂ hr₁.le (by omega)) hω_pos)

/-- For `1 ≤ k`, `0 < R`, and `P₀ ∈ Gr_k(E)`, `Measure.dirac (x₀, P₀)` violates monotonicity. -/
theorem not_monotoneOn_varifoldRealVolumeRatio_dirac {k : ℕ} (hk : 1 ≤ k) (x₀ : E)
    {P₀ : E →L[ℝ] E} (hP₀ : P₀ ∈ projectionGrassmannian E k) {R : ℝ} (hR : 0 < R) :
    ¬ MonotoneOn (varifoldRealVolumeRatio k (Measure.dirac (x₀, P₀)) x₀) (Ioo 0 R) := by
  intro hmono
  have hr₁ : R / 3 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  have hr₂ : 2 * R / 3 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  have hlt : R / 3 < 2 * R / 3 := by linarith
  exact (not_le_of_gt (strictAntiOn_varifoldRealVolumeRatio_dirac hk x₀ hP₀ hr₁.1 hr₂.1 hlt))
    (hmono hr₁ hr₂ hlt.le)

/-- Witness on `[Nontrivial E]` separating stationary `1`-planes from Dirac `1`-varifolds. -/
theorem exists_stationary_and_nonstationary_varifold_witness [Nontrivial E] :
    ∃ V_pos V_neg : Measure (E × (E →L[ℝ] E)),
      IsStationaryVarifoldOn 1 univ V_pos ∧
      MonotoneOn (varifoldRealVolumeRatio 1 V_pos 0) (Ioo 0 1) ∧
      gaussianAreaFunctional 1 0 1 V_pos = 1 ∧ ¬ IsStationaryVarifoldOn 1 univ V_neg ∧
      StrictAntiOn (varifoldRealVolumeRatio 1 V_neg 0) (Ioi 0) ∧
      ¬ MonotoneOn (varifoldRealVolumeRatio 1 V_neg 0) (Ioo 0 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let W : Submodule ℝ E := ℝ ∙ v
  have hW : Module.finrank ℝ W = 1 := finrank_span_singleton hv
  have hPW := starProjection_mem_projectionGrassmannian_iff.mpr hW
  have hstat := isStationaryVarifoldOn_flatPlaneVarifold W hW
  exact ⟨flatPlaneVarifold 1 W, Measure.dirac (0, W.starProjection), hstat,
    hstat.monotoneOn_varifoldRealVolumeRatio (subset_univ _),
    (gaussianAreaFunctional_flatPlaneVarifold_eq_one_iff W hW 0 one_pos).mpr W.zero_mem,
    not_isStationaryVarifoldOn_dirac le_rfl isOpen_univ (mem_univ 0) hPW,
    strictAntiOn_varifoldRealVolumeRatio_dirac le_rfl 0 hPW,
    not_monotoneOn_varifoldRealVolumeRatio_dirac le_rfl 0 hPW one_pos⟩
end FlatPlaneGaussianAndDirac

/-- Planar witness on `ℝ²` (`F = 1` on-plane, `F < 1` off-plane, Dirac `StrictAntiOn`). -/
theorem planarGaussianAndDiracWitness :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single 0 1
    gaussianAreaFunctional 1 0 1 (flatPlaneVarifold 1 W) = 1 ∧
      gaussianAreaFunctional 1 (EuclideanSpace.single 1 1) 1 (flatPlaneVarifold 1 W) < 1 ∧
      StrictAntiOn (varifoldRealVolumeRatio 1 (Measure.dirac (0, planarHorizontalProj)) 0)
        (Ioi 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have hW : Module.finrank ℝ W = 1 := finrank_span_singleton fun h0 ↦ by
    simpa [e₀] using congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
  have hnot_mem : e₁ ∉ W := fun hmem ↦ by
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    simpa [e₀, e₁] using congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hc
  exact ⟨(gaussianAreaFunctional_flatPlaneVarifold_eq_one_iff W hW 0 one_pos).mpr W.zero_mem,
    lt_of_le_of_ne (gaussianAreaFunctional_flatPlaneVarifold_le_one W hW e₁ one_pos) fun heq ↦
      hnot_mem ((gaussianAreaFunctional_flatPlaneVarifold_eq_one_iff W hW e₁ one_pos).mp heq),
    strictAntiOn_varifoldRealVolumeRatio_dirac le_rfl 0
      planarHorizontalProj_mem_projectionGrassmannian⟩

end MeasureTheory

end
