module

public import PaperLib.Analysis.Sobolev.FormSobolev.Pointwise
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Friedrichs Mollification of Differential Forms and Weakly Singular Radial Kernels

This module constructs radial Friedrichs mollifiers on finite-dimensional real inner product
spaces, proves commutation with the distributional exterior derivative, establishes `L^p`,
compact-uniform, and Lipschitz-derivative approximation properties, and records integrability
and exact ball integrals for weakly singular radial kernels:

1. **Radial Friedrichs mollifier**: `FormSobolev.unitRadialBump`, `FormSobolev.scaledRadialBump`,
   `FormSobolev.standardMollifier`, `FormSobolev.mollifierKernel`, and the convolution operators
   `FormSobolev.mollifyVec` and `FormSobolev.mollifyForm` with smoothness, radial symmetry,
   support, and linearity properties.
2. **Commutation with distributional exterior derivative**:
   `FormSobolev.hasDistributionalExtDerivOn_mollifyForm` and
   `FormSobolev.extDeriv_mollifyForm_eq_mollifyForm_distExtDeriv`, proving
   `d(ρ_ε ⋆ ω) = ρ_ε ⋆ (dω)` on any open subset `V` whose closed `ε`-neighborhood lies in `Ω`.
3. **Approximation and Lipschitz regularity**: `L^p` contraction (`eLpNorm_mollifyVec_le`,
   `eLpNorm_mollifyForm_le`), `L^p` convergence for `1 ≤ p < ∞`
   (`tendsto_eLpNorm_mollifyVec_sub`, `tendsto_eLpNorm_mollifyForm_sub`), uniform convergence on
   compact sets (`tendstoUniformlyOn_mollifyVec_of_continuousOn`), Lipschitz preservation, and
   derivative commutation (`fderiv_mollifyVec_of_lipschitzWith`,
   `ae_tendsto_fderiv_mollifyVec_of_lipschitzWith`).
4. **Weakly singular radial kernels**: integrability and exact surface-area formula for
   `‖x‖ ^ (1 - n)` on balls (`integrableOn_ball_norm_rpow_one_sub_finrank`,
   `integral_ball_norm_rpow_one_sub_finrank`), subcritical integrability of
   `‖x‖ ^ (-q * (n - 1))` (`integrableOn_ball_norm_rpow_neg_mul`), and vanishing of ball
   integrals as the radius tends to `0⁺` (`tendsto_setIntegral_ball_norm_rpow_zero`).

## Main declarations

* `FormSobolev.unitRadialBump`, `FormSobolev.scaledRadialBump`, `FormSobolev.standardMollifier`,
  `FormSobolev.mollifierKernel`
* `FormSobolev.mollifyVec`, `FormSobolev.mollifyForm`, `FormSobolev.contDiff_mollifyVec`,
  `FormSobolev.contDiff_mollifyForm`
* `FormSobolev.hasDistributionalExtDerivOn_mollifyForm`,
  `FormSobolev.extDeriv_mollifyForm_eq_mollifyForm_distExtDeriv`
* `FormSobolev.eLpNorm_mollifyVec_le`, `FormSobolev.eLpNorm_mollifyForm_le`,
  `FormSobolev.tendsto_eLpNorm_mollifyVec_sub`, `FormSobolev.tendsto_eLpNorm_mollifyForm_sub`,
  `FormSobolev.tendstoUniformlyOn_mollifyVec_of_continuousOn`,
  `FormSobolev.lipschitzWith_mollifyVec`, `FormSobolev.norm_fderiv_mollifyVec_le_of_lipschitzWith`,
  `FormSobolev.fderiv_mollifyVec_of_lipschitzWith`,
  `FormSobolev.ae_tendsto_fderiv_mollifyVec_of_lipschitzWith`
* `FormSobolev.integrableOn_ball_norm_rpow_one_sub_finrank`,
  `FormSobolev.integral_ball_norm_rpow_one_sub_finrank`,
  `FormSobolev.integrableOn_ball_norm_rpow_neg_mul`,
  `FormSobolev.tendsto_setIntegral_ball_norm_rpow_zero`,
  `FormSobolev.tendsto_setIntegral_ball_norm_rpow_neg_mul_zero`

## References

* Vladimir Gol'dshtein, Yaroslav Kopylov, Roman Panenko, *Some Poincaré--Sobolev inequalities
  for differential forms*, arXiv:2507.05851 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Convolution Distributions ENNReal NNReal Pointwise Topology

namespace FormSobolev

/-! ### Radial Friedrichs Standard Mollifier and Rescaled Kernel -/

section StandardMollifier

/-- Radial smooth bump centered at `0` with inner radius `1 / 2` and outer radius `1`. -/
def unitRadialBump (E : Type*) [Zero E] : ContDiffBump (0 : E) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

@[simp]
theorem unitRadialBump_rIn (E : Type*) [Zero E] : (unitRadialBump E).rIn = 1 / 2 :=
  rfl

@[simp]
theorem unitRadialBump_rOut (E : Type*) [Zero E] : (unitRadialBump E).rOut = 1 :=
  rfl

/-- Radial smooth bump centered at `0` with inner radius `ε / 2` and outer radius `ε`. -/
def scaledRadialBump (E : Type*) [Zero E] {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : E) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

@[simp]
theorem scaledRadialBump_rIn (E : Type*) [Zero E] {ε : ℝ} (hε : 0 < ε) :
    (scaledRadialBump E hε).rIn = ε / 2 :=
  rfl

@[simp]
theorem scaledRadialBump_rOut (E : Type*) [Zero E] {ε : ℝ} (hε : 0 < ε) :
    (scaledRadialBump E hε).rOut = ε :=
  rfl

theorem scaledRadialBump_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    scaledRadialBump E hε x = unitRadialBump E (ε⁻¹ • x) := by
  have hratio : ε / (ε / 2) = (1 : ℝ) / (1 / 2) := by field_simp
  have hscale : (ε / 2)⁻¹ • x = (1 / 2 : ℝ)⁻¹ • (ε⁻¹ • x) := by
    rw [smul_smul]
    congr 1
    field_simp
  simp only [ContDiffBump.apply, sub_zero, scaledRadialBump_rIn, scaledRadialBump_rOut,
    unitRadialBump_rIn, unitRadialBump_rOut]
  rw [hratio, hscale]

/-- Standard radial Friedrichs mollifier on a finite-dimensional real inner product space `E`,
supported in `closedBall 0 1` with unit integral and radial symmetry. -/
def standardMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : E → ℝ :=
  (unitRadialBump E).normed volume

/-- Rescaled Friedrichs mollifier kernel `ρ_ε(x) = |ε|⁻ⁿ ρ(ε⁻¹ x)` for `ε ≠ 0` and `0` at `ε = 0`.
For every `ε > 0`, this coincides pointwise with `(scaledRadialBump E hε).normed volume`. -/
def mollifierKernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (x : E) : ℝ :=
  if ε = 0 then 0 else |ε|⁻¹ ^ Module.finrank ℝ E * standardMollifier E (ε⁻¹ • x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem standardMollifier_def :
    standardMollifier E = (unitRadialBump E).normed volume :=
  rfl

theorem standardMollifier_apply (x : E) :
    standardMollifier E x = (unitRadialBump E).normed volume x :=
  rfl

theorem standardMollifier_nonneg (x : E) : 0 ≤ standardMollifier E x :=
  (unitRadialBump E).nonneg_normed x

@[simp]
theorem standardMollifier_neg (x : E) : standardMollifier E (-x) = standardMollifier E x :=
  (unitRadialBump E).normed_neg x

theorem contDiff_standardMollifier : ContDiff ℝ (⊤ : ℕ∞) (standardMollifier E) :=
  (unitRadialBump E).contDiff_normed

theorem hasCompactSupport_standardMollifier : HasCompactSupport (standardMollifier E) :=
  (unitRadialBump E).hasCompactSupport_normed

theorem tsupport_standardMollifier : tsupport (standardMollifier E) = closedBall (0 : E) 1 := by
  rw [standardMollifier_def]
  simpa using (unitRadialBump E).tsupport_normed_eq (μ := volume)

theorem tsupport_standardMollifier_subset :
    tsupport (standardMollifier E) ⊆ closedBall (0 : E) 1 :=
  tsupport_standardMollifier.subset

theorem integral_standardMollifier : ∫ x : E, standardMollifier E x = 1 :=
  (unitRadialBump E).integral_normed

theorem integrable_standardMollifier : Integrable (standardMollifier E) volume :=
  (unitRadialBump E).integrable_normed

@[simp]
theorem mollifierKernel_zero (x : E) : mollifierKernel E 0 x = 0 := by
  simp [mollifierKernel]

theorem mollifierKernel_eq_scaledRadialBump_normed {ε : ℝ} (hε : 0 < ε) :
    mollifierKernel E ε = (scaledRadialBump E hε).normed volume := by
  ext x
  have hI : ∫ y : E, scaledRadialBump E hε y =
      (ε⁻¹ ^ Module.finrank ℝ E)⁻¹ * ∫ y : E, unitRadialBump E y := by
    simp_rw [scaledRadialBump_apply hε]
    simpa [smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg (volume : Measure E) (unitRadialBump E) ε⁻¹
        (hR := inv_nonneg.mpr hε.le)
  have hI0 : ∫ y : E, unitRadialBump E y ≠ 0 := (unitRadialBump E).integral_pos.ne'
  have hpow : ε ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hε.ne'
  rw [ContDiffBump.normed_def, hI, scaledRadialBump_apply hε]
  simp only [mollifierKernel, hε.ne', ↓reduceIte, abs_of_pos hε, standardMollifier_apply,
    ContDiffBump.normed_def]
  rw [inv_pow, inv_inv]
  field_simp

theorem mollifierKernel_eq_scaledRadialBump_normed_abs {ε : ℝ} (hε : ε ≠ 0) :
    mollifierKernel E ε = (scaledRadialBump E (abs_pos.mpr hε)).normed volume := by
  rw [← mollifierKernel_eq_scaledRadialBump_normed (abs_pos.mpr hε)]
  ext x
  simp only [mollifierKernel, hε, abs_eq_zero, ↓reduceIte, abs_abs]
  rcases lt_or_gt_of_ne hε with hneg | hpos
  · rw [abs_of_neg hneg, inv_neg, neg_smul, standardMollifier_neg]
  · rw [abs_of_pos hpos]

theorem mollifierKernel_nonneg (ε : ℝ) (x : E) : 0 ≤ mollifierKernel E ε x := by
  by_cases hε : ε = 0
  · simp [hε]
  · rw [mollifierKernel_eq_scaledRadialBump_normed_abs hε]
    exact (scaledRadialBump E (abs_pos.mpr hε)).nonneg_normed x

@[simp]
theorem mollifierKernel_neg (ε : ℝ) (x : E) : mollifierKernel E ε (-x) = mollifierKernel E ε x := by
  by_cases hε : ε = 0
  · simp [hε]
  · rw [mollifierKernel_eq_scaledRadialBump_normed_abs hε]
    exact (scaledRadialBump E (abs_pos.mpr hε)).normed_neg x

theorem integral_mollifierKernel {ε : ℝ} (hε : ε ≠ 0) :
    ∫ x : E, mollifierKernel E ε x = 1 := by
  rw [mollifierKernel_eq_scaledRadialBump_normed_abs hε]
  exact (scaledRadialBump E (abs_pos.mpr hε)).integral_normed

theorem contDiff_mollifierKernel (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierKernel E ε) := by
  by_cases hε : ε = 0
  · have h0 : mollifierKernel E ε = 0 := by ext x; simp [hε]
    rw [h0]
    exact contDiff_const
  · rw [mollifierKernel_eq_scaledRadialBump_normed_abs hε]
    exact (scaledRadialBump E (abs_pos.mpr hε)).contDiff_normed

theorem hasCompactSupport_mollifierKernel (ε : ℝ) :
    HasCompactSupport (mollifierKernel E ε) := by
  by_cases hε : ε = 0
  · have h0 : mollifierKernel E ε = 0 := by ext x; simp [hε]
    rw [h0]
    exact HasCompactSupport.zero
  · rw [mollifierKernel_eq_scaledRadialBump_normed_abs hε]
    exact (scaledRadialBump E (abs_pos.mpr hε)).hasCompactSupport_normed

theorem tsupport_mollifierKernel_eq {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollifierKernel E ε) = closedBall (0 : E) ε := by
  rw [mollifierKernel_eq_scaledRadialBump_normed hε]
  simpa using (scaledRadialBump E hε).tsupport_normed_eq (μ := volume)

theorem tsupport_mollifierKernel_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollifierKernel E ε) ⊆ closedBall (0 : E) ε :=
  (tsupport_mollifierKernel_eq hε).subset

/-- Vector-valued Friedrichs mollification `(ρ_ε ⋆ f)(x)` of `f : E → F`. -/
def mollifyVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (f : E → F) (x : E) : F :=
  (mollifierKernel E ε ⋆[lsmul ℝ ℝ, volume] f) x

theorem mollifyVec_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (f : E → F) :
    mollifyVec ε f = mollifierKernel E ε ⋆[lsmul ℝ ℝ, volume] f :=
  rfl

theorem mollifyVec_eq_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (f : E → F) (x : E) :
    mollifyVec ε f x = ∫ y : E, mollifierKernel E ε y • f (x - y) :=
  rfl

theorem mollifyVec_eq_integral_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (f : E → F) (x : E) :
    mollifyVec ε f x = ∫ y : E, mollifierKernel E ε (x - y) • f y := by
  rw [mollifyVec, ← convolution_flip]
  rfl

@[simp]
theorem mollifyVec_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) (x : E) : mollifyVec ε (0 : E → F) x = 0 := by
  simp [mollifyVec]

@[simp]
theorem mollifyVec_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε c : ℝ) (f : E → F) (x : E) :
    mollifyVec ε (c • f) x = c • mollifyVec ε f x := by
  simp [mollifyVec, convolution_smul]

theorem mollifyVec_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) {f₁ f₂ : E → F}
    (hf₁ : LocallyIntegrable f₁ volume) (hf₂ : LocallyIntegrable f₂ volume) (x : E) :
    mollifyVec ε (f₁ + f₂) x = mollifyVec ε f₁ x + mollifyVec ε f₂ x :=
  ((hasCompactSupport_mollifierKernel ε).convolutionExists_left (lsmul ℝ ℝ)
    (contDiff_mollifierKernel ε).continuous hf₁ x).distrib_add
    ((hasCompactSupport_mollifierKernel ε).convolutionExists_left (lsmul ℝ ℝ)
      (contDiff_mollifierKernel ε).continuous hf₂ x)

theorem mollifyVec_comp_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace F] [CompleteSpace G]
    (ε : ℝ) (L : F →L[ℝ] G) {f : E → F} (hf : LocallyIntegrable f volume) (x : E) :
    mollifyVec ε (L ∘ f) x = L (mollifyVec ε f x) := by
  have hint : Integrable (fun y : E ↦ mollifierKernel E ε y • f (x - y)) volume :=
    ((hasCompactSupport_mollifierKernel ε).convolutionExists_left (lsmul ℝ ℝ)
      (contDiff_mollifierKernel ε).continuous hf x).integrable
  rw [mollifyVec_eq_integral, mollifyVec_eq_integral, ← L.integral_comp_comm hint]
  simp

/-- Friedrichs mollification of a locally integrable vector-valued function is `C^∞`. -/
theorem contDiff_mollifyVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ℝ) {f : E → F} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyVec ε f) :=
  (hasCompactSupport_mollifierKernel ε).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_mollifierKernel ε) hf

/-- Differential-form Friedrichs mollification `(ρ_ε ⋆ ω)(x)` of `ω : E → ⋀[ℝ]^k E`. -/
def mollifyForm (ε : ℝ) {k : ℕ} (ω : E → ⋀[ℝ]^k E) (x : E) : ⋀[ℝ]^k E :=
  mollifyVec ε ω x

theorem mollifyForm_def (ε : ℝ) {k : ℕ} (ω : E → ⋀[ℝ]^k E) :
    mollifyForm ε ω = mollifyVec ε ω :=
  rfl

theorem mollifyForm_apply (ε : ℝ) {k : ℕ} (ω : E → ⋀[ℝ]^k E) (x : E) :
    mollifyForm ε ω x = mollifyVec ε ω x :=
  rfl

theorem mollifyForm_eq_integral (ε : ℝ) {k : ℕ} (ω : E → ⋀[ℝ]^k E) (x : E) :
    mollifyForm ε ω x = ∫ y : E, mollifierKernel E ε y • ω (x - y) :=
  rfl

theorem mollifyForm_eq_integral_sub (ε : ℝ) {k : ℕ} (ω : E → ⋀[ℝ]^k E) (x : E) :
    mollifyForm ε ω x = ∫ y : E, mollifierKernel E ε (x - y) • ω y :=
  mollifyVec_eq_integral_sub ε ω x

@[simp]
theorem mollifyForm_zero (ε : ℝ) (k : ℕ) (x : E) :
    mollifyForm ε (0 : E → ⋀[ℝ]^k E) x = 0 :=
  mollifyVec_zero ε x

@[simp]
theorem mollifyForm_smul (ε c : ℝ) {k : ℕ} (ω : E → ⋀[ℝ]^k E) (x : E) :
    mollifyForm ε (c • ω) x = c • mollifyForm ε ω x :=
  mollifyVec_smul ε c ω x

theorem mollifyForm_add (ε : ℝ) {k : ℕ} {ω₁ ω₂ : E → ⋀[ℝ]^k E}
    (hω₁ : LocallyIntegrable ω₁ volume) (hω₂ : LocallyIntegrable ω₂ volume) (x : E) :
    mollifyForm ε (ω₁ + ω₂) x = mollifyForm ε ω₁ x + mollifyForm ε ω₂ x :=
  mollifyVec_add ε hω₁ hω₂ x

/-- Friedrichs mollification of a locally integrable differential `k`-form is `C^∞`. -/
theorem contDiff_mollifyForm (ε : ℝ) {k : ℕ} {ω : E → ⋀[ℝ]^k E}
    (hω : LocallyIntegrable ω volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyForm ε ω) :=
  contDiff_mollifyVec ε hω

end StandardMollifier

/-! ### Commutation with Distributional Exterior Derivative -/

section ExtDerivCommutation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma translateTestFunction_extDerivCLM {V Ω : Opens E} {h : E}
    (hVΩ : MapsTo (· + h) V Ω) {m : ℕ} (ζ : 𝓓(V, E [⋀^Fin m]→L[ℝ] ℝ)) :
    translateTestFunction hVΩ (TestFunction.extDerivCLM ζ) =
      TestFunction.extDerivCLM (translateTestFunction hVΩ ζ) := by
  ext x v
  simp [TestFunction.extDerivCLM_apply, extDeriv]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma mapsTo_add_neg_of_closedBall_subset {V Ω : Opens E} {ε : ℝ}
    (hVΩ : ∀ x ∈ (V : Set E), closedBall x ε ⊆ (Ω : Set E))
    {y : E} (hy : y ∈ closedBall (0 : E) ε) :
    MapsTo (· + (-y)) V Ω := by
  intro x hx
  apply hVΩ x hx
  simpa [mem_closedBall, dist_eq_norm] using hy

private lemma formCurrent_mollifyForm_eq_integral {j l : ℕ} (hdim : Module.finrank ℝ E = j + l)
    (o : Orientation ℝ E (Fin (j + l))) {V Ω : Opens E} {ε : ℝ} (hε : 0 < ε)
    (hVΩ : ∀ x ∈ (V : Set E), closedBall x ε ⊆ (Ω : Set E))
    {α : E → ⋀[ℝ]^j E} (hα : LocallyIntegrable α volume)
    (ψ : 𝓓(V, E [⋀^Fin l]→L[ℝ] ℝ)) {g : E → ℝ}
    (hg : ∀ y (hy : y ∈ closedBall (0 : E) ε),
      g y = o.formCurrent Ω (alternatingFormEquiv E j ∘ α)
        (translateTestFunction (mapsTo_add_neg_of_closedBall_subset hVΩ hy) ψ)) :
    o.formCurrent V (alternatingFormEquiv E j ∘ mollifyForm ε α) ψ =
      ∫ y : E, mollifierKernel E ε y * g y := by
  let b : OrthonormalBasis (Fin (j + l)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let W : ⋀[ℝ]^j E →L[ℝ] (E [⋀^Fin l]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.wedgeApplyCLM (⇑b.toBasis)).flip.comp
      (alternatingFormEquiv E j).toContinuousLinearMap
  have hW_apply (u : ⋀[ℝ]^j E) (v : E [⋀^Fin l]→L[ℝ] ℝ) :
      W u v = ContinuousAlternatingMap.wedge (alternatingFormEquiv E j u) v b.toBasis := by
    simp [W]
  have hρ_cont : Continuous (mollifierKernel E ε) := (contDiff_mollifierKernel ε).continuous
  have hρ_cpt : HasCompactSupport (mollifierKernel E ε) := hasCompactSupport_mollifierKernel ε
  have hα_loc : LocallyIntegrableOn (alternatingFormEquiv E j ∘ α) Ω b.toBasis.addHaar := by
    rw [b.addHaar_eq_volume]
    exact (alternatingFormEquiv E j).toContinuousLinearMap.locallyIntegrableOn_comp
      (hα.locallyIntegrableOn _)
  have hmα_loc :
      LocallyIntegrableOn (alternatingFormEquiv E j ∘ mollifyForm ε α) V b.toBasis.addHaar := by
    rw [b.addHaar_eq_volume]
    exact (alternatingFormEquiv E j).toContinuousLinearMap.locallyIntegrableOn_comp
      ((contDiff_mollifyForm ε hα).continuous.locallyIntegrable.locallyIntegrableOn _)
  rw [Orientation.formCurrent_apply_eq_signBasis_mul o V b.toBasis hmα_loc, b.addHaar_eq_volume]
  have hinner (x : E) :
      ContinuousAlternatingMap.wedge (alternatingFormEquiv E j (mollifyForm ε α x)) (ψ x)
          b.toBasis =
        ∫ y : E, mollifierKernel E ε y * W (α (x - y)) (ψ x) := by
    rw [← hW_apply]
    have hint : Integrable (fun y : E ↦ mollifierKernel E ε y • α (x - y)) volume :=
      (hρ_cpt.convolutionExists_left (lsmul ℝ ℝ) hρ_cont hα x).integrable
    have hL : ContinuousLinearMap.flip W (ψ x) (mollifyForm ε α x) =
        ∫ y : E, (ContinuousLinearMap.flip W (ψ x)) (mollifierKernel E ε y • α (x - y)) :=
      ((ContinuousLinearMap.flip W (ψ x)).integral_comp_comm hint).symm
    simpa [ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul] using hL
  have hF_int : Integrable
      (fun p : E × E ↦ mollifierKernel E ε p.2 * W (α (p.1 - p.2)) (ψ p.1))
      (volume.prod volume) := by
    set Kψ : Set E := tsupport (ψ : E → E [⋀^Fin l]→L[ℝ] ℝ)
    set Kρ : Set E := closedBall (0 : E) ε
    set Kdiff : Set E := (fun p : E × E ↦ p.1 - p.2) '' (Kψ ×ˢ Kρ)
    have hKψ : IsCompact Kψ := ψ.hasCompactSupport.isCompact
    have hKρ : IsCompact Kρ := isCompact_closedBall 0 ε
    have hKdiff : IsCompact Kdiff := (hKψ.prod hKρ).image (continuous_fst.sub continuous_snd)
    obtain ⟨Cρ, hCρ⟩ := hKρ.exists_bound_of_continuousOn hρ_cont.continuousOn
    obtain ⟨Cψ, hCψ⟩ := hKψ.exists_bound_of_continuousOn ψ.continuous.continuousOn
    set M : ℝ := max Cρ 0 * ‖W‖ * max Cψ 0
    have hM0 : 0 ≤ M := by positivity
    have hmeas : AEStronglyMeasurable
        (fun p : E × E ↦ mollifierKernel E ε p.2 * W (α (p.1 - p.2)) (ψ p.1))
        (volume.prod volume) := by
      have hα_sub : AEStronglyMeasurable (fun p : E × E ↦ α (p.1 - p.2)) (volume.prod volume) := by
        have hq : MeasurePreserving (fun p : E × E ↦ (p.1 - p.2, p.2))
            (volume.prod volume) (volume.prod volume) :=
          measurePreserving_sub_prod volume volume
        exact (hα.aestronglyMeasurable.comp_fst (ν := volume)).comp_measurePreserving hq
      have hW_meas : AEStronglyMeasurable (fun p : E × E ↦ W (α (p.1 - p.2)) (ψ p.1))
          (volume.prod volume) :=
        W.continuous₂.comp_aestronglyMeasurable
          (hα_sub.prodMk (ψ.continuous.comp continuous_fst).aestronglyMeasurable)
      exact ((hρ_cont.comp continuous_snd).aestronglyMeasurable).mul hW_meas
    have hbound (x y : E) :
        ‖mollifierKernel E ε y * W (α (x - y)) (ψ x)‖ ≤
          Kρ.indicator (fun _ ↦ M) y * Kdiff.indicator (fun z ↦ ‖α z‖) (x - y) := by
      by_cases hy : y ∈ Kρ
      · by_cases hx : x ∈ Kψ
        · have hxy : x - y ∈ Kdiff := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
          rw [indicator_of_mem hy, indicator_of_mem hxy, norm_mul]
          calc ‖mollifierKernel E ε y‖ * ‖W (α (x - y)) (ψ x)‖
              ≤ max Cρ 0 * (‖W‖ * ‖α (x - y)‖ * ‖ψ x‖) := by
                gcongr
                · exact (hCρ y hy).trans (le_max_left _ _)
                · exact W.le_opNorm₂ (α (x - y)) (ψ x)
            _ ≤ max Cρ 0 * (‖W‖ * ‖α (x - y)‖ * max Cψ 0) := by
                gcongr
                exact (hCψ x hx).trans (le_max_left _ _)
            _ = M * ‖α (x - y)‖ := by ring
        · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp only [hψ0, map_zero, mul_zero, norm_zero]
          exact mul_nonneg (indicator_nonneg (fun _ _ ↦ hM0) y)
            (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      · have hρ0 : mollifierKernel E ε y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (tsupport_mollifierKernel_subset hε hmem)
        simp [hρ0, hy]
    have hdom : Integrable
        (fun p : E × E ↦ Kρ.indicator (fun _ ↦ M) p.2 * Kdiff.indicator (fun z ↦ ‖α z‖) (p.1 - p.2))
        (volume.prod volume) := by
      have h1 : Integrable (Kdiff.indicator (fun z ↦ ‖α z‖)) volume :=
        (integrable_indicator_iff hKdiff.measurableSet).mpr (hα.integrableOn_isCompact hKdiff).norm
      have h2 : Integrable (Kρ.indicator (fun _ : E ↦ M)) volume :=
        (integrable_indicator_iff hKρ.measurableSet).mpr
          (integrableOn_const (hs := hKρ.measure_lt_top.ne))
      have hprod : Integrable
          (fun p : E × E ↦ Kdiff.indicator (fun z ↦ ‖α z‖) p.1 * Kρ.indicator (fun _ ↦ M) p.2)
          (volume.prod volume) := h1.mul_prod h2
      have hsub : Integrable
          (fun p : E × E ↦
            Kdiff.indicator (fun z ↦ ‖α z‖) (p.1 - p.2) * Kρ.indicator (fun _ ↦ M) p.2)
          (volume.prod volume) :=
        memLp_one_iff_integrable.mp
          ((memLp_one_iff_integrable.mpr hprod).comp_measurePreserving
            (measurePreserving_sub_prod volume volume))
      exact hsub.congr (Filter.Eventually.of_forall fun p ↦ mul_comm _ _)
    exact hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ hbound p.1 p.2)
  simp_rw [Function.comp_apply, hinner]
  rw [integral_integral_swap hF_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) ε
  · rw [hg y hy, Orientation.formCurrent_apply_eq_signBasis_mul o Ω b.toBasis hα_loc,
      b.addHaar_eq_volume, integral_const_mul]
    have hshift : ∫ x : E, W (α (x - y)) (ψ x) =
        ∫ z : E, ContinuousAlternatingMap.wedge (alternatingFormEquiv E j (α z))
          (translateTestFunction (mapsTo_add_neg_of_closedBall_subset hVΩ hy) ψ z) b.toBasis := by
      have h := integral_add_right_eq_self (μ := (volume : Measure E))
        (fun z ↦ W (α z) (ψ (z + y))) (-y)
      have h1 : ∫ x : E, W (α (x - y)) (ψ x) = ∫ z : E, W (α z) (ψ (z + y)) :=
        (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp [sub_eq_add_neg, add_assoc])).trans h
      refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_))
      simp [hW_apply, sub_neg_eq_add]
    simp only [hshift, Function.comp_apply]
    ring
  · have hρ0 : mollifierKernel E ε y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (tsupport_mollifierKernel_subset hε hmem)
    simp [hρ0]

/-- **Commutation of Friedrichs mollification with the distributional exterior derivative.**
If `dω = η` distributionally on `Ω` and `closedBall x ε ⊆ Ω` for every `x ∈ V`, then
`d(ρ_ε ⋆ ω) = ρ_ε ⋆ η` distributionally on `V`. -/
theorem hasDistributionalExtDerivOn_mollifyForm {n : ℕ} (hdim : Module.finrank ℝ E = n)
    {o : Orientation ℝ E (Fin n)} {V Ω : Opens E} {k : ℕ}
    {ω : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E}
    (h : HasDistributionalExtDerivOn o Ω ω η)
    (hω : LocallyIntegrable ω volume) (hη : LocallyIntegrable η volume)
    {ε : ℝ} (hε : 0 < ε) (hVΩ : ∀ x ∈ (V : Set E), closedBall x ε ⊆ (Ω : Set E)) :
    HasDistributionalExtDerivOn o V (mollifyForm ε ω) (mollifyForm ε η) := by
  classical
  refine ⟨(contDiff_mollifyForm ε hω).continuous.locallyIntegrable.locallyIntegrableOn _,
    (contDiff_mollifyForm ε hη).continuous.locallyIntegrable.locallyIntegrableOn _,
    fun m hm ↦ ?_, fun hn ↦ ?_⟩
  · dsimp only
    let o₁ : Orientation ℝ E (Fin (k + (m + 1))) :=
      Orientation.reindex ℝ E (finCongr (by omega)) o
    let o₂ : Orientation ℝ E (Fin (k + 1 + m)) :=
      Orientation.reindex ℝ E (finCongr (by omega)) o₁
    ext ζ
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul]
    let g₁ : E → ℝ := fun y ↦ if hy : y ∈ closedBall (0 : E) ε then
      o₁.formCurrent Ω (alternatingFormEquiv E k ∘ ω)
        (translateTestFunction (mapsTo_add_neg_of_closedBall_subset hVΩ hy)
          (TestFunction.extDerivCLM ζ))
      else 0
    let g₂ : E → ℝ := fun y ↦ if hy : y ∈ closedBall (0 : E) ε then
      o₂.formCurrent Ω (alternatingFormEquiv E (k + 1) ∘ η)
        (translateTestFunction (mapsTo_add_neg_of_closedBall_subset hVΩ hy) ζ)
      else 0
    rw [formCurrent_mollifyForm_eq_integral (hdim.trans (by omega)) o₁ hε hVΩ hω
        (TestFunction.extDerivCLM ζ) (g := g₁) (fun y hy ↦ dite_eq_left hy),
      formCurrent_mollifyForm_eq_integral (hdim.trans (by omega)) o₂ hε hVΩ hη ζ
        (g := g₂) (fun y hy ↦ dite_eq_left hy),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ closedBall (0 : E) ε
    · simp only [g₁, g₂, dite_eq_left hy]
      rw [translateTestFunction_extDerivCLM]
      have heq := congrArg (fun L ↦ L (translateTestFunction
        (mapsTo_add_neg_of_closedBall_subset hVΩ hy) ζ)) (h.2.2.1 m hm)
      simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] at heq
      change mollifierKernel E ε y *
        (o₁.formCurrent Ω (alternatingFormEquiv E k ∘ ω)
          (TestFunction.extDerivCLM
            (translateTestFunction (mapsTo_add_neg_of_closedBall_subset hVΩ hy) ζ))) = _
      rw [heq]
      ring
    · simp only [g₁, g₂, dite_eq_right hy, mul_zero]
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact exteriorPower_eq_zero_of_finrank_lt (by rw [hdim]; exact hn) _

/-- **Pointwise commutation `d(ρ_ε ⋆ ω) = ρ_ε ⋆ (dω)` on `V`.**
When `dω = η` distributionally on `Ω` and `closedBall x ε ⊆ Ω` for all `x ∈ V`, the classical
exterior derivative of the smooth mollification `mollifyForm ε ω` agrees with `mollifyForm ε η`
at every point of `V`. -/
theorem extDeriv_mollifyForm_eq_mollifyForm_distExtDeriv {n : ℕ}
    (hdim : Module.finrank ℝ E = n) {o : Orientation ℝ E (Fin n)} {V Ω : Opens E} {k : ℕ}
    {ω : E → ⋀[ℝ]^k E} {η : E → ⋀[ℝ]^(k + 1) E}
    (h : HasDistributionalExtDerivOn o Ω ω η)
    (hω : LocallyIntegrable ω volume) (hη : LocallyIntegrable η volume)
    {ε : ℝ} (hε : 0 < ε) (hVΩ : ∀ x ∈ (V : Set E), closedBall x ε ⊆ (Ω : Set E))
    {x : E} (hx : x ∈ (V : Set E)) :
    (alternatingFormEquiv E (k + 1)).symm
      (extDeriv (alternatingFormEquiv E k ∘ mollifyForm ε ω) x) =
      mollifyForm ε η x := by
  have hsmooth : ContDiffOn ℝ 1 (mollifyForm ε ω) V :=
    ((contDiff_mollifyForm ε hω).of_le (by simp)).contDiffOn
  have hae := (hasDistributionalExtDerivOn_of_contDiffOn hdim o V hsmooth).ae_eq hdim
    (hasDistributionalExtDerivOn_mollifyForm hdim h hω hη hε hVΩ)
  have hcont_lhs : ContinuousOn
      (fun y ↦ (alternatingFormEquiv E (k + 1)).symm
        (extDeriv (alternatingFormEquiv E k ∘ mollifyForm ε ω) y)) V :=
    (alternatingFormEquiv E (k + 1)).symm.toContinuousLinearMap.continuous.comp_continuousOn
      (TauCeti.contDiffOn_extDeriv
        ((alternatingFormEquiv E k).toContinuousLinearMap.contDiff.comp_contDiffOn hsmooth)
        V.isOpen (r := 0) (by simp)).continuousOn
  have hcont_rhs : ContinuousOn (mollifyForm ε η) V :=
    (contDiff_mollifyForm ε hη).continuous.continuousOn
  exact Measure.eqOn_open_of_ae_eq hae V.isOpen hcont_lhs hcont_rhs hx

end ExtDerivCommutation

/-! ### `L^p` Contraction, `L^p` and Compact-Uniform Convergence, and Lipschitz Derivatives -/

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `L^p` contraction for vector-valued Friedrichs mollification (`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_mollifyVec_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (mollifyVec ε f) p volume ≤ eLpNorm f p volume := by
  have hρ_meas : AEStronglyMeasurable (mollifierKernel E ε) volume :=
    (contDiff_mollifierKernel ε).continuous.aestronglyMeasurable
  have hρ_int : Integrable (mollifierKernel E ε) volume := by
    rw [mollifierKernel_eq_scaledRadialBump_normed hε]
    exact (scaledRadialBump E hε).integrable_normed
  have hρ_one : eLpNorm (mollifierKernel E ε) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hρ_meas]
    have hcongr : ∫⁻ x : E, ‖mollifierKernel E ε x‖ₑ =
        ∫⁻ x : E, ENNReal.ofReal (mollifierKernel E ε x) :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal (mollifierKernel_nonneg ε x)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hρ_int
      (Filter.Eventually.of_forall (mollifierKernel_nonneg ε)),
      integral_mollifierKernel hε.ne', ENNReal.ofReal_one]
  have hL : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (opNorm_lsmul_le)
  calc eLpNorm (mollifyVec ε f) p volume
      ≤ ‖(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ * eLpNorm (mollifierKernel E ε) 1 volume *
          eLpNorm f p volume :=
        eLpNorm_convolution_le (L := lsmul ℝ ℝ) hρ_meas hf hp
    _ ≤ 1 * 1 * eLpNorm f p volume := by
        rw [hρ_one]
        gcongr
    _ = eLpNorm f p volume := by simp

/-- `L^p` contraction for differential-form Friedrichs mollification (`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_mollifyForm_le {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {ω : E → ⋀[ℝ]^k E} (hω : AEStronglyMeasurable ω volume) :
    eLpNorm (mollifyForm ε ω) p volume ≤ eLpNorm ω p volume :=
  eLpNorm_mollifyVec_le hε hp hω

private def radialBumpFamily (E : Type*) [Zero E] (ε : ℝ) : ContDiffBump (0 : E) :=
  if hε : 0 < ε then scaledRadialBump E hε else unitRadialBump E

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tendsto_rOut_radialBumpFamily :
    Tendsto (fun ε : ℝ ↦ (radialBumpFamily E ε).rOut) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp [radialBumpFamily, hε]

private lemma radialBumpFamily_normed_eq {ε : ℝ} (hε : 0 < ε) :
    (radialBumpFamily E ε).normed volume = mollifierKernel E ε := by
  simp [radialBumpFamily, hε, mollifierKernel_eq_scaledRadialBump_normed hε]

/-- `L^p` convergence of vector-valued Friedrichs mollification as `ε → 0⁺` for `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollifyVec_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : E → F}
    (hf : MemLp f p volume) :
    Tendsto (fun ε : ℝ ↦ eLpNorm (mollifyVec ε f - f) p volume) (𝓝[>] 0) (𝓝 0) := by
  have _ : Fact (1 ≤ p) := ⟨hp1⟩
  refine (TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume) hp
    (tendsto_rOut_radialBumpFamily (E := E)) hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [radialBumpFamily_normed_eq hε, ← mollifyVec_def]

/-- `L^p` convergence of differential-form Friedrichs mollification as `ε → 0⁺` for `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_mollifyForm_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : ℕ}
    {ω : E → ⋀[ℝ]^k E} (hω : MemLp ω p volume) :
    Tendsto (fun ε : ℝ ↦ eLpNorm (mollifyForm ε ω - ω) p volume) (𝓝[>] 0) (𝓝 0) :=
  tendsto_eLpNorm_mollifyVec_sub hp1 hp hω

/-- Uniform convergence on compact subsets `K ⊆ U` of an open set `U` on which `f` is
continuous. -/
theorem tendstoUniformlyOn_mollifyVec_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : E → F} (hf : ContinuousOn f U) :
    TendstoUniformlyOn (fun ε : ℝ ↦ mollifyVec ε f) f (𝓝[>] 0) K := by
  have hlim := ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn (μ := volume)
    (tendsto_rOut_radialBumpFamily (E := E)) hK (hU.mem_nhdsSet.mpr hKU) hf
  refine hlim.congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  intro x _
  rw [radialBumpFamily_normed_eq hε, ← mollifyVec_def]

/-- Uniform convergence on compact subsets for globally continuous functions. -/
theorem tendstoUniformlyOn_mollifyVec_of_continuous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {K : Set E} (hK : IsCompact K) {f : E → F}
    (hf : Continuous f) :
    TendstoUniformlyOn (fun ε : ℝ ↦ mollifyVec ε f) f (𝓝[>] 0) K :=
  tendstoUniformlyOn_mollifyVec_of_continuousOn isOpen_univ hK (subset_univ K) hf.continuousOn

/-- Friedrichs mollification preserves the global Lipschitz constant of `f : E → F`. -/
theorem lipschitzWith_mollifyVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : ℝ≥0} {f : E → F} (hf : LipschitzWith C f) (ε : ℝ) :
    LipschitzWith C (mollifyVec ε f) := by
  by_cases hε : ε = 0
  · have h0 : mollifyVec ε f = fun _ ↦ (0 : F) := by
      ext x
      simp [mollifyVec_eq_integral, hε]
    rw [h0]
    exact (LipschitzWith.const (0 : F)).weaken bot_le
  · rw [mollifyVec_def, mollifierKernel_eq_scaledRadialBump_normed_abs hε]
    exact hf.normed_convolution (scaledRadialBump E (abs_pos.mpr hε))

/-- The Fréchet derivative of the mollification of a `C`-Lipschitz map has operator norm `≤ C`. -/
theorem norm_fderiv_mollifyVec_le_of_lipschitzWith {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {C : ℝ≥0} {f : E → F} (hf : LipschitzWith C f) (ε : ℝ) (x : E) :
    ‖fderiv ℝ (mollifyVec ε f) x‖ ≤ C :=
  norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_mollifyVec hf ε)

/-- For a Lipschitz map `f : E → F` into a finite-dimensional real normed space, the Fréchet
derivative commutes with Friedrichs mollification: `D(ρ_ε ⋆ f) = ρ_ε ⋆ (Df)`. -/
theorem fderiv_mollifyVec_of_lipschitzWith {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {C : ℝ≥0} {f : E → F} (hf : LipschitzWith C f) (ε : ℝ) (x : E) :
    fderiv ℝ (mollifyVec ε f) x = mollifyVec ε (fderiv ℝ f) x := by
  have hweak : HasWeakFDerivOn (volume : Measure E) ⊤ f (fderiv ℝ f) :=
    hf.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hf_loc : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hDf_loc : LocallyIntegrable (fderiv ℝ f) volume :=
    locallyIntegrableOn_univ.mp hweak.locallyIntegrableOn_deriv
  have hcomm := hweak.fderiv_convolution_right hf_loc hDf_loc (mollifierKernel E ε)
    (contDiff_mollifierKernel ε) (hasCompactSupport_mollifierKernel ε) x fun _ _ ↦ trivial
  rw [convolution_flip, convolution_flip] at hcomm
  exact hcomm

/-- Almost everywhere, the Fréchet derivatives `D(ρ_ε ⋆ f)(x)` of mollifications of a Lipschitz
map converge to `Df(x)` as `ε → 0⁺`. -/
theorem ae_tendsto_fderiv_mollifyVec_of_lipschitzWith {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {C : ℝ≥0} {f : E → F} (hf : LipschitzWith C f) :
    ∀ᵐ x : E ∂volume,
      Tendsto (fun ε : ℝ ↦ fderiv ℝ (mollifyVec ε f) x) (𝓝[>] 0) (𝓝 (fderiv ℝ f x)) := by
  have hweak : HasWeakFDerivOn (volume : Measure E) ⊤ f (fderiv ℝ f) :=
    hf.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hDf_loc : LocallyIntegrable (fderiv ℝ f) volume :=
    locallyIntegrableOn_univ.mp hweak.locallyIntegrableOn_deriv
  have hratio : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (radialBumpFamily E ε).rOut ≤ 2 * (radialBumpFamily E ε).rIn := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [radialBumpFamily, hε, ↓reduceDIte, scaledRadialBump_rOut, scaledRadialBump_rIn]
    linarith
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (tendsto_rOut_radialBumpFamily (E := E)) hratio hDf_loc] with x hx
  refine hx.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [fderiv_mollifyVec_of_lipschitzWith hf ε x, mollifyVec_def, radialBumpFamily_normed_eq hε]

end Approximation

/-! ### Weakly Singular Radial Kernels on Balls -/

section RadialKernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of the Riesz kernel `‖x‖ ^ (1 - n)` on every ball `ball 0 r`. -/
theorem integrableOn_ball_norm_rpow_one_sub_finrank (r : ℝ) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ))) (ball 0 r) volume :=
  TauCeti.integrableOn_norm_rpow_ball (by linarith)

/-- Exact integral of `‖x‖ ^ (1 - n)` over `ball 0 r` (`r ≥ 0`):
`∫_{B(0, r)} ‖x‖ ^ (1 - n) = r · (2 π^(n/2) / Γ(n/2))`. -/
theorem integral_ball_norm_rpow_one_sub_finrank [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in ball (0 : E) r, ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ)) =
      r * (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  set n : ℕ := Module.finrank ℝ E with hn_def
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_pos
  have hvol : (volume : Measure E).real (ball (0 : E) 1) =
      Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
    rw [Measure.real, InnerProductSpace.volume_ball (0 : E) 1, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
        (Real.Gamma_pos_of_pos (by linarith)).le)]
  have hsqrt : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hgamma : Real.Gamma ((n : ℝ) / 2 + 1) = (n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one hhalf_pos.ne'
  have hbase := TauCeti.integral_norm_rpow_ball (mu := (volume : Measure E))
    (s := 1 - (n : ℝ)) (by linarith) hr
  rw [← hn_def, add_sub_cancel, Real.rpow_one, div_one, hvol, hsqrt, hgamma] at hbase
  rw [hbase]
  have hG : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hhalf_pos).ne'
  field_simp [hn_pos.ne', hG]

/-- Subcritical integrability of `‖x‖ ^ (-q * (n - 1))` on `ball 0 r` whenever
`q * (n - 1) < n`. -/
theorem integrableOn_ball_norm_rpow_neg_mul {q : ℝ}
    (hq : q * ((Module.finrank ℝ E : ℝ) - 1) < (Module.finrank ℝ E : ℝ)) (r : ℝ) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ (-q * ((Module.finrank ℝ E : ℝ) - 1))) (ball 0 r) volume :=
  TauCeti.integrableOn_norm_rpow_ball (by linarith)

/-- For any subcritical exponent `s > -dim E`, the ball integral `∫_{B(0, r)} ‖x‖ ^ s` vanishes
as `r → 0⁺`. -/
theorem tendsto_setIntegral_ball_norm_rpow_zero {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) :
    Tendsto (fun r : ℝ ↦ ∫ x in ball (0 : E) r, ‖x‖ ^ s) (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < (Module.finrank ℝ E : ℝ) + s := by linarith
  have hpow : Tendsto (fun r : ℝ ↦ r ^ ((Module.finrank ℝ E : ℝ) + s)) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const hpos.le).tendsto 0
    rw [Real.zero_rpow hpos.ne'] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun r : ℝ ↦ (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
        (r ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hpow.div_const ((Module.finrank ℝ E : ℝ) + s)).const_mul
      ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (TauCeti.integral_norm_rpow_ball hs hr.le).symm

/-- For `q * (n - 1) < n`, the ball integral `∫_{B(0, r)} ‖x‖ ^ (-q * (n - 1))` vanishes as
`r → 0⁺`. -/
theorem tendsto_setIntegral_ball_norm_rpow_neg_mul_zero {q : ℝ}
    (hq : q * ((Module.finrank ℝ E : ℝ) - 1) < (Module.finrank ℝ E : ℝ)) :
    Tendsto (fun r : ℝ ↦ ∫ x in ball (0 : E) r, ‖x‖ ^ (-q * ((Module.finrank ℝ E : ℝ) - 1)))
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_setIntegral_ball_norm_rpow_zero (by linarith)

end RadialKernels

end FormSobolev
