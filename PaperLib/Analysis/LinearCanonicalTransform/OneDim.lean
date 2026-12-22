/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# One-Dimensional Linear Canonical Transform

This module develops the one-dimensional linear canonical transform (LCT) parameterized by
canonical matrices `A : SL(2, ℝ)` on Schwartz space `𝓢(ℝ, ℂ)` and its unitary extension to
`Lp ℂ 2 (volume : Measure ℝ)`, together with the unitary angular Fourier transform bridge on
finite-dimensional real inner product spaces.

## Main declarations

* `MeasureTheory.angularFourierCLM`, `MeasureTheory.angularFourierCLE`,
  `MeasureTheory.angularFourierLIE`, `MeasureTheory.angularFourierLIE_eq_bochnerPlancherelEquiv`:
  unitary angular Fourier transform `f ↦ (2π)^{-n/2} ∫ f(x) exp(-i ⟪x, ω⟫) dx` on `𝓢(E, ℂ)` and
  `Lp ℂ 2 (volume : Measure E)`, bridged directly to `Lp.bochnerPlancherelEquiv E ℂ`.
* `MeasureTheory.lctNormConst`, `MeasureTheory.norm_lctNormConst`,
  `MeasureTheory.lctPhaseFactor`: principal normalization `(i 2π b)^{-1/2}`, its modulus
  `(2π |b|)^{-1/2}`, and unit-modulus phase `|b|^{1/2} / (i b)^{1/2}`.
* `MeasureTheory.chirpMulCLM`, `MeasureTheory.chirpMulCLE`,
  `MeasureTheory.chirpMulLIE`: quadratic chirp multiplication
  `f(x) ↦ exp(i r x² / 2) f(x)`.
* `MeasureTheory.scaleCLE`, `MeasureTheory.scaleLIE`,
  `MeasureTheory.scaleLIE_eq_dilateLinearIsometryEquiv`: `L²`-normalized dilation
  `f(u) ↦ |b|^{-1/2} f(u / b)` for `b ≠ 0`, bridged directly to
  `Lp.dilateLinearIsometryEquiv ℝ ℂ b⁻¹`.
* `MeasureTheory.lctKernel1D`, `MeasureTheory.lct1DSchwartzEquiv`,
  `MeasureTheory.lct1DSchwartz`, `MeasureTheory.lct1DLIE`,
  `MeasureTheory.lct1DLIE_unique`: 1D LCT kernel, Schwartz-space operator, and unique
  unitary `L²(ℝ)` linear isometry equivalence.
* `MeasureTheory.lct1DSchwartz_apply_of_ne_zero`,
  `MeasureTheory.lct1DSchwartz_apply_of_eq_zero`,
  `MeasureTheory.lct1DSchwartz_dirac_of_eq_zero`: integral and Dirac representations.
* `MeasureTheory.lct1DSchwartz_inv_comp_of_ne_zero`,
  `MeasureTheory.lct1DSchwartzEquiv_symm_apply_of_ne_zero`,
  `MeasureTheory.lct1DLIE_symm_eq_inv_of_ne_zero`,
  `MeasureTheory.lct1DSchwartz_inv_comp_of_pos`,
  `MeasureTheory.lct1DSchwartzEquiv_symm_apply_of_pos`,
  `MeasureTheory.lct1DLIE_symm_eq_inv_of_pos`,
  `MeasureTheory.lct1DSchwartz_inv_comp_of_neg`,
  `MeasureTheory.lct1DSchwartzEquiv_symm_apply_of_neg`,
  `MeasureTheory.lct1DLIE_inv_comp_of_neg`,
  `MeasureTheory.lct1DLIE_symm_apply_of_neg`,
  `MeasureTheory.lct1DSchwartz_neg_one_comp`: inversion and metaplectic sign.
* `MeasureTheory.continuousAt_lct1DLIE`,
  `MeasureTheory.continuousOn_lct1DLIE`,
  `MeasureTheory.tendsto_eLpNorm_lct1DSchwartz`: strong `L²` parameter continuity on
  `{A : SL(2, ℝ) | A 0 1 ≠ 0}`.
* `MeasureTheory.lct1DSchwartz_one`, `MeasureTheory.lct1DSchwartz_fourier`,
  `MeasureTheory.lct1DSchwartz_chirp`,
  `MeasureTheory.lct1DSchwartz_scale_of_pos`: classical special cases.

## References

* S. K. Panchal, Pravinkumar V. Dole, *Linear Canonical Transform On Boehmian Space*,
  arXiv:1710.04864 (2017) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups NNReal Real Topology

namespace MeasureTheory

/-! ### Private helpers -/

private def smulRealCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) : E ≃L[ℝ] E :=
  { LinearEquiv.smulOfNeZero ℝ E c hc with
    continuous_toFun := continuous_const_smul c, continuous_invFun := continuous_const_smul c⁻¹ }

private lemma smulRealCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (x : E) : smulRealCLE c hc x = c • x := rfl

private def smulComplexCLE {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [ContinuousSMul ℂ M] (c : ℂ) (hc : c ≠ 0) : M ≃L[ℂ] M :=
  { LinearEquiv.smulOfNeZero ℂ M c hc with
    continuous_toFun := continuous_const_smul c, continuous_invFun := continuous_const_smul c⁻¹ }

private lemma smulComplexCLE_apply {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [ContinuousSMul ℂ M] (c : ℂ) (hc : c ≠ 0) (x : M) : smulComplexCLE c hc x = c • x := rfl

private lemma enorm_eq_one_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : ‖z‖ₑ = 1 := by
  rw [eNorm_eq_nnNorm]
  have hn : ‖z‖₊ = (1 : ℝ≥0) := by ext; simpa [coe_nnNorm] using h
  rw [hn, ENNReal.coe_one]

private lemma lp2_eq_of_schwartz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T₁ T₂ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ φ : 𝓢(E, ℂ), T₁ (φ.toLp 2) = T₂ (φ.toLp 2))
    (f : Lp ℂ 2 (volume : Measure E)) : T₁ f = T₂ f :=
  (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) heq

private lemma tendsto_isometry_apply {α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    {T : α → E → E} {T₀ : E → E} {g : α → E} {g₀ : E}
    (hiso : ∀ᶠ a in l, ∀ x y, ‖T a x - T a y‖ = ‖x - y‖)
    (hg : Tendsto g l (𝓝 g₀)) (hT : Tendsto (fun a ↦ T a g₀) l (𝓝 (T₀ g₀))) :
    Tendsto (fun a ↦ T a (g a)) l (𝓝 (T₀ g₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hg hT ⊢
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hg.add hT)
  filter_upwards [hiso] with a ha
  calc ‖T a (g a) - T₀ g₀‖
      = ‖(T a (g a) - T a g₀) + (T a g₀ - T₀ g₀)‖ := by abel_nf
    _ ≤ ‖T a (g a) - T a g₀‖ + ‖T a g₀ - T₀ g₀‖ := norm_add_le _ _
    _ = ‖g a - g₀‖ + ‖T a g₀ - T₀ g₀‖ := by rw [ha]

private lemma sl2_det_eq_one (A : SL(2, ℝ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  rw [← Matrix.det_fin_two, Matrix.SpecialLinearGroup.det_coe]

private lemma sl2_diag_mul_eq_one {A : SL(2, ℝ)} (hb : A 0 1 = 0) : A 0 0 * A 1 1 = 1 := by
  simpa [hb] using sl2_det_eq_one A

private lemma sl2_entry_one_one_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0) : A 1 1 ≠ 0 :=
  right_ne_zero_of_mul_eq_one (sl2_diag_mul_eq_one hb)

private lemma sl2_inv_entry_zero_zero (A : SL(2, ℝ)) : (A⁻¹) 0 0 = A 1 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_entry_zero_one (A : SL(2, ℝ)) : (A⁻¹) 0 1 = -A 0 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_entry_one_zero (A : SL(2, ℝ)) : (A⁻¹) 1 0 = -A 1 0 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_entry_one_one (A : SL(2, ℝ)) : (A⁻¹) 1 1 = A 0 0 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

/-! ### Unitary angular Fourier transform -/

section AngularFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unitary angular Fourier transform `f ↦ (2π)^{-n/2} (𝓕 f)((2π)⁻¹ • ·)` on `𝓢(E, ℂ)`. -/
def angularFourierCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (((Real.sqrt (2 * π)) ^ Module.finrank ℝ E : ℂ)⁻¹) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (smulRealCLE (E := E) (2 * π)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))) ∘L
      (SchwartzMap.fourierTransformCLM ℂ))

theorem angularFourierCLM_apply_eq_fourier (f : 𝓢(E, ℂ)) (ω : E) :
    angularFourierCLM f ω =
      (((Real.sqrt (2 * π)) ^ Module.finrank ℝ E : ℂ)⁻¹) * (𝓕 f) ((2 * π)⁻¹ • ω) := by
  rfl

/-- Pointwise integral formula for the unitary angular Fourier transform on `𝓢(E, ℂ)`. -/
theorem angularFourierCLM_apply (f : 𝓢(E, ℂ)) (ω : E) :
    angularFourierCLM f ω =
      (((Real.sqrt (2 * π)) ^ Module.finrank ℝ E : ℂ)⁻¹) *
        ∫ x : E, f x * Complex.exp (-(((⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
  rw [angularFourierCLM_apply_eq_fourier, SchwartzMap.fourier_coe, Real.fourier_eq]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change 𝐞 (-⟪x, (2 * π)⁻¹ • ω⟫_ℝ) • f x = f x * Complex.exp (-(((⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I))
  rw [Circle.smul_def, smul_eq_mul, mul_comm, Real.fourierChar_apply, inner_smul_right]
  congr 2
  push_cast
  have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [hpi]

private lemma angularFourierCLM_eq_bochnerFourier (f : 𝓢(E, ℂ)) (ω : E) :
    angularFourierCLM f ω = bochnerFourier (f : E → ℂ) ω := by
  rw [angularFourierCLM_apply, bochnerFourier_def, Complex.real_smul]
  congr 1
  · have hpos : (0 : ℝ) < 2 * π := Real.two_pi_pos
    have hreal : (Real.sqrt (2 * π) ^ Module.finrank ℝ E)⁻¹ =
        (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
        ← Real.rpow_neg hpos.le]
      congr 1; ring
    have hcast : (((Real.sqrt (2 * π)) ^ Module.finrank ℝ E : ℂ)⁻¹) =
        (((Real.sqrt (2 * π) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hreal]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm, ← neg_mul]

private def angularFourierInvCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv) ∘L
    (angularFourierCLM (E := E))

private lemma angularFourierCLM_neg_comp_apply (f : 𝓢(E, ℂ)) :
    angularFourierCLM (angularFourierInvCLM f) = f := by
  ext x
  rw [angularFourierCLM_eq_bochnerFourier]
  have hcoe : (⇑(angularFourierInvCLM f) : E → ℂ) = fun ξ ↦ bochnerFourier (f : E → ℂ) (-ξ) := by
    funext ξ; exact angularFourierCLM_eq_bochnerFourier f (-ξ)
  rw [hcoe]
  exact Lp.bochnerFourier_bochnerFourier_neg_schwartz f x

private lemma angularFourierCLM_comp_neg_apply (f : 𝓢(E, ℂ)) :
    angularFourierInvCLM (angularFourierCLM f) = f := by
  ext x
  have hneg : angularFourierCLM (angularFourierInvCLM f) x =
      angularFourierInvCLM (angularFourierCLM f) x := by
    change angularFourierCLM (angularFourierInvCLM f) x =
      angularFourierCLM (angularFourierCLM f) (-x)
    rw [angularFourierCLM_apply, angularFourierCLM_apply]
    congr 1
    rw [← integral_neg_eq_self (μ := (volume : Measure E))
      (fun y ↦ angularFourierCLM f y * Complex.exp (-(((⟪y, -x⟫_ℝ : ℝ) : ℂ) * Complex.I)))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change (angularFourierCLM f) (-y) * Complex.exp (-(((⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
      (angularFourierCLM f) (-y) * Complex.exp (-(((⟪-y, -x⟫_ℝ : ℝ) : ℂ) * Complex.I))
    rw [inner_neg_left, inner_neg_right, neg_neg]
  exact hneg.symm.trans (DFunLike.congr_fun (angularFourierCLM_neg_comp_apply f) x)

/-- The unitary angular Fourier transform as a continuous linear equivalence on `𝓢(E, ℂ)`, with
inverse `(angularFourierCLE.symm f) x = angularFourierCLE f (-x)`. -/
def angularFourierCLE : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (angularFourierCLM (E := E))
    (angularFourierInvCLM (E := E))
    (ContinuousLinearMap.ext angularFourierCLM_neg_comp_apply)
    (ContinuousLinearMap.ext angularFourierCLM_comp_neg_apply)

@[simp]
theorem angularFourierCLE_toContinuousLinearMap :
    ((angularFourierCLE (E := E) : 𝓢(E, ℂ) ≃L[ℂ] 𝓢(E, ℂ)) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) =
      angularFourierCLM := by
  rfl

theorem angularFourierCLE_apply (f : 𝓢(E, ℂ)) (ω : E) :
    angularFourierCLE f ω =
      (((Real.sqrt (2 * π)) ^ Module.finrank ℝ E : ℂ)⁻¹) *
        ∫ x : E, f x * Complex.exp (-(((⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
  angularFourierCLM_apply f ω

@[simp, grind =]
theorem angularFourierCLE_symm_apply (f : 𝓢(E, ℂ)) (x : E) :
    angularFourierCLE.symm f x = angularFourierCLE f (-x) := by
  rfl

/-- Pointwise integral formula for the inverse unitary angular Fourier transform on `𝓢(E, ℂ)`. -/
theorem angularFourierCLE_symm_eq_integral (f : 𝓢(E, ℂ)) (x : E) :
    angularFourierCLE.symm f x =
      (((Real.sqrt (2 * π)) ^ Module.finrank ℝ E : ℂ)⁻¹) *
        ∫ ω : E, f ω * Complex.exp (((⟪x, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
  rw [angularFourierCLE_symm_apply, angularFourierCLE_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [inner_neg_right, real_inner_comm]
  simp

/-- Plancherel isometry of the unitary angular Fourier transform on `𝓢(E, ℂ)` in `eLpNorm`. -/
theorem eLpNorm_angularFourierCLE_two (f : 𝓢(E, ℂ)) :
    eLpNorm (angularFourierCLE f) 2 volume = eLpNorm f 2 volume := by
  have hcoe : (⇑(angularFourierCLE f) : E → ℂ) = bochnerFourier (f : E → ℂ) :=
    funext (angularFourierCLM_eq_bochnerFourier f)
  rw [hcoe]
  exact f.integrable.eLpNorm_bochnerFourier_two_eq (f.memLp 2 (by simp) volume)

theorem norm_angularFourierCLE_toLp (f : 𝓢(E, ℂ)) :
    ‖(angularFourierCLE f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, eLpNorm_angularFourierCLE_two]

/-- The unitary angular Fourier transform extended to `Lp ℂ 2 (volume : Measure E)` as a linear
isometry equivalence. -/
def angularFourierLIE : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (angularFourierCLE (E := E)).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 volume)
    (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 volume)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    norm_angularFourierCLE_toLp

@[simp]
theorem angularFourierLIE_toLp (f : 𝓢(E, ℂ)) :
    angularFourierLIE (f.toLp 2) = (angularFourierCLE f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

@[simp]
theorem angularFourierLIE_symm_toLp (f : 𝓢(E, ℂ)) :
    angularFourierLIE.symm (f.toLp 2) = (angularFourierCLE.symm f).toLp 2 :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ f

theorem norm_angularFourierLIE (f : Lp ℂ 2 (volume : Measure E)) :
    ‖angularFourierLIE f‖ = ‖f‖ :=
  angularFourierLIE.norm_map f

theorem inner_angularFourierLIE (f g : Lp ℂ 2 (volume : Measure E)) :
    ⟪angularFourierLIE f, angularFourierLIE g⟫_ℂ = ⟪f, g⟫_ℂ :=
  angularFourierLIE.inner_map_map f g

/-- The `L²` unitary angular Fourier transform `angularFourierLIE` coincides with the
Bochner–Plancherel equivalence `Lp.bochnerPlancherelEquiv E ℂ`. -/
theorem angularFourierLIE_eq_bochnerPlancherelEquiv :
    angularFourierLIE (E := E) = Lp.bochnerPlancherelEquiv E ℂ :=
  LinearIsometryEquiv.ext <| lp2_eq_of_schwartz
    angularFourierLIE.continuous (Lp.bochnerPlancherelEquiv E ℂ).continuous fun φ ↦ by
    rw [angularFourierLIE_toLp]
    have htoLp : φ.toLp 2 (μ := volume) = (φ.memLp 2 (by simp) volume).toLp (φ : E → ℂ) :=
      Lp.ext_iff.mpr ((φ.coeFn_toLp (by simp) volume).trans
        (φ.memLp 2 (by simp) volume).coeFn_toLp.symm)
    rw [htoLp]
    apply Lp.ext
    filter_upwards [(angularFourierCLE φ).coeFn_toLp (p := 2) (by simp) volume,
      φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 (by simp) volume)] with ω h1 h2
    rw [h1, h2]
    exact angularFourierCLM_eq_bochnerFourier φ ω

end AngularFourier

/-! ### Principal-branch LCT normalization and phase factor -/

section PhaseFactor

/-- Principal-branch normalization constant `(i 2π b)^{-1/2}` for the 1D LCT kernel. -/
def lctNormConst (b : ℝ) : ℂ :=
  (((2 * π * b : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))

theorem lctNormConst_def (b : ℝ) :
    lctNormConst b = (((2 * π * b : ℝ) : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
  rfl

/-- Principal-branch unit-modulus phase factor `|b|^{1/2} / (i b)^{1/2}`. -/
def lctPhaseFactor (b : ℝ) : ℂ :=
  ((|b| ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((b : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ)

theorem lctPhaseFactor_def (b : ℝ) :
    lctPhaseFactor b =
      ((|b| ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((b : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ) := by
  rfl

private lemma cpow_ofReal_mul_half {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hz),
    Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hz]
  congr 1
  rw [Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma cpow_I_half :
    Complex.I ^ (1 / 2 : ℂ) = Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log, Complex.norm_I, Real.log_one,
    Complex.ofReal_zero, zero_add, Complex.arg_I]
  congr 1; push_cast; ring

private lemma cpow_neg_I_half :
    (-Complex.I) ^ (1 / 2 : ℂ) = Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log, norm_neg,
    Complex.norm_I, Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_neg_I]
  congr 1; push_cast; ring

private lemma cpow_neg_one_half : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log, norm_neg, norm_one, Real.log_one,
    Complex.ofReal_zero, zero_add, Complex.arg_neg_one]
  have h : (π : ℂ) * Complex.I * (1 / 2 : ℂ) = (π / 2 : ℂ) * Complex.I := by ring
  rw [h, Complex.exp_pi_div_two_mul_I]

private lemma cpow_real_half_eq_of_pos {d : ℝ} (hd : 0 < d) :
    ((d : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((d ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  simpa using cpow_ofReal_mul_half hd one_ne_zero

private lemma cpow_real_half_eq_of_neg {d : ℝ} (hd : d < 0) :
    ((d : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((-d) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I := by
  have hrew : ((d : ℝ) : ℂ) = ((-d : ℝ) : ℂ) * (-1 : ℂ) := by push_cast; ring
  rw [hrew, cpow_ofReal_mul_half (neg_pos.mpr hd) (by norm_num), cpow_neg_one_half]

/-- For `b > 0`, the principal-branch phase factor is `exp(-i π / 4)`. -/
theorem lctPhaseFactor_of_pos {b : ℝ} (hb : 0 < b) :
    lctPhaseFactor b = Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) := by
  have hne : ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hb _).ne'
  rw [lctPhaseFactor_def, abs_of_pos hb, cpow_ofReal_mul_half hb Complex.I_ne_zero, cpow_I_half,
    div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, Complex.exp_neg]

/-- For `b < 0`, the principal-branch phase factor is `exp(i π / 4)`. -/
theorem lctPhaseFactor_of_neg {b : ℝ} (hb : b < 0) :
    lctPhaseFactor b = Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) := by
  have hpos : 0 < -b := neg_pos.mpr hb
  have hne : (((-b) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos _).ne'
  have hrew : ((b : ℝ) : ℂ) * Complex.I = ((-b : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
  rw [lctPhaseFactor_def, abs_of_neg hb, hrew,
    cpow_ofReal_mul_half hpos (neg_ne_zero.mpr Complex.I_ne_zero), cpow_neg_I_half,
    div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← Complex.exp_neg, neg_neg]

/-- Exact principal-branch phase identity: for `b ≠ 0`,
`lctPhaseFactor b = exp(-i π sign(b) / 4)`. -/
theorem lctPhaseFactor_eq_exp_sign {b : ℝ} (hb : b ≠ 0) :
    lctPhaseFactor b = Complex.exp (-(((π * Real.sign b / 4 : ℝ) : ℂ) * Complex.I)) := by
  rcases hb.lt_or_gt with hlt | hgt
  · rw [lctPhaseFactor_of_neg hlt, Real.sign_of_neg hlt]; congr 1; push_cast; ring
  · rw [lctPhaseFactor_of_pos hgt, Real.sign_of_pos hgt]; congr 1; push_cast; ring

@[simp]
theorem norm_lctPhaseFactor {b : ℝ} (hb : b ≠ 0) : ‖lctPhaseFactor b‖ = 1 := by
  rw [lctPhaseFactor_eq_exp_sign hb]
  have h : -(((π * Real.sign b / 4 : ℝ) : ℂ) * Complex.I) =
      ((-(π * Real.sign b / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem lctPhaseFactor_ne_zero {b : ℝ} (hb : b ≠ 0) : lctPhaseFactor b ≠ 0 := by
  rw [lctPhaseFactor_eq_exp_sign hb]; exact Complex.exp_ne_zero _

theorem lctPhaseFactor_neg {b : ℝ} (hb : b ≠ 0) :
    lctPhaseFactor (-b) = (lctPhaseFactor b)⁻¹ := by
  rw [lctPhaseFactor_eq_exp_sign (neg_ne_zero.mpr hb), lctPhaseFactor_eq_exp_sign hb,
    Real.sign_neg, ← Complex.exp_neg]
  congr 1; push_cast; ring

theorem lctPhaseFactor_mul_neg {b : ℝ} (hb : b ≠ 0) :
    lctPhaseFactor (-b) * lctPhaseFactor b = 1 := by
  rw [lctPhaseFactor_neg hb, inv_mul_cancel₀ (lctPhaseFactor_ne_zero hb)]

/-- Normalization identity `√(2π) * (i 2π b)^{-1/2} = lctPhaseFactor b * |b|^{-1/2}` for `b ≠ 0`. -/
theorem sqrt_two_pi_mul_lctNormConst {b : ℝ} (hb : b ≠ 0) :
    ((Real.sqrt (2 * π) : ℝ) : ℂ) * lctNormConst b =
      lctPhaseFactor b * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hbI : ((b : ℝ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hb) Complex.I_ne_zero
  have hprod : (((2 * π * b : ℝ) : ℂ) * Complex.I) =
      ((2 * π : ℝ) : ℂ) * (((b : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hsqrt_ne : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hnorm : ((Real.sqrt (2 * π) : ℝ) : ℂ) * lctNormConst b =
      ((((b : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [lctNormConst_def, Complex.cpow_neg, hprod, cpow_ofReal_mul_half Real.two_pi_pos hbI,
      ← Real.sqrt_eq_rpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hpow : ((|b| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (abs_pos.mpr hb), add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  rw [hnorm, lctPhaseFactor_def, div_eq_mul_inv]
  calc ((((b : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ))⁻¹
      = 1 * ((((b : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ))⁻¹ := (one_mul _).symm
    _ = (((|b| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          ((((b : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ))⁻¹ := by rw [hpow]
    _ = ((|b| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((((b : ℝ) : ℂ) * Complex.I) ^ (1 / 2 : ℂ))⁻¹ *
          ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by ring

/-- Explicit decomposition of `lctNormConst b` for `b ≠ 0`. -/
theorem lctNormConst_eq {b : ℝ} (hb : b ≠ 0) :
    lctNormConst b =
      lctPhaseFactor b * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ := by
  have hsqrt_ne : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  calc lctNormConst b
      = ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * (((Real.sqrt (2 * π) : ℝ) : ℂ) * lctNormConst b) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    _ = _ := by rw [sqrt_two_pi_mul_lctNormConst hb, mul_comm]

/-- Modulus of the 1D LCT normalization constant: `‖lctNormConst b‖ = (√(2π |b|))⁻¹` for `b ≠ 0`. -/
theorem norm_lctNormConst {b : ℝ} (hb : b ≠ 0) :
    ‖lctNormConst b‖ = (Real.sqrt (2 * π * |b|))⁻¹ := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  rw [lctNormConst_eq hb, norm_mul, norm_mul, norm_lctPhaseFactor hb, one_mul, norm_inv,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hb_pos _), abs_of_pos (Real.sqrt_pos.mpr Real.two_pi_pos),
    Real.rpow_neg hb_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.two_pi_pos.le, mul_inv,
    mul_comm]

theorem lctPhaseFactor_eventuallyEq {b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ b' in 𝓝 b, lctPhaseFactor b' = lctPhaseFactor b := by
  rcases hb.lt_or_gt with hlt | hgt
  · filter_upwards [gt_mem_nhds hlt] with b' hb'
    rw [lctPhaseFactor_of_neg hb', lctPhaseFactor_of_neg hlt]
  · filter_upwards [lt_mem_nhds hgt] with b' hb'
    rw [lctPhaseFactor_of_pos hb', lctPhaseFactor_of_pos hgt]

private lemma degPhase_norm {d : ℝ} (hd : d ≠ 0) :
    ‖(((d : ℝ) : ℂ) ^ (1 / 2 : ℂ)) / ((|d| ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ = 1 := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_div, hhalf, Complex.norm_cpow_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hd) _),
    div_self (Real.rpow_pos_of_pos (abs_pos.mpr hd) _).ne']

private lemma degPhase_ne_zero {d : ℝ} (hd : d ≠ 0) :
    (((d : ℝ) : ℂ) ^ (1 / 2 : ℂ)) / ((|d| ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
  intro h; have h1 := degPhase_norm hd; rw [h, norm_zero] at h1; exact zero_ne_one h1

end PhaseFactor

/-! ### Quadratic chirp multiplication on `𝓢(ℝ, ℂ)` and `Lp ℂ 2 volume` -/

section Chirp

private theorem hasTemperateGrowth_quadChirp (r : ℝ) :
    (fun x : ℝ ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth := by
  have hq : (fun x : ℝ ↦ r * x ^ 2 / 2).HasTemperateGrowth := by
    have hx : (fun x : ℝ ↦ x).HasTemperateGrowth := Function.HasTemperateGrowth.id
    have heq : (fun x : ℝ ↦ (r / 2) * (x * x)) = fun x : ℝ ↦ r * x ^ 2 / 2 := by
      funext x; ring
    rw [← heq]
    exact (Function.HasTemperateGrowth.const (r / 2)).mul (hx.mul hx)
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hq

/-- Multiplication by the quadratic chirp `x ↦ exp(i r x² / 2)` as a continuous linear map on
`𝓢(ℝ, ℂ)`. -/
def chirpMulCLM (r : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I))

theorem chirpMulCLM_def (r : ℝ) :
    chirpMulCLM r =
      SchwartzMap.smulLeftCLM ℂ
        (fun x : ℝ ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) := by rfl

@[simp, grind =]
theorem chirpMulCLM_apply (r : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    chirpMulCLM r f x = Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x := by
  rw [chirpMulCLM_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadChirp r),
    smul_eq_mul]

/-- Multiplication by the quadratic chirp `x ↦ exp(i r x² / 2)` as a continuous linear equivalence
on `𝓢(ℝ, ℂ)`, with inverse `chirpMulCLE (-r)`. -/
def chirpMulCLE (r : ℝ) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (chirpMulCLM r) (chirpMulCLM (-r))
    (ContinuousLinearMap.ext fun f ↦ by
      ext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, chirpMulCLM_apply,
        ← mul_assoc, ← Complex.exp_add]
      rw [show (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) +
          (((-r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring,
        Complex.exp_zero, one_mul])
    (ContinuousLinearMap.ext fun f ↦ by
      ext x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, chirpMulCLM_apply,
        ← mul_assoc, ← Complex.exp_add]
      rw [show (((-r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) +
          (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring,
        Complex.exp_zero, one_mul])

@[simp, grind =]
theorem chirpMulCLE_apply (r : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    chirpMulCLE r f x = Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x :=
  chirpMulCLM_apply r f x

@[simp]
theorem chirpMulCLE_symm (r : ℝ) : (chirpMulCLE r).symm = chirpMulCLE (-r) := by
  ext f x; simp [chirpMulCLE]

@[simp]
theorem chirpMulCLE_zero_apply (f : 𝓢(ℝ, ℂ)) : chirpMulCLE 0 f = f := by ext x; simp

theorem chirpMulCLE_comp (r s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    chirpMulCLE r (chirpMulCLE s f) = chirpMulCLE (r + s) f := by
  ext x; simp only [chirpMulCLE_apply, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem eLpNorm_chirpMulCLE (r : ℝ) (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) :
    eLpNorm (chirpMulCLE r f) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (chirpMulCLE r f).continuous.aestronglyMeasurable
    f.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [chirpMulCLE_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

theorem norm_chirpMulCLE_toLp (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖(chirpMulCLE r f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, eLpNorm_chirpMulCLE]

/-- Quadratic chirp multiplication extended to `Lp ℂ 2 (volume : Measure ℝ)` as a linear isometry
equivalence. -/
def chirpMulLIE (r : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (chirpMulCLE r).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (norm_chirpMulCLE_toLp r)

@[simp]
theorem chirpMulLIE_toLp (r : ℝ) (f : 𝓢(ℝ, ℂ)) :
    chirpMulLIE r (f.toLp 2) = (chirpMulCLE r f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

@[simp]
theorem chirpMulLIE_symm (r : ℝ) : (chirpMulLIE r).symm = chirpMulLIE (-r) :=
  LinearIsometryEquiv.ext fun f ↦ (chirpMulLIE r).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact lp2_eq_of_schwartz continuous_id
      ((chirpMulLIE r).continuous.comp (chirpMulLIE (-r)).continuous)
      (fun φ ↦ by
        change φ.toLp 2 = chirpMulLIE r (chirpMulLIE (-r) (φ.toLp 2))
        rw [chirpMulLIE_toLp, chirpMulLIE_toLp, chirpMulCLE_comp, add_neg_cancel,
          chirpMulCLE_zero_apply]) f

/-- Almost-everywhere formula for quadratic chirp multiplication on `Lp ℂ 2 (volume : Measure ℝ)`.
-/
theorem coeFn_chirpMulLIE (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(chirpMulLIE r f) =ᵐ[volume]
      fun x ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) :=
    by fun_prop
  have hmem : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      MemLp (fun x ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * g x) 2 volume :=
    fun g ↦ (Lp.memLp g).mono (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (.of_forall fun x ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  let T : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun g ↦ (hmem g).toLp (fun x ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * g x)
  have hT_cont : Continuous T := (Isometry.of_dist_eq fun g₁ g₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (T g₁) (T g₂), (hmem g₁).coeFn_toLp, (hmem g₂).coeFn_toLp,
      Lp.coeFn_sub g₁ g₂] with x hsub h1 h2 hg
    rw [hsub, Pi.sub_apply, h1, h2, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      hg, Pi.sub_apply]).continuous
  have heq : chirpMulLIE r f = T f :=
    lp2_eq_of_schwartz (chirpMulLIE r).continuous hT_cont (fun φ ↦ by
      rw [chirpMulLIE_toLp]
      apply Lp.ext
      filter_upwards [(chirpMulCLE r φ).coeFn_toLp (p := 2) (by simp) volume,
        (hmem (φ.toLp 2)).coeFn_toLp, φ.coeFn_toLp (p := 2) (by simp) volume] with x h1 h2 h3
      rw [h1, h2, h3, chirpMulCLE_apply]) f
  rw [heq]
  exact (hmem f).coeFn_toLp

/-- Strong `L²` continuity of the quadratic chirp group `r ↦ chirpMulLIE r f`. -/
theorem continuous_chirpMulLIE (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun r : ℝ ↦ chirpMulLIE r f) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  have hlim : Tendsto (fun r ↦ eLpNorm
      ((fun x ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x) -
       (fun x ↦ Complex.exp (((r₀ * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x)) 2 volume)
      (𝓝 r₀) (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 : NNReal)) ENNReal.ofNat_ne_top
      (.of_forall fun r ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Lp.aestronglyMeasurable f))
      (Lp.memLp f)
      (.of_forall fun r ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ (by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x).continuousAt.tendsto)
    rw [← sub_mul, eNorm_mul]
    calc ‖Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((r₀ * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I)‖ₑ * ‖f x‖ₑ
        ≤ (‖Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I)‖ₑ +
            ‖Complex.exp (((r₀ * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I)‖ₑ) * ‖f x‖ₑ := by
          gcongr; exact eNorm_sub_le
      _ = ((2 : NNReal) : ℝ≥0∞) * ‖f x‖ₑ := by
          rw [enorm_eq_one_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I _),
            enorm_eq_one_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I _), one_add_one_eq_two]
          rfl
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : (fun r ↦ ‖chirpMulLIE r f - chirpMulLIE r₀ f‖) =
      ENNReal.toReal ∘ fun r ↦ eLpNorm
        ((fun x ↦ Complex.exp (((r * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x) -
         (fun x ↦ Complex.exp (((r₀ * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x)) 2 volume := by
    funext r
    rw [Function.comp_apply, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (chirpMulLIE r f) (chirpMulLIE r₀ f),
      coeFn_chirpMulLIE r f, coeFn_chirpMulLIE r₀ f] with x hsub hr hr0
    rw [hsub, Pi.sub_apply, Pi.sub_apply, hr, hr0]
  rw [hnorm_eq]
  simpa only [ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim

end Chirp

/-! ### `L²`-normalized dilation on `𝓢(ℝ, ℂ)` and `Lp ℂ 2 volume` -/

section Dilation

/-- `L²`-normalized dilation `f ↦ (u ↦ |b|^{-1/2} f(u / b))` as a continuous linear equivalence on
`𝓢(ℝ, ℂ)` for `b ≠ 0`. -/
def scaleCLE (b : ℝ) (hb : b ≠ 0) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (smulRealCLE (E := ℝ) b⁻¹ (inv_ne_zero hb)))
    ((((|b⁻¹| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (smulRealCLE (E := ℝ) b hb))
    (ContinuousLinearMap.ext fun f ↦ by
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        smulRealCLE_apply, ← mul_assoc, ← Complex.ofReal_mul]
      have hsc : |b| ^ (-(1 / 2 : ℝ)) * |b⁻¹| ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [abs_inv, Real.inv_rpow (abs_nonneg b), ← Real.rpow_neg (abs_nonneg b), neg_neg,
          ← Real.rpow_add (abs_pos.mpr hb), neg_add_cancel, Real.rpow_zero]
      rw [hsc, Complex.ofReal_one, one_mul, mul_inv_cancel₀ hb, one_mul])
    (ContinuousLinearMap.ext fun f ↦ by
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        smul_eq_mul, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        smulRealCLE_apply, ← mul_assoc, ← Complex.ofReal_mul]
      have hsc : |b⁻¹| ^ (-(1 / 2 : ℝ)) * |b| ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [abs_inv, Real.inv_rpow (abs_nonneg b), ← Real.rpow_neg (abs_nonneg b), neg_neg,
          ← Real.rpow_add (abs_pos.mpr hb), add_neg_cancel, Real.rpow_zero]
      rw [hsc, Complex.ofReal_one, one_mul, inv_mul_cancel₀ hb, one_mul])

@[simp, grind =]
theorem scaleCLE_apply (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    scaleCLE b hb f u = ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (u / b) := by
  simp only [scaleCLE, ContinuousLinearEquiv.coe_ofContinuousLinearMap, smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smulRealCLE_apply,
    div_eq_inv_mul]

@[simp]
theorem scaleCLE_symm (b : ℝ) (hb : b ≠ 0) :
    (scaleCLE b hb).symm = scaleCLE b⁻¹ (inv_ne_zero hb) := by
  ext f u
  rw [scaleCLE_apply, div_inv_eq_mul, mul_comm u b]
  simp only [scaleCLE, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smulRealCLE_apply]

private lemma scaleCLE_apply_eq_unitaryDilate (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    scaleCLE b hb f u =
      (|b⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • f (b⁻¹ • u) := by
  rw [scaleCLE_apply, Complex.real_smul, Module.finrank_self, Nat.cast_one, abs_inv,
    Real.inv_rpow (abs_nonneg b), ← Real.rpow_neg (abs_nonneg b), smul_eq_mul, div_eq_inv_mul u b]

theorem eLpNorm_scaleCLE_two (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    eLpNorm (scaleCLE b hb f) 2 volume = eLpNorm f 2 volume := by
  have hcoe : (⇑(scaleCLE b hb f) : ℝ → ℂ) =
      fun u : ℝ ↦ (|b⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • f (b⁻¹ • u) :=
    funext (scaleCLE_apply_eq_unitaryDilate b hb f)
  rw [hcoe]
  exact eLpNorm_unitaryDilate_two f.continuous.aestronglyMeasurable (inv_ne_zero hb)

theorem norm_scaleCLE_toLp (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    ‖(scaleCLE b hb f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, eLpNorm_scaleCLE_two]

/-- `L²`-normalized dilation extended to `Lp ℂ 2 (volume : Measure ℝ)` as a linear isometry
equivalence for `b ≠ 0`. -/
def scaleLIE (b : ℝ) (hb : b ≠ 0) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (scaleCLE b hb).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (norm_scaleCLE_toLp b hb)

@[simp]
theorem scaleLIE_toLp (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    scaleLIE b hb (f.toLp 2) = (scaleCLE b hb f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- The `L²`-normalized dilation `scaleLIE b hb` coincides with the unitary dilation
`Lp.dilateLinearIsometryEquiv ℝ ℂ b⁻¹ (inv_ne_zero hb)`. -/
theorem scaleLIE_eq_dilateLinearIsometryEquiv (b : ℝ) (hb : b ≠ 0) :
    scaleLIE b hb = Lp.dilateLinearIsometryEquiv ℝ ℂ b⁻¹ (inv_ne_zero hb) :=
  LinearIsometryEquiv.ext <| lp2_eq_of_schwartz
    (scaleLIE b hb).continuous
    (Lp.dilateLinearIsometryEquiv ℝ ℂ b⁻¹ (inv_ne_zero hb)).continuous fun φ ↦ by
    rw [scaleLIE_toLp]
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ b⁻¹ • u) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hb)
    filter_upwards [(scaleCLE b hb φ).coeFn_toLp (p := 2) (by simp) volume,
      Lp.coeFn_dilateLinearIsometryEquiv b⁻¹ (inv_ne_zero hb) (φ.toLp 2),
      hqmp.ae_eq_comp (φ.coeFn_toLp (p := 2) (by simp) volume)] with u h1 h2 h3
    dsimp only [Function.comp_apply] at h3
    rw [h1, h2, h3]
    exact scaleCLE_apply_eq_unitaryDilate b hb φ u

@[simp]
theorem scaleLIE_symm (b : ℝ) (hb : b ≠ 0) :
    (scaleLIE b hb).symm = scaleLIE b⁻¹ (inv_ne_zero hb) := by
  rw [scaleLIE_eq_dilateLinearIsometryEquiv, scaleLIE_eq_dilateLinearIsometryEquiv,
    Lp.dilateLinearIsometryEquiv_symm]

/-- Intertwining identity `D_{-b} ∘ 𝓕_ang ∘ D_b = 𝓕_ang⁻¹` on `𝓢(ℝ, ℂ)` for `b ≠ 0`. -/
theorem scaleCLE_neg_angularFourierCLE_scaleCLE (b : ℝ) (hb : b ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    scaleCLE (-b) (neg_ne_zero.mpr hb) (angularFourierCLE (scaleCLE b hb g)) =
      angularFourierCLE.symm g := by
  ext u
  rw [scaleCLE_apply, angularFourierCLE_apply, angularFourierCLE_symm_eq_integral]
  simp only [scaleCLE_apply, abs_neg, Module.finrank_self, pow_one, RCLike.inner_apply,
    conj_trivial]
  have hpull : ∫ x : ℝ, (((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * g (x / b)) *
      Complex.exp (-(((u / -b * x : ℝ) : ℂ) * Complex.I)) =
      ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ x : ℝ, g (b⁻¹ • x) * Complex.exp (((u * (b⁻¹ • x) : ℝ) : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_assoc, smul_eq_mul, ← div_eq_inv_mul]
    congr 1; congr 1
    rw [← neg_mul, ← Complex.ofReal_neg, show -(u / -b * x) = u * (x / b) by ring]
  rw [hpull, Measure.integral_comp_smul volume
    (fun y : ℝ ↦ g y * Complex.exp (((u * y : ℝ) : ℂ) * Complex.I)) b⁻¹,
    Module.finrank_self, pow_one, inv_inv, Complex.real_smul]
  have hpow : ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((|b| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((|b| : ℝ) : ℂ) = 1 := by
    have hpos : 0 < |b| := abs_pos.mpr hb
    exact_mod_cast (show |b| ^ (-(1 / 2 : ℝ)) * |b| ^ (-(1 / 2 : ℝ)) * |b| = 1 by
      rw [← Real.rpow_add hpos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne'])
  have hint : ∫ y : ℝ, g y * Complex.exp (((u * y : ℝ) : ℂ) * Complex.I) =
      ∫ y : ℝ, g y * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I) :=
    integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [mul_comm u y])
  rw [hint]
  linear_combination
    (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
      ∫ y : ℝ, g y * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I)) * hpow

private lemma memLp_inv_one_add_abs : MemLp (fun u : ℝ ↦ (1 + |u|)⁻¹) 2 volume := by
  have hpos : ∀ u : ℝ, 0 < 1 + |u| := fun u ↦ add_pos_of_pos_of_nonneg one_pos (abs_nonneg u)
  have hcont : Continuous (fun u : ℝ ↦ (1 + |u|)⁻¹) :=
    (continuous_const.add continuous_abs).inv₀ fun u ↦ (hpos u).ne'
  have hint : Integrable (fun u : ℝ ↦ (1 + ‖u‖ ^ 2) ^ (-(1 : ℝ))) (volume : Measure ℝ) := by
    simpa [Module.finrank_self] using
      (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := 2) (by norm_num))
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
  refine hint.mono' (hcont.pow 2).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg_one, inv_pow, Real.norm_eq_abs]
  exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg u])

private lemma tendsto_scaleCLE_toLp_of_schwartz {b : ℝ} (hb : b ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun b' : ℝ ↦ if h : b' ≠ 0 then (scaleCLE b' h φ).toLp 2 else 0)
      (𝓝 b) (𝓝 ((scaleCLE b hb φ).toLp 2)) := by
  have hpos : 0 < |b| := abs_pos.mpr hb
  have hev : ∀ᶠ b' in 𝓝 b, |b| / 2 < |b'| ∧ |b'| < 2 * |b| :=
    (continuous_abs.continuousAt.eventually (Ioi_mem_nhds (by linarith))).and
      (continuous_abs.continuousAt.eventually (Iio_mem_nhds (by linarith)))
  let C : ℝ := max 1 (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 1 0 φ)
  have hC : ∀ x : ℝ, (1 + |x|) * ‖φ x‖ ≤ C := fun x ↦ by
    have h0 : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
      simpa using SchwartzMap.le_seminorm ℝ 0 0 φ x
    have h1 : |x| * ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 1 0 φ := by
      simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 1 0 φ x
    calc (1 + |x|) * ‖φ x‖ = ‖φ x‖ + |x| * ‖φ x‖ := by ring
      _ ≤ SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 1 0 φ := add_le_add h0 h1
      _ ≤ C := le_max_right _ _
  let M : ℝ := max 1 (2 * |b|)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := 2 * (|b| / 2) ^ (-(1 / 2 : ℝ)) * C * M
  have hK_nonneg : 0 ≤ K := by
    have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
    have hpow0 : 0 ≤ (|b| / 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hpow0) hC0) hM_pos.le
  let Knn : NNReal := ⟨K, hK_nonneg⟩
  let f : ℝ → ℝ → ℂ := fun b' u ↦ ((|b'| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * φ (u / b')
  have hsingle : ∀ y u : ℝ, |b| / 2 < |y| → |y| < 2 * |b| →
      ‖f y u‖ ≤ (|b| / 2) ^ (-(1 / 2 : ℝ)) * C * M * (1 + |u|)⁻¹ := fun y u hy1 hy2 ↦ by
    have hypos : 0 < |y| := lt_trans (by positivity) hy1
    have hrpow : |y| ^ (-(1 / 2 : ℝ)) ≤ (|b| / 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hypos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hy1.le (by norm_num))
    have hden : (1 + |u|) / M ≤ 1 + |u / y| := by
      rw [abs_div, div_le_iff₀ hM_pos, add_mul, one_mul]
      have h1 : |u| ≤ |u| / |y| * M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hypos]
        exact mul_le_mul_of_nonneg_left (hy2.le.trans (le_max_right _ _)) (abs_nonneg u)
      linarith [le_max_left (1 : ℝ) (2 * |b|)]
    have hphi : ‖φ (u / y)‖ ≤ C * M * (1 + |u|)⁻¹ := by
      have h2 := (mul_le_mul_of_nonneg_right hden (norm_nonneg _)).trans (hC (u / y))
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos] at h2
      rw [← div_eq_mul_inv, le_div_iff₀ (add_pos_of_pos_of_nonneg one_pos (abs_nonneg u))]
      linarith
    calc ‖f y u‖ = |y| ^ (-(1 / 2 : ℝ)) * ‖φ (u / y)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.rpow_pos_of_pos hypos _)]
      _ ≤ (|b| / 2) ^ (-(1 / 2 : ℝ)) * (C * M * (1 + |u|)⁻¹) :=
          mul_le_mul hrpow hphi (norm_nonneg _) (by positivity)
      _ = (|b| / 2) ^ (-(1 / 2 : ℝ)) * C * M * (1 + |u|)⁻¹ := by ring
  have hlim : Tendsto (fun b' ↦ eLpNorm (f b' - f b) 2 volume) (𝓝 b) (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := Knn) ENNReal.ofNat_ne_top
      (hev.mono fun b' _ ↦ Continuous.aestronglyMeasurable
        (continuous_const.mul (φ.continuous.comp (continuous_id.div_const b'))))
      memLp_inv_one_add_abs
      (hev.mono fun b' hb' ↦ .of_forall fun u ↦ ?_)
      (.of_forall fun u ↦ ?_)
    · have hu_pos : 0 < 1 + |u| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg u)
      have hle : ‖f b' u - f b u‖ ≤ K * ‖(1 + |u|)⁻¹‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
        calc ‖f b' u - f b u‖ ≤ ‖f b' u‖ + ‖f b u‖ := norm_sub_le _ _
          _ ≤ (|b| / 2) ^ (-(1 / 2 : ℝ)) * C * M * (1 + |u|)⁻¹ +
              (|b| / 2) ^ (-(1 / 2 : ℝ)) * C * M * (1 + |u|)⁻¹ :=
            add_le_add (hsingle b' u hb'.1 hb'.2) (hsingle b u (by linarith) (by linarith))
          _ = K * (1 + |u|)⁻¹ := by ring
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      exact_mod_cast hle
    · have hc1 : ContinuousAt (fun y : ℝ ↦ ((|y| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) b :=
        Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_rpow_const |b| (-(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp
            continuous_abs.continuousAt)
      exact (hc1.mul (φ.continuous.continuousAt.comp
        (continuousAt_const.div continuousAt_id hb))).tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim).congr' ?_
  filter_upwards [hev] with b' hb'
  have hb'0 : b' ≠ 0 := abs_pos.mp (lt_trans (by positivity) hb'.1)
  rw [Function.comp_apply, dite_eq_left hb'0, Lp.norm_def]
  congr 1
  refine (eLpNorm_congr_ae ?_).symm
  filter_upwards [Lp.coeFn_sub ((scaleCLE b' hb'0 φ).toLp 2) ((scaleCLE b hb φ).toLp 2),
    (scaleCLE b' hb'0 φ).coeFn_toLp (p := 2) (by simp) volume,
    (scaleCLE b hb φ).coeFn_toLp (p := 2) (by simp) volume]
    with u hsub h1 h2
  rw [hsub, Pi.sub_apply, Pi.sub_apply, h1, h2, scaleCLE_apply, scaleCLE_apply]

/-- Strong `L²` continuity of the dilation family `b ↦ scaleLIE b _ f` at any `b ≠ 0`. -/
theorem tendsto_scaleLIE {b : ℝ} (hb : b ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun b' : ℝ ↦ if h : b' ≠ 0 then scaleLIE b' h f else 0)
      (𝓝 b) (𝓝 (scaleLIE b hb f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨φ₀, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
    ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top) f) (ε / 3) (by positivity)
  have hsch := Metric.tendsto_nhds.mp (tendsto_scaleCLE_toLp_of_schwartz hb φ₀)
    (ε / 3) (by positivity)
  filter_upwards [hsch, eventually_ne_nhds hb] with b' hb' hne
  rw [dite_eq_left hne, dist_eq_norm] at hb' ⊢
  rw [SchwartzMap.toLpCLM_apply, dist_eq_norm] at hdist
  set φLp : Lp ℂ 2 (volume : Measure ℝ) := φ₀.toLp 2 volume
  have h1 : ‖scaleLIE b' hne (f - φLp)‖ = ‖f - φLp‖ := (scaleLIE b' hne).norm_map _
  have h2 : ‖scaleLIE b hb (φLp - f)‖ = ‖f - φLp‖ := by
    rw [(scaleLIE b hb).norm_map, norm_sub_rev]
  have hmid : scaleLIE b' hne φLp - scaleLIE b hb φLp =
      (scaleCLE b' hne φ₀).toLp 2 volume - (scaleCLE b hb φ₀).toLp 2 volume := by
    rw [scaleLIE_toLp, scaleLIE_toLp]
  have hsplit : scaleLIE b' hne f - scaleLIE b hb f =
      scaleLIE b' hne (f - φLp) + (scaleLIE b' hne φLp - scaleLIE b hb φLp) +
        scaleLIE b hb (φLp - f) := by simp only [map_sub]; abel
  have htri : ‖scaleLIE b' hne f - scaleLIE b hb f‖ ≤
      ‖scaleLIE b' hne (f - φLp)‖ + ‖scaleLIE b' hne φLp - scaleLIE b hb φLp‖ +
        ‖scaleLIE b hb (φLp - f)‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [h1, h2, hmid] at htri
  linarith

end Dilation

/-! ### 1D Linear Canonical Transform on `𝓢(ℝ, ℂ)` and `Lp ℂ 2 volume` -/

section OneDimLCT

/-- Nondegenerate 1D LCT integral kernel `K_A(x, u)` for `A : SL(2, ℝ)` with `A 0 1 ≠ 0`. -/
def lctKernel1D (A : SL(2, ℝ)) (x u : ℝ) : ℂ :=
  lctNormConst (A 0 1) *
    Complex.exp (((A 0 0 * x ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
    Complex.exp (-(((u * x / A 0 1 : ℝ) : ℂ) * Complex.I)) *
    Complex.exp (((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)

theorem lctKernel1D_def (A : SL(2, ℝ)) (x u : ℝ) :
    lctKernel1D A x u =
      lctNormConst (A 0 1) *
        Complex.exp (((A 0 0 * x ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((u * x / A 0 1 : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem lctKernel1D_apply (A : SL(2, ℝ)) (x u : ℝ) :
    lctKernel1D A x u =
      lctNormConst (A 0 1) *
        Complex.exp (((A 0 0 * x ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((u * x / A 0 1 : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by rfl

/-- The 1D Linear Canonical Transform as a continuous linear equivalence on `𝓢(ℝ, ℂ)` for every
canonical matrix `A : SL(2, ℝ)`. -/
def lct1DSchwartzEquiv (A : SL(2, ℝ)) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  if hb : A 0 1 = 0 then
    have hd : A 1 1 ≠ 0 := sl2_entry_one_one_ne_zero hb
    ((scaleCLE (A 1 1)⁻¹ (inv_ne_zero hd)).trans (chirpMulCLE (A 1 0 * A 1 1))).trans
      (smulComplexCLE ((((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) / ((|A 1 1| ^ (1 / 2 : ℝ) : ℝ) : ℂ))
        (degPhase_ne_zero hd))
  else
    ((((chirpMulCLE (A 0 0 / A 0 1)).trans angularFourierCLE).trans
      (scaleCLE (A 0 1) hb)).trans (chirpMulCLE (A 1 1 / A 0 1))).trans
      (smulComplexCLE (lctPhaseFactor (A 0 1)) (lctPhaseFactor_ne_zero hb))

/-- The 1D Linear Canonical Transform as a continuous linear map `𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)`. -/
def lct1DSchwartz (A : SL(2, ℝ)) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (lct1DSchwartzEquiv A).toContinuousLinearMap

theorem lct1DSchwartz_def (A : SL(2, ℝ)) :
    lct1DSchwartz A = (lct1DSchwartzEquiv A).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem lct1DSchwartzEquiv_apply (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartzEquiv A f = lct1DSchwartz A f := by rfl

/-- Inverse-matrix 1D Linear Canonical Transform `lct1DSchwartz A⁻¹` on `𝓢(ℝ, ℂ)`. -/
def lct1DInvSchwartz (A : SL(2, ℝ)) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := lct1DSchwartz A⁻¹

theorem lct1DInvSchwartz_def (A : SL(2, ℝ)) : lct1DInvSchwartz A = lct1DSchwartz A⁻¹ := by rfl

@[simp, grind =]
theorem lct1DInvSchwartz_apply (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    lct1DInvSchwartz A f = lct1DSchwartz A⁻¹ f := by rfl

/-- Chirp–Fourier–dilation decomposition of the 1D LCT on `𝓢(ℝ, ℂ)` when `A 0 1 ≠ 0`. -/
theorem lct1DSchwartz_eq_comp_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartz A f =
      lctPhaseFactor (A 0 1) •
        chirpMulCLE (A 1 1 / A 0 1)
          (scaleCLE (A 0 1) hb (angularFourierCLE (chirpMulCLE (A 0 0 / A 0 1) f))) := by
  simp only [lct1DSchwartz_def, ContinuousLinearEquiv.coe_coe, lct1DSchwartzEquiv,
    dite_eq_right hb, ContinuousLinearEquiv.trans_apply, smulComplexCLE_apply]

/-- Pointwise evaluation of the 1D LCT on `𝓢(ℝ, ℂ)` in the degenerate case `A 0 1 = 0`. -/
theorem lct1DSchwartz_apply_of_eq_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    lct1DSchwartz A f u =
      (((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
        f (A 1 1 * u) := by
  have hd : A 1 1 ≠ 0 := sl2_entry_one_one_ne_zero hb
  have hcomp : lct1DSchwartz A f =
      ((((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) / ((|A 1 1| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) •
        chirpMulCLE (A 1 0 * A 1 1) (scaleCLE (A 1 1)⁻¹ (inv_ne_zero hd) f) := by
    simp only [lct1DSchwartz_def, ContinuousLinearEquiv.coe_coe, lct1DSchwartzEquiv,
      dite_eq_left hb, ContinuousLinearEquiv.trans_apply, smulComplexCLE_apply]
  rw [hcomp, smul_apply, smul_eq_mul, chirpMulCLE_apply, scaleCLE_apply, div_inv_eq_mul,
    mul_comm u (A 1 1)]
  have habs_inv : |((A 1 1)⁻¹)| ^ (-(1 / 2 : ℝ)) = |A 1 1| ^ (1 / 2 : ℝ) := by
    rw [abs_inv, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _), neg_neg]
  rw [habs_inv]
  have hne : ((|A 1 1| ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hd) _).ne'
  field_simp [hne]

/-- Dirac-measure integral representation of the 1D LCT in the degenerate case `A 0 1 = 0`. -/
theorem lct1DSchwartz_dirac_of_eq_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ∫ x, (((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f x
      ∂(Measure.dirac (A 1 1 * u)) = lct1DSchwartz A f u := by
  rw [integral_dirac, lct1DSchwartz_apply_of_eq_zero hb]

/-- Integral representation of the 1D LCT on `𝓢(ℝ, ℂ)` in the nondegenerate case `A 0 1 ≠ 0`. -/
theorem lct1DSchwartz_apply_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    lct1DSchwartz A f u = ∫ x : ℝ, f x * lctKernel1D A x u := by
  rw [lct1DSchwartz_eq_comp_of_ne_zero hb]
  simp only [smul_apply, smul_eq_mul, chirpMulCLE_apply, scaleCLE_apply, angularFourierCLE_apply,
    Module.finrank_self, pow_one, RCLike.inner_apply, conj_trivial]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [lctKernel1D_def, lctNormConst_eq hb]
  have h1 : (((A 0 0 / A 0 1 * x ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
      (((A 0 0 * x ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have h2 : -(((u / A 0 1 * x : ℝ) : ℂ) * Complex.I) =
      -(((u * x / A 0 1 : ℝ) : ℂ) * Complex.I) := by congr 1; congr 1; push_cast; ring
  have h3 : (((A 1 1 / A 0 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
      (((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  rw [h1, h2, h3]; ring

/-- `L²` isometry of the 1D LCT on `𝓢(ℝ, ℂ)` for every `A : SL(2, ℝ)`. -/
theorem eLpNorm_lct1DSchwartz_two (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    eLpNorm (lct1DSchwartz A f) 2 volume = eLpNorm f 2 volume := by
  by_cases hb : A 0 1 = 0
  · have hd : A 1 1 ≠ 0 := sl2_entry_one_one_ne_zero hb
    have hcomp : lct1DSchwartz A f =
        ((((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) / ((|A 1 1| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) •
          chirpMulCLE (A 1 0 * A 1 1) (scaleCLE (A 1 1)⁻¹ (inv_ne_zero hd) f) := by
      simp only [lct1DSchwartz_def, ContinuousLinearEquiv.coe_coe, lct1DSchwartzEquiv,
        dite_eq_left hb, ContinuousLinearEquiv.trans_apply, smulComplexCLE_apply]
    rw [hcomp]
    change eLpNorm (((((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) / ((|A 1 1| ^ (1 / 2 : ℝ) : ℝ) : ℂ)) •
      ⇑(chirpMulCLE (A 1 0 * A 1 1) (scaleCLE (A 1 1)⁻¹ (inv_ne_zero hd) f))) 2 volume = _
    rw [eLpNorm_const_smul, enorm_eq_one_of_norm_eq_one (degPhase_norm hd), one_mul,
      eLpNorm_chirpMulCLE, eLpNorm_scaleCLE_two]
  · rw [lct1DSchwartz_eq_comp_of_ne_zero hb]
    change eLpNorm (lctPhaseFactor (A 0 1) •
      ⇑(chirpMulCLE (A 1 1 / A 0 1)
        (scaleCLE (A 0 1) hb (angularFourierCLE (chirpMulCLE (A 0 0 / A 0 1) f))))) 2 volume = _
    rw [eLpNorm_const_smul, enorm_eq_one_of_norm_eq_one (norm_lctPhaseFactor hb), one_mul,
      eLpNorm_chirpMulCLE, eLpNorm_scaleCLE_two, eLpNorm_angularFourierCLE_two, eLpNorm_chirpMulCLE]

theorem norm_lct1DSchwartz_toLp (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    ‖(lct1DSchwartz A f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, eLpNorm_lct1DSchwartz_two]

/-- Plancherel energy conservation `∫ ‖lct1DSchwartz A f u‖² du = ∫ ‖f x‖² dx` on `𝓢(ℝ, ℂ)`. -/
theorem integral_norm_sq_lct1DSchwartz (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    ∫ u : ℝ, ‖lct1DSchwartz A f u‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h := norm_lct1DSchwartz_toLp A f
  rw [SchwartzMap.norm_toLp' (by simp) (by simp), SchwartzMap.norm_toLp' (by simp) (by simp)] at h
  simp only [ENNReal.toReal_ofNat] at h
  have h1 : 0 ≤ ∫ u : ℝ, ‖lct1DSchwartz A f u‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h2 : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsq := congr_arg (· ^ (2 : ℝ)) h
  rw [← Real.rpow_mul h1, ← Real.rpow_mul h2, inv_mul_cancel₀ (by norm_num),
    Real.rpow_one, Real.rpow_one] at hsq
  simpa only [Real.rpow_two] using hsq

/-- The 1D Linear Canonical Transform extended to `Lp ℂ 2 (volume : Measure ℝ)` as a linear
isometry equivalence (unitary operator) for every `A : SL(2, ℝ)`. -/
def lct1DLIE (A : SL(2, ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (lct1DSchwartzEquiv A).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (norm_lct1DSchwartz_toLp A)

@[simp]
theorem lct1DLIE_toLp (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    lct1DLIE A (f.toLp 2) = (lct1DSchwartz A f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

@[simp]
theorem lct1DLIE_symm_toLp (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ)) :
    (lct1DLIE A).symm (f.toLp 2) = ((lct1DSchwartzEquiv A).symm f).toLp 2 :=
  LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ f

/-- Uniqueness of the continuous extension of `lct1DSchwartz A` from the dense subspace
`𝓢(ℝ, ℂ)` to `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem lct1DLIE_unique (A : SL(2, ℝ))
    {U : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)} (hU : Continuous U)
    (hsch : ∀ f : 𝓢(ℝ, ℂ), U (f.toLp 2) = (lct1DSchwartz A f).toLp 2) :
    U = ⇑(lct1DLIE A) :=
  funext <| lp2_eq_of_schwartz hU (lct1DLIE A).continuous (fun φ ↦ by
    rw [hsch φ, lct1DLIE_toLp])

theorem norm_lct1DLIE (A : SL(2, ℝ)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖lct1DLIE A f‖ = ‖f‖ :=
  (lct1DLIE A).norm_map f

theorem inner_lct1DLIE (A : SL(2, ℝ)) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪lct1DLIE A f, lct1DLIE A g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (lct1DLIE A).inner_map_map f g

/-- Chirp–Fourier–dilation decomposition of `lct1DLIE A` on `Lp ℂ 2 (volume : Measure ℝ)` when
`A 0 1 ≠ 0`. -/
theorem lct1DLIE_eq_comp_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    lct1DLIE A f =
      lctPhaseFactor (A 0 1) •
        chirpMulLIE (A 1 1 / A 0 1)
          (scaleLIE (A 0 1) hb (angularFourierLIE (chirpMulLIE (A 0 0 / A 0 1) f))) :=
  lp2_eq_of_schwartz (lct1DLIE A).continuous
    (T₂ := fun g ↦ lctPhaseFactor (A 0 1) •
      chirpMulLIE (A 1 1 / A 0 1)
        (scaleLIE (A 0 1) hb (angularFourierLIE (chirpMulLIE (A 0 0 / A 0 1) g))))
    (Continuous.const_smul
      ((chirpMulLIE (A 1 1 / A 0 1)).continuous.comp
        ((scaleLIE (A 0 1) hb).continuous.comp
          (angularFourierLIE.continuous.comp
            (chirpMulLIE (A 0 0 / A 0 1)).continuous)))
      (lctPhaseFactor (A 0 1)))
    (fun φ ↦ by
      rw [lct1DLIE_toLp, lct1DSchwartz_eq_comp_of_ne_zero hb, chirpMulLIE_toLp,
        angularFourierLIE_toLp, scaleLIE_toLp, chirpMulLIE_toLp]
      exact (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_smul _ _) f

/-! ### Inversion and metaplectic sign -/

/-- Exact left inversion `lct1DSchwartz A⁻¹ (lct1DSchwartz A f) = f` on `𝓢(ℝ, ℂ)` when
`A 0 1 ≠ 0`. -/
theorem lct1DSchwartz_inv_comp_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartz A⁻¹ (lct1DSchwartz A f) = f := by
  have hb' : (A⁻¹) 0 1 ≠ 0 := by rw [sl2_inv_entry_zero_one]; exact neg_ne_zero.mpr hb
  rw [lct1DSchwartz_eq_comp_of_ne_zero hb, map_smul, lct1DSchwartz_eq_comp_of_ne_zero hb']
  have hscale : ∀ g : 𝓢(ℝ, ℂ),
      scaleCLE ((A⁻¹) 0 1) hb' g = scaleCLE (-A 0 1) (neg_ne_zero.mpr hb) g := by
    intro g; ext u; simp only [scaleCLE_apply, sl2_inv_entry_zero_one]
  rw [hscale]
  simp only [sl2_inv_entry_zero_zero, sl2_inv_entry_zero_one, sl2_inv_entry_one_one, smul_smul]
  rw [mul_comm (lctPhaseFactor (A 0 1)), lctPhaseFactor_mul_neg hb, one_smul]
  have h1 : A 1 1 / -A 0 1 = -(A 1 1 / A 0 1) := by ring
  have h2 : A 0 0 / -A 0 1 = -(A 0 0 / A 0 1) := by ring
  rw [h1, chirpMulCLE_comp, neg_add_cancel, chirpMulCLE_zero_apply,
    scaleCLE_neg_angularFourierCLE_scaleCLE (A 0 1) hb,
    ContinuousLinearEquiv.symm_apply_apply, h2, chirpMulCLE_comp, neg_add_cancel,
    chirpMulCLE_zero_apply]

/-- Exact right inversion `lct1DSchwartz A (lct1DSchwartz A⁻¹ f) = f` on `𝓢(ℝ, ℂ)` when
`A 0 1 ≠ 0`. -/
theorem lct1DSchwartz_comp_inv_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartz A (lct1DSchwartz A⁻¹ f) = f := by
  have hb' : (A⁻¹) 0 1 ≠ 0 := by rw [sl2_inv_entry_zero_one]; exact neg_ne_zero.mpr hb
  simpa only [inv_inv] using lct1DSchwartz_inv_comp_of_ne_zero hb' f

/-- Inverse evaluation of `lct1DSchwartzEquiv A` in the nondegenerate regime `A 0 1 ≠ 0`. -/
theorem lct1DSchwartzEquiv_symm_apply_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (lct1DSchwartzEquiv A).symm f = lct1DSchwartz A⁻¹ f :=
  (lct1DSchwartzEquiv A).injective <| by
    rw [ContinuousLinearEquiv.apply_symm_apply, lct1DSchwartzEquiv_apply,
      lct1DSchwartz_comp_inv_of_ne_zero hb]

/-- On `Lp ℂ 2 (volume : Measure ℝ)`, `(lct1DLIE A).symm = lct1DLIE A⁻¹` whenever `A 0 1 ≠ 0`. -/
theorem lct1DLIE_symm_eq_inv_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) :
    (lct1DLIE A).symm = lct1DLIE A⁻¹ :=
  LinearIsometryEquiv.ext <| lp2_eq_of_schwartz (lct1DLIE A).symm.continuous
    (lct1DLIE A⁻¹).continuous fun φ ↦ by
      rw [lct1DLIE_symm_toLp, lct1DSchwartzEquiv_symm_apply_of_ne_zero hb, lct1DLIE_toLp]

private lemma lct1DSchwartz_inv_comp_of_eq_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0)
    (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    lct1DSchwartz A⁻¹ (lct1DSchwartz A f) u =
      (((A 0 0 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * f u := by
  have hb' : (A⁻¹) 0 1 = 0 := by rw [sl2_inv_entry_zero_one, hb, neg_zero]
  have hdet := sl2_diag_mul_eq_one hb
  have hd : A 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have ha : A 0 0 = (A 1 1)⁻¹ := eq_inv_of_mul_eq_one_left hdet
  rw [lct1DSchwartz_apply_of_eq_zero hb', lct1DSchwartz_apply_of_eq_zero hb,
    sl2_inv_entry_one_zero, sl2_inv_entry_one_one,
    show A 1 1 * (A 0 0 * u) = u by rw [← mul_assoc, mul_comm (A 1 1), hdet, one_mul]]
  have hexp : Complex.exp (((-A 1 0 * A 0 0 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((A 1 0 * A 1 1 * (A 0 0 * u) ^ 2 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show -A 1 0 * A 0 0 * u ^ 2 / 2 + A 1 0 * A 1 1 * (A 0 0 * u) ^ 2 / 2 = 0 by
        rw [ha]; field_simp [hd]; ring,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  linear_combination
    (((A 0 0 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * f u) * hexp

/-- Exact inversion in the degenerate positive-scaling regime `A 0 1 = 0` and `0 < A 1 1`. -/
theorem lct1DSchwartz_inv_comp_of_pos {A : SL(2, ℝ)} (hb : A 0 1 = 0) (hd : 0 < A 1 1)
    (f : 𝓢(ℝ, ℂ)) : lct1DSchwartz A⁻¹ (lct1DSchwartz A f) = f := by
  have hdet := sl2_diag_mul_eq_one hb
  have ha_pos : 0 < A 0 0 := by rw [eq_inv_of_mul_eq_one_left hdet]; exact inv_pos.mpr hd
  ext u
  rw [lct1DSchwartz_inv_comp_of_eq_zero hb, cpow_real_half_eq_of_pos ha_pos,
    cpow_real_half_eq_of_pos hd, ← Complex.ofReal_mul, ← Real.mul_rpow ha_pos.le hd.le, hdet,
    Real.one_rpow, Complex.ofReal_one, one_mul]

/-- Inverse evaluation of `lct1DSchwartzEquiv A` in the degenerate positive-scaling regime
`A 0 1 = 0` and `0 < A 1 1`. -/
theorem lct1DSchwartzEquiv_symm_apply_of_pos {A : SL(2, ℝ)} (hb : A 0 1 = 0) (hd : 0 < A 1 1)
    (f : 𝓢(ℝ, ℂ)) : (lct1DSchwartzEquiv A).symm f = lct1DSchwartz A⁻¹ f := by
  have hb' : (A⁻¹) 0 1 = 0 := by rw [sl2_inv_entry_zero_one, hb, neg_zero]
  have ha_pos : 0 < (A⁻¹) 1 1 := by
    rw [sl2_inv_entry_one_one, eq_inv_of_mul_eq_one_left (sl2_diag_mul_eq_one hb)]
    exact inv_pos.mpr hd
  apply (lct1DSchwartzEquiv A).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, lct1DSchwartzEquiv_apply]
  simpa only [inv_inv] using (lct1DSchwartz_inv_comp_of_pos hb' ha_pos f).symm

/-- On `Lp ℂ 2 (volume : Measure ℝ)`, `(lct1DLIE A).symm = lct1DLIE A⁻¹` when `A 0 1 = 0` and
`0 < A 1 1`. -/
theorem lct1DLIE_symm_eq_inv_of_pos {A : SL(2, ℝ)} (hb : A 0 1 = 0) (hd : 0 < A 1 1) :
    (lct1DLIE A).symm = lct1DLIE A⁻¹ :=
  LinearIsometryEquiv.ext <| lp2_eq_of_schwartz (lct1DLIE A).symm.continuous
    (lct1DLIE A⁻¹).continuous fun φ ↦ by
      rw [lct1DLIE_symm_toLp, lct1DSchwartzEquiv_symm_apply_of_pos hb hd, lct1DLIE_toLp]

/-- Metaplectic double-cover sign in the degenerate negative-scaling regime: when `A 0 1 = 0` and
`A 1 1 < 0`, principal-branch square roots satisfy `lct1DSchwartz A⁻¹ (lct1DSchwartz A f) = -f`. -/
theorem lct1DSchwartz_inv_comp_of_neg {A : SL(2, ℝ)} (hb : A 0 1 = 0) (hd : A 1 1 < 0)
    (f : 𝓢(ℝ, ℂ)) : lct1DSchwartz A⁻¹ (lct1DSchwartz A f) = -f := by
  have hdet := sl2_diag_mul_eq_one hb
  have ha_neg : A 0 0 < 0 := by rw [eq_inv_of_mul_eq_one_left hdet]; exact inv_lt_zero.mpr hd
  ext u
  rw [lct1DSchwartz_inv_comp_of_eq_zero hb, cpow_real_half_eq_of_neg ha_neg,
    cpow_real_half_eq_of_neg hd, neg_apply]
  have hsc : (((-A 0 0) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((-A 1 1) ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.mul_rpow (neg_pos.mpr ha_neg).le (neg_pos.mpr hd).le,
      show (-A 0 0) * (-A 1 1) = 1 by linarith, Real.one_rpow, Complex.ofReal_one]
  linear_combination (Complex.I * Complex.I * f u) * hsc + (f u) * Complex.I_mul_I

/-- Inverse evaluation of `lct1DSchwartzEquiv A` in the degenerate negative-scaling regime
`A 0 1 = 0` and `A 1 1 < 0`: principal-branch square roots flip the sign. -/
theorem lct1DSchwartzEquiv_symm_apply_of_neg {A : SL(2, ℝ)} (hb : A 0 1 = 0) (hd : A 1 1 < 0)
    (f : 𝓢(ℝ, ℂ)) : (lct1DSchwartzEquiv A).symm f = -lct1DSchwartz A⁻¹ f := by
  have hb' : (A⁻¹) 0 1 = 0 := by rw [sl2_inv_entry_zero_one, hb, neg_zero]
  have ha_neg : (A⁻¹) 1 1 < 0 := by
    rw [sl2_inv_entry_one_one, eq_inv_of_mul_eq_one_left (sl2_diag_mul_eq_one hb)]
    exact inv_lt_zero.mpr hd
  apply (lct1DSchwartzEquiv A).injective
  simpa only [ContinuousLinearEquiv.apply_symm_apply, map_neg, lct1DSchwartzEquiv_apply,
    inv_inv, neg_neg] using
    (congr_arg Neg.neg (lct1DSchwartz_inv_comp_of_neg hb' ha_neg f)).symm

/-- On `Lp ℂ 2 (volume : Measure ℝ)`, `lct1DLIE A⁻¹ (lct1DLIE A f) = -f` when `A 0 1 = 0` and
`A 1 1 < 0`. -/
theorem lct1DLIE_inv_comp_of_neg {A : SL(2, ℝ)} (hb : A 0 1 = 0) (hd : A 1 1 < 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    lct1DLIE A⁻¹ (lct1DLIE A f) = -f :=
  lp2_eq_of_schwartz ((lct1DLIE A⁻¹).continuous.comp (lct1DLIE A).continuous) continuous_neg
    (fun φ ↦ by
      change lct1DLIE A⁻¹ (lct1DLIE A (φ.toLp 2)) = -(φ.toLp 2)
      rw [lct1DLIE_toLp, lct1DLIE_toLp, lct1DSchwartz_inv_comp_of_neg hb hd]
      exact (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_neg φ) f

/-- Metaplectic branch-cut reflection on `Lp ℂ 2 (volume : Measure ℝ)`: when `A 0 1 = 0` and
`A 1 1 < 0`, `(lct1DLIE A).symm f = -lct1DLIE A⁻¹ f`. -/
theorem lct1DLIE_symm_apply_of_neg {A : SL(2, ℝ)} (hb : A 0 1 = 0) (hd : A 1 1 < 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (lct1DLIE A).symm f = -lct1DLIE A⁻¹ f :=
  lp2_eq_of_schwartz (lct1DLIE A).symm.continuous (continuous_neg.comp (lct1DLIE A⁻¹).continuous)
    (fun φ ↦ by
      change (lct1DLIE A).symm (φ.toLp 2) = -(lct1DLIE A⁻¹ (φ.toLp 2))
      rw [lct1DLIE_symm_toLp, lct1DSchwartzEquiv_symm_apply_of_neg hb hd, lct1DLIE_toLp]
      exact (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_neg _) f

/-- Concrete metaplectic sign witness at `A = -1`: `lct1DSchwartz (-1) (lct1DSchwartz (-1) f) = -f`.
-/
theorem lct1DSchwartz_neg_one_comp (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartz (-1 : SL(2, ℝ)) (lct1DSchwartz (-1 : SL(2, ℝ)) f) = -f := by
  have hb : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
  have hd : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 < 0 := by simp
  have hinv : (-1 : SL(2, ℝ))⁻¹ = -1 := by ext i j; simp
  simpa only [hinv] using lct1DSchwartz_inv_comp_of_neg hb hd f

/-! ### Strong `L²` parameter continuity on `{A : SL(2, ℝ) | A 0 1 ≠ 0}` -/

private lemma continuous_sl2_entry (i j : Fin 2) :
    Continuous (fun B : SL(2, ℝ) ↦ B i j) :=
  (continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id i)

/-- Strong `L²` continuity of the 1D LCT `B ↦ lct1DLIE B f` at every canonical matrix `A` with
`A 0 1 ≠ 0`. -/
theorem continuousAt_lct1DLIE {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ContinuousAt (fun B : SL(2, ℝ) ↦ lct1DLIE B f) A := by
  let aF : SL(2, ℝ) → ℝ := fun B ↦ B 0 0
  let bF : SL(2, ℝ) → ℝ := fun B ↦ B 0 1
  let dF : SL(2, ℝ) → ℝ := fun B ↦ B 1 1
  have hb0 : bF A ≠ 0 := hb
  have h00 : ContinuousAt aF A := (continuous_sl2_entry 0 0).continuousAt
  have h01 : ContinuousAt bF A := (continuous_sl2_entry 0 1).continuousAt
  have h11 : ContinuousAt dF A := (continuous_sl2_entry 1 1).continuousAt
  have hev_ne : ∀ᶠ B in 𝓝 A, bF B ≠ 0 := h01.eventually_ne hb0
  have hh : Tendsto (fun B : SL(2, ℝ) ↦ angularFourierLIE (chirpMulLIE (aF B / bF B) f))
      (𝓝 A) (𝓝 (angularFourierLIE (chirpMulLIE (aF A / bF A) f))) :=
    angularFourierLIE.continuous.continuousAt.tendsto.comp
      ((continuous_chirpMulLIE f).continuousAt.tendsto.comp (h00.div h01 hb0))
  let S : ℝ → Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun b x ↦ if h : b ≠ 0 then scaleLIE b h x else 0
  have hS_iso : ∀ b : ℝ, b ≠ 0 → ∀ x y, ‖S b x - S b y‖ = ‖x - y‖ := fun b hb' x y ↦ by
    simp only [S, dite_eq_left hb', ← map_sub, (scaleLIE b hb').norm_map]
  have hv : Tendsto
      (fun B : SL(2, ℝ) ↦ S (bF B) (angularFourierLIE (chirpMulLIE (aF B / bF B) f)))
      (𝓝 A) (𝓝 (scaleLIE (bF A) hb0 (angularFourierLIE (chirpMulLIE (aF A / bF A) f)))) :=
    tendsto_isometry_apply
      (T := fun B x ↦ S (bF B) x)
      (T₀ := fun x ↦ scaleLIE (bF A) hb0 x)
      (hev_ne.mono fun B hB ↦ hS_iso (bF B) hB)
      hh ((tendsto_scaleLIE hb0 (angularFourierLIE (chirpMulLIE (aF A / bF A) f))).comp
        h01.tendsto)
  have hw : Tendsto
      (fun B : SL(2, ℝ) ↦ chirpMulLIE (dF B / bF B)
        (S (bF B) (angularFourierLIE (chirpMulLIE (aF B / bF B) f))))
      (𝓝 A)
      (𝓝 (chirpMulLIE (dF A / bF A)
        (scaleLIE (bF A) hb0 (angularFourierLIE (chirpMulLIE (aF A / bF A) f))))) :=
    tendsto_isometry_apply
      (T := fun B x ↦ chirpMulLIE (dF B / bF B) x)
      (T₀ := fun x ↦ chirpMulLIE (dF A / bF A) x)
      (.of_forall fun B x y ↦ by rw [← map_sub, (chirpMulLIE _).norm_map])
      hv
      ((continuous_chirpMulLIE
        (scaleLIE (bF A) hb0
          (angularFourierLIE (chirpMulLIE (aF A / bF A) f)))).continuousAt.tendsto.comp
        (h11.div h01 hb0))
  have hphase : ∀ᶠ B in 𝓝 A, lctPhaseFactor (bF B) = lctPhaseFactor (bF A) :=
    h01.eventually (lctPhaseFactor_eventuallyEq hb0)
  rw [ContinuousAt, lct1DLIE_eq_comp_of_ne_zero hb]
  refine (hw.const_smul (lctPhaseFactor (bF A))).congr' ?_
  filter_upwards [hev_ne, hphase] with B hB hp
  have hSB : S (bF B) (angularFourierLIE (chirpMulLIE (aF B / bF B) f)) =
      scaleLIE (B 0 1) hB (angularFourierLIE (chirpMulLIE (B 0 0 / B 0 1) f)) :=
    dite_eq_left hB
  rw [hSB, lct1DLIE_eq_comp_of_ne_zero hB, ← hp]

/-- Strong `L²` continuity of the 1D LCT on the nondegenerate domain `{A : SL(2, ℝ) | A 0 1 ≠ 0}`.
-/
theorem continuousOn_lct1DLIE (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ContinuousOn (fun A : SL(2, ℝ) ↦ lct1DLIE A f) {A : SL(2, ℝ) | A 0 1 ≠ 0} :=
  fun _ hb ↦ (continuousAt_lct1DLIE hb f).continuousWithinAt

/-- Filter convergence of the 1D LCT in `Lp ℂ 2 (volume : Measure ℝ)` when `Aₘ → A` with
`A 0 1 ≠ 0`. -/
theorem tendsto_lct1DLIE {ι : Type*} {l : Filter ι} {Aₘ : ι → SL(2, ℝ)} {A : SL(2, ℝ)}
    (hb : A 0 1 ≠ 0) (hA : Tendsto Aₘ l (𝓝 A)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun m ↦ lct1DLIE (Aₘ m) f) l (𝓝 (lct1DLIE A f)) :=
  (continuousAt_lct1DLIE hb f).tendsto.comp hA

/-- `L²` convergence `eLpNorm (lct1DSchwartz (Aₘ m) φ - lct1DSchwartz A φ) 2 volume → 0` for
Schwartz inputs `φ : 𝓢(ℝ, ℂ)` when `Aₘ → A` with `A 0 1 ≠ 0`. -/
theorem tendsto_eLpNorm_lct1DSchwartz {ι : Type*} {l : Filter ι} {Aₘ : ι → SL(2, ℝ)} {A : SL(2, ℝ)}
    (hb : A 0 1 ≠ 0) (hA : Tendsto Aₘ l (𝓝 A)) (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun m ↦ eLpNorm (lct1DSchwartz (Aₘ m) φ - lct1DSchwartz A φ) 2 volume) l (𝓝 0) := by
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_lct1DLIE hb hA (φ.toLp 2))
  have hofReal := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  simp only [ENNReal.ofReal_zero] at hofReal
  refine hofReal.congr fun m ↦ ?_
  simp only [Function.comp_apply, lct1DLIE_toLp]
  have hsub : (lct1DSchwartz (Aₘ m) φ).toLp 2 volume - (lct1DSchwartz A φ).toLp 2 volume =
      (lct1DSchwartz (Aₘ m) φ - lct1DSchwartz A φ).toLp 2 volume :=
    ((SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_sub _ _).symm
  rw [hsub, SchwartzMap.norm_toLp, ENNReal.ofReal_toReal
    ((lct1DSchwartz (Aₘ m) φ - lct1DSchwartz A φ).memLp 2 (by simp) volume).eLpNorm_lt_top.ne]

/-! ### Classical special cases -/

/-- The identity canonical matrix induces the identity operator on `𝓢(ℝ, ℂ)`. -/
@[simp]
theorem lct1DSchwartz_one (f : 𝓢(ℝ, ℂ)) : lct1DSchwartz (1 : SL(2, ℝ)) f = f := by
  ext u
  have hb : ((1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp
  rw [lct1DSchwartz_apply_of_eq_zero hb]; simp

/-- The identity canonical matrix induces the identity isometry on `Lp ℂ 2 (volume : Measure ℝ)`. -/
@[simp]
theorem lct1DLIE_one :
    lct1DLIE (1 : SL(2, ℝ)) = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearIsometryEquiv.ext <| lp2_eq_of_schwartz (lct1DLIE 1).continuous continuous_id fun φ ↦ by
    change lct1DLIE 1 (φ.toLp 2) = LinearIsometryEquiv.refl ℂ _ (φ.toLp 2)
    rw [lct1DLIE_toLp, lct1DSchwartz_one, LinearIsometryEquiv.coe_refl, id_eq]

/-- The quarter-turn canonical matrix (`A 0 0 = 0`, `A 0 1 = 1`, `A 1 1 = 0`) induces the
phase-normalized unitary angular Fourier transform `exp(-i π / 4) • angularFourierCLE` on
`𝓢(ℝ, ℂ)`. -/
theorem lct1DSchwartz_fourier {A : SL(2, ℝ)} (h00 : A 0 0 = 0) (h01 : A 0 1 = 1) (h11 : A 1 1 = 0)
    (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartz A f =
      Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) • angularFourierCLE f := by
  have hb : A 0 1 ≠ 0 := by rw [h01]; exact one_ne_zero
  rw [lct1DSchwartz_eq_comp_of_ne_zero hb]
  have hscale : ∀ g : 𝓢(ℝ, ℂ), scaleCLE (A 0 1) hb g = g := fun g ↦ by
    ext u; rw [scaleCLE_apply, h01, abs_one, Real.one_rpow, Complex.ofReal_one, one_mul, div_one]
  rw [hscale]
  simp only [h00, h01, h11, zero_div, chirpMulCLE_zero_apply, lctPhaseFactor_of_pos one_pos]

/-- The quarter-turn canonical matrix induces `exp(-i π / 4) • angularFourierLIE` on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem lct1DLIE_fourier {A : SL(2, ℝ)} (h00 : A 0 0 = 0) (h01 : A 0 1 = 1) (h11 : A 1 1 = 0)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    lct1DLIE A f = Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) • angularFourierLIE f :=
  lp2_eq_of_schwartz (lct1DLIE A).continuous
    (T₂ := fun g ↦ Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I)) • angularFourierLIE g)
    (Continuous.const_smul angularFourierLIE.continuous
      (Complex.exp (-(((π / 4 : ℝ) : ℂ) * Complex.I))))
    (fun φ ↦ by
      rw [lct1DLIE_toLp, angularFourierLIE_toLp, lct1DSchwartz_fourier h00 h01 h11]
      exact (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_smul _ _) f

/-- A lower-triangular unitriangular matrix (`A 0 1 = 0`, `A 1 1 = 1`) induces pure quadratic chirp
multiplication `chirpMulCLE (A 1 0)` on `𝓢(ℝ, ℂ)`. -/
theorem lct1DSchwartz_chirp {A : SL(2, ℝ)} (h01 : A 0 1 = 0) (h11 : A 1 1 = 1) (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartz A f = chirpMulCLE (A 1 0) f := by
  ext u; rw [lct1DSchwartz_apply_of_eq_zero h01, h11, Complex.ofReal_one, Complex.one_cpow, one_mul,
    mul_one, one_mul, chirpMulCLE_apply]

/-- A positive diagonal matrix (`A 0 1 = 0`, `A 1 0 = 0`, `0 < A 1 1`) induces the `L²`-normalized
dilation `scaleCLE (A 1 1)⁻¹ _` on `𝓢(ℝ, ℂ)`. -/
theorem lct1DSchwartz_scale_of_pos {A : SL(2, ℝ)} (h01 : A 0 1 = 0) (h10 : A 1 0 = 0)
    (hd : 0 < A 1 1) (f : 𝓢(ℝ, ℂ)) :
    lct1DSchwartz A f = scaleCLE (A 1 1)⁻¹ (inv_ne_zero hd.ne') f := by
  ext u; rw [lct1DSchwartz_apply_of_eq_zero h01, scaleCLE_apply, h10, zero_mul, zero_mul, zero_div,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, cpow_real_half_eq_of_pos hd,
    abs_inv, abs_of_pos hd, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, neg_neg, div_inv_eq_mul,
    mul_comm u (A 1 1)]

/-- Non-vacuity witness for `lct1DSchwartz_fourier`: the standard quarter-turn matrix in `SL(2, ℝ)`
satisfies the Fourier special-case hypotheses. -/
theorem exists_fourier_canonical_matrix :
    ∃ A : SL(2, ℝ), A 0 0 = 0 ∧ A 0 1 = 1 ∧ A 1 1 = 0 :=
  ⟨⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩,
    by simp, by simp, by simp⟩

end OneDimLCT

end MeasureTheory

end
