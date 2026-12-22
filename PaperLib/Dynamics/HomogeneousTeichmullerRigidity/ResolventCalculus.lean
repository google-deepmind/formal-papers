module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.WeylResolvent
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure

/-!
# Self-Adjoint Resolvent Calculus and Herglotz Radial Bounds

This module develops the resolvent Borel functional calculus, Poisson-kernel representation,
a.e. finite radial $\liminf$ bound for Herglotz Cauchy transforms, and weak convergence of
spectral measures under strong operator convergence for bounded self-adjoint operators.

## Main declarations

- `Dynamics.saResolvent`, `Dynamics.sub_mul_saResolvent`, `Dynamics.saResolvent_mul_sub`,
  `Dynamics.saResolvent_sub_saResolvent`, `Dynamics.saResolvent_sub_saResolvent_op`,
  `Dynamics.adjoint_saResolvent`, `Dynamics.saResolvent_eq_cfc`: basic algebraic and functional
  calculus properties of $(T - z I)^{-1}$ for bounded self-adjoint `T`.
- `Dynamics.inner_saResolvent_eq_integral`, `Dynamics.im_inner_saResolvent_eq_poisson`,
  `Dynamics.im_inner_saResolvent_nonneg`, `Dynamics.im_inner_saResolvent_pos`,
  `Dynamics.norm_sq_saResolvent_apply_eq_integral`, `Dynamics.norm_saResolvent_le`,
  `Dynamics.hasDerivAt_saResolvent`, `Dynamics.hasDerivAt_inner_saResolvent`,
  `Dynamics.tendsto_saResolvent_cobounded`: Borel transform, norm bounds, analyticity, and decay.
- `Dynamics.tendsto_mul_saResolvent_apply_zero_of_diag_singleton_zero`,
  `Dynamics.ae_tendsto_mul_inner_saResolvent_zero`,
  `Dynamics.ae_liminf_norm_inner_saResolvent_lt_top`: nontangential boundary behavior of
  Herglotz resolvent matrix elements.
- `Dynamics.integral_pow_realSpectralPVM_diag`,
  `Dynamics.weak_tendsto_realSpectralPVM_diag_of_strong`: spectral moments and weak convergence of
  spectral measures under strong operator convergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Complex Bornology
open scoped ENNReal InnerProductSpace

namespace Dynamics

section SelfAdjointResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The resolvent $(T - z I)^{-1} = -\mathrm{resolvent}(T, z)$ of a bounded linear operator `T`. -/
def saResolvent (T : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  -resolvent T z

omit [CompleteSpace H] in
lemma saResolvent_def (T : H →L[ℂ] H) (z : ℂ) : saResolvent T z = -resolvent T z := rfl

/-- Any complex number with nonzero imaginary part lies outside the spectrum of a bounded
self-adjoint operator. -/
theorem notMem_spectrum_of_im_ne_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z.im ≠ 0) : z ∉ spectrum ℂ T := by
  intro hmem
  have hre : z = (z.re : ℂ) := hT.mem_spectrum_eq_re hmem
  have him := congrArg Complex.im hre
  simp only [Complex.ofReal_im] at him
  exact hz him

lemma isUnit_sub_smul_id {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (T - z • ContinuousLinearMap.id ℂ H) := by
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - T) :=
    spectrum.notMem_iff.mp (notMem_spectrum_of_im_ne_zero hT hz)
  have hneg : T - z • ContinuousLinearMap.id ℂ H = -(algebraMap ℂ (H →L[ℂ] H) z - T) := by
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, neg_sub]
  rw [hneg]
  exact hu.neg

/-- Left inverse identity `(T - z • id) * saResolvent T z = 1` off the real axis. -/
theorem sub_mul_saResolvent {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    (T - z • ContinuousLinearMap.id ℂ H) * saResolvent T z = 1 := by
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - T) :=
    spectrum.notMem_iff.mp (notMem_spectrum_of_im_ne_zero hT hz)
  rw [saResolvent_def, resolvent, mul_neg,
    show T - z • ContinuousLinearMap.id ℂ H = -(algebraMap ℂ (H →L[ℂ] H) z - T) by
      rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, neg_sub],
    neg_mul, neg_neg]
  exact Ring.mul_inverse_cancel _ hu

/-- Right inverse identity `saResolvent T z * (T - z • id) = 1` off the real axis. -/
theorem saResolvent_mul_sub {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    saResolvent T z * (T - z • ContinuousLinearMap.id ℂ H) = 1 := by
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - T) :=
    spectrum.notMem_iff.mp (notMem_spectrum_of_im_ne_zero hT hz)
  rw [saResolvent_def, resolvent, neg_mul,
    show T - z • ContinuousLinearMap.id ℂ H = -(algebraMap ℂ (H →L[ℂ] H) z - T) by
      rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, neg_sub],
    mul_neg, neg_neg]
  exact Ring.inverse_mul_cancel _ hu

theorem sub_apply_saResolvent {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0)
    (ψ : H) : (T - z • ContinuousLinearMap.id ℂ H) (saResolvent T z ψ) = ψ := by
  have h := congrArg (fun A : H →L[ℂ] H ↦ A ψ) (sub_mul_saResolvent hT hz)
  simpa [ContinuousLinearMap.mul_def] using h

theorem saResolvent_sub_apply {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0)
    (ψ : H) : saResolvent T z ((T - z • ContinuousLinearMap.id ℂ H) ψ) = ψ := by
  have h := congrArg (fun A : H →L[ℂ] H ↦ A ψ) (saResolvent_mul_sub hT hz)
  simpa [ContinuousLinearMap.mul_def] using h

/-- First resolvent identity for `saResolvent`. -/
theorem saResolvent_sub_saResolvent {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    saResolvent T z - saResolvent T w = (z - w) • (saResolvent T z * saResolvent T w) := by
  have h1 : saResolvent T z * ((T - w • ContinuousLinearMap.id ℂ H) -
      (T - z • ContinuousLinearMap.id ℂ H)) * saResolvent T w =
      saResolvent T z - saResolvent T w := by
    rw [mul_sub, sub_mul, mul_assoc, sub_mul_saResolvent hT hw, mul_one,
      saResolvent_mul_sub hT hz, one_mul]
  rw [← h1]
  have h2 : (T - w • ContinuousLinearMap.id ℂ H) - (T - z • ContinuousLinearMap.id ℂ H) =
      (z - w) • ContinuousLinearMap.id ℂ H := by
    rw [sub_sub_sub_cancel_left, ← sub_smul]
  rw [h2, mul_smul_comm, smul_mul_assoc, ← ContinuousLinearMap.one_def, mul_one]

/-- Second resolvent identity for `saResolvent`. -/
theorem saResolvent_sub_saResolvent_op {T₁ T₂ : H →L[ℂ] H} (hT₁ : IsSelfAdjoint T₁)
    (hT₂ : IsSelfAdjoint T₂) {z : ℂ} (hz : z.im ≠ 0) :
    saResolvent T₁ z - saResolvent T₂ z =
      saResolvent T₁ z * (T₂ - T₁) * saResolvent T₂ z := by
  have hdiff : T₂ - T₁ =
      (T₂ - z • ContinuousLinearMap.id ℂ H) - (T₁ - z • ContinuousLinearMap.id ℂ H) := by
    abel
  rw [hdiff, mul_sub, sub_mul, mul_assoc, sub_mul_saResolvent hT₂ hz, mul_one,
    saResolvent_mul_sub hT₁ hz, one_mul]

/-- Adjoint of `saResolvent T z` equals `saResolvent T (star z)`. -/
theorem adjoint_saResolvent {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    ContinuousLinearMap.adjoint (saResolvent T z) = saResolvent T (star z) := by
  have hzs : (star z).im ≠ 0 := by simp [hz]
  have hTadj : ContinuousLinearMap.adjoint T = T := ContinuousLinearMap.isSelfAdjoint_iff'.mp hT
  have hsub : ContinuousLinearMap.adjoint (T - z • ContinuousLinearMap.id ℂ H) =
      T - star z • ContinuousLinearMap.id ℂ H := by
    rw [map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id, hTadj]
    rfl
  have hmul : ContinuousLinearMap.adjoint (saResolvent T z) *
      (T - star z • ContinuousLinearMap.id ℂ H) = 1 := by
    rw [← hsub, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, sub_mul_saResolvent hT hz, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id]
  calc ContinuousLinearMap.adjoint (saResolvent T z)
      = ContinuousLinearMap.adjoint (saResolvent T z) * 1 := (mul_one _).symm
    _ = ContinuousLinearMap.adjoint (saResolvent T z) *
          ((T - star z • ContinuousLinearMap.id ℂ H) * saResolvent T (star z)) := by
        rw [sub_mul_saResolvent hT hzs]
    _ = (ContinuousLinearMap.adjoint (saResolvent T z) *
          (T - star z • ContinuousLinearMap.id ℂ H)) * saResolvent T (star z) :=
        (mul_assoc _ _ _).symm
    _ = saResolvent T (star z) := by rw [hmul, one_mul]

/-- Identification of `saResolvent T z` with the continuous functional calculus of `w ↦ (w - z)⁻¹`.
-/
theorem saResolvent_eq_cfc {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    have := hT.isStarNormal
    saResolvent T z = cfc (fun w : ℂ ↦ (w - z)⁻¹) T := by
  have := hT.isStarNormal
  have hne : ∀ w ∈ spectrum ℂ T, w - z ≠ 0 := fun w hw h0 ↦
    notMem_spectrum_of_im_ne_zero hT hz (sub_eq_zero.mp h0 ▸ hw)
  have hcont_inv : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) (spectrum ℂ T) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hcont_lin : ContinuousOn (fun w : ℂ ↦ w - z) (spectrum ℂ T) :=
    continuousOn_id.sub continuousOn_const
  have hlin : cfc (fun w : ℂ ↦ w - z) T = T - z • ContinuousLinearMap.id ℂ H := by
    rw [cfc_sub (f := fun w : ℂ ↦ w) (g := fun _ : ℂ ↦ z) (a := T) continuousOn_id
        continuousOn_const,
      cfc_id' ℂ T, cfc_const z T, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
  have hprod : (T - z • ContinuousLinearMap.id ℂ H) * cfc (fun w : ℂ ↦ (w - z)⁻¹) T = 1 := by
    rw [← hlin, ← cfc_mul (f := fun w : ℂ ↦ w - z) (g := fun w : ℂ ↦ (w - z)⁻¹) (a := T)
      hcont_lin hcont_inv]
    have hcongr : EqOn (fun w : ℂ ↦ (w - z) * (w - z)⁻¹) (fun _ ↦ (1 : ℂ)) (spectrum ℂ T) :=
      fun w hw ↦ mul_inv_cancel₀ (hne w hw)
    rw [cfc_congr hcongr, cfc_const (1 : ℂ) T, map_one]
  calc saResolvent T z = saResolvent T z * 1 := (mul_one _).symm
    _ = saResolvent T z * ((T - z • ContinuousLinearMap.id ℂ H) *
          cfc (fun w : ℂ ↦ (w - z)⁻¹) T) := by rw [hprod]
    _ = (saResolvent T z * (T - z • ContinuousLinearMap.id ℂ H)) *
          cfc (fun w : ℂ ↦ (w - z)⁻¹) T := (mul_assoc _ _ _).symm
    _ = cfc (fun w : ℂ ↦ (w - z)⁻¹) T := by rw [saResolvent_mul_sub hT hz, one_mul]

/-- Borel transform representation of `⟪ψ, saResolvent T z ψ⟫_ℂ`. -/
theorem inner_saResolvent_eq_integral {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z.im ≠ 0) (ψ : H) :
    ⟪ψ, saResolvent T z ψ⟫_ℂ =
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂((T.realSpectralPVM hT).diag ψ) := by
  have := hT.isStarNormal
  have hne : ∀ w ∈ spectrum ℂ T, w - z ≠ 0 := fun w hw h0 ↦
    notMem_spectrum_of_im_ne_zero hT hz (sub_eq_zero.mp h0 ▸ hw)
  have hcont_r : Continuous (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h0 ↦ by
      have him := congrArg Complex.im (sub_eq_zero.mp h0)
      simp only [Complex.ofReal_im] at him
      exact hz him.symm
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  rw [T.realSpectralPVM_diag hT ψ,
    integral_map hκ.aemeasurable hcont_r.aestronglyMeasurable]
  have hcongr : (fun w : spectrum ℂ T ↦ (((w : ℂ).re : ℂ) - z)⁻¹) =
      fun w : spectrum ℂ T ↦ ((w : ℂ) - z)⁻¹ := by
    ext w
    rw [← hT.mem_spectrum_eq_re w.property]
  rw [hcongr, T.integral_diagMeasure_eq_inner_cfc ψ (fun w : ℂ ↦ (w - z)⁻¹)
    ((continuousOn_id.sub continuousOn_const).inv₀ hne), ← saResolvent_eq_cfc hT hz]

/-- Imaginary part of `⟪ψ, saResolvent T (E + iε) ψ⟫_ℂ` is the Poisson integral of the spectral
measure. -/
theorem im_inner_saResolvent_eq_poisson {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (E : ℝ) {ε : ℝ} (hε : 0 < ε) (ψ : H) :
    (⟪ψ, saResolvent T ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ).im =
      ∫ t : ℝ, ε / ((t - E) ^ 2 + ε ^ 2) ∂((T.realSpectralPVM hT).diag ψ) := by
  have hz : (((E : ℂ) + (ε : ℂ) * I)).im ≠ 0 := by simp [hε.ne']
  rw [inner_saResolvent_eq_integral hT hz ψ]
  have hint : Integrable (fun t : ℝ ↦ ((t : ℂ) - ((E : ℂ) + (ε : ℂ) * I))⁻¹)
      ((T.realSpectralPVM hT).diag ψ) := by
    have hcont : Continuous (fun t : ℝ ↦ ((t : ℂ) - ((E : ℂ) + (ε : ℂ) * I))⁻¹) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h0 ↦ by
        have him := congrArg Complex.im (sub_eq_zero.mp h0)
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at him
        exact hε.ne' him.symm
    refine Integrable.of_bound hcont.aestronglyMeasurable ε⁻¹ (ae_of_all _ fun t ↦ ?_)
    rw [norm_inv]
    refine inv_anti₀ hε ?_
    calc ε = |((t : ℂ) - ((E : ℂ) + (ε : ℂ) * I)).im| := by simp [abs_of_pos hε]
      _ ≤ ‖(t : ℂ) - ((E : ℂ) + (ε : ℂ) * I)‖ := Complex.abs_im_le_norm _
  have him_int := Complex.imCLM.integral_comp_comm hint
  change Complex.imCLM (∫ t : ℝ, ((t : ℂ) - ((E : ℂ) + (ε : ℂ) * I))⁻¹ ∂_) = _
  rw [← him_int]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change (((t : ℂ) - ((E : ℂ) + (ε : ℂ) * I))⁻¹).im = _
  rw [Complex.inv_im, Complex.normSq_apply]
  simp [sq]

/-- Positivity of `Im ⟪ψ, saResolvent T z ψ⟫_ℂ` in the upper half-plane for nonzero `ψ`. -/
theorem im_inner_saResolvent_nonneg {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : 0 < z.im) (ψ : H) : 0 ≤ (⟪ψ, saResolvent T z ψ⟫_ℂ).im := by
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  conv_rhs => rw [hz_eq]
  rw [im_inner_saResolvent_eq_poisson hT z.re hz ψ]
  exact integral_nonneg fun t ↦ by positivity

theorem im_inner_saResolvent_pos {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : 0 < z.im) {ψ : H} (hψ : ψ ≠ 0) :
    0 < (⟪ψ, saResolvent T z ψ⟫_ℂ).im := by
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
  conv_rhs => rw [hz_eq]
  rw [im_inner_saResolvent_eq_poisson hT z.re hz ψ]
  have hpos : ∀ t : ℝ, 0 < z.im / ((t - z.re) ^ 2 + z.im ^ 2) := fun t ↦ by positivity
  have hcont : Continuous (fun t : ℝ ↦ z.im / ((t - z.re) ^ 2 + z.im ^ 2)) :=
    continuous_const.div (by fun_prop) fun t ↦ by positivity
  have hint : Integrable (fun t : ℝ ↦ z.im / ((t - z.re) ^ 2 + z.im ^ 2))
      ((T.realSpectralPVM hT).diag ψ) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable z.im⁻¹ (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hpos t).le]
    calc z.im / ((t - z.re) ^ 2 + z.im ^ 2) ≤ z.im / z.im ^ 2 :=
          div_le_div_of_nonneg_left hz.le (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
      _ = z.im⁻¹ := by field_simp [hz.ne']
  rw [integral_pos_iff_support_of_nonneg (fun t ↦ (hpos t).le) hint]
  have hsupp : Function.support (fun t : ℝ ↦ z.im / ((t - z.re) ^ 2 + z.im ^ 2)) = univ := by
    ext t
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (hpos t).ne'
  rw [hsupp, T.realSpectralPVM_diag hT ψ]
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  have := hT.isStarNormal
  rw [Measure.map_apply hκ MeasurableSet.univ, preimage_univ, T.diagMeasure_univ ψ]
  exact pos_iff_ne_zero.mpr (pow_ne_zero 2 (eNorm_ne_zero.mpr hψ))

/-- Squared norm formula for `saResolvent T z ψ`. -/
theorem norm_sq_saResolvent_apply_eq_integral {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z.im ≠ 0) (ψ : H) :
    ‖saResolvent T z ψ‖ ^ 2 =
      ∫ t : ℝ, ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂((T.realSpectralPVM hT).diag ψ) := by
  have := hT.isStarNormal
  have hne : ∀ w ∈ spectrum ℂ T, w - z ≠ 0 := fun w hw h0 ↦
    notMem_spectrum_of_im_ne_zero hT hz (sub_eq_zero.mp h0 ▸ hw)
  have hcont_r : Continuous (fun t : ℝ ↦ ((t - z.re) ^ 2 + z.im ^ 2)⁻¹) :=
    (by fun_prop : Continuous fun t : ℝ ↦ (t - z.re) ^ 2 + z.im ^ 2).inv₀
      fun t ↦ by positivity
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  let fC : C(spectrum ℂ T, ℂ) :=
    ⟨fun w ↦ ((w : ℂ) - z)⁻¹,
      (continuous_subtypeVal.sub continuous_const).inv₀ fun w ↦ hne w w.property⟩
  have hcfc : cfcHom (a := T) ‹_› fC = saResolvent T z := by
    rw [saResolvent_eq_cfc hT hz, cfc_apply (fun w : ℂ ↦ (w - z)⁻¹) T]
    congr 1
  rw [← hcfc, ← T.integral_norm_sq_diagMeasure ψ fC, T.realSpectralPVM_diag hT ψ,
    integral_map hκ.aemeasurable hcont_r.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  change ‖((w : ℂ) - z)⁻¹‖ ^ 2 = (((w : ℂ).re - z.re) ^ 2 + z.im ^ 2)⁻¹
  rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    hT.mem_spectrum_eq_re w.property]
  simp [sq]

/-- Operator-norm bound `‖saResolvent T z‖ ≤ |z.im|⁻¹` for any self-adjoint `T`. -/
theorem norm_saResolvent_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    ‖saResolvent T z‖ ≤ |z.im|⁻¹ := by
  have hpos : 0 < |z.im| := abs_pos.mpr hz
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun ψ ↦ ?_
  have hsq : ‖saResolvent T z ψ‖ ^ 2 ≤ (|z.im|⁻¹ * ‖ψ‖) ^ 2 := by
    rw [norm_sq_saResolvent_apply_eq_integral hT hz ψ]
    have hcont : Continuous (fun t : ℝ ↦ ((t - z.re) ^ 2 + z.im ^ 2)⁻¹) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (t - z.re) ^ 2 + z.im ^ 2).inv₀
        fun t ↦ by positivity
    have hle : ∀ t : ℝ, ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ ≤ (z.im ^ 2)⁻¹ := fun t ↦
      inv_anti₀ (sq_pos_of_ne_zero hz) (le_add_of_nonneg_left (sq_nonneg _))
    have hint : Integrable (fun t : ℝ ↦ ((t - z.re) ^ 2 + z.im ^ 2)⁻¹)
        ((T.realSpectralPVM hT).diag ψ) :=
      Integrable.of_bound hcont.aestronglyMeasurable (z.im ^ 2)⁻¹ (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle t)
    have hmass : (((T.realSpectralPVM hT).diag ψ).real univ) = ‖ψ‖ ^ 2 := by
      have := hT.isStarNormal
      have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
        Complex.continuous_re.measurable.comp measurable_subtypeVal
      rw [Measure.real_def, T.realSpectralPVM_diag hT ψ,
        Measure.map_apply hκ MeasurableSet.univ, preimage_univ, T.diagMeasure_univ ψ,
        ENNReal.toReal_pow, toReal_eNorm]
    calc ∫ t : ℝ, ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ ∂((T.realSpectralPVM hT).diag ψ)
        ≤ ∫ _ : ℝ, (z.im ^ 2)⁻¹ ∂((T.realSpectralPVM hT).diag ψ) :=
          integral_mono hint (integrable_const _) hle
      _ = ‖ψ‖ ^ 2 * (z.im ^ 2)⁻¹ := by rw [integral_const, smul_eq_mul, hmass]
      _ = (|z.im|⁻¹ * ‖ψ‖) ^ 2 := by rw [mul_pow, inv_pow, sq_abs, mul_comm]
  nlinarith [norm_nonneg (saResolvent T z ψ), mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg ψ)]

/-- Complex differentiability of `z ↦ saResolvent T z` off the real axis. -/
theorem hasDerivAt_saResolvent {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (saResolvent T) (saResolvent T z * saResolvent T z) z := by
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hcont : ContinuousAt (saResolvent T) z := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let r : ℝ := |z.im| / 2
    have hr : 0 < r := half_pos (abs_pos.mpr hz)
    refine ⟨min r (ε * r * |z.im|), lt_min hr (by positivity), fun w hw ↦ ?_⟩
    have hwr : ‖w - z‖ < r := by simpa [dist_eq_norm] using lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : ‖w - z‖ < ε * r * |z.im| := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hw (min_le_right _ _)
    have hw_im : r < |w.im| := by
      have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
      have h2 := abs_sub_abs_le_abs_sub z.im w.im
      rw [abs_sub_comm] at h2
      dsimp only [r] at hwr ⊢
      linarith
    have hw_ne : w.im ≠ 0 := abs_pos.mp (hr.trans hw_im)
    rw [dist_eq_norm, saResolvent_sub_saResolvent hT hw_ne hz, norm_smul]
    calc ‖w - z‖ * ‖saResolvent T w * saResolvent T z‖
        ≤ ‖w - z‖ * (‖saResolvent T w‖ * ‖saResolvent T z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖w - z‖ * (|w.im|⁻¹ * |z.im|⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (norm_saResolvent_le hT hw_ne)
            (norm_saResolvent_le hT hz) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ ≤ ‖w - z‖ * (r⁻¹ * |z.im|⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (inv_anti₀ hr hw_im.le) (by positivity)) (norm_nonneg _)
      _ < (ε * r * |z.im|) * (r⁻¹ * |z.im|⁻¹) :=
          mul_lt_mul_of_pos_right hw2 (by positivity)
      _ = ε := by field_simp [hr.ne', (abs_pos.mpr hz).ne']
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : slope (saResolvent T) z =ᶠ[𝓝[≠] z]
      fun w ↦ saResolvent T w * saResolvent T z := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz), self_mem_nhdsWithin] with w hw hne
    have hsub : w - z ≠ 0 := sub_ne_zero.mpr hne
    rw [slope_def_module, saResolvent_sub_saResolvent hT hw hz, inv_smul_smul₀ hsub]
  exact ((hcont.mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).congr' hslope.symm

/-- Complex differentiability of `z ↦ ⟪φ, saResolvent T z ψ⟫_ℂ` off the real axis. -/
theorem hasDerivAt_inner_saResolvent {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z.im ≠ 0) (φ ψ : H) :
    HasDerivAt (fun w ↦ ⟪φ, saResolvent T w ψ⟫_ℂ)
      ⟪φ, (saResolvent T z * saResolvent T z) ψ⟫_ℂ z := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ φ).comp (ContinuousLinearMap.apply ℂ H ψ)
  exact L.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_saResolvent hT hz)

/-- Vanishing of `saResolvent T z` as `‖z‖ → ∞`. -/
theorem tendsto_saResolvent_cobounded (T : H →L[ℂ] H) :
    Tendsto (saResolvent T) (cobounded ℂ) (𝓝 0) := by
  change Tendsto (fun z ↦ -resolvent T z) (cobounded ℂ) (𝓝 0)
  simpa using (resolvent_tendsto_cobounded T).neg

/-- If `E` is not an atom of `(T.realSpectralPVM hT).diag ψ`, then `(iε) R_T(E + iε) ψ → 0`
in norm as `ε ↓ 0`. -/
theorem tendsto_mul_saResolvent_apply_zero_of_diag_singleton_zero
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {ψ : H} {E : ℝ}
    (hatom : (T.realSpectralPVM hT).diag ψ {E} = 0) :
    Tendsto (fun ε : ℝ ↦ ((ε : ℂ) * I) • saResolvent T ((E : ℂ) + (ε : ℂ) * I) ψ)
      (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_tendsto :
      Tendsto (fun ε : ℝ ↦ ‖((ε : ℂ) * I) • saResolvent T ((E : ℂ) + (ε : ℂ) * I) ψ‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun ε : ℝ ↦ ‖((ε : ℂ) * I) • saResolvent T ((E : ℂ) + (ε : ℂ) * I) ψ‖ ^ 2)
        =ᶠ[𝓝[>] 0] fun ε : ℝ ↦
          ∫ t : ℝ, ε ^ 2 / ((t - E) ^ 2 + ε ^ 2) ∂((T.realSpectralPVM hT).diag ψ) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hz : (((E : ℂ) + (ε : ℂ) * I)).im ≠ 0 := by simp [hε.ne']
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, Complex.norm_I,
        mul_one, mul_pow, norm_sq_saResolvent_apply_eq_integral hT hz ψ, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [div_eq_mul_inv]
    refine Filter.Tendsto.congr' heq.symm ?_
    have hdom : Tendsto (fun ε : ℝ ↦
        ∫ t : ℝ, ε ^ 2 / ((t - E) ^ 2 + ε ^ 2) ∂((T.realSpectralPVM hT).diag ψ))
        (𝓝[>] 0) (𝓝 (∫ t : ℝ, ({E} : Set ℝ).indicator (1 : ℝ → ℝ) t
          ∂((T.realSpectralPVM hT).diag ψ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun ε ↦ ?_)
        (integrable_const 1) (ae_of_all _ fun t ↦ ?_)
      · exact (by fun_prop :
          Measurable fun t : ℝ ↦ ε ^ 2 / ((t - E) ^ 2 + ε ^ 2)).aestronglyMeasurable
      · filter_upwards [ae_of_all _ fun _ ↦ trivial] with t _
        by_cases hε0 : ε = 0
        · subst hε0; simp
        · rw [Real.norm_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
      · by_cases ht : t = E
        · subst ht
          simp only [Set.indicator_of_mem (mem_singleton _), Pi.one_apply]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε hε
          simp [hε.ne']
        · simp only [Set.indicator_of_notMem (show t ∉ ({E} : Set ℝ) from ht)]
          have hpos : 0 < (t - E) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
          have hnum : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
            simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          have hden : Tendsto (fun ε : ℝ ↦ (t - E) ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 ((t - E) ^ 2)) := by
            simpa using tendsto_const_nhds.add hnum
          have hdiv := hnum.div hden hpos.ne'
          rw [zero_div] at hdiv
          exact hdiv
    have hzero : ∫ t : ℝ, ({E} : Set ℝ).indicator (1 : ℝ → ℝ) t
        ∂((T.realSpectralPVM hT).diag ψ) = 0 := by
      rw [integral_indicator_one (measurableSet_singleton E), Measure.real_def, hatom,
        ENNReal.toReal_zero]
    rwa [hzero] at hdom
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- For Lebesgue-a.e. `E : ℝ`, `ε * ⟪ψ, saResolvent T (E + iε) ψ⟫_ℂ → 0` as `ε ↓ 0`. -/
theorem ae_tendsto_mul_inner_saResolvent_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (ψ : H) :
    ∀ᵐ (E : ℝ) ∂volume,
      Tendsto (fun ε : ℝ ↦ (ε : ℂ) * ⟪ψ, saResolvent T ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ)
        (𝓝[>] 0) (𝓝 0) := by
  have hnull : volume (Measure.positiveSingletons ((T.realSpectralPVM hT).diag ψ)) = 0 :=
    (Measure.countable_positiveSingletons _).measure_zero volume
  have hae : ∀ᵐ (E : ℝ) ∂volume,
      E ∉ Measure.positiveSingletons ((T.realSpectralPVM hT).diag ψ) := by
    rw [ae_iff]
    convert hnull using 2
    ext E
    simp
  filter_upwards [hae] with E hE
  have hatom : (T.realSpectralPVM hT).diag ψ {E} = 0 := by
    by_contra hne
    exact hE ((Measure.mem_positiveSingletons_iff _ E).mpr hne)
  have hv := tendsto_mul_saResolvent_apply_zero_of_diag_singleton_zero hT hatom
  have hinner : Tendsto (fun ε : ℝ ↦
      ⟪ψ, ((ε : ℂ) * I) • saResolvent T ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun v : H ↦ ⟪ψ, v⟫_ℂ) := continuous_const.inner continuous_id
    have hct := hc.tendsto (0 : H)
    rw [inner_zero_right] at hct
    exact hct.comp hv
  have hmul := hinner.const_mul (-I)
  refine (by simpa using hmul : Tendsto (fun ε : ℝ ↦
      (-I) * ⟪ψ, ((ε : ℂ) * I) • saResolvent T ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ) (𝓝[>] 0) (𝓝 0)).congr
    fun ε ↦ ?_
  rw [inner_smul_right]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma cayley_circleMap_eq_neg_cot {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    I * (1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ) =
      (-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) := by
  have hsin : Real.sin (θ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2])).ne'
  have h1 : circleMap 0 1 θ = Complex.exp (θ * I) := by simp [circleMap]
  rw [h1]
  have hfac : Complex.exp (θ * I) =
      Complex.exp ((θ / 2 : ℝ) * I) * Complex.exp ((θ / 2 : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hinv : Complex.exp ((θ / 2 : ℝ) * I) * Complex.exp (-((θ / 2 : ℝ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp_neg : Complex.exp (-((θ / 2 : ℝ) * I)) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * I := by
    rw [show -((θ / 2 : ℝ) * I) = ((-(θ / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hexp_pos : Complex.exp ((θ / 2 : ℝ) * I) =
      (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Complex.exp (-((θ / 2 : ℝ) * I)) + Complex.exp ((θ / 2 : ℝ) * I) =
      2 * (Real.cos (θ / 2) : ℂ) := by
    rw [hexp_neg, hexp_pos]; ring
  have hsin_e : Complex.exp (-((θ / 2 : ℝ) * I)) - Complex.exp ((θ / 2 : ℝ) * I) =
      -2 * (Real.sin (θ / 2) : ℂ) * I := by
    rw [hexp_neg, hexp_pos]; ring
  have hden_ne : (1 : ℂ) - Complex.exp (θ * I) ≠ 0 := by
    intro h0
    have hmul := congrArg (· * Complex.exp (-((θ / 2 : ℝ) * I))) h0
    rw [sub_mul, one_mul, hfac, mul_assoc, hinv, mul_one, hsin_e, zero_mul] at hmul
    rcases mul_eq_zero.mp hmul with h2 | hI
    · rcases mul_eq_zero.mp h2 with h2' | hs
      · norm_num at h2'
      · exact hsin (Complex.ofReal_eq_zero.mp hs)
    · exact Complex.I_ne_zero hI
  rw [div_eq_iff hden_ne]
  have heq : (1 - Complex.exp (θ * I)) * Complex.exp (-((θ / 2 : ℝ) * I)) =
      -2 * (Real.sin (θ / 2) : ℂ) * I := by
    rw [sub_mul, one_mul, hfac, mul_assoc, hinv, mul_one, hsin_e]
  have hnum : (1 + Complex.exp (θ * I)) * Complex.exp (-((θ / 2 : ℝ) * I)) =
      2 * (Real.cos (θ / 2) : ℂ) := by
    rw [add_mul, one_mul, hfac, mul_assoc, hinv, mul_one, hcos]
  have hexp_ne : Complex.exp (-((θ / 2 : ℝ) * I)) ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hexp_ne
  calc I * (1 + Complex.exp (θ * I)) * Complex.exp (-((θ / 2 : ℝ) * I))
      = I * ((1 + Complex.exp (θ * I)) * Complex.exp (-((θ / 2 : ℝ) * I))) := by ring
    _ = I * (2 * (Real.cos (θ / 2) : ℂ)) := by rw [hnum]
    _ = ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) *
          (-2 * (Real.sin (θ / 2) : ℂ) * I) := by
        simp only [Complex.ofReal_neg, Complex.ofReal_div]
        have hsinC : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
        field_simp [hsinC]
    _ = ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) *
          (1 - Complex.exp (θ * I)) * Complex.exp (-((θ / 2 : ℝ) * I)) := by
        rw [show ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) *
            (1 - Complex.exp (θ * I)) * Complex.exp (-((θ / 2 : ℝ) * I)) =
          ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) *
            ((1 - Complex.exp (θ * I)) * Complex.exp (-((θ / 2 : ℝ) * I))) by ring, heq]

private lemma im_cayley_formula {w : ℂ} (hne : w ≠ 1) :
    (I * (1 + w) / (1 - w)).im = (1 - (w.re ^ 2 + w.im ^ 2)) / Complex.normSq (1 - w) := by
  have hden : 1 - w ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsq_pos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hden
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
  have hre_num : (I * (1 + w)).re = -w.im := by simp
  have him_num : (I * (1 + w)).im = 1 + w.re := by simp
  rw [hre_num, him_num]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
  field_simp [hsq_pos.ne']
  ring

private lemma im_cayley_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    0 ≤ (I * (1 + w) / (1 - w)).im := by
  rw [im_cayley_formula hne]
  have hnorm : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have : Complex.normSq w ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    simpa [Complex.normSq_apply, sq] using this
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

private lemma im_cayley_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (I * (1 + w) / (1 - w)).im := by
  have hne : w ≠ 1 := fun h ↦ by subst h; simp at hw
  rw [im_cayley_formula hne]
  have hnorm : w.re ^ 2 + w.im ^ 2 < 1 := by
    have : Complex.normSq w < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
    simpa [Complex.normSq_apply, sq] using this
  exact div_pos (by linarith) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm))

private lemma circleMap_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    circleMap 0 1 θ ≠ 1 := by
  intro h0
  have h1 : Complex.exp (θ * I) = 1 := by simpa [circleMap] using h0
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hre : θ = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_one, mul_zero, add_zero, sub_zero, zero_mul] at this
    linarith
  have hk1 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [hθ.1, Real.pi_pos] : (0 : ℝ) < k)
  have hk2 : k < 1 := by exact_mod_cast (by nlinarith [hθ.2, Real.pi_pos] : (k : ℝ) < 1)
  omega

/-- Circle-average $L^1$ bound on `log ‖⟪ψ, saResolvent T (-cot(θ/2) + iδ) ψ⟫_ℂ + I‖`. -/
theorem lintegral_log_norm_resolvent_circle_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (ψ : H) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.log ‖⟪ψ, saResolvent T
          ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) + (δ : ℂ) * I) ψ⟫_ℂ + I‖) ≤
      ENNReal.ofReal (2 * Real.pi * Real.log (‖ψ‖ ^ 2 + 1)) := by
  let g : ℂ → ℂ := fun z ↦ ⟪ψ, saResolvent T (z + (δ : ℂ) * I) ψ⟫_ℂ
  have hg_im : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (g z).im := fun z hz ↦
    im_inner_saResolvent_nonneg hT (by simp; linarith) ψ
  have hg_diff : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ g z := fun z hz ↦ by
    have hne : (z + (δ : ℂ) * I).im ≠ 0 := by simp; linarith
    exact ((hasDerivAt_inner_saResolvent hT hne ψ ψ).comp z
      ((hasDerivAt_id z).add_const ((δ : ℂ) * I))).differentiableAt
  let h : ℂ → ℂ := fun z ↦ I / (g z + I)
  have hh_slit : ∀ z : ℂ, 0 ≤ z.im → h z ∈ slitPlane := fun z hz ↦ by
    have him : 0 ≤ (g z).im := hg_im z hz
    have hden_ne : g z + I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
      linarith
    have hre_pos : 0 < (h z).re := by
      dsimp only [h]
      rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
      have hsq : 0 < Complex.normSq (g z + I) := Complex.normSq_pos.mpr hden_ne
      simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, neg_div, neg_neg,
        Complex.add_im]
      exact div_pos (by linarith) hsq
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  let F : ℂ → ℂ := fun w ↦ if w = 1 then 0 else Complex.log (h (φ w))
  have hF_diff : ∀ w ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ F w := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
    have hne : w ≠ 1 := fun h1 ↦ by subst h1; simp at hw_lt
    have hden : 1 - w ≠ 0 := sub_ne_zero.mpr hne.symm
    have hφ_im : 0 ≤ (φ w).im := (im_cayley_pos hw_lt).le
    have hφ_diff : DifferentiableAt ℂ φ w :=
      ((differentiableAt_const I).mul ((differentiableAt_const 1).add differentiableAt_id)).div
        ((differentiableAt_const 1).sub differentiableAt_id) hden
    have hg_d : DifferentiableAt ℂ (fun u ↦ g (φ u)) w := (hg_diff (φ w) hφ_im).comp w hφ_diff
    have hden_g : g (φ w) + I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
      linarith [hg_im (φ w) hφ_im]
    have hh_d : DifferentiableAt ℂ (fun u ↦ h (φ u)) w :=
      (differentiableAt_const I).div (hg_d.add (differentiableAt_const I)) hden_g
    have hlog_d : DifferentiableAt ℂ (fun u ↦ Complex.log (h (φ u))) w := by
      change DifferentiableAt ℂ (Complex.log ∘ fun u ↦ h (φ u)) w
      exact ((Complex.hasDerivAt_log (hh_slit (φ w) hφ_im)).comp w hh_d.hasDerivAt).differentiableAt
    refine hlog_d.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with u hu
    simp [F, hu]
  have hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1) := by
    intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      rw [ContinuousWithinAt, show F 1 = 0 by simp [F]]
      have hcob : Tendsto (fun u : ℂ ↦ φ u + (δ : ℂ) * I)
          (𝓝[Metric.closedBall 0 1 \ {1}] 1) (cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
        intro M
        have hball : Metric.ball (1 : ℂ) (min (1 / 2) (1 / (max M 0 + δ + 1))) ∈ 𝓝 (1 : ℂ) :=
          Metric.ball_mem_nhds 1 (lt_min (by norm_num) (by positivity))
        filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with u hu ⟨_, hu1⟩
        have hdist : ‖u - 1‖ < min (1 / 2) (1 / (max M 0 + δ + 1)) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hu
        have h1 : ‖1 - u‖ < 1 / 2 := by
          rw [norm_sub_rev]; exact lt_of_lt_of_le hdist (min_le_left _ _)
        have h2 : ‖1 - u‖ < 1 / (max M 0 + δ + 1) := by
          rw [norm_sub_rev]; exact lt_of_lt_of_le hdist (min_le_right _ _)
        have h1u_pos : 0 < ‖1 - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu1))
        have hnorm1u : 1 ≤ ‖1 + u‖ := by
          have := norm_sub_norm_le (2 : ℂ) (1 - u)
          have h2eq : (2 : ℂ) - (1 - u) = 1 + u := by ring
          rw [h2eq] at this
          have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          linarith
        have hφ_ge : max M 0 + δ + 1 ≤ ‖φ u‖ := by
          dsimp only [φ]
          rw [norm_div, norm_mul, Complex.norm_I, one_mul]
          have hinv : max M 0 + δ + 1 < ‖1 - u‖⁻¹ := by
            rw [one_div] at h2
            exact (lt_inv_comm₀ h1u_pos (by positivity : 0 < max M 0 + δ + 1)).mp h2
          calc max M 0 + δ + 1 ≤ ‖1 - u‖⁻¹ := hinv.le
            _ = 1 / ‖1 - u‖ := (one_div _).symm
            _ ≤ ‖1 + u‖ / ‖1 - u‖ := div_le_div_of_nonneg_right hnorm1u h1u_pos.le
        have htri := norm_sub_norm_le (φ u) (-((δ : ℂ) * I))
        rw [sub_neg_eq_add, norm_neg] at htri
        have hnormδ : ‖(δ : ℂ) * I‖ = δ := by simp [abs_of_pos hδ]
        linarith [le_max_left M 0]
      have hg0 : Tendsto (fun u : ℂ ↦ g (φ u)) (𝓝[Metric.closedBall 0 1 \ {1}] 1) (𝓝 0) := by
        have hR := (tendsto_saResolvent_cobounded T).comp hcob
        have hL : Continuous (fun A : H →L[ℂ] H ↦ ⟪ψ, A ψ⟫_ℂ) :=
          (continuous_const (y := ψ)).inner ((ContinuousLinearMap.apply ℂ H ψ).continuous)
        have hcomp := (hL.tendsto 0).comp hR
        simpa only [Function.comp_def, zero_apply, inner_zero_right] using hcomp
      have hh1 : Tendsto (fun u : ℂ ↦ h (φ u)) (𝓝[Metric.closedBall 0 1 \ {1}] 1) (𝓝 1) := by
        have hden : Tendsto (fun u : ℂ ↦ g (φ u) + I) (𝓝[Metric.closedBall 0 1 \ {1}] 1) (𝓝 I) := by
          simpa using hg0.add tendsto_const_nhds
        have hdiv := (tendsto_const_nhds (x := (I : ℂ))).div hden Complex.I_ne_zero
        rw [div_self Complex.I_ne_zero] at hdiv
        exact hdiv
      have hlog0 : Tendsto (fun u : ℂ ↦ Complex.log (h (φ u)))
          (𝓝[Metric.closedBall 0 1 \ {1}] 1) (𝓝 0) := by
        have h1slit : (1 : ℂ) ∈ slitPlane := by simp [Complex.mem_slitPlane_iff]
        have hcomp := (Complex.hasDerivAt_log h1slit).continuousAt.tendsto.comp hh1
        simpa only [Function.comp_def, Complex.log_one] using hcomp
      rw [Metric.tendsto_nhds] at hlog0 ⊢
      intro ε hε
      obtain ⟨U, hUopen, h1U, hUsub⟩ := mem_nhdsWithin.mp (hlog0 ε hε)
      filter_upwards [nhdsWithin_le_nhds (hUopen.mem_nhds h1U), self_mem_nhdsWithin] with u huU huB
      by_cases hu1 : u = 1
      · subst hu1; simp [F, hε]
      · simp only [F, hu1, ↓reduceIte]
        exact hUsub ⟨huU, huB, hu1⟩
    · have hw_le : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
      have hden : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
      have hφ_im : 0 ≤ (φ w).im := im_cayley_nonneg hw_le hw1
      have hφ_c : ContinuousAt φ w :=
        ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
          (continuousAt_const.sub continuousAt_id) hden)
      have hg_c : ContinuousAt (fun u ↦ g (φ u)) w := (hg_diff (φ w) hφ_im).continuousAt.comp hφ_c
      have hden_g : g (φ w) + I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
        linarith [hg_im (φ w) hφ_im]
      have hh_c : ContinuousAt (fun u ↦ h (φ u)) w :=
        continuousAt_const.div (hg_c.add continuousAt_const) hden_g
      have hlog_c : ContinuousAt (fun u ↦ Complex.log (h (φ u))) w :=
        ContinuousAt.comp (g := Complex.log) (f := fun u ↦ h (φ u))
          (Complex.hasDerivAt_log (hh_slit (φ w) hφ_im)).continuousAt hh_c
      refine (hlog_c.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds hw1] with u hu
      simp [F, hu]
  have havg : Real.circleAverage F 0 1 = F 0 :=
    circleAverage_of_differentiable_on_off_countable countable_empty
      (by simpa using hF_cont) (fun w hw ↦ hF_diff w (by simpa using hw.1))
  have hF0 : -(F 0).re = Real.log ‖g I + I‖ := by
    have h0ne : (0 : ℂ) ≠ 1 := zero_ne_one
    have hφ0 : φ 0 = I := by simp [φ]
    have hden : g I + I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
      linarith [hg_im I (by simp)]
    simp only [F, h0ne, ↓reduceIte, hφ0, h, Complex.log_re, norm_div, Complex.norm_I,
      Real.log_div one_ne_zero (norm_ne_zero_iff.mpr hden), Real.log_one, zero_sub, neg_neg]
  have havg_re : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, -(F (circleMap 0 1 θ)).re =
      Real.log ‖g I + I‖ := by
    have h1 := congrArg (fun z : ℂ ↦ -z.re) havg
    rw [hF0, Real.circleAverage_def, Complex.real_smul, Complex.mul_re] at h1
    have hci : IntervalIntegrable (fun θ ↦ F (circleMap 0 1 θ)) volume 0 (2 * Real.pi) :=
      (hF_cont.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦ by
        simp [Metric.mem_closedBall]).intervalIntegrable
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hci
    have hre_eq : (∫ θ in (0 : ℝ)..2 * Real.pi, F (circleMap 0 1 θ)).re =
        ∫ θ in (0 : ℝ)..2 * Real.pi, (F (circleMap 0 1 θ)).re := hre_int.symm
    rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_eq, ← mul_neg,
      ← intervalIntegral.integral_neg] at h1
    exact h1
  have hlog_bound : Real.log ‖g I + I‖ ≤ Real.log (‖ψ‖ ^ 2 + 1) := by
    have h1 : 1 ≤ ‖g I + I‖ := by
      have him := hg_im I (by simp)
      calc (1 : ℝ) ≤ (g I).im + 1 := by linarith
        _ = |(g I + I).im| := by simp [abs_of_nonneg (by linarith : 0 ≤ (g I).im + 1)]
        _ ≤ ‖g I + I‖ := Complex.abs_im_le_norm _
    have hR : ‖saResolvent T (I + (δ : ℂ) * I)‖ ≤ 1 := by
      have him : (I + (δ : ℂ) * I).im ≠ 0 := by simp; linarith
      calc ‖saResolvent T (I + (δ : ℂ) * I)‖ ≤ |(I + (δ : ℂ) * I).im|⁻¹ :=
            norm_saResolvent_le hT him
        _ = (1 + δ)⁻¹ := by simp [abs_of_pos (by linarith : 0 < 1 + δ)]
        _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hgI : ‖g I‖ ≤ ‖ψ‖ ^ 2 := by
      dsimp only [g]
      calc ‖⟪ψ, saResolvent T (I + (δ : ℂ) * I) ψ⟫_ℂ‖
          ≤ ‖ψ‖ * ‖saResolvent T (I + (δ : ℂ) * I) ψ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖saResolvent T (I + (δ : ℂ) * I)‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left ((saResolvent T _).le_opNorm ψ) (norm_nonneg _)
        _ ≤ ‖ψ‖ * (1 * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖ψ‖ ^ 2 := by ring
    exact Real.log_le_log (by linarith)
      ((norm_add_le (g I) I).trans (by rw [Complex.norm_I]; linarith))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hF_eq : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      -(F (circleMap 0 1 θ)).re =
        Real.log ‖g ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) + I‖ := fun θ hθ ↦ by
    set t : ℝ := -(Real.cos (θ / 2) / Real.sin (θ / 2))
    have hne1 : circleMap 0 1 θ ≠ 1 := circleMap_ne_one_of_mem_Ioo hθ
    have hφ_eq : φ (circleMap 0 1 θ) = (t : ℂ) := cayley_circleMap_eq_neg_cot hθ
    have hden : g (t : ℂ) + I ≠ 0 := fun h0 ↦ by
      have him0 := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him0
      have him_nn := hg_im (t : ℂ) (by simp only [Complex.ofReal_im, le_refl])
      linarith
    simp only [F, hne1, ↓reduceIte, hφ_eq, h, Complex.log_re, norm_div, Complex.norm_I,
      Real.log_div one_ne_zero (norm_ne_zero_iff.mpr hden), Real.log_one, zero_sub, neg_neg]
  have hint_eq : ∫ θ in Ioo (0 : ℝ) (2 * Real.pi),
      Real.log ‖g ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) + I‖ =
      2 * Real.pi * Real.log ‖g I + I‖ := by
    have hmul := congrArg (2 * Real.pi * ·) havg_re
    rw [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul] at hmul
    rw [intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo] at hmul
    rw [← hmul]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ (hF_eq θ hθ).symm
  have hnonneg : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      0 ≤ Real.log ‖g ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) + I‖ := fun θ _ ↦ by
    set t : ℝ := -(Real.cos (θ / 2) / Real.sin (θ / 2))
    refine Real.log_nonneg ?_
    have him := hg_im (t : ℂ) (by simp only [Complex.ofReal_im, le_refl])
    calc (1 : ℝ) ≤ (g (t : ℂ)).im + 1 := by linarith
      _ = |(g (t : ℂ) + I).im| := by
          rw [Complex.add_im, Complex.I_im, abs_of_nonneg (by linarith)]
      _ ≤ ‖g (t : ℂ) + I‖ := Complex.abs_im_le_norm _
  have hint_on : IntegrableOn
      (fun θ : ℝ ↦ Real.log ‖g ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) : ℂ) + I‖)
      (Ioo 0 (2 * Real.pi)) volume := by
    have hci : IntervalIntegrable (fun θ ↦ -(F (circleMap 0 1 θ)).re) volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp_continuousOn
        (hF_cont.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦ by
          simp [Metric.mem_closedBall])).neg.intervalIntegrable
    have hioo : IntegrableOn (fun θ ↦ -(F (circleMap 0 1 θ)).re) (Ioo 0 (2 * Real.pi)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le).mp hci
    exact hioo.congr_fun hF_eq measurableSet_Ioo
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg), hint_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlog_bound hpi.le)

/-- Weighted real-line $L^1$ bound on `log ‖⟪ψ, saResolvent T (E + iδ) ψ⟫_ℂ + I‖ / (1 + E^2)`. -/
theorem lintegral_log_norm_resolvent_div_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (ψ : H) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ E : ℝ, ENNReal.ofReal (Real.log ‖⟪ψ, saResolvent T ((E : ℂ) + (δ : ℂ) * I) ψ⟫_ℂ + I‖ /
        (1 + E ^ 2)) ≤
      ENNReal.ofReal (Real.pi * Real.log (‖ψ‖ ^ 2 + 1)) := by
  let φ : ℝ → ℝ := fun E ↦ 2 * Real.arctan E + Real.pi
  have hφ_deriv : ∀ E : ℝ, HasDerivAt φ (2 / (1 + E ^ 2)) E := fun E ↦ by
    have h1 := ((Real.hasDerivAt_arctan E).const_mul 2).add_const Real.pi
    convert h1 using 1; ring
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Real.arctan_injective (by dsimp [φ] at hab; linarith)
  have hφ_img : φ '' univ = Ioo 0 (2 * Real.pi) := by
    ext θ; simp only [mem_image, mem_univ, true_and, mem_Ioo]
    exact ⟨fun ⟨E, hE⟩ ↦ hE ▸ ⟨by linarith [Real.neg_pi_div_two_lt_arctan E],
        by linarith [Real.arctan_lt_pi_div_two E]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Real.tan (θ / 2 - Real.pi / 2), by
        dsimp only [φ]; rw [Real.arctan_tan (by linarith) (by linarith)]; ring⟩⟩
  have hle := lintegral_log_norm_resolvent_circle_le hT ψ hδ
  have heq := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun E _ ↦ (hφ_deriv E).hasDerivWithinAt) hφ_inj.injOn
    (fun θ ↦ ENNReal.ofReal (Real.log ‖⟪ψ, saResolvent T
      ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) + (δ : ℂ) * I) ψ⟫_ℂ + I‖))
  rw [hφ_img, Measure.restrict_univ] at heq
  rw [heq] at hle
  have hmul2 : ENNReal.ofReal 2 * ∫⁻ E : ℝ, ENNReal.ofReal
      (Real.log ‖⟪ψ, saResolvent T ((E : ℂ) + (δ : ℂ) * I) ψ⟫_ℂ + I‖ / (1 + E ^ 2)) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (Real.pi * Real.log (‖ψ‖ ^ 2 + 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ E : ℝ, ENNReal.ofReal 2 * ENNReal.ofReal
            (Real.log ‖⟪ψ, saResolvent T ((E : ℂ) + (δ : ℂ) * I) ψ⟫_ℂ + I‖ / (1 + E ^ 2))
        = ∫⁻ E : ℝ, ENNReal.ofReal (|2 / (1 + E ^ 2)|) * ENNReal.ofReal
            (Real.log ‖⟪ψ, saResolvent T
              ((-(Real.cos (φ E / 2) / Real.sin (φ E / 2)) : ℝ) + (δ : ℂ) * I) ψ⟫_ℂ + I‖) := by
          refine lintegral_congr fun E ↦ ?_
          have hcot : -(Real.cos (φ E / 2) / Real.sin (φ E / 2)) = E := by
            have hhalf : φ E / 2 = Real.arctan E + Real.pi / 2 := by dsimp [φ]; ring
            rw [hhalf, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_div, neg_neg,
              ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
          rw [hcot, abs_of_pos (by positivity : (0 : ℝ) < 2 / (1 + E ^ 2)),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (2 * Real.pi * Real.log (‖ψ‖ ^ 2 + 1)) := hle
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (Real.pi * Real.log (‖ψ‖ ^ 2 + 1)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
    ENNReal.ofReal_ne_top).mp hmul2

/-- **A.e. finite radial `liminf` for Herglotz Cauchy transforms**: for any bounded self-adjoint
operator `T` and vector `ψ`, for Lebesgue-a.e. `E : ℝ`, the sequence
`‖⟪ψ, saResolvent T (E + iε) ψ⟫_ℂ‖` has a finite `liminf` as `ε ↓ 0`. -/
theorem ae_liminf_norm_inner_saResolvent_lt_top {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (ψ : H) :
    ∀ᵐ (E : ℝ) ∂volume, ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioo (0 : ℝ) δ,
      ‖⟪ψ, saResolvent T ((E : ℂ) + (ε : ℂ) * I) ψ⟫_ℂ‖ ≤ M := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun n θ ↦
    ENNReal.ofReal (Real.log ‖⟪ψ, saResolvent T
      ((-(Real.cos (θ / 2) / Real.sin (θ / 2)) : ℝ) +
        ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) ψ⟫_ℂ + I‖)
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ by
    have hδ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hcont : Continuous (fun t : ℝ ↦
        ⟪ψ, saResolvent T ((t : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) ψ⟫_ℂ) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hne : ((t : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I).im ≠ 0 := by
        simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        exact hδ.ne'
      exact (hasDerivAt_inner_saResolvent hT hne ψ ψ).continuousAt.comp
        (f := fun s : ℝ ↦ (s : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) (by fun_prop)
    have hcot : Measurable (fun θ : ℝ ↦ -(Real.cos (θ / 2) / Real.sin (θ / 2))) := by fun_prop
    exact ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp (continuous_norm.measurable.comp
        ((hcont.measurable.comp hcot).add measurable_const)))
  have hfatou : ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), liminf (fun n ↦ f n θ) atTop ≤
      ENNReal.ofReal (2 * Real.pi * Real.log (‖ψ‖ ^ 2 + 1)) := by
    refine (lintegral_liminf_le hf_meas).trans ?_
    refine liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (lintegral_log_norm_resolvent_circle_le hT ψ (by positivity))
  let φ : ℝ → ℝ := fun E ↦ 2 * Real.arctan E + Real.pi
  have hφ_deriv : ∀ E : ℝ, HasDerivAt φ (2 / (1 + E ^ 2)) E := fun E ↦ by
    have h1 := ((Real.hasDerivAt_arctan E).const_mul 2).add_const Real.pi
    convert h1 using 1
    ring
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Real.arctan_injective (by dsimp [φ] at hab; linarith)
  have hφ_img : φ '' univ = Ioo 0 (2 * Real.pi) := by
    ext θ
    simp only [mem_image, mem_univ, true_and, mem_Ioo]
    constructor
    · rintro ⟨E, rfl⟩
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan E],
        by linarith [Real.arctan_lt_pi_div_two E]⟩
    · intro ⟨h1, h2⟩
      refine ⟨Real.tan (θ / 2 - Real.pi / 2), ?_⟩
      dsimp only [φ]
      rw [Real.arctan_tan (by linarith) (by linarith)]
      ring
  have hjac : ∫⁻ E : ℝ, ENNReal.ofReal (|2 / (1 + E ^ 2)|) *
      liminf (fun n ↦ f n (φ E)) atTop < ∞ := by
    have heq := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun E _ ↦ (hφ_deriv E).hasDerivWithinAt) hφ_inj.injOn
      (fun θ ↦ liminf (fun n ↦ f n θ) atTop)
    rw [hφ_img, Measure.restrict_univ] at heq
    rw [← heq]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hmeas_g : Measurable (fun E : ℝ ↦ ENNReal.ofReal (|2 / (1 + E ^ 2)|) *
      liminf (fun n ↦ f n (φ E)) atTop) := by
    have hφm : Measurable φ := by fun_prop
    exact (by fun_prop : Measurable fun E : ℝ ↦ ENNReal.ofReal (|2 / (1 + E ^ 2)|)).mul
      (Measurable.liminf fun n ↦ (hf_meas n).comp hφm)
  have hae_fin : ∀ᵐ E ∂volume, ENNReal.ofReal (|2 / (1 + E ^ 2)|) *
      liminf (fun n ↦ f n (φ E)) atTop < ∞ := ae_lt_top hmeas_g hjac.ne
  filter_upwards [hae_fin] with E hEfin
  have hjac_pos : 0 < ENNReal.ofReal (|2 / (1 + E ^ 2)|) :=
    ENNReal.ofReal_pos.mpr (abs_pos.mpr (by positivity))
  have hlim_lt : liminf (fun n ↦ f n (φ E)) atTop < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hjac_pos.ne'] at hEfin
    exact lt_irrefl ∞ hEfin
  have hcot_φ : -(Real.cos (φ E / 2) / Real.sin (φ E / 2)) = E := by
    have hhalf : φ E / 2 = Real.arctan E + Real.pi / 2 := by dsimp [φ]; ring
    rw [hhalf, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_div, neg_neg,
      ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  let L : ℝ := (liminf (fun n ↦ f n (φ E)) atTop).toReal + 1
  have hltL : liminf (fun n ↦ f n (φ E)) atTop < ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_toReal hlim_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hfreq : ∃ᶠ n in atTop, f n (φ E) < ENNReal.ofReal L :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hltL
  refine ⟨Real.exp L + 1, fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hnN, hnlt⟩ := hfreq N
  refine ⟨((n : ℝ) + 1)⁻¹, ⟨by positivity, ?_⟩, ?_⟩
  · have hgt : δ⁻¹ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      linarith
    exact (inv_lt_comm₀ hδ (by positivity)).mp hgt
  · dsimp only [f] at hnlt
    rw [hcot_φ] at hnlt
    have hlog_lt : Real.log ‖⟪ψ, saResolvent T ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) ψ⟫_ℂ +
        I‖ < L := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hnlt
    have hnorm_pos :
        0 < ‖⟪ψ, saResolvent T ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) ψ⟫_ℂ + I‖ := by
      have him := im_inner_saResolvent_nonneg hT
        (by
          simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
          positivity : 0 < ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I).im) ψ
      have hge1 :
          1 ≤ ‖⟪ψ, saResolvent T ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) ψ⟫_ℂ + I‖ := by
        calc (1 : ℝ) ≤ (⟪ψ, saResolvent T _ ψ⟫_ℂ).im + 1 := by linarith
          _ = |(⟪ψ, saResolvent T _ ψ⟫_ℂ + I).im| := by
              rw [Complex.add_im, Complex.I_im, abs_of_nonneg (by linarith)]
          _ ≤ ‖⟪ψ, saResolvent T _ ψ⟫_ℂ + I‖ := Complex.abs_im_le_norm _
      linarith
    have hnorm_le :
        ‖⟪ψ, saResolvent T ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) ψ⟫_ℂ + I‖ ≤
        Real.exp L := by
      rw [← Real.exp_log hnorm_pos]
      exact Real.exp_le_exp.mpr hlog_lt.le
    have htri := norm_sub_le
      (⟪ψ, saResolvent T ((E : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) ψ⟫_ℂ + I) I
    rw [add_sub_cancel_right, Complex.norm_I] at htri
    linarith

/-- Moment identity `∫ t, t^k ∂((T.realSpectralPVM hT).diag ψ) = (⟪ψ, (T^k) ψ⟫_ℂ).re`. -/
theorem integral_pow_realSpectralPVM_diag {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (ψ : H) (k : ℕ) :
    ∫ t : ℝ, t ^ k ∂((T.realSpectralPVM hT).diag ψ) = (⟪ψ, (T ^ k) ψ⟫_ℂ).re := by
  have := hT.isStarNormal
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  have hcont_pow : Continuous (fun t : ℝ ↦ (t : ℂ) ^ k) := by fun_prop
  have hC : ∫ t : ℝ, (t : ℂ) ^ k ∂((T.realSpectralPVM hT).diag ψ) = ⟪ψ, (T ^ k) ψ⟫_ℂ := by
    rw [T.realSpectralPVM_diag hT ψ,
      integral_map hκ.aemeasurable hcont_pow.aestronglyMeasurable]
    have hcongr : (fun w : spectrum ℂ T ↦ ((w : ℂ).re : ℂ) ^ k) =
        fun w : spectrum ℂ T ↦ (w : ℂ) ^ k := by
      ext w; rw [← hT.mem_spectrum_eq_re w.property]
    rw [hcongr, T.integral_diagMeasure_eq_inner_cfc ψ (fun w : ℂ ↦ w ^ k)
      (continuousOn_id.pow k), cfc_pow_id (R := ℂ) T k]
  have hint : Integrable (fun t : ℝ ↦ (t : ℂ) ^ k) ((T.realSpectralPVM hT).diag ψ) := by
    rw [T.realSpectralPVM_diag hT ψ,
      integrable_map_measure hcont_pow.aestronglyMeasurable hκ.aemeasurable]
    exact (hcont_pow.comp
      (Complex.continuous_re.comp continuous_subtypeVal)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [hC] at hre
  simpa only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using hre

/-- Support bound for `(T.realSpectralPVM hT).diag ψ` in `[-C, C]` whenever `‖T‖ ≤ C`. -/
lemma realSpectralPVM_diag_compl_Icc_eq_zero {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {C : ℝ} (hC : ‖T‖ ≤ C) (ψ : H) :
    ((T.realSpectralPVM hT).diag ψ) (Icc (-C) C)ᶜ = 0 := by
  have := hT.isStarNormal
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  rw [T.realSpectralPVM_diag hT ψ, Measure.map_apply hκ measurableSet_Icc.compl]
  have hempty : (fun w : spectrum ℂ T ↦ (w : ℂ).re) ⁻¹' (Icc (-C) C)ᶜ = ∅ := by
    ext w
    simp only [mem_preimage, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false, not_not]
    by_cases hH : Nontrivial H
    · exact abs_le.mp ((Complex.abs_re_le_norm (w : ℂ)).trans
        ((spectrum.norm_le_norm_of_mem w.property).trans hC))
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
      exact False.elim (by simpa [spectrum.of_subsingleton] using w.property)
  rw [hempty, measure_empty]

/-- Weak convergence of spectral measures under strong operator convergence with uniform norm
bound. -/
theorem weak_tendsto_realSpectralPVM_diag_of_strong {T_seq : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (hTn : ∀ n, IsSelfAdjoint (T_seq n)) (hT : IsSelfAdjoint T)
    {C : ℝ} (hbn : ∀ n, ‖T_seq n‖ ≤ C) (hb : ‖T‖ ≤ C)
    (hstrong : ∀ φ : H, Tendsto (fun n ↦ T_seq n φ) atTop (𝓝 (T φ))) (ψ : H)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ) :
    Tendsto (fun n ↦ ∫ t, φ t ∂((T_seq n |>.realSpectralPVM (hTn n)).diag ψ))
      atTop (𝓝 (∫ t, φ t ∂((T.realSpectralPVM hT).diag ψ))) := by
  have hpow : ∀ k : ℕ, ∀ v : H, Tendsto (fun n ↦ (T_seq n ^ k) v) atTop (𝓝 ((T ^ k) v)) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      have h1 : Tendsto (fun n ↦ T_seq n ((T ^ k) v)) atTop (𝓝 (T ((T ^ k) v))) :=
        hstrong ((T ^ k) v)
      have h2 : Tendsto (fun n ↦ T_seq n ((T_seq n ^ k) v - (T ^ k) v)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdiff : Tendsto (fun n ↦ ‖(T_seq n ^ k) v - (T ^ k) v‖) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (sub_self ((T ^ k) v) ▸ (ih v).sub_const _)
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ((T_seq n).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hbn n) (norm_nonneg _)))
          (by simpa using hdiff.const_mul C)
      have hadd := h2.add h1
      rw [zero_add] at hadd
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      refine hadd.congr fun n ↦ ?_
      rw [map_sub, sub_add_cancel, pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
  have hpoly : ∀ p : Polynomial ℝ,
      Tendsto (fun n ↦ ∫ t, p.eval t ∂((T_seq n |>.realSpectralPVM (hTn n)).diag ψ))
        atTop (𝓝 (∫ t, p.eval t ∂((T.realSpectralPVM hT).diag ψ))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hint_poly : ∀ (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (r : Polynomial ℝ),
          Integrable (fun t ↦ r.eval t) ((S.realSpectralPVM hS).diag ψ) := fun S hS r ↦ by
        have hnull := realSpectralPVM_diag_compl_Icc_eq_zero hS (le_max_right C ‖S‖) ψ
        obtain ⟨B, hB⟩ :=
          (isCompact_Icc (a := -max C ‖S‖) (b := max C ‖S‖)).exists_bound_of_continuousOn
            r.continuous.continuousOn
        refine Integrable.of_bound r.continuous.aestronglyMeasurable B ?_
        have hae : ∀ᵐ t ∂((S.realSpectralPVM hS).diag ψ), t ∈ Icc (-max C ‖S‖) (max C ‖S‖) := by
          rw [ae_iff]; exact hnull
        filter_upwards [hae] with t ht
        exact hB t ht
      have hsum := ihp.add ihq
      refine hsum.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans ?_
      · rw [← integral_add (hint_poly _ _ p) (hint_poly _ _ q)]
        simp [Polynomial.eval_add]
      · rw [← integral_add (hint_poly _ _ p) (hint_poly _ _ q)]
        simp [Polynomial.eval_add]
    | monomial k a =>
      simp only [Polynomial.eval_monomial, integral_const_mul,
        integral_pow_realSpectralPVM_diag]
      refine Tendsto.const_mul a ?_
      have hinner : Tendsto (fun n ↦ ⟪ψ, (T_seq n ^ k) ψ⟫_ℂ) atTop (𝓝 ⟪ψ, (T ^ k) ψ⟫_ℂ) :=
        ((continuous_const (y := ψ)).inner continuous_id).tendsto _ |>.comp (hpow k ψ)
      exact (Complex.continuous_re.tendsto _).comp hinner
  have hmass : ∀ (S : H →L[ℂ] H) (hS : IsSelfAdjoint S),
      (((S.realSpectralPVM hS).diag ψ).real univ) = ‖ψ‖ ^ 2 := fun S hS ↦ by
    have := hS.isStarNormal
    have hκ : Measurable (fun w : spectrum ℂ S ↦ (w : ℂ).re) :=
      Complex.continuous_re.measurable.comp measurable_subtypeVal
    rw [Measure.real_def, S.realSpectralPVM_diag hS ψ,
      Measure.map_apply hκ MeasurableSet.univ, preimage_univ, S.diagMeasure_univ ψ,
      ENNReal.toReal_pow, toReal_eNorm]
  have hint_cont : ∀ (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hSb : ‖S‖ ≤ C)
      (g : ℝ → ℝ), Continuous g → Integrable g ((S.realSpectralPVM hS).diag ψ) :=
    fun S hS hSb g hg ↦ by
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
        hg.continuousOn
      refine Integrable.of_bound hg.aestronglyMeasurable B ?_
      have hae : ∀ᵐ t ∂((S.realSpectralPVM hS).diag ψ), t ∈ Icc (-C) C := by
        rw [ae_iff]; exact realSpectralPVM_diag_compl_Icc_eq_zero hS hSb ψ
      filter_upwards [hae] with t ht
      exact hB t ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (3 * (‖ψ‖ ^ 2 + 1))
  have hη : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-C) C φ hφ_cont.continuousOn η hη
  have hdiff_bound : ∀ (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hSb : ‖S‖ ≤ C),
      |(∫ t, p.eval t ∂((S.realSpectralPVM hS).diag ψ)) -
        (∫ t, φ t ∂((S.realSpectralPVM hS).diag ψ))| ≤ η * ‖ψ‖ ^ 2 := fun S hS hSb ↦ by
    rw [← integral_sub (hint_cont S hS hSb _ p.continuous) (hint_cont S hS hSb φ hφ_cont)]
    have hae : ∀ᵐ t ∂((S.realSpectralPVM hS).diag ψ), t ∈ Icc (-C) C := by
      rw [ae_iff]; exact realSpectralPVM_diag_compl_Icc_eq_zero hS hSb ψ
    calc |∫ t, (p.eval t - φ t) ∂((S.realSpectralPVM hS).diag ψ)|
        ≤ ∫ t, |p.eval t - φ t| ∂((S.realSpectralPVM hS).diag ψ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, η ∂((S.realSpectralPVM hS).diag ψ) :=
          integral_mono_ae ((hint_cont S hS hSb _ p.continuous).sub
            (hint_cont S hS hSb φ hφ_cont)).abs (integrable_const η)
            (by filter_upwards [hae] with t ht; exact (hp t ht).le)
      _ = η * ‖ψ‖ ^ 2 := by rw [integral_const, smul_eq_mul, hmass S hS, mul_comm]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hpoly p)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := hdiff_bound (T_seq n) (hTn n) (hbn n)
  rw [abs_sub_comm] at h1
  have h2 := hdiff_bound T hT hb
  have h3 := hN n hn
  rw [Real.dist_eq] at h3
  have hη_le : η * ‖ψ‖ ^ 2 < ε / 3 := by
    have hlt : ‖ψ‖ ^ 2 < ‖ψ‖ ^ 2 + 1 := by linarith
    calc η * ‖ψ‖ ^ 2 < η * (‖ψ‖ ^ 2 + 1) := mul_lt_mul_of_pos_left hlt hη
      _ = ε / 3 := by dsimp [η]; field_simp [show (0 : ℝ) < ‖ψ‖ ^ 2 + 1 by positivity]
  have htri := abs_sub_le (∫ t, φ t ∂((T_seq n |>.realSpectralPVM (hTn n)).diag ψ))
    (∫ t, p.eval t ∂((T_seq n |>.realSpectralPVM (hTn n)).diag ψ))
    (∫ t, φ t ∂((T.realSpectralPVM hT).diag ψ))
  have htri2 := abs_sub_le (∫ t, p.eval t ∂((T_seq n |>.realSpectralPVM (hTn n)).diag ψ))
    (∫ t, p.eval t ∂((T.realSpectralPVM hT).diag ψ))
    (∫ t, φ t ∂((T.realSpectralPVM hT).diag ψ))
  linarith

end SelfAdjointResolvent

end Dynamics
