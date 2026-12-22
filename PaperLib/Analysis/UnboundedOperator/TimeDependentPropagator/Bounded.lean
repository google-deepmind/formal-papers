/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.ODE.Propagator

import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bounded Propagator Complements and Reference Inverse Square Roots

This module develops:
1. **Complements to `TauCeti.propagator`**: the pointwise backward operator-norm derivative
   `TauCeti.hasDerivAt_propagator_right` for continuous coefficients, together with adjoint
   reversal, inner-product preservation, and isometricity (`TauCeti.propagator_adjoint`,
   `TauCeti.inner_propagator`, `TauCeti.norm_propagator_apply`) for skew-adjoint integrable
   generator families. (The bounded time-dependent propagator definition, joint continuity,
   forward derivative, Volterra integral equation, trajectory uniqueness, Chapman–Kolmogorov law,
   and Duhamel perturbation formula are provided directly by `TauCeti.Analysis.ODE.Propagator` and
   `TauCeti.Analysis.ODE.VariationOfConstants`.)
2. **Reference operator half-powers and inverse square roots** `LinearPMap.refFormHalf` and
   `LinearPMap.refInvSqrt` for `A = T₀ + 1` with `T₀` nonnegative self-adjoint, together with
   spectral-shift identities, contraction and positivity bounds, left/right inverse relations,
   coercivity, form-dual interpolation, and the Riesz–adjoint domain criterion.

## Main declarations

* **Propagator complements:** `TauCeti.hasDerivAt_propagator_right`,
  `TauCeti.propagator_adjoint`, `TauCeti.inner_propagator`, `TauCeti.norm_propagator_apply`.
* **Reference operator:** `LinearPMap.isSelfAdjoint_real_smul_one`, `LinearPMap.refFormHalf`,
  `LinearPMap.refFormHalf_def`, `LinearPMap.spectralPVM_eq_realSpectralPVM`,
  `LinearPMap.spectralPVM_addBounded_real_one`, `LinearPMap.spectralPVM_ae_one_le_addBounded`,
  `LinearPMap.invSqrtOneSymbol`, `LinearPMap.invSqrtOneSymbol_apply`, `LinearPMap.refInvSqrt`,
  `LinearPMap.refInvSqrt_def`, `LinearPMap.isSelfAdjoint_refInvSqrt`,
  `LinearPMap.refInvSqrt_nonneg`, `LinearPMap.norm_refInvSqrt_le_one`,
  `LinearPMap.refInvSqrt_mem_rpow_half_domain`, `LinearPMap.rpow_half_refInvSqrt_apply`,
  `LinearPMap.refInvSqrt_rpow_half_apply`, `LinearPMap.norm_le_norm_rpow_half`,
  `LinearPMap.norm_sq_le_norm_refInvSqrt_mul_rpow_half`,
  `LinearPMap.mem_rpow_half_domain_of_inner_le`.

## References

* Jingxuan Zhang, *Spectral localization estimates for abstract linear Schrödinger equations*,
  arXiv:2409.10873 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal Interval

namespace TauCeti

section BoundedPropagator

open _root_.intervalIntegral

/-- **The derivative in the initial time, for a continuous coefficient.** If `P` is continuous,
`s ↦ N_P(t, s)` has derivative `-(N_P(t, s) ∘L P s)` at every time `s`. -/
theorem hasDerivAt_propagator_right {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {P : ℝ → E →L[𝕜] E} (hP : Continuous P) (t s : ℝ) :
    HasDerivAt (fun σ ↦ propagator P t σ) (-(propagator P t s ∘L P s)) s := by
  set a := min s t - 1
  set b := max s t + 1
  have hPi : IntegrableOn P (Icc a b) := hP.integrableOn_Icc
  have hs : s ∈ Ioo a b :=
    ⟨(sub_one_lt _).trans_le (min_le_left s t), (le_max_left s t).trans_lt (lt_add_one _)⟩
  have ht : t ∈ Ioo a b :=
    ⟨(sub_one_lt _).trans_le (min_le_right s t), (le_max_right s t).trans_lt (lt_add_one _)⟩
  have hc : ContinuousOn (fun r ↦ propagator P t r ∘L P r) (Icc a b) :=
    (continuousOn_propagator_right hPi (Ioo_subset_Icc_self ht)).clm_comp hP.continuousOn
  have hst : uIcc s t ⊆ Icc a b :=
    uIcc_subset_Icc (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
  have hd := integral_hasDerivAt_left (hc.mono hst).intervalIntegrable
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hc.continuousAt (Icc_mem_nhds hs.1 hs.2))
  refine (hd.const_add 1).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ using
    propagator_eq_one_add_integral_right hPi (Ioo_subset_Icc_self hσ) (Ioo_subset_Icc_self ht)

/-- **Adjoint reversal for skew-adjoint generators.** If `P` is integrable on `[a, b]` and
almost everywhere skew-adjoint (`(P u).adjoint = -P u`) on `[a, b]`, then
`(N_P(t, s)).adjoint = N_P(s, t)` for `s, t ∈ [a, b]`. -/
theorem propagator_adjoint {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    {P : ℝ → H →L[𝕜] H} {a b s t : ℝ} (hP : IntegrableOn P (Icc a b))
    (hskew : ∀ᵐ u ∂volume.restrict (Icc a b), (P u).adjoint = -P u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (propagator P t s).adjoint = propagator P s t := by
  let N : ℝ → H →L[𝕜] H := fun r ↦ (propagator P t r).adjoint
  let adjEquiv : (H →L[𝕜] H) ≃L[ℝ] (H →L[𝕜] H) :=
    { toLinearEquiv :=
        { toFun := fun A ↦ A.adjoint
          invFun := fun A ↦ A.adjoint
          left_inv := fun A ↦ by simp
          right_inv := fun A ↦ by simp
          map_add' := fun A B ↦ map_add ContinuousLinearMap.adjoint A B
          map_smul' := fun r A ↦ by
            simp only [RingHom.id_apply, ← algebraMap_smul 𝕜 r A, map_smulₛₗ,
              RCLike.conj_ofReal]
            exact algebraMap_smul 𝕜 r A.adjoint }
      continuous_toFun := by
        simpa only [← ContinuousLinearMap.star_eq_adjoint] using continuous_star
      continuous_invFun := by
        simpa only [← ContinuousLinearMap.star_eq_adjoint] using continuous_star }
  have hN_cont : ContinuousOn N (Icc a b) :=
    adjEquiv.continuous.comp_continuousOn (continuousOn_propagator_right hP ht)
  have hN_eq : ∀ r ∈ Icc a b, N r = 1 + ∫ u in t..r, P u ∘L N u := fun r hr ↦ by
    have hback := propagator_eq_one_add_integral_right hP hr ht
    rw [_root_.intervalIntegral.integral_symm t r, ← sub_eq_add_neg] at hback
    have hadj : N r = 1 - ∫ u in t..r, (propagator P t u ∘L P u).adjoint := by
      change adjEquiv (propagator P t r) = _
      rw [hback, map_sub, ← ContinuousLinearEquiv.intervalIntegral_comp_comm]
      congr 1
      change (1 : H →L[𝕜] H).adjoint = 1
      rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
    have hae : ∀ᵐ u ∂volume, u ∈ uIoc t r →
        (propagator P t u ∘L P u).adjoint = -(P u ∘L N u) := by
      have hsub : uIoc t r ⊆ Icc a b := Ioc_subset_Icc_self.trans (uIcc_subset_Icc ht hr)
      rw [← ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hskew] with u hu
      rw [ContinuousLinearMap.adjoint_comp, hu, ContinuousLinearMap.neg_comp]
    rw [hadj, _root_.intervalIntegral.integral_congr_ae hae, _root_.intervalIntegral.integral_neg,
      sub_neg_eq_add]
  exact (propagator_eq_of_forall_mem_Icc hP ht hs hN_cont hN_eq).symm

/-- Inner-product preservation for the propagator of a skew-adjoint generator family. -/
theorem inner_propagator {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    {P : ℝ → H →L[𝕜] H} {a b s t : ℝ} (hP : IntegrableOn P (Icc a b))
    (hskew : ∀ᵐ u ∂volume.restrict (Icc a b), (P u).adjoint = -P u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x y : H) :
    ⟪propagator P t s x, propagator P t s y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, propagator_adjoint hP hskew hs ht,
    ← ContinuousLinearMap.comp_apply, propagator_comp_propagator hP ht hs hs,
    propagator_self, one_apply_eq_self]

/-- Isometricity of the propagator of a skew-adjoint generator family. -/
theorem norm_propagator_apply {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    {P : ℝ → H →L[𝕜] H} {a b s t : ℝ} (hP : IntegrableOn P (Icc a b))
    (hskew : ∀ᵐ u ∂volume.restrict (Icc a b), (P u).adjoint = -P u)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : H) :
    ‖propagator P t s x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h := congrArg RCLike.re (inner_propagator hP hskew hs ht x x)
  rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h

end BoundedPropagator

end TauCeti

namespace LinearPMap

/-! ### Reference operator inverse square root and interpolation -/

section ReferenceOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real scalar multiples of the identity operator `(μ : ℂ) • 1` are self-adjoint. -/
theorem isSelfAdjoint_real_smul_one (μ : ℝ) :
    _root_.IsSelfAdjoint ((μ : ℂ) • (1 : H →L[ℂ] H)) :=
  (show _root_.IsSelfAdjoint (μ : ℂ) by change star (μ : ℂ) = _; simp).smul
    (_root_.IsSelfAdjoint.one (H →L[ℂ] H))

/-- The reference half-power `A^{1/2} = (T₀ + 1)^{1/2}` of a nonnegative self-adjoint `T₀`, whose
domain `Q = (refFormHalf T₀ hT₀ hT₀_nn).domain` is the reference form domain. -/
def refFormHalf (T₀ : H →ₗ.[ℂ] H) (hT₀ : IsSelfAdjoint T₀) (hT₀_nn : T₀.IsNonnegative) :
    H →ₗ.[ℂ] H :=
  (T₀.addBounded 1).rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
    (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)

theorem refFormHalf_def (T₀ : H →ₗ.[ℂ] H) (hT₀ : IsSelfAdjoint T₀) (hT₀_nn : T₀.IsNonnegative) :
    refFormHalf T₀ hT₀ hT₀_nn = (T₀.addBounded 1).rpow
      (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
      (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2) := rfl

/-- The Cayley-defined spectral measure `spectralPVM` coincides with `realSpectralPVM`. -/
theorem spectralPVM_eq_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.spectralPVM hA = A.realSpectralPVM hA := by
  have hz : (-Complex.I).im ≠ 0 := by simp
  refine eq_realSpectralPVM_of_integral_resolvent hA (hz := hz) ?_
  rw [← spectralPVM_resolvent hA hz]; congr 1; ext r; simp

/-- Shifting a self-adjoint operator by `(μ : ℂ) • 1` translates its spectral measure by `μ`. -/
theorem spectralPVM_addBounded_real_one {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (μ : ℝ)
    (hS : IsSelfAdjoint (A.addBounded ((μ : ℂ) • 1))) :
    (A.addBounded ((μ : ℂ) • 1)).spectralPVM hS =
      (A.spectralPVM hA).map (· + μ) (measurable_id.add_const μ) := by
  have hz : (-Complex.I).im ≠ 0 := by simp
  have hz' : (-Complex.I - (μ : ℂ)).im ≠ 0 := by simp
  have hz_res : -Complex.I - (μ : ℂ) ∈ A.continuousResolventSet :=
    hA.mem_continuousResolventSet_of_im_ne_zero hz'
  rw [spectralPVM_eq_realSpectralPVM hS, spectralPVM_eq_realSpectralPVM hA]
  symm; refine eq_realSpectralPVM_of_integral_resolvent hS (hz := hz) ?_
  have hres_eq : (A.addBounded ((μ : ℂ) • 1)).resolvent (-Complex.I) =
      A.resolvent (-Complex.I - (μ : ℂ)) := by
    refine resolvent_eq_of_isResolventAt ⟨fun y ↦ by
      rw [addBounded_domain]; exact resolvent_mem_domain hz_res y, fun y ↦ ?_, fun x ↦ ?_⟩
    · have hs := smul_sub_apply_resolvent hz_res y
      rw [addBounded_apply]; simp only [_root_.smul_apply, one_apply_eq_self]
      rw [sub_smul] at hs; linear_combination (norm := module) hs
    · have hs :=
        resolvent_smul_sub_apply hz_res ⟨(x : H), (addBounded_domain A _) ▸ x.property⟩
      rw [addBounded_apply]; simp only [_root_.smul_apply, one_apply_eq_self]
      convert hs using 2; module
  rw [hres_eq, resolvent_eq_integral_realSpectralPVM hA hz', ProjValMeasure.integral_map]
  congr 1; ext r; simp [sub_sub, add_comm]

/-- For nonnegative self-adjoint `T₀`, the spectral measure of `T₀ + 1` is supported on `[1, ∞)`. -/
theorem spectralPVM_ae_one_le_addBounded {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) :
    ∀ᶠ r in ((T₀.addBounded 1).spectralPVM
      (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))).ae, 1 ≤ r := by
  set A := T₀.addBounded 1; set hA := isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _)
  have hmap : A.spectralPVM hA = (T₀.spectralPVM hT₀).map (· + 1) (measurable_id.add_const 1) :=
    (show ∀ (B : H →ₗ.[ℂ] H) (_ : B = T₀.addBounded (((1 : ℝ) : ℂ) • 1)) (hB : IsSelfAdjoint B),
      B.spectralPVM hB = _ by rintro _ rfl hB; exact spectralPVM_addBounded_real_one hT₀ 1 hB)
      A (by simp [A, one_smul]) hA
  have hproj : (A.spectralPVM hA).proj (Iio 1) measurableSet_Iio = 0 := by
    rw [hmap, ProjValMeasure.map_proj, ProjValMeasure.proj_congr _
      (show (· + (1 : ℝ)) ⁻¹' Iio (1 : ℝ) = Iio 0 by ext r; simp) _ measurableSet_Iio]
    exact hT₀_nn.spectralPVM_proj_Iio_zero hT₀
  have hmem := ((A.spectralPVM hA).proj_eq_zero_iff_compl_mem_ae (Iio 1) measurableSet_Iio).1 hproj
  rwa [compl_Iio] at hmem

/-- Bounded Borel symbol `λ ↦ ((max λ 1) ^ (-1/2) : ℂ)` of the inverse square root of `A ≥ 1`. -/
def invSqrtOneSymbol : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (((max r 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_id.max measurable_const).pow_const (-(1 / 2 : ℝ))))
    ⟨1, zero_le_one, fun r ↦ by
      rw [Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [le_max_right r 1]) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_right r 1) (by norm_num)⟩

@[simp] theorem invSqrtOneSymbol_apply (r : ℝ) :
    invSqrtOneSymbol r = (((max r 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- The **bounded positive inverse square root** `R_A = (T₀ + 1)^{-1/2} : H →L[ℂ] H` of the
strictly positive reference operator `A = T₀.addBounded 1`. -/
def refInvSqrt (T₀ : H →ₗ.[ℂ] H) (hT₀ : IsSelfAdjoint T₀) : H →L[ℂ] H :=
  ((T₀.addBounded 1).spectralPVM
    (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))).integral invSqrtOneSymbol

theorem refInvSqrt_def (T₀ : H →ₗ.[ℂ] H) (hT₀ : IsSelfAdjoint T₀) :
    refInvSqrt T₀ hT₀ = ((T₀.addBounded 1).spectralPVM
      (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))).integral invSqrtOneSymbol := rfl

/-- `refInvSqrt T₀ hT₀` is self-adjoint. -/
theorem isSelfAdjoint_refInvSqrt {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀) :
    _root_.IsSelfAdjoint (refInvSqrt T₀ hT₀) := by
  change star (refInvSqrt T₀ hT₀) = refInvSqrt T₀ hT₀
  rw [refInvSqrt_def, ← map_star]; congr 1; ext r; simp

/-- `refInvSqrt T₀ hT₀` is a positive bounded operator (`0 ≤ R_A`). -/
theorem refInvSqrt_nonneg {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀) :
    0 ≤ refInvSqrt T₀ hT₀ := by
  have hsa := isSelfAdjoint_refInvSqrt hT₀
  set P := (T₀.addBounded 1).spectralPVM (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  have hsym : ⟪refInvSqrt T₀ hT₀ x, x⟫_ℂ = ⟪x, refInvSqrt T₀ hT₀ x⟫_ℂ := hsa.isSymmetric x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsym, refInvSqrt_def,
    ← P.integral_diag_eq_inner_integral invSqrtOneSymbol x, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (invSqrtOneSymbol.integrable _)]
  exact integral_nonneg fun r ↦ by
    simpa using Real.rpow_nonneg (by linarith [le_max_right r 1]) (-(1 / 2 : ℝ))

/-- `refInvSqrt T₀ hT₀` is a contraction (`‖R_A‖ ≤ 1`). -/
theorem norm_refInvSqrt_le_one {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀) :
    ‖refInvSqrt T₀ hT₀‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  set P := (T₀.addBounded 1).spectralPVM (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
  rw [refInvSqrt_def, P.norm_sq_integral_apply]
  refine (integral_mono
    (Integrable.of_bound ((invSqrtOneSymbol.measurable.norm).pow_const 2).aestronglyMeasurable
      (‖invSqrtOneSymbol‖ ^ 2) (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (invSqrtOneSymbol.norm_coe_le_norm r) 2))
    (integrable_const 1) fun r ↦ ?_).trans_eq ?_
  · have hnn : 0 ≤ (max r 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [le_max_right r 1]) _
    have hle1 := Real.rpow_le_one_of_one_le_of_nonpos (le_max_right r 1)
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rw [invSqrtOneSymbol_apply, Complex.norm_real, Real.norm_of_nonneg hnn]; nlinarith
  · rw [integral_const, smul_eq_mul, mul_one, measureReal_def, P.diag_univ, ENNReal.toReal_pow,
      toReal_eNorm]

/-- Every vector in the range of `refInvSqrt` belongs to the form domain `dom(A^{1/2})`. -/
theorem refInvSqrt_mem_rpow_half_domain {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) (x : H) :
    refInvSqrt T₀ hT₀ x ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain := by
  set P := (T₀.addBounded 1).spectralPVM (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
  rw [refFormHalf_def, mem_rpow_domain_iff, refInvSqrt_def, P.diag_integral_apply]
  have h1 : Integrable (fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2 * ‖invSqrtOneSymbol r‖ ^ 2)
      (P.diag x) := by
    refine Integrable.of_bound
      (((measurable_max_zero_rpow (1 / 2)).pow_const 2).mul
        ((invSqrtOneSymbol.measurable.norm).pow_const 2)).aestronglyMeasurable 1 ?_
    filter_upwards [P.ae_diag_of_ae x (spectralPVM_ae_one_le_addBounded hT₀ hT₀_nn)] with r hr
    have hr0 : 0 ≤ r := by linarith
    have hr_pos : 0 < r := by linarith
    have hval : ((max r 0) ^ (1 / 2 : ℝ)) ^ 2 * ‖invSqrtOneSymbol r‖ ^ 2 = 1 := by
      rw [invSqrtOneSymbol_apply, max_eq_left hr, max_eq_left hr0, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr0 _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr0, ← Real.rpow_mul hr0]
      norm_num; rw [Real.rpow_neg_one, mul_inv_cancel₀ hr_pos.ne']
    rw [hval, norm_one]
  refine ⟨((measurable_max_zero_rpow (1 / 2)).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀
    (by fun_prop) (((measurable_max_zero_rpow (1 / 2)).pow_const 2).eNorm).aemeasurable]
  have hEq : ((fun r : ℝ ↦ ENNReal.ofReal (‖invSqrtOneSymbol r‖ ^ 2)) *
        fun r : ℝ ↦ ‖((max r 0) ^ (1 / 2 : ℝ)) ^ 2‖ₑ) =
      fun r : ℝ ↦ ‖((max r 0) ^ (1 / 2 : ℝ)) ^ 2 * ‖invSqrtOneSymbol r‖ ^ 2‖ₑ := by
    ext r; simp only [Pi.mul_apply, eNorm_mul, Real.eNorm_eq_ofReal (sq_nonneg _), mul_comm]
  rw [hEq]; exact h1.hasFiniteIntegral

/-- Right-inverse identity: `A^{1/2} (R_A x) = x` for every `x : H`. -/
@[simp] theorem rpow_half_refInvSqrt_apply {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) (x : H) :
    refFormHalf T₀ hT₀ hT₀_nn ⟨refInvSqrt T₀ hT₀ x, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn x⟩ =
      x := by
  let hA := isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _)
  let hA_nn := isNonnegative_addBounded hT₀_nn zero_le_one
  set P := (T₀.addBounded 1).spectralPVM hA; set f : ℝ → ℝ := fun r ↦ (max r 0) ^ (1 / 2 : ℝ)
  have hf : Measurable f := measurable_max_zero_rpow (1 / 2)
  let g : ℝ → ℂ := fun r ↦ (f r : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp hf
  let cut : ℕ → BoundedBorelFunction ℝ :=
    fun n ↦ BoundedBorelFunction.truncate g hg (n : ℝ)
  refine tendsto_nhds_unique (tendsto_rpow_apply hA hA_nn (1 / 2)
    ⟨refInvSqrt T₀ hT₀ x, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn x⟩) ?_
  have hprod (n : ℕ) : P.integral (cut n) (refInvSqrt T₀ hT₀ x) =
      P.integral (cut n * invSqrtOneSymbol) x := by
    rw [refInvSqrt_def, ← mul_apply_eq_comp, ← map_mul]
  have hlim := P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
    (F := fun n : ℕ ↦ cut n * invSqrtOneSymbol) (f := 1) x
    (Eventually.of_forall fun n ↦
      (P.ae_diag_of_ae x (spectralPVM_ae_one_le_addBounded hT₀ hT₀_nn)).mono fun r hr ↦ by
        have hr0 : 0 ≤ r := by linarith
        have hr_pos : 0 < r := by linarith
        simp only [_root_.mul_apply, cut, BoundedBorelFunction.truncate_apply, Set.indicator,
          Set.mem_ofPred_eq, g, Complex.norm_real, invSqrtOneSymbol_apply,
          max_eq_left hr, f, max_eq_left hr0]
        split_ifs
        · rw [← Complex.ofReal_mul, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero,
            Complex.ofReal_one, norm_one]
        · rw [zero_mul, norm_zero]; exact zero_le_one)
    ((P.ae_diag_of_ae x (spectralPVM_ae_one_le_addBounded hT₀ hT₀_nn)).mono fun r hr ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge |f r|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hr0 : 0 ≤ r := by linarith
      have hr_pos : 0 < r := by linarith
      have hfn : ‖g r‖ ≤ (n : ℝ) := by
        simpa [g, Complex.norm_real] using hN.trans (Nat.cast_le.2 hn)
      simp only [_root_.mul_apply, cut, BoundedBorelFunction.truncate_apply,
        Set.indicator_of_mem (show r ∈ {y | ‖g y‖ ≤ (n : ℝ)} from hfn),
        invSqrtOneSymbol_apply, max_eq_left hr, _root_.one_apply]
      simp only [g, f, max_eq_left hr0]
      rw [← Complex.ofReal_mul, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one])
  rw [map_one, one_apply_eq_self] at hlim
  exact hlim.congr fun n ↦ (hprod n).symm

/-- Left-inverse identity: `R_A (A^{1/2} u) = u` for every `u ∈ dom(A^{1/2})`. -/
@[simp] theorem refInvSqrt_rpow_half_apply {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    refInvSqrt T₀ hT₀ (refFormHalf T₀ hT₀ hT₀_nn u) = (u : H) := by
  refine ext_inner_right ℂ fun z ↦ ?_
  have hsym := (isSelfAdjoint_refInvSqrt hT₀).isSymmetric (refFormHalf T₀ hT₀ hT₀_nn u) z
  change ⟪refInvSqrt T₀ hT₀ (refFormHalf T₀ hT₀ hT₀_nn u), z⟫_ℂ =
    ⟪refFormHalf T₀ hT₀ hT₀_nn u, refInvSqrt T₀ hT₀ z⟫_ℂ at hsym
  have hf := (isSelfAdjoint_rpow (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
    (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)).isFormalAdjoint u
      ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩
  change ⟪refFormHalf T₀ hT₀ hT₀_nn u, refInvSqrt T₀ hT₀ z⟫_ℂ =
    ⟪(u : H), refFormHalf T₀ hT₀ hT₀_nn ⟨refInvSqrt T₀ hT₀ z, _⟩⟫_ℂ at hf
  rw [hsym, hf, rpow_half_refInvSqrt_apply hT₀ hT₀_nn z]

/-- **Coercivity of `A^{1/2}`**: `‖u‖ ≤ ‖A^{1/2} u‖` for every `u ∈ dom(A^{1/2})`. -/
theorem norm_le_norm_rpow_half {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖(u : H)‖ ≤ ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := calc
  ‖(u : H)‖ = ‖refInvSqrt T₀ hT₀ (refFormHalf T₀ hT₀ hT₀_nn u)‖ := by
      rw [refInvSqrt_rpow_half_apply hT₀ hT₀_nn u]
  _ ≤ ‖refInvSqrt T₀ hT₀‖ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := (refInvSqrt T₀ hT₀).le_opNorm _
  _ ≤ 1 * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ :=
      mul_le_mul_of_nonneg_right (norm_refInvSqrt_le_one hT₀) (norm_nonneg _)
  _ = ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := one_mul _

/-- **Form-dual interpolation inequality**: `‖w‖ ^ 2 ≤ ‖R_A w‖ * ‖A^{1/2} w‖` for every
`w ∈ dom(A^{1/2})`. -/
theorem norm_sq_le_norm_refInvSqrt_mul_rpow_half {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) (w : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖(w : H)‖ ^ 2 ≤ ‖refInvSqrt T₀ hT₀ (w : H)‖ * ‖refFormHalf T₀ hT₀ hT₀_nn w‖ := by
  have hid : ⟪(w : H), (w : H)⟫_ℂ = ⟪refInvSqrt T₀ hT₀ (w : H), refFormHalf T₀ hT₀ hT₀_nn w⟫_ℂ := by
    have hsym := (isSelfAdjoint_refInvSqrt hT₀).isSymmetric (w : H) (refFormHalf T₀ hT₀ hT₀_nn w)
    change ⟪refInvSqrt T₀ hT₀ (w : H), refFormHalf T₀ hT₀ hT₀_nn w⟫_ℂ =
      ⟪(w : H), refInvSqrt T₀ hT₀ (refFormHalf T₀ hT₀ hT₀_nn w)⟫_ℂ at hsym
    rw [hsym, refInvSqrt_rpow_half_apply hT₀ hT₀_nn w]
  have hnorm_inner : ‖(w : H)‖ ^ 2 = ‖⟪(w : H), (w : H)⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
  rw [hnorm_inner, hid]; exact norm_inner_le_norm _ _

/-- **Riesz–adjoint criterion for `dom(A^{1/2})` membership and norm bound**: if `y : H` satisfies
`‖⟪A^{1/2} z, y⟫_ℂ‖ ≤ M * ‖z‖` for all `z ∈ dom(A^{1/2})` (`M ≥ 0`), then `y ∈ dom(A^{1/2})` and
`‖A^{1/2} y‖ ≤ M`. -/
theorem mem_rpow_half_domain_of_inner_le {T₀ : H →ₗ.[ℂ] H} (hT₀ : IsSelfAdjoint T₀)
    (hT₀_nn : T₀.IsNonnegative) {y : H} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z : (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖⟪refFormHalf T₀ hT₀ hT₀_nn z, y⟫_ℂ‖ ≤ M * ‖(z : H)‖) :
    ∃ hy : y ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖refFormHalf T₀ hT₀ hT₀_nn ⟨y, hy⟩‖ ≤ M := by
  let S := refFormHalf T₀ hT₀ hT₀_nn
  have hS : IsSelfAdjoint S := isSelfAdjoint_rpow
    (isSelfAdjoint_addBounded hT₀ (_root_.IsSelfAdjoint.one _))
    (isNonnegative_addBounded hT₀_nn zero_le_one) (1 / 2)
  have hcont : Continuous ((innerₛₗ ℂ y).comp S.toFun) :=
    AddMonoidHomClass.continuous_of_bound ((innerₛₗ ℂ y).comp S.toFun) M fun z ↦ by
      change ‖⟪y, S z⟫_ℂ‖ ≤ M * ‖(z : H)‖; rw [← inner_conj_symm, Complex.norm_conj]; exact hbd z
  have hy_adj : y ∈ S†.domain := (S.mem_adjoint_domain_iff y).2 hcont
  have hy : y ∈ S.domain := by rwa [LinearPMap.isSelfAdjoint_def.1 hS] at hy_adj
  refine ⟨hy, ?_⟩
  by_cases hSy : S ⟨y, hy⟩ = 0
  · rw [hSy, norm_zero]; exact hM
  · set w : H := S ⟨y, hy⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hSy
    have hall_x : ∀ x : H, ‖⟪x, w⟫_ℂ‖ ≤ M * ‖x‖ := fun x ↦ by
      have hcl : _root_.IsClosed {u : H | ‖⟪u, w⟫_ℂ‖ ≤ M * ‖u‖} :=
        isClosed_le ((continuous_id.inner continuous_const).norm)
          (continuous_const.mul continuous_norm)
      refine hcl.closure_subset_iff.2 (fun u hu ↦ ?_) (hS.dense_domain x)
      have hf : ⟪S ⟨u, hu⟩, y⟫_ℂ = ⟪u, w⟫_ℂ := hS.isFormalAdjoint ⟨u, hu⟩ ⟨y, hy⟩
      change ‖⟪u, w⟫_ℂ‖ ≤ M * ‖u‖; rw [← hf]; exact hbd ⟨u, hu⟩
    have hww : ‖w‖ ^ 2 ≤ M * ‖w‖ := by
      have h1 := hall_x w
      rwa [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact le_of_mul_le_mul_right (by simpa [sq] using hww) hw_pos

end ReferenceOperator

end LinearPMap

end
