/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint

/-!
# The continuity equation with source

Let `E` be a finite-dimensional real normed space, `μ : ℝ → Measure E` a measurable family of
Borel measures, `v : ℝ → E → E` a jointly measurable velocity field, and `h : ℝ → Measure E` a
measurable family of source measures. The *continuity equation with source* on `(a, b)` is
`∂ₜ μₜ + div (vₜ μₜ) = hₜ` in the sense of distributions: for every smooth compactly supported
`φ : ℝ × E → ℝ` with `tsupport φ ⊆ (a, b) × E`,
`(∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +`
`(∫ t in Ioo a b, ∫ x, φ (t, x) ∂h t) = 0`.

## Main declarations

* `MeasureTheory.IsContinuityEquationWithSource` and `isContinuityEquationWithSource_zero_iff`.
* `IsContinuityEquationWithSource.mono`, `.congr`, `.congr_source`, `.add`, `.smul`.
* `isContinuityEquationWithSource_add_smul_source`, `isContinuityEquation_map_globalSolution`,
  and `continuous_finiteMeasure_map_globalSolution`.
* `IsContinuityEquationWithSource.hasWeakLineDerivOn_integral`,
  `.intervalIntegral_integral_fderiv_eq_sub`, and `.measureReal_univ_sub_eq_intervalIntegral`.
* `IsContinuityEquationWithSource.integral_eq_duhamel_of_contDiff`,
  `.integral_eq_duhamel_of_compactlySupported`, `.integral_eq_duhamel`, `.eq_of_eq_left`,
  `.measureReal_eq_duhamel_of_isClosed`, `.absolutelyContinuous_of_isAddHaarMeasure`,
  `.measure_compl_closedBall_eq_zero`, and `eq_map_flow_of_isContinuityEquation`.
* `isContinuityEquationWithSource_ofReal_smul_dirac` and
  `not_isContinuityEquation_ofReal_smul_dirac`.
-/

public section

open MeasureTheory Set Function Filter Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal Pointwise Convolution BoundedContinuousFunction CompactlySupported

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The family of measures `μ : ℝ → Measure E` solves the continuity equation with source
`∂ₜ μₜ + div (vₜ μₜ) = hₜ` on `(a, b)` in the sense of distributions. -/
structure IsContinuityEquationWithSource [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : ℝ → Measure E) (v : ℝ → E → E) (h : ℝ → Measure E) (a b : ℝ) : Prop where
  /-- The time slices `t ↦ μₜ` form a measurable family of measures. -/
  measurable : Measurable μ
  /-- The source slices `t ↦ hₜ` form a measurable family of measures. -/
  measurable_source : Measurable h
  /-- The velocity field is jointly measurable in time and space. -/
  measurable_velocity : Measurable (uncurry v)
  /-- The total mass of `μₜ` is integrable over `(a, b)`. -/
  lintegral_measure_univ_lt_top : ∫⁻ t in Ioo a b, μ t univ < ∞
  /-- The total mass of the source `hₜ` is integrable over `(a, b)`. -/
  lintegral_source_univ_lt_top : ∫⁻ t in Ioo a b, h t univ < ∞
  /-- The velocity field is integrable against `μₜ dt` over `(a, b)`. -/
  lintegral_lintegral_enorm_lt_top : ∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x‖ₑ ∂μ t < ∞
  /-- The distributional identity with source on `(a, b)`. -/
  integral_integral_fderiv_add_source_eq_zero ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ univ) :
    (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +
      (∫ t in Ioo a b, ∫ x, φ (t, x) ∂h t) = 0

variable [FiniteDimensional ℝ E] [BorelSpace E]
  {μ μ₁ μ₂ h h₁ h₂ h' : ℝ → Measure E} {v w : ℝ → E → E} {a b c d : ℝ}

/-- The continuity equation with zero source is equivalent to `TauCeti.IsContinuityEquation`. -/
@[simp, grind =]
theorem isContinuityEquationWithSource_zero_iff :
    IsContinuityEquationWithSource μ v 0 a b ↔ TauCeti.IsContinuityEquation μ v a b where
  mp hc := ⟨hc.measurable, hc.measurable_velocity, hc.lintegral_measure_univ_lt_top,
    hc.lintegral_lintegral_enorm_lt_top, fun _ hφ hφc hφs ↦ by
      simpa using hc.integral_integral_fderiv_add_source_eq_zero hφ hφc hφs⟩
  mpr hc := ⟨hc.measurable, measurable_const, hc.measurable_velocity,
    hc.lintegral_measure_univ_lt_top, by simp, hc.lintegral_lintegral_enorm_lt_top,
    fun _ hφ hφc hφs ↦ by simpa using hc.integral_integral_fderiv_eq_zero hφ hφc hφs⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrableOn_measureReal_of_lintegral {ν : ℝ → Measure E} (hν : Measurable ν)
    (hν_top : ∫⁻ t in Ioo a b, ν t univ < ∞) :
    IntegrableOn (fun t ↦ (ν t).real univ) (Ioo a b) := by
  simp_rw [measureReal_def]
  exact integrable_toReal_of_lintegral_ne_top
    ((Measure.measurable_coe .univ).comp hν).aemeasurable hν_top.ne

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrableOn_integral_of_lintegral_lt_top {ν : ℝ → Measure E} (hν : Measurable ν)
    (hν_top : ∫⁻ t in Ioo a b, ν t univ < ∞) {f : ℝ × E → F} (hf : StronglyMeasurable f)
    {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, f (t, x) ∂ν t) (Ioo a b) := by
  have hae := (ae_lt_top ((Measure.measurable_coe .univ).comp hν) hν_top.ne).mono fun _ ht ↦ ht.ne
  refine ((integrableOn_measureReal_of_lintegral hν hν_top).const_mul M).mono'
    (hf.aestronglyMeasurable_integral_measure (f := fun t x ↦ f (t, x)) hν hae) ?_
  filter_upwards [hae] with t ht
  have : IsFiniteMeasure (ν t) := ⟨ht.lt_top⟩
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ hM _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E]
  [BorelSpace E] [NormedSpace ℝ F] in
private lemma integrableOn_Icc_of_Ioo {g : ℝ → F} (hg : IntegrableOn g (Ioo a b)) :
    IntegrableOn g (Icc a b) := by
  rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]

namespace IsContinuityEquationWithSource

/-- A solution on `(a, b)` restricts to a solution on every subinterval `(c, d) ⊆ (a, b)`. -/
theorem mono (hc : IsContinuityEquationWithSource μ v h a b) (hac : a ≤ c) (hdb : d ≤ b) :
    IsContinuityEquationWithSource μ v h c d where
  measurable := hc.measurable
  measurable_source := hc.measurable_source
  measurable_velocity := hc.measurable_velocity
  lintegral_measure_univ_lt_top :=
    (lintegral_mono_set (Ioo_subset_Ioo hac hdb)).trans_lt hc.lintegral_measure_univ_lt_top
  lintegral_source_univ_lt_top :=
    (lintegral_mono_set (Ioo_subset_Ioo hac hdb)).trans_lt hc.lintegral_source_univ_lt_top
  lintegral_lintegral_enorm_lt_top :=
    (lintegral_mono_set (Ioo_subset_Ioo hac hdb)).trans_lt hc.lintegral_lintegral_enorm_lt_top
  integral_integral_fderiv_add_source_eq_zero φ hφ hφc hφs := by
    have hsub := Ioo_subset_Ioo hac hdb
    rw [← hc.integral_integral_fderiv_add_source_eq_zero hφ hφc
      (hφs.trans (prod_mono hsub subset_rfl))]
    exact congrArg₂ (· + ·)
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
        simp [fun x : E ↦ fderiv_of_notMem_tsupport ℝ fun hx : (t, x) ∈ tsupport φ ↦
          ht.2 (hφs hx).1]).symm
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
        simp [fun x : E ↦ image_eq_zero_of_notMem_tsupport fun hx : (t, x) ∈ tsupport φ ↦
          ht.2 (hφs hx).1]).symm

/-- Replacing `v` by a jointly measurable field agreeing `μₜ`-a.e. for a.e. `t ∈ (a, b)` preserves
solutions. -/
theorem congr (hc : IsContinuityEquationWithSource μ v h a b) (hw : Measurable (uncurry w))
    (hvw : ∀ᵐ t, t ∈ Ioo a b → v t =ᵐ[μ t] w t) :
    IsContinuityEquationWithSource μ w h a b :=
  ⟨hc.measurable, hc.measurable_source, hw, hc.lintegral_measure_univ_lt_top,
    hc.lintegral_source_univ_lt_top,
    Eq.trans_lt (setLIntegral_congr_fun_ae measurableSet_Ioo <| hvw.mono fun _ ht hm ↦
      lintegral_congr_ae <| (ht hm).mono fun _ hx ↦ by rw [hx]) hc.lintegral_lintegral_enorm_lt_top,
    fun φ hφ hφc hφs ↦ by
      rw [show (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, w t x) ∂μ t) =
          ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t from
        setIntegral_congr_ae measurableSet_Ioo <| hvw.mono fun _ ht hm ↦
          integral_congr_ae <| (ht hm).mono fun _ hx ↦ by dsimp only; rw [hx]]
      exact hc.integral_integral_fderiv_add_source_eq_zero hφ hφc hφs⟩

/-- Replacing `h` by a measurable family agreeing for a.e. `t ∈ (a, b)` preserves solutions. -/
theorem congr_source (hc : IsContinuityEquationWithSource μ v h a b) (hh' : Measurable h')
    (heq : ∀ᵐ t, t ∈ Ioo a b → h t = h' t) :
    IsContinuityEquationWithSource μ v h' a b :=
  ⟨hc.measurable, hh', hc.measurable_velocity, hc.lintegral_measure_univ_lt_top,
    Eq.trans_lt (setLIntegral_congr_fun_ae measurableSet_Ioo <|
      heq.mono fun _ ht hm ↦ by rw [ht hm]) hc.lintegral_source_univ_lt_top,
    hc.lintegral_lintegral_enorm_lt_top, fun φ hφ hφc hφs ↦ by
      rw [show (∫ t in Ioo a b, ∫ x, φ (t, x) ∂h' t) = ∫ t in Ioo a b, ∫ x, φ (t, x) ∂h t from
        setIntegral_congr_ae measurableSet_Ioo <| heq.mono fun _ ht hm ↦ by rw [ht hm]]
      exact hc.integral_integral_fderiv_add_source_eq_zero hφ hφc hφs⟩

private lemma ae_measure_univ_ne_top (hc : IsContinuityEquationWithSource μ v h a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), μ t univ ≠ ∞ :=
  (ae_lt_top ((Measure.measurable_coe .univ).comp hc.measurable)
    hc.lintegral_measure_univ_lt_top.ne).mono fun _ ht ↦ ht.ne

/-- For almost every `t ∈ (a, b)`, both `μₜ` and `hₜ` are finite and `vₜ` is `μₜ`-integrable. -/
theorem ae_isFiniteMeasure_and_integrable (hc : IsContinuityEquationWithSource μ v h a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      IsFiniteMeasure (μ t) ∧ IsFiniteMeasure (h t) ∧ Integrable (v t) (μ t) := by
  filter_upwards [ae_lt_top ((Measure.measurable_coe .univ).comp hc.measurable)
      hc.lintegral_measure_univ_lt_top.ne,
    ae_lt_top ((Measure.measurable_coe .univ).comp hc.measurable_source)
      hc.lintegral_source_univ_lt_top.ne,
    ae_lt_top' (hc.measurable_velocity.eNorm.aemeasurable_lintegral_measure
      hc.measurable hc.ae_measure_univ_ne_top)
      hc.lintegral_lintegral_enorm_lt_top.ne] with t h₁ h₂ h₃
  exact ⟨⟨h₁⟩, ⟨h₂⟩, (hc.measurable_velocity.comp measurable_prodMk_left).aestronglyMeasurable, h₃⟩

/-- The total mass `t ↦ (μ t).real univ` is integrable over `(a, b)`. -/
theorem integrableOn_measureReal_univ (hc : IsContinuityEquationWithSource μ v h a b) :
    IntegrableOn (fun t ↦ (μ t).real univ) (Ioo a b) :=
  integrableOn_measureReal_of_lintegral hc.measurable hc.lintegral_measure_univ_lt_top

/-- The source mass `t ↦ (h t).real univ` is integrable over `(a, b)`. -/
theorem integrableOn_source_univ (hc : IsContinuityEquationWithSource μ v h a b) :
    IntegrableOn (fun t ↦ (h t).real univ) (Ioo a b) :=
  integrableOn_measureReal_of_lintegral hc.measurable_source hc.lintegral_source_univ_lt_top

/-- The spatial momentum integral `t ↦ ∫ x, ‖v t x‖ ∂μ t` is integrable over `(a, b)`. -/
theorem integrableOn_integral_norm (hc : IsContinuityEquationWithSource μ v h a b) :
    IntegrableOn (fun t ↦ ∫ x, ‖v t x‖ ∂μ t) (Ioo a b) :=
  (integrable_toReal_of_lintegral_ne_top
    (hc.measurable_velocity.eNorm.aemeasurable_lintegral_measure
      hc.measurable hc.ae_measure_univ_ne_top)
    hc.lintegral_lintegral_enorm_lt_top.ne).congr (ae_of_all _ fun _ ↦
    (integral_norm_eq_lintegral_eNorm
      (hc.measurable_velocity.comp measurable_prodMk_left).aestronglyMeasurable).symm)

private lemma integrableOn_integral_of_norm_le (hc : IsContinuityEquationWithSource μ v h a b)
    {f : ℝ × E → F} (hf : StronglyMeasurable f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, f (t, x) ∂μ t) (Ioo a b) :=
  integrableOn_integral_of_lintegral_lt_top hc.measurable hc.lintegral_measure_univ_lt_top hf hM

private lemma integrableOn_source_integral_of_norm_le
    (hc : IsContinuityEquationWithSource μ v h a b) {f : ℝ × E → F} (hf : StronglyMeasurable f)
    {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, f (t, x) ∂h t) (Ioo a b) :=
  integrableOn_integral_of_lintegral_lt_top hc.measurable_source hc.lintegral_source_univ_lt_top
    hf hM

private lemma ae_integrable_fderiv_of_bound (hc : IsContinuityEquationWithSource μ v h a b)
    {u : ℝ × E → ℝ} {C : ℝ} (hC : ∀ q, ‖fderiv ℝ u q‖ ≤ C) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      Integrable (fun x ↦ fderiv ℝ u (t, x) (1, v t x)) (μ t) := by
  have hF : Measurable (uncurry fun t x ↦ fderiv ℝ u (t, x) (1, v t x)) :=
    (TauCeti.measurable_fderiv_apply ℝ u).comp
      (measurable_id.prodMk (measurable_const.prodMk hc.measurable_velocity))
  filter_upwards [hc.ae_isFiniteMeasure_and_integrable] with t ⟨_, _, hvi⟩
  exact (((integrable_const 1).add hvi.norm).const_mul C).mono'
    (hF.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (fderiv ℝ u _).le_of_opNorm_le_of_le (hC _)
      (norm_prod_le_iff.2 ⟨by simp, by simp⟩))

private lemma integrableOn_integral_fderiv_of_norm_fderiv_le
    (hc : IsContinuityEquationWithSource μ v h a b) {u : ℝ × E → ℝ} {M : ℝ}
    (hM : ∀ q, ‖fderiv ℝ u q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) (Ioo a b) := by
  have hF : Measurable (uncurry fun t x ↦ fderiv ℝ u (t, x) (1, v t x)) :=
    (TauCeti.measurable_fderiv_apply ℝ u).comp
      (measurable_id.prodMk (measurable_const.prodMk hc.measurable_velocity))
  refine ((hc.integrableOn_measureReal_univ.add hc.integrableOn_integral_norm).const_mul M).mono'
    (hF.stronglyMeasurable.aestronglyMeasurable_integral_measure
      hc.measurable hc.ae_measure_univ_ne_top) ?_
  filter_upwards [hc.ae_isFiniteMeasure_and_integrable] with t ⟨_, _, hvi⟩
  have hbi : Integrable (fun x ↦ M * (1 + ‖v t x‖)) (μ t) :=
    ((integrable_const 1).add hvi.norm).const_mul M
  refine (norm_integral_le_of_norm_le hbi
    (ae_of_all _ fun _ ↦ (fderiv ℝ u _).le_of_opNorm_le_of_le (hM _)
      (norm_prod_le_iff.2 ⟨by simp, by simp⟩))).trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_const 1) hvi.norm, integral_const,
    smul_eq_mul, mul_one, Pi.add_apply]

private lemma integrableOn_integral_fderiv (hc : IsContinuityEquationWithSource μ v h a b)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (fun t ↦ ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) (Ioo a b) :=
  let ⟨_, hC⟩ :=
    (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  hc.integrableOn_integral_fderiv_of_norm_fderiv_le hC

/-- The sum of two solutions sharing the same velocity field is a solution with summed source. -/
theorem add (hc₁ : IsContinuityEquationWithSource μ₁ v h₁ a b)
    (hc₂ : IsContinuityEquationWithSource μ₂ v h₂ a b) :
    IsContinuityEquationWithSource (μ₁ + μ₂) v (h₁ + h₂) a b :=
  ⟨Measure.measurable_of_measurable_coe _ fun _ hs ↦
      ((Measure.measurable_coe hs).comp hc₁.measurable).add
        ((Measure.measurable_coe hs).comp hc₂.measurable),
    Measure.measurable_of_measurable_coe _ fun _ hs ↦
      ((Measure.measurable_coe hs).comp hc₁.measurable_source).add
        ((Measure.measurable_coe hs).comp hc₂.measurable_source),
    hc₁.measurable_velocity,
    by simp only [Pi.add_apply, add_apply]; rw [lintegral_add_left (f := fun t ↦ μ₁ t univ)
         ((Measure.measurable_coe .univ).comp hc₁.measurable)]
       exact ENNReal.add_lt_top.2
         ⟨hc₁.lintegral_measure_univ_lt_top, hc₂.lintegral_measure_univ_lt_top⟩,
    by simp only [Pi.add_apply, add_apply]; rw [lintegral_add_left (f := fun t ↦ h₁ t univ)
         ((Measure.measurable_coe .univ).comp hc₁.measurable_source)]
       exact ENNReal.add_lt_top.2
         ⟨hc₁.lintegral_source_univ_lt_top, hc₂.lintegral_source_univ_lt_top⟩,
    by simp only [Pi.add_apply, lintegral_add_measure]; rw [lintegral_add_left'
         (hc₁.measurable_velocity.eNorm.aemeasurable_lintegral_measure
           hc₁.measurable hc₁.ae_measure_univ_ne_top)]
       exact ENNReal.add_lt_top.2
         ⟨hc₁.lintegral_lintegral_enorm_lt_top, hc₂.lintegral_lintegral_enorm_lt_top⟩,
    fun φ hφ hφc hφs ↦ by
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      obtain ⟨C, hC⟩ :=
        (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
      obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      have hμ_eq : ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ₁ + μ₂) t =
          (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ₁ t) +
            ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ₂ t := by
        rw [← integral_add (hc₁.integrableOn_integral_fderiv hφ1 hφc)
          (hc₂.integrableOn_integral_fderiv hφ1 hφc)]
        exact integral_congr_ae <| (hc₁.ae_integrable_fderiv_of_bound hC).mp
          ((hc₂.ae_integrable_fderiv_of_bound hC).mono fun _ hi₂ hi₁ ↦ integral_add_measure hi₁ hi₂)
      have hh_eq : ∫ t in Ioo a b, ∫ x, φ (t, x) ∂(h₁ + h₂) t =
          (∫ t in Ioo a b, ∫ x, φ (t, x) ∂h₁ t) + ∫ t in Ioo a b, ∫ x, φ (t, x) ∂h₂ t := by
        rw [← integral_add
          (hc₁.integrableOn_source_integral_of_norm_le hφ.continuous.stronglyMeasurable hM)
          (hc₂.integrableOn_source_integral_of_norm_le hφ.continuous.stronglyMeasurable hM)]
        refine integral_congr_ae ?_
        filter_upwards [hc₁.ae_isFiniteMeasure_and_integrable,
          hc₂.ae_isFiniteMeasure_and_integrable] with t ⟨_, _, _⟩ ⟨_, _, _⟩
        have hi (ν : Measure E) [IsFiniteMeasure ν] : Integrable (fun x ↦ φ (t, x)) ν :=
          (integrable_const M).mono'
            (hφ.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
            (ae_of_all _ fun _ ↦ hM _)
        exact integral_add_measure (hi (h₁ t)) (hi (h₂ t))
      linarith [hc₁.integral_integral_fderiv_add_source_eq_zero hφ hφc hφs,
        hc₂.integral_integral_fderiv_add_source_eq_zero hφ hφc hφs]⟩

/-- Scaling both the measure family and the source by `c : ℝ≥0` preserves solutions. -/
theorem smul (hc : IsContinuityEquationWithSource μ v h a b) (c : ℝ≥0) :
    IsContinuityEquationWithSource (c • μ) v (c • h) a b :=
  ⟨Measure.measurable_of_measurable_coe _ fun _ hs ↦
      ((Measure.measurable_coe hs).comp hc.measurable).const_mul (c : ℝ≥0∞),
    Measure.measurable_of_measurable_coe _ fun _ hs ↦
      ((Measure.measurable_coe hs).comp hc.measurable_source).const_mul (c : ℝ≥0∞),
    hc.measurable_velocity,
    by simp only [Pi.smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
       rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
       exact ENNReal.mul_lt_top ENNReal.coe_lt_top hc.lintegral_measure_univ_lt_top,
    by simp only [Pi.smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
       rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
       exact ENNReal.mul_lt_top ENNReal.coe_lt_top hc.lintegral_source_univ_lt_top,
    by simp only [Pi.smul_apply, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
       rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
       exact ENNReal.mul_lt_top ENNReal.coe_lt_top hc.lintegral_lintegral_enorm_lt_top,
    fun φ hφ hφc hφs ↦ by
      simp only [Pi.smul_apply, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        integral_const_mul]
      rw [← mul_add, hc.integral_integral_fderiv_add_source_eq_zero hφ hφc hφs, mul_zero]⟩

end IsContinuityEquationWithSource

/-! ### Elementary and ODE-flow solutions -/

private lemma isContinuityEquationWithSource_smul_source (h₀ : Measure E) [IsFiniteMeasure h₀]
    {a b : ℝ} (hab : a ≤ b) :
    IsContinuityEquationWithSource (fun t ↦ ENNReal.ofReal (t - a) • h₀) (fun _ _ ↦ 0)
      (fun _ ↦ h₀) a b where
  measurable := Measure.measurable_of_measurable_coe _ fun _ _ ↦
    (ENNReal.measurable_ofReal.comp (measurable_id.sub measurable_const)).mul measurable_const
  measurable_source := measurable_const
  measurable_velocity := measurable_const
  lintegral_measure_univ_lt_top := by
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (b - a) * h₀ univ) measurableSet_Ioo
      fun t ht ↦ by change ENNReal.ofReal (t - a) * h₀ univ ≤ _; gcongr; exact ht.2.le).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top h₀ univ))
      measure_Ioo_lt_top
  lintegral_source_univ_lt_top := by
    rw [setLIntegral_const]; exact ENNReal.mul_lt_top (measure_lt_top h₀ univ) measure_Ioo_lt_top
  lintegral_lintegral_enorm_lt_top := by simp
  integral_integral_fderiv_add_source_eq_zero φ hφ hφc hφs := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    obtain ⟨C, hC⟩ :=
      (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
    obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hDφ : Continuous fun q : ℝ × E ↦ fderiv ℝ φ q (1, (0 : E)) :=
      (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDφB (q : ℝ × E) : ‖fderiv ℝ φ q (1, (0 : E))‖ ≤ C :=
      ((fderiv ℝ φ q).le_opNorm _).trans <| by simpa [Prod.norm_def] using hC q
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
    let F₁ : ℝ × E → ℝ := fun p ↦ (p.1 - a) * fderiv ℝ φ p (1, (0 : E))
    have hF₁_cont : Continuous F₁ := (continuous_fst.sub continuous_const).mul hDφ
    have h₁ : Integrable F₁ ((volume.restrict (Ioo a b)).prod h₀) := by
      refine (integrable_const ((b - a) * C)).mono' hF₁_cont.aestronglyMeasurable ?_
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hF₁_cont.norm.measurable measurable_const),
        ae_restrict_iff' measurableSet_Ioo]
      exact ae_of_all _ fun t ht ↦ ae_of_all _ fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1.le)]
        exact mul_le_mul (by linarith [ht.2]) (hDφB (t, x)) (norm_nonneg _) (sub_nonneg.2 hab)
    have h₂ : Integrable φ ((volume.restrict (Ioo a b)).prod h₀) :=
      (integrable_const M).mono' hφ.continuous.aestronglyMeasurable (ae_of_all _ hM)
    have hslice (t : ℝ) : (∫ x, F₁ (t, x) ∂h₀) + ∫ x, φ (t, x) ∂h₀ =
        ∫ x, (F₁ (t, x) + φ (t, x)) ∂h₀ :=
      (integral_add
        (((integrable_const C).mono' (hDφ.comp (Continuous.prodMk_right t)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ hDφB (t, x))).const_mul (t - a))
        ((integrable_const M).mono'
          (hφ.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
          (ae_of_all _ fun _ ↦ hM _))).symm
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 ht.1.le), smul_eq_mul,
          ← integral_const_mul],
      ← integral_add h₁.integral_prod_left h₂.integral_prod_left,
      integral_congr_ae (ae_of_all _ hslice), integral_integral_swap (h₁.add h₂)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    have hzero (s : ℝ) (hs : s ∉ Ioo a b) : φ (s, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' ↦ hs (hφs h').1
    have hderiv (t : ℝ) : HasDerivAt (fun s ↦ (s - a) * φ (s, x)) (F₁ (t, x) + φ (t, x)) t :=
      (((hasDerivAt_id t).sub_const a).fun_mul
        (((hφ1.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))).congr_deriv
        (by simp only [F₁, id, Function.comp_apply]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      ((((continuous_id.sub continuous_const).mul
        (hDφ.comp (Continuous.prodMk_left x))).add
          (hφ.continuous.comp (Continuous.prodMk_left x))).intervalIntegrable a b)
    rwa [hzero b (by simp), hzero a (by simp), mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc

/-- **Pure-source affine solution.** For finite measures `μ₀` and `h₀` and `a ≤ b`,
`t ↦ μ₀ + ENNReal.ofReal (t - a) • h₀` solves the continuity equation on `(a, b)` with zero
velocity and constant source `h₀`. -/
theorem isContinuityEquationWithSource_add_smul_source (μ₀ h₀ : Measure E) [IsFiniteMeasure μ₀]
    [IsFiniteMeasure h₀] {a b : ℝ} (hab : a ≤ b) :
    IsContinuityEquationWithSource (fun t ↦ μ₀ + ENNReal.ofReal (t - a) • h₀) (fun _ _ ↦ 0)
      (fun _ ↦ h₀) a b := by
  simpa only [Pi.add_def, Pi.zero_apply, zero_add] using
    (isContinuityEquationWithSource_zero_iff.2 (TauCeti.isContinuityEquation_const μ₀ a b)).add
      (isContinuityEquationWithSource_smul_source h₀ hab)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_apply_globalSolution_le {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    (x : E) (t : ℝ) : ‖v (ODE.globalSolution v hv x t)‖ ≤ ‖v x‖ * Real.exp (L * |t|) := by
  have hnonneg {w : E → E} (hw : LipschitzWith L w) (x : E) {s : ℝ} (hs : 0 ≤ s) :
      ‖w (ODE.globalSolution w hw x s)‖ ≤ ‖w x‖ * Real.exp (L * s) := by
    have hgron : ‖ODE.globalSolution w hw x s - x‖ ≤ gronwallBound 0 L ‖w x‖ s := by
      simpa using norm_le_gronwallBound_of_norm_deriv_right_le
        (f := fun τ ↦ ODE.globalSolution w hw x τ - x)
        (f' := fun τ ↦ w (ODE.globalSolution w hw x τ)) (δ := 0) (K := L) (ε := ‖w x‖) (a := 0)
        (b := s) ((ODE.continuous_globalSolution_apply w hw x).sub continuous_const).continuousOn
        (fun τ _ ↦ ((ODE.hasDerivAt_globalSolution w hw x τ).sub_const x).hasDerivWithinAt)
        (by simp) (fun τ _ ↦ by
          linarith [hw.norm_sub_le (ODE.globalSolution w hw x τ) x,
            norm_sub_norm_le (w (ODE.globalSolution w hw x τ)) (w x)]) s ⟨hs, le_rfl⟩
    have h2 : ‖w (ODE.globalSolution w hw x s)‖ ≤
        L * ‖ODE.globalSolution w hw x s - x‖ + ‖w x‖ := by
      linarith [hw.norm_sub_le (ODE.globalSolution w hw x s) x,
        norm_sub_norm_le (w (ODE.globalSolution w hw x s)) (w x)]
    by_cases hL : (L : ℝ) = 0
    · simp only [hL, zero_mul, zero_add, Real.exp_zero, mul_one] at h2 ⊢; exact h2
    · rw [gronwallBound_of_K_ne_0 hL] at hgron
      have h4 : (L : ℝ) * (0 * Real.exp (L * s) + ‖w x‖ / L * (Real.exp (L * s) - 1)) + ‖w x‖ =
          ‖w x‖ * Real.exp (L * s) := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left hgron L.coe_nonneg]
  rcases le_total 0 t with ht | ht
  · simpa [abs_of_nonneg ht] using hnonneg hv x ht
  · have h := hnonneg (w := fun z ↦ -v z) hv.neg x (s := -t) (by linarith)
    rw [← ODE.globalSolution_neg] at h
    simpa [abs_of_nonpos ht] using h

/-- **Pushforward along an autonomous globally Lipschitz ODE flow solves the continuity equation.**
Given globally Lipschitz `v : E → E` and a finite measure `μ₀` with `∫⁻ x, ‖v x‖ₑ ∂μ₀ < ∞`,
`t ↦ μ₀.map (fun x ↦ ODE.globalSolution v hv x (t - a))` solves `TauCeti.IsContinuityEquation`
with velocity `fun _ ↦ v` on `(a, b)`. -/
theorem isContinuityEquation_map_globalSolution {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (hint : ∫⁻ x, ‖v x‖ₑ ∂μ₀ < ∞) (a b : ℝ) :
    TauCeti.IsContinuityEquation (fun t ↦ μ₀.map (fun x ↦ ODE.globalSolution v hv x (t - a)))
      (fun _ ↦ v) a b := by
  let γ : E → ℝ → E := fun x t ↦ ODE.globalSolution v hv x (t - a)
  have hγ_deriv (x : E) (t : ℝ) : HasDerivAt (γ x) (v (γ x t)) t := by
    simpa [γ, Function.comp_def] using
      (ODE.hasDerivAt_globalSolution v hv x (t - a)).scomp t ((hasDerivAt_id t).sub_const a)
  have hγ_ac (x : E) : AbsolutelyContinuousOnInterval (γ x) a b :=
    (contDiff_one_iff_deriv.2 ⟨fun t ↦ (hγ_deriv x t).differentiableAt, by
      rw [show deriv (γ x) = fun t ↦ v (γ x t) from funext fun t ↦ (hγ_deriv x t).deriv]
      exact hv.continuous.comp ((ODE.continuous_globalSolution_apply v hv x).comp
        (continuous_id.sub continuous_const))⟩).contDiffOn.absolutelyContinuousOnInterval
  refine TauCeti.isContinuityEquation_map μ₀ (γ := γ)
    ((ODE.continuous_globalSolution v hv).comp
      ((continuous_snd.sub continuous_const).prodMk continuous_fst)).measurable
    (hv.continuous.comp continuous_snd).measurable (.of_forall hγ_ac)
    (.of_forall fun x ↦ .of_forall fun t _ ↦ hγ_deriv x t) ?_
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (L * |b - a|))
  have hbound (x : E) : ∫⁻ t in Ioo a b, ‖v (γ x t)‖ₑ ≤ (C * volume (Ioo a b)) * ‖v x‖ₑ := by
    refine (setLIntegral_mono' (g := fun _ ↦ C * ‖v x‖ₑ) measurableSet_Ioo fun t ht ↦ ?_).trans_eq
      (by rw [setLIntegral_const]; ring)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
    refine ENNReal.ofReal_le_ofReal <| (norm_apply_globalSolution_le hv x (t - a)).trans ?_
    have habs : |t - a| ≤ |b - a| := by
      rw [abs_of_nonneg (sub_nonneg.2 ht.1.le), abs_of_nonneg (sub_nonneg.2 (ht.1.trans ht.2).le)]
      linarith [ht.2]
    gcongr
  exact ((lintegral_mono hbound).trans_eq
    (lintegral_const_mul _ hv.continuous.measurable.eNorm)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top) hint)

/-- Pushing a finite measure forward along `ODE.globalSolution` yields a narrowly continuous curve
in `FiniteMeasure E`. -/
theorem continuous_finiteMeasure_map_globalSolution {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    (μ₀ : FiniteMeasure E) (a : ℝ) :
    Continuous (fun t ↦ μ₀.map (fun x ↦ ODE.globalSolution v hv x (t - a))) := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  simp_rw [show ∀ t : ℝ, ∫ x, f x ∂(μ₀.map (fun x ↦ ODE.globalSolution v hv x (t - a)) : Measure E)
      = ∫ x, f (ODE.globalSolution v hv x (t - a)) ∂(μ₀ : Measure E) from fun t ↦
    integral_map (((ODE.continuous_globalSolution v hv).comp
      (continuous_const.prodMk continuous_id)).measurable).aemeasurable
      f.continuous.aestronglyMeasurable]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (.of_forall fun _ ↦ (f.continuous.comp ((ODE.continuous_globalSolution v hv).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (.of_forall fun _ ↦ ae_of_all _ fun _ ↦ f.norm_coe_le_norm _) (integrable_const _)
    (ae_of_all _ fun x ↦ (f.continuous.comp ((ODE.continuous_globalSolution_apply v hv x).comp
      (continuous_id.sub continuous_const))).continuousAt)

/-! ### Test-function extension, weak time derivative, and boundary-time identity -/

namespace IsContinuityEquationWithSource

private lemma tendsto_source_setIntegral (hc : IsContinuityEquationWithSource μ v h a b)
    {p q : ℝ} (hsub : Ioo p q ⊆ Ioo a b) {fn : ℕ → ℝ × E → ℝ} {f : ℝ × E → ℝ} {M : ℝ}
    (hfn : ∀ n, Continuous (fn n)) (hM : ∀ n q, ‖fn n q‖ ≤ M)
    (hlim : ∀ q, Tendsto (fun n ↦ fn n q) atTop (𝓝 (f q))) :
    Tendsto (fun n ↦ ∫ r in Ioo p q, ∫ x, fn n (r, x) ∂h r) atTop
      (𝓝 (∫ r in Ioo p q, ∫ x, f (r, x) ∂h r)) := by
  have hinner : ∀ᵐ r ∂volume.restrict (Ioo p q),
      (∀ n, ‖∫ x, fn n (r, x) ∂h r‖ ≤ M * (h r).real univ) ∧
      Tendsto (fun n ↦ ∫ x, fn n (r, x) ∂h r) atTop (𝓝 (∫ x, f (r, x) ∂h r)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      hc.ae_isFiniteMeasure_and_integrable] with r ⟨_, _, _⟩
    exact ⟨fun n ↦ norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ hM n _),
      tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun n ↦ ((hfn n).comp (Continuous.prodMk_right r)).aestronglyMeasurable)
        (integrable_const M) (fun n ↦ ae_of_all _ fun _ ↦ hM n _) (ae_of_all _ fun _ ↦ hlim _)⟩
  exact tendsto_integral_of_dominated_convergence (fun r ↦ M * (h r).real univ)
    (fun n ↦ ((hc.integrableOn_source_integral_of_norm_le
      (hfn n).stronglyMeasurable (hM n)).mono_set hsub).aestronglyMeasurable)
    ((hc.integrableOn_source_univ.mono_set hsub).const_mul M)
    (fun n ↦ hinner.mono fun _ hr ↦ hr.1 n) (hinner.mono fun _ hr ↦ hr.2)

private lemma tendsto_source_intervalIntegral (hc : IsContinuityEquationWithSource μ v h a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {fn : ℕ → ℝ × E → ℝ} {f : ℝ × E → ℝ} {M : ℝ}
    (hfn : ∀ n, Continuous (fn n)) (hM : ∀ n q, ‖fn n q‖ ≤ M)
    (hlim : ∀ q, Tendsto (fun n ↦ fn n q) atTop (𝓝 (f q))) :
    Tendsto (fun n ↦ ∫ r in s..t, ∫ x, fn n (r, x) ∂h r) atTop
      (𝓝 (∫ r in s..t, ∫ x, f (r, x) ∂h r)) := by
  rcases le_total s t with hst | hts
  · simpa [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo] using
      hc.tendsto_source_setIntegral (Ioo_subset_Ioo hs.1 ht.2) hfn hM hlim
  · simpa [intervalIntegral.integral_symm t s, intervalIntegral.integral_of_le hts,
      integral_Ioc_eq_integral_Ioo] using
      (hc.tendsto_source_setIntegral (Ioo_subset_Ioo ht.1 hs.2) hfn hM hlim).neg

private lemma tendsto_integral_fderiv_add_source (hc : IsContinuityEquationWithSource μ v h a b)
    {ψ : ℕ → ℝ × E → ℝ} (hψ : ∀ n, ContDiff ℝ 1 (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    {φ : ℝ × E → ℝ} {C M : ℝ}
    (hDbound : ∀ n q (w : E), ‖fderiv ℝ (ψ n) q (1, w)‖ ≤ C * (1 + ‖w‖))
    (hbound : ∀ n q, ‖ψ n q‖ ≤ M)
    (hDlim : ∀ q (w : E),
      Tendsto (fun n ↦ fderiv ℝ (ψ n) q (1, w)) atTop (𝓝 (fderiv ℝ φ q (1, w))))
    (hlim : ∀ q, Tendsto (fun n ↦ ψ n q) atTop (𝓝 (φ q))) :
    Tendsto (fun n ↦ (∫ t in Ioo a b, ∫ x, fderiv ℝ (ψ n) (t, x) (1, v t x) ∂μ t) +
        ∫ t in Ioo a b, ∫ x, ψ n (t, x) ∂h t) atTop
      (𝓝 ((∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +
        ∫ t in Ioo a b, ∫ x, φ (t, x) ∂h t)) := by
  have hF (n : ℕ) (t : ℝ) :
      AEStronglyMeasurable (fun x ↦ fderiv ℝ (ψ n) (t, x) (1, v t x)) (μ t) :=
    ((TauCeti.measurable_fderiv_apply ℝ (ψ n)).comp ((measurable_const.prodMk measurable_id).prodMk
      (measurable_const.prodMk
        (hc.measurable_velocity.comp measurable_prodMk_left)))).aestronglyMeasurable
  have hinner₁ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∀ n, ‖∫ x, fderiv ℝ (ψ n) (t, x) (1, v t x) ∂μ t‖ ≤
        C * ((μ t).real univ + ∫ x, ‖v t x‖ ∂μ t)) ∧
      Tendsto (fun n ↦ ∫ x, fderiv ℝ (ψ n) (t, x) (1, v t x) ∂μ t) atTop
        (𝓝 (∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t)) := by
    filter_upwards [hc.ae_isFiniteMeasure_and_integrable] with t ⟨_, _, hvi⟩
    have hbi : Integrable (fun x ↦ C * (1 + ‖v t x‖)) (μ t) :=
      ((integrable_const 1).add hvi.norm).const_mul C
    refine ⟨fun n ↦ (norm_integral_le_of_norm_le hbi (ae_of_all _ fun _ ↦ hDbound n _ _)).trans_eq
      (by rw [integral_const_mul, integral_add (integrable_const 1) hvi.norm, integral_const,
        smul_eq_mul, mul_one]),
      tendsto_integral_of_dominated_convergence _ (fun n ↦ hF n t) hbi
        (fun n ↦ ae_of_all _ fun _ ↦ hDbound n _ _) (ae_of_all _ fun _ ↦ hDlim _ _)⟩
  exact (tendsto_integral_of_dominated_convergence _
    (fun n ↦ (hc.integrableOn_integral_fderiv (hψ n) (hψc n)).aestronglyMeasurable)
    ((hc.integrableOn_measureReal_univ.add hc.integrableOn_integral_norm).const_mul C)
    (fun n ↦ hinner₁.mono fun _ ht ↦ ht.1 n) (hinner₁.mono fun _ ht ↦ ht.2)).add
    (hc.tendsto_source_setIntegral subset_rfl (fun n ↦ (hψ n).continuous) hbound hlim)

private lemma integral_fderiv_add_source_eq_zero_of_hasCompactSupport
    (hc : IsContinuityEquationWithSource μ v h a b) {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ univ) :
    (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +
      (∫ t in Ioo a b, ∫ x, φ (t, x) ∂h t) = 0 := by
  let m : Measure (ℝ × E) := Measure.addHaar
  obtain ⟨δ, hδ, hδs⟩ :=
    hφc.isCompact.exists_cthickening_subset_open (isOpen_Ioo.prod isOpen_univ) hφs
  obtain ⟨C, hC⟩ :=
    (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let β (n : ℕ) : ContDiffBump (0 : ℝ × E) := ContDiffBump.shrinking hδ n
  let ψ (n : ℕ) : ℝ × E → ℝ := (β n).normed m ⋆[lsmul ℝ ℝ, m] φ
  have hrOut := ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ × E)) hδ
  have hψ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed
      hφ.continuous.locallyIntegrable
  have hψc (n : ℕ) : HasCompactSupport (ψ n) := (β n).hasCompactSupport_normed.convolution _ hφc
  have hψs (n : ℕ) : tsupport (ψ n) ⊆ Ioo a b ×ˢ univ := by
    refine (closure_minimal ((support_convolution_subset _).trans ?_)
      isClosed_cthickening).trans hδs
    rw [(β n).support_normed_eq]
    refine (add_subset_add (ball_subset_ball (ε₂ := δ) ?_) (subset_tsupport φ)).trans ?_
    · simpa [β] using div_le_self hδ.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    · rw [ball_add_zero]; exact thickening_subset_cthickening _ _
  refine tendsto_nhds_unique
    (hc.tendsto_integral_fderiv_add_source (fun n ↦ (hψ n).of_le (by simp)) hψc (φ := φ)
      (C := C) (M := M) (fun n q w ↦ ?_) (fun n q ↦ ?_) (fun q w ↦ ?_) (fun q ↦ ?_))
    (tendsto_const_nhds.congr fun n ↦
      (hc.integral_integral_fderiv_add_source_eq_zero (hψ n) (hψc n) (hψs n)).symm)
  · have hLip : LipschitzWith ⟨C, hC0⟩ φ :=
      lipschitzWith_of_nnNorm_fderiv_le (hφ.differentiable one_ne_zero) fun p ↦
        NNReal.coe_le_coe.1 (hC p)
    exact (hLip.norm_fderiv_normed_convolution_apply_le (β n) q (1, w)).trans
      (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2 ⟨by simp, by simp⟩) hC0)
  · exact norm_convolution_lsmul_le_of_forall_norm_le (β n).support_normed_eq.subset
      (β n).nonneg_normed (β n).integral_normed fun p _ ↦ hM p
  · simp_rw [show ∀ n, fderiv ℝ (ψ n) q (1, w) =
        ((β n).normed m ⋆[lsmul ℝ ℝ, m] fun p ↦ fderiv ℝ φ p (1, w)) q from fun n ↦
      hφc.fderiv_convolution_right_apply _ (β n).continuous_normed.locallyIntegrable hφ q (1, w)]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hrOut
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) q
  · exact ContDiffBump.convolution_tendsto_right_of_continuous hrOut hφ.continuous q

private lemma integral_fderiv_add_source_eq_zero_of_norm_fderiv_le
    (hc : IsContinuityEquationWithSource μ v h a b) {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {C : ℝ} (hC : ∀ q, ‖fderiv ℝ φ q‖ ≤ C) (hφs : tsupport φ ⊆ Ioo a b ×ˢ univ) :
    (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +
      (∫ t in Ioo a b, ∫ x, φ (t, x) ∂h t) = 0 := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hzero {q : ℝ × E} (hq : q.1 ∉ Ioo a b) : φ q = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' ↦ hq (hφs h').1
  have hφB := TauCeti.norm_le_mul_sub_of_forall_notMem_Ioo_eq_zero hφd hC (fun _ hq ↦ hzero hq)
    hab.le
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
    |>.bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  let s (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  let ψ (n : ℕ) : ℝ × E → ℝ := fun q ↦ χ (s n • q.2) * φ q
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) := (χ.contDiff.comp (contDiff_snd.const_smul (s n))).mul hφ
  have hψc (n : ℕ) : HasCompactSupport (ψ n) :=
    χ.hasCompactSupport_cutoff_mul (by positivity) fun _ hq ↦ hzero hq
  have hderiv (n : ℕ) (q : ℝ × E) (w : E) : fderiv ℝ (ψ n) q (1, w) =
      χ (s n • q.2) * fderiv ℝ φ q (1, w) + φ q * fderiv ℝ χ (s n • q.2) (s n • w) :=
    χ.fderiv_cutoff_mul_apply (hφd q) (s n) w
  refine tendsto_nhds_unique
    (hc.tendsto_integral_fderiv_add_source hψ hψc (φ := φ)
      (C := C + C * (b - a) * D) (M := C * (b - a))
      (fun n q w ↦ ?_) (fun n q ↦ ?_) (fun q w ↦ ?_) (fun q ↦ ?_))
    (tendsto_const_nhds.congr fun n ↦
      (hc.integral_fderiv_add_source_eq_zero_of_hasCompactSupport
        (hψ n) (hψc n) (tsupport_mul_subset_right.trans hφs)).symm)
  · rw [hderiv]
    exact χ.norm_cutoff_fderiv_le (hC q) (hD _) (hφB q)
      (by rw [Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (by
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) w
  · rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_mul χ.le_one (hφB q) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · simp_rw [hderiv]; exact χ.tendsto_cutoff_fderiv_add hs q.2 w _ _
  · have hχ1 : Tendsto (fun n ↦ χ (s n • q.2)) atTop (𝓝 1) := by
      have hc0 := (χ.continuous.tendsto (0 : E)).comp (by simpa using hs.smul_const q.2)
      rwa [χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))] at hc0
    simpa using hχ1.mul_const (φ q)

private lemma integral_deriv_mul_integral_eq_neg (hc : IsContinuityEquationWithSource μ v h a b)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηs : tsupport η ⊆ Ioo a b) {u : ℝ × E → ℝ}
    (hu : ContDiff ℝ 1 u) {M M' : ℝ} (huM : ∀ q, ‖u q‖ ≤ M) (hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M') :
    ∫ t in Ioo a b, deriv η t * ∫ x, u (t, x) ∂μ t =
      -∫ t in Ioo a b,
        η t * ((∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) + ∫ x, u (t, x) ∂h t) := by
  have hηc : HasCompactSupport η :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport η) ((isBounded_Ioo a b).subset hηs)
  have hη' : Continuous (deriv η) := hη.continuous_deriv le_rfl
  obtain ⟨A, hA⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨A', hA'⟩ := hη'.bounded_above_of_compact_support hηc.deriv
  let φ : ℝ × E → ℝ := fun q ↦ η q.1 * u q
  have hφ : ContDiff ℝ 1 φ := (hη.comp contDiff_fst).mul hu
  have hφ1 (t : ℝ) (x w : E) :
      fderiv ℝ φ (t, x) (1, w) = η t * fderiv ℝ u (t, x) (1, w) + u (t, x) * deriv η t := by
    have hd := TauCeti.hasFDerivAt_mul_fst (hη.differentiable one_ne_zero t)
      (hu.differentiable one_ne_zero (t, x))
    change fderiv ℝ (fun q : ℝ × E ↦ η q.1 * u q) (t, x) (1, w) = _
    simp [hd.fderiv]
  have hφC (q : ℝ × E) : ‖fderiv ℝ φ q‖ ≤ A * M' + M * A' :=
    TauCeti.norm_fderiv_mul_fst_le (hη.differentiable one_ne_zero q.1)
      (hu.differentiable one_ne_zero q) (hA q.1)
      (ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hA' q.1)) fun t ↦ by
        rw [fderiv_eq_smul_deriv]
        simpa [norm_smul, mul_comm] using mul_le_mul_of_nonneg_right (hA' q.1) (norm_nonneg t))
      (huM q) (hDu q)
  have h0 := hc.integral_fderiv_add_source_eq_zero_of_norm_fderiv_le hφ hφC
    (tsupport_mul_subset_left.trans <| (tsupport_comp_subset_preimage η continuous_fst).trans
      fun _ hq ↦ ⟨hηs hq, mem_univ _⟩)
  have hu_sm := hu.continuous.stronglyMeasurable
  have h₁ : IntegrableOn (fun t ↦ deriv η t * ∫ x, u (t, x) ∂μ t) (Ioo a b) :=
    (hc.integrableOn_integral_of_norm_le hu_sm huM).bdd_mul
      hη'.aestronglyMeasurable (ae_of_all _ hA')
  have h₂ : IntegrableOn
      (fun t ↦ η t * ((∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) + ∫ x, u (t, x) ∂h t)) (Ioo a b) :=
    ((hc.integrableOn_integral_fderiv_of_norm_fderiv_le hDu).add
      (hc.integrableOn_source_integral_of_norm_le hu_sm huM)).bdd_mul
      hη.continuous.aestronglyMeasurable (ae_of_all _ hA)
  have hsrc : IntegrableOn (fun t ↦ ∫ x, φ (t, x) ∂h t) (Ioo a b) :=
    ((hc.integrableOn_source_integral_of_norm_le hu_sm huM).bdd_mul
      hη.continuous.aestronglyMeasurable (ae_of_all _ hA)).congr
      (ae_of_all _ fun _ ↦ by simp [φ, integral_const_mul])
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← integral_add h₁ h₂, ← h0,
    ← integral_add (hc.integrableOn_integral_fderiv_of_norm_fderiv_le hφC) hsrc]
  refine integral_congr_ae ?_
  filter_upwards [hc.ae_isFiniteMeasure_and_integrable,
    hc.ae_integrable_fderiv_of_bound hDu] with t ⟨_, _, _⟩ hDui
  have hui : Integrable (fun x ↦ u (t, x)) (μ t) :=
    (integrable_const M).mono' (hu.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ huM _)
  simp_rw [hφ1, φ]
  rw [integral_add (hDui.const_mul _) (hui.mul_const _), integral_const_mul, integral_mul_const,
    integral_const_mul]
  ring

/-- **Weak time derivative along a solution with source.** For bounded `C¹` `u` with bounded
derivative, `t ↦ ∫ x, u (t, x) ∂μ t` has weak derivative
`t ↦ (∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) + ∫ x, u (t, x) ∂h t` on `(a, b)`. -/
theorem hasWeakLineDerivOn_integral (hc : IsContinuityEquationWithSource μ v h a b)
    {u : ℝ × E → ℝ} (hu : ContDiff ℝ 1 u) {M M' : ℝ} (huM : ∀ q, ‖u q‖ ≤ M)
    (hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M') :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ∫ x, u (t, x) ∂μ t)
      (fun t ↦ (∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) + ∫ x, u (t, x) ∂h t) 1 := by
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (hc.integrableOn_integral_of_norm_le hu.continuous.stronglyMeasurable huM).locallyIntegrableOn,
    ((hc.integrableOn_integral_fderiv_of_norm_fderiv_le hDu).add
      (hc.integrableOn_source_integral_of_norm_le hu.continuous.stronglyMeasurable huM))
      |>.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hφ0 (t : ℝ) (ht : t ∉ Ioo a b) : (φ : ℝ → ℝ) t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' ↦ ht (φ.tsupport_subset h')
  have hφ'0 (t : ℝ) (ht : t ∉ Ioo a b) : deriv (φ : ℝ → ℝ) t = 0 := by
    rw [← TauCeti.lineDeriv_one,
      TauCeti.lineDeriv_of_notMem_tsupport fun h' ↦ ht (φ.tsupport_subset h')]
  have h₁ : ∫ t, deriv (φ : ℝ → ℝ) t * ∫ x, u (t, x) ∂μ t =
      ∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t * ∫ x, u (t, x) ∂μ t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [hφ'0 t ht, zero_mul]).symm
  have h₂ : ∫ t, (φ : ℝ → ℝ) t *
        ((∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) + ∫ x, u (t, x) ∂h t) =
      ∫ t in Ioo a b, (φ : ℝ → ℝ) t *
        ((∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) + ∫ x, u (t, x) ∂h t) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [hφ0 t ht, zero_mul]).symm
  simp_rw [TauCeti.lineDeriv_one, smul_eq_mul]
  rw [h₁, h₂]
  exact hc.integral_deriv_mul_integral_eq_neg (φ.contDiff.of_le (by simp)) φ.tsupport_subset
    hu huM hDu

/-- **Boundary-time identity for the continuity equation with source.** Along a curve
`ν : ℝ → FiniteMeasure E` narrowly continuous on `[a, b]` solving `IsContinuityEquationWithSource`
on `(a, b)`, for every bounded `C¹` `u : ℝ × E → ℝ` with bounded derivative and all `s, t ∈ [a, b]`,
`(∫ r in s..t, ∫ x, fderiv ℝ u (r, x) (1, v r x) ∂νᵣ) + (∫ r in s..t, ∫ x, u (r, x) ∂hᵣ) =`
`(∫ x, u (t, x) ∂νₜ) - ∫ x, u (s, x) ∂νₛ`. -/
theorem intervalIntegral_integral_fderiv_eq_sub {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {u : ℝ × E → ℝ} (hu : ContDiff ℝ 1 u) {M M' : ℝ}
    (huM : ∀ q, ‖u q‖ ≤ M) (hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M') {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (∫ r in s..t, ∫ x, fderiv ℝ u (r, x) (1, v r x) ∂(ν r : Measure E)) +
        (∫ r in s..t, ∫ x, u (r, x) ∂h r) =
      (∫ x, u (t, x) ∂(ν t : Measure E)) - ∫ x, u (s, x) ∂(ν s : Measure E) := by
  have hud : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hM' : 0 ≤ M' := (norm_nonneg _).trans (hDu 0)
  have hcont : ContinuousOn (fun r ↦ ∫ x, u (r, x) ∂(ν r : Measure E)) (Icc a b) := fun r₀ hr₀ ↦ by
    let f : E →ᵇ ℝ := .ofNormedAddCommGroup (fun x ↦ u (r₀, x))
      (hu.continuous.comp (Continuous.prodMk_right r₀)) M fun _ ↦ huM _
    refine FiniteMeasure.tendsto_integral_of_tendstoUniformly (f := f) (hν r₀ hr₀)
      (Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_)
      (.of_forall fun r ↦ (hu.continuous.comp (Continuous.prodMk_right r)).aestronglyMeasurable)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds r₀ (show 0 < ε / (M' + 1) by
      positivity))] with r hr x
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hlip : ‖u (r₀, x) - u (r, x)‖ ≤ M' * |r₀ - r| := by
      simpa [Prod.norm_def] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun p _ ↦ hud p) (fun p _ ↦ hDu p) (mem_univ (r, x)) (mem_univ (r₀, x))
    calc dist (f x) (u (r, x)) = ‖u (r₀, x) - u (r, x)‖ := by simp [f, dist_eq_norm]
      _ ≤ M' * (ε / (M' + 1)) := hlip.trans <| by
        rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hr.le hM'
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hi₁ := hc.integrableOn_integral_fderiv_of_norm_fderiv_le hDu
  have hi₂ := hc.integrableOn_source_integral_of_norm_le hu.continuous.stronglyMeasurable huM
  have hweak := (hc.hasWeakLineDerivOn_integral hu huM hDu).integral_eq_sub
    (hi₁.add hi₂) hcont EventuallyEq.rfl hs ht
  rwa [intervalIntegral.integral_add
    ((integrableOn_Icc_of_Ioo hi₁).mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
    ((integrableOn_Icc_of_Ioo hi₂).mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable] at hweak

/-- **Mass balance.** Along a narrowly continuous solution `ν : ℝ → FiniteMeasure E`,
`(ν t).real univ - (ν s).real univ = ∫ r in s..t, (h r).real univ` for all `s, t ∈ [a, b]`. -/
theorem measureReal_univ_sub_eq_intervalIntegral {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (ν t : Measure E).real univ - (ν s : Measure E).real univ = ∫ r in s..t, (h r).real univ := by
  have h1 := hc.intervalIntegral_integral_fderiv_eq_sub hν (u := fun _ ↦ (1 : ℝ)) contDiff_const
    (M := 1) (fun _ ↦ by simp) (M' := 0) (fun _ ↦ by simp) hs ht
  simp only [fderiv_fun_const, zero_apply, integral_zero,
    intervalIntegral.integral_zero, zero_add, integral_const, smul_eq_mul, mul_one] at h1
  exact h1.symm

end IsContinuityEquationWithSource

/-! ### Duhamel representation and uniqueness for Lipschitz velocity fields -/

section Duhamel

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma flow_comp {L : ℝ≥0} {v : ℝ → E → E} (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    (s r t : ℝ) (x : E) : Φ r t (Φ s r x) = Φ s t x :=
  congrFun (ODE_solution_unique_univ (v := v) (s := fun _ ↦ univ) (t₀ := r)
    (f := fun τ ↦ Φ r τ (Φ s r x)) (g := fun τ ↦ Φ s τ x) (fun τ ↦ (hv_lip τ).lipschitzOnWith)
    (fun τ ↦ ⟨hΦ_deriv r (Φ s r x) τ, trivial⟩) (fun τ ↦ ⟨hΦ_deriv s x τ, trivial⟩)
    (hΦ_id r (Φ s r x))) t

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma dist_flow_le {L : ℝ≥0} {v : ℝ → E → E} (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    (s t : ℝ) (x y : E) : dist (Φ s t x) (Φ s t y) ≤ dist x y * Real.exp (L * |t - s|) := by
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.2 hst)] using dist_le_of_trajectories_ODE (v := v) (K := L)
      (a := s) (b := t) (f := fun τ ↦ Φ s τ x) (g := fun τ ↦ Φ s τ y) (δ := dist x y) hv_lip
      (continuous_iff_continuousAt.2 fun τ ↦ (hΦ_deriv s x τ).continuousAt).continuousOn
      (fun τ _ ↦ (hΦ_deriv s x τ).hasDerivWithinAt)
      (continuous_iff_continuousAt.2 fun τ ↦ (hΦ_deriv s y τ).continuousAt).continuousOn
      (fun τ _ ↦ (hΦ_deriv s y τ).hasDerivWithinAt) (by simp [hΦ_id]) t ⟨hst, le_rfl⟩
  · let w : ℝ → E → E := fun τ z ↦ -v (s - τ) z
    have hrev (z : E) (τ : ℝ) : HasDerivAt (fun r ↦ Φ s (s - r) z) (w τ (Φ s (s - τ) z)) τ := by
      simpa [w, Function.comp_def] using
        (hΦ_deriv s z (s - τ)).scomp τ ((hasDerivAt_const τ s).sub (hasDerivAt_id τ))
    simpa [sub_sub_cancel, abs_of_nonpos (sub_nonpos.2 hts)] using
      dist_le_of_trajectories_ODE (v := w) (K := L) (a := 0) (b := s - t)
        (f := fun τ ↦ Φ s (s - τ) x) (g := fun τ ↦ Φ s (s - τ) y) (δ := dist x y)
        (fun τ ↦ (hv_lip (s - τ)).neg)
        (continuous_iff_continuousAt.2 fun τ ↦ (hrev x τ).continuousAt).continuousOn
        (fun τ _ ↦ (hrev x τ).hasDerivWithinAt)
        (continuous_iff_continuousAt.2 fun τ ↦ (hrev y τ).continuousAt).continuousOn
        (fun τ _ ↦ (hrev y τ).hasDerivWithinAt) (by simp [hΦ_id]) (s - t) ⟨sub_nonneg.2 hts, le_rfl⟩

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma continuous_flow_snd {L : ℝ≥0} {v : ℝ → E → E} (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    (t : ℝ) : Continuous fun p : ℝ × E ↦ Φ t p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨r, y⟩ ↦ ?_
  have hc : Continuous fun p : ℝ × E ↦ dist y p.2 * Real.exp (L * |p.1 - t|) := by fun_prop
  exact ((continuous_iff_continuousAt.2 fun r' ↦ (hΦ_deriv t y r').continuousAt).continuousAt.comp
    continuous_fst.continuousAt).congr_dist (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun p ↦ dist_flow_le hv_lip hΦ_id hΦ_deriv t p.1 y p.2)
      (by simpa using (hc.continuousAt (x := (r, y))).tendsto))

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma continuous_flow_fst {L : ℝ≥0} {v : ℝ → E → E} (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    (t : ℝ) : Continuous fun p : ℝ × E ↦ Φ p.1 t p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨r, x⟩ ↦ ?_
  have hcont_r : Continuous fun r' ↦ Φ r r' x :=
    continuous_iff_continuousAt.2 fun r' ↦ (hΦ_deriv r x r').continuousAt
  have hc : Continuous fun p : ℝ × E ↦ dist (Φ r p.1 x) p.2 * Real.exp (L * |t - p.1|) :=
    ((hcont_r.comp continuous_fst).dist continuous_snd).mul (by fun_prop)
  refine tendsto_const_nhds.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_)
    (by simpa [hΦ_id] using (hc.continuousAt (x := (r, x))).tendsto))
  dsimp only; rw [← flow_comp hv_lip hΦ_id hΦ_deriv r p.1 t x]
  exact dist_flow_le hv_lip hΦ_id hΦ_deriv p.1 t (Φ r p.1 x) p.2

private lemma abs_fderiv_convolution_left_apply_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] {m : Measure G} [SFinite m]
    [m.IsAddLeftInvariant] [m.IsNegInvariant] {ρ u : G → ℝ}
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y ∂m = 1) (hu : LocallyIntegrable u m) {x d : G} {c : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ Function.support ρ, |u (x - z + s • d) - u (x - z)| ≤ s * c) :
    |fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, m] u) x d| ≤ c := by
  have hup : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, m] u) x d ≤ c :=
    hρc.fderiv_convolution_left_apply_le hρ hρ0 hρ1 hu <|
      h.mono fun s hs z hz ↦ by linarith [le_abs_self (u (x - z + s • d) - u (x - z)), hs z hz]
  have hneg := hρc.fderiv_convolution_left_apply_le hρ hρ0 hρ1 hu.neg (x := x) (d := d) (c := c) <|
    h.mono fun s hs z hz ↦ by
      simp only [Pi.neg_apply]; linarith [neg_le_abs (u (x - z + s • d) - u (x - z)), hs z hz]
  rw [show ρ ⋆[lsmul ℝ ℝ, m] (-u) = -(ρ ⋆[lsmul ℝ ℝ, m] u) by
    ext y; simp [convolution_def, integral_neg], fderiv_neg, neg_apply] at hneg
  exact abs_le.2 ⟨by linarith, hup⟩

private lemma eventually_abs_fderiv_mollified_pullback_le {L K : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {t : ℝ} (ht : t ∈ Icc a b) {ψ : E → ℝ} (hψ_lip : LipschitzWith K ψ)
    (hψc : HasCompactSupport ψ) {β : ℕ → ContDiffBump (0 : ℝ × E)}
    (hrOut : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ r ∈ Ioo a b, ∀ x : E,
      |fderiv ℝ ((β n).normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar]
        fun q : ℝ × E ↦ ψ (Φ q.1 t q.2)) (r, x) (1, v r x)| ≤
        ((K : ℝ) * Real.exp (L * (b - a + 2))) * η := by
  let u : ℝ × E → ℝ := fun q ↦ ψ (Φ q.1 t q.2)
  have hloc : LocallyIntegrable u Measure.addHaar :=
    (hψ_lip.continuous.comp (continuous_flow_fst hv_lip hΦ_id hΦ_deriv t)).locallyIntegrable
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨R', hR'⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E) R))
    |>.exists_bound_of_continuousOn
      (continuous_flow_snd hv_lip hΦ_id hΦ_deriv t).continuousOn (s := Icc (a - 1) (b + 1) ×ˢ _)
  set R₁ : ℝ := max R' 0
  have hu_zero {r' : ℝ} (hr' : r' ∈ Icc (a - 1) (b + 1)) {x' : E} (hx' : R₁ < ‖x'‖) :
      u (r', x') = 0 := by
    by_contra hne
    have hle := hR' (r', Φ r' t x') ⟨hr', hR (subset_tsupport ψ hne)⟩
    rw [flow_comp hv_lip hΦ_id hΦ_deriv r' t r' x', hΦ_id] at hle
    exact not_le_of_gt hx' (hle.trans (le_max_left _ _))
  let Kcomp : Set (ℝ × E) := Icc (a - 1) (b + 1) ×ˢ closedBall (0 : E) (R₁ + 2)
  have hKcomp : IsCompact Kcomp := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨V₀, hV₀⟩ := hKcomp.exists_bound_of_continuousOn hv_cont.continuousOn
  set V : ℝ := max V₀ 0
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.1
    (hKcomp.uniformContinuousOn_of_continuous hv_cont.continuousOn) η hη
  let CLip : ℝ := (K : ℝ) * Real.exp (L * (b - a + 2))
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  filter_upwards [hrOut.eventually (gt_mem_nhds (lt_min hhalf_pos (half_pos hρ_pos)))]
    with n hn r hr x
  refine abs_fderiv_convolution_left_apply_le (β n).hasCompactSupport_normed
    (β n).contDiff_normed (β n).nonneg_normed (β n).integral_normed hloc ?_
  have hn_half : (β n).rOut < 1 / 2 := hn.trans_le (min_le_left _ _)
  have hn_rho : (β n).rOut < ρ / 2 := hn.trans_le (min_le_right _ _)
  by_cases hx : R₁ + 1 < ‖x‖
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hhalf_pos (show 0 < 1 / (2 * (‖v r x‖ + 1)) by
      positivity))] with δ hδ z hz
    rw [(β n).support_normed_eq, mem_ball_zero_iff] at hz
    have hτ : |z.1| < 1 / 2 := (norm_fst_le z).trans_lt (hz.trans hn_half)
    have hy : ‖z.2‖ < 1 / 2 := (norm_snd_le z).trans_lt (hz.trans hn_half)
    have hδ_half : δ < 1 / 2 := hδ.2.trans_le (min_le_left _ _)
    have hδv : δ * ‖v r x‖ < 1 / 2 := by
      have h1 := (lt_div_iff₀ (by positivity)).1 (hδ.2.trans_le (min_le_right _ _))
      nlinarith [hδ.1, norm_nonneg (v r x)]
    have hx'δ : R₁ < ‖x - z.2 + δ • v r x‖ := by
      have h1 := norm_sub_norm_le (x - z.2) (-(δ • v r x))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hδ.1.le] at h1
      linarith [norm_sub_norm_le x z.2]
    rw [show (r, x) - z + δ • (1, v r x) = (r - z.1 + δ, x - z.2 + δ • v r x) by ext <;> simp,
      show (r, x) - z = (r - z.1, x - z.2) by ext <;> simp,
      hu_zero ⟨by linarith [hr.1, hδ.1, (abs_lt.1 hτ).2],
        by linarith [hr.2, (abs_lt.1 hτ).1]⟩ hx'δ,
      hu_zero ⟨by linarith [hr.1, (abs_lt.1 hτ).2], by linarith [hr.2, (abs_lt.1 hτ).1]⟩
        (by linarith [norm_sub_norm_le x z.2]), sub_self, abs_zero]
    exact mul_nonneg hδ.1.le (mul_nonneg (by positivity) hη.le)
  · push Not at hx
    have hgron0 : Tendsto (gronwallBound 0 L V) (𝓝 0) (𝓝 0) := by
      simpa [gronwallBound_x0] using
        (continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_gronwallBound 0 L V τ).continuousAt)
          |>.tendsto 0
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.1
      (Metric.tendsto_nhds.1 hgron0 (min (1 / 2) (ρ / 2)) (lt_min hhalf_pos (half_pos hρ_pos)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hhalf_pos (half_pos hρ_pos)) hδ₁_pos)]
      with δ hδ z hz
    rw [(β n).support_normed_eq, mem_ball_zero_iff] at hz
    have hτ_half : |z.1| < 1 / 2 := (norm_fst_le z).trans_lt (hz.trans hn_half)
    have hy_half : ‖z.2‖ < 1 / 2 := (norm_snd_le z).trans_lt (hz.trans hn_half)
    have hy_rho : ‖z.2‖ < ρ / 2 := (norm_snd_le z).trans_lt (hz.trans hn_rho)
    have hδ_half : δ < 1 / 2 := hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_rho : δ < ρ / 2 := hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    set r' : ℝ := r - z.1
    set x' : E := x - z.2
    have hrx_mem : (r, x) ∈ Kcomp :=
      ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by rw [mem_closedBall_zero_iff]; linarith⟩
    have hx'_norm : ‖x'‖ ≤ R₁ + 3 / 2 := (norm_sub_le x z.2).trans (by linarith)
    have hr'_lo : a - 1 / 2 ≤ r' := by linarith [hr.1, (abs_lt.1 hτ_half).2]
    have hr'_hi : r' ≤ b + 1 / 2 := by linarith [hr.2, (abs_lt.1 hτ_half).1]
    have hv_diff (σ : ℝ) (hσ : σ ∈ Icc r' (r' + δ)) : ‖v r x - v σ (Φ r' σ x')‖ ≤ η := by
      have hg : dist (Φ r' σ x') x' < min (1 / 2) (ρ / 2) := by
        have h1 := dist_le_of_approx_trajectories_ODE (v := v) (K := L) (a := r') (b := r' + δ)
          (f := fun τ ↦ Φ r' τ x') (f' := fun τ ↦ v τ (Φ r' τ x')) (εf := 0)
          (g := fun _ ↦ x') (g' := fun _ ↦ 0) (εg := V) (δ := 0) hv_lip
          (continuous_iff_continuousAt.2 fun τ ↦ (hΦ_deriv r' x' τ).continuousAt).continuousOn
          (fun τ _ ↦ (hΦ_deriv r' x' τ).hasDerivWithinAt) (fun _ _ ↦ by simp)
          continuousOn_const (fun τ _ ↦ (hasDerivAt_const τ x').hasDerivWithinAt)
          (fun τ hτ ↦ by
            rw [dist_zero_left]
            exact (hV₀ (τ, x') ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
              by rw [mem_closedBall_zero_iff]; linarith⟩).trans (le_max_left _ _))
          (by simp [hΦ_id]) σ hσ
        rw [zero_add] at h1
        have h3 := hδ₁ (y := δ) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ.2.trans_le (min_le_right _ _))
        rw [Real.dist_eq, sub_zero] at h3
        exact h1.trans_lt ((gronwallBound_mono le_rfl (le_max_right V₀ 0) L.coe_nonneg
          (by linarith [hσ.2])).trans_lt ((le_abs_self _).trans_lt h3))
      have hσ_mem : (σ, Φ r' σ x') ∈ Kcomp := ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, by
        rw [mem_closedBall_zero_iff]
        have : ‖Φ r' σ x'‖ ≤ ‖x'‖ + dist (Φ r' σ x') x' := by
          rw [dist_eq_norm]; linarith [norm_sub_norm_le (Φ r' σ x') x']
        linarith [hg.trans_le (min_le_left _ _)]⟩
      have hdist : dist (r, x) (σ, Φ r' σ x') < ρ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [Real.dist_eq, show r - σ = z.1 - (σ - r') by simp [r']; ring]
          have hτ_rho : |z.1| < ρ / 2 := (norm_fst_le z).trans_lt (hz.trans hn_rho)
          have h1 := (abs_sub z.1 (σ - r')).trans_eq (by rw [abs_of_nonneg (sub_nonneg.2 hσ.1)])
          linarith [hσ.2]
        · calc dist x (Φ r' σ x') ≤ dist x x' + dist x' (Φ r' σ x') := dist_triangle _ _ _
            _ = ‖z.2‖ + dist (Φ r' σ x') x' := by
              rw [dist_eq_norm, show x - x' = z.2 by simp [x'], dist_comm]
            _ < ρ / 2 + ρ / 2 := add_lt_add hy_rho (hg.trans_le (min_le_right _ _))
            _ = ρ := add_halves ρ
      rw [← dist_eq_norm]
      exact (hρ (r, x) hrx_mem (σ, Φ r' σ x') hσ_mem hdist).le
    have hcont_vΦ : Continuous fun σ ↦ v σ (Φ r' σ x') :=
      hv_cont.comp (continuous_id.prodMk
        (continuous_iff_continuousAt.2 fun σ ↦ (hΦ_deriv r' x' σ).continuousAt))
    have hstep_err : dist (x' + δ • v r x) (Φ r' (r' + δ) x') ≤ δ * η := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r') (b := r' + δ)
        (f := fun σ ↦ Φ r' σ x') (f' := fun σ ↦ v σ (Φ r' σ x'))
        (fun σ _ ↦ hΦ_deriv r' x' σ) (hcont_vΦ.intervalIntegrable r' (r' + δ))
      rw [hΦ_id] at hftc
      rw [dist_eq_norm, show (x' + δ • v r x) - Φ r' (r' + δ) x' =
          ∫ σ in r'..(r' + δ), (v r x - v σ (Φ r' σ x')) by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hcont_vΦ.intervalIntegrable r' (r' + δ)),
          intervalIntegral.integral_const, add_sub_cancel_left, hftc]; abel]
      simpa [abs_of_pos hδ.1, mul_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := r') (b := r' + δ) (C := η)
          fun σ hσ ↦ by rw [uIoc_of_le (by linarith [hδ.1])] at hσ; exact hv_diff σ ⟨hσ.1.le, hσ.2⟩
    have htime : |t - (r' + δ)| ≤ b - a + 2 :=
      abs_le.2 ⟨by linarith [ht.1, hr'_hi, hδ_half], by linarith [ht.2, hr'_lo, hδ.1]⟩
    rw [show (r, x) - z + δ • (1, v r x) = (r' + δ, x' + δ • v r x) by ext <;> simp [r', x'],
      show (r, x) - z = (r', x') by ext <;> simp [r', x']]
    change |ψ (Φ (r' + δ) t (x' + δ • v r x)) - ψ (Φ r' t x')| ≤ δ * (CLip * η)
    rw [← flow_comp hv_lip hΦ_id hΦ_deriv r' (r' + δ) t x', ← Real.dist_eq]
    exact (hψ_lip.dist_le_mul _ _).trans <| (mul_le_mul_of_nonneg_left
      (dist_flow_le hv_lip hΦ_id hΦ_deriv (r' + δ) t _ _) K.coe_nonneg).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul hstep_err
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htime L.coe_nonneg))
        (Real.exp_nonneg _) (mul_nonneg hδ.1.le hη.le)) K.coe_nonneg).trans_eq
      (by simp [CLip]; ring)

private lemma duhamel_of_lipschitzWith_hasCompactSupport {L K : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {ψ : E → ℝ} (hψ_lip : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x ∂(ν t : Measure E) =
      (∫ x, ψ (Φ s t x) ∂(ν s : Measure E)) + ∫ r in s..t, ∫ x, ψ (Φ r t x) ∂h r := by
  let m : Measure (ℝ × E) := Measure.addHaar
  let u : ℝ × E → ℝ := fun q ↦ ψ (Φ q.1 t q.2)
  have hu_cont : Continuous u :=
    hψ_lip.continuous.comp (continuous_flow_fst hv_lip hΦ_id hΦ_deriv t)
  obtain ⟨M, hM⟩ := hψ_lip.continuous.bounded_above_of_compact_support hψc
  have huM (q : ℝ × E) : ‖u q‖ ≤ M := hM _
  have hloc : LocallyIntegrable u m := hu_cont.locallyIntegrable
  let β (n : ℕ) : ContDiffBump (0 : ℝ × E) :=
    ContDiffBump.shrinking (show (0 : ℝ) < 1 / 4 by norm_num) n
  have hrOut := ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ × E))
    (by norm_num : (0 : ℝ) < 1 / 4)
  let un (n : ℕ) : ℝ × E → ℝ := (β n).normed m ⋆[lsmul ℝ ℝ, m] u
  have hun_cd (n : ℕ) : ContDiff ℝ 1 (un n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (β n).contDiff_normed hloc
  have hun_M (n : ℕ) (q : ℝ × E) : ‖un n q‖ ≤ M :=
    norm_convolution_lsmul_le_of_forall_norm_le (β n).support_normed_eq.subset
      (β n).nonneg_normed (β n).integral_normed fun _ _ ↦ huM _
  have hun_lim (q : ℝ × E) : Tendsto (fun n ↦ un n q) atTop (𝓝 (u q)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hrOut hu_cont q
  have hlim_bd (r₀ : ℝ) :
      Tendsto (fun n ↦ ∫ x, un n (r₀, x) ∂(ν r₀ : Measure E)) atTop
        (𝓝 (∫ x, u (r₀, x) ∂(ν r₀ : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((hun_cd n).continuous.comp (Continuous.prodMk_right r₀)).aestronglyMeasurable)
      (integrable_const M) (fun n ↦ ae_of_all _ fun _ ↦ hun_M n _)
      (ae_of_all _ fun x ↦ hun_lim (r₀, x))
  have hlim_tr :
      Tendsto (fun n ↦ ∫ r in s..t, ∫ x, fderiv ℝ (un n) (r, x) (1, v r x) ∂(ν r : Measure E))
        atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let CLip : ℝ := (K : ℝ) * Real.exp (L * (b - a + 2))
    have hCLip0 : 0 ≤ CLip := by positivity
    set Imass : ℝ := ∫ r in Ioo a b, (ν r : Measure E).real univ
    have hImass_nonneg : 0 ≤ Imass := integral_nonneg fun _ ↦ measureReal_nonneg
    set η : ℝ := ε / ((CLip + 1) * (Imass + 1))
    have hη : 0 < η := by positivity
    filter_upwards [eventually_abs_fderiv_mollified_pullback_le hv_cont hv_lip hΦ_id hΦ_deriv ht
      hψ_lip hψc hrOut hη] with n hn
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    have hsub : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
    have hint_mass := integrableOn_Icc_of_Ioo hc.integrableOn_measureReal_univ
    have hDu : ∀ q, ‖fderiv ℝ (un n) q‖ ≤ _ :=
      ((β n).hasCompactSupport_normed (μ := m)).norm_fderiv_convolution_left_le
        (β n).contDiff_normed hloc huM
    have hfI := (integrableOn_Icc_of_Ioo
      (hc.integrableOn_integral_fderiv_of_norm_fderiv_le hDu).norm).mono_set hsub
    have hae : ∀ᵐ r ∂volume.restrict (uIoc s t), r ∈ Ioo a b :=
      ae_restrict_of_ae_restrict_of_subset hsub <| by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
    have hbound_int :=
      calc ‖∫ r in s..t, ∫ x, fderiv ℝ (un n) (r, x) (1, v r x) ∂(ν r : Measure E)‖
          ≤ ∫ r in uIoc s t, ‖∫ x, fderiv ℝ (un n) (r, x) (1, v r x) ∂(ν r : Measure E)‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
        _ ≤ ∫ r in uIoc s t, (CLip * η) * (ν r : Measure E).real univ :=
            setIntegral_mono_ae_restrict hfI ((hint_mass.mono_set hsub).const_mul _) <|
              hae.mono fun r hr ↦ norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs]; exact hn r hr x)
        _ ≤ ∫ r in Icc a b, (CLip * η) * (ν r : Measure E).real univ :=
            setIntegral_mono_set (hint_mass.const_mul _)
              (ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg hCLip0 hη.le) measureReal_nonneg)
              hsub.eventuallySubset
        _ = (CLip * η) * Imass := by
            rw [integral_const_mul, setIntegral_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := a)
              (b := b)).symm]
    refine hbound_int.trans_lt ?_
    calc (CLip * η) * Imass = ε * ((CLip * Imass) / ((CLip + 1) * (Imass + 1))) := by
          simp only [η]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by nlinarith)) hε
      _ = ε := mul_one ε
  have hfinal := tendsto_nhds_unique
    ((hlim_tr.add (hc.tendsto_source_intervalIntegral hs ht (fun n ↦ (hun_cd n).continuous)
      hun_M hun_lim)).congr fun n ↦
        hc.intervalIntegral_integral_fderiv_eq_sub hν (hun_cd n) (hun_M n)
          ((β n).hasCompactSupport_normed.norm_fderiv_convolution_left_le
            (β n).contDiff_normed hloc huM) hs ht)
    ((hlim_bd t).sub (hlim_bd s))
  rw [zero_add, show (fun x ↦ u (t, x)) = ψ by ext x; simp [u, hΦ_id]] at hfinal
  linarith

private lemma duhamel_of_tendsto {L : ℝ≥0} {v : ℝ → E → E} (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {ψn : ℕ → E → ℝ} {ψ : E → ℝ} (hψn_cont : ∀ n, Continuous (ψn n))
    {M : ℝ} (hψn_M : ∀ n x, ‖ψn n x‖ ≤ M) (hψn_lim : ∀ x, Tendsto (fun n ↦ ψn n x) atTop (𝓝 (ψ x)))
    (heq : ∀ n, ∫ x, ψn n x ∂(ν t : Measure E) =
      (∫ x, ψn n (Φ s t x) ∂(ν s : Measure E)) + ∫ r in s..t, ∫ x, ψn n (Φ r t x) ∂h r) :
    ∫ x, ψ x ∂(ν t : Measure E) =
      (∫ x, ψ (Φ s t x) ∂(ν s : Measure E)) + ∫ r in s..t, ∫ x, ψ (Φ r t x) ∂h r := by
  have hΦ_cont := continuous_flow_fst hv_lip hΦ_id hΦ_deriv t
  exact tendsto_nhds_unique
    ((tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hψn_cont n).aestronglyMeasurable) (integrable_const M)
      (fun n ↦ ae_of_all _ fun _ ↦ hψn_M n _) (ae_of_all _ fun _ ↦ hψn_lim _)).congr heq)
    ((tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((hψn_cont n).comp (hΦ_cont.comp (Continuous.prodMk_right s))).aestronglyMeasurable)
      (integrable_const M) (fun n ↦ ae_of_all _ fun _ ↦ hψn_M n _)
      (ae_of_all _ fun _ ↦ hψn_lim _)).add
      (hc.tendsto_source_intervalIntegral hs ht (fn := fun n q ↦ ψn n (Φ q.1 t q.2))
        (f := fun q ↦ ψ (Φ q.1 t q.2)) (fun n ↦ (hψn_cont n).comp hΦ_cont)
        (fun n _ ↦ hψn_M n _) (fun _ ↦ hψn_lim _)))

namespace IsContinuityEquationWithSource

/-- **Duhamel representation formula for `C¹` compactly supported test functions.** For a narrowly
continuous solution `ν` on `[a, b]` with jointly continuous, uniformly spatially Lipschitz `v` and
flow `Φ`, and any `C¹` compactly supported `ψ : E → ℝ`,
`∫ x, ψ x ∂νₜ = (∫ x, ψ (Φ s t x) ∂νₛ) + ∫ r in s..t, ∫ x, ψ (Φ r t x) ∂hᵣ`. -/
theorem integral_eq_duhamel_of_contDiff {L : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x ∂(ν t : Measure E) =
      (∫ x, ψ (Φ s t x) ∂(ν s : Measure E)) + ∫ r in s..t, ∫ x, ψ (Φ r t x) ∂h r := by
  obtain ⟨K, hK⟩ :=
    (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hψc.fderiv ℝ)
  have hLip : LipschitzWith ⟨K, (norm_nonneg _).trans (hK 0)⟩ ψ :=
    lipschitzWith_of_nnNorm_fderiv_le (hψ.differentiable one_ne_zero) fun x ↦
      NNReal.coe_le_coe.1 (hK x)
  exact duhamel_of_lipschitzWith_hasCompactSupport hv_cont hv_lip hΦ_id hΦ_deriv hc hν hs ht
    hLip hψc

/-- **Duhamel representation formula for compactly supported continuous test functions.** -/
theorem integral_eq_duhamel_of_compactlySupported {L : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (ψ : C_c(E, ℝ)) :
    ∫ x, ψ x ∂(ν t : Measure E) =
      (∫ x, ψ (Φ s t x) ∂(ν s : Measure E)) + ∫ r in s..t, ∫ x, ψ (Φ r t x) ∂h r := by
  let m : Measure E := Measure.addHaar
  let ρ (n : ℕ) : ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos n
  let ψn (n : ℕ) : E → ℝ := (ρ n).normed m ⋆[lsmul ℝ ℝ, m] ψ
  obtain ⟨M, hM⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  have hψn_cd (n : ℕ) : ContDiff ℝ 1 (ψn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (ρ n).contDiff_normed
      ψ.continuous.locallyIntegrable
  refine duhamel_of_tendsto hv_lip hΦ_id hΦ_deriv hc hs ht (fun n ↦ (hψn_cd n).continuous)
    (M := M) (fun n _ ↦ norm_convolution_lsmul_le_of_forall_norm_le
      (ρ n).support_normed_eq.subset (ρ n).nonneg_normed (ρ n).integral_normed fun _ _ ↦ hM _)
    (fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) ψ.continuous x)
    fun n ↦ hc.integral_eq_duhamel_of_contDiff hv_cont hv_lip hΦ_id hΦ_deriv hν hs ht
      (hψn_cd n) ((ρ n).hasCompactSupport_normed.convolution _ ψ.hasCompactSupport)

/-- **Duhamel representation formula for bounded continuous test functions.** -/
theorem integral_eq_duhamel {L : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (ψ : E →ᵇ ℝ) :
    ∫ x, ψ x ∂(ν t : Measure E) =
      (∫ x, ψ (Φ s t x) ∂(ν s : Measure E)) + ∫ r in s..t, ∫ x, ψ (Φ r t x) ∂h r := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hscale : Tendsto scale atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  let ψc (n : ℕ) : C_c(E, ℝ) :=
    ⟨⟨fun x ↦ χ (scale n • x) * ψ x,
      (χ.continuous.comp (continuous_const.smul continuous_id)).mul ψ.continuous⟩,
      (χ.hasCompactSupport.comp_homeomorph
        (Homeomorph.smulOfNeZero (scale n) (by positivity))).mul_right⟩
  refine duhamel_of_tendsto hv_lip hΦ_id hΦ_deriv hc hs ht (fun n ↦ (ψc n).continuous) (M := ‖ψ‖)
    (fun n x ↦ by
      change ‖χ (scale n • x) * ψ x‖ ≤ ‖ψ‖
      rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_mul χ.le_one (ψ.norm_coe_le_norm x) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    (fun x ↦ by
      have hc0 := (χ.continuous.tendsto (0 : E)).comp (by simpa using hscale.smul_const x)
      rw [χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))] at hc0
      simpa [ψc] using hc0.mul_const (ψ x))
    fun n ↦ hc.integral_eq_duhamel_of_compactlySupported hv_cont hv_lip hΦ_id hΦ_deriv hν hs ht
      (ψc n)

/-- **Uniqueness for the continuity equation with source.** Two narrowly continuous solutions on
`[a, b]` with the same jointly continuous, uniformly spatially Lipschitz velocity field `v`
(admitting a global flow `Φ`), same source `h`, and same initial value at `a` agree on `[a, b]`. -/
theorem eq_of_eq_left {L : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν₁ ν₂ : ℝ → FiniteMeasure E}
    (hc₁ : IsContinuityEquationWithSource (fun t ↦ (ν₁ t : Measure E)) v h a b)
    (hc₂ : IsContinuityEquationWithSource (fun t ↦ (ν₂ t : Measure E)) v h a b)
    (hν₁ : ContinuousOn ν₁ (Icc a b)) (hν₂ : ContinuousOn ν₂ (Icc a b))
    (ha : ν₁ a = ν₂ a) {t : ℝ} (ht : t ∈ Icc a b) : ν₁ t = ν₂ t := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  refine FiniteMeasure.ext_of_forall_integral_eq fun ψ ↦ ?_
  rw [hc₁.integral_eq_duhamel hv_cont hv_lip hΦ_id hΦ_deriv hν₁ ha_mem ht ψ,
    hc₂.integral_eq_duhamel hv_cont hv_lip hΦ_id hΦ_deriv hν₂ ha_mem ht ψ, ha]

/-- **Closed-set Duhamel formula.** For every closed set `F ⊆ E` and all `s, t ∈ [a, b]`,
`(ν t).real F = (ν s).real (Φ s t ⁻¹' F) + ∫ r in s..t, (h r).real (Φ r t ⁻¹' F)`. -/
theorem measureReal_eq_duhamel_of_isClosed {L : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {F : Set E} (hF : IsClosed F) :
    (ν t : Measure E).real F =
      (ν s : Measure E).real (Φ s t ⁻¹' F) + ∫ r in s..t, (h r).real (Φ r t ⁻¹' F) := by
  let δs (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hδs_pos (n : ℕ) : 0 < δs n := by positivity
  have hδs_lim : Tendsto δs atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  let ψn (n : ℕ) : E →ᵇ ℝ :=
    .ofNormedAddCommGroup (fun x ↦ (thickenedIndicator (hδs_pos n) F x : ℝ))
      (NNReal.continuous_coe.comp (thickenedIndicator (hδs_pos n) F).continuous) 1 fun x ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast thickenedIndicator_le_one (hδs_pos n) F x
  have hlim_nn := thickenedIndicator_tendsto_indicator_closure hδs_pos hδs_lim F
  rw [hF.closure_eq, tendsto_pi_nhds] at hlim_nn
  have hduh := duhamel_of_tendsto hv_lip hΦ_id hΦ_deriv hc hs ht (fun n ↦ (ψn n).continuous)
    (ψ := F.indicator 1) (M := 1) (fun n x ↦ by
      change ‖(thickenedIndicator (hδs_pos n) F x : ℝ)‖ ≤ 1
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hδs_pos n) F x)
    (fun x ↦ by
      have heq : F.indicator (1 : E → ℝ) x = ↑(F.indicator (fun _ ↦ (1 : ℝ≥0)) x) := by
        by_cases hx : x ∈ F <;> simp [hx]
      simpa only [heq, Function.comp_def, ψn,
        BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
        (NNReal.continuous_coe.tendsto _).comp (hlim_nn x))
    (fun n ↦ hc.integral_eq_duhamel hv_cont hv_lip hΦ_id hΦ_deriv hν hs ht (ψn n))
  have hind (r : ℝ) (μ₀ : Measure E) :
      ∫ x, F.indicator (1 : E → ℝ) (Φ r t x) ∂μ₀ = μ₀.real (Φ r t ⁻¹' F) := by
    have hcont : Continuous (Φ r t) :=
      (continuous_flow_snd hv_lip hΦ_id hΦ_deriv r).comp (continuous_const.prodMk continuous_id)
    have hcomp : (fun x ↦ F.indicator (1 : E → ℝ) (Φ r t x)) = (Φ r t ⁻¹' F).indicator 1 := by
      ext x; by_cases hx : Φ r t x ∈ F <;> simp [hx]
    rw [hcomp, integral_indicator_one (hF.preimage hcont).measurableSet]
  simpa only [integral_indicator_one hF.measurableSet, hind] using hduh

/-- **Absolute continuity preservation.** If `(ν s : Measure E) ≪ m` and `h r ≪ m` for a.e.
`r ∈ (a, b)` with respect to an additive Haar measure `m`, then `(ν t : Measure E) ≪ m` for all
`s, t ∈ [a, b]`. -/
theorem absolutelyContinuous_of_isAddHaarMeasure {m : Measure E} [m.IsAddHaarMeasure]
    {L : ℝ≥0} {v : ℝ → E → E} (hv_cont : Continuous (uncurry v))
    (hv_lip : ∀ t, LipschitzWith L (v t)) {Φ : ℝ → ℝ → E → E}
    (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hνs : (ν s : Measure E) ≪ m) (hh : ∀ᵐ r ∂volume.restrict (Ioo a b), h r ≪ m) :
    (ν t : Measure E) ≪ m := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hmA ↦ ?_
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
  simp only [ENNReal.iSup_eq_zero]
  intro F hFA hF
  have hm_pre (r : ℝ) : m (Φ r t ⁻¹' F) = 0 := by
    have himg : Φ r t ⁻¹' F ⊆ Φ t r '' F := fun x hx ↦
      ⟨Φ r t x, hx, by rw [flow_comp hv_lip hΦ_id hΦ_deriv r t r x, hΦ_id]⟩
    have hLip : LipschitzWith (Real.exp (L * |r - t|)).toNNReal (Φ t r) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.coe_toNNReal _ (Real.exp_nonneg _), mul_comm]
        exact dist_flow_le hv_lip hΦ_id hΦ_deriv t r x y
    exact measure_mono_null himg
      (hLip.lipschitzOnWith.addHaar_image_eq_zero m m le_rfl (measure_mono_null hFA hmA))
  have hae : ∀ᵐ r ∂volume.restrict (uIoc s t), (h r).real (Φ r t ⁻¹' F) = 0 := by
    have hsub : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
    have hh' : ∀ᵐ r ∂volume.restrict (uIoc s t), h r ≪ m :=
      ae_restrict_of_ae_restrict_of_subset hsub <| by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hh'.mono fun r hr ↦ by simp [measureReal_def, hr (hm_pre r)]
  have hduh := hc.measureReal_eq_duhamel_of_isClosed hv_cont hv_lip hΦ_id hΦ_deriv hν hs ht hF
  rw [measureReal_def (μ := (ν s : Measure E)), hνs (hm_pre s), ENNReal.toReal_zero, zero_add,
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hae),
    intervalIntegral.integral_zero] at hduh
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hduh

/-- **Bounded-support preservation.** If `‖v r x‖ ≤ M` on `[a, b] × E`, `(ν s) B(0, R)ᶜ = 0`, and
`(h r) B(0, R)ᶜ = 0` for a.e. `r ∈ (a, b)`, then `(ν t) B(0, R + |t - s| * M)ᶜ = 0` for all
`s, t ∈ [a, b]`. -/
theorem measure_compl_closedBall_eq_zero {L : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSource (fun t ↦ (ν t : Measure E)) v h a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {M R : ℝ} (hM : ∀ r ∈ Icc a b, ∀ x, ‖v r x‖ ≤ M)
    (hνs : (ν s : Measure E) (closedBall (0 : E) R)ᶜ = 0)
    (hh : ∀ᵐ r ∂volume.restrict (Ioo a b), h r (closedBall (0 : E) R)ᶜ = 0) :
    (ν t : Measure E) (closedBall (0 : E) (R + |t - s| * M))ᶜ = 0 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs 0)
  rw [isClosed_closedBall.measurableSet.compl.measure_eq_iSup_isClosed_of_ne_top
    (measure_ne_top _ _)]
  simp only [ENNReal.iSup_eq_zero]
  intro F hFU hF
  have hpre {r : ℝ} (hr : r ∈ uIcc s t) : Φ r t ⁻¹' F ⊆ (closedBall (0 : E) R)ᶜ := by
    intro x hx hxR
    have hcont : Continuous fun τ ↦ v τ (Φ r τ x) :=
      hv_cont.comp (continuous_id.prodMk
        (continuous_iff_continuousAt.2 fun τ ↦ (hΦ_deriv r x τ).continuousAt))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := t)
      (fun τ _ ↦ hΦ_deriv r x τ) (hcont.intervalIntegrable r t)
    rw [hΦ_id] at hftc
    have hdist : ‖Φ r t x - x‖ ≤ |t - r| * M := by
      rw [← hftc, mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
        hM τ (uIcc_subset_Icc hs ht (uIcc_subset_uIcc hr right_mem_uIcc (uIoc_subset_uIcc hτ))) _
    have htr : |t - r| ≤ |t - s| := by
      rw [abs_sub_comm t r, abs_sub_comm t s, ← Real.dist_eq, ← Real.dist_eq]
      exact Real.dist_le_of_mem_uIcc hr right_mem_uIcc
    have hxF : R + |t - s| * M < ‖Φ r t x‖ := by
      simpa [mem_closedBall_zero_iff] using hFU hx
    have hxB : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hxR
    nlinarith [norm_le_norm_add_norm_sub' (Φ r t x) x]
  have hae : ∀ᵐ r ∂volume.restrict (uIoc s t), (h r).real (Φ r t ⁻¹' F) = 0 := by
    have hsub : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
    have hh' : ∀ᵐ r ∂volume.restrict (uIoc s t), h r (closedBall (0 : E) R)ᶜ = 0 :=
      ae_restrict_of_ae_restrict_of_subset hsub <| by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hh', ae_restrict_mem measurableSet_uIoc] with r hr hrm
    simp [measureReal_def, measure_mono_null (hpre (uIoc_subset_uIcc hrm)) hr]
  have hduh := hc.measureReal_eq_duhamel_of_isClosed hv_cont hv_lip hΦ_id hΦ_deriv hν hs ht hF
  rw [measureReal_def (μ := (ν s : Measure E)), measure_mono_null (hpre left_mem_uIcc) hνs,
    ENNReal.toReal_zero, zero_add,
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hae),
    intervalIntegral.integral_zero] at hduh
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hduh

end IsContinuityEquationWithSource

/-- **Homogeneous flow uniqueness.** A narrowly continuous curve `ν : ℝ → FiniteMeasure E` on
`[a, b]` solving `TauCeti.IsContinuityEquation` for jointly continuous, uniformly spatially
Lipschitz `v` with flow `Φ` satisfies `(ν t : Measure E) = (ν a : Measure E).map (Φ a t)`. -/
theorem eq_map_flow_of_isContinuityEquation {L : ℝ≥0} {v : ℝ → E → E}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    {Φ : ℝ → ℝ → E → E} (hΦ_id : ∀ s x, Φ s s x = x)
    (hΦ_deriv : ∀ s x τ, HasDerivAt (fun r ↦ Φ s r x) (v τ (Φ s τ x)) τ)
    {ν : ℝ → FiniteMeasure E}
    (hc : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b)
    (hν : ContinuousOn ν (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    (ν t : Measure E) = (ν a : Measure E).map (Φ a t) := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have hΦ_meas : Measurable (Φ a t) :=
    ((continuous_flow_snd hv_lip hΦ_id hΦ_deriv a).comp
      (continuous_const.prodMk continuous_id)).measurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
  have hduh := (isContinuityEquationWithSource_zero_iff.2 hc).integral_eq_duhamel
    hv_cont hv_lip hΦ_id hΦ_deriv hν ha_mem ht ψ
  simp only [Pi.zero_apply, integral_zero_measure, intervalIntegral.integral_zero, add_zero] at hduh
  rw [hduh, integral_map hΦ_meas.aemeasurable ψ.continuous.aestronglyMeasurable]

end Duhamel

/-! ### Non-vacuity and non-tautology witnesses -/

/-- **Positive witness on `ℝ`.** The growing point mass `t ↦ ENNReal.ofReal t • Measure.dirac 0`
solves the continuity equation on `(0, 1)` with zero velocity and constant Dirac source. -/
theorem isContinuityEquationWithSource_ofReal_smul_dirac :
    IsContinuityEquationWithSource (fun t ↦ ENNReal.ofReal t • Measure.dirac (0 : ℝ))
      (fun _ _ ↦ 0) (fun _ ↦ Measure.dirac (0 : ℝ)) 0 1 := by
  simpa using isContinuityEquationWithSource_add_smul_source (0 : Measure ℝ)
    (Measure.dirac (0 : ℝ)) zero_le_one

/-- **Negative witness on `ℝ`.** The growing point mass `t ↦ ENNReal.ofReal t • Measure.dirac 0`
does not solve the homogeneous continuity equation on `(0, 1)`, since its total mass grows from
`0` to `1`. -/
theorem not_isContinuityEquation_ofReal_smul_dirac :
    ¬ TauCeti.IsContinuityEquation (fun t ↦ ENNReal.ofReal t • Measure.dirac (0 : ℝ))
      (fun _ _ ↦ 0) 0 1 := by
  intro hc
  let ν : ℝ → FiniteMeasure ℝ := fun t ↦
    ⟨ENNReal.ofReal t • Measure.dirac (0 : ℝ), ⟨by simp [ENNReal.ofReal_lt_top]⟩⟩
  have hν_cont : ContinuousOn ν (Icc 0 1) :=
    Continuous.continuousOn <| continuous_iff_continuousAt.2 fun t₀ ↦
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ by
        simp_rw [show ∀ t : ℝ, ∫ x, f x ∂(ν t : Measure ℝ) = max t 0 * f 0 from fun t ↦ by
          simp [ν, integral_smul_measure, ENNReal.toReal_ofReal']]
        exact ((continuous_id.max continuous_const).mul continuous_const).continuousAt
  have hmass := hc.measure_univ_eq (ν := ν) hν_cont (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  simp [ν] at hmass

end MeasureTheory
