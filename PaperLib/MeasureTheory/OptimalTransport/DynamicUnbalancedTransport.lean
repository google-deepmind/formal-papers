/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
public import PaperLib.MeasureTheory.OptimalTransport.OptimalSubCoupling

import PaperLib.MeasureTheory.Measure.Lattice
import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.PDE.HopfLax.Integrable
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.Sub
import TauCeti.Probability.Kernel.Finite
import TauCeti.Topology.Order.Interval.Basic

/-!
# Distributional Continuity Equation with Signed Source and Dynamic Unbalanced Lower Bound

Develops the distributional continuity equation `∂ₜ μₜ + div (vₜ μₜ) = ζₜ` driven by a family of
signed Borel measures `ζ : ℝ → SignedMeasure E`, its weak time-derivative and boundary-time
calculus, and the Chizat–Peyré–Schmitzer–Vialard dynamic action-plus-source lower bound on
`MeasureTheory.unbalancedTransportCost` under standard Lean axioms.

## Main declarations

* `MeasureTheory.measurable_measure_inf_of_finite`,
  `MeasureTheory.measurable_posPart_sub_of_measurable`, and
  `MeasureTheory.measurable_negPart_sub_of_measurable`: Giry measurability of the finite-measure
  lattice meet `μ ⊓ ν` and the Hahn–Jordan positive and negative parts of `μ - ν` on
  second-countable Borel spaces.
* `MeasureTheory.IsContinuityEquationWithSignedSource`: distributional continuity equation on
  `(a, b)` with jointly measurable velocity `v` and signed Borel source `ζ` whose Jordan parts are
  measurable and whose total variation is time-integrable.
* `MeasureTheory.isContinuityEquationWithSignedSource_zero_iff` and
  `MeasureTheory.IsContinuityEquationWithSource.toSignedSource`: equivalence at zero source with
  `TauCeti.IsContinuityEquation` and embedding of nonnegative finite-measure source solutions.
* `MeasureTheory.IsContinuityEquationWithSignedSource.mono`, `.congr`, `.congr_source`, `.add`,
  `.smul`, `MeasureTheory.isContinuityEquationWithSignedSource_affine_zero_right`, and
  `MeasureTheory.isContinuityEquationWithSignedSource_affine`: interval restriction,
  almost-everywhere congruence, superposition via Giry measurability of the Hahn–Jordan lattice
  meet, nonnegative scaling, pure linear mass decay `(1 - t) • ν₀`, and affine interpolation
  `(1 - t) • ν₀ + t • ν₁`.
* `MeasureTheory.IsContinuityEquationWithSignedSource.hasWeakLineDerivOn_integral`,
  `.intervalIntegral_integral_fderiv_eq_sub`, and `.measureReal_univ_sub_eq_intervalIntegral`:
  weak time derivative, boundary-time integration by parts along narrowly continuous trajectories,
  and signed mass balance.
* `MeasureTheory.IsContinuityEquationWithSignedSource.unbalancedTransportCost_rpow_le` and
  `.unbalancedTransportCost_rpow_le_totalVariation`: Chizat–Peyré–Schmitzer–Vialard dynamic lower
  bound controlling `unbalancedTransportCost (edist ^ p) lam (ν 0) (ν 1)` by kinetic `p`-action
  plus `lam` times integrated total variation of the signed source, proved via Hopf–Lax
  subsolutions, space-time mollification, and strong unbalanced Kantorovich duality.
* `MeasureTheory.isContinuityEquationWithSignedSource_pure_destruction_sharp` and
  `MeasureTheory.isContinuityEquationWithSignedSource_affine_dirac_zero_three_sharp`: concrete
  sharp dynamic attainment benchmarks on `ℝ` for pure mass destruction `δ_0 → 0` and mixed-sign
  pure-source teleportation `δ_0 → δ_3` in the regime `2 * lam ≤ 3 ^ p`.

## References

* Yikun Bai, Ivan Medri, Rocio Diaz Martin, Rana Muhammad Shahroz Khan, Soheil Kolouri, *Linear
  Optimal Partial Transport Embedding*, arXiv:2302.03232 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set Function Filter Topology Metric ContinuousLinearMap ProbabilityTheory
open scoped BoundedContinuousFunction Convolution ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Distributional continuity equation with signed source and Giry Jordan closure -/

section SignedContinuityEquation

/-- For measurable families of finite Borel measures `μ, ν` on a second-countable Borel space,
their pointwise lattice infimum `a ↦ μ a ⊓ ν a` is Giry-measurable. -/
theorem measurable_measure_inf_of_finite {α β : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ ν : α → Measure β} [∀ a, IsFiniteMeasure (μ a)] [∀ a, IsFiniteMeasure (ν a)]
    (hμ : Measurable μ) (hν : Measurable ν) :
    Measurable fun a ↦ μ a ⊓ ν a := by
  let κμ : Kernel α β := ⟨μ, hμ⟩
  let κν : Kernel α β := ⟨ν, hν⟩
  let η : Kernel α β := ⟨fun a ↦ μ a + ν a, hμ.add hν⟩
  have : ∀ a, IsFiniteMeasure (η a) := fun a ↦ by dsimp [η]; infer_instance
  have : IsSFiniteKernel η := Kernel.isSFiniteKernel_of_isFiniteMeasure η
  let f : α → β → ℝ≥0∞ := Kernel.rnDeriv κμ.normalize η.normalize
  let g : α → β → ℝ≥0∞ := Kernel.rnDeriv κν.normalize η.normalize
  have hf : Measurable (uncurry f) := Kernel.measurable_rnDeriv κμ.normalize η.normalize
  have hg : Measurable (uncurry g) := Kernel.measurable_rnDeriv κν.normalize η.normalize
  let m₁ : α → ℝ≥0∞ := fun a ↦ 1 + μ a univ
  let m₂ : α → ℝ≥0∞ := fun a ↦ 1 + ν a univ
  let m₀ : α → ℝ≥0∞ := fun a ↦ (1 + (μ a + ν a) univ)⁻¹
  have hm₁ : Measurable m₁ := measurable_const.add ((Measure.measurable_coe .univ).comp hμ)
  have hm₂ : Measurable m₂ := measurable_const.add ((Measure.measurable_coe .univ).comp hν)
  have hm₀ : Measurable m₀ :=
    (measurable_const.add ((Measure.measurable_coe .univ).comp (hμ.add hν))).inv
  let F : α → β → ℝ≥0∞ := fun a x ↦ m₁ a * m₀ a * f a x
  let G : α → β → ℝ≥0∞ := fun a x ↦ m₂ a * m₀ a * g a x
  have hF : Measurable (uncurry F) := ((hm₁.mul hm₀).comp measurable_fst).mul hf
  have hG : Measurable (uncurry G) := ((hm₂.mul hm₀).comp measurable_fst).mul hg
  have hFG : Measurable (uncurry fun a x ↦ F a x ⊓ G a x) := hF.inf hG
  have heq : (fun a ↦ μ a ⊓ ν a) = ⇑(η.withDensity fun a x ↦ F a x ⊓ G a x) := by
    ext1 a
    rw [Kernel.withDensity_apply _ hFG a]
    have hm₀_ne : (1 + (μ a + ν a) univ)⁻¹ ≠ 0 := by
      simp [ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩]
    have hacμ : κμ.normalize a ≪ η.normalize a :=
      Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
        rw [Kernel.normalize_apply, smul_apply, smul_eq_mul] at hs0 ⊢
        have hsum : μ a s + ν a s = 0 := (mul_eq_zero.1 hs0).resolve_left hm₀_ne
        simp [κμ, (add_eq_zero.1 hsum).1]
    have hacν : κν.normalize a ≪ η.normalize a :=
      Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
        rw [Kernel.normalize_apply, smul_apply, smul_eq_mul] at hs0 ⊢
        have hsum : μ a s + ν a s = 0 := (mul_eq_zero.1 hs0).resolve_left hm₀_ne
        simp [κν, (add_eq_zero.1 hsum).2]
    have hfa : Measurable (f a) := hf.comp measurable_prodMk_left
    have hga : Measurable (g a) := hg.comp measurable_prodMk_left
    have hFa : Measurable (F a) := hF.comp measurable_prodMk_left
    have hGa : Measurable (G a) := hG.comp measurable_prodMk_left
    have hwdμ : (η a).withDensity (F a) = μ a := by
      have hrn :=
        Kernel.rnDeriv_eq_rnDeriv_measure (κ := κμ.normalize) (η := η.normalize) (a := a)
      have hd1 : (η.normalize a).withDensity (f a) = κμ.normalize a :=
        (withDensity_congr_ae hrn).trans (Measure.withDensity_rnDeriv_eq _ _ hacμ)
      have hmul : (η a).withDensity (F a) = m₁ a • (η.normalize a).withDensity (f a) := by
        ext s hs
        rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, Kernel.normalize_apply,
          Measure.restrict_smul, lintegral_smul_measure]
        simp only [F, m₀, smul_eq_mul]
        rw [lintegral_const_mul _ hfa, mul_assoc]; rfl
      rw [hmul, hd1, Kernel.normalize_apply, smul_smul]
      change (m₁ a * (m₁ a)⁻¹) • μ a = μ a
      rw [ENNReal.mul_inv_cancel (by simp)
        (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩), one_smul]
    have hwdν : (η a).withDensity (G a) = ν a := by
      have hrn :=
        Kernel.rnDeriv_eq_rnDeriv_measure (κ := κν.normalize) (η := η.normalize) (a := a)
      have hd1 : (η.normalize a).withDensity (g a) = κν.normalize a :=
        (withDensity_congr_ae hrn).trans (Measure.withDensity_rnDeriv_eq _ _ hacν)
      have hmul : (η a).withDensity (G a) = m₂ a • (η.normalize a).withDensity (g a) := by
        ext s hs
        rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, Kernel.normalize_apply,
          Measure.restrict_smul, lintegral_smul_measure]
        simp only [G, m₀, smul_eq_mul]
        rw [lintegral_const_mul _ hga, mul_assoc]; rfl
      rw [hmul, hd1, Kernel.normalize_apply, smul_smul]
      change (m₂ a * (m₂ a)⁻¹) • ν a = ν a
      rw [ENNReal.mul_inv_cancel (by simp)
        (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩), one_smul]
    rw [← hwdμ, ← hwdν]
    exact Measure.withDensity_inf (η a) hFa hGa
  rw [heq]
  exact (η.withDensity _).measurable

private lemma measurable_posPart_sub_of_measurable {α β : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {μ ν : α → Measure β} [∀ a, IsFiniteMeasure (μ a)] [∀ a, IsFiniteMeasure (ν a)]
    (hμ : Measurable μ) (hν : Measurable ν) :
    Measurable fun a ↦
      ((μ a).toSignedMeasure - (ν a).toSignedMeasure).toJordanDecomposition.posPart := by
  have hinf := measurable_measure_inf_of_finite hμ hν
  have hfin : ∀ a, IsFiniteMeasure (μ a ⊓ ν a) :=
    fun a ↦ isFiniteMeasure_of_le (μ a) inf_le_left
  convert hμ.measure_sub hinf hfin (fun _ ↦ inf_le_left) using 1
  ext1 a
  exact (sub_inf_eq_toJordanDecomposition_posPart (μ := μ a) (ν := ν a)).symm

private lemma integral_sub_eq_of_toSignedMeasure_eq {α : Type*} [MeasurableSpace α]
    {μ₁ ν₁ μ₂ ν₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (h : μ₁.toSignedMeasure - ν₁.toSignedMeasure = μ₂.toSignedMeasure - ν₂.toSignedMeasure)
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ∫ x, f x ∂μ₁ - ∫ x, f x ∂ν₁ = ∫ x, f x ∂μ₂ - ∫ x, f x ∂ν₂ := by
  have hsum : (μ₁ + ν₂).toSignedMeasure = (μ₂ + ν₁).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.1 h
  have hm : μ₁ + ν₂ = μ₂ + ν₁ := Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 hsum
  have hi (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const M).mono' hf.aestronglyMeasurable (ae_of_all _ hM)
  have hint : ∫ x, f x ∂(μ₁ + ν₂) = ∫ x, f x ∂(μ₂ + ν₁) := by rw [hm]
  rw [integral_add_measure (hi μ₁) (hi ν₂), integral_add_measure (hi μ₂) (hi ν₁)] at hint
  linarith

/-- The family of measures `μ : ℝ → Measure E` solves the continuity equation with signed source
`∂ₜ μₜ + div (vₜ μₜ) = ζₜ` on `(a, b)` in the sense of distributions. -/
structure IsContinuityEquationWithSignedSource {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : ℝ → Measure E) (v : ℝ → E → E) (ζ : ℝ → SignedMeasure E) (a b : ℝ) : Prop where
  /-- The time slices `t ↦ μₜ` form a measurable family of measures. -/
  measurable : Measurable μ
  /-- The positive Jordan part `t ↦ ζₜ⁺` is a measurable family of measures. -/
  measurable_posPart : Measurable fun t ↦ (ζ t).toJordanDecomposition.posPart
  /-- The negative Jordan part `t ↦ ζₜ⁻` is a measurable family of measures. -/
  measurable_negPart : Measurable fun t ↦ (ζ t).toJordanDecomposition.negPart
  /-- The velocity field is jointly measurable in time and space. -/
  measurable_velocity : Measurable (uncurry v)
  /-- The total mass of `μₜ` is integrable over `(a, b)`. -/
  lintegral_measure_univ_lt_top : ∫⁻ t in Ioo a b, μ t univ < ∞
  /-- The total variation mass `|ζₜ|(univ)` is integrable over `(a, b)`. -/
  lintegral_totalVariation_univ_lt_top : ∫⁻ t in Ioo a b, (ζ t).totalVariation univ < ∞
  /-- The velocity field is integrable against `μₜ dt` over `(a, b)`. -/
  lintegral_lintegral_enorm_lt_top : ∫⁻ t in Ioo a b, ∫⁻ x, ‖v t x‖ₑ ∂μ t < ∞
  /-- The distributional continuity identity with signed source on `(a, b)`. -/
  integral_integral_fderiv_add_signedSource_eq_zero ⦃φ : ℝ × E → ℝ⦄
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo a b ×ˢ univ) :
    (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +
      (∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.posPart -
        ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.negPart)) = 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- With zero signed source, `IsContinuityEquationWithSignedSource` is equivalent to
`TauCeti.IsContinuityEquation`. -/
@[simp, grind =]
theorem isContinuityEquationWithSignedSource_zero_iff {μ : ℝ → Measure E} {v : ℝ → E → E}
    {a b : ℝ} :
    IsContinuityEquationWithSignedSource μ v 0 a b ↔ TauCeti.IsContinuityEquation μ v a b where
  mp hc := ⟨hc.measurable, hc.measurable_velocity, hc.lintegral_measure_univ_lt_top,
    hc.lintegral_lintegral_enorm_lt_top, fun _ hφ hφc hφs ↦ by
      simpa [SignedMeasure.toJordanDecomposition_zero] using
        hc.integral_integral_fderiv_add_signedSource_eq_zero hφ hφc hφs⟩
  mpr hc := ⟨hc.measurable,
    by simp [SignedMeasure.toJordanDecomposition_zero, measurable_const],
    by simp [SignedMeasure.toJordanDecomposition_zero, measurable_const],
    hc.measurable_velocity, hc.lintegral_measure_univ_lt_top,
    by simp [SignedMeasure.totalVariation_zero], hc.lintegral_lintegral_enorm_lt_top,
    fun _ hφ hφc hφs ↦ by
      simpa [SignedMeasure.toJordanDecomposition_zero] using
        hc.integral_integral_fderiv_eq_zero hφ hφc hφs⟩

/-- Embedding a nonnegative finite-measure source solution `IsContinuityEquationWithSource` into
`IsContinuityEquationWithSignedSource`. -/
theorem IsContinuityEquationWithSource.toSignedSource {μ h : ℝ → Measure E} {v : ℝ → E → E}
    {a b : ℝ} [∀ t, IsFiniteMeasure (h t)] (hc : IsContinuityEquationWithSource μ v h a b) :
    IsContinuityEquationWithSignedSource μ v (fun t ↦ (h t).toSignedMeasure) a b := by
  have hj (t : ℝ) : (h t).toSignedMeasure.toJordanDecomposition =
      ⟨h t, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  have hpos : (fun t ↦ ((h t).toSignedMeasure).toJordanDecomposition.posPart) = h :=
    funext fun t ↦ by rw [hj]
  have hneg : (fun t ↦ ((h t).toSignedMeasure).toJordanDecomposition.negPart) = fun _ ↦ 0 :=
    funext fun t ↦ by rw [hj]
  have htv (t : ℝ) : (h t).toSignedMeasure.totalVariation = h t := by
    simp [SignedMeasure.totalVariation, hj]
  refine ⟨hc.measurable, by simpa only [hpos] using hc.measurable_source,
    by rw [hneg]; exact measurable_const,
    hc.measurable_velocity, hc.lintegral_measure_univ_lt_top, ?_,
    hc.lintegral_lintegral_enorm_lt_top, fun φ hφ hφc hφs ↦ ?_⟩
  · simp_rw [htv]; exact hc.lintegral_source_univ_lt_top
  · simp_rw [hj, integral_zero_measure, sub_zero]
    exact hc.integral_integral_fderiv_add_source_eq_zero hφ hφc hφs

namespace IsContinuityEquationWithSignedSource

variable {μ μ₁ μ₂ : ℝ → Measure E} {v w : ℝ → E → E} {ζ ζ₁ ζ₂ ζ' : ℝ → SignedMeasure E}
  {a b c d : ℝ}

/-- The positive Jordan part has integrable total mass over `(a, b)`. -/
theorem lintegral_posPart_univ_lt_top (hc : IsContinuityEquationWithSignedSource μ v ζ a b) :
    ∫⁻ t in Ioo a b, (ζ t).toJordanDecomposition.posPart univ < ∞ :=
  (lintegral_mono fun _ ↦ le_self_add).trans_lt hc.lintegral_totalVariation_univ_lt_top

/-- The negative Jordan part has integrable total mass over `(a, b)`. -/
theorem lintegral_negPart_univ_lt_top (hc : IsContinuityEquationWithSignedSource μ v ζ a b) :
    ∫⁻ t in Ioo a b, (ζ t).toJordanDecomposition.negPart univ < ∞ :=
  (lintegral_mono fun _ ↦ le_add_self).trans_lt hc.lintegral_totalVariation_univ_lt_top

private lemma integrableOn_posPart_univ (hc : IsContinuityEquationWithSignedSource μ v ζ a b) :
    IntegrableOn (fun t ↦ (ζ t).toJordanDecomposition.posPart.real univ) (Ioo a b) := by
  simp_rw [measureReal_def]
  exact integrable_toReal_of_lintegral_ne_top
    ((Measure.measurable_coe .univ).comp hc.measurable_posPart).aemeasurable
    hc.lintegral_posPart_univ_lt_top.ne

private lemma integrableOn_negPart_univ (hc : IsContinuityEquationWithSignedSource μ v ζ a b) :
    IntegrableOn (fun t ↦ (ζ t).toJordanDecomposition.negPart.real univ) (Ioo a b) := by
  simp_rw [measureReal_def]
  exact integrable_toReal_of_lintegral_ne_top
    ((Measure.measurable_coe .univ).comp hc.measurable_negPart).aemeasurable
    hc.lintegral_negPart_univ_lt_top.ne

private lemma integrableOn_posPart_integral (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    {f : ℝ × E → ℝ} (hf : StronglyMeasurable f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, f (t, x) ∂(ζ t).toJordanDecomposition.posPart) (Ioo a b) := by
  refine (hc.integrableOn_posPart_univ.const_mul M).mono'
    (hf.aestronglyMeasurable_integral_measure (f := fun t x ↦ f (t, x)) hc.measurable_posPart
      (ae_of_all _ fun _ ↦ measure_ne_top _ _))
    (ae_of_all _ fun _ ↦ norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ hM _))

private lemma integrableOn_negPart_integral (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    {f : ℝ × E → ℝ} (hf : StronglyMeasurable f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, f (t, x) ∂(ζ t).toJordanDecomposition.negPart) (Ioo a b) := by
  refine (hc.integrableOn_negPart_univ.const_mul M).mono'
    (hf.aestronglyMeasurable_integral_measure (f := fun t x ↦ f (t, x)) hc.measurable_negPart
      (ae_of_all _ fun _ ↦ measure_ne_top _ _))
    (ae_of_all _ fun _ ↦ norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ hM _))

private lemma integrableOn_signedSource_integral
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    {f : ℝ × E → ℝ} (hf : StronglyMeasurable f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, f (t, x) ∂(ζ t).toJordanDecomposition.posPart -
      ∫ x, f (t, x) ∂(ζ t).toJordanDecomposition.negPart) (Ioo a b) :=
  (hc.integrableOn_posPart_integral hf hM).sub (hc.integrableOn_negPart_integral hf hM)

private lemma ae_measure_univ_ne_top (hc : IsContinuityEquationWithSignedSource μ v ζ a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), μ t univ ≠ ∞ :=
  (ae_lt_top ((Measure.measurable_coe .univ).comp hc.measurable)
    hc.lintegral_measure_univ_lt_top.ne).mono fun _ ht ↦ ht.ne

private lemma ae_isFiniteMeasure_and_integrable
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), IsFiniteMeasure (μ t) ∧ Integrable (v t) (μ t) := by
  filter_upwards [ae_lt_top ((Measure.measurable_coe .univ).comp hc.measurable)
      hc.lintegral_measure_univ_lt_top.ne,
    ae_lt_top' (hc.measurable_velocity.eNorm.aemeasurable_lintegral_measure
      hc.measurable hc.ae_measure_univ_ne_top)
      hc.lintegral_lintegral_enorm_lt_top.ne] with t h₁ h₂
  exact ⟨⟨h₁⟩, (hc.measurable_velocity.comp measurable_prodMk_left).aestronglyMeasurable, h₂⟩

private lemma integrableOn_measureReal_univ
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b) :
    IntegrableOn (fun t ↦ (μ t).real univ) (Ioo a b) := by
  simp_rw [measureReal_def]
  exact integrable_toReal_of_lintegral_ne_top
    ((Measure.measurable_coe .univ).comp hc.measurable).aemeasurable
    hc.lintegral_measure_univ_lt_top.ne

private lemma integrableOn_integral_norm
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b) :
    IntegrableOn (fun t ↦ ∫ x, ‖v t x‖ ∂μ t) (Ioo a b) :=
  (integrable_toReal_of_lintegral_ne_top
    (hc.measurable_velocity.eNorm.aemeasurable_lintegral_measure
      hc.measurable hc.ae_measure_univ_ne_top)
    hc.lintegral_lintegral_enorm_lt_top.ne).congr (ae_of_all _ fun _ ↦
    (integral_norm_eq_lintegral_eNorm
      (hc.measurable_velocity.comp measurable_prodMk_left).aestronglyMeasurable).symm)

private lemma integrableOn_integral_of_norm_le
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    {f : ℝ × E → ℝ} (hf : StronglyMeasurable f) {M : ℝ} (hM : ∀ q, ‖f q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, f (t, x) ∂μ t) (Ioo a b) := by
  refine (hc.integrableOn_measureReal_univ.const_mul M).mono'
    (hf.aestronglyMeasurable_integral_measure (f := fun t x ↦ f (t, x))
      hc.measurable hc.ae_measure_univ_ne_top) ?_
  filter_upwards [hc.ae_measure_univ_ne_top] with t ht
  have : IsFiniteMeasure (μ t) := ⟨ht.lt_top⟩
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ hM _)

private lemma ae_integrable_fderiv_of_bound (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    {u : ℝ × E → ℝ} {C : ℝ} (hC : ∀ q, ‖fderiv ℝ u q‖ ≤ C) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      Integrable (fun x ↦ fderiv ℝ u (t, x) (1, v t x)) (μ t) := by
  have hF : Measurable (uncurry fun t x ↦ fderiv ℝ u (t, x) (1, v t x)) :=
    (TauCeti.measurable_fderiv_apply ℝ u).comp
      (measurable_id.prodMk (measurable_const.prodMk hc.measurable_velocity))
  filter_upwards [hc.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
  exact (((integrable_const 1).add hvi.norm).const_mul C).mono'
    (hF.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (fderiv ℝ u _).le_of_opNorm_le_of_le (hC _)
      (norm_prod_le_iff.2 ⟨by simp, by simp⟩))

private lemma integrableOn_integral_fderiv_of_norm_fderiv_le
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b) {u : ℝ × E → ℝ} {M : ℝ}
    (hM : ∀ q, ‖fderiv ℝ u q‖ ≤ M) :
    IntegrableOn (fun t ↦ ∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) (Ioo a b) := by
  have hF : Measurable (uncurry fun t x ↦ fderiv ℝ u (t, x) (1, v t x)) :=
    (TauCeti.measurable_fderiv_apply ℝ u).comp
      (measurable_id.prodMk (measurable_const.prodMk hc.measurable_velocity))
  refine ((hc.integrableOn_measureReal_univ.add hc.integrableOn_integral_norm).const_mul M).mono'
    (hF.stronglyMeasurable.aestronglyMeasurable_integral_measure
      hc.measurable hc.ae_measure_univ_ne_top) ?_
  filter_upwards [hc.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
  have hbi : Integrable (fun x ↦ M * (1 + ‖v t x‖)) (μ t) :=
    ((integrable_const 1).add hvi.norm).const_mul M
  refine (norm_integral_le_of_norm_le hbi
    (ae_of_all _ fun _ ↦ (fderiv ℝ u _).le_of_opNorm_le_of_le (hM _)
      (norm_prod_le_iff.2 ⟨by simp, by simp⟩))).trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_const 1) hvi.norm, integral_const,
    smul_eq_mul, mul_one, Pi.add_apply]

/-- Restriction of a signed-source continuity solution to a subinterval `(c, d) ⊆ (a, b)`. -/
theorem mono (hc : IsContinuityEquationWithSignedSource μ v ζ a b) (hac : a ≤ c) (hdb : d ≤ b) :
    IsContinuityEquationWithSignedSource μ v ζ c d where
  measurable := hc.measurable
  measurable_posPart := hc.measurable_posPart
  measurable_negPart := hc.measurable_negPart
  measurable_velocity := hc.measurable_velocity
  lintegral_measure_univ_lt_top :=
    (lintegral_mono_set (Ioo_subset_Ioo hac hdb)).trans_lt hc.lintegral_measure_univ_lt_top
  lintegral_totalVariation_univ_lt_top :=
    (lintegral_mono_set (Ioo_subset_Ioo hac hdb)).trans_lt hc.lintegral_totalVariation_univ_lt_top
  lintegral_lintegral_enorm_lt_top :=
    (lintegral_mono_set (Ioo_subset_Ioo hac hdb)).trans_lt hc.lintegral_lintegral_enorm_lt_top
  integral_integral_fderiv_add_signedSource_eq_zero φ hφ hφc hφs := by
    have hsub := Ioo_subset_Ioo hac hdb
    rw [← hc.integral_integral_fderiv_add_signedSource_eq_zero hφ hφc
      (hφs.trans (prod_mono hsub subset_rfl))]
    refine congrArg₂ (· + ·)
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
        simp [fun x : E ↦ fderiv_of_notMem_tsupport ℝ fun hx : (t, x) ∈ tsupport φ ↦
          ht.2 (hφs hx).1]).symm
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht ↦ by
        simp [fun x : E ↦ image_eq_zero_of_notMem_tsupport fun hx : (t, x) ∈ tsupport φ ↦
          ht.2 (hφs hx).1]).symm

/-- Replacing `v` by an almost-everywhere equal jointly measurable velocity field preserves
signed-source solutions. -/
theorem congr (hc : IsContinuityEquationWithSignedSource μ v ζ a b) (hw : Measurable (uncurry w))
    (hvw : ∀ᵐ t, t ∈ Ioo a b → v t =ᵐ[μ t] w t) :
    IsContinuityEquationWithSignedSource μ w ζ a b :=
  ⟨hc.measurable, hc.measurable_posPart, hc.measurable_negPart, hw,
    hc.lintegral_measure_univ_lt_top, hc.lintegral_totalVariation_univ_lt_top,
    Eq.trans_lt (setLIntegral_congr_fun_ae measurableSet_Ioo <| hvw.mono fun _ ht hm ↦
      lintegral_congr_ae <| (ht hm).mono fun _ hx ↦ by rw [hx])
      hc.lintegral_lintegral_enorm_lt_top,
    fun φ hφ hφc hφs ↦ by
      rw [show (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, w t x) ∂μ t) =
          ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t from
        setIntegral_congr_ae measurableSet_Ioo <| hvw.mono fun _ ht hm ↦
          integral_congr_ae <| (ht hm).mono fun _ hx ↦ by dsimp only; rw [hx]]
      exact hc.integral_integral_fderiv_add_signedSource_eq_zero hφ hφc hφs⟩

/-- Replacing the signed source `ζ` by an almost-everywhere equal family with measurable Jordan
parts preserves solutions. -/
theorem congr_source (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    (hpos : Measurable fun t ↦ (ζ' t).toJordanDecomposition.posPart)
    (hneg : Measurable fun t ↦ (ζ' t).toJordanDecomposition.negPart)
    (heq : ∀ᵐ t, t ∈ Ioo a b → ζ t = ζ' t) :
    IsContinuityEquationWithSignedSource μ v ζ' a b :=
  ⟨hc.measurable, hpos, hneg, hc.measurable_velocity, hc.lintegral_measure_univ_lt_top,
    Eq.trans_lt (setLIntegral_congr_fun_ae measurableSet_Ioo <|
      heq.mono fun _ ht hm ↦ by rw [ht hm]) hc.lintegral_totalVariation_univ_lt_top,
    hc.lintegral_lintegral_enorm_lt_top, fun φ hφ hφc hφs ↦ by
      rw [show (∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ' t).toJordanDecomposition.posPart -
            ∫ x, φ (t, x) ∂(ζ' t).toJordanDecomposition.negPart)) =
          ∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.posPart -
            ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.negPart) from
        setIntegral_congr_ae measurableSet_Ioo <| heq.mono fun _ ht hm ↦ by rw [ht hm]]
      exact hc.integral_integral_fderiv_add_signedSource_eq_zero hφ hφc hφs⟩

/-- Superposition of two signed-source continuity solutions sharing a common velocity field
`v`. -/
theorem add (hc₁ : IsContinuityEquationWithSignedSource μ₁ v ζ₁ a b)
    (hc₂ : IsContinuityEquationWithSignedSource μ₂ v ζ₂ a b) :
    IsContinuityEquationWithSignedSource (μ₁ + μ₂) v (ζ₁ + ζ₂) a b := by
  let αf : ℝ → Measure E :=
    fun t ↦ (ζ₁ t).toJordanDecomposition.posPart + (ζ₂ t).toJordanDecomposition.posPart
  let βf : ℝ → Measure E :=
    fun t ↦ (ζ₁ t).toJordanDecomposition.negPart + (ζ₂ t).toJordanDecomposition.negPart
  have : ∀ t, IsFiniteMeasure (αf t) := fun t ↦ by dsimp [αf]; infer_instance
  have : ∀ t, IsFiniteMeasure (βf t) := fun t ↦ by dsimp [βf]; infer_instance
  have hα_meas : Measurable αf := hc₁.measurable_posPart.add hc₂.measurable_posPart
  have hβ_meas : Measurable βf := hc₁.measurable_negPart.add hc₂.measurable_negPart
  have hsum_meas (t : ℝ) : ζ₁ t + ζ₂ t = (αf t).toSignedMeasure - (βf t).toSignedMeasure := by
    have h1 := (SignedMeasure.toSignedMeasure_toJordanDecomposition (ζ₁ t)).symm
    have h2 := (SignedMeasure.toSignedMeasure_toJordanDecomposition (ζ₂ t)).symm
    calc ζ₁ t + ζ₂ t
        = (ζ₁ t).toJordanDecomposition.toSignedMeasure +
            (ζ₂ t).toJordanDecomposition.toSignedMeasure :=
          congrArg₂ (· + ·) h1 h2
      _ = ((ζ₁ t).toJordanDecomposition.posPart.toSignedMeasure -
            (ζ₁ t).toJordanDecomposition.negPart.toSignedMeasure) +
          ((ζ₂ t).toJordanDecomposition.posPart.toSignedMeasure -
            (ζ₂ t).toJordanDecomposition.negPart.toSignedMeasure) := rfl
      _ = ((ζ₁ t).toJordanDecomposition.posPart.toSignedMeasure +
            (ζ₂ t).toJordanDecomposition.posPart.toSignedMeasure) -
          ((ζ₁ t).toJordanDecomposition.negPart.toSignedMeasure +
            (ζ₂ t).toJordanDecomposition.negPart.toSignedMeasure) := by abel
      _ = (αf t).toSignedMeasure - (βf t).toSignedMeasure := by
          rw [← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add]
  have hpos_eq : (fun t ↦ (ζ₁ t + ζ₂ t).toJordanDecomposition.posPart) =
      fun t ↦ ((αf t).toSignedMeasure - (βf t).toSignedMeasure).toJordanDecomposition.posPart :=
    funext fun t ↦ by rw [hsum_meas]
  have hpos_add : Measurable fun t ↦ (ζ₁ t + ζ₂ t).toJordanDecomposition.posPart := by
    rw [hpos_eq]; exact measurable_posPart_sub_of_measurable hα_meas hβ_meas
  have hneg_eq : (fun t ↦ (ζ₁ t + ζ₂ t).toJordanDecomposition.negPart) =
      fun t ↦ ((βf t).toSignedMeasure - (αf t).toSignedMeasure).toJordanDecomposition.posPart :=
    funext fun t ↦ by
      have hn : -(ζ₁ t + ζ₂ t) = (βf t).toSignedMeasure - (αf t).toSignedMeasure := by
        rw [hsum_meas, neg_sub]
      rw [← JordanDecomposition.neg_posPart, ← SignedMeasure.toJordanDecomposition_neg, hn]
  have hneg_add : Measurable fun t ↦ (ζ₁ t + ζ₂ t).toJordanDecomposition.negPart := by
    rw [hneg_eq]; exact measurable_posPart_sub_of_measurable hβ_meas hα_meas
  refine ⟨hc₁.measurable.add hc₂.measurable, hpos_add, hneg_add, hc₁.measurable_velocity, ?_, ?_,
    ?_, fun φ hφ hφc hφs ↦ ?_⟩
  · simp only [Pi.add_apply, add_apply]
    rw [lintegral_add_left (f := fun t ↦ μ₁ t univ)
      ((Measure.measurable_coe .univ).comp hc₁.measurable)]
    exact ENNReal.add_lt_top.2
      ⟨hc₁.lintegral_measure_univ_lt_top, hc₂.lintegral_measure_univ_lt_top⟩
  · refine (lintegral_mono fun t ↦ totalVariation_add_le (ζ₁ t) (ζ₂ t) univ).trans_lt ?_
    have hm1 : Measurable fun t ↦ (ζ₁ t).totalVariation univ :=
      ((Measure.measurable_coe .univ).comp hc₁.measurable_posPart).add
        ((Measure.measurable_coe .univ).comp hc₁.measurable_negPart)
    simp only [add_apply]
    rw [lintegral_add_left hm1]
    exact ENNReal.add_lt_top.2
      ⟨hc₁.lintegral_totalVariation_univ_lt_top, hc₂.lintegral_totalVariation_univ_lt_top⟩
  · simp only [Pi.add_apply, lintegral_add_measure]
    rw [lintegral_add_left' (hc₁.measurable_velocity.eNorm.aemeasurable_lintegral_measure
      hc₁.measurable hc₁.ae_measure_univ_ne_top)]
    exact ENNReal.add_lt_top.2
      ⟨hc₁.lintegral_lintegral_enorm_lt_top, hc₂.lintegral_lintegral_enorm_lt_top⟩
  · have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    obtain ⟨C, hC⟩ :=
      (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
    obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hμ_eq : ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(μ₁ + μ₂) t =
        (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ₁ t) +
          ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ₂ t := by
      rw [← integral_add (hc₁.integrableOn_integral_fderiv_of_norm_fderiv_le hC)
        (hc₂.integrableOn_integral_fderiv_of_norm_fderiv_le hC)]
      exact integral_congr_ae <| (hc₁.ae_integrable_fderiv_of_bound hC).mp
        ((hc₂.ae_integrable_fderiv_of_bound hC).mono fun _ hi₂ hi₁ ↦ integral_add_measure hi₁ hi₂)
    have hζ_pt (t : ℝ) :
        (∫ x, φ (t, x) ∂(ζ₁ t + ζ₂ t).toJordanDecomposition.posPart -
          ∫ x, φ (t, x) ∂(ζ₁ t + ζ₂ t).toJordanDecomposition.negPart) =
        (∫ x, φ (t, x) ∂(ζ₁ t).toJordanDecomposition.posPart -
          ∫ x, φ (t, x) ∂(ζ₁ t).toJordanDecomposition.negPart) +
        (∫ x, φ (t, x) ∂(ζ₂ t).toJordanDecomposition.posPart -
          ∫ x, φ (t, x) ∂(ζ₂ t).toJordanDecomposition.negPart) := by
      have heq_sm :
          (ζ₁ t + ζ₂ t).toJordanDecomposition.posPart.toSignedMeasure -
            (ζ₁ t + ζ₂ t).toJordanDecomposition.negPart.toSignedMeasure =
          (αf t).toSignedMeasure - (βf t).toSignedMeasure := by
        rw [← JordanDecomposition.toSignedMeasure,
          SignedMeasure.toSignedMeasure_toJordanDecomposition, hsum_meas]
      have hmeas_t : Measurable fun x ↦ φ (t, x) :=
        (hφ.continuous.comp (Continuous.prodMk_right t)).measurable
      have hi (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable (fun x ↦ φ (t, x)) ρ :=
        (integrable_const M).mono' hmeas_t.aestronglyMeasurable (ae_of_all _ fun x ↦ hM (t, x))
      rw [integral_sub_eq_of_toSignedMeasure_eq heq_sm hmeas_t (fun x ↦ hM (t, x)),
        integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
      ring
    have hζ_eq :
        ∫ t in Ioo a b, (∫ x, φ (t, x) ∂((ζ₁ + ζ₂) t).toJordanDecomposition.posPart -
          ∫ x, φ (t, x) ∂((ζ₁ + ζ₂) t).toJordanDecomposition.negPart) =
        (∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ₁ t).toJordanDecomposition.posPart -
          ∫ x, φ (t, x) ∂(ζ₁ t).toJordanDecomposition.negPart)) +
        ∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ₂ t).toJordanDecomposition.posPart -
          ∫ x, φ (t, x) ∂(ζ₂ t).toJordanDecomposition.negPart) := by
      simp_rw [Pi.add_apply, hζ_pt]
      exact integral_add
        (hc₁.integrableOn_signedSource_integral hφ.continuous.stronglyMeasurable hM)
        (hc₂.integrableOn_signedSource_integral hφ.continuous.stronglyMeasurable hM)
    linarith [hc₁.integral_integral_fderiv_add_signedSource_eq_zero hφ hφc hφs,
      hc₂.integral_integral_fderiv_add_signedSource_eq_zero hφ hφc hφs]

/-- Nonnegative scalar multiplication of a signed-source continuity solution by `r : ℝ≥0`. -/
theorem smul (hc : IsContinuityEquationWithSignedSource μ v ζ a b) (r : ℝ≥0) :
    IsContinuityEquationWithSignedSource (r • μ) v (r • ζ) a b := by
  have hpos : (fun t ↦ (r • ζ t).toJordanDecomposition.posPart) =
      fun t ↦ r • (ζ t).toJordanDecomposition.posPart := funext fun _ ↦ by
    rw [SignedMeasure.toJordanDecomposition_smul, JordanDecomposition.smul_posPart]
  have hneg : (fun t ↦ (r • ζ t).toJordanDecomposition.negPart) =
      fun t ↦ r • (ζ t).toJordanDecomposition.negPart := funext fun _ ↦ by
    rw [SignedMeasure.toJordanDecomposition_smul, JordanDecomposition.smul_negPart]
  have htv (t : ℝ) : (r • ζ t).totalVariation = r • (ζ t).totalVariation := by
    simp [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_smul, smul_add]
  refine ⟨Measure.measurable_of_measurable_coe _ fun _ hs ↦
      ((Measure.measurable_coe hs).comp hc.measurable).const_mul (r : ℝ≥0∞),
    by simp only [Pi.smul_apply, hpos]
       exact Measure.measurable_of_measurable_coe _ fun _ hs ↦
         ((Measure.measurable_coe hs).comp hc.measurable_posPart).const_mul (r : ℝ≥0∞),
    by simp only [Pi.smul_apply, hneg]
       exact Measure.measurable_of_measurable_coe _ fun _ hs ↦
         ((Measure.measurable_coe hs).comp hc.measurable_negPart).const_mul (r : ℝ≥0∞),
    hc.measurable_velocity,
    by simp only [Pi.smul_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
       rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
       exact ENNReal.mul_lt_top ENNReal.coe_lt_top hc.lintegral_measure_univ_lt_top,
    by simp only [Pi.smul_apply, htv, smul_apply, ENNReal.smul_def, smul_eq_mul]
       rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
       exact ENNReal.mul_lt_top ENNReal.coe_lt_top hc.lintegral_totalVariation_univ_lt_top,
    by simp only [Pi.smul_apply, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
       rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
       exact ENNReal.mul_lt_top ENNReal.coe_lt_top hc.lintegral_lintegral_enorm_lt_top,
    fun φ hφ hφc hφs ↦ by
      have hsrc : ∫ t in Ioo a b, (∫ x, φ (t, x) ∂((r • ζ) t).toJordanDecomposition.posPart -
            ∫ x, φ (t, x) ∂((r • ζ) t).toJordanDecomposition.negPart) =
          (r : ℝ) * ∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.posPart -
            ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.negPart) := by
        simp_rw [Pi.smul_apply, SignedMeasure.toJordanDecomposition_smul,
          JordanDecomposition.smul_posPart, JordanDecomposition.smul_negPart,
          integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_sub]
        exact integral_const_mul _ _
      have hvel : ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂(r • μ) t =
          (r : ℝ) * ∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t := by
        simp_rw [Pi.smul_apply, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
        exact integral_const_mul _ _
      rw [hvel, hsrc, ← mul_add, hc.integral_integral_fderiv_add_signedSource_eq_zero hφ hφc hφs,
        mul_zero]⟩

end IsContinuityEquationWithSignedSource

/-- **Affine interpolation with signed source**: for finite Borel measures `ν₀, ν₁` on `E` and any
jointly measurable velocity field `v` vanishing `ν₀`- and `ν₁`-a.e. for a.e. `t ∈ (0, 1)`, the
affine curve `t ↦ (1 - t) • ν₀ + t • ν₁` solves `IsContinuityEquationWithSignedSource` on `(0, 1)`
with constant signed source `ν₁ - ν₀`. -/
theorem isContinuityEquationWithSignedSource_affine (ν₀ ν₁ : Measure E) [IsFiniteMeasure ν₀]
    [IsFiniteMeasure ν₁] {v : ℝ → E → E} (hv : Measurable (uncurry v))
    (hv0 : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → v t =ᵐ[ν₀] 0 ∧ v t =ᵐ[ν₁] 0) :
    IsContinuityEquationWithSignedSource
      (fun t ↦ ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) v
      (fun _ ↦ ν₁.toSignedMeasure - ν₀.toSignedMeasure) 0 1 := by
  have hdec : IsContinuityEquationWithSignedSource
      (fun t ↦ ENNReal.ofReal (1 - t) • ν₀) (fun _ _ ↦ 0) (fun _ ↦ -ν₀.toSignedMeasure) 0 1 := by
    have hj : (-ν₀.toSignedMeasure).toJordanDecomposition =
        ⟨0, ν₀, Measure.MutuallySingular.zero_left⟩ :=
      SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
    have htv : (-ν₀.toSignedMeasure).totalVariation = ν₀ := by
      simp [SignedMeasure.totalVariation, hj]
    refine ⟨Measure.measurable_of_measurable_coe _ fun _ _ ↦
        (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul
          measurable_const,
      measurable_const, measurable_const, measurable_const, ?_, ?_, by simp,
      fun φ hφ hφc hφs ↦ ?_⟩
    · refine (setLIntegral_mono' (g := fun _ ↦ ν₀ univ) measurableSet_Ioo
          fun t ht ↦ ?_).trans_lt ?_
      · change ENNReal.ofReal (1 - t) * ν₀ univ ≤ _
        calc ENNReal.ofReal (1 - t) * ν₀ univ ≤ 1 * ν₀ univ := by
              gcongr; rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by linarith [ht.1])
          _ = ν₀ univ := one_mul _
      · rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (measure_lt_top ν₀ univ) measure_Ioo_lt_top
    · rw [setLIntegral_const, htv]
      exact ENNReal.mul_lt_top (measure_lt_top ν₀ univ) measure_Ioo_lt_top
    · have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      obtain ⟨C, hC⟩ :=
        (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
      obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      have hDφ : Continuous fun q : ℝ × E ↦ fderiv ℝ φ q (1, (0 : E)) :=
        (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hDφB (q : ℝ × E) : ‖fderiv ℝ φ q (1, (0 : E))‖ ≤ C :=
        ((fderiv ℝ φ q).le_opNorm _).trans <| by simpa [Prod.norm_def] using hC q
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      let F₁ : ℝ × E → ℝ := fun p ↦ (1 - p.1) * fderiv ℝ φ p (1, (0 : E))
      have hF₁_cont : Continuous F₁ := (continuous_const.sub continuous_fst).mul hDφ
      have h₁ : Integrable F₁ ((volume.restrict (Ioo (0 : ℝ) 1)).prod ν₀) := by
        refine (integrable_const C).mono' hF₁_cont.aestronglyMeasurable ?_
        rw [Measure.ae_prod_iff_ae_ae
            (measurableSet_le hF₁_cont.norm.measurable measurable_const),
          ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun t ht ↦ ae_of_all _ fun x ↦ by
          dsimp only [F₁]
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
          exact (mul_le_mul_of_nonneg_right (show 1 - t ≤ 1 by linarith [ht.1])
            (norm_nonneg _)).trans ((one_mul _).trans_le (hDφB (t, x)))
      have h₂ : Integrable (-φ) ((volume.restrict (Ioo (0 : ℝ) 1)).prod ν₀) :=
        ((integrable_const M).mono' hφ.continuous.aestronglyMeasurable (ae_of_all _ hM)).neg
      simp_rw [hj, integral_zero_measure, zero_sub, ← integral_neg]
      have hslice (t : ℝ) : (∫ x, F₁ (t, x) ∂ν₀) + (∫ x, (-φ) (t, x) ∂ν₀) =
          ∫ x, (F₁ + -φ) (t, x) ∂ν₀ :=
        (integral_add
          (((integrable_const C).mono' (hDφ.comp (Continuous.prodMk_right t)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ hDφB (t, x))).const_mul (1 - t))
          (((integrable_const M).mono'
            (hφ.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
            (ae_of_all _ fun _ ↦ hM _)).neg)).symm
      have hrew1 :
          (∫ t in Ioo 0 1, ∫ x, fderiv ℝ φ (t, x) (1, 0) ∂(ENNReal.ofReal (1 - t) • ν₀)) =
            ∫ t in Ioo 0 1, ∫ x, F₁ (t, x) ∂ν₀ :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [integral_smul_measure, ENNReal.toReal_ofReal (by linarith [ht.2]), smul_eq_mul,
            ← integral_const_mul]
      rw [hrew1, show (∫ t in Ioo 0 1, ∫ x, -φ (t, x) ∂ν₀) =
          ∫ t in Ioo 0 1, ∫ x, (-φ) (t, x) ∂ν₀ from rfl,
        ← integral_add h₁.integral_prod_left h₂.integral_prod_left,
        integral_congr_ae (ae_of_all _ hslice), integral_integral_swap (h₁.add h₂)]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
      have hzero (s : ℝ) (hs : s ∉ Ioo (0 : ℝ) 1) : φ (s, x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' ↦ hs (hφs h').1
      have hderiv (t : ℝ) :
          HasDerivAt (fun s ↦ (1 - s) * φ (s, x)) ((F₁ + -φ) (t, x)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).fun_mul
          (((hφ1.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))).congr_deriv
          (by simp only [F₁, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, id_eq,
                Function.comp_apply]; ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        ((((continuous_const.sub continuous_id).mul
          (hDφ.comp (Continuous.prodMk_left x))).add
            ((hφ.continuous.comp (Continuous.prodMk_left x)).neg)).intervalIntegrable 0 1)
      simpa [hzero 1 (by simp), hzero 0 (by simp),
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo] using hftc
  have hinc : IsContinuityEquationWithSignedSource
      (fun t ↦ ENNReal.ofReal t • ν₁) (fun _ _ ↦ 0) (fun _ ↦ ν₁.toSignedMeasure) 0 1 := by
    have hs := isContinuityEquationWithSource_add_smul_source (0 : Measure E) ν₁
      (zero_le_one : (0 : ℝ) ≤ 1)
    simpa using hs.toSignedSource
  have hsum := hdec.add hinc
  have hsrc : (fun _ : ℝ ↦ -ν₀.toSignedMeasure) + (fun _ : ℝ ↦ ν₁.toSignedMeasure) =
      fun _ : ℝ ↦ ν₁.toSignedMeasure - ν₀.toSignedMeasure := by
    ext t; simp [sub_eq_add_neg, add_comm]
  rw [hsrc] at hsum
  refine hsum.congr hv (hv0.mono fun t ht hm ↦ ?_)
  rcases ht hm with ⟨h0, h1⟩
  rw [EventuallyEq, Pi.add_apply, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure h0.symm _, Measure.ae_smul_measure h1.symm _⟩

end SignedContinuityEquation

/-! ### 2. Weak time derivative, boundary-time calculus, and dynamic unbalanced lower bound -/

namespace IsContinuityEquationWithSignedSource

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  {μ : ℝ → Measure E} {v : ℝ → E → E} {ζ : ℝ → SignedMeasure E} {a b : ℝ}

private lemma tendsto_measure_family_setIntegral {η : ℝ → Measure E} [∀ t, IsFiniteMeasure (η t)]
    (hη : Measurable η) (hη_int : IntegrableOn (fun t ↦ (η t).real univ) (Ioo a b))
    {ψ : ℕ → ℝ × E → ℝ} (hψ : ∀ n, Continuous (ψ n)) {φ : ℝ × E → ℝ}
    {M : ℝ} (hbound : ∀ n q, ‖ψ n q‖ ≤ M)
    (hlim : ∀ q, Tendsto (fun n ↦ ψ n q) atTop (𝓝 (φ q))) :
    Tendsto (fun n ↦ ∫ t in Ioo a b, ∫ x, ψ n (t, x) ∂η t) atTop
      (𝓝 (∫ t in Ioo a b, ∫ x, φ (t, x) ∂η t)) := by
  refine tendsto_integral_of_dominated_convergence (fun t ↦ M * (η t).real univ)
    (fun n ↦ (hψ n).stronglyMeasurable.aestronglyMeasurable_integral_measure
      (f := fun t x ↦ ψ n (t, x)) hη (ae_of_all _ fun _ ↦ measure_ne_top _ _))
    (hη_int.const_mul M)
    (fun n ↦ ae_of_all _ fun t ↦
      norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ hbound n (t, x)))
    (ae_of_all _ fun t ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((hψ n).comp (Continuous.prodMk_right t)).aestronglyMeasurable)
      (integrable_const M) (fun n ↦ ae_of_all _ fun x ↦ hbound n (t, x))
      (ae_of_all _ fun x ↦ hlim (t, x)))

private lemma tendsto_integral_fderiv_add_signedSource
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    {ψ : ℕ → ℝ × E → ℝ} (hψ : ∀ n, ContDiff ℝ 1 (ψ n))
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) {C M : ℝ}
    (hDψ : ∀ n q, ‖fderiv ℝ (ψ n) q‖ ≤ C)
    (hDbound : ∀ n q (w : E), ‖fderiv ℝ (ψ n) q (1, w)‖ ≤ C * (1 + ‖w‖))
    (hbound : ∀ n q, ‖ψ n q‖ ≤ M)
    (hDlim : ∀ q (w : E),
      Tendsto (fun n ↦ fderiv ℝ (ψ n) q (1, w)) atTop (𝓝 (fderiv ℝ φ q (1, w))))
    (hlim : ∀ q, Tendsto (fun n ↦ ψ n q) atTop (𝓝 (φ q))) :
    Tendsto (fun n ↦ (∫ t in Ioo a b, ∫ x, fderiv ℝ (ψ n) (t, x) (1, v t x) ∂μ t) +
        ∫ t in Ioo a b, (∫ x, ψ n (t, x) ∂(ζ t).toJordanDecomposition.posPart -
          ∫ x, ψ n (t, x) ∂(ζ t).toJordanDecomposition.negPart)) atTop
      (𝓝 ((∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +
        ∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.posPart -
          ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.negPart))) := by
  have hF (n : ℕ) (t : ℝ) :
      AEStronglyMeasurable (fun x ↦ fderiv ℝ (ψ n) (t, x) (1, v t x)) (μ t) :=
    ((TauCeti.measurable_fderiv_apply ℝ (ψ n)).comp
      ((measurable_const.prodMk measurable_id).prodMk
        (measurable_const.prodMk
          (hc.measurable_velocity.comp measurable_prodMk_left)))).aestronglyMeasurable
  have hinner₁ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∀ n, ‖∫ x, fderiv ℝ (ψ n) (t, x) (1, v t x) ∂μ t‖ ≤
        C * ((μ t).real univ + ∫ x, ‖v t x‖ ∂μ t)) ∧
      Tendsto (fun n ↦ ∫ x, fderiv ℝ (ψ n) (t, x) (1, v t x) ∂μ t) atTop
        (𝓝 (∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t)) := by
    filter_upwards [hc.ae_isFiniteMeasure_and_integrable] with t ⟨_, hvi⟩
    have hbi : Integrable (fun x ↦ C * (1 + ‖v t x‖)) (μ t) :=
      ((integrable_const 1).add hvi.norm).const_mul C
    refine ⟨fun n ↦ (norm_integral_le_of_norm_le hbi (ae_of_all _ fun _ ↦ hDbound n _ _)).trans_eq
      (by rw [integral_const_mul, integral_add (integrable_const 1) hvi.norm, integral_const,
        smul_eq_mul, mul_one]),
      tendsto_integral_of_dominated_convergence _ (fun n ↦ hF n t) hbi
        (fun n ↦ ae_of_all _ fun _ ↦ hDbound n _ _) (ae_of_all _ fun _ ↦ hDlim _ _)⟩
  have hvel := tendsto_integral_of_dominated_convergence _
    (fun n ↦ (hc.integrableOn_integral_fderiv_of_norm_fderiv_le (hDψ n)).aestronglyMeasurable)
    ((hc.integrableOn_measureReal_univ.add hc.integrableOn_integral_norm).const_mul C)
    (fun n ↦ hinner₁.mono fun _ ht ↦ ht.1 n) (hinner₁.mono fun _ ht ↦ ht.2)
  have hMφ (q : ℝ × E) : ‖φ q‖ ≤ M :=
    le_of_tendsto (hlim q).norm (Eventually.of_forall (hbound · q))
  have hpos := tendsto_measure_family_setIntegral hc.measurable_posPart
    hc.integrableOn_posPart_univ (fun n ↦ (hψ n).continuous) hbound hlim
  have hneg := tendsto_measure_family_setIntegral hc.measurable_negPart
    hc.integrableOn_negPart_univ (fun n ↦ (hψ n).continuous) hbound hlim
  have hsrc : Tendsto (fun n ↦ ∫ t in Ioo a b,
        (∫ x, ψ n (t, x) ∂(ζ t).toJordanDecomposition.posPart -
          ∫ x, ψ n (t, x) ∂(ζ t).toJordanDecomposition.negPart)) atTop
      (𝓝 (∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.posPart -
        ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.negPart))) := by
    rw [integral_sub (hc.integrableOn_posPart_integral hφ.continuous.stronglyMeasurable hMφ)
      (hc.integrableOn_negPart_integral hφ.continuous.stronglyMeasurable hMφ)]
    refine (hpos.sub hneg).congr fun n ↦ (integral_sub
      (hc.integrableOn_posPart_integral (hψ n).continuous.stronglyMeasurable (hbound n))
      (hc.integrableOn_negPart_integral (hψ n).continuous.stronglyMeasurable (hbound n))).symm
  exact hvel.add hsrc

private lemma integral_fderiv_add_signedSource_eq_zero_of_hasCompactSupport
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b) {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ univ) :
    (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +
      (∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.posPart -
        ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.negPart)) = 0 := by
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
  have hLip : LipschitzWith ⟨C, hC0⟩ φ :=
    lipschitzWith_of_nnNorm_fderiv_le (hφ.differentiable one_ne_zero) fun p ↦
      NNReal.coe_le_coe.1 (hC p)
  have hDψ (n : ℕ) (q : ℝ × E) : ‖fderiv ℝ (ψ n) q‖ ≤ C := by
    refine opNorm_le_bound _ hC0 fun z ↦ ?_
    dsimp only [ψ]
    exact (Real.norm_eq_abs _).trans_le (hLip.norm_fderiv_normed_convolution_apply_le (β n) q z)
  refine tendsto_nhds_unique
    (hc.tendsto_integral_fderiv_add_signedSource (fun n ↦ (hψ n).of_le (by simp)) hφ
      hDψ (M := M) (fun n q w ↦ ?_) (fun n q ↦ ?_) (fun q w ↦ ?_) (fun q ↦ ?_))
    (tendsto_const_nhds.congr fun n ↦
      (hc.integral_integral_fderiv_add_signedSource_eq_zero (hψ n) (hψc n) (hψs n)).symm)
  · have hw1 : ‖((1 : ℝ), w)‖ ≤ 1 + ‖w‖ :=
      norm_prod_le_iff.2 ⟨by simp, by linarith⟩
    exact (fderiv ℝ (ψ n) q).le_of_opNorm_le_of_le (hDψ n q) hw1
  · exact norm_convolution_lsmul_le_of_forall_norm_le (β n).support_normed_eq.subset
      (β n).nonneg_normed (β n).integral_normed fun p _ ↦ hM p
  · simp_rw [show ∀ n, fderiv ℝ (ψ n) q (1, w) =
        ((β n).normed m ⋆[lsmul ℝ ℝ, m] fun p ↦ fderiv ℝ φ p (1, w)) q from fun n ↦
      hφc.fderiv_convolution_right_apply _ (β n).continuous_normed.locallyIntegrable hφ q (1, w)]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hrOut
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) q
  · exact ContDiffBump.convolution_tendsto_right_of_continuous hrOut hφ.continuous q

private lemma integral_fderiv_add_signedSource_eq_zero_of_norm_fderiv_le
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b) {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {C : ℝ} (hC : ∀ q, ‖fderiv ℝ φ q‖ ≤ C) (hφs : tsupport φ ⊆ Ioo a b ×ˢ univ) :
    (∫ t in Ioo a b, ∫ x, fderiv ℝ φ (t, x) (1, v t x) ∂μ t) +
      (∫ t in Ioo a b, (∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.posPart -
        ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.negPart)) = 0 := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hzero {q : ℝ × E} (hq : q.1 ∉ Ioo a b) : φ q = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' ↦ hq (hφs h').1
  have hφB := TauCeti.norm_le_mul_sub_of_forall_notMem_Ioo_eq_zero hφd hC (fun _ hq ↦ hzero hq)
    hab.le
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := ((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero)
    |>.bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let s (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  let ψ (n : ℕ) : ℝ × E → ℝ := fun q ↦ χ (s n • q.2) * φ q
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) := (χ.contDiff.comp (contDiff_snd.const_smul (s n))).mul hφ
  have hψc (n : ℕ) : HasCompactSupport (ψ n) :=
    χ.hasCompactSupport_cutoff_mul (by dsimp [s]; positivity) fun _ hq ↦ hzero hq
  have hderiv (n : ℕ) (q : ℝ × E) (w : E) : fderiv ℝ (ψ n) q (1, w) =
      χ (s n • q.2) * fderiv ℝ φ q (1, w) + φ q * fderiv ℝ χ (s n • q.2) (s n • w) :=
    χ.fderiv_cutoff_mul_apply (hφd q) (s n) w
  have hDψ (n : ℕ) (q : ℝ × E) : ‖fderiv ℝ (ψ n) q‖ ≤ C + C * (b - a) * D := by
    have hsn : |s n| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have hd1 : HasFDerivAt (fun p : ℝ × E ↦ χ (s n • p.2))
        (((fderiv ℝ χ (s n • q.2)).comp (s n • ContinuousLinearMap.snd ℝ ℝ E))) q :=
      (χ.contDiff.differentiable one_ne_zero _).hasFDerivAt.comp q
        ((hasFDerivAt_snd).const_smul (s n))
    have hd := (hd1.mul (hφd q).hasFDerivAt).fderiv
    rw [show fderiv ℝ (ψ n) q = _ from hd]
    refine opNorm_le_bound _ (by positivity) fun z ↦ ?_
    change ‖χ (s n • q.2) * fderiv ℝ φ q z + φ q * fderiv ℝ χ (s n • q.2) (s n • z.2)‖ ≤ _
    calc ‖χ (s n • q.2) * fderiv ℝ φ q z + φ q * fderiv ℝ χ (s n • q.2) (s n • z.2)‖
        ≤ ‖χ (s n • q.2) * fderiv ℝ φ q z‖ + ‖φ q * fderiv ℝ χ (s n • q.2) (s n • z.2)‖ :=
          norm_add_le _ _
      _ ≤ 1 * (C * ‖z‖) + (C * (b - a)) * (D * (1 * ‖z‖)) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
            exact mul_le_mul χ.le_one ((fderiv ℝ φ q).le_of_opNorm_le (hC q) z)
              (norm_nonneg _) zero_le_one
          · rw [norm_mul]
            refine mul_le_mul (hφB q) ?_ (norm_nonneg _) (mul_nonneg hC0 (sub_nonneg.2 hab.le))
            refine ((fderiv ℝ χ (s n • q.2)).le_of_opNorm_le (hD _) _).trans ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hsn (norm_snd_le z) (norm_nonneg _) zero_le_one) hD0
      _ = (C + C * (b - a) * D) * ‖z‖ := by ring
  refine tendsto_nhds_unique
    (hc.tendsto_integral_fderiv_add_signedSource hψ hφ hDψ (M := C * (b - a))
      (fun n q w ↦ ?_) (fun n q ↦ ?_) (fun q w ↦ ?_) (fun q ↦ ?_))
    (tendsto_const_nhds.congr fun n ↦
      (hc.integral_fderiv_add_signedSource_eq_zero_of_hasCompactSupport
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

private lemma integral_deriv_mul_integral_eq_neg
    (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηs : tsupport η ⊆ Ioo a b) {u : ℝ × E → ℝ}
    (hu : ContDiff ℝ 1 u) {M M' : ℝ} (huM : ∀ q, ‖u q‖ ≤ M) (hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M') :
    ∫ t in Ioo a b, deriv η t * ∫ x, u (t, x) ∂μ t =
      -∫ t in Ioo a b, η t * ((∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) +
        (∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.posPart -
          ∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.negPart)) := by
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
      (norm_deriv_eq_norm_fderiv.symm.trans_le (hA' q.1)) (huM q) (hDu q)
  have h0 := hc.integral_fderiv_add_signedSource_eq_zero_of_norm_fderiv_le hφ hφC
    (tsupport_mul_subset_left.trans <| (tsupport_comp_subset_preimage η continuous_fst).trans
      fun _ hq ↦ ⟨hηs hq, mem_univ _⟩)
  have hu_sm := hu.continuous.stronglyMeasurable
  have h₁ : IntegrableOn (fun t ↦ deriv η t * ∫ x, u (t, x) ∂μ t) (Ioo a b) :=
    (hc.integrableOn_integral_of_norm_le hu_sm huM).bdd_mul
      hη'.aestronglyMeasurable (ae_of_all _ hA')
  have h₂ : IntegrableOn (fun t ↦ η t * ((∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) +
      (∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.posPart -
        ∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.negPart))) (Ioo a b) :=
    ((hc.integrableOn_integral_fderiv_of_norm_fderiv_le hDu).add
      (hc.integrableOn_signedSource_integral hu_sm huM)).bdd_mul
      hη.continuous.aestronglyMeasurable (ae_of_all _ hA)
  have hsrc : IntegrableOn (fun t ↦ ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.posPart -
      ∫ x, φ (t, x) ∂(ζ t).toJordanDecomposition.negPart) (Ioo a b) :=
    ((hc.integrableOn_signedSource_integral hu_sm huM).bdd_mul
      hη.continuous.aestronglyMeasurable (ae_of_all _ hA)).congr
      (ae_of_all _ fun _ ↦ by simp [φ, integral_const_mul, mul_sub])
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← integral_add h₁ h₂, ← h0,
    ← integral_add (hc.integrableOn_integral_fderiv_of_norm_fderiv_le hφC) hsrc]
  refine integral_congr_ae ?_
  filter_upwards [hc.ae_isFiniteMeasure_and_integrable,
    hc.ae_integrable_fderiv_of_bound hDu] with t ⟨_, _⟩ hDui
  have hui : Integrable (fun x ↦ u (t, x)) (μ t) :=
    (integrable_const M).mono'
      (hu.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ huM _)
  simp_rw [hφ1, φ]
  rw [integral_add (hDui.const_mul _) (hui.mul_const _), integral_const_mul, integral_mul_const,
    integral_const_mul, integral_const_mul]
  ring

/-- **Weak time derivative along a signed-source continuity solution.** For bounded `C¹` `u` with
bounded derivative, `t ↦ ∫ x, u (t, x) ∂μ t` has weak derivative
`t ↦ (∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) + (∫ u dζₜ⁺ - ∫ u dζₜ⁻)` on `(a, b)`. -/
theorem hasWeakLineDerivOn_integral (hc : IsContinuityEquationWithSignedSource μ v ζ a b)
    {u : ℝ × E → ℝ} (hu : ContDiff ℝ 1 u) {M M' : ℝ} (huM : ∀ q, ‖u q‖ ≤ M)
    (hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M') :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ∫ x, u (t, x) ∂μ t)
      (fun t ↦ (∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) +
        (∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.posPart -
          ∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.negPart)) 1 := by
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (hc.integrableOn_integral_of_norm_le hu.continuous.stronglyMeasurable
      huM).locallyIntegrableOn,
    ((hc.integrableOn_integral_fderiv_of_norm_fderiv_le hDu).add
      (hc.integrableOn_signedSource_integral hu.continuous.stronglyMeasurable huM))
      |>.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hφ0 (t : ℝ) (ht : t ∉ Ioo a b) : (φ : ℝ → ℝ) t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' ↦ ht (φ.tsupport_subset h')
  have hφ'0 (t : ℝ) (ht : t ∉ Ioo a b) : deriv (φ : ℝ → ℝ) t = 0 := by
    rw [← TauCeti.lineDeriv_one,
      TauCeti.lineDeriv_of_notMem_tsupport fun h' ↦ ht (φ.tsupport_subset h')]
  have h₁ : ∫ t, deriv (φ : ℝ → ℝ) t * ∫ x, u (t, x) ∂μ t =
      ∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t * ∫ x, u (t, x) ∂μ t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [hφ'0 t ht, zero_mul]).symm
  have h₂ : ∫ t, (φ : ℝ → ℝ) t * ((∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) +
        (∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.posPart -
          ∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.negPart)) =
      ∫ t in Ioo a b, (φ : ℝ → ℝ) t * ((∫ x, fderiv ℝ u (t, x) (1, v t x) ∂μ t) +
        (∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.posPart -
          ∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.negPart)) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [hφ0 t ht, zero_mul]).symm
  simp_rw [TauCeti.lineDeriv_one, smul_eq_mul]
  rw [h₁, h₂]
  exact hc.integral_deriv_mul_integral_eq_neg (φ.contDiff.of_le (by simp)) φ.tsupport_subset
    hu huM hDu

/-- **Boundary-time identity for the continuity equation with signed source.** Along a curve
`ν : ℝ → FiniteMeasure E` narrowly continuous on `[a, b]` solving
`IsContinuityEquationWithSignedSource` on `(a, b)`, for every bounded `C¹` `u : ℝ × E → ℝ` with
bounded derivative and all `s, t ∈ [a, b]`,
`(∫ r in s..t, ∫ fderiv u (1, vᵣ) dνᵣ) + (∫ r in s..t, (∫ u dζᵣ⁺ - ∫ u dζᵣ⁻)) =`
`∫ u (t, ·) dνₜ - ∫ u (s, ·) dνₛ`. -/
theorem intervalIntegral_integral_fderiv_eq_sub {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure E)) v ζ a b)
    (hν : ContinuousOn ν (Icc a b)) {u : ℝ × E → ℝ} (hu : ContDiff ℝ 1 u) {M M' : ℝ}
    (huM : ∀ q, ‖u q‖ ≤ M) (hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M') {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (∫ r in s..t, ∫ x, fderiv ℝ u (r, x) (1, v r x) ∂(ν r : Measure E)) +
        (∫ r in s..t, (∫ x, u (r, x) ∂(ζ r).toJordanDecomposition.posPart -
          ∫ x, u (r, x) ∂(ζ r).toJordanDecomposition.negPart)) =
      (∫ x, u (t, x) ∂(ν t : Measure E)) - ∫ x, u (s, x) ∂(ν s : Measure E) := by
  have hud : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hM' : 0 ≤ M' := (norm_nonneg _).trans (hDu 0)
  have hcont : ContinuousOn (fun r ↦ ∫ x, u (r, x) ∂(ν r : Measure E)) (Icc a b) :=
    fun r₀ hr₀ ↦ by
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
  have hi₁ : IntegrableOn (fun r ↦ ∫ x, fderiv ℝ u (r, x) (1, v r x) ∂(ν r : Measure E))
      (Icc a b) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hc.integrableOn_integral_fderiv_of_norm_fderiv_le hDu
  have hi₂ : IntegrableOn (fun r ↦ ∫ x, u (r, x) ∂(ζ r).toJordanDecomposition.posPart -
      ∫ x, u (r, x) ∂(ζ r).toJordanDecomposition.negPart) (Icc a b) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hc.integrableOn_signedSource_integral hu.continuous.stronglyMeasurable huM
  have hweak := (hc.hasWeakLineDerivOn_integral hu huM hDu).integral_eq_sub
    ((hc.integrableOn_integral_fderiv_of_norm_fderiv_le hDu).add
      (hc.integrableOn_signedSource_integral hu.continuous.stronglyMeasurable huM))
    hcont EventuallyEq.rfl hs ht
  rwa [intervalIntegral.integral_add
    (hi₁.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
    (hi₂.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable] at hweak

/-- **Signed mass balance.** Along a narrowly continuous solution `ν : ℝ → FiniteMeasure E`,
`(ν t).real univ - (ν s).real univ = ∫ r in s..t, (ζᵣ⁺.real univ - ζᵣ⁻.real univ)` for all
`s, t ∈ [a, b]`. -/
theorem measureReal_univ_sub_eq_intervalIntegral {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure E)) v ζ a b)
    (hν : ContinuousOn ν (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (ν t : Measure E).real univ - (ν s : Measure E).real univ =
      ∫ r in s..t, ((ζ r).toJordanDecomposition.posPart.real univ -
        (ζ r).toJordanDecomposition.negPart.real univ) := by
  have h1 := hc.intervalIntegral_integral_fderiv_eq_sub hν (u := fun _ ↦ (1 : ℝ)) contDiff_const
    (M := 1) (fun _ ↦ by simp) (M' := 0) (fun _ ↦ by simp) hs ht
  simp only [fderiv_fun_const, zero_apply, integral_zero,
    intervalIntegral.integral_zero, zero_add, integral_const, smul_eq_mul, mul_one] at h1
  exact h1.symm

private lemma ofReal_integral_sub_le_action_add_source_of_fderiv_le {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure E)) v ζ a b)
    (hν : ContinuousOn ν (Icc a b)) (hab : a ≤ b) {L : E → ℝ} {u : ℝ × E → ℝ}
    (hu : ContDiff ℝ 1 u) {lam : ℝ≥0} (huM : ∀ q, ‖u q‖ ≤ (lam : ℝ)) {M' : ℝ}
    (hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M')
    (hsub : ∀ t ∈ Ioo a b, ∀ x w, fderiv ℝ u (t, x) (1, w) ≤ L w) :
    ENNReal.ofReal (∫ x, u (b, x) ∂(ν b : Measure E) - ∫ x, u (a, x) ∂(ν a : Measure E)) ≤
      (∫⁻ t in Ioo a b, ∫⁻ x, ENNReal.ofReal (L (v t x)) ∂(ν t : Measure E)) +
        (lam : ℝ≥0∞) * ∫⁻ t in Ioo a b, ((ζ t).toJordanDecomposition.posPart univ +
          (ζ t).toJordanDecomposition.negPart univ) := by
  rw [← hc.intervalIntegral_integral_fderiv_eq_sub hν hu huM hDu (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab), intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
      (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
    exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
      (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hsub t ht x (v t x)))
  · have hpt (t : ℝ) : ∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.posPart -
        ∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.negPart ≤
        (lam : ℝ) * ((ζ t).toJordanDecomposition.posPart.real univ +
          (ζ t).toJordanDecomposition.negPart.real univ) := by
      have hp : ∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.posPart ≤
          (lam : ℝ) * (ζ t).toJordanDecomposition.posPart.real univ :=
        (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
          norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ huM (t, x))
      have hn : -(∫ x, u (t, x) ∂(ζ t).toJordanDecomposition.negPart) ≤
          (lam : ℝ) * (ζ t).toJordanDecomposition.negPart.real univ :=
        (neg_le_abs _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
          norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ huM (t, x))
      linarith
    have hint_rhs : IntegrableOn (fun t ↦ (lam : ℝ) *
        ((ζ t).toJordanDecomposition.posPart.real univ +
          (ζ t).toJordanDecomposition.negPart.real univ)) (Ioo a b) :=
      (hc.integrableOn_posPart_univ.add hc.integrableOn_negPart_univ).const_mul (lam : ℝ)
    have hle := setIntegral_mono
      (hc.integrableOn_signedSource_integral hu.continuous.stronglyMeasurable huM)
      hint_rhs hpt
    rw [integral_const_mul] at hle
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_mul lam.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine mul_le_mul_right (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans ?_) _
    refine lintegral_mono fun t ↦ ?_
    rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ofReal_measureReal,
      ofReal_measureReal]

private lemma ofReal_integral_hopfLax_sub_le_action_add_source {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure E)) v ζ 0 1)
    (hν : ContinuousOn ν (Icc 0 1)) {p : ℝ} (hp : 1 ≤ p) {lam : ℝ≥0}
    {g : E → ℝ} (hg : Continuous g) (hgC : ∀ x, |g x| ≤ (lam : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (∫ x, TauCeti.hopfLax (‖·‖ ^ p) g 1 x ∂(ν (1 - δ) : Measure E) -
        ∫ x, TauCeti.hopfLax (‖·‖ ^ p) g δ x ∂(ν 0 : Measure E)) ≤
      (∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v t x‖ₑ ^ p ∂(ν t : Measure E)) +
        (lam : ℝ≥0∞) * ∫⁻ t in Ioo 0 1, ((ζ t).toJordanDecomposition.posPart univ +
          (ζ t).toJordanDecomposition.negPart univ) := by
  set H : ℝ → E → ℝ := TauCeti.hopfLax (‖·‖ ^ p) g
  have hgb : BddBelow (range g) := ⟨-(lam : ℝ), forall_mem_range.2 fun x ↦ (abs_le.1 (hgC x)).1⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set U : ℝ × E → ℝ := fun q ↦ H (max (q.1 + δ) (δ / 2)) q.2
  have hUc : Continuous U :=
    (TauCeti.continuousOn_hopfLax_norm_rpow hp hg hgb).comp_continuous
      (f := fun q : ℝ × E ↦ (max (q.1 + δ) (δ / 2), q.2)) (by fun_prop)
      fun _ ↦ lt_max_of_lt_right (half_pos hδ)
  have hUC (q : ℝ × E) : ‖U q‖ ≤ (lam : ℝ) :=
    (Real.norm_eq_abs _).trans_le
      (TauCeti.abs_hopfLax_norm_rpow_le hp0 hgC (le_max_of_le_right (half_pos hδ).le) _)
  let m : Measure (ℝ × E) := Measure.addHaar
  have hloc : LocallyIntegrable U m := hUc.locallyIntegrable
  have hr : 0 < δ / 2 := half_pos hδ
  let β (n : ℕ) : ContDiffBump (0 : ℝ × E) :=
    ⟨(δ / 2) / (n + 2) / 2, (δ / 2) / (n + 2), by positivity, half_lt_self (by positivity)⟩
  have hrOut : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let ψ (n : ℕ) : ℝ × E → ℝ := (β n).normed m ⋆[lsmul ℝ ℝ, m] U
  have hψ1 (n : ℕ) : ContDiff ℝ 1 (ψ n) :=
    (β n).hasCompactSupport_normed.contDiff_convolution_left _ (β n).contDiff_normed hloc
  have hψM (n : ℕ) (q : ℝ × E) : ‖ψ n q‖ ≤ (lam : ℝ) :=
    norm_convolution_lsmul_le_of_forall_norm_le (β n).support_normed_eq.subset
      (β n).nonneg_normed (β n).integral_normed fun p _ ↦ hUC p
  have hψ_lim (q : ℝ × E) : Tendsto (fun n ↦ ψ n q) atTop (𝓝 (U q)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hrOut hUc q
  set b' := 1 - δ
  have hb'0 : 0 ≤ b' := by linarith
  have hb'1 : b' ≤ 1 := by linarith
  have hlimb : Tendsto (fun n ↦ ∫ x, ψ n (b', x) ∂(ν b' : Measure E)) atTop
      (𝓝 (∫ x, U (b', x) ∂(ν b' : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (lam : ℝ))
      (fun n ↦ (((hψ1 n).continuous.comp (Continuous.prodMk_right b')).aestronglyMeasurable))
      (integrable_const (lam : ℝ)) (fun n ↦ ae_of_all _ fun x ↦ hψM n (b', x))
      (ae_of_all _ fun x ↦ hψ_lim (b', x))
  have hlima : Tendsto (fun n ↦ ∫ x, ψ n (0, x) ∂(ν 0 : Measure E)) atTop
      (𝓝 (∫ x, U (0, x) ∂(ν 0 : Measure E))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (lam : ℝ))
      (fun n ↦ (((hψ1 n).continuous.comp (Continuous.prodMk_right 0)).aestronglyMeasurable))
      (integrable_const (lam : ℝ)) (fun n ↦ ae_of_all _ fun x ↦ hψM n (0, x))
      (ae_of_all _ fun x ↦ hψ_lim (0, x))
  have hU_eq1 (x : E) : U (b', x) = H 1 x := by
    simp only [U, b', sub_add_cancel, max_eq_left (show δ / 2 ≤ 1 by linarith)]
  have hU_eq0 (x : E) : U (0, x) = H δ x := by
    simp only [U, zero_add, max_eq_left (half_le_self hδ.le)]
  simp_rw [← hU_eq1, ← hU_eq0]
  refine le_of_tendsto (ENNReal.tendsto_ofReal (hlimb.sub hlima)) (.of_forall fun n ↦ ?_)
  have hρc : HasCompactSupport ((β n).normed m) := (β n).hasCompactSupport_normed
  have hsub_n (t : ℝ) (ht : t ∈ Ioo 0 b') (x w : E) :
      fderiv ℝ (ψ n) (t, x) (1, w) ≤ ‖w‖ ^ p := by
    refine hρc.fderiv_convolution_left_apply_le (β n).contDiff_normed
      (β n).nonneg_normed (β n).integral_normed hloc ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) y hy
    rw [(β n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hy
    have hrn : (β n).rOut < δ / 2 := div_lt_self hr (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have hy1 : |y.1| < δ / 2 := (norm_fst_le y).trans_lt (hy.trans hrn)
    rw [abs_lt] at hy1
    set q := (t, x) - y
    have hq_pos : δ / 2 < q.1 + δ := by simp only [q, Prod.fst_sub]; linarith [ht.1, hy1.2]
    have h1 : max (q.1 + δ) (δ / 2) = q.1 + δ := max_eq_left hq_pos.le
    have h2 : max ((q + s • (1, w)).1 + δ) (δ / 2) = q.1 + δ + s := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      exact (max_eq_left (by linarith [hq_pos, hs])).trans (by ring)
    simp only [U, h1, h2, Prod.snd_add, Prod.smul_snd]
    exact TauCeti.hopfLax_norm_rpow_add_add_smul_le hp hgb (by linarith [hq_pos, hr]) hs.le q.2 w
  have hstep := (hc.mono le_rfl hb'1).ofReal_integral_sub_le_action_add_source_of_fderiv_le
    (hν.mono (Icc_subset_Icc_right hb'1)) hb'0 (hψ1 n) (hψM n)
    (hρc.norm_fderiv_convolution_left_le (β n).contDiff_normed hloc hUC) hsub_n
  refine hstep.trans (add_le_add ?_ (mul_le_mul_right (lintegral_mono_set
    (Ioo_subset_Ioo_right hb'1)) _))
  refine (lintegral_mono_set (Ioo_subset_Ioo_right hb'1)).trans_eq ?_
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (zero_le_one.trans hp), ofReal_norm]

/-- **Chizat–Peyré–Schmitzer–Vialard dynamic lower bound for unbalanced optimal transport**:
along any narrowly continuous curve `ν : ℝ → FiniteMeasure E` on `[0, 1]` solving
`IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure E)) v ζ 0 1`, for every `1 ≤ p` and
`lam : ℝ≥0`, `unbalancedTransportCost (edist ^ p) lam (ν 0) (ν 1)` is bounded above by the kinetic
`p`-action plus `lam` times the integrated Jordan total mass of the signed source `ζ`. -/
theorem unbalancedTransportCost_rpow_le {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure E)) v ζ 0 1)
    (hν : ContinuousOn ν (Icc 0 1)) {p : ℝ} (hp : 1 ≤ p) (lam : ℝ≥0) :
    unbalancedTransportCost (fun z : E × E ↦ edist z.1 z.2 ^ p) (lam : ℝ≥0∞)
        (ν 0 : Measure E) (ν 1 : Measure E) ≤
      (∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v t x‖ₑ ^ p ∂(ν t : Measure E)) +
        (lam : ℝ≥0∞) * ∫⁻ t in Ioo 0 1, ((ζ t).toJordanDecomposition.posPart univ +
          (ζ t).toJordanDecomposition.negPart univ) := by
  have hlsc : LowerSemicontinuous (fun z : E × E ↦ edist z.1 z.2 ^ p) := by
    have hcont : Continuous (fun z : E × E ↦ edist z.1 z.2 ^ p) :=
      (ENNReal.continuous_rpow_const (y := p)).comp continuous_edist
    exact hcont.lowerSemicontinuous
  rw [(isLUB_ofReal_unbalancedDual_of_lowerSemicontinuous
    (c := fun z : E × E ↦ edist z.1 z.2 ^ p) hlsc lam
    (ν 0 : Measure E) (ν 1 : Measure E)).sSup_eq.symm]
  refine sSup_le ?_
  rintro r ⟨φ, ψ, hφb, _, hfeas, rfl⟩
  have hφψ (x y : E) : φ x + ψ y ≤ ‖x - y‖ ^ p := by
    have hxy := hfeas x y
    dsimp only at hxy
    rw [edist_dist, dist_eq_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (zero_le_one.trans hp),
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) p)] at hxy
    exact hxy
  set g : E → ℝ := fun x ↦ -φ x
  have hgC (x : E) : |g x| ≤ (lam : ℝ) := by simpa [g] using hφb x
  have hgb : BddBelow (range g) := ⟨-(lam : ℝ), forall_mem_range.2 fun x ↦ (abs_le.1 (hgC x)).1⟩
  have hHi (t s : ℝ) (hs : 0 < s) :
      Integrable (fun x ↦ TauCeti.hopfLax (‖·‖ ^ p) g s x) (ν t : Measure E) :=
    TauCeti.integrable_hopfLax_norm_rpow (zero_lt_one.trans_le hp) hgC hs _
  have hstep {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
      ENNReal.ofReal (∫ y, ψ y ∂(ν (1 - δ) : Measure E) + ∫ x, φ x ∂(ν 0 : Measure E)) ≤
        (∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v t x‖ₑ ^ p ∂(ν t : Measure E)) +
          (lam : ℝ≥0∞) * ∫⁻ t in Ioo 0 1, ((ζ t).toJordanDecomposition.posPart univ +
            (ζ t).toJordanDecomposition.negPart univ) := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (hc.ofReal_integral_hopfLax_sub_le_action_add_source (g := g) hν hp φ.continuous.neg
        hgC hδ hδ1)
    have hψ_le : ∀ y, ψ y ≤ TauCeti.hopfLax (‖·‖ ^ p) g 1 y := by
      have hdiv := TauCeti.le_hopfLax_norm_rpow_neg_div (t := (1 : ℝ)) zero_lt_one hφψ
      simpa [g, Real.one_rpow, div_one] using hdiv
    have hψ_int := integral_mono (ψ.integrable _) (hHi (1 - δ) 1 zero_lt_one) hψ_le
    have hgi : Integrable g (ν 0 : Measure E) := (φ.integrable _).neg
    have hφ_int := integral_mono (hHi 0 δ hδ) hgi
      (TauCeti.hopfLax_norm_rpow_le_self (zero_lt_one.trans_le hp).ne' hgb hδ.le)
    have hg_int : ∫ x, g x ∂(ν 0 : Measure E) = -∫ x, φ x ∂(ν 0 : Measure E) := integral_neg _
    linarith
  have hψlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1
    ((hν 1 (right_mem_Icc.2 zero_le_one)).tendsto.comp
      (TauCeti.tendsto_sub_nhdsGT_nhdsWithin_Icc zero_lt_one)) ψ
  have hlim := ENNReal.tendsto_ofReal (hψlim.add_const (∫ x, φ x ∂(ν 0 : Measure E)))
  rw [add_comm (∫ x, φ x ∂(ν 0 : Measure E))]
  exact le_of_tendsto hlim <| by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with δ hδ using hstep hδ.1 hδ.2

/-- Total-variation form of `unbalancedTransportCost_rpow_le`. -/
theorem unbalancedTransportCost_rpow_le_totalVariation {ν : ℝ → FiniteMeasure E}
    (hc : IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure E)) v ζ 0 1)
    (hν : ContinuousOn ν (Icc 0 1)) {p : ℝ} (hp : 1 ≤ p) (lam : ℝ≥0) :
    unbalancedTransportCost (fun z : E × E ↦ edist z.1 z.2 ^ p) (lam : ℝ≥0∞)
        (ν 0 : Measure E) (ν 1 : Measure E) ≤
      (∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v t x‖ₑ ^ p ∂(ν t : Measure E)) +
        (lam : ℝ≥0∞) * ∫⁻ t in Ioo 0 1, (ζ t).totalVariation univ := by
  simpa only [SignedMeasure.totalVariation, add_apply] using
    hc.unbalancedTransportCost_rpow_le hν hp lam

end IsContinuityEquationWithSignedSource

/-! ### 3. Concrete sharp dynamic attainment benchmarks on `ℝ` -/

section Benchmarks

/-- **Sharp pure-destruction dynamic benchmark on `ℝ`**: the curve `νₜ = (1 - t)₊ δ_0` from `δ_0`
to `0` with zero velocity and constant signed sink `ζₜ = -δ_0` solves
`IsContinuityEquationWithSignedSource` on `(0, 1)` and attains equality `= lam` in the dynamic
unbalanced lower bound for every `1 ≤ p` and `lam : ℝ≥0`. -/
theorem isContinuityEquationWithSignedSource_pure_destruction_sharp {p : ℝ} (hp : 1 ≤ p)
    (lam : ℝ≥0) :
    let δ₀ : Measure ℝ := Measure.dirac 0
    let ν : ℝ → FiniteMeasure ℝ := fun t ↦
      ⟨ENNReal.ofReal (1 - t) • δ₀, ⟨by
        rw [smul_apply, show δ₀ univ = 1 by simp [δ₀], smul_eq_mul, mul_one]
        exact ENNReal.ofReal_lt_top⟩⟩
    let ζ : ℝ → SignedMeasure ℝ := fun _ ↦ -δ₀.toSignedMeasure
    ContinuousOn ν (Icc 0 1) ∧
      IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure ℝ)) (fun _ _ ↦ 0) ζ 0 1 ∧
      unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) (lam : ℝ≥0∞)
          (ν 0 : Measure ℝ) (ν 1 : Measure ℝ) = (lam : ℝ≥0∞) ∧
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ _, ‖(0 : ℝ)‖ₑ ^ p ∂(ν t : Measure ℝ)) +
          (lam : ℝ≥0∞) * ∫⁻ t in Ioo (0 : ℝ) 1, (ζ t).totalVariation univ = (lam : ℝ≥0∞) := by
  intro δ₀ ν ζ
  have hcont : ContinuousOn ν (Icc 0 1) := by
    intro t₀ _
    refine (FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_)
    have hrew (t : ℝ) : ∫ x, f x ∂(ν t : Measure ℝ) = max (1 - t) 0 * f 0 := by
      change ∫ x, f x ∂(ENNReal.ofReal (1 - t) • Measure.dirac 0) = _
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal']
    simp_rw [hrew]
    exact (((continuous_const.sub continuous_id).max continuous_const).mul
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hce : IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure ℝ))
      (fun _ _ ↦ 0) ζ 0 1 := by
    have haff := isContinuityEquationWithSignedSource_affine δ₀ (0 : Measure ℝ)
      (v := fun _ _ ↦ 0) measurable_const
      (ae_of_all _ fun _ _ ↦ ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩)
    simpa [ν, ζ, δ₀] using haff
  have hν0 : (ν 0 : Measure ℝ) = δ₀ := by simp [ν]
  have hν1 : (ν 1 : Measure ℝ) = 0 := by simp [ν]
  have hub_le : unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) (lam : ℝ≥0∞)
      δ₀ 0 ≤ (lam : ℝ≥0∞) := by
    refine (unbalancedTransportCost_le_mul_add_univ _ _ δ₀ 0).trans_eq ?_
    simp [δ₀]
  have hub_ge : (lam : ℝ≥0∞) ≤
      unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) (lam : ℝ≥0∞) δ₀ 0 := by
    have h := mul_enorm_measureReal_sub_le_unbalancedTransportCost
      (c := fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) (lam := (lam : ℝ≥0∞)) δ₀ 0
    simpa [δ₀] using h
  have hub : unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) (lam : ℝ≥0∞)
      (ν 0 : Measure ℝ) (ν 1 : Measure ℝ) = (lam : ℝ≥0∞) := by
    rw [hν0, hν1]
    exact le_antisymm hub_le hub_ge
  have hrhs : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ _, ‖(0 : ℝ)‖ₑ ^ p ∂(ν t : Measure ℝ)) +
      (lam : ℝ≥0∞) * ∫⁻ t in Ioo (0 : ℝ) 1, (ζ t).totalVariation univ = (lam : ℝ≥0∞) := by
    have hj : (-δ₀.toSignedMeasure).toJordanDecomposition =
        ⟨0, δ₀, Measure.MutuallySingular.zero_left⟩ :=
      SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
    have htv : (-δ₀.toSignedMeasure).totalVariation univ = 1 := by
      simp [SignedMeasure.totalVariation, hj, δ₀]
    simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp), ζ, htv]
  exact ⟨hcont, hce, hub, hrhs⟩

/-- **Sharp mixed-sign pure-source benchmark on `ℝ`**: in the teleportation regime
`2 * (lam : ℝ≥0∞) ≤ 3 ^ p` (`1 ≤ p`), the affine curve `νₜ = (1 - t)₊ δ_0 + t₊ δ_3` with zero
velocity and signed source `ζₜ = δ_3 - δ_0` solves `IsContinuityEquationWithSignedSource` on
`(0, 1)` and attains exact equality `= 2 * lam` in the dynamic unbalanced lower bound. -/
theorem isContinuityEquationWithSignedSource_affine_dirac_zero_three_sharp {p : ℝ} (hp : 1 ≤ p)
    (lam : ℝ≥0) (hlam : 2 * (lam : ℝ≥0∞) ≤ 3 ^ p) :
    let δ₀ : Measure ℝ := Measure.dirac 0
    let δ₃ : Measure ℝ := Measure.dirac 3
    let ν : ℝ → FiniteMeasure ℝ := fun t ↦
      ⟨ENNReal.ofReal (1 - t) • δ₀ + ENNReal.ofReal t • δ₃, ⟨by
        rw [add_apply, smul_apply, smul_apply, show δ₀ univ = 1 by simp [δ₀],
          show δ₃ univ = 1 by simp [δ₃], smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩⟩
    let ζ : ℝ → SignedMeasure ℝ := fun _ ↦ δ₃.toSignedMeasure - δ₀.toSignedMeasure
    ContinuousOn ν (Icc 0 1) ∧
      IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure ℝ)) (fun _ _ ↦ 0) ζ 0 1 ∧
      unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) (lam : ℝ≥0∞)
          (ν 0 : Measure ℝ) (ν 1 : Measure ℝ) = 2 * (lam : ℝ≥0∞) ∧
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ _, ‖(0 : ℝ)‖ₑ ^ p ∂(ν t : Measure ℝ)) +
          (lam : ℝ≥0∞) * ∫⁻ t in Ioo (0 : ℝ) 1, (ζ t).totalVariation univ = 2 * (lam : ℝ≥0∞) := by
  intro δ₀ δ₃ ν ζ
  have hcont : ContinuousOn ν (Icc 0 1) := by
    intro t₀ _
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
    have hrew (t : ℝ) : ∫ x, f x ∂(ν t : Measure ℝ) =
        max (1 - t) 0 * f 0 + max t 0 * f 3 := by
      have : IsFiniteMeasure (ENNReal.ofReal (1 - t) • δ₀) :=
        ⟨by simp [δ₀, ENNReal.ofReal_lt_top]⟩
      have : IsFiniteMeasure (ENNReal.ofReal t • δ₃) :=
        ⟨by simp [δ₃, ENNReal.ofReal_lt_top]⟩
      change ∫ x, f x ∂(ENNReal.ofReal (1 - t) • δ₀ + ENNReal.ofReal t • δ₃) = _
      rw [integral_add_measure (f.integrable _) (f.integrable _),
        integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    simp_rw [hrew]
    exact (((((continuous_const.sub continuous_id).max continuous_const).mul continuous_const).add
      ((continuous_id.max continuous_const).mul continuous_const))).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hce : IsContinuityEquationWithSignedSource (fun t ↦ (ν t : Measure ℝ))
      (fun _ _ ↦ 0) ζ 0 1 :=
    isContinuityEquationWithSignedSource_affine δ₀ δ₃ measurable_const
      (ae_of_all _ fun _ _ ↦ ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩)
  have hν0 : (ν 0 : Measure ℝ) = δ₀ := by simp [ν]
  have hν1 : (ν 1 : Measure ℝ) = δ₃ := by simp [ν]
  have hd3 : edist (0 : ℝ) 3 = 3 := by
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by norm_num)]
    norm_num
  have hc_meas : Measurable (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) :=
    ((ENNReal.continuous_rpow_const (y := p)).comp continuous_edist).measurable
  have hub : unbalancedTransportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ p) (lam : ℝ≥0∞)
      (ν 0 : Measure ℝ) (ν 1 : Measure ℝ) = 2 * (lam : ℝ≥0∞) := by
    rw [hν0, hν1, unbalancedTransportCost_dirac_dirac hc_meas, hd3, min_eq_right hlam]
  have hms : δ₃ ⟂ₘ δ₀ := ⟨{(3 : ℝ)}ᶜ, (MeasurableSet.singleton 3).compl,
    by simp [δ₃], by simp [δ₀]⟩
  have hj : (δ₃.toSignedMeasure - δ₀.toSignedMeasure).toJordanDecomposition = ⟨δ₃, δ₀, hms⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  have htv : (δ₃.toSignedMeasure - δ₀.toSignedMeasure).totalVariation univ = 2 := by
    rw [SignedMeasure.totalVariation, hj, add_apply]
    simp [δ₃, δ₀, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  have hrhs : (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ _, ‖(0 : ℝ)‖ₑ ^ p ∂(ν t : Measure ℝ)) +
      (lam : ℝ≥0∞) * ∫⁻ t in Ioo (0 : ℝ) 1, (ζ t).totalVariation univ = 2 * (lam : ℝ≥0∞) := by
    simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp), ζ, htv, mul_comm]
  exact ⟨hcont, hce, hub, hrhs⟩

end Benchmarks

end MeasureTheory

end
