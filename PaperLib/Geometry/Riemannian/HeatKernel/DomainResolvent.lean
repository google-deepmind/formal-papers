/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSobolev
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Order, Sub-Markovianity, and Domain Monotonicity of the Dirichlet Resolvent

This module establishes the order-theoretic and potential-theoretic properties of the Dirichlet
resolvent `(L_Ω + λ)⁻¹` on open subsets `Ω : Opens M` of a Riemannian manifold `(M, g)`:
- zero-extension `extendZeroLpOpens` between `L²(Ω₁)` and `L²(Ω₂)` and the constant-one element
  `oneLpOpens` on precompact opens;
- the smooth ramp `smoothRamp` approximating `t ↦ max t 0`;
- positivity (`dirichletResolventL2_nonneg`), sub-Markovianity (`dirichletResolventL2_le_const`),
  and order monotonicity (`dirichletResolventL2_mono`), together with strong `H¹₀(Ω)` smooth
  approximants obeying matching pointwise bounds;
- domain monotonicity (`dirichletResolventL2_mono_opens`, `dirichletResolventL2_mono_opens_le`,
  `dirichletResolventL2_one_mono_opens`),
under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Zero-Extension and Constant-One Elements in `L²(Ω)` -/

section LpOpensHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Continuous linear zero-extension `L²(Ω₁) →L[ℝ] L²(Ω₂)` for `Ω₁ ≤ Ω₂`. -/
def extendZeroLpOpens {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) :
    Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₂ : Set M)) :=
  (extendByZeroLpₗᵢ ℝ (riemannianVolume I M)
    Ω₁.isOpen.measurableSet.nullMeasurableSet h).toContinuousLinearMap

/-- On `Ω₂`, `extendZeroLpOpens I h f` agrees a.e. with the indicator of `Ω₁` times `f`. -/
theorem extendZeroLpOpens_ae_eq {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))) :
    (extendZeroLpOpens I h f : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)]
      (Ω₁ : Set M).indicator (f : M → ℝ) :=
  coeFn_extendByZeroLpₗᵢ ℝ Ω₁.isOpen.measurableSet.nullMeasurableSet h f

/-- On `Ω₁`, `extendZeroLpOpens I h f` agrees a.e. with `f`. -/
theorem extendZeroLpOpens_ae_eq_of_mem {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω₂ : Set M),
      x ∈ (Ω₁ : Set M) → extendZeroLpOpens I h f x = f x :=
  ae_extendByZeroLpₗᵢ_eq_of_mem ℝ Ω₁.isOpen.measurableSet.nullMeasurableSet h f

/-- Outside `Ω₁`, `extendZeroLpOpens I h f` vanishes a.e. on `Ω₂`. -/
theorem extendZeroLpOpens_ae_eq_zero_of_notMem {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω₂ : Set M),
      x ∉ (Ω₁ : Set M) → extendZeroLpOpens I h f x = 0 :=
  ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ Ω₁.isOpen.measurableSet.nullMeasurableSet h f

/-- Restricting `extendZeroLpOpens I h f` back to `Ω₁` recovers `f` a.e. -/
theorem extendZeroLpOpens_ae_eq_restrict {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))) :
    (extendZeroLpOpens I h f : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω₁ : Set M)]
      (f : M → ℝ) :=
  coeFn_extendByZeroLpₗᵢ_restrict ℝ Ω₁.isOpen.measurableSet.nullMeasurableSet h f

/-- `extendZeroLpOpens` preserves the `L²` inner product. -/
@[simp] theorem inner_extendZeroLpOpens {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (f g : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))) :
    ⟪extendZeroLpOpens I h f, extendZeroLpOpens I h g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (extendByZeroLpₗᵢ ℝ (riemannianVolume I M)
    Ω₁.isOpen.measurableSet.nullMeasurableSet h).inner_map_map f g

/-- `extendZeroLpOpens` preserves a.e. nonnegativity. -/
theorem extendZeroLpOpens_nonneg {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))}
    (hf : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω₁ : Set M)] (f : M → ℝ)) :
    0 ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)] (extendZeroLpOpens I h f : M → ℝ) := by
  have hind : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω₂ : Set M),
      0 ≤ (Ω₁ : Set M).indicator (f : M → ℝ) x := by
    have h1 := (ae_restrict_iff' Ω₁.isOpen.measurableSet).mp hf
    filter_upwards [ae_restrict_of_ae h1] with x hx
    by_cases hx1 : x ∈ (Ω₁ : Set M)
    · rw [indicator_of_mem hx1]; exact hx hx1
    · rw [indicator_of_notMem hx1]
  filter_upwards [extendZeroLpOpens_ae_eq I h f, hind] with x hx h0
  rw [hx]; exact h0

/-- Zero-extension intertwines `DomainH10.toLpRestrict` with `DomainH10.inclusion`. -/
theorem extendZeroLpOpens_toLpRestrict {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) (w : DomainH10 I Ω₁) :
    extendZeroLpOpens I h (DomainH10.toLpRestrict I Ω₁ w) =
      DomainH10.toLpRestrict I Ω₂ (DomainH10.inclusion h w) := by
  refine DomainH10.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [DomainH10.inclusion_ofSmoothCompact]
  have hsupp : Function.support (u : M → ℝ) ⊆ (Ω₁ : Set M) :=
    (subset_tsupport (u : M → ℝ)).trans u.tsupport_subset
  have h2 : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω₂ : Set M),
      DomainH10.toLpRestrict I Ω₂ (DomainH10.ofSmoothCompact (DomainSmoothCompact.inclusion h u)) x
        = u x := by
    filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq
      (DomainSmoothCompact.inclusion h u)] with x hx
    rw [hx, DomainSmoothCompact.inclusion_apply]
  exact extendByZeroLpₗᵢ_eq_of_ae_eq ℝ Ω₁.isOpen.measurableSet.nullMeasurableSet h hsupp
    (DomainH10.toLpRestrict_ofSmoothCompact_ae_eq u) h2

private lemma measure_opens_lt_top (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) :
    riemannianVolume I M (Ω : Set M) < ⊤ :=
  (measure_mono subset_closure).trans_lt hΩ.measure_lt_top

/-- The constant function `1` as an element of `L²(Ω)` for precompact `Ω`. -/
def oneLpOpens (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) :
    Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
  have : Fact (riemannianVolume I M (Ω : Set M) < ⊤) := ⟨measure_opens_lt_top I Ω hΩ⟩
  (memLp_const (1 : ℝ)).toLp (fun _ : M ↦ (1 : ℝ))

/-- `oneLpOpens` equals `1` almost everywhere on `Ω`. -/
theorem oneLpOpens_ae_eq (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) :
    (oneLpOpens I Ω hΩ : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      fun _ ↦ (1 : ℝ) := by
  have : Fact (riemannianVolume I M (Ω : Set M) < ⊤) := ⟨measure_opens_lt_top I Ω hΩ⟩
  exact (memLp_const (1 : ℝ)).coeFn_toLp

/-- `oneLpOpens` is almost everywhere nonnegative on `Ω`. -/
theorem oneLpOpens_nonneg (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M))) :
    0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] (oneLpOpens I Ω hΩ : M → ℝ) := by
  filter_upwards [oneLpOpens_ae_eq I Ω hΩ] with x hx
  rw [hx]; exact zero_le_one

/-- Zero-extension of `oneLpOpens I Ω₁` is a.e. bounded above by `oneLpOpens I Ω₂`. -/
theorem extendZeroLpOpens_oneLpOpens_le {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (hΩ₁ : IsCompact (closure (Ω₁ : Set M))) (hΩ₂ : IsCompact (closure (Ω₂ : Set M))) :
    (extendZeroLpOpens I h (oneLpOpens I Ω₁ hΩ₁) : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)] (oneLpOpens I Ω₂ hΩ₂ : M → ℝ) := by
  have h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω₂ : Set M),
      x ∈ (Ω₁ : Set M) → (oneLpOpens I Ω₁ hΩ₁ : M → ℝ) x = 1 :=
    ae_restrict_of_ae ((ae_restrict_iff' Ω₁.isOpen.measurableSet).mp (oneLpOpens_ae_eq I Ω₁ hΩ₁))
  filter_upwards [extendZeroLpOpens_ae_eq I h (oneLpOpens I Ω₁ hΩ₁),
    oneLpOpens_ae_eq I Ω₂ hΩ₂, h1] with x hExt h2 hmem
  rw [hExt, h2]
  by_cases hx1 : x ∈ (Ω₁ : Set M)
  · rw [indicator_of_mem hx1, hmem hx1]
  · rw [indicator_of_notMem hx1]; exact zero_le_one

end LpOpensHelpers

/-! ### Section 2: Smooth Ramp, Variational Energy Decrease, and Nonnegativity -/

section SmoothRamp

/-- Smooth ramp `φ_ε(t) := ∫₀ᵗ smoothTransition (s / ε) ds` approximating `max t 0`. -/
def smoothRamp (ε : ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / ε)

/-- Definitional formula for `smoothRamp`. -/
theorem smoothRamp_def (ε t : ℝ) :
    smoothRamp ε t = ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / ε) := (rfl)

/-- Derivative of `smoothRamp ε` at `t`. -/
theorem hasDerivAt_smoothRamp (ε t : ℝ) :
    HasDerivAt (smoothRamp ε) (Real.smoothTransition (t / ε)) t := by
  have hcont : Continuous (fun s : ℝ ↦ Real.smoothTransition (s / ε)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Smoothness of `smoothRamp ε`. -/
theorem contDiff_smoothRamp (ε : ℝ) : ContDiff ℝ ∞ (smoothRamp ε) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothRamp ε t).differentiableAt, ?_⟩
  have hder : deriv (smoothRamp ε) = fun s : ℝ ↦ Real.smoothTransition (s / ε) :=
    funext fun t ↦ (hasDerivAt_smoothRamp ε t).deriv
  rw [hder]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)

/-- `smoothRamp ε t` vanishes for `t ≤ 0` when `ε > 0`. -/
theorem smoothRamp_eq_zero_of_nonpos {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ≤ 0) :
    smoothRamp ε t = 0 := by
  rw [smoothRamp_def]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
    intervalIntegral.integral_zero]
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (Set.uIcc_of_ge ht ▸ hs).2 hε.le)

/-- `smoothRamp ε t` is nonnegative when `ε > 0`. -/
theorem smoothRamp_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ smoothRamp ε t := by
  by_cases ht : t ≤ 0
  · rw [smoothRamp_eq_zero_of_nonpos hε ht]
  · rw [smoothRamp_def]
    exact intervalIntegral.integral_nonneg (le_of_not_ge ht)
      fun _ _ ↦ Real.smoothTransition.nonneg _

/-- Upper bound `smoothRamp ε t ≤ max t 0` for `ε > 0`. -/
theorem smoothRamp_le_max {ε : ℝ} (hε : 0 < ε) (t : ℝ) : smoothRamp ε t ≤ max t 0 := by
  by_cases ht : t ≤ 0
  · rw [smoothRamp_eq_zero_of_nonpos hε ht]; exact le_max_right t 0
  · push Not at ht
    rw [max_eq_left ht.le]
    have hcont : Continuous (fun s : ℝ ↦ Real.smoothTransition (s / ε)) :=
      Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
    have hle := intervalIntegral.integral_mono_on ht.le (hcont.intervalIntegrable 0 t)
      (intervalIntegrable_const (μ := volume)) fun _ _ ↦ Real.smoothTransition.le_one _
    simpa [smoothRamp_def] using hle

/-- Lower bound `max t 0 - ε ≤ smoothRamp ε t` for `ε > 0`. -/
theorem max_sub_le_smoothRamp {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    max t 0 - ε ≤ smoothRamp ε t := by
  by_cases ht : t ≤ ε
  · exact (show max t 0 - ε ≤ 0 by have := max_le ht hε.le; linarith).trans
      (smoothRamp_nonneg hε t)
  · push Not at ht
    rw [max_eq_left (hε.le.trans ht.le)]
    have hcont : Continuous (fun s : ℝ ↦ Real.smoothTransition (s / ε)) :=
      Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 ε) (hcont.intervalIntegrable (μ := volume) ε t)
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..ε, Real.smoothTransition (s / ε) :=
      intervalIntegral.integral_nonneg hε.le fun _ _ ↦ Real.smoothTransition.nonneg _
    have h2 : t - ε ≤ ∫ s in ε..t, Real.smoothTransition (s / ε) := by
      have hge := intervalIntegral.integral_mono_on ht.le
        (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable ε t) fun s hs ↦ by
          rw [Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr hs.1)]
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hge
      exact hge
    rw [smoothRamp_def]
    linarith

/-- Quadratic comparison `smoothRamp ε t ^ 2 ≤ (t + a) * smoothRamp ε t` for `ε > 0` and `a ≥ 0`. -/
theorem smoothRamp_sq_le_mul_add {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (t : ℝ) :
    smoothRamp ε t ^ 2 ≤ (t + a) * smoothRamp ε t := by
  by_cases ht : t ≤ 0
  · rw [smoothRamp_eq_zero_of_nonpos hε ht]; simp
  · push Not at ht
    have hle : smoothRamp ε t ≤ t := by simpa [max_eq_left ht.le] using smoothRamp_le_max hε t
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (smoothRamp_nonneg hε t)

/-- Fatou-based helper: if `f k → g` a.e. and `∫ (f k)² → 0`, then `g = 0` a.e. -/
private lemma ae_eq_zero_of_tendsto_integral_sq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_meas : ∀ k, AEMeasurable (f k) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (hint : ∀ k, Integrable (fun x ↦ f k x ^ 2) μ)
    (hzero : Tendsto (fun k ↦ ∫ x, f k x ^ 2 ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, g x = 0 := by
  have hg_meas : AEMeasurable g μ := aemeasurable_of_tendsto_metrizable_ae atTop hf_meas hlim
  have hlint_eq : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ = 0 := by
    refine le_antisymm ?_ bot_le
    have h1 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ =
        ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (f k x ^ 2)) atTop ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim] with x hx
      exact ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp
        hx).liminf_eq.symm
    rw [h1]
    refine (lintegral_liminf_le' fun k ↦ ((hf_meas k).pow_const 2).ennreal_ofReal).trans ?_
    have h2 : (fun k ↦ ∫⁻ x, ENNReal.ofReal (f k x ^ 2) ∂μ) =
        fun k ↦ ENNReal.ofReal (∫ x, f k x ^ 2 ∂μ) := funext fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hint k) (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    rw [h2]
    have hlim0 : Tendsto (fun k ↦ ENNReal.ofReal (∫ x, f k x ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hzero
    exact le_of_eq hlim0.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff' ((hg_meas.pow_const 2).ennreal_ofReal)).mp hlint_eq]
    with x hx
  exact sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (sq_nonneg _))

end SmoothRamp

section CompSmoothCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Postcomposing a compactly supported smooth function with a smooth map fixing `0` stays in
`DomainSmoothCompact I Ω`. -/
private def compDomainSmoothCompact {Ω : Opens M} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg0 : g 0 = 0) (u : DomainSmoothCompact I Ω) : DomainSmoothCompact I Ω :=
  have hsupp : Function.support (fun x ↦ g (u x)) ⊆ Function.support (u : M → ℝ) := fun x hx hux ↦
    hx (by dsimp only; rw [hux, hg0])
  DomainSmoothCompact.mk
    ⟨fun x ↦ g (u x), hg.contMDiff.comp u.contMDiff⟩
    (u.hasCompactSupport.comp_left hg0)
    ((closure_mono hsupp).trans u.tsupport_subset)

private lemma compDomainSmoothCompact_apply {Ω : Opens M} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg0 : g 0 = 0) (u : DomainSmoothCompact I Ω) (x : M) :
    compDomainSmoothCompact I g hg hg0 u x = g (u x) :=
  congrFun (DomainSmoothCompact.coe_mk _ _ _) x

end CompSmoothCompact

section VariationalOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma integrable_mul_smoothCompact {Ω : Opens M} (u v : DomainSmoothCompact I Ω) :
    Integrable (fun x ↦ u x * v x) (riemannianVolume I M) :=
  (u.continuous.mul v.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right

private lemma integrable_sq_smoothCompact {Ω : Opens M} (u : DomainSmoothCompact I Ω) :
    Integrable (fun x ↦ u x ^ 2) (riemannianVolume I M) :=
  (integrable_mul_smoothCompact I u u).congr (Eventually.of_forall fun x ↦ (sq (u x)).symm)

private lemma integrable_inner_grad_smoothCompact {Ω : Opens M} (u v : DomainSmoothCompact I Ω) :
    Integrable (fun x ↦ ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ)
      (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (v.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
    (u.hasCompactSupport.inner_mgradient (I := I) (mgradient I (v : M → ℝ)))

/-- Extract an a.e. convergent subsequence on `Ω` from `H¹₀(Ω)` convergence of smooth compactly
supported functions. -/
private lemma exists_subseq_ae_tendsto_of_tendsto_domainH10 {Ω : Opens M}
    {v : ℕ → DomainSmoothCompact I Ω} {w : DomainH10 I Ω}
    (hv : Tendsto (fun k ↦ DomainH10.ofSmoothCompact (v k)) atTop (𝓝 w)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      Tendsto (fun i ↦ v (ns i) x) atTop (𝓝 (DomainH10.toLpRestrict I Ω w x)) := by
  have hLp := (DomainH10.toLpRestrict I Ω).continuous.continuousAt.tendsto.comp hv
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), ∀ i,
      DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (v (ns i))) x = v (ns i) x :=
    ae_all_iff.mpr fun i ↦ DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (v (ns i))
  refine ⟨ns, hmono, ?_⟩
  filter_upwards [hns, hcoe] with x hx hxeq
  exact hx.congr hxeq

/-- If `ofSmoothCompact (u k) → dirichletResolventH10 I Ω hlam f` and `g : ℝ → ℝ` is smooth,
fixes `0`, has `0 ≤ g' ≤ 1`, and decreases the local potential `(λ/2) t² - f(x) t` a.e. on `Ω`,
then `ofSmoothCompact (g ∘ u k)` also converges strongly to `dirichletResolventH10 I Ω hlam f`. -/
private lemma tendsto_comp_dirichletResolventH10 (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)))
    {u : ℕ → DomainSmoothCompact I Ω}
    (hu : Tendsto (fun k ↦ DomainH10.ofSmoothCompact (u k)) atTop
      (𝓝 (dirichletResolventH10 I Ω hlam f)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0)
    (hg' : ∀ t, 0 ≤ deriv g t ∧ deriv g t ≤ 1)
    (hpot : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), ∀ t : ℝ,
      (lam / 2) * (g t) ^ 2 - f x * g t ≤ (lam / 2) * t ^ 2 - f x * t) :
    Tendsto (fun k ↦ DomainH10.ofSmoothCompact (compDomainSmoothCompact I g hg hg0 (u k))) atTop
      (𝓝 (dirichletResolventH10 I Ω hlam f)) := by
  let w := dirichletResolventH10 I Ω hlam f
  let μ := riemannianVolume I M
  let μΩ := μ.restrict (Ω : Set M)
  let J : DomainH10 I Ω → ℝ := fun z ↦
    (1 / 2 : ℝ) * dirichletResolventForm I Ω lam z z - ⟪f, DomainH10.toLpRestrict I Ω z⟫_ℝ
  have hJ_sub : ∀ z : DomainH10 I Ω,
      J z - J w = (1 / 2 : ℝ) * dirichletResolventForm I Ω lam (z - w) (z - w) := fun z ↦ by
    have hweak : ⟪f, DomainH10.toLpRestrict I Ω (z - w)⟫_ℝ =
        dirichletResolventForm I Ω lam w (z - w) := by
      rw [dirichletResolventForm_apply]
      exact (dirichletForm_add_mul_massForm_dirichletResolventH10 I Ω hlam f (z - w)).symm
    have hlin : ⟪f, DomainH10.toLpRestrict I Ω z⟫_ℝ - ⟪f, DomainH10.toLpRestrict I Ω w⟫_ℝ =
        dirichletResolventForm I Ω lam w (z - w) := by
      rw [← inner_sub_right, ← map_sub, hweak]
    have hsym := dirichletResolventForm_symm I Ω lam z w
    have hexp : dirichletResolventForm I Ω lam (z - w) (z - w) =
        dirichletResolventForm I Ω lam z z - 2 * dirichletResolventForm I Ω lam w z +
          dirichletResolventForm I Ω lam w w := by
      simp only [map_sub, sub_apply, hsym]; ring
    have hexp2 : dirichletResolventForm I Ω lam w (z - w) =
        dirichletResolventForm I Ω lam w z - dirichletResolventForm I Ω lam w w := by
      simp only [map_sub]
    dsimp [J]; linarith
  have hJ_cont : Continuous J := by dsimp [J]; fun_prop
  have hJ_le : ∀ k, J (DomainH10.ofSmoothCompact (compDomainSmoothCompact I g hg hg0 (u k))) ≤
      J (DomainH10.ofSmoothCompact (u k)) := fun k ↦ by
    let vk := compDomainSmoothCompact I g hg hg0 (u k)
    have hvk_coe : (vk : M → ℝ) = g ∘ (u k : M → ℝ) :=
      funext fun y ↦ compDomainSmoothCompact_apply I g hg hg0 (u k) y
    have hD_le : DomainH10.dirichletForm (DomainH10.ofSmoothCompact vk)
        (DomainH10.ofSmoothCompact vk) ≤
        DomainH10.dirichletForm (DomainH10.ofSmoothCompact (u k))
          (DomainH10.ofSmoothCompact (u k)) := by
      rw [DomainH10.dirichletForm_ofSmoothCompact, DomainH10.dirichletForm_ofSmoothCompact]
      refine integral_mono (integrable_inner_grad_smoothCompact I vk vk)
        (integrable_inner_grad_smoothCompact I (u k) (u k)) fun x ↦ ?_
      have hchain : mgradient I (vk : M → ℝ) x =
          deriv g (u k x) • mgradient I (u k : M → ℝ) x := by
        rw [hvk_coe]
        exact mgradient_comp_deriv ((hg.differentiable (by simp)).differentiableAt)
          (((u k).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero x)
      rw [hchain, inner_smul_left, inner_smul_right, conj_trivial]
      have hdg := hg' (u k x)
      have hsq : deriv g (u k x) * deriv g (u k x) ≤ 1 := by nlinarith
      calc deriv g (u k x) * (deriv g (u k x) *
              ⟪mgradient I (u k : M → ℝ) x, mgradient I (u k : M → ℝ) x⟫_ℝ)
          = (deriv g (u k x) * deriv g (u k x)) *
              ⟪mgradient I (u k : M → ℝ) x, mgradient I (u k : M → ℝ) x⟫_ℝ := by ring
        _ ≤ 1 * ⟪mgradient I (u k : M → ℝ) x, mgradient I (u k : M → ℝ) x⟫_ℝ :=
            mul_le_mul_of_nonneg_right hsq real_inner_self_nonneg
        _ = ⟪mgradient I (u k : M → ℝ) x, mgradient I (u k : M → ℝ) x⟫_ℝ := one_mul _
    have hint_pot : ∀ z : DomainSmoothCompact I Ω,
        Integrable (fun x ↦ (lam / 2) * z x ^ 2) μΩ ∧ Integrable (fun x ↦ f x * z x) μΩ :=
      fun z ↦ ⟨((integrable_sq_smoothCompact I z).const_mul (lam / 2)).integrableOn, by
        refine (L2.integrable_inner (𝕜 := ℝ) f
          (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact z))).congr ?_
        filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq z] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]⟩
    have hpot_int : ∀ z : DomainSmoothCompact I Ω,
        (lam / 2) * DomainH10.massForm (DomainH10.ofSmoothCompact z) (DomainH10.ofSmoothCompact z) -
          ⟪f, DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact z)⟫_ℝ =
        ∫ x, ((lam / 2) * z x ^ 2 - f x * z x) ∂μΩ := fun z ↦ by
      rw [integral_sub (hint_pot z).1 (hint_pot z).2]
      congr 1
      · rw [DomainH10.massForm_ofSmoothCompact, integral_const_mul]
        congr 1
        rw [show (fun x ↦ z x ^ 2) = fun x ↦ z x * z x from funext fun x ↦ sq (z x)]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [z.eq_zero_of_notMem hx]).symm
      · rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq z] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hpot_le : (lam / 2) * DomainH10.massForm (DomainH10.ofSmoothCompact vk)
          (DomainH10.ofSmoothCompact vk) -
          ⟪f, DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact vk)⟫_ℝ ≤
        (lam / 2) * DomainH10.massForm (DomainH10.ofSmoothCompact (u k))
          (DomainH10.ofSmoothCompact (u k)) -
          ⟪f, DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (u k))⟫_ℝ := by
      rw [hpot_int vk, hpot_int (u k)]
      refine integral_mono_ae ((hint_pot vk).1.sub (hint_pot vk).2)
        ((hint_pot (u k)).1.sub (hint_pot (u k)).2) ?_
      filter_upwards [hpot] with x hx
      rw [compDomainSmoothCompact_apply]
      exact hx (u k x)
    dsimp [J]
    rw [dirichletResolventForm_apply, dirichletResolventForm_apply]
    linarith
  have hcoerc : ∀ z : DomainH10 I Ω,
      min 1 lam * ‖z - w‖ ^ 2 ≤ dirichletResolventForm I Ω lam (z - w) (z - w) := fun z ↦ by
    have hnorm_sq : ‖z - w‖ ^ 2 =
        DomainH10.dirichletForm (z - w) (z - w) + DomainH10.massForm (z - w) (z - w) := by
      rw [← real_inner_self_eq_norm_sq, DomainH10.dirichletForm_apply,
        DomainH10.massForm_apply, sub_add_cancel]
    have hD := DomainH10.dirichletForm_self_nonneg (z - w)
    have hM := DomainH10.massForm_self_nonneg (z - w)
    rw [dirichletResolventForm_apply, hnorm_sq, mul_add]
    exact add_le_add (by nlinarith [min_le_left (1 : ℝ) lam])
      (mul_le_mul_of_nonneg_right (min_le_right 1 lam) hM)
  have hc_pos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hJ_lim : Tendsto (fun k ↦ J (DomainH10.ofSmoothCompact (u k)) - J w) atTop (𝓝 0) := by
    have h1 := (hJ_cont.continuousAt.tendsto.comp hu).sub (tendsto_const_nhds (x := J w))
    simpa only [Function.comp_def, w, sub_self] using h1
  have hsq_lim : Tendsto (fun k ↦
      ‖DomainH10.ofSmoothCompact (compDomainSmoothCompact I g hg hg0 (u k)) - w‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (hJ_lim.const_mul (2 / min 1 lam)))
    have h1 := hcoerc (DomainH10.ofSmoothCompact (compDomainSmoothCompact I g hg hg0 (u k)))
    have h2 := hJ_sub (DomainH10.ofSmoothCompact (compDomainSmoothCompact I g hg hg0 (u k)))
    have h3 := hJ_le k
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim

/-- Any `w : DomainH10 I Ω` can be approximated in `DomainH10 I Ω` by a sequence in
`DomainSmoothCompact I Ω`. -/
private lemma exists_seq_domainSmoothCompact_tendsto {Ω : Opens M} (w : DomainH10 I Ω) :
    ∃ u : ℕ → DomainSmoothCompact I Ω,
      Tendsto (fun k ↦ DomainH10.ofSmoothCompact (u k)) atTop (𝓝 w) := by
  have hchoose : ∀ k : ℕ, ∃ u : DomainSmoothCompact I Ω,
      dist (DomainH10.ofSmoothCompact u) w < (1 : ℝ) / (k + 1) := fun k ↦ by
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp
      (DomainH10.denseRange_ofSmoothCompact (I := I) (Ω := Ω)) w ((1 : ℝ) / (k + 1)) (by positivity)
    exact ⟨u, by rwa [dist_comm]⟩
  choose u hu using hchoose
  refine ⟨u, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk ↦ (hu k).trans_le (le_trans ?_ hN.le)⟩
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)

/-- If `f ≥ 0` a.e. on `Ω`, then for every `δ > 0` the resolvent `dirichletResolventH10 I Ω hlam f`
admits a strongly convergent sequence `v_k ∈ DomainSmoothCompact I Ω` with `v_k ≥ -δ` everywhere. -/
theorem exists_seq_domainSmoothCompact_tendsto_dirichletResolventH10_ge (Ω : Opens M) {lam : ℝ}
    (hlam : 0 < lam) {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hf : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] (f : M → ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℕ → DomainSmoothCompact I Ω,
      Tendsto (fun k ↦ DomainH10.ofSmoothCompact (v k)) atTop
        (𝓝 (dirichletResolventH10 I Ω hlam f)) ∧
      ∀ k x, -δ ≤ v k x := by
  obtain ⟨u, hu⟩ := exists_seq_domainSmoothCompact_tendsto I (dirichletResolventH10 I Ω hlam f)
  let ψ : ℝ → ℝ := fun t ↦ t + smoothRamp δ (-t)
  have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_id.add ((contDiff_smoothRamp δ).comp contDiff_neg)
  have hψ0 : ψ 0 = 0 := by simp [ψ, smoothRamp_eq_zero_of_nonpos hδ le_rfl]
  have hψ_hasDeriv : ∀ t, HasDerivAt ψ (1 - Real.smoothTransition (-t / δ)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ smoothRamp δ (-s))
        (Real.smoothTransition (-t / δ) * (-1)) t :=
      (hasDerivAt_smoothRamp δ (-t)).comp t (hasDerivAt_neg t)
    simpa only [ψ, mul_neg_one, ← sub_eq_add_neg] using (hasDerivAt_id' t).fun_add h1
  have hψ_deriv : ∀ t, 0 ≤ deriv ψ t ∧ deriv ψ t ≤ 1 := fun t ↦ by
    rw [(hψ_hasDeriv t).deriv]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
  have hψ_ge_neg : ∀ t, -δ ≤ ψ t := fun t ↦ by
    have h1 := max_sub_le_smoothRamp hδ (-t)
    have h2 : -t ≤ max (-t) 0 := le_max_left _ _
    dsimp [ψ]; linarith
  have hψ_sq : ∀ t, ψ t ^ 2 ≤ t ^ 2 := fun t ↦ by
    by_cases ht : 0 ≤ t
    · simp [ψ, smoothRamp_eq_zero_of_nonpos hδ (neg_nonpos.mpr ht)]
    · push Not at ht
      have h0 := smoothRamp_nonneg hδ (-t)
      have hle : smoothRamp δ (-t) ≤ -t := by
        simpa [max_eq_left (neg_nonneg.mpr ht.le)] using smoothRamp_le_max hδ (-t)
      dsimp [ψ]; nlinarith
  have hpot : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), ∀ t : ℝ,
      (lam / 2) * (ψ t) ^ 2 - f x * ψ t ≤ (lam / 2) * t ^ 2 - f x * t := by
    filter_upwards [hf] with x hx t
    have h1 : (lam / 2) * (ψ t) ^ 2 ≤ (lam / 2) * t ^ 2 :=
      mul_le_mul_of_nonneg_left (hψ_sq t) (by linarith)
    have h2 : f x * t ≤ f x * ψ t :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (smoothRamp_nonneg hδ (-t))) hx
    linarith
  refine ⟨fun k ↦ compDomainSmoothCompact I ψ hψ_smooth hψ0 (u k),
    tendsto_comp_dirichletResolventH10 I Ω hlam f hu ψ hψ_smooth hψ0 hψ_deriv hpot,
    fun k x ↦ ?_⟩
  rw [compDomainSmoothCompact_apply]
  exact hψ_ge_neg (u k x)

/-- Positivity of the `L²(Ω)` Dirichlet resolvent: `f ≥ 0` a.e. implies `R_λ f ≥ 0` a.e. -/
theorem dirichletResolventL2_nonneg (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hf : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] (f : M → ℝ)) :
    0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      (dirichletResolventL2 I Ω hlam f : M → ℝ) := by
  have hge_neg : ∀ n : ℕ, ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      -((1 : ℝ) / (n + 1)) ≤ dirichletResolventL2 I Ω hlam f x := fun n ↦ by
    obtain ⟨v, hv, hvb⟩ := exists_seq_domainSmoothCompact_tendsto_dirichletResolventH10_ge I Ω hlam
      hf (δ := (1 : ℝ) / (n + 1)) (by positivity)
    obtain ⟨ns, -, hns⟩ := exists_subseq_ae_tendsto_of_tendsto_domainH10 I hv
    rw [dirichletResolventL2_apply]
    filter_upwards [hns] with x hx
    exact ge_of_tendsto' hx fun i ↦ hvb (ns i) x
  filter_upwards [ae_all_iff.mpr hge_neg] with x hx
  have hlim : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / (n + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  exact le_of_tendsto' hlim hx

/-! ### Section 3: Sub-Markovianity -/

private lemma upperCap_props {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    let τ : ℝ → ℝ := fun t ↦ t - smoothRamp δ (t - c)
    ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ (∀ t, 0 ≤ deriv τ t ∧ deriv τ t ≤ 1) ∧
      (∀ t, τ t ≤ c + δ) ∧ (∀ t, -δ ≤ t → -δ ≤ τ t) := by
  intro τ
  have hτ_smooth : ContDiff ℝ ∞ τ :=
    contDiff_id.sub ((contDiff_smoothRamp δ).comp (contDiff_id.sub contDiff_const))
  have hτ0 : τ 0 = 0 := by
    simp [τ, smoothRamp_eq_zero_of_nonpos hδ (neg_nonpos.mpr hc)]
  have hτ_hasDeriv : ∀ t, HasDerivAt τ (1 - Real.smoothTransition ((t - c) / δ)) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id' t).sub_const c
    have h1 : HasDerivAt (fun s : ℝ ↦ smoothRamp δ (s - c))
        (Real.smoothTransition ((t - c) / δ) * 1) t := by
      simpa only [Function.comp_def] using (hasDerivAt_smoothRamp δ (t - c)).comp t hsub
    simpa only [τ, mul_one] using (hasDerivAt_id' t).fun_sub h1
  have hτ_deriv : ∀ t, 0 ≤ deriv τ t ∧ deriv τ t ≤ 1 := fun t ↦ by
    rw [(hτ_hasDeriv t).deriv]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
  have hτ_le : ∀ t, τ t ≤ c + δ := fun t ↦ by
    have h1 := max_sub_le_smoothRamp hδ (t - c)
    have h2 : t - c ≤ max (t - c) 0 := le_max_left _ _
    dsimp [τ]; linarith
  have hτ_ge : ∀ t, -δ ≤ t → -δ ≤ τ t := fun t ht ↦ by
    by_cases htc : t ≤ c
    · have h0 := smoothRamp_eq_zero_of_nonpos hδ (sub_nonpos.mpr htc)
      dsimp [τ]; linarith
    · push Not at htc
      have hle : smoothRamp δ (t - c) ≤ t - c := by
        simpa [max_eq_left (sub_nonneg.mpr htc.le)] using smoothRamp_le_max hδ (t - c)
      dsimp [τ]; linarith
  exact ⟨hτ_smooth, hτ0, hτ_deriv, hτ_le, hτ_ge⟩

private lemma upperCap_potential_le {lam c δ fx : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hfx : fx ≤ lam * c) (t : ℝ) :
    (lam / 2) * (t - smoothRamp δ (t - c)) ^ 2 - fx * (t - smoothRamp δ (t - c)) ≤
      (lam / 2) * t ^ 2 - fx * t := by
  set r := smoothRamp δ (t - c)
  have hr0 : 0 ≤ r := smoothRamp_nonneg hδ (t - c)
  by_cases ht : t ≤ c
  · simp [r, smoothRamp_eq_zero_of_nonpos hδ (sub_nonpos.mpr ht)]
  · push Not at ht
    have hrle : r ≤ t - c := by
      simpa [max_eq_left (sub_nonneg.mpr ht.le)] using smoothRamp_le_max hδ (t - c)
    have hmul : fx ≤ lam * (t - r / 2) :=
      hfx.trans (mul_le_mul_of_nonneg_left (by linarith) hlam.le)
    have hdiff : (lam / 2) * (t - r) ^ 2 - fx * (t - r) - ((lam / 2) * t ^ 2 - fx * t) =
        -r * (lam * (t - r / 2) - fx) := by ring
    nlinarith

/-- If `0 ≤ c` and `f ≤ λ c` a.e. on `Ω`, then for every `δ > 0` the resolvent
`dirichletResolventH10 I Ω hlam f` admits a strongly convergent sequence
`v_k ∈ DomainSmoothCompact I Ω` with `v_k ≤ c + δ` everywhere. -/
theorem exists_seq_domainSmoothCompact_tendsto_dirichletResolventH10_le (Ω : Opens M) {lam : ℝ}
    (hlam : 0 < lam) {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), f x ≤ lam * c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℕ → DomainSmoothCompact I Ω,
      Tendsto (fun k ↦ DomainH10.ofSmoothCompact (v k)) atTop
        (𝓝 (dirichletResolventH10 I Ω hlam f)) ∧
      ∀ k x, v k x ≤ c + δ := by
  obtain ⟨u, hu⟩ := exists_seq_domainSmoothCompact_tendsto I (dirichletResolventH10 I Ω hlam f)
  let τ : ℝ → ℝ := fun t ↦ t - smoothRamp δ (t - c)
  obtain ⟨hτ_smooth, hτ0, hτ_deriv, hτ_le, -⟩ := upperCap_props hc hδ
  have hpot : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), ∀ t : ℝ,
      (lam / 2) * (τ t) ^ 2 - f x * τ t ≤ (lam / 2) * t ^ 2 - f x * t := by
    filter_upwards [hf] with x hx t
    exact upperCap_potential_le hlam hδ hx t
  refine ⟨fun k ↦ compDomainSmoothCompact I τ hτ_smooth hτ0 (u k),
    tendsto_comp_dirichletResolventH10 I Ω hlam f hu τ hτ_smooth hτ0 hτ_deriv hpot,
    fun k x ↦ ?_⟩
  rw [compDomainSmoothCompact_apply]
  exact hτ_le (u k x)

/-- If `0 ≤ c` and `0 ≤ f ≤ λ c` a.e. on `Ω`, then for every `δ > 0` the resolvent
`dirichletResolventH10 I Ω hlam f` admits a strongly convergent sequence
`v_k ∈ DomainSmoothCompact I Ω` with `-δ ≤ v_k ≤ c + δ` everywhere. -/
theorem exists_seq_domainSmoothCompact_tendsto_dirichletResolventH10_bounds (Ω : Opens M) {lam : ℝ}
    (hlam : 0 < lam) {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    {c : ℝ} (hc : 0 ≤ c)
    (hf0 : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] (f : M → ℝ))
    (hfc : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), f x ≤ lam * c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℕ → DomainSmoothCompact I Ω,
      Tendsto (fun k ↦ DomainH10.ofSmoothCompact (v k)) atTop
        (𝓝 (dirichletResolventH10 I Ω hlam f)) ∧
      ∀ k x, -δ ≤ v k x ∧ v k x ≤ c + δ := by
  obtain ⟨u, hu, hu_ge⟩ :=
    exists_seq_domainSmoothCompact_tendsto_dirichletResolventH10_ge I Ω hlam hf0 hδ
  let τ : ℝ → ℝ := fun t ↦ t - smoothRamp δ (t - c)
  obtain ⟨hτ_smooth, hτ0, hτ_deriv, hτ_le, hτ_ge⟩ := upperCap_props hc hδ
  have hpot : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), ∀ t : ℝ,
      (lam / 2) * (τ t) ^ 2 - f x * τ t ≤ (lam / 2) * t ^ 2 - f x * t := by
    filter_upwards [hfc] with x hx t
    exact upperCap_potential_le hlam hδ hx t
  refine ⟨fun k ↦ compDomainSmoothCompact I τ hτ_smooth hτ0 (u k),
    tendsto_comp_dirichletResolventH10 I Ω hlam f hu τ hτ_smooth hτ0 hτ_deriv hpot,
    fun k x ↦ ?_⟩
  rw [compDomainSmoothCompact_apply]
  exact ⟨hτ_ge (u k x) (hu_ge k x), hτ_le (u k x)⟩

/-- Sub-Markovianity of the `L²(Ω)` Dirichlet resolvent: if `c ≥ 0` and `f ≤ λ c` a.e., then
`R_λ f ≤ c` a.e. -/
theorem dirichletResolventL2_le_const (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), f x ≤ lam * c) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      dirichletResolventL2 I Ω hlam f x ≤ c := by
  have hle_add : ∀ n : ℕ, ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      dirichletResolventL2 I Ω hlam f x ≤ c + (1 : ℝ) / (n + 1) := fun n ↦ by
    obtain ⟨v, hv, hvb⟩ := exists_seq_domainSmoothCompact_tendsto_dirichletResolventH10_le I Ω hlam
      hc hf (δ := (1 : ℝ) / (n + 1)) (by positivity)
    obtain ⟨ns, -, hns⟩ := exists_subseq_ae_tendsto_of_tendsto_domainH10 I hv
    rw [dirichletResolventL2_apply]
    filter_upwards [hns] with x hx
    exact le_of_tendsto' hx fun i ↦ hvb (ns i) x
  filter_upwards [ae_all_iff.mpr hle_add] with x hx
  have hlim : Tendsto (fun n : ℕ ↦ c + (1 : ℝ) / (n + 1)) atTop (𝓝 c) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := c)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ge_of_tendsto' hlim hx

/-- For every precompact open set `Ω` and `λ > 0`, `0 ≤ λ R_λ^Ω 1 ≤ 1` almost everywhere on `Ω`. -/
theorem mul_dirichletResolventL2_one_le_one (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M)))
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      0 ≤ lam * dirichletResolventL2 I Ω hlam (oneLpOpens I Ω hΩ) x ∧
        lam * dirichletResolventL2 I Ω hlam (oneLpOpens I Ω hΩ) x ≤ 1 := by
  have h0 := dirichletResolventL2_nonneg I Ω hlam (oneLpOpens_nonneg I Ω hΩ)
  have h1 : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      oneLpOpens I Ω hΩ x ≤ lam * (1 / lam) := by
    filter_upwards [oneLpOpens_ae_eq I Ω hΩ] with x hx
    rw [hx, mul_one_div_cancel hlam.ne']
  have hle := dirichletResolventL2_le_const I Ω hlam (c := 1 / lam) (by positivity) h1
  filter_upwards [h0, hle] with x hx0 hx1
  refine ⟨mul_nonneg hlam.le hx0, ?_⟩
  calc lam * dirichletResolventL2 I Ω hlam (oneLpOpens I Ω hΩ) x
      ≤ lam * (1 / lam) := mul_le_mul_of_nonneg_left hx1 hlam.le
    _ = 1 := mul_one_div_cancel hlam.ne'

/-! ### Section 4: Order Monotonicity -/

/-- Order monotonicity of the `L²(Ω)` Dirichlet resolvent: `f ≤ g` a.e. implies `R_λ f ≤ R_λ g`
a.e. -/
theorem dirichletResolventL2_mono (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam)
    {f g : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hfg : (f : M → ℝ) ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] (g : M → ℝ)) :
    (dirichletResolventL2 I Ω hlam f : M → ℝ) ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      (dirichletResolventL2 I Ω hlam g : M → ℝ) := by
  have hdiff : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] ((g - f : Lp ℝ 2 _) : M → ℝ) := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hle hsub
    rw [hsub, Pi.sub_apply]; exact sub_nonneg.mpr hle
  have hres := dirichletResolventL2_nonneg I Ω hlam hdiff
  rw [map_sub] at hres
  filter_upwards [hres, Lp.coeFn_sub (dirichletResolventL2 I Ω hlam g)
    (dirichletResolventL2 I Ω hlam f)] with x h0 hsub
  rw [hsub, Pi.sub_apply] at h0
  exact sub_nonneg.mp h0

/-! ### Section 5: Domain Monotonicity -/

/-- Bilinear continuity bound `|B_λ(u, v)| ≤ (1 + |λ - 1|) ‖u‖ ‖v‖` for `dirichletResolventForm`. -/
theorem abs_dirichletResolventForm_le (Ω : Opens M) (lam : ℝ) (u v : DomainH10 I Ω) :
    |dirichletResolventForm I Ω lam u v| ≤ (1 + |lam - 1|) * ‖u‖ * ‖v‖ := by
  have hnorm_le : ∀ w : DomainH10 I Ω, ‖DomainH10.toLp w‖ ≤ ‖w‖ := fun w ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    have hD := DomainH10.dirichletForm_self_nonneg w
    rw [DomainH10.dirichletForm_apply] at hD
    linarith
  have heq : dirichletResolventForm I Ω lam u v =
      ⟪u, v⟫_ℝ + (lam - 1) * ⟪DomainH10.toLp u, DomainH10.toLp v⟫_ℝ := by
    rw [dirichletResolventForm_apply, DomainH10.dirichletForm_apply, DomainH10.massForm_apply]
    ring
  rw [heq]
  have h1 : |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have h2 : |⟪DomainH10.toLp u, DomainH10.toLp v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hnorm_le u) (hnorm_le v) (norm_nonneg _) (norm_nonneg _))
  calc |⟪u, v⟫_ℝ + (lam - 1) * ⟪DomainH10.toLp u, DomainH10.toLp v⟫_ℝ|
      ≤ |⟪u, v⟫_ℝ| + |(lam - 1) * ⟪DomainH10.toLp u, DomainH10.toLp v⟫_ℝ| := abs_add_le _ _
    _ = |⟪u, v⟫_ℝ| + |lam - 1| * |⟪DomainH10.toLp u, DomainH10.toLp v⟫_ℝ| := by rw [abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + |lam - 1| * (‖u‖ * ‖v‖) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (1 + |lam - 1|) * ‖u‖ * ‖v‖ := by ring

/-- Domain monotonicity of the Dirichlet resolvent: for `Ω₁ ≤ Ω₂` and `f ≥ 0` a.e. on `Ω₁`,
the zero-extension of `R_λ^{Ω₁} f` is a.e. bounded above by `R_λ^{Ω₂} (extendZero f)` on `Ω₂`. -/
theorem dirichletResolventL2_mono_opens {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))}
    (hf : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω₁ : Set M)] (f : M → ℝ)) :
    (extendZeroLpOpens I h (dirichletResolventL2 I Ω₁ hlam f) : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)]
      (dirichletResolventL2 I Ω₂ hlam (extendZeroLpOpens I h f) : M → ℝ) := by
  let μ := riemannianVolume I M
  let μ₂ := μ.restrict (Ω₂ : Set M)
  let f₂ := extendZeroLpOpens I h f
  let w₁ := dirichletResolventH10 I Ω₁ hlam f
  let w₁' := DomainH10.inclusion h w₁
  let w₂ := dirichletResolventH10 I Ω₂ hlam f₂
  have hf₂ : 0 ≤ᵐ[μ₂] (f₂ : M → ℝ) := extendZeroLpOpens_nonneg I h hf
  have hstep : ∀ (δ ε : ℝ), 0 < δ → 0 < ε →
      ∀ᵐ x ∂μ₂, DomainH10.toLpRestrict I Ω₂ w₁' x - DomainH10.toLpRestrict I Ω₂ w₂ x - 2 * δ ≤ ε :=
    fun δ ε hδ hε ↦ by
      obtain ⟨u, hu⟩ := exists_seq_domainSmoothCompact_tendsto I w₁
      obtain ⟨v, hv, hv_ge⟩ :=
        exists_seq_domainSmoothCompact_tendsto_dirichletResolventH10_ge I Ω₂ hlam hf₂ hδ
      let u' : ℕ → DomainSmoothCompact I Ω₂ := fun k ↦ DomainSmoothCompact.inclusion h (u k)
      have hu' : Tendsto (fun k ↦ DomainH10.ofSmoothCompact (u' k)) atTop (𝓝 w₁') :=
        ((DomainH10.inclusion h).continuous.continuousAt.tendsto.comp hu).congr
          fun k ↦ DomainH10.inclusion_ofSmoothCompact h (u k)
      let g : ℕ → M → ℝ := fun k x ↦ u k x - v k x - 2 * δ
      have hg_smooth : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (g k) := fun k ↦
        ((u k).contMDiff.sub (v k).contMDiff).sub contMDiff_const
      have htsupp_z : ∀ k, tsupport (fun x ↦ smoothRamp ε (g k x)) ⊆ tsupport (u k : M → ℝ) :=
        fun k ↦ closure_minimal (fun x hx ↦ by
          by_contra hxu
          have hu0 : u k x = 0 := image_eq_zero_of_notMem_tsupport hxu
          exact hx (smoothRamp_eq_zero_of_nonpos hε (by have := hv_ge k x; dsimp [g]; linarith)))
          (isClosed_tsupport _)
      let z : ℕ → DomainSmoothCompact I Ω₁ := fun k ↦
        DomainSmoothCompact.mk
          ⟨fun x ↦ smoothRamp ε (g k x), (contDiff_smoothRamp ε).contMDiff.comp (hg_smooth k)⟩
          ((u k).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (htsupp_z k))
          ((htsupp_z k).trans (u k).tsupport_subset)
      let z' : ℕ → DomainSmoothCompact I Ω₂ := fun k ↦ DomainSmoothCompact.inclusion h (z k)
      have hz'_apply : ∀ k x, z' k x = smoothRamp ε (g k x) := fun k x ↦ by
        rw [show z' k x = z k x from DomainSmoothCompact.inclusion_apply h (z k) x]
        exact congrFun (DomainSmoothCompact.coe_mk _ _ _) x
      have huv_apply : ∀ k x, (u' k - v k) x = u k x - v k x := fun k x ↦ by
        simp only [u', DomainSmoothCompact.coe_sub, Pi.sub_apply,
          DomainSmoothCompact.inclusion_apply]
      have hweak_zero : ∀ k, dirichletResolventForm I Ω₂ lam (w₁' - w₂)
          (DomainH10.ofSmoothCompact (z' k)) = 0 := fun k ↦ by
        rw [map_sub, sub_apply, sub_eq_zero]
        have hinc : DomainH10.ofSmoothCompact (z' k) =
            DomainH10.inclusion h (DomainH10.ofSmoothCompact (z k)) :=
          (DomainH10.inclusion_ofSmoothCompact h (z k)).symm
        have h1 : dirichletResolventForm I Ω₂ lam w₁' (DomainH10.ofSmoothCompact (z' k)) =
            ⟪f, DomainH10.toLpRestrict I Ω₁ (DomainH10.ofSmoothCompact (z k))⟫_ℝ := by
          rw [hinc, dirichletResolventForm_apply, DomainH10.dirichletForm_inclusion,
            DomainH10.massForm_inclusion]
          exact dirichletForm_add_mul_massForm_dirichletResolventH10 I Ω₁ hlam f _
        have h2 : dirichletResolventForm I Ω₂ lam w₂ (DomainH10.ofSmoothCompact (z' k)) =
            ⟪f₂, DomainH10.toLpRestrict I Ω₂ (DomainH10.ofSmoothCompact (z' k))⟫_ℝ := by
          rw [dirichletResolventForm_apply]
          exact dirichletForm_add_mul_massForm_dirichletResolventH10 I Ω₂ hlam f₂ _
        rw [h1, h2, hinc, ← extendZeroLpOpens_toLpRestrict I h, inner_extendZeroLpOpens]
      have hgrad_z : ∀ k x, mgradient I (z' k : M → ℝ) x =
          Real.smoothTransition (g k x / ε) • mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) :
            M → ℝ) x := fun k x ↦ by
        have hmd : MDifferentiable I 𝓘(ℝ) ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) :=
          ((u' k - v k).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
        have hg_md : MDifferentiable I 𝓘(ℝ) (g k) :=
          ((hg_smooth k).of_le (by simp)).mdifferentiable one_ne_zero
        have hmg : mgradient I (g k) x =
            mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x := by
          have hadd : g k = ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) +
              fun _ ↦ -(2 * δ) := by
            ext y; rw [Pi.add_apply, huv_apply]; dsimp [g]; ring
          rw [hadd, mgradient_add hmd mdifferentiable_const, mgradient_const]; simp
        rw [show (z' k : M → ℝ) = smoothRamp ε ∘ g k from funext (hz'_apply k),
          mgradient_comp_hasDerivAt (hasDerivAt_smoothRamp ε (g k x)) (hg_md x), hmg]
      have hnorm_z : ∀ k, ‖DomainH10.ofSmoothCompact (z' k)‖ ≤
          ‖DomainH10.ofSmoothCompact (u' k - v k)‖ := fun k ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), DomainH10.norm_ofSmoothCompact_sq,
          DomainH10.norm_ofSmoothCompact_sq]
        refine add_le_add (integral_mono (integrable_mul_smoothCompact I (z' k) (z' k))
          (integrable_mul_smoothCompact I (u' k - v k) (u' k - v k)) fun x ↦ ?_)
          (integral_mono (integrable_inner_grad_smoothCompact I (z' k) (z' k))
            (integrable_inner_grad_smoothCompact I (u' k - v k) (u' k - v k)) fun x ↦ ?_)
        · rw [hz'_apply]
          have hle2 : max (g k x) 0 ≤ |(u' k - v k) x| :=
            max_le ((show g k x ≤ (u' k - v k) x by rw [huv_apply]; dsimp [g]; linarith).trans
              (le_abs_self _)) (abs_nonneg _)
          simpa [abs_mul_abs_self] using mul_self_le_mul_self (smoothRamp_nonneg hε (g k x))
            ((smoothRamp_le_max hε (g k x)).trans hle2)
        · rw [hgrad_z k x, inner_smul_left, inner_smul_right, conj_trivial]
          have hs0 := Real.smoothTransition.nonneg (g k x / ε)
          have hs1 := Real.smoothTransition.le_one (g k x / ε)
          have hsq : Real.smoothTransition (g k x / ε) * Real.smoothTransition (g k x / ε) ≤ 1 := by
            nlinarith
          calc Real.smoothTransition (g k x / ε) * (Real.smoothTransition (g k x / ε) *
                  ⟪mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x,
                    mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x⟫_ℝ)
              = (Real.smoothTransition (g k x / ε) * Real.smoothTransition (g k x / ε)) *
                  ⟪mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x,
                    mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x⟫_ℝ := by ring
            _ ≤ 1 * ⟪mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x,
                    mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x⟫_ℝ :=
                mul_le_mul_of_nonneg_right hsq real_inner_self_nonneg
            _ = ⟪mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x,
                  mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x⟫_ℝ := one_mul _
      have hsq_le : ∀ k, lam * ∫ x, z' k x ^ 2 ∂μ ≤
          dirichletResolventForm I Ω₂ lam
            ((DomainH10.ofSmoothCompact (u' k) - w₁') - (DomainH10.ofSmoothCompact (v k) - w₂))
            (DomainH10.ofSmoothCompact (z' k)) := fun k ↦ by
        have hB : dirichletResolventForm I Ω₂ lam
            ((DomainH10.ofSmoothCompact (u' k) - w₁') - (DomainH10.ofSmoothCompact (v k) - w₂))
            (DomainH10.ofSmoothCompact (z' k)) =
            dirichletResolventForm I Ω₂ lam (DomainH10.ofSmoothCompact (u' k - v k))
              (DomainH10.ofSmoothCompact (z' k)) := by
          rw [show (DomainH10.ofSmoothCompact (u' k) - w₁') -
              (DomainH10.ofSmoothCompact (v k) - w₂) =
              DomainH10.ofSmoothCompact (u' k - v k) - (w₁' - w₂) by rw [map_sub]; abel,
            map_sub, sub_apply, hweak_zero k, sub_zero]
        rw [hB, dirichletResolventForm_apply, DomainH10.dirichletForm_ofSmoothCompact,
          DomainH10.massForm_ofSmoothCompact]
        have hD_nn : 0 ≤ ∫ x, ⟪mgradient I ((u' k - v k : DomainSmoothCompact I Ω₂) : M → ℝ) x,
            mgradient I (z' k : M → ℝ) x⟫_ℝ ∂μ := integral_nonneg fun x ↦ by
          rw [hgrad_z k x, inner_smul_right]
          exact mul_nonneg (Real.smoothTransition.nonneg _) real_inner_self_nonneg
        have hM_le : ∫ x, z' k x ^ 2 ∂μ ≤ ∫ x, (u' k - v k) x * z' k x ∂μ := by
          refine integral_mono (integrable_sq_smoothCompact I (z' k))
            (integrable_mul_smoothCompact I (u' k - v k) (z' k)) fun x ↦ ?_
          rw [hz'_apply]
          have h1 := smoothRamp_sq_le_mul_add hε (show 0 ≤ 2 * δ by linarith) (g k x)
          rwa [show g k x + 2 * δ = (u' k - v k) x by rw [huv_apply]; dsimp [g]; ring] at h1
        linarith [mul_le_mul_of_nonneg_left hM_le hlam.le]
      have hdiff_lim : Tendsto (fun k ↦
          (DomainH10.ofSmoothCompact (u' k) - w₁') - (DomainH10.ofSmoothCompact (v k) - w₂))
          atTop (𝓝 0) := by
        simpa only [w₂, sub_self] using
          (hu'.sub (tendsto_const_nhds (x := w₁'))).sub (hv.sub (tendsto_const_nhds (x := w₂)))
      have hlim_uv : Tendsto (fun k ↦ DomainH10.ofSmoothCompact (u' k - v k))
          atTop (𝓝 (w₁' - w₂)) := by simpa only [map_sub] using hu'.sub hv
      obtain ⟨C₀, hC₀⟩ := (isBounded_range_of_tendsto _ hlim_uv).subset_closedBall 0
      let C := max C₀ 0
      have hC0 : 0 ≤ C := le_max_right _ _
      have hC : ∀ k, ‖DomainH10.ofSmoothCompact (u' k - v k)‖ ≤ C := fun k ↦
        (show ‖DomainH10.ofSmoothCompact (u' k - v k)‖ ≤ C₀ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hC₀ (mem_range_self k)).trans
          (le_max_left _ _)
      have hInt_zero : Tendsto (fun k ↦ ∫ x, z' k x ^ 2 ∂μ₂) atTop (𝓝 0) := by
        simp_rw [show ∀ k, ∫ x, z' k x ^ 2 ∂μ₂ = ∫ x, z' k x ^ 2 ∂μ from fun k ↦
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            simp [(z' k).eq_zero_of_notMem hx]]
        refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (by simpa using (hdiff_lim.norm.const_mul ((1 + |lam - 1|) * C / lam)))
        have h1 := hsq_le k
        have h2 : dirichletResolventForm I Ω₂ lam
              ((DomainH10.ofSmoothCompact (u' k) - w₁') - (DomainH10.ofSmoothCompact (v k) - w₂))
              (DomainH10.ofSmoothCompact (z' k)) ≤
            (1 + |lam - 1|) *
              ‖(DomainH10.ofSmoothCompact (u' k) - w₁') - (DomainH10.ofSmoothCompact (v k) - w₂)‖ *
              C :=
          ((le_abs_self _).trans (abs_dirichletResolventForm_le I Ω₂ lam _ _)).trans
            (mul_le_mul_of_nonneg_left ((hnorm_z k).trans (hC k)) (by positivity))
        rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
        linarith
      obtain ⟨ns, hns_mono, hns_ae⟩ := exists_subseq_ae_tendsto_of_tendsto_domainH10 I hlim_uv
      have hcoe_w : ∀ᵐ x ∂μ₂, DomainH10.toLpRestrict I Ω₂ (w₁' - w₂) x =
          DomainH10.toLpRestrict I Ω₂ w₁' x - DomainH10.toLpRestrict I Ω₂ w₂ x := by
        rw [map_sub]
        exact Lp.coeFn_sub (DomainH10.toLpRestrict I Ω₂ w₁') (DomainH10.toLpRestrict I Ω₂ w₂)
      have hz_lim : ∀ᵐ x ∂μ₂, Tendsto (fun i ↦ (z' (ns i) : M → ℝ) x) atTop
          (𝓝 (smoothRamp ε (DomainH10.toLpRestrict I Ω₂ w₁' x -
            DomainH10.toLpRestrict I Ω₂ w₂ x - 2 * δ))) := by
        filter_upwards [hns_ae, hcoe_w] with x hx hw
        rw [hw] at hx
        have hx' : Tendsto (fun i ↦ g (ns i) x) atTop
            (𝓝 (DomainH10.toLpRestrict I Ω₂ w₁' x - DomainH10.toLpRestrict I Ω₂ w₂ x - 2 * δ)) :=
          ((hx.congr fun i ↦ huv_apply (ns i) x).sub tendsto_const_nhds)
        exact ((contDiff_smoothRamp ε).continuous.continuousAt.tendsto.comp hx').congr
          fun i ↦ (hz'_apply (ns i) x).symm
      have hz_zero := ae_eq_zero_of_tendsto_integral_sq_zero
        (fun i ↦ (z' (ns i)).continuous.measurable.aemeasurable) hz_lim
        (fun i ↦ (integrable_sq_smoothCompact I (z' (ns i))).integrableOn)
        (hInt_zero.comp hns_mono.tendsto_atTop)
      filter_upwards [hz_zero] with x hx
      have h1 := max_sub_le_smoothRamp hε
        (DomainH10.toLpRestrict I Ω₂ w₁' x - DomainH10.toLpRestrict I Ω₂ w₂ x - 2 * δ)
      have h2 := le_max_left
        (DomainH10.toLpRestrict I Ω₂ w₁' x - DomainH10.toLpRestrict I Ω₂ w₂ x - 2 * δ) 0
      linarith
  have hall : ∀ᵐ x ∂μ₂, ∀ m n : ℕ,
      DomainH10.toLpRestrict I Ω₂ w₁' x - DomainH10.toLpRestrict I Ω₂ w₂ x -
        2 * ((1 : ℝ) / (m + 1)) ≤ (1 : ℝ) / (n + 1) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      hstep ((1 : ℝ) / (m + 1)) ((1 : ℝ) / (n + 1)) (by positivity) (by positivity)
  have heq_w1 : extendZeroLpOpens I h (dirichletResolventL2 I Ω₁ hlam f) =
      DomainH10.toLpRestrict I Ω₂ w₁' := by
    rw [dirichletResolventL2_apply, extendZeroLpOpens_toLpRestrict]
  rw [heq_w1, dirichletResolventL2_apply]
  filter_upwards [hall] with x hx
  have hle_m : ∀ m : ℕ, DomainH10.toLpRestrict I Ω₂ w₁' x - DomainH10.toLpRestrict I Ω₂ w₂ x ≤
      2 * ((1 : ℝ) / (m + 1)) := fun m ↦ by
    have h0 := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (hx m)
    linarith
  have hlim : Tendsto (fun m : ℕ ↦ 2 * ((1 : ℝ) / (m + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  linarith [ge_of_tendsto' hlim hle_m]

/-- Combined domain and order monotonicity of the Dirichlet resolvent. -/
theorem dirichletResolventL2_mono_opens_le {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) {lam : ℝ}
    (hlam : 0 < lam) {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))}
    {g : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₂ : Set M))}
    (hf : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω₁ : Set M)] (f : M → ℝ))
    (hfg : (extendZeroLpOpens I h f : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)] (g : M → ℝ)) :
    (extendZeroLpOpens I h (dirichletResolventL2 I Ω₁ hlam f) : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)]
      (dirichletResolventL2 I Ω₂ hlam g : M → ℝ) :=
  (dirichletResolventL2_mono_opens I h hlam hf).trans (dirichletResolventL2_mono I Ω₂ hlam hfg)

/-- Domain monotonicity for the Dirichlet resolvent applied to `1` on precompact opens. -/
theorem dirichletResolventL2_one_mono_opens {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (hΩ₁ : IsCompact (closure (Ω₁ : Set M))) (hΩ₂ : IsCompact (closure (Ω₂ : Set M)))
    {lam : ℝ} (hlam : 0 < lam) :
    (extendZeroLpOpens I h (dirichletResolventL2 I Ω₁ hlam (oneLpOpens I Ω₁ hΩ₁)) : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)]
      (dirichletResolventL2 I Ω₂ hlam (oneLpOpens I Ω₂ hΩ₂) : M → ℝ) :=
  dirichletResolventL2_mono_opens_le I h hlam (oneLpOpens_nonneg I Ω₁ hΩ₁)
    (extendZeroLpOpens_oneLpOpens_le I h hΩ₁ hΩ₂)

end VariationalOrder

end PaperLib.RiemannianGeometry

