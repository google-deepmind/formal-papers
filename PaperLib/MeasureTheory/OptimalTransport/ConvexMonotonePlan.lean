module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.LeftRightLim
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Dirac

/-!
# Co-Monotone Optimal Transport Plans for Convex Costs on the Real Line

This module formalizes one-dimensional optimal transport for convex radial costs `h(|x - y|)`
following F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser, 2015,
Chapter 2, Theorem 2.9 and Proposition 2.17, under standard Lean axioms:

1. **Optimality of the co-monotone coupling** (`MeasureTheory.Measure.quantileCoupling`): for
   probability measures `μ, ν` on `ℝ` and any convex function `h : [0, ∞) → [0, ∞)` with
   `h(0) = 0`, representing `h(t)` as an integral of hinge functions `max(t - r, 0)` against
   the Stieltjes measure of the right derivative of `h` and applying Tonelli's theorem together
   with the Fréchet–Hoeffding quadrant bound
   (`TauCeti.lintegral_ofReal_sub_sub_quantileCoupling_le`) shows that `μ.quantileCoupling ν`
   minimizes `∫⁻ z, ENNReal.ofReal (h |z.1 - z.2|) ∂π` over all couplings `π`, attaining
   `∫⁻ t in Set.Ioo 0 1, ENNReal.ofReal (h |μ.quantile t - ν.quantile t|)`.
2. **Uniqueness under strict convexity**: when `h` is strictly convex on `[0, ∞)` and the
   optimal transport cost is finite, crossing pairs `(x₁, y₁)` with `x₁ ≤ a < y₁` and
   `(x₂, y₂)` with `y₂ ≤ b < x₂` strictly decrease cost under target swapping
   `h(|x₁ - y₂|) + h(|x₂ - y₁|) < h(|x₁ - y₁|) + h(|x₂ - y₂|)`, forcing every optimal coupling
   to agree with `μ.quantileCoupling ν` on all quadrants `Set.Iic a ×ˢ Set.Ioi b` and hence
   globally.
3. **$L^1$ cumulative distribution representation of $W_1$**: building on
   `TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub`, whenever
   `TauCeti.wassersteinEDist 1 μ ν ≠ ⊤`, `|cdf μ - cdf ν|` is Lebesgue integrable and
   `TauCeti.wassersteinEDist 1 μ ν` equals
   `ENNReal.ofReal (∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|)`.
4. **Measurable Markov coupling kernels**: for Markov kernels
   `κ₁, κ₂ : ProbabilityTheory.Kernel Ω ℝ`,
   `MeasureTheory.Measure.quantileCouplingKernel κ₁ κ₂` defines a Markov kernel on `ℝ × ℝ` whose
   value at every `ω : Ω` is the optimal co-monotone plan `(κ₁ ω).quantileCoupling (κ₂ ω)`.
5. **Base-case and sharpness witnesses**: Dirac-Dirac specialization and explicit non-uniqueness
   for the non-strictly-convex cost `h(t) = t` on separated two-point laws.

## Main declarations

- `MeasureTheory.Measure.isOptimalCoupling_quantileCoupling_of_convex`
- `MeasureTheory.Measure.transportCost_convex_abs_eq_lintegral_quantile`
- `MeasureTheory.Measure.eq_quantileCoupling_of_isOptimalCoupling_of_strictConvex`
- `MeasureTheory.Measure.integrable_abs_cdf_sub_of_wassersteinEDist_one_ne_top`
- `MeasureTheory.Measure.wassersteinEDist_one_eq_ofReal_integral_abs_cdf`
- `MeasureTheory.Measure.quantileCouplingKernel`,
  `MeasureTheory.Measure.quantileCouplingKernel_def`,
  `MeasureTheory.Measure.quantileCouplingKernel_apply`,
  `MeasureTheory.Measure.isMarkovKernel_quantileCouplingKernel`,
  `MeasureTheory.Measure.isOptimalCoupling_quantileCouplingKernel`
- `MeasureTheory.Measure.quantileCoupling_dirac_dirac`,
  `MeasureTheory.Measure.isOptimalCoupling_dirac_dirac_of_convex`,
  `MeasureTheory.Measure.exists_isOptimalCoupling_abs_ne_quantileCoupling`

## References

* Gennaro Auricchio, *On the Pythagorean Structure of the Optimal Transport for Separable Cost
  Functions*, arXiv:2105.07278 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### 1. Hinge-Mixture Representation of Nonnegative Convex Functions on `[0, ∞)` -/

section ConvexHingeRepresentation

private theorem continuousWithinAt_Ici_zero_of_convexOn {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    ContinuousWithinAt h (Set.Ici (0 : ℝ)) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := zero_le_one
  set M : ℝ := max (h 1) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  intro s hs hdist
  have hs0 : 0 ≤ s := hs
  rw [Real.dist_eq, hh0, sub_zero, abs_of_nonneg (hh_nonneg s hs0)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0] at hdist
  have hs1 : s ≤ 1 := (lt_of_lt_of_le hdist (min_le_left _ _)).le
  have hsε : s < ε / (2 * M) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hcomb : (1 - s) • (0 : ℝ) + s • (1 : ℝ) = s := by simp
  have hsec := hh_conv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) h1 (sub_nonneg.mpr hs1) hs0
    (sub_add_cancel 1 s)
  rw [hcomb, hh0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hsec
  calc h s ≤ s * h 1 := hsec
    _ ≤ s * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hs0
    _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hsε hM
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private theorem continuousOn_Ici_of_convexOn {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    ContinuousOn h (Set.Ici (0 : ℝ)) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · exact continuousWithinAt_Ici_zero_of_convexOn hh_conv hh0 hh_nonneg
  · have hx_int : x ∈ interior (Set.Ici (0 : ℝ)) := by
      rw [interior_Ici]
      exact hxpos
    exact (hh_conv.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hx_int)).continuousWithinAt

private theorem continuous_comp_max_zero_of_convexOn {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    Continuous fun r : ℝ ↦ h (max r 0) :=
  (continuousOn_Ici_of_convexOn hh_conv hh0 hh_nonneg).comp_continuous
    (continuous_id.max continuous_const) fun r ↦ le_max_right r 0

private def convexRightDeriv (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then derivWithin h (Set.Ioi s) s else 0

private theorem convexRightDeriv_nonneg {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (s : ℝ) :
    0 ≤ convexRightDeriv h s := by
  dsimp only [convexRightDeriv]
  split_ifs with hs
  · have hs_int : s ∈ interior (Set.Ici (0 : ℝ)) := by
      rw [interior_Ici]
      exact hs
    have hsl : slope h 0 s ≤ derivWithin h (Set.Ioi s) s := by
      have h1 := hh_conv.slope_mono (x := s) hs.le
      have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) \ {s} := ⟨le_rfl, hs.ne⟩
      have hle : ∀ y ∈ Set.Ioi s, slope h s 0 ≤ slope h s y := fun y hy ↦
        h1 h0mem ⟨(hs.trans hy).le, ne_of_gt hy⟩ (le_of_lt (lt_trans (by linarith) hy))
      rw [slope_comm] at hle
      have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hh_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hs_int)
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hle y hy
    refine le_trans ?_ hsl
    rw [slope_def_field, hh0, sub_zero, sub_zero]
    exact div_nonneg (hh_nonneg s hs.le) hs.le
  · exact le_rfl

private theorem monotone_convexRightDeriv {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    Monotone (convexRightDeriv h) := by
  intro s₁ s₂ hle
  by_cases hs₁ : 0 < s₁
  · have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hle
    simp only [convexRightDeriv, hs₁, hs₂, ↓reduceIte]
    have h1 : s₁ ∈ interior (Set.Ici (0 : ℝ)) := by rw [interior_Ici]; exact hs₁
    have h2 : s₂ ∈ interior (Set.Ici (0 : ℝ)) := by rw [interior_Ici]; exact hs₂
    exact hh_conv.monotoneOn_rightDeriv h1 h2 hle
  · simp only [convexRightDeriv, hs₁, ↓reduceIte]
    exact convexRightDeriv_nonneg hh_conv hh0 hh_nonneg s₂

private def convexStieltjesFunction {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) : StieltjesFunction ℝ :=
  (monotone_convexRightDeriv hh_conv hh0 hh_nonneg).stieltjesFunction

private theorem convexStieltjesFunction_eq_zero_of_lt {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) {s : ℝ} (hs : s < 0) :
    convexStieltjesFunction hh_conv hh0 hh_nonneg s = 0 := by
  dsimp only [convexStieltjesFunction]
  rw [Monotone.stieltjesFunction_eq]
  have hmono := monotone_convexRightDeriv hh_conv hh0 hh_nonneg
  have ht1 := hmono.tendsto_rightLim s
  have ht2 : Tendsto (convexRightDeriv h) (𝓝[>] s) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs)] with u (hu : u < 0)
    simp [convexRightDeriv, not_lt.mpr hu.le]
  exact tendsto_nhds_unique ht1 ht2

private theorem convexStieltjes_measure_Icc {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (s : ℝ) :
    (convexStieltjesFunction hh_conv hh0 hh_nonneg).measure (Set.Icc 0 s) =
      ENNReal.ofReal (convexStieltjesFunction hh_conv hh0 hh_nonneg s) := by
  set φ := convexStieltjesFunction hh_conv hh0 hh_nonneg
  rw [φ.measure_Icc 0 s]
  have hleft : Function.leftLim φ 0 = 0 := by
    have ht1 := φ.mono.tendsto_leftLim 0
    have ht2 : Tendsto φ (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
      exact (convexStieltjesFunction_eq_zero_of_lt hh_conv hh0 hh_nonneg hu).symm
    exact tendsto_nhds_unique ht1 ht2
  rw [hleft, sub_zero]

private theorem ofReal_convex_eq_lintegral_hinge {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (h t) =
      ∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (t - r)
        ∂(convexStieltjesFunction hh_conv hh0 hh_nonneg).measure := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [hh0, ENNReal.ofReal_zero]
    symm
    refine setLIntegral_eq_zero measurableSet_Ici fun r (hr : 0 ≤ r) ↦ ?_
    exact ENNReal.ofReal_of_nonpos (by linarith)
  set φ := convexStieltjesFunction hh_conv hh0 hh_nonneg
  set ρ := φ.measure.restrict (Set.Ici (0 : ℝ))
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < t}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have htonelli :
      (∫⁻ r, ∫⁻ s, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s) ∂volume ∂ρ) =
        ∫⁻ s, ∫⁻ r, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s) ∂ρ ∂volume :=
    lintegral_lintegral_swap (measurable_const.indicator hE).aemeasurable
  have hlhs :
      (∫⁻ r, ∫⁻ s, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s) ∂volume ∂ρ) =
        ∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (t - r) ∂φ.measure := by
    refine setLIntegral_congr_fun measurableSet_Ici fun r (hr : 0 ≤ r) ↦ ?_
    have hsec : (fun s : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s)) =
        (Set.Ico r t).indicator 1 := by
      ext s
      by_cases hs : s ∈ Set.Ico r t
      · simp [E, hr, hs.1, hs.2]
      · simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hs
        rcases hs with h1 | h2
        · simp [E, not_le.mpr h1]
        · simp [E, not_lt.mpr h2]
    rw [hsec, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
  have hrhs :
      (∫⁻ s, ∫⁻ r, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s) ∂ρ ∂volume) =
        ∫⁻ s in Set.Ioo (0 : ℝ) t, ENNReal.ofReal (φ s) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s hs0
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs0
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) t
    · rw [Set.indicator_of_mem hs]
      have hsec : (fun r : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s)) =
          (Set.Icc 0 s).indicator 1 := by
        ext r
        by_cases hr : r ∈ Set.Icc 0 s
        · simp [E, hr.1, hr.2, hs.2]
        · simp only [Set.mem_Icc, not_and_or, not_le] at hr
          rcases hr with hr1 | hr2
          · simp [E, not_le.mpr hr1]
          · simp [E, not_le.mpr hr2]
      have hinter : Set.Icc (0 : ℝ) s ∩ Set.Ici (0 : ℝ) = Set.Icc (0 : ℝ) s := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
      rw [hsec, lintegral_indicator_one measurableSet_Icc]
      dsimp only [ρ]
      rw [Measure.restrict_apply measurableSet_Icc, hinter]
      exact convexStieltjes_measure_Icc hh_conv hh0 hh_nonneg s
    · rw [Set.indicator_of_notMem hs]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hs
      rcases hs with hs_le0 | hst
      · have hs_lt0 : s < 0 := lt_of_le_of_ne hs_le0 hs0
        have hsec : ∀ r : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s) = 0 := fun r ↦
          Set.indicator_of_notMem
            (fun hmem ↦ by simp only [E, Set.mem_ofPred_eq] at hmem; linarith) _
        simp_rw [hsec, lintegral_zero]
      · have hsec : ∀ r : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, s) = 0 := fun r ↦
          Set.indicator_of_notMem
            (fun hmem ↦ by simp only [E, Set.mem_ofPred_eq] at hmem; linarith) _
        simp_rw [hsec, lintegral_zero]
  have hae_g : (fun s : ℝ ↦ ENNReal.ofReal (φ s)) =ᵐ[volume.restrict (Set.Ioo 0 t)]
      fun s : ℝ ↦ ENNReal.ofReal (convexRightDeriv h s) := by
    have hmono := monotone_convexRightDeriv hh_conv hh0 hh_nonneg
    refine ae_restrict_of_ae ?_
    filter_upwards [hmono.countable_not_continuousAt.ae_notMem volume] with s hs
    have hcont : ContinuousAt (convexRightDeriv h) s := by
      by_contra hnc
      exact hs hnc
    dsimp only [φ, convexStieltjesFunction]
    rw [Monotone.stieltjesFunction_eq, hcont.continuousWithinAt.rightLim_eq]
  have hint_g : IntervalIntegrable (convexRightDeriv h) volume 0 t :=
    (monotone_convexRightDeriv hh_conv hh0 hh_nonneg).intervalIntegrable
  have hftc : (∫ s in (0 : ℝ)..t, convexRightDeriv h s) = h t := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htpos.le
      ((continuousOn_Ici_of_convexOn hh_conv hh0 hh_nonneg).mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ ?_) hint_g
    · rw [hh0, sub_zero] at h1
      exact h1
    · have hs_int : s ∈ interior (Set.Ici (0 : ℝ)) := by rw [interior_Ici]; exact hs.1
      simpa only [convexRightDeriv, hs.1, ↓reduceIte] using
        hh_conv.hasDerivWithinAt_rightDeriv_of_mem_interior hs_int
  rw [← hlhs, htonelli, hrhs, lintegral_congr_ae hae_g,
    setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint_g.1
      (ae_of_all _ fun s ↦ convexRightDeriv_nonneg hh_conv hh0 hh_nonneg s),
    ← intervalIntegral.integral_of_le htpos.le, hftc]

end ConvexHingeRepresentation

/-! ### 2. Optimality and Quantile Cost Formula for Convex Costs `h(|x - y|)` -/

section ConvexOptimality

private theorem lintegral_hinge_abs_quantileCoupling_le
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π μ ν) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ z, ENNReal.ofReal (|z.1 - z.2| - r) ∂(μ.quantileCoupling ν) ≤
      ∫⁻ z, ENNReal.ofReal (|z.1 - z.2| - r) ∂π := by
  have : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  have hsplit : ∀ m : Measure (ℝ × ℝ),
      ∫⁻ z, ENNReal.ofReal (|z.1 - z.2| - r) ∂m =
        ∫⁻ z, ENNReal.ofReal (z.2 - z.1 - r) ∂m +
          ∫⁻ z, ENNReal.ofReal (z.1 - z.2 - r) ∂m := fun m ↦ by
    rw [← lintegral_add_left (by fun_prop)]
    exact lintegral_congr fun z ↦
      (TauCeti.ofReal_sub_sub_add_ofReal_sub_sub hr z.1 z.2).symm
  have hswap := TauCeti.lintegral_ofReal_sub_sub_quantileCoupling_le hπ.swap r
  have hf : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.2 - z.1 - r) := by fun_prop
  rw [← Measure.map_swap_quantileCoupling, lintegral_map hf measurable_swap,
    lintegral_map hf measurable_swap] at hswap
  simp only [Prod.fst_swap, Prod.snd_swap] at hswap
  rw [hsplit, hsplit]
  exact add_le_add (TauCeti.lintegral_ofReal_sub_sub_quantileCoupling_le hπ r) hswap

/-- **Optimality of the co-monotone coupling for convex radial costs** (Santambrogio 2015,
Theorem 2.9(i)): for any two probability laws `μ, ν` on `ℝ` and any convex function
`h : [0, ∞) → [0, ∞)` with `h(0) = 0`, the quantile coupling `μ.quantileCoupling ν` is an
optimal transport plan for the cost `(x, y) ↦ ENNReal.ofReal (h |x - y|)`. -/
theorem isOptimalCoupling_quantileCoupling_of_convex (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h |z.1 - z.2|))
      (μ.quantileCoupling ν) μ ν where
  toIsCoupling := μ.isCoupling_quantileCoupling ν
  lintegral_eq := by
    refine le_antisymm (TauCeti.le_transportCost fun π hπ ↦ ?_)
      (TauCeti.transportCost_le_lintegral (μ.isCoupling_quantileCoupling ν) _)
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    set ρ := (convexStieltjesFunction hh_conv hh0 hh_nonneg).measure.restrict (Set.Ici (0 : ℝ))
    have hmeas_hinge :
        Measurable fun p : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (|p.1.1 - p.1.2| - p.2) := by
      fun_prop
    have hexpr : ∀ m : Measure (ℝ × ℝ), [SFinite m] →
        ∫⁻ z, ENNReal.ofReal (h |z.1 - z.2|) ∂m =
          ∫⁻ r, ∫⁻ z, ENNReal.ofReal (|z.1 - z.2| - r) ∂m ∂ρ := fun m _ ↦ by
      simp_rw [ofReal_convex_eq_lintegral_hinge hh_conv hh0 hh_nonneg (abs_nonneg _)]
      exact lintegral_lintegral_swap hmeas_hinge.aemeasurable
    rw [hexpr (μ.quantileCoupling ν), hexpr π]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    exact lintegral_hinge_abs_quantileCoupling_le hπ hr

/-- **Quantile representation of the optimal convex radial transport cost**: for any two
probability laws `μ, ν` on `ℝ` and any convex `h : [0, ∞) → [0, ∞)` with `h(0) = 0`, the minimum
transport cost for `h(|x - y|)` equals the uniform integral of `h(|μ.quantile t - ν.quantile t|)`
over `t ∈ (0, 1)`. -/
theorem transportCost_convex_abs_eq_lintegral_quantile (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h |z.1 - z.2|)) μ ν =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h |μ.quantile t - ν.quantile t|) := by
  rw [← (isOptimalCoupling_quantileCoupling_of_convex μ ν hh_conv hh0 hh_nonneg).lintegral_eq,
    quantileCoupling_def]
  have hcont := continuous_comp_max_zero_of_convexOn hh_conv hh0 hh_nonneg
  have hmeas : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (max |z.1 - z.2| 0)) :=
    ENNReal.measurable_ofReal.comp (hcont.measurable.comp (by fun_prop))
  have heq : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h |z.1 - z.2|)) =
      fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (max |z.1 - z.2| 0)) := by
    ext z
    rw [max_eq_left (abs_nonneg (z.1 - z.2))]
  rw [heq, lintegral_map hmeas (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [max_eq_left (abs_nonneg (μ.quantile t - ν.quantile t))]

end ConvexOptimality

/-! ### 3. Uniqueness Under Strict Convexity -/

section StrictConvexUniqueness

private theorem strictMonoOn_Ici_of_strictConvexOn {h : ℝ → ℝ}
    (hh_strict : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    StrictMonoOn h (Set.Ici (0 : ℝ)) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rw [hh0]
    have hhalf : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • v = v / 2 := by ring
    have hlt := hh_strict.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hv huv.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [hh0, hhalf, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hlt
    have hnonneg : 0 ≤ h (v / 2) := hh_nonneg (v / 2) (by linarith)
    linarith
  · have hsec := hh_strict.secant_strict_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hv
      hupos.ne' (hupos.trans huv).ne' huv
    rw [hh0, sub_zero, sub_zero, sub_zero, sub_zero, div_lt_div_iff₀ hupos (hupos.trans huv)]
      at hsec
    have hnonneg : 0 ≤ h u := hh_nonneg u hu
    nlinarith

private theorem add_le_of_convexOn_zero {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    h u + h v ≤ h (u + v) := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with huv0 | huvpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, hh0]
  · set a : ℝ := u / (u + v)
    set b : ℝ := v / (u + v)
    have ha : 0 ≤ a := div_nonneg hu huvpos.le
    have hb : 0 ≤ b := div_nonneg hv huvpos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      rw [← add_div, div_self huvpos.ne']
    have h1 := hh_conv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg hu hv)
      (sub_nonneg.mpr (by linarith : a ≤ 1)) ha (sub_add_cancel 1 a)
    have h2 := hh_conv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg hu hv)
      (sub_nonneg.mpr (by linarith : b ≤ 1)) hb (sub_add_cancel 1 b)
    have ha_eq : (1 - a) • (0 : ℝ) + a • (u + v) = u := by
      dsimp only [a]
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ huvpos.ne']
    have hb_eq : (1 - b) • (0 : ℝ) + b • (u + v) = v := by
      dsimp only [b]
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ huvpos.ne']
    rw [ha_eq, hh0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at h1
    rw [hb_eq, hh0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at h2
    calc h u + h v ≤ a * h (u + v) + b * h (u + v) := add_le_add h1 h2
      _ = (a + b) * h (u + v) := by ring
      _ = h (u + v) := by rw [hab, one_mul]

private theorem strictConvex_pair_add_lt {h : ℝ → ℝ}
    (hh_strict : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) h)
    {u v p q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hup : u < p) (hpv : p < v)
    (hpq : p + q = u + v) :
    h p + h q < h u + h v := by
  have huv : 0 < v - u := by linarith
  set θ : ℝ := (p - u) / (v - u)
  have hθ0 : 0 < θ := div_pos (by linarith) huv
  have hθ1 : 0 < 1 - θ := by
    dsimp only [θ]
    rw [sub_pos, div_lt_one huv]
    linarith
  have hp_eq : (1 - θ) • u + θ • v = p := by
    dsimp only [θ]
    rw [smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hq_eq : θ • u + (1 - θ) • v = q := by
    have : (1 - θ) • u + θ • v + (θ • u + (1 - θ) • v) = u + v := by
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    linarith
  have huv_ne : u ≠ v := (hup.trans hpv).ne
  have h1 := hh_strict.2 hu hv huv_ne hθ1 hθ0 (sub_add_cancel 1 θ)
  have h2 := hh_strict.2 hu hv huv_ne hθ0 hθ1 (add_sub_cancel θ 1)
  rw [hp_eq, smul_eq_mul, smul_eq_mul] at h1
  rw [hq_eq, smul_eq_mul, smul_eq_mul] at h2
  linarith

private theorem strictConvex_swap_lt {h : ℝ → ℝ}
    (hh_strict : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₂ < y₁) :
    h |x₁ - y₂| + h |x₂ - y₁| < h |x₁ - y₁| + h |x₂ - y₂| := by
  have hmono := strictMonoOn_Ici_of_strictConvexOn hh_strict hh0 hh_nonneg
  have hconv := hh_strict.convexOn
  by_cases h1 : x₂ ≤ y₂
  · have heq :
        h |x₁ - y₂| + h |x₂ - y₁| < h |x₂ - y₂| + h |x₁ - y₁| := by
      refine strictConvex_pair_add_lt hh_strict (abs_nonneg _) (abs_nonneg _) ?_ ?_ ?_
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
    linarith
  push Not at h1
  by_cases h2 : y₁ ≤ x₁
  · refine strictConvex_pair_add_lt hh_strict (abs_nonneg _) (abs_nonneg _) ?_ ?_ ?_
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
  push Not at h2
  by_cases h3 : x₁ ≤ y₂ ∧ x₂ ≤ y₁
  · have hsum : |x₁ - y₂| + |x₂ - y₁| < |x₁ - y₁| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    calc h |x₁ - y₂| + h |x₂ - y₁|
        ≤ h (|x₁ - y₂| + |x₂ - y₁|) :=
          add_le_of_convexOn_zero hconv hh0 (abs_nonneg _) (abs_nonneg _)
      _ < h |x₁ - y₁| := hmono (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _) hsum
      _ ≤ h |x₁ - y₁| + h |x₂ - y₂| := le_add_of_nonneg_right (hh_nonneg _ (abs_nonneg _))
  by_cases h4 : y₂ ≤ x₁ ∧ y₁ ≤ x₂
  · have hsum : |x₁ - y₂| + |x₂ - y₁| < |x₂ - y₂| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    calc h |x₁ - y₂| + h |x₂ - y₁|
        ≤ h (|x₁ - y₂| + |x₂ - y₁|) :=
          add_le_of_convexOn_zero hconv hh0 (abs_nonneg _) (abs_nonneg _)
      _ < h |x₂ - y₂| := hmono (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _) hsum
      _ ≤ h |x₁ - y₁| + h |x₂ - y₂| := le_add_of_nonneg_left (hh_nonneg _ (abs_nonneg _))
  rcases le_or_gt x₁ y₂ with hx₁y₂ | hy₂x₁
  · have hy₁x₂ : y₁ < x₂ := by
      by_contra hle
      exact h3 ⟨hx₁y₂, not_lt.mp hle⟩
    have hlt1 : |x₁ - y₂| < |x₁ - y₁| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hlt2 : |x₂ - y₁| < |x₂ - y₂| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    exact add_lt_add (hmono (abs_nonneg _) (abs_nonneg _) hlt1)
      (hmono (abs_nonneg _) (abs_nonneg _) hlt2)
  · have hx₂y₁ : x₂ ≤ y₁ := by
      by_contra hlt
      exact h4 ⟨hy₂x₁.le, (not_le.mp hlt).le⟩
    have hlt1 : |x₁ - y₂| < |x₂ - y₂| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have hlt2 : |x₂ - y₁| < |x₁ - y₁| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hsum := add_lt_add (hmono (abs_nonneg _) (abs_nonneg _) hlt1)
      (hmono (abs_nonneg _) (abs_nonneg _) hlt2)
    linarith

private theorem eq_of_Iic_prod_Ioi_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ]
    {π σ : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π μ ν) (hσ : TauCeti.IsCoupling σ μ ν)
    (hquad : ∀ a b : ℝ, π (Set.Iic a ×ˢ Set.Ioi b) = σ (Set.Iic a ×ˢ Set.Ioi b)) :
    π = σ := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hIic_prod_Iic : ∀ a b : ℝ, π (Set.Iic a ×ˢ Set.Iic b) = σ (Set.Iic a ×ˢ Set.Iic b) := by
    intro a b
    have hunion : ∀ m : Measure (ℝ × ℝ),
        m (Set.Iic a ×ˢ Set.Iic b) + m (Set.Iic a ×ˢ Set.Ioi b) = m (Set.Iic a ×ˢ Set.univ) := by
      intro m
      rw [← measure_union _ (measurableSet_Iic.prod measurableSet_Ioi)]
      · congr 1
        ext z
        simp only [Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, and_true]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hz ↦ (le_or_gt z.2 b).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩
      · rw [Set.disjoint_left]
        rintro z ⟨_, h1⟩ ⟨_, h2⟩
        exact not_lt.mpr h1 h2
    have h1 := hunion π
    have h2 := hunion σ
    rw [hπ.measure_prod_univ measurableSet_Iic] at h1
    rw [hσ.measure_prod_univ measurableSet_Iic] at h2
    rw [hquad a b] at h1
    exact (ENNReal.add_left_inj (measure_ne_top σ _)).mp (h1.trans h2.symm)
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hfst : ∀ b : ℝ,
      (π.restrict (Set.univ ×ˢ Set.Iic b)).map Prod.fst =
        (σ.restrict (Set.univ ×ˢ Set.Iic b)).map Prod.fst := by
    intro b
    have : IsFiniteMeasure ((π.restrict (Set.univ ×ˢ Set.Iic b)).map Prod.fst) := by
      refine ⟨?_⟩
      rw [Measure.map_apply measurable_fst MeasurableSet.univ]
      exact measure_lt_top _ _
    refine Measure.ext_of_Iic _ _ fun a ↦ ?_
    rw [Measure.map_apply measurable_fst measurableSet_Iic,
      Measure.map_apply measurable_fst measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage measurable_fst),
      Measure.restrict_apply (measurableSet_Iic.preimage measurable_fst)]
    have hset : Prod.fst ⁻¹' Set.Iic a ∩ (Set.univ ×ˢ Set.Iic b) = Set.Iic a ×ˢ Set.Iic b := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_univ,
        true_and]
    rw [hset]
    exact hIic_prod_Iic a b
  have hs_eq : ∀ b : ℝ, π (s ×ˢ Set.Iic b) = σ (s ×ˢ Set.Iic b) := by
    intro b
    have h1 := DFunLike.congr_fun (hfst b) s
    rw [Measure.map_apply measurable_fst hs, Measure.map_apply measurable_fst hs,
      Measure.restrict_apply (hs.preimage measurable_fst),
      Measure.restrict_apply (hs.preimage measurable_fst)] at h1
    have hset : Prod.fst ⁻¹' s ∩ (Set.univ ×ˢ Set.Iic b) = s ×ˢ Set.Iic b := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
        true_and]
    rwa [hset] at h1
  have hsnd :
      (π.restrict (s ×ˢ Set.univ)).map Prod.snd = (σ.restrict (s ×ˢ Set.univ)).map Prod.snd := by
    have : IsFiniteMeasure ((π.restrict (s ×ˢ Set.univ)).map Prod.snd) := by
      refine ⟨?_⟩
      rw [Measure.map_apply measurable_snd MeasurableSet.univ]
      exact measure_lt_top _ _
    refine Measure.ext_of_Iic _ _ fun b ↦ ?_
    rw [Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.map_apply measurable_snd measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage measurable_snd),
      Measure.restrict_apply (measurableSet_Iic.preimage measurable_snd)]
    have hset : Prod.snd ⁻¹' Set.Iic b ∩ (s ×ˢ Set.univ) = s ×ˢ Set.Iic b := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_univ,
        true_and, and_comm]
    rw [hset]
    exact hs_eq b
  have hfinal := DFunLike.congr_fun hsnd t
  rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht,
    Measure.restrict_apply (ht.preimage measurable_snd),
    Measure.restrict_apply (ht.preimage measurable_snd)] at hfinal
  have hset : Prod.snd ⁻¹' t ∩ (s ×ˢ Set.univ) = s ×ˢ t := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
      true_and, and_comm]
  rwa [hset] at hfinal

/-- **Uniqueness of the co-monotone coupling for strictly convex radial costs**
(Santambrogio 2015, Theorem 2.9(ii)): when `h` is strictly convex on `[0, ∞)` with `h(0) = 0`,
`h ≥ 0` on `[0, ∞)`, and the optimal transport cost between `μ` and `ν` is finite, then
`μ.quantileCoupling ν` is the unique optimal coupling of `μ` and `ν`. -/
theorem eq_quantileCoupling_of_isOptimalCoupling_of_strictConvex {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (hh_strict : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t)
    (hfin : TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h |z.1 - z.2|)) μ ν ≠ ⊤)
    {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h |z.1 - z.2|)) π μ ν) :
    π = μ.quantileCoupling ν := by
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  set c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (h |z.1 - z.2|)
  have hcont_h0 := continuous_comp_max_zero_of_convexOn hh_strict.convexOn hh0 hh_nonneg
  have hc_meas : Measurable c := by
    have heq : c = fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (max |z.1 - z.2| 0)) := by
      ext z
      dsimp only [c]
      rw [max_eq_left (abs_nonneg (z.1 - z.2))]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp (hcont_h0.measurable.comp (by fun_prop))
  refine eq_of_Iic_prod_Ioi_eq hπ.toIsCoupling (μ.isCoupling_quantileCoupling ν) fun a b ↦ ?_
  rw [quantileCoupling_Iic_prod_Ioi]
  by_contra hne
  have hle_fh := TauCeti.ofReal_cdf_sub_le_measure hπ.toIsCoupling a b
  have hlt_fh : ENNReal.ofReal (cdf μ a - cdf ν b) < π (Set.Iic a ×ˢ Set.Ioi b) :=
    lt_of_le_of_ne hle_fh (Ne.symm hne)
  set Q₁ : Set (ℝ × ℝ) := Set.Iic a ×ˢ Set.Ioi b
  set Q₂ : Set (ℝ × ℝ) := Set.Ioi a ×ˢ Set.Iic b
  have hQ₁_meas : MeasurableSet Q₁ := measurableSet_Iic.prod measurableSet_Ioi
  have hQ₂_meas : MeasurableSet Q₂ := measurableSet_Ioi.prod measurableSet_Iic
  have hQ₁_pos : 0 < π Q₁ := lt_of_le_of_lt zero_le hlt_fh
  have hQ₂_pos : 0 < π Q₂ := by
    have h1 : π.real (Set.Iic a ×ˢ Set.Iic b) + π.real Q₁ = cdf μ a := by
      have hu : π (Set.Iic a ×ˢ Set.Iic b) + π Q₁ = π (Set.Iic a ×ˢ Set.univ) := by
        rw [← measure_union _ hQ₁_meas]
        · congr 1; ext z; simp only [Q₁, Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi,
            Set.mem_univ, and_true]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hz ↦ (le_or_gt z.2 b).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩
        · rw [Set.disjoint_left]; rintro z ⟨_, h1⟩ ⟨_, h2⟩; exact not_lt.mpr h1 h2
      rw [hπ.toIsCoupling.measure_prod_univ measurableSet_Iic, ← ofReal_cdf] at hu
      have hreal := congrArg ENNReal.toReal hu
      rw [ENNReal.toReal_add (measure_ne_top π _) (measure_ne_top π _),
        ENNReal.toReal_ofReal (cdf_nonneg μ a)] at hreal
      exact hreal
    have h2 : π.real (Set.Iic a ×ˢ Set.Iic b) + π.real Q₂ = cdf ν b := by
      have hu : π (Set.Iic a ×ˢ Set.Iic b) + π Q₂ = π (Set.univ ×ˢ Set.Iic b) := by
        rw [← measure_union _ hQ₂_meas]
        · congr 1; ext z; simp only [Q₂, Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi,
            Set.mem_univ, true_and]
          exact ⟨fun h ↦ h.elim And.right And.right,
            fun hz ↦ (le_or_gt z.1 a).imp (⟨·, hz⟩) (⟨·, hz⟩)⟩
        · rw [Set.disjoint_left]; rintro z ⟨h1, _⟩ ⟨h2, _⟩; exact not_lt.mpr h1 h2
      rw [hπ.toIsCoupling.measure_univ_prod measurableSet_Iic, ← ofReal_cdf] at hu
      have hreal := congrArg ENNReal.toReal hu
      rw [ENNReal.toReal_add (measure_ne_top π _) (measure_ne_top π _),
        ENNReal.toReal_ofReal (cdf_nonneg ν b)] at hreal
      exact hreal
    have hQ₁_real : cdf μ a - cdf ν b < π.real Q₁ := by
      rw [← ofReal_measureReal (μ := π) (s := Q₁)] at hlt_fh
      by_contra! hle
      exact hlt_fh.not_ge (ENNReal.ofReal_le_ofReal hle)
    have hQ₂_real : 0 < π.real Q₂ := by linarith
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_pos.mpr hQ₂_real
  set m₁ : ℝ≥0∞ := π Q₁
  set m₂ : ℝ≥0∞ := π Q₂
  have hm₁_top : m₁ ≠ ⊤ := measure_ne_top π Q₁
  have hm₂_top : m₂ ≠ ⊤ := measure_ne_top π Q₂
  set P₁ : Measure (ℝ × ℝ) := m₁⁻¹ • (π.restrict Q₁)
  set P₂ : Measure (ℝ × ℝ) := m₂⁻¹ • (π.restrict Q₂)
  have hP₁_prob : IsProbabilityMeasure P₁ := ⟨by
    simp [P₁, m₁, ENNReal.inv_mul_cancel hQ₁_pos.ne' hm₁_top]⟩
  have hP₂_prob : IsProbabilityMeasure P₂ := ⟨by
    simp [P₂, m₂, ENNReal.inv_mul_cancel hQ₂_pos.ne' hm₂_top]⟩
  set ε : ℝ≥0∞ := min m₁ m₂
  have hε_pos : 0 < ε := lt_min hQ₁_pos hQ₂_pos
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top hm₁_top (min_le_left _ _)
  have hε_le1 : ε • P₁ ≤ π.restrict Q₁ := by
    have hle : ε • P₁ ≤ m₁ • P₁ := by
      intro s
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_left (min_le_left _ _) _
    calc ε • P₁ ≤ m₁ • P₁ := hle
      _ = (m₁ * m₁⁻¹) • π.restrict Q₁ := by simp [P₁, smul_smul]
      _ = π.restrict Q₁ := by rw [ENNReal.mul_inv_cancel hQ₁_pos.ne' hm₁_top, one_smul]
  have hε_le2 : ε • P₂ ≤ π.restrict Q₂ := by
    have hle : ε • P₂ ≤ m₂ • P₂ := by
      intro s
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_left (min_le_right _ _) _
    calc ε • P₂ ≤ m₂ • P₂ := hle
      _ = (m₂ * m₂⁻¹) • π.restrict Q₂ := by simp [P₂, smul_smul]
      _ = π.restrict Q₂ := by rw [ENNReal.mul_inv_cancel hQ₂_pos.ne' hm₂_top, one_smul]
  have hdisj : Disjoint Q₁ Q₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨h1, _⟩ ⟨h2, _⟩
    exact not_lt.mpr h1 h2
  have hε_le_π : ε • (P₁ + P₂) ≤ π := by
    rw [smul_add]
    calc ε • P₁ + ε • P₂ ≤ π.restrict Q₁ + π.restrict Q₂ := add_le_add hε_le1 hε_le2
      _ = π.restrict (Q₁ ∪ Q₂) := (Measure.restrict_union hdisj hQ₂_meas).symm
      _ ≤ π := Measure.restrict_le_self
  set f₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (p.1.1, p.2.2)
  set f₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (p.2.1, p.1.2)
  have hf₁ : Measurable f₁ := (measurable_fst.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)
  have hf₂ : Measurable f₂ := (measurable_fst.comp measurable_snd).prodMk
    (measurable_snd.comp measurable_fst)
  set S₁ : Measure (ℝ × ℝ) := (P₁.prod P₂).map f₁
  set S₂ : Measure (ℝ × ℝ) := (P₁.prod P₂).map f₂
  set π' : Measure (ℝ × ℝ) := (π - ε • (P₁ + P₂)) + ε • (S₁ + S₂)
  have hfin_sub : IsFiniteMeasure (ε • (P₁ + P₂)) := ⟨by
    simp only [smul_apply, add_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hε_top)
      (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)⟩
  have hπ'_coup : TauCeti.IsCoupling π' μ ν := by
    have hπ_decomp : π = (π - ε • (P₁ + P₂)) + ε • (P₁ + P₂) :=
      (Measure.sub_add_cancel_of_le hε_le_π).symm
    have hS_fst : (S₁ + S₂).fst = (P₁ + P₂).fst := by
      rw [Measure.fst, Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_add _ _ measurable_fst]
      congr 1
      · rw [Measure.map_map measurable_fst hf₁]
        have : Prod.fst ∘ f₁ = Prod.fst ∘ Prod.fst := rfl
        rw [this, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
      · rw [Measure.map_map measurable_fst hf₂]
        have : Prod.fst ∘ f₂ = Prod.fst ∘ Prod.snd := rfl
        rw [this, ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul]
    have hS_snd : (S₁ + S₂).snd = (P₁ + P₂).snd := by
      rw [Measure.snd, Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_add _ _ measurable_snd, add_comm]
      congr 1
      · rw [Measure.map_map measurable_snd hf₂]
        have : Prod.snd ∘ f₂ = Prod.snd ∘ Prod.fst := rfl
        rw [this, ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul]
      · rw [Measure.map_map measurable_snd hf₁]
        have : Prod.snd ∘ f₁ = Prod.snd ∘ Prod.snd := rfl
        rw [this, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul]
    have hlin_fst : ∀ A B : Measure (ℝ × ℝ), (A + ε • B).fst = A.fst + ε • B.fst :=
      fun A B ↦ by
        rw [Measure.fst, Measure.fst, Measure.fst, Measure.map_add _ _ measurable_fst,
          Measure.map_smul ε measurable_fst.aemeasurable]
    have hlin_snd : ∀ A B : Measure (ℝ × ℝ), (A + ε • B).snd = A.snd + ε • B.snd :=
      fun A B ↦ by
        rw [Measure.snd, Measure.snd, Measure.snd, Measure.map_add _ _ measurable_snd,
          Measure.map_smul ε measurable_snd.aemeasurable]
    refine ⟨?_, ?_⟩
    · calc π'.fst = (π - ε • (P₁ + P₂)).fst + ε • (S₁ + S₂).fst := hlin_fst _ _
        _ = (π - ε • (P₁ + P₂)).fst + ε • (P₁ + P₂).fst := by rw [hS_fst]
        _ = ((π - ε • (P₁ + P₂)) + ε • (P₁ + P₂)).fst := (hlin_fst _ _).symm
        _ = π.fst := by rw [← hπ_decomp]
        _ = μ := hπ.toIsCoupling.fst_eq
    · calc π'.snd = (π - ε • (P₁ + P₂)).snd + ε • (S₁ + S₂).snd := hlin_snd _ _
        _ = (π - ε • (P₁ + P₂)).snd + ε • (P₁ + P₂).snd := by rw [hS_snd]
        _ = ((π - ε • (P₁ + P₂)) + ε • (P₁ + P₂)).snd := (hlin_snd _ _).symm
        _ = π.snd := by rw [← hπ_decomp]
        _ = ν := hπ.toIsCoupling.snd_eq
  have hcost_π_top : ∫⁻ z, c z ∂π ≠ ⊤ := by rwa [hπ.lintegral_eq]
  have hπ_decomp : π = (π - ε • (P₁ + P₂)) + ε • (P₁ + P₂) :=
    (Measure.sub_add_cancel_of_le hε_le_π).symm
  have hcost_π : ∫⁻ z, c z ∂π =
      ∫⁻ z, c z ∂(π - ε • (P₁ + P₂)) +
        ε * ∫⁻ p, (c p.1 + c p.2) ∂(P₁.prod P₂) := by
    have hm1 : ∫⁻ z, c z ∂P₁ = ∫⁻ p, c p.1 ∂(P₁.prod P₂) := by
      have hfst_prod : (P₁.prod P₂).map Prod.fst = P₁ := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      conv_lhs => rw [← hfst_prod]
      exact lintegral_map hc_meas measurable_fst
    have hm2 : ∫⁻ z, c z ∂P₂ = ∫⁻ p, c p.2 ∂(P₁.prod P₂) := by
      have hsnd_prod : (P₁.prod P₂).map Prod.snd = P₂ := by
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      conv_lhs => rw [← hsnd_prod]
      exact lintegral_map hc_meas measurable_snd
    conv_lhs => rw [hπ_decomp]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_add_measure,
      smul_eq_mul, hm1, hm2,
      ← lintegral_add_left (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ c p.1)
        (hc_meas.comp measurable_fst)]
  have hcost_π' : ∫⁻ z, c z ∂π' =
      ∫⁻ z, c z ∂(π - ε • (P₁ + P₂)) +
        ε * ∫⁻ p, (c (f₁ p) + c (f₂ p)) ∂(P₁.prod P₂) := by
    dsimp only [π', S₁, S₂]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_add_measure,
      lintegral_map hc_meas hf₁, lintegral_map hc_meas hf₂,
      ← lintegral_add_left (f := fun p ↦ c (f₁ p)) (hc_meas.comp hf₁), smul_eq_mul]
  have hae_Q₁ : ∀ᵐ z ∂P₁, z ∈ Q₁ := by
    rw [ae_iff]
    simp only [P₁, smul_apply, smul_eq_mul, mul_eq_zero]
    exact Or.inr (ae_iff.mp (ae_restrict_mem hQ₁_meas))
  have hae_Q₂ : ∀ᵐ z ∂P₂, z ∈ Q₂ := by
    rw [ae_iff]
    simp only [P₂, smul_apply, smul_eq_mul, mul_eq_zero]
    exact Or.inr (ae_iff.mp (ae_restrict_mem hQ₂_meas))
  have hae_prod : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(P₁.prod P₂), p.1 ∈ Q₁ ∧ p.2 ∈ Q₂ := by
    have h1 : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(P₁.prod P₂), p.1 ∈ Q₁ := by
      rw [ae_iff]
      change (P₁.prod P₂) (Prod.fst ⁻¹' Q₁ᶜ) = 0
      rw [Measure.prod_apply (hQ₁_meas.compl.preimage measurable_fst)]
      have hsec : ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' (Prod.fst ⁻¹' Q₁ᶜ) =
          if x ∈ Q₁ then (∅ : Set (ℝ × ℝ)) else Set.univ := by
        intro x; ext y; by_cases hx : x ∈ Q₁ <;> simp [hx]
      simp_rw [hsec]
      have : (fun x : ℝ × ℝ ↦ P₂ (if x ∈ Q₁ then (∅ : Set (ℝ × ℝ)) else Set.univ)) =
          Q₁ᶜ.indicator 1 := by
        ext x; by_cases hx : x ∈ Q₁ <;> simp [hx]
      rw [this, lintegral_indicator_one hQ₁_meas.compl]
      exact ae_iff.mp hae_Q₁
    have h2 : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(P₁.prod P₂), p.2 ∈ Q₂ := by
      rw [ae_iff]
      change (P₁.prod P₂) (Prod.snd ⁻¹' Q₂ᶜ) = 0
      rw [Measure.prod_apply (hQ₂_meas.compl.preimage measurable_snd)]
      have hsec : ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' (Prod.snd ⁻¹' Q₂ᶜ) = Q₂ᶜ := fun _ ↦ rfl
      simp_rw [hsec]
      have hQ2c : P₂ Q₂ᶜ = 0 := ae_iff.mp hae_Q₂
      rw [hQ2c, lintegral_zero]
    exact h1.and h2
  have hae_lt : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(P₁.prod P₂),
      c (f₁ p) + c (f₂ p) < c p.1 + c p.2 := by
    filter_upwards [hae_prod] with p ⟨hp₁, hp₂⟩
    have hx : p.1.1 < p.2.1 := lt_of_le_of_lt hp₁.1 hp₂.1
    have hy : p.2.2 < p.1.2 := lt_of_le_of_lt hp₂.2 hp₁.2
    have hmono := strictMonoOn_Ici_of_strictConvexOn hh_strict hh0 hh_nonneg
    have hpos_rhs : 0 < h |p.1.1 - p.1.2| + h |p.2.1 - p.2.2| := by
      by_cases h12 : p.1.1 = p.1.2
      · have h22 : 0 < |p.2.1 - p.2.2| := abs_pos.mpr (sub_ne_zero.mpr (by linarith))
        refine add_pos_of_nonneg_of_pos (hh_nonneg _ (abs_nonneg _)) ?_
        rw [← hh0]
        exact hmono le_rfl (abs_nonneg _) h22
      · have h11 : 0 < |p.1.1 - p.1.2| := abs_pos.mpr (sub_ne_zero.mpr h12)
        refine add_pos_of_pos_of_nonneg ?_ (hh_nonneg _ (abs_nonneg _))
        rw [← hh0]
        exact hmono le_rfl (abs_nonneg _) h11
    dsimp only [c, f₁, f₂]
    rw [← ENNReal.ofReal_add (hh_nonneg _ (abs_nonneg _)) (hh_nonneg _ (abs_nonneg _)),
      ← ENNReal.ofReal_add (hh_nonneg _ (abs_nonneg _)) (hh_nonneg _ (abs_nonneg _)),
      ENNReal.ofReal_lt_ofReal_iff hpos_rhs]
    exact strictConvex_swap_lt hh_strict hh0 hh_nonneg hx hy
  have hprod_fin : ∫⁻ p, (c p.1 + c p.2) ∂(P₁.prod P₂) ≠ ⊤ := by
    intro htop
    rw [hcost_π, htop, ENNReal.mul_top hε_pos.ne'] at hcost_π_top
    simp at hcost_π_top
  have hprod_lt :
      ∫⁻ p, (c (f₁ p) + c (f₂ p)) ∂(P₁.prod P₂) <
        ∫⁻ p, (c p.1 + c p.2) ∂(P₁.prod P₂) := by
    have hfin_lhs : ∫⁻ p, (c (f₁ p) + c (f₂ p)) ∂(P₁.prod P₂) ≠ ⊤ :=
      ne_top_of_le_ne_top hprod_fin (lintegral_mono_ae (hae_lt.mono fun _ h ↦ h.le))
    exact lintegral_strict_mono (IsProbabilityMeasure.ne_zero _)
      ((hc_meas.comp measurable_fst).add (hc_meas.comp measurable_snd)).aemeasurable
      hfin_lhs hae_lt
  have hrem_fin : ∫⁻ z, c z ∂(π - ε • (P₁ + P₂)) ≠ ⊤ := by
    intro htop
    rw [hcost_π, htop] at hcost_π_top
    simp at hcost_π_top
  have hstrict_cost : ∫⁻ z, c z ∂π' < ∫⁻ z, c z ∂π := by
    rw [hcost_π', hcost_π]
    exact ENNReal.add_lt_add_left hrem_fin
      (ENNReal.mul_lt_mul_right hε_pos.ne' hε_top hprod_lt)
  exact (TauCeti.transportCost_le_lintegral hπ'_coup c).not_gt (hπ.lintegral_eq ▸ hstrict_cost)

end StrictConvexUniqueness

/-! ### 4. $L^1$ CDF Representation of $W_1$ on $\mathbb{R}$ -/

section WassersteinOneCdf

/-- Finiteness of `TauCeti.wassersteinEDist 1 μ ν` implies Lebesgue integrability of
`t ↦ |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|` on `ℝ`. -/
theorem integrable_abs_cdf_sub_of_wassersteinEDist_one_ne_top {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    Integrable (fun t : ℝ ↦ |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|) volume :=
    (measurable_norm.comp
      ((cdf μ).mono.measurable.sub (cdf ν).mono.measurable)).aestronglyMeasurable
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas (ae_of_all _ fun _ ↦ abs_nonneg _)]
  have heq : (∫⁻ t : ℝ, ENNReal.ofReal |cdf μ t - cdf ν t|) =
      TauCeti.wassersteinEDist 1 μ ν := by
    rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
  rwa [heq]

/-- **Bochner-integral $L^1$ CDF formula for $W_1$**: whenever
`TauCeti.wassersteinEDist 1 μ ν ≠ ⊤`, `TauCeti.wassersteinEDist 1 μ ν` equals
`ENNReal.ofReal (∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|)`. -/
theorem wassersteinEDist_one_eq_ofReal_integral_abs_cdf (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    TauCeti.wassersteinEDist 1 μ ν =
      ENNReal.ofReal (∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|) := by
  have hint := integrable_abs_cdf_sub_of_wassersteinEDist_one_ne_top hfin
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _),
    TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  refine lintegral_congr fun t ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]

end WassersteinOneCdf

/-! ### 5. Measurable Markov Coupling Kernels -/

section Kernel

private theorem measurable_quantileCoupling_family {Ω : Type*} [MeasurableSpace Ω]
    (κ₁ κ₂ : ProbabilityTheory.Kernel Ω ℝ)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] :
    Measurable fun ω : Ω ↦ (κ₁ ω).quantileCoupling (κ₂ ω) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  set U : Measure (Set.Ioo (0 : ℝ) 1) := volume.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioo
  have hU_prob : IsProbabilityMeasure U := by
    refine ⟨?_⟩
    change (volume.comap Subtype.val) Set.univ = 1
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Ioo]
    simp
  have hmap_U : U.map Subtype.val = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    have hm := hemb.map_comap volume
    rwa [Subtype.range_coe] at hm
  have hq₁ : Measurable fun p : Ω × Set.Ioo (0 : ℝ) 1 ↦ (κ₁ p.1).quantile p.2 :=
    (measurable_quantile_cdf_family κ₁ κ₁.measurable fun ω ↦
      IsMarkovKernel.isProbabilityMeasure ω).comp (measurable_id.prodMap measurable_subtypeVal)
  have hq₂ : Measurable fun p : Ω × Set.Ioo (0 : ℝ) 1 ↦ (κ₂ p.1).quantile p.2 :=
    (measurable_quantile_cdf_family κ₂ κ₂.measurable fun ω ↦
      IsMarkovKernel.isProbabilityMeasure ω).comp (measurable_id.prodMap measurable_subtypeVal)
  have hpair : Measurable fun p : Ω × Set.Ioo (0 : ℝ) 1 ↦
      ((κ₁ p.1).quantile (p.2 : ℝ), (κ₂ p.1).quantile (p.2 : ℝ)) :=
    hq₁.prodMk hq₂
  have heq : (fun ω : Ω ↦ ((κ₁ ω).quantileCoupling (κ₂ ω)) S) =
      fun ω : Ω ↦ ∫⁻ u : Set.Ioo (0 : ℝ) 1,
        S.indicator (1 : ℝ × ℝ → ℝ≥0∞) ((κ₁ ω).quantile u, (κ₂ ω).quantile u) ∂U := by
    ext ω
    have hq_om : Measurable fun t : ℝ ↦ ((κ₁ ω).quantile t, (κ₂ ω).quantile t) := by fun_prop
    rw [quantileCoupling_def, ← hmap_U,
      Measure.map_map hq_om measurable_subtypeVal,
      Measure.map_apply (hq_om.comp measurable_subtypeVal) hS]
    exact (lintegral_indicator_one (hS.preimage (hq_om.comp measurable_subtypeVal))).symm
  rw [heq]
  exact ((measurable_const.indicator hS).comp hpair).lintegral_prod_right'

/-- The **co-monotone quantile coupling kernel** associated to two Markov kernels
`κ₁, κ₂ : ProbabilityTheory.Kernel Ω ℝ`, sending `ω : Ω` to
`(κ₁ ω).quantileCoupling (κ₂ ω)`. -/
def quantileCouplingKernel {Ω : Type*} [MeasurableSpace Ω]
    (κ₁ κ₂ : ProbabilityTheory.Kernel Ω ℝ)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] :
    ProbabilityTheory.Kernel Ω (ℝ × ℝ) where
  toFun ω := (κ₁ ω).quantileCoupling (κ₂ ω)
  measurable' := measurable_quantileCoupling_family κ₁ κ₂

/-- Definitional equation for `MeasureTheory.Measure.quantileCouplingKernel`. -/
theorem quantileCouplingKernel_def {Ω : Type*} [MeasurableSpace Ω]
    (κ₁ κ₂ : ProbabilityTheory.Kernel Ω ℝ)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] :
    (quantileCouplingKernel κ₁ κ₂ : Ω → Measure (ℝ × ℝ)) =
      fun ω ↦ (κ₁ ω).quantileCoupling (κ₂ ω) :=
  ProbabilityTheory.Kernel.coe_mk _ _

/-- Pointwise evaluation of `MeasureTheory.Measure.quantileCouplingKernel`. -/
@[simp, grind =]
theorem quantileCouplingKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (κ₁ κ₂ : ProbabilityTheory.Kernel Ω ℝ)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] (ω : Ω) :
    quantileCouplingKernel κ₁ κ₂ ω = (κ₁ ω).quantileCoupling (κ₂ ω) := by
  rw [quantileCouplingKernel_def]

/-- `MeasureTheory.Measure.quantileCouplingKernel` is a Markov kernel whenever `κ₁` and `κ₂` are
Markov kernels. -/
instance isMarkovKernel_quantileCouplingKernel {Ω : Type*} [MeasurableSpace Ω]
    (κ₁ κ₂ : ProbabilityTheory.Kernel Ω ℝ)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂] :
    ProbabilityTheory.IsMarkovKernel (quantileCouplingKernel κ₁ κ₂) where
  isProbabilityMeasure ω := by
    rw [quantileCouplingKernel_apply]
    infer_instance

/-- At every parameter `ω : Ω`, `MeasureTheory.Measure.quantileCouplingKernel κ₁ κ₂ ω` is an
optimal coupling of `κ₁ ω` and `κ₂ ω` for every convex radial cost `h(|x - y|)`. -/
theorem isOptimalCoupling_quantileCouplingKernel {Ω : Type*} [MeasurableSpace Ω]
    (κ₁ κ₂ : ProbabilityTheory.Kernel Ω ℝ)
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂]
    {h : ℝ → ℝ} (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (ω : Ω) :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h |z.1 - z.2|))
      (quantileCouplingKernel κ₁ κ₂ ω) (κ₁ ω) (κ₂ ω) := by
  have := IsMarkovKernel.isProbabilityMeasure (κ := κ₁) ω
  have := IsMarkovKernel.isProbabilityMeasure (κ := κ₂) ω
  rw [quantileCouplingKernel_apply]
  exact isOptimalCoupling_quantileCoupling_of_convex (κ₁ ω) (κ₂ ω) hh_conv hh0 hh_nonneg

end Kernel

/-! ### 6. Dirac Specialization and Non-Uniqueness Sharpness Witnesses -/

section Witnesses

/-- For two Dirac measures `Measure.dirac x` and `Measure.dirac y`, the co-monotone quantile
coupling is the product Dirac measure `Measure.dirac (x, y)`. -/
@[simp, grind =]
theorem quantileCoupling_dirac_dirac (x y : ℝ) :
    (Measure.dirac x).quantileCoupling (Measure.dirac y) = Measure.dirac (x, y) := by
  have h1 : (Measure.dirac x).quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact quantile_dirac x ht.1 ht.2.le
  have h2 : (Measure.dirac y).quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact quantile_dirac y ht.1 ht.2.le
  rw [quantileCoupling_def, Measure.map_congr (h1.prodMk h2), Measure.map_const]
  simp

/-- Dirac-Dirac specialization of convex radial optimality: `Measure.dirac (x, y)` is an
optimal coupling of `Measure.dirac x` and `Measure.dirac y` for every convex radial cost
`h(|x - y|)`. -/
theorem isOptimalCoupling_dirac_dirac_of_convex (x y : ℝ) {h : ℝ → ℝ}
    (hh_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h) (hh0 : h 0 = 0)
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h |z.1 - z.2|))
      (Measure.dirac (x, y)) (Measure.dirac x) (Measure.dirac y) := by
  rw [← quantileCoupling_dirac_dirac x y]
  exact isOptimalCoupling_quantileCoupling_of_convex _ _ hh_conv hh0 hh_nonneg

/-- **Sharpness of strict convexity**: for the non-strictly-convex cost `h(t) = t` (corresponding
to `|x - y|`), the optimal coupling between `μ = (1/2) δ_0 + (1/2) δ_1` and
`ν = (1/2) δ_2 + (1/2) δ_3` is not unique—there exists an optimal coupling distinct from
`μ.quantileCoupling ν`. -/
theorem exists_isOptimalCoupling_abs_ne_quantileCoupling :
    let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 2 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3
    ∃ π : Measure (ℝ × ℝ),
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal |z.1 - z.2|) π μ ν ∧
        π ≠ μ.quantileCoupling ν := by
  intro μ ν
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let π : Measure (ℝ × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0, 3) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 2)
  have hcost_any : ∀ σ : Measure (ℝ × ℝ), TauCeti.IsCoupling σ μ ν →
      ∫⁻ z, ENNReal.ofReal |z.1 - z.2| ∂σ = 2 := by
    intro σ hσ
    have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
    have h0 : ∀ᵐ x ∂μ, 0 ≤ x := by
      simp only [ae_iff, μ, add_apply, smul_apply, smul_eq_mul, not_le]
      norm_num
    have h1 : ∀ᵐ x ∂μ, x ≤ 1 := by
      simp only [ae_iff, μ, add_apply, smul_apply, smul_eq_mul, not_le]
      norm_num
    have h2 : ∀ᵐ y ∂ν, 2 ≤ y := by
      simp only [ae_iff, ν, add_apply, smul_apply, smul_eq_mul, not_le]
      norm_num
    have hA0 : σ (Prod.fst ⁻¹' {x | ¬ 0 ≤ x}) = 0 := by
      change σ (Prod.fst ⁻¹' (Set.Ici (0 : ℝ))ᶜ) = 0
      rw [← Measure.map_apply measurable_fst measurableSet_Ici.compl,
        ← Measure.fst, hσ.fst_eq]
      exact ae_iff.mp h0
    have hA1 : σ (Prod.fst ⁻¹' {x | ¬ x ≤ 1}) = 0 := by
      change σ (Prod.fst ⁻¹' (Set.Iic (1 : ℝ))ᶜ) = 0
      rw [← Measure.map_apply measurable_fst measurableSet_Iic.compl,
        ← Measure.fst, hσ.fst_eq]
      exact ae_iff.mp h1
    have hB : σ (Prod.snd ⁻¹' {y | ¬ 2 ≤ y}) = 0 := by
      change σ (Prod.snd ⁻¹' (Set.Ici (2 : ℝ))ᶜ) = 0
      rw [← Measure.map_apply measurable_snd measurableSet_Ici.compl,
        ← Measure.snd, hσ.snd_eq]
      exact ae_iff.mp h2
    have hae : ∀ᵐ z ∂σ, 0 ≤ z.1 ∧ z.1 ≤ z.2 := by
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_)
        (measure_union_null (measure_union_null hA0 hA1) hB)
      simp only [Set.mem_ofPred_eq, not_and_or, not_le, Set.mem_union, Set.mem_preimage] at hz ⊢
      rcases hz with hz0 | hz12
      · exact Or.inl (Or.inl hz0)
      · by_contra! hle
        linarith
    have hsum :
        (∫⁻ z, ENNReal.ofReal |z.1 - z.2| ∂σ) + ∫⁻ x, ENNReal.ofReal x ∂μ =
          ∫⁻ y, ENNReal.ofReal y ∂ν := by
      have hm1 : ∫⁻ x, ENNReal.ofReal x ∂μ = ∫⁻ z, ENNReal.ofReal z.1 ∂σ := by
        rw [← hσ.fst_eq, Measure.fst, lintegral_map ENNReal.measurable_ofReal measurable_fst]
      have hm2 : ∫⁻ y, ENNReal.ofReal y ∂ν = ∫⁻ z, ENNReal.ofReal z.2 ∂σ := by
        rw [← hσ.snd_eq, Measure.snd, lintegral_map ENNReal.measurable_ofReal measurable_snd]
      rw [hm1, hm2, ← lintegral_add_left (by fun_prop)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with z ⟨hz0, hz12⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hz12), neg_sub,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hz12) hz0, sub_add_cancel]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hμ_mean : ∫⁻ x, ENNReal.ofReal x ∂μ = ENNReal.ofReal (1 / 2) := by
      simp only [μ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
        ENNReal.ofReal_zero, ENNReal.ofReal_one, smul_eq_mul, mul_zero, mul_one, zero_add]
      exact hhalf
    have hν_mean : ∫⁻ y, ENNReal.ofReal y ∂ν = ENNReal.ofReal (5 / 2) := by
      simp only [ν, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hμ_mean, hν_mean] at hsum
    have htwo : ENNReal.ofReal 2 + ENNReal.ofReal (1 / 2) = ENNReal.ofReal (5 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [← htwo, ENNReal.ofReal_ofNat] at hsum
    exact (ENNReal.add_left_inj (by norm_num)).mp hsum
  refine ⟨π, ?_, ?_⟩
  · have hπ_coup : TauCeti.IsCoupling π μ ν := by
      refine ⟨?_, ?_⟩
      · dsimp only [π, μ]
        rw [Measure.fst, Measure.map_add _ _ measurable_fst,
          Measure.map_smul _ measurable_fst.aemeasurable,
          Measure.map_smul _ measurable_fst.aemeasurable,
          Measure.map_dirac (0, 3), Measure.map_dirac (1, 2)]
      · dsimp only [π, ν]
        rw [Measure.snd, Measure.map_add _ _ measurable_snd,
          Measure.map_smul _ measurable_snd.aemeasurable,
          Measure.map_smul _ measurable_snd.aemeasurable,
          Measure.map_dirac (0, 3), Measure.map_dirac (1, 2), add_comm]
    have hopt_q := isOptimalCoupling_quantileCoupling_of_convex μ ν
      (convexOn_id (convex_Ici 0)) rfl fun _ ht ↦ ht
    refine ⟨hπ_coup, ?_⟩
    rw [hcost_any π hπ_coup, ← hcost_any (μ.quantileCoupling ν) (μ.isCoupling_quantileCoupling ν)]
    exact hopt_q.lintegral_eq
  · intro heq
    have hval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m (Set.Iic 0 ×ˢ Set.Ioi 2)) heq
    rw [quantileCoupling_Iic_prod_Ioi] at hval
    have hcdf_μ : cdf μ 0 = 1 / 2 := by
      rw [cdf_eq_real]
      simp [μ, Measure.real]
    have hcdf_ν : cdf ν 2 = 1 / 2 := by
      rw [cdf_eq_real]
      simp only [ν, Measure.real, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ measurableSet_Iic]
      rw [Set.indicator_of_mem (by norm_num : (2 : ℝ) ∈ Set.Iic 2),
        Set.indicator_of_notMem (by norm_num : (3 : ℝ) ∉ Set.Iic 2)]
      simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
      norm_num
    rw [hcdf_μ, hcdf_ν, sub_self, ENNReal.ofReal_zero] at hval
    have hπ_val : π (Set.Iic 0 ×ˢ Set.Ioi 2) = 1 / 2 := by
      simp only [π, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_Iic.prod measurableSet_Ioi)]
      have hmem : ((0 : ℝ), (3 : ℝ)) ∈ Set.Iic 0 ×ˢ Set.Ioi 2 := by simp; norm_num
      have hnmem : ((1 : ℝ), (2 : ℝ)) ∉ Set.Iic 0 ×ˢ Set.Ioi 2 := by simp
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem]
      norm_num
    rw [hπ_val] at hval
    norm_num at hval

end Witnesses

end MeasureTheory.Measure
