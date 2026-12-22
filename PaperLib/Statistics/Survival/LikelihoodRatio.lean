module

public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Statistics.Survival.Orderings

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Probability.Cdf.Density
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density

/-!
# Likelihood-Ratio Dominance and Survival-Order Bridges

Bridges connecting likelihood-ratio dominance (`IsLikelihoodRatioDominated`) on `ℝ` to the
survival-analysis ordering hierarchy (`HazardRateLe`, `StochOrderLe`, `MrlOrderLe`) and pointwise
hazard-rate inequalities for Lebesgue probability densities, derivative and ratio-monotonicity
criteria on `(0, ∞)`, and concrete positive and negative exponential witnesses.

## Main declarations

- `ProbabilityTheory.IsLikelihoodRatioDominated.survivalFun_mul_le_withDensity`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.hazardRateLe_withDensity`: likelihood-ratio
  dominance implies cross-multiplied survival monotonicity and `HazardRateLe`.
- `ProbabilityTheory.IsLikelihoodRatioDominated.stochOrderLe_withDensity`: likelihood-ratio
  dominance implies `StochOrderLe`.
- `ProbabilityTheory.IsLikelihoodRatioDominated.mrlOrderLe_withDensity`: likelihood-ratio
  dominance implies `MrlOrderLe` under finite first moments and `0 < survivalFun ν 0`.
- `ProbabilityTheory.HazardRateLe.hazard_le_of_continuousAt`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.hazard_le_of_continuousAt`: pointwise hazard-rate
  comparison `g x / survivalFun ν x ≤ f x / survivalFun μ x` at continuity points.
- `ProbabilityTheory.isLikelihoodRatioDominated_of_Ioi_monotoneOn_div`,
  `ProbabilityTheory.isLikelihoodRatioDominated_of_Ioi_deriv_log_nonneg`: `(0, ∞)`
  ratio-monotonicity and log-ratio derivative criteria for `IsLikelihoodRatioDominated`.
- `ProbabilityTheory.isLikelihoodRatioDominated_exponentialPDFReal_iff`,
  `ProbabilityTheory.isLikelihoodRatioDominated_Ioi_exponentialPDFReal`,
  `ProbabilityTheory.isLikelihoodRatioDominated_exponentialPDFReal_two_one`,
  `ProbabilityTheory.hazardRateLe_expMeasure_two_one`,
  `ProbabilityTheory.stochOrderLe_expMeasure_two_one`,
  `ProbabilityTheory.mrlOrderLe_expMeasure_two_one`,
  `ProbabilityTheory.hazard_expMeasure_one_le_two`,
  `ProbabilityTheory.not_isLikelihoodRatioDominated_exponentialPDFReal_one_two`,
  `ProbabilityTheory.not_hazardRateLe_expMeasure_one_two`: exponential-density positive and
  negative witnesses.

## References

* Rameesa Jan, T. R. Jan, Peer Bilal Ahmad, *Exponentiated Inverse Power Lindley Distribution
  and its Applications*, arXiv:1808.07410 (2018) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Bridges from likelihood-ratio dominance to survival orders -/

section SurvivalOrderBridges

/-- **Cross-multiplied survival inequality from likelihood-ratio dominance.** For any real
measurable densities `f, g : ℝ → ℝ` satisfying `IsLikelihoodRatioDominated f g` whose Lebesgue
weighted measures `μ = volume.withDensity (ENNReal.ofReal ∘ f)` and
`ν = volume.withDensity (ENNReal.ofReal ∘ g)` are probability measures,
`survivalFun μ t * survivalFun ν s ≤ survivalFun μ s * survivalFun ν t` for all `s ≤ t` in `ℝ`. -/
theorem IsLikelihoodRatioDominated.survivalFun_mul_le_withDensity
    {f g : ℝ → ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))]
    {s t : ℝ} (hst : s ≤ t) :
    survivalFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) t *
        survivalFun (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) s ≤
      survivalFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) s *
        survivalFun (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) t := by
  set μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hf_enn : Measurable fun x ↦ ENNReal.ofReal (f x) := hf.ennreal_ofReal
  have hg_enn : Measurable fun x ↦ ENNReal.ofReal (g x) := hg.ennreal_ofReal
  have hcross : μ (Set.Ioi t) * ν (Set.Ioc s t) ≤ μ (Set.Ioc s t) * ν (Set.Ioi t) := by
    rw [withDensity_apply _ measurableSet_Ioi, withDensity_apply _ measurableSet_Ioc,
      withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioi]
    calc (∫⁻ y in Set.Ioi t, ENNReal.ofReal (f y)) *
          ∫⁻ x in Set.Ioc s t, ENNReal.ofReal (g x)
        = ∫⁻ x in Set.Ioc s t,
            (∫⁻ y in Set.Ioi t, ENNReal.ofReal (f y)) * ENNReal.ofReal (g x) :=
            (lintegral_const_mul _ hg_enn).symm
      _ = ∫⁻ x in Set.Ioc s t,
            ∫⁻ y in Set.Ioi t, ENNReal.ofReal (f y) * ENNReal.ofReal (g x) :=
            lintegral_congr fun _ ↦ (lintegral_mul_const _ hf_enn).symm
      _ ≤ ∫⁻ x in Set.Ioc s t,
            ∫⁻ y in Set.Ioi t, ENNReal.ofReal (f x) * ENNReal.ofReal (g y) := by
            refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦
              setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
            have hxy : x ≤ y := hx.2.trans (le_of_lt hy)
            rw [← ENNReal.ofReal_mul (hlr.nonneg_left y),
              ← ENNReal.ofReal_mul (hlr.nonneg_left x)]
            exact ENNReal.ofReal_le_ofReal (hlr.mul_le_mul hxy)
      _ = ∫⁻ x in Set.Ioc s t,
            ENNReal.ofReal (f x) * ∫⁻ y in Set.Ioi t, ENNReal.ofReal (g y) :=
            lintegral_congr fun _ ↦ lintegral_const_mul _ hg_enn
      _ = (∫⁻ x in Set.Ioc s t, ENNReal.ofReal (f x)) *
            ∫⁻ y in Set.Ioi t, ENNReal.ofReal (g y) :=
            lintegral_mul_const _ hf_enn
  have hsplit_μ : μ (Set.Ioi s) = μ (Set.Ioc s t) + μ (Set.Ioi t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hst,
      measure_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
  have hsplit_ν : ν (Set.Ioi s) = ν (Set.Ioc s t) + ν (Set.Ioi t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hst,
      measure_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi]
  have henn : μ (Set.Ioi t) * ν (Set.Ioi s) ≤ μ (Set.Ioi s) * ν (Set.Ioi t) := by
    calc μ (Set.Ioi t) * ν (Set.Ioi s)
        = μ (Set.Ioi t) * (ν (Set.Ioc s t) + ν (Set.Ioi t)) := by rw [hsplit_ν]
      _ = μ (Set.Ioi t) * ν (Set.Ioc s t) + μ (Set.Ioi t) * ν (Set.Ioi t) := mul_add _ _ _
      _ ≤ μ (Set.Ioc s t) * ν (Set.Ioi t) + μ (Set.Ioi t) * ν (Set.Ioi t) :=
          add_le_add hcross le_rfl
      _ = (μ (Set.Ioc s t) + μ (Set.Ioi t)) * ν (Set.Ioi t) := (add_mul _ _ _).symm
      _ = μ (Set.Ioi s) * ν (Set.Ioi t) := by rw [hsplit_μ]
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    measureReal_def, measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top ν _)) henn

/-- **Likelihood-ratio dominance implies hazard-rate order.** If measurable functions `f, g : ℝ → ℝ`
satisfy `IsLikelihoodRatioDominated f g` and define Lebesgue probability measures
`μ = volume.withDensity (ENNReal.ofReal ∘ f)` and `ν = volume.withDensity (ENNReal.ofReal ∘ g)`,
then `HazardRateLe μ ν`. -/
theorem IsLikelihoodRatioDominated.hazardRateLe_withDensity
    {f g : ℝ → ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    HazardRateLe (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  hazardRateLe_iff.mpr fun _ _ _ hst ↦ hlr.survivalFun_mul_le_withDensity hf hg hst

/-- **Likelihood-ratio dominance implies usual stochastic order.** If measurable functions
`f, g : ℝ → ℝ` satisfy `IsLikelihoodRatioDominated f g` and define Lebesgue probability measures
`μ = volume.withDensity (ENNReal.ofReal ∘ f)` and `ν = volume.withDensity (ENNReal.ofReal ∘ g)`,
then `StochOrderLe μ ν`. -/
theorem IsLikelihoodRatioDominated.stochOrderLe_withDensity
    {f g : ℝ → ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    StochOrderLe (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  stochOrderLe_iff_cdf_le.mpr <|
    (isStochasticallyDominated_iff_cdf_le _ _).mp
      (hlr.isStochasticallyDominated_volume_withDensity hf hg)

/-- **Likelihood-ratio dominance implies mean residual life order.** Under the density hypotheses
of `IsLikelihoodRatioDominated.hazardRateLe_withDensity`, together with finite first moments and
`0 < survivalFun ν 0`, one has `MrlOrderLe μ ν`. -/
theorem IsLikelihoodRatioDominated.mrlOrderLe_withDensity
    {f g : ℝ → ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hμ_int : Integrable id (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hν_int : Integrable id (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))
    (hν0 : 0 < survivalFun (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) 0) :
    MrlOrderLe (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  mrlOrderLe_of_hazardRateLe hμ_int hν_int hν0 (hlr.hazardRateLe_withDensity hf hg)

private theorem hazard_le_of_forall_ge_survivalFun_mul_le_of_continuousAt
    {f g : ℝ → ℝ}
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y))]
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g y))]
    (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
    {x : ℝ} (hfx : ContinuousAt f x) (hgx : ContinuousAt g x)
    (hμx : 0 < survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x)
    (hνx : 0 < survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x)
    (hle : ∀ ⦃t : ℝ⦄, x ≤ t →
      survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) t *
          survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x ≤
        survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x *
          survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) t) :
    g x / survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x ≤
      f x / survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x := by
  set μ : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (f y)
  set ν : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (g y)
  have hcdf_μ : HasDerivAt (cdf μ) (f x) x :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity rfl hf.aemeasurable
      (ae_of_all _ hf_nn) hfx
  have hcdf_ν : HasDerivAt (cdf ν) (g x) x :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity rfl hg.aemeasurable
      (ae_of_all _ hg_nn) hgx
  have hS_μ : HasDerivAt (survivalFun μ) (-f x) x := by
    rw [show survivalFun μ = fun t ↦ 1 - cdf μ t from funext (survivalFun_def μ)]
    exact hcdf_μ.const_sub 1
  have hS_ν : HasDerivAt (survivalFun ν) (-g x) x := by
    rw [show survivalFun ν = fun t ↦ 1 - cdf ν t from funext (survivalFun_def ν)]
    exact hcdf_ν.const_sub 1
  set φ : ℝ → ℝ := fun t ↦ survivalFun ν t / survivalFun μ t
  have hφ : HasDerivAt φ
      ((-g x * survivalFun μ x - survivalFun ν x * (-f x)) / (survivalFun μ x) ^ 2) x :=
    hS_ν.fun_div hS_μ hμx.ne'
  have hslope : Tendsto (slope φ x) (𝓝[>] x)
      (𝓝 ((-g x * survivalFun μ x - survivalFun ν x * (-f x)) / (survivalFun μ x) ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hφ).2
  have hpos_ev : ∀ᶠ t in 𝓝[>] x, 0 < survivalFun μ t :=
    nhdsWithin_le_nhds (hS_μ.continuousAt.eventually (eventually_gt_nhds hμx))
  have hnonneg_ev : ∀ᶠ t in 𝓝[>] x, 0 ≤ slope φ x t := by
    filter_upwards [eventually_mem_nhdsWithin, hpos_ev] with t hxt hμt
    have hdiv : survivalFun ν x / survivalFun μ x ≤ survivalFun ν t / survivalFun μ t :=
      (div_le_div_iff₀ hμx hμt).mpr (by simpa [mul_comm] using hle hxt.le)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hdiv) (sub_pos.mpr hxt).le
  have hd_nonneg : 0 ≤ (-g x * survivalFun μ x - survivalFun ν x * (-f x)) /
      (survivalFun μ x) ^ 2 :=
    ge_of_tendsto hslope hnonneg_ev
  have hmul : 0 ≤ -g x * survivalFun μ x - survivalFun ν x * (-f x) := by
    have h0 := mul_le_mul_of_nonneg_right hd_nonneg (sq_nonneg (survivalFun μ x))
    rwa [zero_mul, div_mul_cancel₀ _ (sq_pos_of_pos hμx).ne'] at h0
  exact (div_le_div_iff₀ hνx hμx).mpr (by linarith)

/-- **Pointwise hazard-rate inequality from `HazardRateLe`.** If `μ` and `ν` are Lebesgue
probability measures with measurable nonnegative densities `f` and `g` satisfying
`HazardRateLe μ ν`, then at any `x ≥ 0` where `f` and `g` are continuous and `0 < survivalFun μ x`,
`0 < survivalFun ν x`, the hazard rates satisfy `g x / survivalFun ν x ≤ f x / survivalFun μ x`. -/
theorem HazardRateLe.hazard_le_of_continuousAt {f g : ℝ → ℝ}
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y))]
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g y))]
    (hhr : HazardRateLe (volume.withDensity fun y ↦ ENNReal.ofReal (f y))
      (volume.withDensity fun y ↦ ENNReal.ofReal (g y)))
    (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
    {x : ℝ} (hx : 0 ≤ x) (hfx : ContinuousAt f x) (hgx : ContinuousAt g x)
    (hμx : 0 < survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x)
    (hνx : 0 < survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x) :
    g x / survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x ≤
      f x / survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x :=
  hazard_le_of_forall_ge_survivalFun_mul_le_of_continuousAt hf hg hf_nn hg_nn hfx hgx hμx hνx
    fun _ hxt ↦ hazardRateLe_iff.mp hhr hx hxt

/-- **Pointwise hazard-rate inequality from likelihood-ratio dominance.** If measurable densities
`f, g : ℝ → ℝ` satisfy `IsLikelihoodRatioDominated f g` and define Lebesgue probability measures
`μ = volume.withDensity (ENNReal.ofReal ∘ f)` and `ν = volume.withDensity (ENNReal.ofReal ∘ g)`,
then at every continuity point `x` of `f` and `g` with `0 < survivalFun μ x` and
`0 < survivalFun ν x`, one has `g x / survivalFun ν x ≤ f x / survivalFun μ x`. -/
theorem IsLikelihoodRatioDominated.hazard_le_of_continuousAt
    {f g : ℝ → ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y))]
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g y))]
    {x : ℝ} (hfx : ContinuousAt f x) (hgx : ContinuousAt g x)
    (hμx : 0 < survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x)
    (hνx : 0 < survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x) :
    g x / survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x ≤
      f x / survivalFun (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x :=
  hazard_le_of_forall_ge_survivalFun_mul_le_of_continuousAt hf hg hlr.nonneg_left hlr.nonneg_right
    hfx hgx hμx hνx fun _ hxt ↦ hlr.survivalFun_mul_le_withDensity hf hg hxt

end SurvivalOrderBridges

/-! ### Ratio-monotonicity and derivative criteria on `(0, ∞)` -/

section PositiveRayCriteria

/-- **Positive-ray ratio-monotonicity criterion.** If `f, g : ℝ → ℝ` vanish on `(-∞, 0]`,
`0 < f` and `0 ≤ g` on `(0, ∞)`, and `x ↦ g x / f x` is monotone nondecreasing on `(0, ∞)`, then
`IsLikelihoodRatioDominated f g`. -/
theorem isLikelihoodRatioDominated_of_Ioi_monotoneOn_div {f g : ℝ → ℝ}
    (hf0 : ∀ x ∈ Set.Iic (0 : ℝ), f x = 0) (hg0 : ∀ x ∈ Set.Iic (0 : ℝ), g x = 0)
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x) (hg_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x)
    (hmono : MonotoneOn (fun x ↦ g x / f x) (Set.Ioi 0)) :
    IsLikelihoodRatioDominated f g := by
  refine isLikelihoodRatioDominated_of_monotoneOn_div (S := Set.Ioi 0) ?_ ?_ ?_ ?_ hf_pos hmono
  · intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [hf0 x hx]
    · exact (hf_pos x hx).le
  · intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [hg0 x hx]
    · exact hg_nonneg x hx
  · exact fun x hx ↦ hf0 x (not_lt.mp hx)
  · exact fun x hx ↦ hg0 x (not_lt.mp hx)

/-- **Positive-ray log-ratio derivative criterion.** If `f, g : ℝ → ℝ` vanish on `(-∞, 0]`,
`0 < f` and `0 < g` on `(0, ∞)`, and `y ↦ Real.log (g y / f y)` has a nonnegative derivative at
every `x ∈ (0, ∞)`, then `IsLikelihoodRatioDominated f g`. -/
theorem isLikelihoodRatioDominated_of_Ioi_deriv_log_nonneg {f g : ℝ → ℝ}
    (hf0 : ∀ x ∈ Set.Iic (0 : ℝ), f x = 0) (hg0 : ∀ x ∈ Set.Iic (0 : ℝ), g x = 0)
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x) (hg_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < g x)
    (hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), ∃ d ≥ 0, HasDerivAt (fun y ↦ Real.log (g y / f y)) d x) :
    IsLikelihoodRatioDominated f g := by
  have hcont : ContinuousOn (fun y ↦ Real.log (g y / f y)) (Set.Ioi 0) := fun x hx ↦
    let ⟨_, _, hd⟩ := hderiv x hx
    hd.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun y ↦ Real.log (g y / f y)) (interior (Set.Ioi (0 : ℝ))) :=
    fun x hx ↦
      let ⟨_, _, hd⟩ := hderiv x (interior_subset hx)
      hd.differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ioi (0 : ℝ)),
      0 ≤ deriv (fun y ↦ Real.log (g y / f y)) x := fun x hx ↦
    let ⟨d, hd0, hd⟩ := hderiv x (interior_subset hx)
    hd.deriv.symm ▸ hd0
  have hmono_log : MonotoneOn (fun y ↦ Real.log (g y / f y)) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont hdiff hnonneg
  refine isLikelihoodRatioDominated_of_Ioi_monotoneOn_div hf0 hg0 hf_pos
    (fun x hx ↦ (hg_pos x hx).le) fun x hx y hy hxy ↦ ?_
  exact (Real.log_le_log_iff (div_pos (hg_pos x hx) (hf_pos x hx))
    (div_pos (hg_pos y hy) (hf_pos y hy))).mp (hmono_log hx hy hxy)

end PositiveRayCriteria

/-! ### Exponential-density positive and negative witnesses -/

section ExponentialWitnesses

private lemma exponentialPDFReal_eq (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma expMeasure_eq_withDensity_ofReal (r : ℝ) :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := rfl

private lemma integrable_id_expMeasure {r : ℝ} (hr : 0 < r) : Integrable id (expMeasure r) :=
  (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ fun x ↦ pow_one x)

/-- Exact characterization of likelihood-ratio dominance for positive-rate exponential densities:
`IsLikelihoodRatioDominated (exponentialPDFReal r₁) (exponentialPDFReal r₂) ↔ r₂ ≤ r₁`. -/
theorem isLikelihoodRatioDominated_exponentialPDFReal_iff {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    IsLikelihoodRatioDominated (exponentialPDFReal r₁) (exponentialPDFReal r₂) ↔ r₂ ≤ r₁ := by
  constructor
  · intro hlr
    have h01 := hlr.mul_le_mul (zero_le_one : (0 : ℝ) ≤ 1)
    rw [exponentialPDFReal_eq r₁ 1, exponentialPDFReal_eq r₂ 0,
      exponentialPDFReal_eq r₁ 0, exponentialPDFReal_eq r₂ 1] at h01
    simp only [zero_le_one, le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero,
      mul_one] at h01
    have hmul : (r₁ * r₂) * Real.exp (-r₁) ≤ (r₁ * r₂) * Real.exp (-r₂) := by linarith
    have hexp : Real.exp (-r₁) ≤ Real.exp (-r₂) :=
      le_of_mul_le_mul_left hmul (mul_pos hr₁ hr₂)
    linarith [Real.exp_le_exp.mp hexp]
  · intro hle
    refine isLikelihoodRatioDominated_of_monotoneOn_div (S := Set.Ici 0)
      (exponentialPDFReal_nonneg hr₁) (exponentialPDFReal_nonneg hr₂)
      (fun x hx ↦ by rw [exponentialPDFReal_eq, ite_eq_right (mt Set.mem_Ici.mpr hx)])
      (fun x hx ↦ by rw [exponentialPDFReal_eq, ite_eq_right (mt Set.mem_Ici.mpr hx)])
      (fun x (hx : 0 ≤ x) ↦ by rw [exponentialPDFReal_eq, ite_eq_left hx]; positivity)
      fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ ?_
    dsimp only
    simp only [exponentialPDFReal_eq, hx, hy, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (r₂ * Real.exp (-(r₂ * x))) * (r₁ * Real.exp (-(r₁ * y))) =
        (r₁ * r₂) * Real.exp (-(r₂ * x + r₁ * y)) := by
      rw [neg_add, Real.exp_add]; ring
    have h2 : (r₂ * Real.exp (-(r₂ * y))) * (r₁ * Real.exp (-(r₁ * x))) =
        (r₁ * r₂) * Real.exp (-(r₂ * y + r₁ * x)) := by
      rw [neg_add, Real.exp_add]; ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_pos hr₁ hr₂).le
    nlinarith

/-- Positive-ray exponential densities `(Set.Ioi 0).indicator (exponentialPDFReal r)` satisfy
`IsLikelihoodRatioDominated` whenever `0 < r₂ ≤ r₁`, via the `(0, ∞)` log-ratio derivative
criterion `isLikelihoodRatioDominated_of_Ioi_deriv_log_nonneg`. -/
theorem isLikelihoodRatioDominated_Ioi_exponentialPDFReal {r₁ r₂ : ℝ}
    (hr₂ : 0 < r₂) (hle : r₂ ≤ r₁) :
    IsLikelihoodRatioDominated ((Set.Ioi (0 : ℝ)).indicator (exponentialPDFReal r₁))
      ((Set.Ioi (0 : ℝ)).indicator (exponentialPDFReal r₂)) := by
  have hr₁ : 0 < r₁ := hr₂.trans_le hle
  refine isLikelihoodRatioDominated_of_Ioi_deriv_log_nonneg
    (fun x hx ↦ Set.indicator_of_notMem (not_lt.mpr hx) _)
    (fun x hx ↦ Set.indicator_of_notMem (not_lt.mpr hx) _)
    (fun x hx ↦ by
      rw [Set.indicator_of_mem hx]
      exact exponentialPDFReal_pos hr₁ hx)
    (fun x hx ↦ by
      rw [Set.indicator_of_mem hx]
      exact exponentialPDFReal_pos hr₂ hx)
    fun x hx ↦ ⟨r₁ - r₂, sub_nonneg.mpr hle, ?_⟩
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.log (r₂ / r₁) + (r₁ - r₂) * y) (r₁ - r₂) x := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id x).const_mul (r₁ - r₂)).const_add (Real.log (r₂ / r₁))
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
  rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy,
    exponentialPDFReal_eq r₂ y, exponentialPDFReal_eq r₁ y,
    ite_eq_left hy.le, ite_eq_left hy.le]
  have hdiv : r₂ * Real.exp (-(r₂ * y)) / (r₁ * Real.exp (-(r₁ * y))) =
      (r₂ / r₁) * Real.exp ((r₁ - r₂) * y) := by
    rw [mul_div_mul_comm, ← Real.exp_sub, show -(r₂ * y) - -(r₁ * y) = (r₁ - r₂) * y by ring]
  rw [hdiv, Real.log_mul (div_pos hr₂ hr₁).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Positive witness: the rate-`2` exponential density is likelihood-ratio dominated by the rate-`1`
exponential density. -/
theorem isLikelihoodRatioDominated_exponentialPDFReal_two_one :
    IsLikelihoodRatioDominated (exponentialPDFReal 2) (exponentialPDFReal 1) :=
  (isLikelihoodRatioDominated_exponentialPDFReal_iff two_pos one_pos).mpr (by norm_num)

private lemma isProbabilityMeasure_withDensity_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)) :=
  (expMeasure_eq_withDensity_ofReal r) ▸ isProbabilityMeasure_expMeasure hr

/-- Positive witness: `HazardRateLe (expMeasure 2) (expMeasure 1)` via
`IsLikelihoodRatioDominated.hazardRateLe_withDensity`. -/
theorem hazardRateLe_expMeasure_two_one : HazardRateLe (expMeasure 2) (expMeasure 1) := by
  let _ := isProbabilityMeasure_withDensity_exponentialPDFReal two_pos
  let _ := isProbabilityMeasure_withDensity_exponentialPDFReal one_pos
  rw [expMeasure_eq_withDensity_ofReal 2, expMeasure_eq_withDensity_ofReal 1]
  exact isLikelihoodRatioDominated_exponentialPDFReal_two_one.hazardRateLe_withDensity
    (measurable_exponentialPDFReal 2) (measurable_exponentialPDFReal 1)

/-- Positive witness: `StochOrderLe (expMeasure 2) (expMeasure 1)` via
`IsLikelihoodRatioDominated.stochOrderLe_withDensity`. -/
theorem stochOrderLe_expMeasure_two_one : StochOrderLe (expMeasure 2) (expMeasure 1) := by
  let _ := isProbabilityMeasure_withDensity_exponentialPDFReal two_pos
  let _ := isProbabilityMeasure_withDensity_exponentialPDFReal one_pos
  rw [expMeasure_eq_withDensity_ofReal 2, expMeasure_eq_withDensity_ofReal 1]
  exact isLikelihoodRatioDominated_exponentialPDFReal_two_one.stochOrderLe_withDensity
    (measurable_exponentialPDFReal 2) (measurable_exponentialPDFReal 1)

/-- Positive witness: `MrlOrderLe (expMeasure 2) (expMeasure 1)` via
`IsLikelihoodRatioDominated.mrlOrderLe_withDensity`. -/
theorem mrlOrderLe_expMeasure_two_one : MrlOrderLe (expMeasure 2) (expMeasure 1) := by
  let _ := isProbabilityMeasure_withDensity_exponentialPDFReal two_pos
  let _ := isProbabilityMeasure_withDensity_exponentialPDFReal one_pos
  rw [expMeasure_eq_withDensity_ofReal 2, expMeasure_eq_withDensity_ofReal 1]
  exact isLikelihoodRatioDominated_exponentialPDFReal_two_one.mrlOrderLe_withDensity
    (measurable_exponentialPDFReal 2) (measurable_exponentialPDFReal 1)
    (integrable_id_expMeasure two_pos) (integrable_id_expMeasure one_pos)
    (survivalFun_expMeasure_pos one_pos 0)

private lemma continuousAt_exponentialPDFReal_of_pos {r x : ℝ} (hx : 0 < x) :
    ContinuousAt (exponentialPDFReal r) x := by
  have heq : exponentialPDFReal r =ᶠ[𝓝 x] fun y ↦ r * Real.exp (-(r * y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
    rw [exponentialPDFReal_eq, ite_eq_left hy.le]
  exact ContinuousAt.congr
    ((by fun_prop : Continuous fun y ↦ r * Real.exp (-(r * y))).continuousAt) heq.symm

/-- Positive witness: pointwise hazard-rate comparison on `(0, ∞)` for `expMeasure 2` and
`expMeasure 1`, derived via `IsLikelihoodRatioDominated.hazard_le_of_continuousAt`. -/
theorem hazard_expMeasure_one_le_two {x : ℝ} (hx : 0 < x) :
    exponentialPDFReal 1 x / survivalFun (expMeasure 1) x ≤
      exponentialPDFReal 2 x / survivalFun (expMeasure 2) x := by
  let _ := isProbabilityMeasure_withDensity_exponentialPDFReal two_pos
  let _ := isProbabilityMeasure_withDensity_exponentialPDFReal one_pos
  rw [expMeasure_eq_withDensity_ofReal 2, expMeasure_eq_withDensity_ofReal 1]
  exact isLikelihoodRatioDominated_exponentialPDFReal_two_one.hazard_le_of_continuousAt
    (measurable_exponentialPDFReal 2) (measurable_exponentialPDFReal 1)
    (continuousAt_exponentialPDFReal_of_pos hx) (continuousAt_exponentialPDFReal_of_pos hx)
    (survivalFun_expMeasure_pos two_pos x) (survivalFun_expMeasure_pos one_pos x)

/-- Negative witness: the rate-`1` exponential density is not likelihood-ratio dominated by the
rate-`2` exponential density. -/
theorem not_isLikelihoodRatioDominated_exponentialPDFReal_one_two :
    ¬ IsLikelihoodRatioDominated (exponentialPDFReal 1) (exponentialPDFReal 2) := by
  rw [isLikelihoodRatioDominated_exponentialPDFReal_iff one_pos two_pos]
  norm_num

/-- Negative witness: `expMeasure 1` is not hazard-rate dominated by `expMeasure 2`. -/
theorem not_hazardRateLe_expMeasure_one_two : ¬ HazardRateLe (expMeasure 1) (expMeasure 2) := by
  rw [hazardRateLe_expMeasure_iff one_pos two_pos]
  norm_num

end ExponentialWitnesses

end ProbabilityTheory
