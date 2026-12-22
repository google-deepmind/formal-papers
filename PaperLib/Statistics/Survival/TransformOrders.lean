/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Survival.ConvexTransformOrder
public import PaperLib.Statistics.Survival.ReversedHazard

import PaperLib.Statistics.Survival.LikelihoodRatio
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Exponential.Quantile

/-!
# Reversed Hazard-Rate, Convex Transform, and Dispersive-Order Extensions

Extensions of the division-free reversed hazard-rate order (`RevHazardRateLe`, from
`PaperLib.Statistics.Survival.ReversedHazard`), Van Zwet's convex transform order
(`ConvexTransformLe`, from `PaperLib.Statistics.Survival.ConvexTransformOrder`), and the
dispersive order (`DispersiveLe`, from `PaperLib.Statistics.Survival.Orderings`): CDF-ratio
criteria on arbitrary support sets and `(0, ∞)`, pointwise reversed hazard-rate inequalities at
density continuity points, quantile-composition and location-scale criteria for
`ConvexTransformLe`, Shaked--Shanthikumar dispersive-order bridges, and concrete exponential,
uniform, and log-logistic witnesses. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `ProbabilityTheory.RevHazardRateLe.monotoneOn_div`,
  `ProbabilityTheory.revHazardRateLe_iff_monotoneOn_div_of_support`,
  `ProbabilityTheory.revHazardRateLe_iff_monotone_div`,
  `ProbabilityTheory.revHazardRateLe_of_Ioi_monotoneOn_div`: cumulative-distribution ratio
  characterizations of `RevHazardRateLe` on support sets, `ℝ`, and `(0, ∞)`.
- `ProbabilityTheory.IsLikelihoodRatioDominated.revHazardRateLe_withDensity`,
  `ProbabilityTheory.RevHazardRateLe.revHazard_le_of_continuousAt`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.revHazard_le_of_continuousAt`: Lebesgue-density
  bridge from `IsLikelihoodRatioDominated` and pointwise reversed hazard-rate comparisons
  `f x / cdf μ x ≤ g x / cdf ν x` at continuity points.
- `ProbabilityTheory.convexTransformLe_iff_convexOn_comp`,
  `ProbabilityTheory.convexTransformLe_map_mul_left`,
  `ProbabilityTheory.convexTransformLe_map_mul_right`,
  `ProbabilityTheory.convexTransformLe_map_add_left`,
  `ProbabilityTheory.convexTransformLe_map_add_right`: explicit quantile-composition criterion and
  location-scale invariance of `ConvexTransformLe`.
- `ProbabilityTheory.dispersiveLe_of_monotoneOn_comp_sub`,
  `ProbabilityTheory.dispersiveLe_of_noAtoms_monotoneOn_comp_sub`,
  `ProbabilityTheory.dispersiveLe_iff_monotoneOn_comp_sub`,
  `ProbabilityTheory.dispersiveLe_of_convexTransformLe_of_stochOrderLe`: bridges to `DispersiveLe`.
- `ProbabilityTheory.revHazardRateLe_expMeasure_two_one`,
  `ProbabilityTheory.not_revHazardRateLe_expMeasure_one_two`,
  `ProbabilityTheory.revHazard_expMeasure_two_le_one`,
  `ProbabilityTheory.revHazardRateLe_logLogisticMeasure_of_le`,
  `ProbabilityTheory.convexTransformLe_expMeasure`,
  `ProbabilityTheory.dispersiveLe_uniform_exp`,
  `ProbabilityTheory.convexTransformLe_logLogisticMeasure_iff`,
  `ProbabilityTheory.convexTransformLe_logLogisticMeasure_two_one`,
  `ProbabilityTheory.not_convexTransformLe_logLogisticMeasure_one_two`: exponential, uniform, and
  log-logistic positive and negative witnesses.

## References

- M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007,
  `doi:10.1007/978-0-387-34675-5`.
- F. Belzunce, C. Martínez-Riquelme, and J. Mulero, *An Introduction to Stochastic Orders*,
  Academic Press, 2016, `doi:10.1016/c2014-0-04775-2`.
- W. R. van Zwet, *Convex Transformations of Random Variables*, Mathematical Centre Tracts 7,
  Mathematisch Centrum, Amsterdam, 1964.
- H. W. Block, T. H. Savits, and H. Singh, *The Reversed Hazard Rate Function*, Probability in the
  Engineering and Informational Sciences **12** (1998), no. 1, 69–90,
  `doi:10.1017/s0269964800005064`.
* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic orders and shape
  properties for a new distorted proportional odds model*, arXiv:2411.03828 (2025) (source
  licensed under CC BY 4.0).

## Tags

survival analysis, reversed hazard rate order, convex transform order, dispersive order,
likelihood ratio dominance
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Reversed hazard-rate order ratio criteria and pointwise inequalities -/

section RevHazardRateOrder

/-- Forward CDF-ratio monotonicity on any set where `0 < cdf μ t`. -/
theorem RevHazardRateLe.monotoneOn_div {μ ν : Measure ℝ} (h : RevHazardRateLe μ ν)
    (S : Set ℝ) (hμ : ∀ t ∈ S, 0 < cdf μ t) :
    MonotoneOn (fun t ↦ cdf ν t / cdf μ t) S :=
  (revHazardRateLe_iff_monotoneOn_div.mp h).2.mono hμ

/-- Support-set CDF-ratio characterization of `RevHazardRateLe`: if `cdf μ` and `cdf ν`
vanish outside `S` and `0 < cdf μ` on `S`, then `RevHazardRateLe μ ν` holds iff
`t ↦ cdf ν t / cdf μ t` is monotone on `S`. -/
theorem revHazardRateLe_iff_monotoneOn_div_of_support {μ ν : Measure ℝ} {S : Set ℝ}
    (hμ0 : ∀ t ∉ S, cdf μ t = 0) (hν0 : ∀ t ∉ S, cdf ν t = 0)
    (hμ : ∀ t ∈ S, 0 < cdf μ t) :
    RevHazardRateLe μ ν ↔ MonotoneOn (fun t ↦ cdf ν t / cdf μ t) S := by
  refine ⟨fun h ↦ h.monotoneOn_div S hμ, fun hmono ↦ revHazardRateLe_iff.mpr fun s t hst ↦ ?_⟩
  by_cases hs : s ∈ S
  · have hμt : 0 < cdf μ t := (hμ s hs).trans_le (monotone_cdf μ hst)
    have ht : t ∈ S := by
      by_contra ht'
      exact hμt.ne' (hμ0 t ht')
    rw [mul_comm (cdf μ t), mul_comm (cdf μ s)]
    exact (div_le_div_iff₀ (hμ s hs) hμt).mp (hmono hs ht hst)
  · rw [hν0 s hs, mul_zero]
    exact mul_nonneg (cdf_nonneg μ s) (cdf_nonneg ν t)

/-- Global CDF-ratio characterization of `RevHazardRateLe` when `cdf μ` is strictly
positive everywhere on `ℝ`. -/
theorem revHazardRateLe_iff_monotone_div {μ ν : Measure ℝ}
    (hμ : ∀ t : ℝ, 0 < cdf μ t) :
    RevHazardRateLe μ ν ↔ Monotone (fun t ↦ cdf ν t / cdf μ t) := by
  rw [← monotoneOn_univ]
  exact revHazardRateLe_iff_monotoneOn_div_of_support
    (fun _ h ↦ (h (mem_univ _)).elim) (fun _ h ↦ (h (mem_univ _)).elim)
    (fun t _ ↦ hμ t)

/-- Positive-ray CDF-ratio criterion for `RevHazardRateLe`: if `ν (Iic 0) = 0`,
`0 < cdf μ t` on `Ioi 0`, and `t ↦ cdf ν t / cdf μ t` is monotone on `Ioi 0`,
then `RevHazardRateLe μ ν`. -/
theorem revHazardRateLe_of_Ioi_monotoneOn_div {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0)
    (hμ_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < cdf μ t)
    (hmono : MonotoneOn (fun t ↦ cdf ν t / cdf μ t) (Set.Ioi 0)) :
    RevHazardRateLe μ ν := by
  rw [revHazardRateLe_iff]
  intro s t hst
  rcases le_or_gt s 0 with hs | hs
  · have hνs : cdf ν s = 0 := by
      rw [cdf_eq_real, measureReal_def, measure_mono_null (Set.Iic_subset_Iic.mpr hs) hν0,
        ENNReal.toReal_zero]
    rw [hνs, mul_zero]
    exact mul_nonneg (cdf_nonneg μ s) (cdf_nonneg ν t)
  · have ht : t ∈ Set.Ioi (0 : ℝ) := hs.trans_le hst
    rw [mul_comm (cdf μ t), mul_comm (cdf μ s)]
    exact (div_le_div_iff₀ (hμ_pos s hs) (hμ_pos t ht)).mp (hmono hs ht hst)

/-- **Likelihood-ratio dominance implies reversed hazard-rate order (Lebesgue density form).** If
measurable functions `f, g : ℝ → ℝ` satisfy `IsLikelihoodRatioDominated f g` and define Lebesgue
probability measures `μ = volume.withDensity (ENNReal.ofReal ∘ f)` and
`ν = volume.withDensity (ENNReal.ofReal ∘ g)`, then `RevHazardRateLe μ ν`. -/
theorem IsLikelihoodRatioDominated.revHazardRateLe_withDensity
    {f g : ℝ → ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    RevHazardRateLe (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  revHazardRateLe_of_isLikelihoodRatioDominated rfl rfl hf.aemeasurable hg.aemeasurable hlr

/-- **Pointwise reversed hazard-rate inequality from `RevHazardRateLe`.** If `μ` and `ν`
are Lebesgue probability measures with measurable nonnegative densities `f` and `g` satisfying
`RevHazardRateLe μ ν`, then at any `x` where `f` and `g` are continuous and `0 < cdf μ x`,
`0 < cdf ν x`, one has `f x / cdf μ x ≤ g x / cdf ν x`. -/
theorem RevHazardRateLe.revHazard_le_of_continuousAt {f g : ℝ → ℝ}
    (hrh : RevHazardRateLe (volume.withDensity fun y ↦ ENNReal.ofReal (f y))
      (volume.withDensity fun y ↦ ENNReal.ofReal (g y)))
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y))]
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g y))]
    (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
    {x : ℝ} (hfx : ContinuousAt f x) (hgx : ContinuousAt g x)
    (hμx : 0 < cdf (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x)
    (hνx : 0 < cdf (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x) :
    f x / cdf (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x ≤
      g x / cdf (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x := by
  set μ : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (f y)
  set ν : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (g y)
  have hcdf_μ : HasDerivAt (cdf μ) (f x) x :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity rfl hf.aemeasurable
      (ae_of_all _ hf_nn) hfx
  have hcdf_ν : HasDerivAt (cdf ν) (g x) x :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity rfl hg.aemeasurable
      (ae_of_all _ hg_nn) hgx
  set φ : ℝ → ℝ := fun t ↦ cdf ν t / cdf μ t
  have hφ : HasDerivAt φ ((g x * cdf μ x - cdf ν x * f x) / (cdf μ x) ^ 2) x :=
    hcdf_ν.fun_div hcdf_μ hμx.ne'
  have hslope : Tendsto (slope φ x) (𝓝[>] x)
      (𝓝 ((g x * cdf μ x - cdf ν x * f x) / (cdf μ x) ^ 2)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hφ).2
  have hnonneg_ev : ∀ᶠ t in 𝓝[>] x, 0 ≤ slope φ x t := by
    filter_upwards [eventually_mem_nhdsWithin] with t (hxt : x < t)
    have hμt : 0 < cdf μ t := hμx.trans_le (monotone_cdf μ hxt.le)
    have hdiv : cdf ν x / cdf μ x ≤ cdf ν t / cdf μ t :=
      (div_le_div_iff₀ hμx hμt).mpr (by
        rw [mul_comm (cdf ν x), mul_comm (cdf ν t)]
        exact (revHazardRateLe_iff.mp hrh) hxt.le)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hdiv) (sub_pos.mpr hxt).le
  have hd_nonneg : 0 ≤ (g x * cdf μ x - cdf ν x * f x) / (cdf μ x) ^ 2 :=
    ge_of_tendsto hslope hnonneg_ev
  have hmul : 0 ≤ g x * cdf μ x - cdf ν x * f x := by
    have h0 := mul_le_mul_of_nonneg_right hd_nonneg (sq_nonneg (cdf μ x))
    rwa [zero_mul, div_mul_cancel₀ _ (sq_pos_of_pos hμx).ne'] at h0
  exact (div_le_div_iff₀ hμx hνx).mpr (by linarith)

/-- **Pointwise reversed hazard-rate inequality from likelihood-ratio dominance.** If measurable
densities `f, g : ℝ → ℝ` satisfy `IsLikelihoodRatioDominated f g` and define Lebesgue probability
measures `μ = volume.withDensity (ENNReal.ofReal ∘ f)` and
`ν = volume.withDensity (ENNReal.ofReal ∘ g)`, then at every continuity point `x` of `f` and `g`
with `0 < cdf μ x` and `0 < cdf ν x`, one has `f x / cdf μ x ≤ g x / cdf ν x`. -/
theorem IsLikelihoodRatioDominated.revHazard_le_of_continuousAt
    {f g : ℝ → ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y))]
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (g y))]
    {x : ℝ} (hfx : ContinuousAt f x) (hgx : ContinuousAt g x)
    (hμx : 0 < cdf (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x)
    (hνx : 0 < cdf (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x) :
    f x / cdf (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x ≤
      g x / cdf (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x :=
  (hlr.revHazardRateLe_withDensity hf hg).revHazard_le_of_continuousAt
    hf hg hlr.nonneg_left hlr.nonneg_right hfx hgx hμx hνx

end RevHazardRateOrder

/-! ### Convex transform criteria, location-scale invariance, and dispersive bridges -/

section ConvexTransformAndDispersive

/-- Explicit quantile-composition criterion: if `q : ℝ → ℝ` agrees with `ν.quantile` on
`Set.Ioo 0 1`, then `ConvexTransformLe μ ν` holds iff `q ∘ cdf μ` is convex on
`openSupportIoo μ`. -/
theorem convexTransformLe_iff_convexOn_comp {μ ν : Measure ℝ} {q : ℝ → ℝ}
    (hq : ∀ u ∈ Set.Ioo 0 1, ν.quantile u = q u) :
    ConvexTransformLe μ ν ↔ ConvexOn ℝ (openSupportIoo μ) (q ∘ cdf μ) := by
  rw [convexTransformLe_iff]
  exact ⟨fun h ↦ h.congr fun x hx ↦ hq _ (mem_openSupportIoo_iff.mp hx),
    fun h ↦ h.congr fun x hx ↦ (hq _ (mem_openSupportIoo_iff.mp hx)).symm⟩

/-- Positive left scaling invariance of `ConvexTransformLe`. -/
theorem convexTransformLe_map_mul_left {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) :
    ConvexTransformLe (μ.map (c * ·)) ν ↔ ConvexTransformLe μ ν :=
  (convexTransformLe_congr_left_iff
    (samePosAffineType_iff.mpr ⟨c, hc, 0, by simp only [zero_add]⟩)).symm

/-- Positive right scaling invariance of `ConvexTransformLe`. -/
theorem convexTransformLe_map_mul_right {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 < c) :
    ConvexTransformLe μ (ν.map (c * ·)) ↔ ConvexTransformLe μ ν :=
  (convexTransformLe_congr_right_iff
    (samePosAffineType_iff.mpr ⟨c, hc, 0, by simp only [zero_add]⟩)).symm

/-- Left translation invariance of `ConvexTransformLe`. -/
theorem convexTransformLe_map_add_left {μ ν : Measure ℝ} [IsProbabilityMeasure μ] (a : ℝ) :
    ConvexTransformLe (μ.map (a + ·)) ν ↔ ConvexTransformLe μ ν :=
  (convexTransformLe_congr_left_iff
    (samePosAffineType_iff.mpr ⟨1, one_pos, a, by simp only [one_mul]⟩)).symm

/-- Right translation invariance of `ConvexTransformLe`. -/
theorem convexTransformLe_map_add_right {μ ν : Measure ℝ} [IsProbabilityMeasure ν] (b : ℝ) :
    ConvexTransformLe μ (ν.map (b + ·)) ↔ ConvexTransformLe μ ν :=
  (convexTransformLe_congr_right_iff
    (samePosAffineType_iff.mpr ⟨1, one_pos, b, by simp only [one_mul]⟩)).symm

/-- **Dispersive order from monotonicity of `x ↦ ν.quantile (cdf μ x) - x`.** If `cdf μ` is
continuous and `x ↦ ν.quantile (cdf μ x) - x` is monotone nondecreasing on
`openSupportIoo μ`, then `DispersiveLe μ ν`. -/
theorem dispersiveLe_of_monotoneOn_comp_sub {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ))
    (hmono : MonotoneOn (fun x ↦ ν.quantile (cdf μ x) - x) (openSupportIoo μ)) :
    DispersiveLe μ ν := by
  rw [dispersiveLe_iff]
  intro p q hp hpq hq
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp, hpq.trans hq⟩
  have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.trans hpq, hq⟩
  set x₁ : ℝ := μ.quantile p
  set x₂ : ℝ := μ.quantile q
  have hcdf₁ : cdf μ x₁ = p := Measure.cdf_quantile μ hμ hp_mem.1 hp_mem.2
  have hcdf₂ : cdf μ x₂ = q := Measure.cdf_quantile μ hμ hq_mem.1 hq_mem.2
  have hx₁ : x₁ ∈ openSupportIoo μ := quantile_mem_openSupportIoo hμ hp_mem
  have hx₂ : x₂ ∈ openSupportIoo μ := quantile_mem_openSupportIoo hμ hq_mem
  have hx₁₂ : x₁ ≤ x₂ := Measure.monotoneOn_quantile μ hp_mem hq_mem hpq.le
  have hstep := hmono hx₁ hx₂ hx₁₂
  dsimp only at hstep
  rw [hcdf₁, hcdf₂] at hstep
  change x₂ - x₁ ≤ ν.quantile q - ν.quantile p
  linarith

/-- Atomless probability-measure form of `dispersiveLe_of_monotoneOn_comp_sub`. -/
theorem dispersiveLe_of_noAtoms_monotoneOn_comp_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hmono : MonotoneOn (fun x ↦ ν.quantile (cdf μ x) - x) (openSupportIoo μ)) :
    DispersiveLe μ ν :=
  dispersiveLe_of_monotoneOn_comp_sub (Measure.continuous_cdf_of_noAtoms μ) hmono

/-- Equivalence between `DispersiveLe μ ν` and monotonicity of `x ↦ ν.quantile (cdf μ x) - x`
on `openSupportIoo μ` when `cdf μ` is continuous and strictly increasing on `openSupportIoo μ`. -/
theorem dispersiveLe_iff_monotoneOn_comp_sub {μ ν : Measure ℝ}
    (hμ : Continuous (cdf μ))
    (hstrict : StrictMonoOn (cdf μ) (openSupportIoo μ)) :
    DispersiveLe μ ν ↔
      MonotoneOn (fun x ↦ ν.quantile (cdf μ x) - x) (openSupportIoo μ) := by
  refine ⟨fun hdis x₁ hx₁ x₂ hx₂ hx₁₂ ↦ ?_, dispersiveLe_of_monotoneOn_comp_sub hμ⟩
  rw [dispersiveLe_iff] at hdis
  rcases hx₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hpq : cdf μ x₁ < cdf μ x₂ := hstrict hx₁ hx₂ hlt
    have hq₁ : μ.quantile (cdf μ x₁) = x₁ := Measure.quantile_cdf μ
      (openSupportIoo_eq_preimage_Ioo μ ▸ hstrict) (mem_openSupportIoo_iff.mp hx₁)
    have hq₂ : μ.quantile (cdf μ x₂) = x₂ := Measure.quantile_cdf μ
      (openSupportIoo_eq_preimage_Ioo μ ▸ hstrict) (mem_openSupportIoo_iff.mp hx₂)
    have hx₁' := mem_openSupportIoo_iff.mp hx₁
    have hx₂' := mem_openSupportIoo_iff.mp hx₂
    have hle := hdis hx₁'.1 hpq hx₂'.2
    rw [hq₁, hq₂] at hle
    dsimp only
    linarith

/-- **Shaked--Shanthikumar bridge from convex transform order and usual stochastic dominance to
dispersive order.** For continuous distributions supported above `a` with `cdf μ a = 0`,
`0 < cdf μ x` on `(a, ∞)`, `cdf ν` strictly increasing on `openSupportIoo ν`, and
`ν.quantile (cdf μ x) → a` as `x → a⁺`, `ConvexTransformLe μ ν` and `StochOrderLe μ ν` imply
`DispersiveLe μ ν`. -/
theorem dispersiveLe_of_convexTransformLe_of_stochOrderLe {μ ν : Measure ℝ} {a : ℝ}
    (hμ_cont : Continuous (cdf μ)) (hν_cont : Continuous (cdf ν))
    (hν_strict : StrictMonoOn (cdf ν) (openSupportIoo ν))
    (hμa : cdf μ a = 0) (hμ_pos : ∀ x : ℝ, a < x → 0 < cdf μ x)
    (hlim : Tendsto (fun x ↦ ν.quantile (cdf μ x)) (𝓝[>] a) (𝓝 a))
    (hconv : ConvexTransformLe μ ν) (hst : StochOrderLe μ ν) :
    DispersiveLe μ ν := by
  refine dispersiveLe_of_monotoneOn_comp_sub hμ_cont fun x hx y hy hxy ↦ ?_
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · -- Step 1: Show `a < x` and `x ≤ ν.quantile (cdf μ x)` from stochastic dominance.
    set φ : ℝ → ℝ := fun t ↦ ν.quantile (cdf μ t)
    have hx' := mem_openSupportIoo_iff.mp hx
    have hax : a < x := by
      by_contra hxa
      have hle0 : cdf μ x ≤ 0 := hμa ▸ monotone_cdf μ (not_lt.mp hxa)
      exact hx'.1.not_ge hle0
    have hx_le : x ≤ φ x := by
      have hlt_iff := Measure.quantile_lt_iff ν hν_cont
        (openSupportIoo_eq_preimage_Ioo ν ▸ hν_strict) hx'.1 hx'.2 (x := x)
      exact not_lt.mp (hlt_iff.not.mpr (not_lt.mpr (stochOrderLe_iff_cdf_le.mp hst x)))
    -- Step 2: Bound secant slopes from `(a, x)` against `(φ y - φ x) / (y - x)`.
    have hslope_le : ∀ z ∈ Set.Ioo a x,
        (x - φ z) / (x - z) ≤ (φ y - φ x) / (y - x) := by
      intro z hz
      have hz_dom : z ∈ openSupportIoo μ :=
        mem_openSupportIoo_iff.mpr ⟨hμ_pos z hz.1, (monotone_cdf μ hz.2.le).trans_lt hx'.2⟩
      have hsec := (convexTransformLe_iff.mp hconv).slope_mono_adjacent hz_dom hy hz.2 hlt
      have hnum : (x - φ z) / (x - z) ≤ (φ x - φ z) / (x - z) :=
        div_le_div_of_nonneg_right (sub_le_sub_right hx_le (φ z)) (sub_pos.mpr hz.2).le
      exact hnum.trans hsec
    -- Step 3: Pass to the right-hand limit `z → a⁺` to obtain slope `≥ 1`.
    have htend : Tendsto (fun z ↦ (x - φ z) / (x - z)) (𝓝[>] a) (𝓝 1) := by
      have hnum : Tendsto (fun z ↦ x - φ z) (𝓝[>] a) (𝓝 (x - a)) :=
        tendsto_const_nhds.sub hlim
      have hden : Tendsto (fun z ↦ x - z) (𝓝[>] a) (𝓝 (x - a)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      have hdiv := hnum.div hden (sub_pos.mpr hax).ne'
      rwa [div_self (sub_pos.mpr hax).ne'] at hdiv
    have hone_le : 1 ≤ (φ y - φ x) / (y - x) := by
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hax] with z hz
      exact hslope_le z hz
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have hsub : y - x ≤ φ y - φ x := by
      have hmul := mul_le_mul_of_nonneg_right hone_le hyx.le
      rwa [one_mul, div_mul_cancel₀ _ hyx.ne'] at hmul
    dsimp only
    linarith

end ConvexTransformAndDispersive

/-! ### Exponential, uniform, and log-logistic witnesses -/

section ConcreteWitnesses

private lemma expMeasure_eq_withDensity_ofReal' (r : ℝ) :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := rfl

private lemma isProbabilityMeasure_withDensity_exp {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)) :=
  (expMeasure_eq_withDensity_ofReal' r) ▸ isProbabilityMeasure_expMeasure hr

private lemma cdf_expMeasure_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < cdf (expMeasure r) x := by
  rw [cdf_expMeasure_eq hr, ite_eq_left hx.le, sub_pos, Real.exp_lt_one_iff]
  nlinarith

private lemma continuousAt_exponentialPDFReal' {r x : ℝ} (hx : 0 < x) :
    ContinuousAt (exponentialPDFReal r) x := by
  have heq : exponentialPDFReal r =ᶠ[𝓝 x] fun y ↦ r * Real.exp (-(r * y)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y (hy : 0 < y)
    rw [exponentialPDFReal, gammaPDFReal]
    simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
      ite_eq_left hy.le]
  exact ContinuousAt.congr
    ((by fun_prop : Continuous fun y ↦ r * Real.exp (-(r * y))).continuousAt) heq.symm

/-- **Exact exponential reversed hazard-rate characterization:** for positive rates `r₁, r₂`,
`RevHazardRateLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁`. -/
private theorem revHazardRateLe_expMeasure_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    RevHazardRateLe (expMeasure r₁) (expMeasure r₂) ↔ r₂ ≤ r₁ := by
  let _ := isProbabilityMeasure_expMeasure hr₁
  let _ := isProbabilityMeasure_expMeasure hr₂
  refine ⟨fun h ↦ (stochOrderLe_expMeasure_iff hr₁ hr₂).mp (stochOrderLe_of_revHazardRateLe h),
    fun hle ↦ ?_⟩
  let _ := isProbabilityMeasure_withDensity_exp hr₁
  let _ := isProbabilityMeasure_withDensity_exp hr₂
  rw [expMeasure_eq_withDensity_ofReal' r₁, expMeasure_eq_withDensity_ofReal' r₂]
  exact ((isLikelihoodRatioDominated_exponentialPDFReal_iff hr₁ hr₂).mpr
    hle).revHazardRateLe_withDensity
    (measurable_exponentialPDFReal r₁) (measurable_exponentialPDFReal r₂)

/-- Positive witness: `RevHazardRateLe (expMeasure 2) (expMeasure 1)`. -/
theorem revHazardRateLe_expMeasure_two_one :
    RevHazardRateLe (expMeasure 2) (expMeasure 1) :=
  (revHazardRateLe_expMeasure_iff two_pos one_pos).mpr (by norm_num)

/-- Negative witness: `¬ RevHazardRateLe (expMeasure 1) (expMeasure 2)`. -/
theorem not_revHazardRateLe_expMeasure_one_two :
    ¬ RevHazardRateLe (expMeasure 1) (expMeasure 2) := by
  rw [revHazardRateLe_expMeasure_iff one_pos two_pos]
  norm_num

/-- Positive witness: pointwise reversed hazard-rate comparison on `(0, ∞)` for `expMeasure 2`
and `expMeasure 1`. -/
theorem revHazard_expMeasure_two_le_one {x : ℝ} (hx : 0 < x) :
    exponentialPDFReal 2 x / cdf (expMeasure 2) x ≤
      exponentialPDFReal 1 x / cdf (expMeasure 1) x := by
  let _ := isProbabilityMeasure_withDensity_exp two_pos
  let _ := isProbabilityMeasure_withDensity_exp one_pos
  rw [expMeasure_eq_withDensity_ofReal' 2, expMeasure_eq_withDensity_ofReal' 1]
  exact (isLikelihoodRatioDominated_exponentialPDFReal_two_one).revHazard_le_of_continuousAt
    (measurable_exponentialPDFReal 2) (measurable_exponentialPDFReal 1)
    (continuousAt_exponentialPDFReal' hx) (continuousAt_exponentialPDFReal' hx)
    (cdf_expMeasure_pos two_pos hx) (cdf_expMeasure_pos one_pos hx)

/-- Positive witness: for any `0 < a₁ ≤ a₂` and `0 < b`,
`RevHazardRateLe (logLogisticMeasure a₁ b) (logLogisticMeasure a₂ b)`. -/
theorem revHazardRateLe_logLogisticMeasure_of_le {a₁ a₂ b : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb : 0 < b) (ha : a₁ ≤ a₂) :
    RevHazardRateLe (TauCeti.Probability.logLogisticMeasure a₁ b)
      (TauCeti.Probability.logLogisticMeasure a₂ b) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure ha₂ hb
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < cdf (TauCeti.Probability.logLogisticMeasure a₁ b) t := by
    intro t (ht : 0 < t)
    rw [TauCeti.Probability.cdf_logLogisticMeasure_eq ha₁ hb t, ite_eq_right ht.not_ge]
    positivity
  refine revHazardRateLe_of_Ioi_monotoneOn_div
    (TauCeti.Probability.logLogisticMeasure_Iic_zero a₂ b) hpos ?_
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  dsimp only
  rw [TauCeti.Probability.cdf_logLogisticMeasure_eq ha₂ hb s,
    TauCeti.Probability.cdf_logLogisticMeasure_eq ha₁ hb s,
    TauCeti.Probability.cdf_logLogisticMeasure_eq ha₂ hb t,
    TauCeti.Probability.cdf_logLogisticMeasure_eq ha₁ hb t,
    ite_eq_right hs.not_ge, ite_eq_right hs.not_ge,
    ite_eq_right ht.not_ge, ite_eq_right ht.not_ge]
  rw [inv_div_inv, inv_div_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  set A : ℝ := (s / a₁) ^ (-b)
  set B : ℝ := (t / a₂) ^ (-b)
  set C : ℝ := (t / a₁) ^ (-b)
  set D : ℝ := (s / a₂) ^ (-b)
  have hmul_eq : A * B = C * D := by
    dsimp only [A, B, C, D]
    rw [← Real.mul_rpow (div_pos hs ha₁).le (div_pos ht ha₂).le,
      ← Real.mul_rpow (div_pos ht ha₁).le (div_pos hs ha₂).le]
    congr 1; ring
  have hAD : A ≤ D :=
    Real.rpow_le_rpow_of_nonpos (div_pos hs ha₂)
      ((div_le_div_iff₀ ha₂ ha₁).mpr (mul_le_mul_of_nonneg_left ha hs.le))
      (neg_nonpos.mpr hb.le)
  have hts_le : (t / s) ^ (-b) ≤ 1 := by
    rw [Real.rpow_neg (div_pos ht hs).le, inv_le_one_iff₀]
    exact Or.inr (Real.one_le_rpow ((one_le_div hs).mpr hst) hb.le)
  have hC : C = A * (t / s) ^ (-b) := by
    dsimp only [A, C]
    rw [← Real.mul_rpow (div_pos hs ha₁).le (div_pos ht hs).le]
    congr 1; field_simp
  have hB : B = D * (t / s) ^ (-b) := by
    dsimp only [B, D]
    rw [← Real.mul_rpow (div_pos hs ha₂).le (div_pos ht hs).le]
    congr 1; field_simp
  have hprod_nonneg : 0 ≤ (D - A) * (1 - (t / s) ^ (-b)) :=
    mul_nonneg (sub_nonneg.mpr hAD) (sub_nonneg.mpr hts_le)
  nlinarith [hmul_eq, hC, hB, hprod_nonneg]

/-- Positive witness: all positive-rate exponential laws are `ConvexTransformLe`-equivalent. -/
theorem convexTransformLe_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ConvexTransformLe (expMeasure r₁) (expMeasure r₂) := by
  rw [convexTransformLe_iff_convexOn_comp
      (fun u hu ↦ TauCeti.Probability.quantile_expMeasure hr₂ hu),
    openSupportIoo_expMeasure hr₁]
  have hlin : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (r₁ / r₂) * x) :=
    (convexOn_id (convex_Ioi 0)).smul (div_pos hr₁ hr₂).le
  refine hlin.congr fun x (hx : 0 < x) ↦ ?_
  dsimp only [Function.comp_apply]
  rw [cdf_expMeasure_eq hr₁, ite_eq_left hx.le, sub_sub_cancel, Real.log_exp]
  ring

/-- Positive witness: `DispersiveLe (uniformMeasure 0 1) (expMeasure 1)` via
`dispersiveLe_of_monotoneOn_comp_sub`. -/
theorem dispersiveLe_uniform_exp :
    DispersiveLe (TauCeti.Probability.uniformMeasure 0 1) (expMeasure 1) := by
  have hcdf_eq : cdf (TauCeti.Probability.uniformMeasure 0 1) =
      fun x : ℝ ↦ max 0 (min 1 x) := by
    ext x
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    split_ifs with h0 h1
    · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]
    · rw [min_eq_left h1, max_eq_right zero_le_one]
    · have hx0 : 0 ≤ x := (not_le.mp h0).le
      have hx1 : x ≤ 1 := (not_le.mp h1).le
      rw [min_eq_right hx1, max_eq_right hx0]
      simp only [sub_zero, div_one]
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) := by
    rw [hcdf_eq]
    exact continuous_const.max (continuous_const.min continuous_id)
  refine dispersiveLe_of_monotoneOn_comp_sub hcont ?_
  rw [openSupportIoo_uniformMeasure zero_lt_one]
  intro x hx y hy hxy
  dsimp only
  have hcx : cdf (TauCeti.Probability.uniformMeasure 0 1) x = x := by
    rw [hcdf_eq]; dsimp only; rw [min_eq_right hx.2.le, max_eq_right hx.1.le]
  have hcy : cdf (TauCeti.Probability.uniformMeasure 0 1) y = y := by
    rw [hcdf_eq]; dsimp only; rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
  rw [hcx, hcy, TauCeti.Probability.quantile_expMeasure one_pos hx,
    TauCeti.Probability.quantile_expMeasure one_pos hy, div_one, div_one]
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hexp : (1 - y) / (1 - x) ≤ Real.exp (-((y - x) / (1 - x))) := by
    have h1 : (1 - y) / (1 - x) = -((y - x) / (1 - x)) + 1 := by field_simp; ring
    rw [h1]
    exact Real.add_one_le_exp (-((y - x) / (1 - x)))
  have hlog : (y - x) / (1 - x) ≤ -Real.log ((1 - y) / (1 - x)) := by
    have hle := Real.log_le_log (div_pos h1y h1x) hexp
    rw [Real.log_exp] at hle
    linarith
  have hdiv : y - x ≤ (y - x) / (1 - x) :=
    le_div_self (sub_nonneg.mpr hxy) h1x (by linarith [hx.1])
  rw [Real.log_div h1y.ne' h1x.ne'] at hlog
  linarith

/-- **Exact log-logistic convex transform characterization:** for positive scale and shape
parameters `a₁, b₁, a₂, b₂`, `ConvexTransformLe (logLogisticMeasure a₁ b₁)
(logLogisticMeasure a₂ b₂) ↔ b₂ ≤ b₁`. -/
theorem convexTransformLe_logLogisticMeasure_iff {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    ConvexTransformLe (TauCeti.Probability.logLogisticMeasure a₁ b₁)
      (TauCeti.Probability.logLogisticMeasure a₂ b₂) ↔ b₂ ≤ b₁ :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦
      not_convexTransformLe_logLogisticMeasure_of_lt hb₁ hlt ha₂ ha₁ h,
    fun hle ↦ convexTransformLe_logLogisticMeasure hb₂ hle ha₁ ha₂⟩

/-- Positive witness: `ConvexTransformLe (logLogisticMeasure 1 2) (logLogisticMeasure 1 1)`. -/
theorem convexTransformLe_logLogisticMeasure_two_one :
    ConvexTransformLe (TauCeti.Probability.logLogisticMeasure 1 2)
      (TauCeti.Probability.logLogisticMeasure 1 1) :=
  convexTransformLe_logLogisticMeasure one_pos (by norm_num) one_pos one_pos

/-- Negative witness: `¬ ConvexTransformLe (logLogisticMeasure 1 1) (logLogisticMeasure 1 2)`. -/
theorem not_convexTransformLe_logLogisticMeasure_one_two :
    ¬ ConvexTransformLe (TauCeti.Probability.logLogisticMeasure 1 1)
      (TauCeti.Probability.logLogisticMeasure 1 2) :=
  not_convexTransformLe_logLogisticMeasure_of_lt one_pos (by norm_num) one_pos one_pos

end ConcreteWitnesses

end ProbabilityTheory
