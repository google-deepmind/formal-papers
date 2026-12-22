/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Geodesic

import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Quantile.Map

/-!
# One-Dimensional Quadratic Wasserstein Geometry, Monge Maps, and Population Fréchet Means

This module develops one-dimensional quadratic Wasserstein geometry on
`TauCeti.WassersteinSpace 2 ℝ` via the quantile isometry into `L²((0, 1))`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **One-dimensional displacement interpolation (`MeasureTheory.wassersteinInterp`)**: geodesic
   interpolation between two laws in `TauCeti.WassersteinSpace 2 ℝ` at parameter
   `θ ∈ [0, 1]`, with its `L²((0, 1))` affine quantile representation, geodesic characterization,
   and preservation of atomlessness (`MeasureTheory.nullSingletonClass_wassersteinInterp`).
2. **One-dimensional Monge optimal transport (`MeasureTheory.mongeTransport1D`)**: the monotone
   rearrangement `T_{μ → ν} = Q_ν ∘ F_μ` for an atomless source law `μ`, establishing monotonicity
   on `F_μ⁻¹((0, 1))`, Borel measurability, pushforward, Kantorovich optimality
   (`MeasureTheory.isKantorovichOptimalTransportMap_mongeTransport1D`), and equality with
   `MeasureTheory.wassersteinInterp`.
3. **Monotone pushforwards (`MeasureTheory.wassersteinPushforward`)**: closure of
   `TauCeti.WassersteinSpace 2 ℝ` under maps `g : ℝ → ℝ` satisfying `g - id ∈ L²(μ)`, together
   with the quantile pushforward identity `Q_{g_# μ} = g ∘ Q_μ` almost everywhere on `(0, 1)` (and
   pointwise on `(0, 1)` when `g` is monotone and continuous).
4. **Population Fréchet mean and variance (`MeasureTheory.wassersteinFrechetVariance`,
   `MeasureTheory.IsWassersteinFrechetMean`)**: equivalence with `TauCeti.IsFrechetBarycenter 2`,
   the exact orthogonal variance decomposition
   `𝔼[W₂²(ρ, ν)] = W₂²(ρ, μ₀) + 𝔼[W₂²(μ₀, ν)]` when `𝔼[Q_ν] = Q_{μ₀}` in `L²((0, 1))` (or
   pointwise almost everywhere on `(0, 1)`), and uniqueness of the population Fréchet mean.

## Main definitions

* `MeasureTheory.wassersteinInterp`: 1D quadratic Wasserstein displacement interpolation between
  two laws at parameter `θ` (clamped to `[0, 1]`).
* `MeasureTheory.mongeTransport1D`: 1D Monge optimal transport map `x ↦ ν.quantile (cdf μ x)`.
* `MeasureTheory.wassersteinPushforward`: pushforward in `TauCeti.WassersteinSpace 2 ℝ` under a
  map `g : ℝ → ℝ` with `g - id ∈ L²(μ)`.
* `MeasureTheory.wassersteinFrechetVariance`: population 2-Fréchet variance objective
  `ρ ↦ ∫ ω, dist ρ (ν ω) ^ 2 ∂P`.
* `MeasureTheory.IsWassersteinFrechetMean`: predicate characterizing population 2-Fréchet means
  in `TauCeti.WassersteinSpace 2 ℝ`.

## Main results

* `MeasureTheory.coe_wassersteinInterp`, `MeasureTheory.quantile_wassersteinInterp_ae`,
  `MeasureTheory.isGeodesicSegment_wassersteinInterp`,
  `MeasureTheory.quantileLp_wassersteinInterp`, `MeasureTheory.wassersteinInterp_zero`,
  `MeasureTheory.wassersteinInterp_one`, `MeasureTheory.nullSingletonClass_wassersteinInterp`:
  geodesic structure, affine `L²((0, 1))` quantile law, and atomlessness preservation.
* `MeasureTheory.mongeTransport1D_apply`, `MeasureTheory.monotoneOn_mongeTransport1D`,
  `MeasureTheory.monotone_mongeTransport1D_of_cdf_mem_Ioo`,
  `MeasureTheory.measurable_mongeTransport1D`, `MeasureTheory.map_mongeTransport1D_eq`,
  `MeasureTheory.isKantorovichOptimalTransportMap_mongeTransport1D`,
  `MeasureTheory.coe_wassersteinInterp_eq_map_mongeTransport1D`: monotonicity, measurability,
  pushforward, quadratic optimality, and displacement representation of the 1D Monge map.
* `MeasureTheory.hasFiniteMoment_two_map_of_sub_memLp`, `MeasureTheory.coe_wassersteinPushforward`,
  `MeasureTheory.quantile_wassersteinPushforward_ae`,
  `MeasureTheory.quantile_wassersteinPushforward_eq`,
  `MeasureTheory.quantileLp_wassersteinPushforward_ae`: monotone pushforwards in `W₂(ℝ)`.
* `MeasureTheory.measurable_iff_measurable_quantileLp`: Borel measurability into `W₂(ℝ)`
  characterized via `L²((0, 1))`.
* `MeasureTheory.wassersteinFrechetVariance_def`, `MeasureTheory.isWassersteinFrechetMean_iff`,
  `MeasureTheory.isWassersteinFrechetMean_iff_isFrechetBarycenter`,
  `MeasureTheory.wassersteinFrechetVariance_eq_dist_sq_add`,
  `MeasureTheory.isWassersteinFrechetMean_iff_eq_of_integral_quantileLp`,
  `MeasureTheory.integral_quantileLp_eq_of_ae_integral_quantile_eq`,
  `MeasureTheory.isWassersteinFrechetMean_iff_eq_of_ae_integral_quantile`: orthogonal variance
  decomposition and uniqueness of population 2-Fréchet means in `W₂(ℝ)`.

## References

* M. Agueh and G. Carlier, *Barycenters in the Wasserstein Space*, SIAM J. Math. Anal. **43**
  (2011), no. 2, 904–924, doi:10.1137/100805741.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Lectures in Mathematics ETH Zürich, Birkhäuser, Basel, 2008,
  doi:10.1007/978-3-7643-8722-8.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Progress in Nonlinear Differential Equations and Their Applications **87**,
  Birkhäuser, Cham, 2015, doi:10.1007/978-3-319-20828-2.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics **58**,
  American Mathematical Society, Providence, RI, 2003, doi:10.1090/gsm/058.
* Takuo Matsubara, Peiwen Jiang, Minh-Ngoc Tran, Wilson Ye Chen, *Wasserstein Exponential
  Smoothing for Distributional Time Series Forecasting*, arXiv:2606.05560 (2026) (source
  licensed under CC BY 4.0).

## Tags

Wasserstein space, quantile function, displacement interpolation, Monge map, Fréchet mean
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace MeasureTheory

private abbrev unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitInterval :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by simp [unitIntervalMeasure]⟩

private lemma weights_pair_sum (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i : Fin 2, (![(1 - t).toNNReal, t.toNNReal] i) = 1 := by
  ext
  simp [Fin.sum_univ_two, Real.coe_toNNReal _ (sub_nonneg.2 ht.2), Real.coe_toNNReal _ ht.1]

/-! ### 1. One-Dimensional Wasserstein Displacement Interpolation -/

/-- One-dimensional quadratic Wasserstein displacement interpolation between `μ` and `ν` at
parameter `θ` (clamped to `[0, 1]`), defined as the quantile barycenter with weights `1 - θ` and
`θ`. For `θ ∈ [0, 1]`, this traces the unique constant-speed geodesic in
`TauCeti.WassersteinSpace 2 ℝ` from `μ` to `ν`. -/
def wassersteinInterp (μ ν : TauCeti.WassersteinSpace 2 ℝ) (θ : ℝ) :
    TauCeti.WassersteinSpace 2 ℝ :=
  let t : ℝ := projIcc 0 1 zero_le_one θ
  let m₀ : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₁ : Measure ℝ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  let β : Measure ℝ := TauCeti.quantileBarycenter ![(1 - t).toNNReal, t.toNNReal] ![m₀, m₁]
  have ht : t ∈ Icc (0 : ℝ) 1 := Subtype.coe_prop _
  let hprob : IsProbabilityMeasure β := TauCeti.isProbabilityMeasure_quantileBarycenter _ _
  have hfin : TauCeti.HasFiniteMoment 2 β := by
    have h0 := TauCeti.hasFiniteMoment_quantileBarycenter (weights_pair_sum t ht) ![μ, ν]
    convert h0 using 2
    ext i
    fin_cases i <;> rfl
  TauCeti.WassersteinSpace.mk (⟨β, hprob⟩ : ProbabilityMeasure ℝ) hfin

/-- Underlying measure of `MeasureTheory.wassersteinInterp` for `θ ∈ [0, 1]`. -/
theorem coe_wassersteinInterp (μ ν : TauCeti.WassersteinSpace 2 ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ((wassersteinInterp μ ν θ : ProbabilityMeasure ℝ) : Measure ℝ) =
      TauCeti.quantileBarycenter ![(1 - θ).toNNReal, θ.toNNReal]
        ![((μ : ProbabilityMeasure ℝ) : Measure ℝ),
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ)] := by
  let t : ℝ := projIcc 0 1 zero_le_one θ
  let β : Measure ℝ := TauCeti.quantileBarycenter ![(1 - t).toNNReal, t.toNNReal]
    ![((μ : ProbabilityMeasure ℝ) : Measure ℝ), ((ν : ProbabilityMeasure ℝ) : Measure ℝ)]
  have hprob : IsProbabilityMeasure β := TauCeti.isProbabilityMeasure_quantileBarycenter _ _
  have hcoe : (wassersteinInterp μ ν θ : ProbabilityMeasure ℝ) = ⟨β, hprob⟩ :=
    TauCeti.WassersteinSpace.coe_mk (⟨β, hprob⟩ : ProbabilityMeasure ℝ) _
  have hmeas := congrArg ProbabilityMeasure.toMeasure hcoe
  rw [hmeas]
  simp [β, t, projIcc_of_mem _ hθ]

/-- Almost-everywhere quantile formula for `MeasureTheory.wassersteinInterp` on `(0, 1)`. -/
theorem quantile_wassersteinInterp_ae (μ ν : TauCeti.WassersteinSpace 2 ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ((wassersteinInterp μ ν θ : ProbabilityMeasure ℝ) : Measure ℝ).quantile
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun q ↦
        (1 - θ) * ((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q +
          θ * ((ν : ProbabilityMeasure ℝ) : Measure ℝ).quantile q := by
  rw [coe_wassersteinInterp μ ν hθ]
  filter_upwards [TauCeti.quantile_quantileBarycenter_ae ![(1 - θ).toNNReal, θ.toNNReal]
    ![((μ : ProbabilityMeasure ℝ) : Measure ℝ), ((ν : ProbabilityMeasure ℝ) : Measure ℝ)]]
    with q hq
  simp [hq, Real.coe_toNNReal _ (sub_nonneg.2 hθ.2), Real.coe_toNNReal _ hθ.1]

/-- For `θ ∈ [0, 1]`, `MeasureTheory.wassersteinInterp μ ν` is a geodesic segment in
`TauCeti.WassersteinSpace 2 ℝ` from `μ` to `ν`. -/
theorem isGeodesicSegment_wassersteinInterp (μ ν : TauCeti.WassersteinSpace 2 ℝ) :
    TauCeti.IsGeodesicSegment (wassersteinInterp μ ν) μ ν := by
  obtain ⟨γ, hγ, hγ_coe⟩ := TauCeti.exists_isGeodesicSegment_quantileBarycenter μ ν
  refine hγ.congr fun θ hθ ↦ ?_
  refine TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [hγ_coe θ hθ, coe_wassersteinInterp μ ν hθ]

/-- Affine identity in $L^2((0, 1))$ for the quantile function of
`MeasureTheory.wassersteinInterp`. -/
@[simp]
theorem quantileLp_wassersteinInterp (μ ν : TauCeti.WassersteinSpace 2 ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    TauCeti.WassersteinSpace.quantileLp (wassersteinInterp μ ν θ) =
      (1 - θ) • TauCeti.WassersteinSpace.quantileLp μ +
        θ • TauCeti.WassersteinSpace.quantileLp ν := by
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  rw [TauCeti.WassersteinSpace.quantileLp_apply_eq_lineMap hp1 hp2
    (isGeodesicSegment_wassersteinInterp μ ν) hθ, AffineMap.lineMap_apply_module]

/-- At `θ = 0`, `MeasureTheory.wassersteinInterp μ ν 0 = μ`. -/
@[simp]
theorem wassersteinInterp_zero (μ ν : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinInterp μ ν 0 = μ :=
  (isGeodesicSegment_wassersteinInterp μ ν).source

/-- At `θ = 1`, `MeasureTheory.wassersteinInterp μ ν 1 = ν`. -/
@[simp]
theorem wassersteinInterp_one (μ ν : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinInterp μ ν 1 = ν :=
  (isGeodesicSegment_wassersteinInterp μ ν).target

/-- If `μ` has no atoms and `θ ∈ [0, 1)`, then `MeasureTheory.wassersteinInterp μ ν θ` also has
no atoms. -/
theorem nullSingletonClass_wassersteinInterp (μ ν : TauCeti.WassersteinSpace 2 ℝ)
    (hμ : NullSingletonClass ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    NullSingletonClass ((wassersteinInterp μ ν θ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  refine ⟨fun x ↦ ?_⟩
  let m₀ : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₁ : Measure ℝ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  let mθ : Measure ℝ := ((wassersteinInterp μ ν θ : ProbabilityMeasure ℝ) : Measure ℝ)
  let g : ℝ → ℝ := fun q ↦ (1 - θ) * m₀.quantile q + θ * m₁.quantile q
  have hg_strict : StrictMonoOn g (Ioo (0 : ℝ) 1) := by
    intro q₁ hq₁ q₂ hq₂ hq
    have h1 : (1 - θ) * m₀.quantile q₁ < (1 - θ) * m₀.quantile q₂ :=
      mul_lt_mul_of_pos_left (m₀.strictMonoOn_quantile_of_noAtoms hq₁ hq₂ hq) (sub_pos.2 hθ.2)
    have h2 : θ * m₁.quantile q₁ ≤ θ * m₁.quantile q₂ :=
      mul_le_mul_of_nonneg_left (m₁.monotoneOn_quantile hq₁ hq₂ hq.le) hθ.1
    linarith
  have hmθ_eq : mθ = unitIntervalMeasure.map g := by
    rw [← mθ.map_quantile_volume_Ioo]
    exact Measure.map_congr (quantile_wassersteinInterp_ae μ ν (Ico_subset_Icc_self hθ))
  have hg_meas : Measurable g :=
    (measurable_const.mul m₀.measurable_quantile).add (measurable_const.mul m₁.measurable_quantile)
  change mθ {x} = 0
  rw [hmθ_eq, Measure.map_apply hg_meas (measurableSet_singleton x),
    Measure.restrict_apply (hg_meas (measurableSet_singleton x))]
  have hsub : g ⁻¹' {x} ∩ Ioo (0 : ℝ) 1 ⊆ {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ g q = x} :=
    fun q ⟨hq1, hq2⟩ ↦ ⟨hq2, hq1⟩
  have hcard : ({q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ g q = x}).Subsingleton := by
    intro q₁ ⟨hq₁, h1⟩ q₂ ⟨hq₂, h2⟩
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · exact absurd (h1.trans h2.symm) (ne_of_lt (hg_strict hq₁ hq₂ hlt))
    · rfl
    · exact absurd (h2.trans h1.symm) (ne_of_lt (hg_strict hq₂ hq₁ hgt))
  exact measure_mono_null hsub (hcard.measure_zero volume)

/-! ### 2. One-Dimensional Monge Optimal Transport Map -/

/-- Explicit one-dimensional Monge optimal transport map $T_{\mu \to \nu} = Q_\nu \circ F_\mu$
from `μ` to `ν`. -/
@[expose] def mongeTransport1D (μ ν : Measure ℝ) : ℝ → ℝ :=
  fun x ↦ ν.quantile (cdf μ x)

/-- Pointwise evaluation of `MeasureTheory.mongeTransport1D`. -/
@[simp, grind =]
theorem mongeTransport1D_apply (μ ν : Measure ℝ) (x : ℝ) :
    mongeTransport1D μ ν x = ν.quantile (cdf μ x) :=
  rfl

/-- `MeasureTheory.mongeTransport1D μ ν` is monotone non-decreasing on the open support region
`cdf μ ⁻¹' Ioo 0 1`. -/
theorem monotoneOn_mongeTransport1D (μ ν : Measure ℝ) :
    MonotoneOn (mongeTransport1D μ ν) (cdf μ ⁻¹' Ioo 0 1) := by
  intro x hx y hy hxy
  exact ν.monotoneOn_quantile hx hy (monotone_cdf μ hxy)

/-- `MeasureTheory.mongeTransport1D μ ν` is globally monotone non-decreasing whenever `cdf μ`
takes values in `(0, 1)` everywhere. -/
theorem monotone_mongeTransport1D_of_cdf_mem_Ioo (μ ν : Measure ℝ)
    (hcdf : ∀ x, cdf μ x ∈ Ioo 0 1) : Monotone (mongeTransport1D μ ν) :=
  fun x y hxy ↦ monotoneOn_mongeTransport1D μ ν (hcdf x) (hcdf y) hxy

/-- `MeasureTheory.mongeTransport1D μ ν` is Borel measurable. -/
theorem measurable_mongeTransport1D (μ ν : Measure ℝ) :
    Measurable (mongeTransport1D μ ν) :=
  ν.measurable_quantile.comp (monotone_cdf μ).measurable

/-- When `μ` has no atoms, `MeasureTheory.mongeTransport1D μ ν` pushes `μ` forward to `ν`. -/
theorem map_mongeTransport1D_eq (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] :
    μ.map (mongeTransport1D μ ν) = ν := by
  have hcomp : μ.map (mongeTransport1D μ ν) = (μ.map (cdf μ)).map ν.quantile :=
    (Measure.map_map ν.measurable_quantile (monotone_cdf μ).measurable).symm
  rw [hcomp, Measure.cdf_map_eq_volume_restrict μ]
  have hrestrict : (volume.restrict (Icc (0 : ℝ) 1)).map ν.quantile =
      unitIntervalMeasure.map ν.quantile := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  rw [hrestrict, ν.map_quantile_volume_Ioo]

private lemma graphPlan_mongeTransport1D_eq_quantileCoupling (m₀ m₁ : Measure ℝ)
    [IsProbabilityMeasure m₀] [NullSingletonClass m₀] :
    TauCeti.graphPlan (mongeTransport1D m₀ m₁) m₀ = m₀.quantileCoupling m₁ := by
  rw [TauCeti.graphPlan_def, Measure.quantileCoupling_def]
  have hmap : m₀.map (fun x ↦ (x, mongeTransport1D m₀ m₁ x)) =
      m₀.map (fun x ↦ (m₀.quantile (cdf m₀ x), m₁.quantile (cdf m₀ x))) := by
    refine Measure.map_congr ?_
    filter_upwards [Measure.quantile_cdf_ae m₀] with x hx
    simp [mongeTransport1D, hx]
  have hcomp : m₀.map (fun x ↦ (m₀.quantile (cdf m₀ x), m₁.quantile (cdf m₀ x))) =
      (m₀.map (cdf m₀)).map (fun t ↦ (m₀.quantile t, m₁.quantile t)) :=
    (Measure.map_map (m₀.measurable_quantile.prodMk m₁.measurable_quantile)
      (monotone_cdf m₀).measurable).symm
  rw [hmap, hcomp, Measure.cdf_map_eq_volume_restrict m₀,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

private lemma lintegral_half_sq_eq_half_mul_edist_sq (π : Measure (ℝ × ℝ)) :
    (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂π) =
      ENNReal.ofReal (1 / 2) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hsub : ‖z.1 - z.2‖ ^ 2 / 2 = (1 / 2) * (edist z.1 z.2).toReal ^ 2 := by
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq, Real.norm_eq_abs, sq_abs]
    ring
  change ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) = ENNReal.ofReal (1 / 2) * edist z.1 z.2 ^ (2 : ℝ)
  rw [hsub, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
    ENNReal.ofReal_toReal (edist_ne_top z.1 z.2)]
  norm_cast

/-- When `μ` has no atoms, `MeasureTheory.mongeTransport1D μ ν` is a quadratic Kantorovich optimal
transport map from `μ` to `ν`. -/
theorem isKantorovichOptimalTransportMap_mongeTransport1D (μ ν : TauCeti.WassersteinSpace 2 ℝ)
    [NullSingletonClass ((μ : ProbabilityMeasure ℝ) : Measure ℝ)] :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
      (mongeTransport1D ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) := by
  let m₀ : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₁ : Measure ℝ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  let T : ℝ → ℝ := mongeTransport1D m₀ m₁
  -- Step 1: Verify pushforward law and identify the graph plan with `m₀.quantileCoupling m₁`.
  have hT_law : HasLaw T m₁ m₀ :=
    ⟨(measurable_mongeTransport1D m₀ m₁).aemeasurable, map_mongeTransport1D_eq m₀ m₁⟩
  have hgraph : TauCeti.graphPlan T m₀ = m₀.quantileCoupling m₁ :=
    graphPlan_mongeTransport1D_eq_quantileCoupling m₀ m₁
  -- Step 2: Transfer `L²` optimality of `m₀.quantileCoupling m₁` to the quadratic cost `‖z.1 -
  -- z.2‖² / 2`.
  have hopt_q : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (m₀.quantileCoupling m₁) m₀ m₁ :=
    Measure.isOptimalCoupling_quantileCoupling m₀ m₁ one_le_two
  have hc_meas : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) := by
    fun_prop
  have hopt_cost : TauCeti.IsOptimalCoupling
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (TauCeti.graphPlan T m₀) m₀ m₁ := by
    rw [hgraph]
    refine ⟨hopt_q.toIsCoupling, ?_⟩
    have h_opt_le : ∀ π' : Measure (ℝ × ℝ), TauCeti.IsCoupling π' m₀ m₁ →
        ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(m₀.quantileCoupling m₁) ≤
          ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂π' := fun π' hπ' ↦ by
      rw [lintegral_half_sq_eq_half_mul_edist_sq, lintegral_half_sq_eq_half_mul_edist_sq]
      exact mul_le_mul_right (hopt_q.lintegral_le hπ') _
    rw [TauCeti.transportCost_def]
    exact le_antisymm
      (le_iInf₂ fun π' hπ' ↦ h_opt_le π' hπ')
      (iInf₂_le (m₀.quantileCoupling m₁) hopt_q.toIsCoupling)
  exact (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hT_law hc_meas.aemeasurable).2 hopt_cost

/-- For atomless `μ` and `θ ∈ [0, 1]`, `MeasureTheory.wassersteinInterp μ ν θ` coincides with the
displacement pushforward `((1 - θ) • id + θ • T_{μ → ν})_# μ` along the 1D Monge map. -/
theorem coe_wassersteinInterp_eq_map_mongeTransport1D (μ ν : TauCeti.WassersteinSpace 2 ℝ)
    [NullSingletonClass ((μ : ProbabilityMeasure ℝ) : Measure ℝ)]
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ((wassersteinInterp μ ν θ : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ).map
        (fun x ↦ (1 - θ) * x + θ * mongeTransport1D ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ) x) := by
  let m₀ : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let m₁ : Measure ℝ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  let f : ℝ → ℝ := fun x ↦ (1 - θ) * x + θ * mongeTransport1D m₀ m₁ x
  have hmap1 : m₀.map f = m₀.map (fun x ↦ (1 - θ) * m₀.quantile (cdf m₀ x) +
      θ * m₁.quantile (cdf m₀ x)) := by
    refine Measure.map_congr ?_
    filter_upwards [Measure.quantile_cdf_ae m₀] with x hx
    simp [f, mongeTransport1D, hx]
  have hmap2 : m₀.map (fun x ↦ (1 - θ) * m₀.quantile (cdf m₀ x) +
      θ * m₁.quantile (cdf m₀ x)) =
      (m₀.map (cdf m₀)).map (fun q ↦ (1 - θ) * m₀.quantile q + θ * m₁.quantile q) :=
    (Measure.map_map
      ((measurable_const.mul m₀.measurable_quantile).add
        (measurable_const.mul m₁.measurable_quantile))
      (monotone_cdf m₀).measurable).symm
  rw [hmap1, hmap2, Measure.cdf_map_eq_volume_restrict m₀,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, coe_wassersteinInterp μ ν hθ,
    TauCeti.quantileBarycenter_def]
  refine Measure.map_congr (Eventually.of_forall fun q ↦ ?_)
  simp [m₀, m₁, Fin.sum_univ_two, Real.coe_toNNReal _ (sub_nonneg.2 hθ.2),
    Real.coe_toNNReal _ hθ.1]

/-! ### 3. Monotone Pushforwards in `W_2(ℝ)` -/

private lemma memLp_of_sub_memLp (μ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    MemLp g 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hsum : (fun x ↦ (g x - x) + x) = g := funext fun x ↦ sub_add_cancel (g x) x
  rw [← hsum]
  exact hg.add μ.hasFiniteMoment.memLp_id

/-- If `μ : TauCeti.WassersteinSpace 2 ℝ` and `g : ℝ → ℝ` satisfies `g - id ∈ L²(μ)`, then the
pushforward `μ.map g` has finite second moment. -/
theorem hasFiniteMoment_two_map_of_sub_memLp (μ : TauCeti.WassersteinSpace 2 ℝ)
    {g : ℝ → ℝ} (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    TauCeti.HasFiniteMoment 2 (((μ : ProbabilityMeasure ℝ) : Measure ℝ).map g) := by
  let m : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hg_memLp : MemLp g 2 m := memLp_of_sub_memLp μ hg
  rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hg_memLp.aemeasurable 0]
  have hed : AEStronglyMeasurable (fun x ↦ edist (g x) 0) m :=
    (measurable_edist_left.comp_aemeasurable hg_memLp.aemeasurable).aestronglyMeasurable
  exact (memLp_congr_eNorm hed hg_memLp.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 hg_memLp

/-- Pushforward of `μ : TauCeti.WassersteinSpace 2 ℝ` under a map `g : ℝ → ℝ` with
`g - id ∈ L²(μ)`, producing an element of `TauCeti.WassersteinSpace 2 ℝ`. -/
def wassersteinPushforward (μ : TauCeti.WassersteinSpace 2 ℝ) (g : ℝ → ℝ)
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    TauCeti.WassersteinSpace 2 ℝ :=
  let m : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let hprob : IsProbabilityMeasure (m.map g) :=
    (Measure.isProbabilityMeasure_map_iff (memLp_of_sub_memLp μ hg).aemeasurable).2 inferInstance
  TauCeti.WassersteinSpace.mk (⟨m.map g, hprob⟩ : ProbabilityMeasure ℝ)
    (hasFiniteMoment_two_map_of_sub_memLp μ hg)

/-- Underlying measure of `MeasureTheory.wassersteinPushforward`. -/
@[simp]
theorem coe_wassersteinPushforward (μ : TauCeti.WassersteinSpace 2 ℝ) (g : ℝ → ℝ)
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    ((wassersteinPushforward μ g hg : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ).map g := by
  have hg_aemeas : AEMeasurable g ((μ : ProbabilityMeasure ℝ) : Measure ℝ) :=
    (memLp_of_sub_memLp μ hg).aemeasurable
  have hcoe : (wassersteinPushforward μ g hg : ProbabilityMeasure ℝ) =
      ⟨((μ : ProbabilityMeasure ℝ) : Measure ℝ).map g,
        (Measure.isProbabilityMeasure_map_iff hg_aemeas).2 inferInstance⟩ :=
    TauCeti.WassersteinSpace.coe_mk _ _
  exact congrArg ProbabilityMeasure.toMeasure hcoe

/-- Almost-everywhere quantile formula on `(0, 1)` for `MeasureTheory.wassersteinPushforward` under
a monotone map `g`. -/
theorem quantile_wassersteinPushforward_ae (μ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg_mono : Monotone g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    ((wassersteinPushforward μ g hg : ProbabilityMeasure ℝ) : Measure ℝ).quantile
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun q ↦
        g (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) := by
  let m : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  rw [coe_wassersteinPushforward]
  have hcomp : m.map g = (volume.restrict (Ioo (0 : ℝ) 1)).map (fun q ↦ g (m.quantile q)) := by
    calc m.map g = ((volume.restrict (Ioo (0 : ℝ) 1)).map m.quantile).map g := by
          rw [m.map_quantile_volume_Ioo]
      _ = (volume.restrict (Ioo (0 : ℝ) 1)).map (fun q ↦ g (m.quantile q)) :=
          Measure.map_map hg_mono.measurable m.measurable_quantile
  rw [hcomp]
  exact Measure.quantile_map_volume_Ioo_ae fun q₁ hq₁ q₂ hq₂ hq ↦
    hg_mono (m.monotoneOn_quantile hq₁ hq₂ hq)

/-- Pointwise quantile formula on `(0, 1)` for `MeasureTheory.wassersteinPushforward` when `g` is
both monotone and continuous. -/
theorem quantile_wassersteinPushforward_eq (μ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg_mono : Monotone g) (hg_cont : Continuous g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((wassersteinPushforward μ g hg : ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
      g (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) := by
  rw [coe_wassersteinPushforward]
  exact Measure.quantile_map_of_monotone hg_mono hg_cont hq0 hq1

/-- Characterization of `TauCeti.WassersteinSpace.quantileLp` of a monotone pushforward in
$L^2((0, 1))$. -/
theorem quantileLp_wassersteinPushforward_ae (μ : TauCeti.WassersteinSpace 2 ℝ) {g : ℝ → ℝ}
    (hg_mono : Monotone g)
    (hg : MemLp (fun x ↦ g x - x) 2 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) :
    (TauCeti.WassersteinSpace.quantileLp (wassersteinPushforward μ g hg) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun q ↦
        g (((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) :=
  (TauCeti.WassersteinSpace.coeFn_quantileLp _).trans
    (quantile_wassersteinPushforward_ae μ hg_mono hg)

/-! ### 4. Measurability Bridge via `quantileLp` -/

/-- When `Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))` is equipped with its Borel σ-algebra,
a map `ν : Ω → TauCeti.WassersteinSpace 2 ℝ` is Borel measurable if and only if its quantile
embedding `ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω)` into $L^2((0, 1))$ is Borel
measurable. -/
theorem measurable_iff_measurable_quantileLp {Ω : Type*} [MeasurableSpace Ω]
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) :
    Measurable ν ↔
      @Measurable Ω (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) _ (borel _)
        (fun ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω)) := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) := TauCeti.WassersteinSpace.borelSpace hp2
  let mLp : MeasurableSpace (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) := borel _
  have : @BorelSpace (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) _ mLp := ⟨rfl⟩
  refine ⟨fun hν ↦ TauCeti.WassersteinSpace.isometry_quantileLp.continuous.measurable.comp hν,
    fun hq ↦ ?_⟩
  have hind : @Topology.IsInducing (TauCeti.WassersteinSpace 2 ℝ)
      (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) _ _
      TauCeti.WassersteinSpace.quantileLp :=
    (TauCeti.WassersteinSpace.isometry_quantileLp
      (p := (2 : ℝ≥0∞))).isEmbedding.isInducing
  have hborel : (TauCeti.WassersteinSpace.instMeasurableSpace (p := (2 : ℝ≥0∞)) (X := ℝ)) =
      MeasurableSpace.comap TauCeti.WassersteinSpace.quantileLp (borel _) := by
    rw [BorelSpace.measurable_eq (α := TauCeti.WassersteinSpace 2 ℝ), hind.comap_borel]
  have hmem : ∀ s, MeasurableSet[(borel _)] s →
      MeasurableSet (ν ⁻¹' (TauCeti.WassersteinSpace.quantileLp ⁻¹' s)) := fun s hs ↦
    hq hs
  intro s hs
  change MeasurableSet[(TauCeti.WassersteinSpace.instMeasurableSpace (p := (2 : ℝ≥0∞)) (X := ℝ))] s
    at hs
  rw [hborel] at hs
  rcases hs with ⟨t, ht, rfl⟩
  exact hmem t ht

/-! ### 5. Population 2-Fréchet Mean and Variance in `W_2(ℝ)` -/

/-- Population 2-Fréchet variance objective $\rho \mapsto \mathbb{E}[W_2^2(\rho, \nu)]$ of a
random measure $\nu : \Omega \to W_2(\mathbb{R})$ under probability measure $P$. -/
@[expose] def wassersteinFrechetVariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) (ρ : TauCeti.WassersteinSpace 2 ℝ) : ℝ :=
  ∫ ω, dist ρ (ν ω) ^ 2 ∂P

/-- Unfolding of `MeasureTheory.wassersteinFrechetVariance`. -/
theorem wassersteinFrechetVariance_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinFrechetVariance P ν ρ = ∫ ω, dist ρ (ν ω) ^ 2 ∂P :=
  rfl

/-- Predicate stating that `μ₀ : TauCeti.WassersteinSpace 2 ℝ` is a population 2-Fréchet mean of
the random measure `ν : Ω → TauCeti.WassersteinSpace 2 ℝ` under `P` (with finite Fréchet
variance). -/
@[expose] def IsWassersteinFrechetMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) (μ₀ : TauCeti.WassersteinSpace 2 ℝ) : Prop :=
  Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P ∧
    IsMinOn (wassersteinFrechetVariance P ν) univ μ₀

/-- Unfolding of `MeasureTheory.IsWassersteinFrechetMean`. -/
@[simp]
theorem isWassersteinFrechetMean_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Ω → TauCeti.WassersteinSpace 2 ℝ) (μ₀ : TauCeti.WassersteinSpace 2 ℝ) :
    IsWassersteinFrechetMean P ν μ₀ ↔
      Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P ∧
        ∀ ρ, wassersteinFrechetVariance P ν μ₀ ≤ wassersteinFrechetVariance P ν ρ := by
  rw [IsWassersteinFrechetMean, isMinOn_univ_iff]

/-- Equivalence between `MeasureTheory.IsWassersteinFrechetMean` and `TauCeti.IsFrechetBarycenter 2`
for the pushforward law `P.map ν`. -/
theorem isWassersteinFrechetMean_iff_isFrechetBarycenter {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Ω → TauCeti.WassersteinSpace 2 ℝ} (hν : AEMeasurable ν P)
    (μ₀ : TauCeti.WassersteinSpace 2 ℝ) :
    IsWassersteinFrechetMean P ν μ₀ ↔ TauCeti.IsFrechetBarycenter 2 (P.map ν) μ₀ := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) := TauCeti.WassersteinSpace.borelSpace hp2
  have : IsProbabilityMeasure (P.map ν) := (Measure.isProbabilityMeasure_map_iff hν).2 inferInstance
  have hm : ∀ z : TauCeti.WassersteinSpace 2 ℝ,
      AEMeasurable (fun y ↦ edist z y) (P.map ν) := fun z ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero hp2 hm,
    isWassersteinFrechetMean_iff]
  have hpow : ∀ z : TauCeti.WassersteinSpace 2 ℝ,
      TauCeti.frechetPower 2 (P.map ν) z =
        ∫⁻ ω, ENNReal.ofReal (dist z (ν ω) ^ 2) ∂P := fun z ↦ by
    rw [TauCeti.frechetPower_def, lintegral_map' (by fun_prop) hν]
    refine lintegral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_def]
    rw [edist_dist, ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
  have hrad : TauCeti.frechetRadius 2 (P.map ν) μ₀ ≠ ⊤ ↔
      Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P := by
    have hlt_iff : TauCeti.frechetRadius 2 (P.map ν) μ₀ ≠ ⊤ ↔
        TauCeti.frechetRadius 2 (P.map ν) μ₀ ^ (2 : ℝ≥0∞).toReal < ⊤ := by
      constructor
      · intro hne
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hne
      · intro hlt htop
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
        exact lt_irrefl ⊤ hlt
    rw [hlt_iff, TauCeti.frechetRadius_rpow_eq_frechetPower two_ne_zero hp2 (hm μ₀), hpow μ₀,
      lt_top_iff_ne_top]
    have hae : AEStronglyMeasurable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P :=
      ((continuous_const.dist continuous_id).pow 2).measurable.comp_aemeasurable
        hν |>.aestronglyMeasurable
    have hfin_iff : (∫⁻ ω, ENNReal.ofReal (dist μ₀ (ν ω) ^ 2) ∂P) ≠ ⊤ ↔
        HasFiniteIntegral (fun ω ↦ dist μ₀ (ν ω) ^ 2) P := by
      rw [← lt_top_iff_ne_top,
        hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ sq_nonneg _)]
    rw [hfin_iff]
    exact ⟨fun h ↦ ⟨hae, h⟩, fun h ↦ h.2⟩
  rw [hrad]
  refine and_congr_right fun hint ↦ ?_
  have hint_all : ∀ z : TauCeti.WassersteinSpace 2 ℝ,
      Integrable (fun ω ↦ dist z (ν ω) ^ 2) P := fun z ↦ by
    have htri : ∀ ω, dist z (ν ω) ^ 2 ≤ 2 * dist z μ₀ ^ 2 + 2 * dist μ₀ (ν ω) ^ 2 := fun ω ↦ by
      have h1 : dist z (ν ω) ≤ dist z μ₀ + dist μ₀ (ν ω) := dist_triangle z μ₀ (ν ω)
      nlinarith [sq_nonneg (dist z μ₀ - dist μ₀ (ν ω)), dist_nonneg (x := z) (y := ν ω)]
    have hae : AEStronglyMeasurable (fun ω ↦ dist z (ν ω) ^ 2) P :=
      ((continuous_const.dist continuous_id).pow 2).measurable.comp_aemeasurable
        hν |>.aestronglyMeasurable
    exact Integrable.mono' ((integrable_const (2 * dist z μ₀ ^ 2)).add (hint.const_mul 2))
      hae (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact htri ω)
  have hpow_ofReal : ∀ z : TauCeti.WassersteinSpace 2 ℝ,
      TauCeti.frechetPower 2 (P.map ν) z =
        ENNReal.ofReal (wassersteinFrechetVariance P ν z) := fun z ↦ by
    rw [hpow z, wassersteinFrechetVariance_def,
      ofReal_integral_eq_lintegral_ofReal (hint_all z) (Eventually.of_forall fun ω ↦ sq_nonneg _)]
  refine ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · have hz := h z
    rw [hpow_ofReal μ₀, hpow_ofReal z]
    exact ENNReal.ofReal_le_ofReal hz
  · have hz := h z
    rw [hpow_ofReal μ₀, hpow_ofReal z] at hz
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω ↦ sq_nonneg _)).1 hz

private lemma aestronglyMeasurable_quantileLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ν : Ω → TauCeti.WassersteinSpace 2 ℝ} (hν : AEMeasurable ν P) :
    AEStronglyMeasurable (fun ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω)) P := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) := TauCeti.WassersteinSpace.borelSpace hp2
  have : TopologicalSpace.SeparableSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.separableSpace hp2
  have : SecondCountableTopology (TauCeti.WassersteinSpace 2 ℝ) :=
    UniformSpace.secondCountable_of_separable _
  exact TauCeti.WassersteinSpace.isometry_quantileLp.continuous.aestronglyMeasurable
    |>.comp_aemeasurable hν

private lemma quantileLp_sub_memLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ν : Ω → TauCeti.WassersteinSpace 2 ℝ} (hν : AEMeasurable ν P)
    {μ₀ : TauCeti.WassersteinSpace 2 ℝ} (hint : Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P) :
    MemLp (fun ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω) -
      TauCeti.WassersteinSpace.quantileLp μ₀) 2 P := by
  have hX_meas := aestronglyMeasurable_quantileLp P hν
  rw [memLp_two_iff_integrable_sq_norm
    (f := fun ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω) -
      TauCeti.WassersteinSpace.quantileLp μ₀)
    (hX_meas.sub aestronglyMeasurable_const)]
  refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
  change dist μ₀ (ν ω) ^ 2 =
    ‖TauCeti.WassersteinSpace.quantileLp (ν ω) - TauCeti.WassersteinSpace.quantileLp μ₀‖ ^ 2
  rw [← TauCeti.WassersteinSpace.dist_quantileLp, dist_comm, dist_eq_norm]

/-- **Orthogonal variance decomposition for 1D population Fréchet means.** If
`∫ ω, quantileLp (ν ω) ∂P = quantileLp μ₀` and `dist μ₀ (ν ·) ^ 2` is integrable, then for every
`ρ : TauCeti.WassersteinSpace 2 ℝ`,
$$\mathbb{E}[W_2^2(\rho, \nu)] = W_2^2(\rho, \mu_0) + \mathbb{E}[W_2^2(\mu_0, \nu)].$$ -/
theorem wassersteinFrechetVariance_eq_dist_sq_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ν : Ω → TauCeti.WassersteinSpace 2 ℝ}
    (hν : AEMeasurable ν P) {μ₀ : TauCeti.WassersteinSpace 2 ℝ}
    (hint : Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P)
    (hmean : ∫ ω, TauCeti.WassersteinSpace.quantileLp (ν ω) ∂P =
      TauCeti.WassersteinSpace.quantileLp μ₀)
    (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    wassersteinFrechetVariance P ν ρ =
      dist ρ μ₀ ^ 2 + wassersteinFrechetVariance P ν μ₀ := by
  let H := Lp ℝ 2 unitIntervalMeasure
  let X : Ω → H := fun ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω)
  let x₀ : H := TauCeti.WassersteinSpace.quantileLp μ₀
  let y : H := TauCeti.WassersteinSpace.quantileLp ρ
  -- Step 1: Deduce `X - x₀ ∈ L¹(P)` and `∫ (X - x₀) dP = 0`.
  have hdiff_int : Integrable (fun ω ↦ X ω - x₀) P :=
    (quantileLp_sub_memLp P hν hint).integrable one_le_two
  have hX_int : Integrable X P := by
    have hsum : (fun ω ↦ (X ω - x₀) + x₀) = X := funext fun ω ↦ sub_add_cancel (X ω) x₀
    rw [← hsum]
    exact hdiff_int.add (integrable_const x₀)
  have hint_diff : ∫ ω, (X ω - x₀) ∂P = 0 := by
    rw [integral_sub hX_int (integrable_const x₀), integral_const, probReal_univ,
      one_smul, hmean, sub_self]
  -- Step 2: Vanish the Hilbert cross term `∫ 2 ⟪y - x₀, X ω - x₀⟫ dP` via Bochner commutation.
  let L : H →L[ℝ] ℝ := innerSL ℝ (y - x₀)
  have hL_int : Integrable (fun ω ↦ 2 * ⟪y - x₀, X ω - x₀⟫_ℝ) P :=
    (L.integrable_comp hdiff_int).const_mul 2
  have hL_zero : ∫ ω, 2 * ⟪y - x₀, X ω - x₀⟫_ℝ ∂P = 0 := by
    rw [integral_const_mul]
    have hcomm : ∫ ω, L (X ω - x₀) ∂P = L (∫ ω, (X ω - x₀) ∂P) :=
      L.integral_comp_comm hdiff_int
    change 2 * ∫ ω, L (X ω - x₀) ∂P = 0
    rw [hcomm, hint_diff, map_zero, mul_zero]
  -- Step 3: Expand `W₂²(ρ, ν ω)` in `L²((0, 1))` and integrate.
  have h_expand : ∀ ω, dist ρ (ν ω) ^ 2 =
      (dist ρ μ₀ ^ 2 + dist μ₀ (ν ω) ^ 2) - 2 * ⟪y - x₀, X ω - x₀⟫_ℝ := fun ω ↦ by
    rw [← TauCeti.WassersteinSpace.dist_quantileLp ρ (ν ω),
      ← TauCeti.WassersteinSpace.dist_quantileLp ρ μ₀,
      ← TauCeti.WassersteinSpace.dist_quantileLp μ₀ (ν ω),
      dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsub : y - X ω = (y - x₀) - (X ω - x₀) := by abel
    have hnorm : ‖X ω - x₀‖ = ‖x₀ - X ω‖ := norm_sub_rev (X ω) x₀
    rw [hsub, norm_sub_sq_real, ← hnorm]
    ring
  rw [wassersteinFrechetVariance_def, wassersteinFrechetVariance_def]
  simp_rw [h_expand]
  have hsum_int : Integrable (fun ω ↦ dist ρ μ₀ ^ 2 + dist μ₀ (ν ω) ^ 2) P :=
    (integrable_const (dist ρ μ₀ ^ 2)).add hint
  rw [integral_sub hsum_int hL_int,
    integral_add (integrable_const (dist ρ μ₀ ^ 2)) hint, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hL_zero, sub_zero]

/-- **Uniqueness of the 1D population 2-Fréchet mean.** Under the quantile-expectation condition
`∫ ω, quantileLp (ν ω) ∂P = quantileLp μ₀`, `μ₀` is the unique population 2-Fréchet mean of `ν`. -/
theorem isWassersteinFrechetMean_iff_eq_of_integral_quantileLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : Ω → TauCeti.WassersteinSpace 2 ℝ}
    (hν : AEMeasurable ν P) {μ₀ : TauCeti.WassersteinSpace 2 ℝ}
    (hint : Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P)
    (hmean : ∫ ω, TauCeti.WassersteinSpace.quantileLp (ν ω) ∂P =
      TauCeti.WassersteinSpace.quantileLp μ₀)
    (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    IsWassersteinFrechetMean P ν ρ ↔ ρ = μ₀ := by
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, ?_⟩
  · have hle : wassersteinFrechetVariance P ν ρ ≤ wassersteinFrechetVariance P ν μ₀ :=
      hmin (mem_univ μ₀)
    rw [wassersteinFrechetVariance_eq_dist_sq_add P hν hint hmean ρ] at hle
    have hsq : dist ρ μ₀ ^ 2 ≤ 0 := by linarith
    have hzero : dist ρ μ₀ = 0 := sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
    exact dist_eq_zero.1 hzero
  · rintro rfl
    refine ⟨hint, fun z _ ↦ ?_⟩
    change wassersteinFrechetVariance P ν ρ ≤ wassersteinFrechetVariance P ν z
    rw [wassersteinFrechetVariance_eq_dist_sq_add P hν hint hmean z]
    linarith [sq_nonneg (dist z ρ)]

private lemma aestronglyMeasurable_uncurry_quantile {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {ν : Ω → TauCeti.WassersteinSpace 2 ℝ} (hν : AEMeasurable ν P)
    (A : Set ℝ) :
    AEStronglyMeasurable
      (Function.uncurry fun ω q ↦ ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q)
      (P.prod (unitIntervalMeasure.restrict A)) := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) := TauCeti.WassersteinSpace.borelSpace hp2
  obtain ⟨ν₀, hν₀_meas, hν₀_ae⟩ := hν
  let Q₀ : Ω × ℝ → ℝ := fun p ↦
    ((ν₀ p.1 : ProbabilityMeasure ℝ) : Measure ℝ).quantile p.2
  have hQ₀_meas : Measurable Q₀ :=
    Measure.measurable_uncurry_quantile_probabilityMeasure.comp
      ((TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.comp
        (hν₀_meas.comp measurable_fst)).prodMk measurable_snd)
  refine ⟨Q₀, hQ₀_meas.stronglyMeasurable, ?_⟩
  obtain ⟨s, hs_sub, _hs_meas, hs_null⟩ := exists_measurable_superset_of_null hν₀_ae
  have h_bad1 : (P.prod (unitIntervalMeasure.restrict A)) (s ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, hs_null, zero_mul]
  have h_good : ∀ᵐ p ∂(P.prod (unitIntervalMeasure.restrict A)), p.1 ∉ s := by
    filter_upwards [compl_mem_ae_iff.2 h_bad1] with p hp
    simpa [mem_prod] using hp
  filter_upwards [h_good] with p hp
  have hω : ν p.1 = ν₀ p.1 := by
    by_contra hne
    exact hp (hs_sub hne)
  simp only [Q₀, Function.uncurry, hω]

private lemma integrable_uncurry_quantile {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ν : Ω → TauCeti.WassersteinSpace 2 ℝ} (hν : AEMeasurable ν P)
    (hX_int : Integrable (fun ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω)) P)
    (A : Set ℝ) :
    Integrable
      (Function.uncurry fun ω q ↦ ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q)
      (P.prod (unitIntervalMeasure.restrict A)) := by
  let X : Ω → Lp ℝ 2 unitIntervalMeasure := fun ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω)
  let Q : Ω → ℝ → ℝ := fun ω q ↦ ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  have hQ_meas := aestronglyMeasurable_uncurry_quantile P hν A
  rw [integrable_prod_iff hQ_meas]
  have h_slice_int : ∀ ω, Integrable (fun q ↦ Q ω q) (unitIntervalMeasure.restrict A) := fun ω ↦ by
    have hX_L1 : Integrable (fun q ↦ (X ω) q) unitIntervalMeasure :=
      (Lp.memLp (X ω)).integrable one_le_two
    exact (hX_L1.congr (TauCeti.WassersteinSpace.coeFn_quantileLp (ν ω))).restrict
  refine ⟨Eventually.of_forall h_slice_int, ?_⟩
  have h_bound : ∀ ω, ∫ q, ‖Q ω q‖ ∂(unitIntervalMeasure.restrict A) ≤ ‖X ω‖ := fun ω ↦ by
    have h1 : ∫ q, ‖Q ω q‖ ∂(unitIntervalMeasure.restrict A) ≤
        ∫ q, ‖(X ω) q‖ ∂unitIntervalMeasure := by
      have hqeq : (fun q ↦ ‖Q ω q‖) =ᵐ[unitIntervalMeasure.restrict A] fun q ↦ ‖(X ω) q‖ :=
        ae_restrict_of_ae ((TauCeti.WassersteinSpace.coeFn_quantileLp (ν ω)).mono
          fun q hq ↦ by dsimp only [Q]; rw [hq])
      rw [integral_congr_ae hqeq]
      exact integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((Lp.memLp (X ω)).integrable one_le_two).norm
    have h2 : ∫ q, ‖(X ω) q‖ ∂unitIntervalMeasure ≤ ‖X ω‖ := by
      have hcs := eLpNorm_le_eLpNorm_of_exponent_le (μ := unitIntervalMeasure)
        (f := fun q ↦ (X ω) q) (p := 1) (q := 2) one_le_two
      rw [eLpNorm_one_eq_lintegral_eNorm ((Lp.memLp (X ω)).aestronglyMeasurable),
        ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp (X ω)).integrable one_le_two)] at hcs
      have hcs2 : ENNReal.ofReal (∫ q, ‖(X ω) q‖ ∂unitIntervalMeasure) ≤ ENNReal.ofReal ‖X ω‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (X ω)).ne]
        exact hcs
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg (X ω))).1 hcs2
    exact h1.trans h2
  have h_meas_int : AEStronglyMeasurable
      (fun ω ↦ ∫ q, ‖Q ω q‖ ∂(unitIntervalMeasure.restrict A)) P :=
    hQ_meas.norm.integral_prod_right'
  exact Integrable.mono' hX_int.norm h_meas_int (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact h_bound ω)

/-- Pointwise quantile expectation implies Bochner expectation in $L^2((0, 1))$. -/
theorem integral_quantileLp_eq_of_ae_integral_quantile_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : Ω → TauCeti.WassersteinSpace 2 ℝ}
    (hν : AEMeasurable ν P) {μ₀ : TauCeti.WassersteinSpace 2 ℝ}
    (hint : Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P)
    (hq_mean : ∀ᵐ q ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∫ ω, ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q ∂P =
        ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q) :
    ∫ ω, TauCeti.WassersteinSpace.quantileLp (ν ω) ∂P =
      TauCeti.WassersteinSpace.quantileLp μ₀ := by
  let H := Lp ℝ 2 unitIntervalMeasure
  let X : Ω → H := fun ω ↦ TauCeti.WassersteinSpace.quantileLp (ν ω)
  let x₀ : H := TauCeti.WassersteinSpace.quantileLp μ₀
  -- Step 1: Establish Bochner integrability of `X` and reduce to set integrals over `A ⊆ (0, 1)`.
  have hX_memLp : MemLp X 2 P := by
    have hsum : (fun ω ↦ (X ω - x₀) + x₀) = X := funext fun ω ↦ sub_add_cancel (X ω) x₀
    rw [← hsum]
    exact (quantileLp_sub_memLp P hν hint).add (memLp_const x₀)
  have hX_int : Integrable X P := hX_memLp.integrable one_le_two
  refine Lp.ext (Lp.ae_eq_of_forall_setIntegral_eq (∫ ω, X ω ∂P) x₀ ENNReal.ofNat_ne_top
    (fun _ _ _ ↦ (Lp.memLp _).integrable one_le_two |>.integrableOn)
    (fun _ _ _ ↦ (Lp.memLp _).integrable one_le_two |>.integrableOn)
    fun A hA _ ↦ ?_)
  -- Step 2: Test against the indicator `1_A` and move the inner product inside Bochner integration.
  let gA : H := indicatorConstLp 2 hA (measure_ne_top unitIntervalMeasure A) (1 : ℝ)
  have h_inner_lhs : ∫ q in A, (∫ ω, X ω ∂P) q ∂unitIntervalMeasure = ⟪gA, ∫ ω, X ω ∂P⟫_ℝ :=
    (L2.inner_indicatorConstLp_one hA (measure_ne_top unitIntervalMeasure A) (∫ ω, X ω ∂P)).symm
  have h_inner_rhs : ∫ q in A, x₀ q ∂unitIntervalMeasure = ⟪gA, x₀⟫_ℝ :=
    (L2.inner_indicatorConstLp_one hA (measure_ne_top unitIntervalMeasure A) x₀).symm
  have h_comm : ⟪gA, ∫ ω, X ω ∂P⟫_ℝ = ∫ ω, ⟪gA, X ω⟫_ℝ ∂P :=
    ((innerSL ℝ gA).integral_comp_comm hX_int).symm
  rw [h_inner_lhs, h_inner_rhs, h_comm]
  have h_set_ω : ∀ ω, ⟪gA, X ω⟫_ℝ =
      ∫ q in A, ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q ∂unitIntervalMeasure := by
    intro ω
    rw [L2.inner_indicatorConstLp_one hA (measure_ne_top unitIntervalMeasure A) (X ω)]
    exact setIntegral_congr_ae hA
      ((TauCeti.WassersteinSpace.coeFn_quantileLp (ν ω)).mono fun q hq _ ↦ hq)
  simp_rw [h_set_ω]
  -- Step 3: Apply Fubini's theorem to swap `∫ dP` and `∫_A dq`, then use `hq_mean`.
  let Q : Ω → ℝ → ℝ := fun ω q ↦ ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
  have hswap := integral_integral_swap (integrable_uncurry_quantile P hν hX_int A)
  have h_lhs_eq :
      (∫ ω, ∫ q in A, ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
        ∂unitIntervalMeasure ∂P) = ∫ q in A, ∫ ω, Q ω q ∂P ∂unitIntervalMeasure := by
    change (∫ ω, ∫ q, Q ω q ∂(unitIntervalMeasure.restrict A) ∂P) =
      ∫ q, ∫ ω, Q ω q ∂P ∂(unitIntervalMeasure.restrict A)
    exact hswap
  have h_congr : (fun q ↦ ∫ ω, Q ω q ∂P) =ᵐ[unitIntervalMeasure.restrict A] fun q ↦ x₀ q := by
    have h_q : ∀ᵐ q ∂unitIntervalMeasure, ∫ ω, Q ω q ∂P = x₀ q := by
      filter_upwards [hq_mean, TauCeti.WassersteinSpace.coeFn_quantileLp μ₀] with q hq1 hq2
      exact hq1.trans hq2.symm
    exact ae_restrict_of_ae h_q
  calc
    (∫ ω, ∫ q in A, ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q
        ∂unitIntervalMeasure ∂P)
      = ∫ q in A, ∫ ω, Q ω q ∂P ∂unitIntervalMeasure := h_lhs_eq
    _ = ∫ q in A, x₀ q ∂unitIntervalMeasure :=
        setIntegral_congr_ae hA (ae_restrict_iff' hA |>.1 h_congr)
    _ = ⟪gA, x₀⟫_ℝ := h_inner_rhs

/-- **Uniqueness of the 1D population 2-Fréchet mean from pointwise quantile expectation.**
If `∫ ω, Q_{ν(ω)}(q) dP(ω) = Q_{μ₀}(q)` for almost every `q ∈ (0, 1)` and `dist μ₀ (ν ·) ^ 2` is
integrable, then `μ₀` is the unique population 2-Fréchet mean of `ν`. -/
theorem isWassersteinFrechetMean_iff_eq_of_ae_integral_quantile {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ν : Ω → TauCeti.WassersteinSpace 2 ℝ}
    (hν : AEMeasurable ν P) {μ₀ : TauCeti.WassersteinSpace 2 ℝ}
    (hint : Integrable (fun ω ↦ dist μ₀ (ν ω) ^ 2) P)
    (hq_mean : ∀ᵐ q ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∫ ω, ((ν ω : ProbabilityMeasure ℝ) : Measure ℝ).quantile q ∂P =
        ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ).quantile q)
    (ρ : TauCeti.WassersteinSpace 2 ℝ) :
    IsWassersteinFrechetMean P ν ρ ↔ ρ = μ₀ :=
  isWassersteinFrechetMean_iff_eq_of_integral_quantileLp P hν hint
    (integral_quantileLp_eq_of_ae_integral_quantile_eq P hν hint hq_mean) ρ

end MeasureTheory
