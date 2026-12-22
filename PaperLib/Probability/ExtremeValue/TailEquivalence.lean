module

public import PaperLib.Probability.ExtremeValue.TailClass
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.MeasureTheory.Group.Convolution.Power

import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
import PaperLib.Probability.ExtremeValue.ThresholdExcess
import PaperLib.Probability.ExtremeValue.VonMises
import TauCeti.MeasureTheory.Group.Convolution.Tail
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Hazard
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Extreme-Value Tail Equivalence, O'Brien Regularity, Subexponentiality, and Jump Conditions

Functional CDF right endpoints and left limits, O'Brien's (1974) regularity characterization, strict
tail-equivalence and uniform power convergence, long-tailed and subexponential distributions
(Chistyakov's lemma, convolution-power asymptotics, Kesten's bound, integrated-tail dominance),
jump-ratio conditions $\Delta_0$ and $\Delta_\xi$, and exclusion of super-heavy-tailed laws from
all generalized extreme-value maximum domains of attraction.

## Main declarations
* `ProbabilityTheory.cdfRightEndpoint`, `ProbabilityTheory.cdfRightEndpointLeftFilter`,
  `ProbabilityTheory.cdfLeftLim`, `ProbabilityTheory.cdfJump`: functional right endpoint,
  left-neighborhood filter, left limit, and jump size bridged to `rightEndpoint` and `cdf`.
* `ProbabilityTheory.IsOBrienRegular`, `ProbabilityTheory.tfae_isOBrienRegular`,
  `ProbabilityTheory.isOBrienRegular_rpow_iff`: O'Brien regularity, Theorem 2, power invariance.
* `ProbabilityTheory.IsStrictlyTailEquivalent`,
  `ProbabilityTheory.IsOBrienRegular.of_isStrictlyTailEquivalent`,
  `ProbabilityTheory.isOBrienRegular_and_isStrictlyTailEquivalent_of_tendsto_pow`,
  `ProbabilityTheory.tfae_isStrictlyTailEquivalent`: strict tail-equivalence & power limits.
* `ProbabilityTheory.IsLongTailed`, `ProbabilityTheory.HasLongRightTail`,
  `ProbabilityTheory.IsSubexponentialMeasure`, `ProbabilityTheory.HasSubexponentialRightTail`,
  `ProbabilityTheory.IsSubexponentialCdf`, `ProbabilityTheory.IsSubexponentialMeasure.isLongTailed`,
  `ProbabilityTheory.isSubexponentialMeasure_iff_hasSubexponentialRightTail`,
  `ProbabilityTheory.IsLongTailed.tendsto_one_sub_div_setIntegral_Ioi`,
  `ProbabilityTheory.IsSubexponentialMeasure.tendsto_convolutionPower_div`,
  `ProbabilityTheory.IsSubexponentialMeasure.exists_kesten_bound`: long-tailed & subexponential
  theory, Chistyakov's lemma, convolution-power limits, and Kesten's bound.
* `ProbabilityTheory.SatisfiesJumpConditionZero`, `ProbabilityTheory.SatisfiesJumpCondition`,
  `ProbabilityTheory.isOBrienRegular_iff_satisfiesJumpConditionZero`,
  `ProbabilityTheory.SatisfiesJumpCondition.satisfiesJumpConditionZero`: jump-ratio conditions.
* `ProbabilityTheory.IsSuperHeavyTailed.not_inMaxDomainOfAttraction_any_gev` and sharpness
  witnesses (`expMeasure`, `Measure.dirac`, `geometricMeasure`, `paretoMeasure`).
-/

public section
noncomputable section
open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Functional CDF Right Endpoint, Left Filter, Left Limits, and Jumps -/
section CdfEndpointAndLeftLim
/-- The *right endpoint* `G_* ∈ EReal` of `G : ℝ → ℝ`: `sSup {(x : EReal) | G x < 1}`. -/
def cdfRightEndpoint (G : ℝ → ℝ) : EReal :=
  sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | G x < 1})
/-- Definitional unfolding of `ProbabilityTheory.cdfRightEndpoint`. -/
@[grind =] theorem cdfRightEndpoint_def (G : ℝ → ℝ) :
    cdfRightEndpoint G = sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | G x < 1}) := (rfl)
/-- For any Borel measure `μ` on `ℝ`, `cdfRightEndpoint (cdf μ) = rightEndpoint μ`. -/
@[simp, grind =] theorem cdfRightEndpoint_cdf (μ : Measure ℝ) :
    cdfRightEndpoint (cdf μ) = rightEndpoint μ := by rw [cdfRightEndpoint_def, rightEndpoint_def]
/-- The left-neighborhood filter on `ℝ` approaching `cdfRightEndpoint G` strictly from below. -/
def cdfRightEndpointLeftFilter (G : ℝ → ℝ) : Filter ℝ :=
  comap ((↑) : ℝ → EReal) (𝓝[<] (cdfRightEndpoint G))
/-- Definitional unfolding of `ProbabilityTheory.cdfRightEndpointLeftFilter`. -/
@[grind =] theorem cdfRightEndpointLeftFilter_def (G : ℝ → ℝ) :
    cdfRightEndpointLeftFilter G = comap ((↑) : ℝ → EReal) (𝓝[<] (cdfRightEndpoint G)) := (rfl)
/-- For any Borel measure `μ` on `ℝ`, `cdfRightEndpointLeftFilter (cdf μ)` equals
`rightEndpointLeftFilter μ`. -/
@[simp, grind =] theorem cdfRightEndpointLeftFilter_cdf (μ : Measure ℝ) :
    cdfRightEndpointLeftFilter (cdf μ) = rightEndpointLeftFilter μ := by
  rw [cdfRightEndpointLeftFilter_def, rightEndpointLeftFilter_def, cdfRightEndpoint_cdf]
/-- For any `IsCdf G`, `cdfRightEndpoint G` equals `rightEndpoint` of its Stieltjes measure. -/
theorem IsCdf.cdfRightEndpoint_eq_rightEndpoint_measure {G : ℝ → ℝ} (hG : IsCdf G) :
    cdfRightEndpoint G = rightEndpoint hG.toStieltjesFunction.measure := by
  rw [← cdfRightEndpoint_cdf, hG.cdf_measure]
/-- For `IsCdf G`, `cdfRightEndpointLeftFilter G` equals its Stieltjes measure's left filter. -/
theorem IsCdf.cdfRightEndpointLeftFilter_eq_measure {G : ℝ → ℝ} (hG : IsCdf G) :
    cdfRightEndpointLeftFilter G = rightEndpointLeftFilter hG.toStieltjesFunction.measure := by
  rw [← cdfRightEndpointLeftFilter_cdf, hG.cdf_measure]
/-- For every CDF `G`, `⊥ < cdfRightEndpoint G`. -/
theorem IsCdf.bot_lt_cdfRightEndpoint {G : ℝ → ℝ} (hG : IsCdf G) : ⊥ < cdfRightEndpoint G :=
  hG.cdfRightEndpoint_eq_rightEndpoint_measure ▸ bot_lt_rightEndpoint _
/-- For every CDF `G`, `(x : EReal) < cdfRightEndpoint G ↔ G x < 1`. -/
theorem IsCdf.coe_lt_cdfRightEndpoint_iff {G : ℝ → ℝ} (hG : IsCdf G) {x : ℝ} :
    (x : EReal) < cdfRightEndpoint G ↔ G x < 1 := by
  rw [hG.cdfRightEndpoint_eq_rightEndpoint_measure, coe_lt_rightEndpoint_iff]; simp [hG.cdf_measure]
/-- For every CDF `G`, `cdfRightEndpoint G ≤ (x : EReal) ↔ G x = 1`. -/
theorem IsCdf.cdfRightEndpoint_le_coe_iff {G : ℝ → ℝ} (hG : IsCdf G) {x : ℝ} :
    cdfRightEndpoint G ≤ (x : EReal) ↔ G x = 1 := by
  rw [hG.cdfRightEndpoint_eq_rightEndpoint_measure, rightEndpoint_le_coe_iff]; simp [hG.cdf_measure]
/-- For every CDF `G`, `cdfRightEndpoint G = ⊤ ↔ HasInfiniteRightEndpoint G`. -/
theorem IsCdf.cdfRightEndpoint_eq_top_iff {G : ℝ → ℝ} (hG : IsCdf G) :
    cdfRightEndpoint G = ⊤ ↔ HasInfiniteRightEndpoint G := by
  rw [hG.cdfRightEndpoint_eq_rightEndpoint_measure, rightEndpoint_eq_top_iff,
    hasInfiniteRightEndpoint_iff]; simp [hG.cdf_measure]
/-- When `cdfRightEndpoint G = ⊤`, `cdfRightEndpointLeftFilter G` equals `atTop`. -/
theorem cdfRightEndpointLeftFilter_of_eq_top {G : ℝ → ℝ} (h : cdfRightEndpoint G = ⊤) :
    cdfRightEndpointLeftFilter G = atTop := by
  rw [cdfRightEndpointLeftFilter_def, h, show 𝓝[<] (⊤ : EReal) = 𝓝[≠] (⊤ : EReal) by
    congr 1; ext z; simp [lt_top_iff_ne_top], EReal.nhdsWithin_top, comap_map EReal.coe_injective]
/-- When `cdfRightEndpoint G = (x₀ : EReal)`, `cdfRightEndpointLeftFilter G` equals `𝓝[<] x₀`. -/
theorem cdfRightEndpointLeftFilter_of_eq_coe {G : ℝ → ℝ} {x₀ : ℝ}
    (h : cdfRightEndpoint G = (x₀ : EReal)) : cdfRightEndpointLeftFilter G = 𝓝[<] x₀ := by
  rw [cdfRightEndpointLeftFilter_def, h, nhdsWithin, nhdsWithin, comap_inf, comap_principal,
    EReal.nhds_coe, comap_map EReal.coe_injective, EReal.preimage_coe_Iio]
/-- For every CDF `G`, `cdfRightEndpointLeftFilter G` is nontrivial. -/
theorem IsCdf.neBot_cdfRightEndpointLeftFilter {G : ℝ → ℝ} (hG : IsCdf G) :
    (cdfRightEndpointLeftFilter G).NeBot :=
  hG.cdfRightEndpointLeftFilter_eq_measure ▸ neBot_rightEndpointLeftFilter _
/-- For every CDF `G`, `cdfRightEndpointLeftFilter G` is countably generated. -/
theorem IsCdf.isCountablyGenerated_cdfRightEndpointLeftFilter {G : ℝ → ℝ} (hG : IsCdf G) :
    (cdfRightEndpointLeftFilter G).IsCountablyGenerated :=
  hG.cdfRightEndpointLeftFilter_eq_measure ▸ isCountablyGenerated_rightEndpointLeftFilter _
/-- Along `cdfRightEndpointLeftFilter G`, `G x < 1` holds eventually. -/
theorem IsCdf.eventually_lt_one_cdfRightEndpointLeftFilter {G : ℝ → ℝ} (hG : IsCdf G) :
    ∀ᶠ x in cdfRightEndpointLeftFilter G, G x < 1 := by
  rw [hG.cdfRightEndpointLeftFilter_eq_measure]
  simpa only [hG.cdf_measure] using
    eventually_cdf_lt_one_rightEndpointLeftFilter hG.toStieltjesFunction.measure
/-- For any `x₀ < cdfRightEndpoint G`, `x₀ < x` eventually along `cdfRightEndpointLeftFilter G`. -/
theorem IsCdf.eventually_gt_cdfRightEndpointLeftFilter {G : ℝ → ℝ} (hG : IsCdf G) {x₀ : ℝ}
    (hx₀ : (x₀ : EReal) < cdfRightEndpoint G) : ∀ᶠ x in cdfRightEndpointLeftFilter G, x₀ < x :=
  hG.cdfRightEndpointLeftFilter_eq_measure ▸
    eventually_gt_rightEndpointLeftFilter (hG.cdfRightEndpoint_eq_rightEndpoint_measure ▸ hx₀)
/-- If `(g i : EReal) → cdfRightEndpoint G` and eventually `G (g i) < 1`, then `g` tends to
`cdfRightEndpointLeftFilter G`. -/
theorem IsCdf.tendsto_cdfRightEndpointLeftFilter_of_tendsto_lt {ι : Type*} {l : Filter ι}
    {G : ℝ → ℝ} (hG : IsCdf G) {g : ι → ℝ}
    (hlim : Tendsto (fun i ↦ (g i : EReal)) l (𝓝 (cdfRightEndpoint G)))
    (hlt : ∀ᶠ i in l, G (g i) < 1) : Tendsto g l (cdfRightEndpointLeftFilter G) :=
  hG.cdfRightEndpointLeftFilter_eq_measure ▸ tendsto_rightEndpointLeftFilter_of_tendsto_lt
    (hG.cdfRightEndpoint_eq_rightEndpoint_measure ▸ hlim)
    (by simpa only [hG.cdf_measure] using hlt)
/-- If `G (g i) → 1` and eventually `G (g i) < 1`, then `g → cdfRightEndpointLeftFilter G`. -/
theorem IsCdf.tendsto_cdfRightEndpointLeftFilter_of_tendsto_apply {ι : Type*} {l : Filter ι}
    {G : ℝ → ℝ} (hG : IsCdf G) {g : ι → ℝ} (hGlim : Tendsto (fun i ↦ G (g i)) l (𝓝 1))
    (hlt : ∀ᶠ i in l, G (g i) < 1) : Tendsto g l (cdfRightEndpointLeftFilter G) := by
  refine hG.tendsto_cdfRightEndpointLeftFilter_of_tendsto_lt (tendsto_order.mpr ⟨fun a ha ↦ ?_,
    fun b hb ↦ hlt.mono fun i hi ↦ (hG.coe_lt_cdfRightEndpoint_iff.mpr hi).trans hb⟩) hlt
  rcases eq_or_ne a ⊥ with rfl | hbot
  · exact Eventually.of_forall fun i ↦ EReal.bot_lt_coe (g i)
  · lift a to ℝ using ⟨(ha.trans_le le_top).ne, hbot⟩ with r
    filter_upwards [hGlim.eventually (Ioi_mem_nhds (hG.coe_lt_cdfRightEndpoint_iff.mp ha))]
      with i hi
    exact EReal.coe_lt_coe_iff.mpr (lt_of_not_ge fun hle ↦ hi.not_ge (hG.monotone hle))

/-- Left limit `G(x-)` of `G : ℝ → ℝ` at `x : ℝ`, defined via `Function.leftLim`. -/
def cdfLeftLim (G : ℝ → ℝ) (x : ℝ) : ℝ := Function.leftLim G x
/-- Function-level unfolding of `ProbabilityTheory.cdfLeftLim`. -/
@[grind =] theorem cdfLeftLim_def (G : ℝ → ℝ) : cdfLeftLim G = Function.leftLim G := (rfl)
/-- Pointwise evaluation of `ProbabilityTheory.cdfLeftLim`. -/
theorem cdfLeftLim_apply (G : ℝ → ℝ) (x : ℝ) : cdfLeftLim G x = Function.leftLim G x := (rfl)
/-- For any CDF `G`, `G` converges to `cdfLeftLim G x` along `𝓝[<] x`. -/
theorem IsCdf.tendsto_cdfLeftLim {G : ℝ → ℝ} (hG : IsCdf G) (x : ℝ) :
    Tendsto G (𝓝[<] x) (𝓝 (cdfLeftLim G x)) := hG.monotone.tendsto_leftLim x
/-- For any CDF `G` and `x ≤ y`, `cdfLeftLim G x ≤ G y`. -/
theorem IsCdf.cdfLeftLim_le {G : ℝ → ℝ} (hG : IsCdf G) {x y : ℝ} (hxy : x ≤ y) :
    cdfLeftLim G x ≤ G y := hG.monotone.leftLim_le hxy
/-- For any CDF `G` and `x < y`, `G x ≤ cdfLeftLim G y`. -/
theorem IsCdf.le_cdfLeftLim {G : ℝ → ℝ} (hG : IsCdf G) {x y : ℝ} (hxy : x < y) :
    G x ≤ cdfLeftLim G y := hG.monotone.le_leftLim hxy
/-- For any CDF `G`, `cdfLeftLim G x ≤ G x`. -/
theorem IsCdf.cdfLeftLim_le_self {G : ℝ → ℝ} (hG : IsCdf G) (x : ℝ) : cdfLeftLim G x ≤ G x :=
  hG.cdfLeftLim_le le_rfl
/-- For any CDF `G`, `cdfLeftLim G` is monotone non-decreasing. -/
theorem IsCdf.monotone_cdfLeftLim {G : ℝ → ℝ} (hG : IsCdf G) : Monotone (cdfLeftLim G) :=
  hG.monotone.leftLim
/-- For any CDF `G`, `0 ≤ cdfLeftLim G x`. -/
theorem IsCdf.cdfLeftLim_nonneg {G : ℝ → ℝ} (hG : IsCdf G) (x : ℝ) : 0 ≤ cdfLeftLim G x :=
  (hG.nonneg (x - 1)).trans (hG.le_cdfLeftLim (sub_one_lt x))
/-- For any CDF `G`, `cdfLeftLim G x ≤ 1`. -/
theorem IsCdf.cdfLeftLim_le_one {G : ℝ → ℝ} (hG : IsCdf G) (x : ℝ) : cdfLeftLim G x ≤ 1 :=
  (hG.cdfLeftLim_le_self x).trans (hG.le_one x)
/-- At every continuity point `x` of `G`, `cdfLeftLim G x = G x`. -/
theorem cdfLeftLim_eq_self_of_continuousAt {G : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt G x) :
    cdfLeftLim G x = G x := hc.continuousWithinAt.leftLim_eq
/-- For a Borel probability measure `μ` on `ℝ`, `cdfLeftLim (cdf μ) x = μ.real (Iio x)`. -/
theorem cdfLeftLim_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdfLeftLim (cdf μ) x = μ.real (Iio x) := Measure.leftLim_cdf μ x
/-- Left-continuity of `G` at its right endpoint is equivalent to
`Tendsto G (cdfRightEndpointLeftFilter G) (𝓝 1)`. -/
theorem IsCdf.tendsto_one_cdfRightEndpointLeftFilter_iff {G : ℝ → ℝ} (hG : IsCdf G) :
    Tendsto G (cdfRightEndpointLeftFilter G) (𝓝 1) ↔
      ∀ x₀ : ℝ, cdfRightEndpoint G = (x₀ : EReal) → cdfLeftLim G x₀ = 1 := by
  refine ⟨fun hlim x₀ hx₀ ↦ tendsto_nhds_unique (hG.tendsto_cdfLeftLim x₀)
    (cdfRightEndpointLeftFilter_of_eq_coe hx₀ ▸ hlim), fun hfin ↦ ?_⟩
  rcases eq_or_ne (cdfRightEndpoint G) ⊤ with htop | hntop
  · rw [cdfRightEndpointLeftFilter_of_eq_top htop]; exact hG.tendsto_atTop
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, cdfRightEndpoint G = (x₀ : EReal) := by
      lift cdfRightEndpoint G to ℝ using ⟨hntop, hG.bot_lt_cdfRightEndpoint.ne'⟩ with x₀
      exact ⟨x₀, rfl⟩
    rw [cdfRightEndpointLeftFilter_of_eq_coe hx₀]
    simpa only [hfin x₀ hx₀] using hG.tendsto_cdfLeftLim x₀
/-- Jump size `ΔG(x) = G(x) - G(x-)` of `G : ℝ → ℝ` at `x : ℝ`. -/
def cdfJump (G : ℝ → ℝ) (x : ℝ) : ℝ := G x - cdfLeftLim G x
/-- Function-level unfolding of `ProbabilityTheory.cdfJump`. -/
@[grind =] theorem cdfJump_def (G : ℝ → ℝ) : cdfJump G = fun x ↦ G x - cdfLeftLim G x := (rfl)
/-- Pointwise evaluation of `ProbabilityTheory.cdfJump`. -/
theorem cdfJump_apply (G : ℝ → ℝ) (x : ℝ) : cdfJump G x = G x - cdfLeftLim G x := (rfl)
/-- For any CDF `G`, `0 ≤ cdfJump G x`. -/
theorem IsCdf.cdfJump_nonneg {G : ℝ → ℝ} (hG : IsCdf G) (x : ℝ) : 0 ≤ cdfJump G x :=
  sub_nonneg.mpr (hG.cdfLeftLim_le_self x)
/-- At every continuity point `x` of `G`, `cdfJump G x = 0`. -/
theorem cdfJump_eq_zero_of_continuousAt {G : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt G x) :
    cdfJump G x = 0 := by rw [cdfJump_apply, cdfLeftLim_eq_self_of_continuousAt hc, sub_self]
/-- A CDF `G` is continuous at `x` iff its jump `cdfJump G x` vanishes. -/
theorem IsCdf.cdfJump_eq_zero_iff_continuousAt {G : ℝ → ℝ} (hG : IsCdf G) (x : ℝ) :
    cdfJump G x = 0 ↔ ContinuousAt G x := by
  refine ⟨fun h0 ↦ continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp ?_, hG.continuousWithinAt_Ici x⟩,
    cdfJump_eq_zero_of_continuousAt⟩
  simpa only [ContinuousWithinAt, show cdfLeftLim G x = G x by linarith [cdfJump_apply G x]]
    using hG.tendsto_cdfLeftLim x

end CdfEndpointAndLeftLim

/-! ### 2. O'Brien Regularity and O'Brien's (1974) Theorem 2 -/

section OBrienRegular

/-- A cumulative distribution function `G : ℝ → ℝ` is *regular in the sense of O'Brien* if it is
left-continuous at its right endpoint (`Tendsto G (cdfRightEndpointLeftFilter G) (𝓝 1)`) and
`(1 - G(x-)) / (1 - G(x)) → 1` along `cdfRightEndpointLeftFilter G`. -/
def IsOBrienRegular (G : ℝ → ℝ) : Prop :=
  IsCdf G ∧
    Tendsto G (cdfRightEndpointLeftFilter G) (𝓝 1) ∧
    Tendsto (fun x ↦ (1 - cdfLeftLim G x) / (1 - G x)) (cdfRightEndpointLeftFilter G) (𝓝 1)
/-- Unfolding of `ProbabilityTheory.IsOBrienRegular`. -/
@[simp, grind =] theorem isOBrienRegular_iff {G : ℝ → ℝ} :
    IsOBrienRegular G ↔
      IsCdf G ∧ Tendsto G (cdfRightEndpointLeftFilter G) (𝓝 1) ∧
        Tendsto (fun x ↦ (1 - cdfLeftLim G x) / (1 - G x))
          (cdfRightEndpointLeftFilter G) (𝓝 1) :=
  Iff.rfl
/-- Every continuous cumulative distribution function is O'Brien regular. -/
theorem isOBrienRegular_of_continuous {G : ℝ → ℝ} (hG : IsCdf G) (hcont : Continuous G) :
    IsOBrienRegular G := by
  refine ⟨hG, hG.tendsto_one_cdfRightEndpointLeftFilter_iff.mpr fun x₀ hx₀ ↦ ?_,
    tendsto_const_nhds.congr' <| hG.eventually_lt_one_cdfRightEndpointLeftFilter.mono fun x hx ↦ ?_⟩
  · rw [cdfLeftLim_eq_self_of_continuousAt hcont.continuousAt]
    exact hG.cdfRightEndpoint_le_coe_iff.mp hx₀.le
  · dsimp only
    rw [cdfLeftLim_eq_self_of_continuousAt hcont.continuousAt, div_self (sub_pos.mpr hx).ne']

private theorem tendsto_apply_one_of_tendsto_mul_one_sub {G : ℝ → ℝ} {v : ℕ → ℝ} {τ : ℝ}
    (hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (v n))) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ ↦ G (v n)) atTop (𝓝 1) := by
  have hdiv := hmul.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at hdiv
  have hsub : Tendsto (fun n : ℕ ↦ 1 - G (v n)) atTop (𝓝 0) :=
    hdiv.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp only [Function.comp_apply]; field_simp [Nat.cast_ne_zero.mpr hn.ne'])
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub

private theorem tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow {G : ℝ → ℝ} (hG : IsCdf G)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {v : ℕ → ℝ}
    (hpow : Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (v n))) atTop (𝓝 (-Real.log γ)) ∧
      Tendsto v atTop (cdfRightEndpointLeftFilter G) := by
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (v n))) atTop (𝓝 (-Real.log γ)) :=
    (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun n ↦ hG.mem_Icc (v n))).mp
      (by simpa only [neg_neg, exp_log hγ.1] using hpow)
  have hlt : ∀ᶠ n : ℕ in atTop, G (v n) < 1 := by
    filter_upwards [hmul.eventually (Ioi_mem_nhds (neg_pos.mpr (Real.log_neg hγ.1 hγ.2))),
      eventually_gt_atTop 0] with n hn hn0
    have : 0 < 1 - G (v n) := by nlinarith [(Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)]
    linarith
  exact ⟨hmul, hG.tendsto_cdfRightEndpointLeftFilter_of_tendsto_apply
    (tendsto_apply_one_of_tendsto_mul_one_sub hmul) hlt⟩

private theorem exists_index_sandwich_le {G : ℝ → ℝ} (hG : IsCdf G) {v : ℕ → ℝ}
    (hG1 : Tendsto (fun n : ℕ ↦ G (v n)) atTop (𝓝 1)) {N : ℕ} {x : ℝ} (hxN : v N < x)
    (hx1 : G x < 1) : ∃ j : ℕ, N ≤ j ∧ v j < x ∧ x ≤ v (j + 1) := by
  have hex : ∃ m : ℕ, N ≤ m ∧ x ≤ v m :=
    let ⟨m, hmN, hGm⟩ := ((eventually_ge_atTop N).and (hG1.eventually (Ioi_mem_nhds hx1))).exists
    ⟨m, hmN, le_of_not_gt fun hlt ↦ hGm.not_ge (hG.monotone hlt.le)⟩
  classical
  have hm := Nat.find_spec hex
  have hm_gt : N < Nat.find hex := lt_of_le_of_ne hm.1 fun heq ↦ hxN.not_ge (heq ▸ hm.2)
  exact ⟨Nat.find hex - 1, Nat.le_sub_one_of_lt hm_gt, lt_of_not_ge fun hle ↦
    Nat.find_min hex (by omega) ⟨Nat.le_sub_one_of_lt hm_gt, hle⟩,
    by rw [Nat.sub_add_cancel (Nat.one_le_of_lt hm_gt)]; exact hm.2⟩

private theorem exists_index_sandwich_lt {G : ℝ → ℝ} (hG : IsCdf G) {v : ℕ → ℝ}
    (hG1 : Tendsto (fun n : ℕ ↦ G (v n)) atTop (𝓝 1)) {N : ℕ} {x : ℝ} (hxN : v N < x)
    (hx1 : G x < 1) : ∃ j : ℕ, N ≤ j ∧ v j ≤ x ∧ x < v (j + 1) := by
  have hex : ∃ m : ℕ, N ≤ m ∧ x < v m :=
    let ⟨m, hmN, hGm⟩ := ((eventually_ge_atTop N).and (hG1.eventually (Ioi_mem_nhds hx1))).exists
    ⟨m, hmN, lt_of_not_ge fun hle ↦ hGm.not_ge (hG.monotone hle)⟩
  classical
  have hm := Nat.find_spec hex
  have hm_gt : N < Nat.find hex := lt_of_le_of_ne hm.1 fun heq ↦ hxN.not_gt (heq ▸ hm.2)
  exact ⟨Nat.find hex - 1, Nat.le_sub_one_of_lt hm_gt, le_of_not_gt fun hlt ↦
    Nat.find_min hex (by omega) ⟨Nat.le_sub_one_of_lt hm_gt, hlt⟩,
    by rw [Nat.sub_add_cancel (Nat.one_le_of_lt hm_gt)]; exact hm.2⟩

/-- **O'Brien's (1974) regularity characterization**: for a cumulative distribution function
`G : ℝ → ℝ`, the following are equivalent:
1. `IsOBrienRegular G`;
2. there exist `γ ∈ (0, 1)` and a sequence `v : ℕ → ℝ` with `G (v n) ^ n → γ`;
3. for every `γ ∈ (0, 1)`, there exists a monotone sequence `v : ℕ → ℝ` with `G (v n) ^ n → γ`. -/
theorem tfae_isOBrienRegular {G : ℝ → ℝ} (hG : IsCdf G) : List.TFAE [
    IsOBrienRegular G,
    ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ v : ℕ → ℝ, Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ),
    ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ v : ℕ → ℝ, Monotone v ∧
      Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ)] := by
  tfae_have 3 → 2
  | h => let ⟨v, _, hv⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩; ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      v, hv⟩
  tfae_have 1 → 3
  | hreg => fun γ hγ ↦ by
    let τ : ℝ := -Real.log γ; have hτ : 0 < τ := neg_pos.mpr (Real.log_neg hγ.1 hγ.2)
    let p : ℕ → ℝ := fun n ↦ 1 - τ / max (n : ℝ) (2 * τ)
    have hp_mem (n : ℕ) : p n ∈ Ioo (0 : ℝ) 1 := by
      have hden_pos : 0 < max (n : ℝ) (2 * τ) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hle : τ / max (n : ℝ) (2 * τ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden_pos two_pos]; linarith [le_max_right (n : ℝ) (2 * τ)]
      exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith [div_pos hτ hden_pos]⟩
    have hp_mono : Monotone p := fun m n hmn ↦ by
      have hm_pos : 0 < max (m : ℝ) (2 * τ) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have := div_le_div_of_nonneg_left hτ.le hm_pos (max_le_max_right _ (Nat.cast_le.mpr hmn))
      dsimp [p]; linarith
    let v : ℕ → ℝ := fun n ↦ genInvCdf G (p n)
    have hleft_le (n : ℕ) : cdfLeftLim G (v n) ≤ p n :=
      le_of_tendsto (hG.tendsto_cdfLeftLim (v n)) (eventually_nhdsWithin_of_forall fun _ hy ↦
        ((hG.lt_genInvCdf_iff (hp_mem n).1 (hp_mem n).2).mp hy).le)
    have hv_lt1 (n : ℕ) : G (v n) < 1 := by
      rcases eq_or_ne (cdfRightEndpoint G) ⊤ with htop | hntop
      · exact (hasInfiniteRightEndpoint_iff.mp (hG.cdfRightEndpoint_eq_top_iff.mp htop)) (v n)
      · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, cdfRightEndpoint G = (x₀ : EReal) := by
          lift cdfRightEndpoint G to ℝ using ⟨hntop, hG.bot_lt_cdfRightEndpoint.ne'⟩ with x₀
          exact ⟨x₀, rfl⟩
        refine hG.coe_lt_cdfRightEndpoint_iff.mp (hx₀ ▸ EReal.coe_lt_coe_iff.mpr ?_)
        by_contra! hle
        exact (hp_mem n).2.not_ge ((hG.tendsto_one_cdfRightEndpointLeftFilter_iff.mp hreg.2.1
          x₀ hx₀).symm.trans_le ((hG.monotone_cdfLeftLim hle).trans (hleft_le n)))
    have hv_filter : Tendsto v atTop (cdfRightEndpointLeftFilter G) := by
      refine hG.tendsto_cdfRightEndpointLeftFilter_of_tendsto_lt ?_ (Eventually.of_forall hv_lt1)
      let _ := hG.isProbabilityMeasure_measure
      have hp_lim : Tendsto p atTop (𝓝[<] 1) := tendsto_nhdsWithin_iff.mpr ⟨by
        simpa [p] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop
          (tendsto_atTop_mono (fun n : ℕ ↦ le_max_left (n : ℝ) (2 * τ))
            tendsto_natCast_atTop_atTop)), Eventually.of_forall fun n ↦ (hp_mem n).2⟩
      have hq := (tendsto_quantile_nhdsLT_one_rightEndpoint hG.toStieltjesFunction.measure).comp
        hp_lim
      rw [← hG.cdfRightEndpoint_eq_rightEndpoint_measure] at hq
      exact hq.congr fun n ↦ by simp only [Function.comp_apply, hG.quantile_measure, v]
    have hrat_lim : Tendsto (fun n : ℕ ↦ (1 - p n) / (1 - G (v n))) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hreg.2.2.comp hv_filter)
        (Eventually.of_forall fun n ↦ (one_le_div (sub_pos.mpr (hv_lt1 n))).mpr
          (by linarith [hG.le_apply_genInvCdf (hp_mem n).2]))
        (Eventually.of_forall fun n ↦
          div_le_div_of_nonneg_right (by linarith [hleft_le n]) (sub_pos.mpr (hv_lt1 n)).le)
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - G (v n))) atTop (𝓝 τ) := by
      have hnp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p n)) atTop (𝓝 τ) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop (⌈2 * τ⌉₊ + 1)).mono fun n hn ↦ by
          have hnR : 2 * τ ≤ (n : ℝ) := (Nat.le_ceil (2 * τ)).trans
            (by linarith [(by exact_mod_cast hn : (⌈2 * τ⌉₊ : ℝ) + 1 ≤ n)])
          dsimp [p]; rw [sub_sub_cancel, max_eq_left hnR, mul_div_cancel₀ _ (by linarith)])
      simpa only [inv_one, mul_one] using (hnp.mul (hrat_lim.inv₀ one_ne_zero)).congr fun n ↦ by
        field_simp [(sub_pos.mpr (hp_mem n).2).ne', (sub_pos.mpr (hv_lt1 n)).ne']
    refine ⟨v, fun m n hmn ↦ hG.genInvCdf_mono (hp_mem m).1 (hp_mono hmn) (hp_mem n).2, ?_⟩
    simpa only [τ, neg_neg, exp_log hγ.1] using (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun n ↦ hG.mem_Icc (v n))).mpr hmul
  tfae_have 2 → 1
  | ⟨γ, hγ, v, hpow⟩ => by
    obtain ⟨hmul, hv_filter⟩ := tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow hG hγ hpow
    have hG1 := tendsto_apply_one_of_tendsto_mul_one_sub hmul
    let τ : ℝ := -Real.log γ; have hτ : 0 < τ := neg_pos.mpr (Real.log_neg hγ.1 hγ.2)
    refine ⟨hG, hG.tendsto_one_cdfRightEndpointLeftFilter_iff.mpr fun x₀ hx₀ ↦ tendsto_nhds_unique
      ((hG.tendsto_cdfLeftLim x₀).comp (cdfRightEndpointLeftFilter_of_eq_coe hx₀ ▸ hv_filter)) hG1,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    let δ : ℝ := min (1 / 4) (ε / (8 + 4 * ε))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ_bound : (1 + δ) / (1 - δ) < 1 + ε / 2 := by
      have h2 : δ * (8 + 4 * ε) ≤ ε := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      rw [div_lt_iff₀ (sub_pos.mpr hδ_lt1)]; nlinarith
    let gap : ℝ := (1 + ε) / ((1 + δ) / (1 - δ)) - 1
    have hgap : 0 < gap := by
      dsimp [gap]; rw [sub_pos, one_lt_div (div_pos (by linarith) (sub_pos.mpr hδ_lt1))]; linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hmul.eventually
      (Ioo_mem_nhds (by nlinarith : (1 - δ) * τ < τ) (by nlinarith : τ < (1 + δ) * τ))).and
      ((hv_filter.eventually hG.eventually_lt_one_cdfRightEndpointLeftFilter).and
        (eventually_ge_atTop (max 1 (⌈1 / gap⌉₊ + 1)))))
    have hN_ge1 : 1 ≤ N := (le_max_left 1 _).trans (hN N le_rfl).2.2
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans_le hN_ge1)
    have hN_ratio : ((N + 1 : ℝ) / N) * ((1 + δ) / (1 - δ)) < 1 + ε := by
      have hceil : (⌈1 / gap⌉₊ : ℝ) + 1 ≤ N := by
        exact_mod_cast (le_max_right 1 _).trans (hN N le_rfl).2.2
      have hinv : (N : ℝ)⁻¹ < gap := by
        rw [inv_lt_iff_one_lt_mul₀ hN_pos]
        linarith [(div_lt_iff₀ hgap).mp ((Nat.le_ceil _).trans_lt (by linarith) : 1 / gap < N)]
      refine (lt_div_iff₀ (div_pos (by linarith) (sub_pos.mpr hδ_lt1))).mp ?_
      rw [add_div, div_self hN_pos.ne', one_div]; dsimp [gap] at hinv; linarith
    filter_upwards [hG.eventually_gt_cdfRightEndpointLeftFilter
        (hG.coe_lt_cdfRightEndpoint_iff.mpr (hN N le_rfl).2.1),
      hG.eventually_lt_one_cdfRightEndpointLeftFilter] with x hxN hx1
    have h1x_pos : 0 < 1 - G x := sub_pos.mpr hx1
    have hge1 : 1 ≤ (1 - cdfLeftLim G x) / (1 - G x) :=
      (one_le_div h1x_pos).mpr (by linarith [hG.cdfLeftLim_le_self x])
    obtain ⟨j, hj_geN, hvj_lt, hxv_le⟩ := exists_index_sandwich_le hG hG1 hxN hx1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (zero_lt_one.trans_le (hN_ge1.trans hj_geN))
    have hm_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have hNj := hN j hj_geN; have hNm := hN (j + 1) (hj_geN.trans (Nat.le_succ j))
    have h1m_pos : 0 < 1 - G (v (j + 1)) := sub_pos.mpr hNm.2.1
    have hupper : (1 - cdfLeftLim G x) / (1 - G x) ≤ (((j + 1 : ℕ) : ℝ) / j) *
        (((j : ℝ) * (1 - G (v j))) / (((j + 1 : ℕ) : ℝ) * (1 - G (v (j + 1))))) := by
      rw [show (((j + 1 : ℕ) : ℝ) / j) *
            (((j : ℝ) * (1 - G (v j))) / (((j + 1 : ℕ) : ℝ) * (1 - G (v (j + 1))))) =
          (1 - G (v j)) / (1 - G (v (j + 1))) by field_simp [hj_pos.ne', hm_pos.ne', h1m_pos.ne']]
      exact (div_le_div_of_nonneg_right (by linarith [hG.le_cdfLeftLim hvj_lt]) h1x_pos.le).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr (hG.le_one _)) h1m_pos
          (by linarith [hG.monotone hxv_le]))
    have hmj_le : ((j + 1 : ℕ) : ℝ) / j ≤ (N + 1 : ℝ) / N := by
      have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj_geN
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self hj_pos.ne', add_div, div_self hN_pos.ne']
      linarith [div_le_div_of_nonneg_left zero_le_one hN_pos hjN]
    have htau_ratio : ((j : ℝ) * (1 - G (v j))) / (((j + 1 : ℕ) : ℝ) * (1 - G (v (j + 1)))) ≤
        (1 + δ) / (1 - δ) := by
      have h1 := (div_le_div_of_nonneg_right hNj.1.2.le (mul_pos hm_pos h1m_pos).le).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hδ_lt1) hτ) hNm.1.1.le)
      rwa [mul_div_mul_right _ _ hτ.ne'] at h1
    have hlt_eps : (1 - cdfLeftLim G x) / (1 - G x) < 1 + ε :=
      (hupper.trans (mul_le_mul hmj_le htau_ratio
        (div_nonneg (mul_nonneg hj_pos.le (sub_nonneg.mpr (hG.le_one _)))
          (mul_pos hm_pos h1m_pos).le) (by positivity))).trans_lt hN_ratio
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge1)]; linarith
  tfae_finish

/-- O'Brien's regularity criterion (existence form): a CDF `G` is O'Brien regular iff there exist
`γ ∈ (0, 1)` and `v : ℕ → ℝ` with `G (v n) ^ n → γ`. -/
theorem isOBrienRegular_iff_exists_tendsto_pow {G : ℝ → ℝ} (hG : IsCdf G) :
    IsOBrienRegular G ↔
      ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ v : ℕ → ℝ, Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ) :=
  (tfae_isOBrienRegular hG).out 1 2
/-- O'Brien's regularity criterion (universal monotone form): a CDF `G` is O'Brien regular iff for
every `γ ∈ (0, 1)`, there exists a monotone `v : ℕ → ℝ` with `G (v n) ^ n → γ`. -/
theorem isOBrienRegular_iff_forall_exists_monotone_tendsto_pow {G : ℝ → ℝ} (hG : IsCdf G) :
    IsOBrienRegular G ↔
      ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ v : ℕ → ℝ, Monotone v ∧
        Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ) :=
  (tfae_isOBrienRegular hG).out 1 3
/-- Raising a CDF `G` to any positive real power `c > 0` yields a CDF. -/
theorem IsCdf.rpow {G : ℝ → ℝ} (hG : IsCdf G) {c : ℝ} (hc : 0 < c) :
    IsCdf (fun x ↦ (G x) ^ c) := by
  have hcont : Continuous (fun u : ℝ ↦ u ^ c) := continuous_id.rpow_const fun _ ↦ Or.inr hc.le
  refine isCdf_iff.mpr ⟨fun x y hxy ↦ rpow_le_rpow (hG.nonneg x) (hG.monotone hxy) hc.le,
    fun x ↦ hcont.continuousAt.comp_continuousWithinAt (hG.continuousWithinAt_Ici x),
    by simpa [Function.comp_def, zero_rpow hc.ne'] using (hcont.tendsto 0).comp hG.tendsto_atBot,
    by simpa [Function.comp_def, one_rpow] using (hcont.tendsto 1).comp hG.tendsto_atTop⟩
/-- Positive real powers preserve `cdfRightEndpoint` for cumulative distribution functions. -/
theorem cdfRightEndpoint_rpow {G : ℝ → ℝ} (hG : IsCdf G) {c : ℝ} (hc : 0 < c) :
    cdfRightEndpoint (fun x ↦ (G x) ^ c) = cdfRightEndpoint G := by
  simp only [cdfRightEndpoint_def]; congr 2; ext x; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ lt_of_le_of_ne (hG.le_one x) fun h1 ↦ by
      rw [h1, one_rpow] at h; exact lt_irrefl 1 h,
    fun h ↦ rpow_lt_one (hG.nonneg x) h hc⟩
/-- For any CDF `G` and `0 < c`, `x ↦ (G x) ^ c` is O'Brien regular iff `G` is O'Brien regular. -/
theorem isOBrienRegular_rpow_iff {G : ℝ → ℝ} (hG : IsCdf G) {c : ℝ} (hc : 0 < c) :
    IsOBrienRegular (fun x ↦ (G x) ^ c) ↔ IsOBrienRegular G := by
  have fwd : ∀ {F : ℝ → ℝ} (hF : IsCdf F) {a : ℝ} (ha : 0 < a),
      IsOBrienRegular F → IsOBrienRegular (fun x ↦ (F x) ^ a) := fun {F} hF {a} ha hreg ↦ by
    obtain ⟨γ, hγ, v, hv⟩ := (isOBrienRegular_iff_exists_tendsto_pow hF).mp hreg
    refine (isOBrienRegular_iff_exists_tendsto_pow (hF.rpow ha)).mpr
      ⟨γ ^ a, ⟨rpow_pos_of_pos hγ.1 a, rpow_lt_one hγ.1.le hγ.2 ha⟩, v,
      (((continuous_id.rpow_const fun _ ↦ Or.inr ha.le).tendsto γ).comp hv).congr fun n ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [← rpow_natCast _ n, ← rpow_mul (hF.nonneg _), ← rpow_natCast _ n,
          ← rpow_mul (hF.nonneg _), mul_comm]⟩
  exact ⟨fun h ↦ (show (fun x ↦ ((G x) ^ c) ^ c⁻¹) = G by
    ext x; rw [← rpow_mul (hG.nonneg x), mul_inv_cancel₀ hc.ne', rpow_one]) ▸
      fwd (hG.rpow hc) (inv_pos.mpr hc) h, fwd hG hc⟩

end OBrienRegular

/-! ### 3. Strict Tail-Equivalence and Uniform Power-Convergence Characterization -/

section StrictTailEquivalence

/-- Two distribution functions `G, H : ℝ → ℝ` are *strictly tail-equivalent* if they have the same
right endpoint and `(1 - H x) / (1 - G x) → 1` along `cdfRightEndpointLeftFilter G`. -/
def IsStrictlyTailEquivalent (G H : ℝ → ℝ) : Prop :=
  cdfRightEndpoint G = cdfRightEndpoint H ∧
    Tendsto (fun x ↦ (1 - H x) / (1 - G x)) (cdfRightEndpointLeftFilter G) (𝓝 1)
/-- Unfolding of `ProbabilityTheory.IsStrictlyTailEquivalent`. -/
@[simp, grind =] theorem isStrictlyTailEquivalent_iff {G H : ℝ → ℝ} :
    IsStrictlyTailEquivalent G H ↔
      cdfRightEndpoint G = cdfRightEndpoint H ∧
        Tendsto (fun x ↦ (1 - H x) / (1 - G x)) (cdfRightEndpointLeftFilter G) (𝓝 1) := Iff.rfl
/-- Every cumulative distribution function is strictly tail-equivalent to itself. -/
theorem IsStrictlyTailEquivalent.refl {G : ℝ → ℝ} (hG : IsCdf G) :
    IsStrictlyTailEquivalent G G :=
  ⟨rfl, tendsto_const_nhds.congr' <| hG.eventually_lt_one_cdfRightEndpointLeftFilter.mono fun _ hx ↦
    (div_self (sub_pos.mpr hx).ne').symm⟩
/-- Strict tail-equivalence is symmetric. -/
theorem IsStrictlyTailEquivalent.symm {G H : ℝ → ℝ} (h : IsStrictlyTailEquivalent G H) :
    IsStrictlyTailEquivalent H G :=
  ⟨h.1.symm, (by simp only [cdfRightEndpointLeftFilter_def, h.1] :
    cdfRightEndpointLeftFilter H = cdfRightEndpointLeftFilter G) ▸
      by simpa only [inv_one, inv_div] using h.2.inv₀ one_ne_zero⟩
/-- Strict tail-equivalence is transitive. -/
theorem IsStrictlyTailEquivalent.trans {F G H : ℝ → ℝ} (h₁ : IsStrictlyTailEquivalent F G)
    (h₂ : IsStrictlyTailEquivalent G H) : IsStrictlyTailEquivalent F H := by
  have hfilt : cdfRightEndpointLeftFilter G = cdfRightEndpointLeftFilter F := by
    simp only [cdfRightEndpointLeftFilter_def, h₁.1]
  have hprod := (hfilt ▸ h₂.2).mul h₁.2; rw [mul_one] at hprod
  refine ⟨h₁.1.trans h₂.1, hprod.congr' ?_⟩
  filter_upwards [h₁.2.eventually (Ioi_mem_nhds (zero_lt_one' ℝ))] with x hx
  exact div_mul_div_cancel₀ fun h0 ↦ by rw [h0, zero_div] at hx; exact lt_irrefl 0 hx
/-- Strict tail-equivalence transfers O'Brien regularity from `G` to any CDF `H`. -/
theorem IsOBrienRegular.of_isStrictlyTailEquivalent {G H : ℝ → ℝ} (hG : IsOBrienRegular G)
    (hH : IsCdf H) (heq : IsStrictlyTailEquivalent G H) : IsOBrienRegular H := by
  obtain ⟨γ, hγ, v, hv⟩ := (isOBrienRegular_iff_exists_tendsto_pow hG.1).mp hG
  obtain ⟨hmulG, hv_filter⟩ := tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow hG.1 hγ hv
  have hmulH : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - H (v n))) atTop (𝓝 (-Real.log γ)) := by
    have hprod := hmulG.mul (heq.2.comp hv_filter); rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hv_filter.eventually hG.1.eventually_lt_one_cdfRightEndpointLeftFilter]
      with n hn
    dsimp only [Function.comp_apply]; field_simp [(sub_pos.mpr hn).ne']
  exact (isOBrienRegular_iff_exists_tendsto_pow hH).mpr ⟨γ, hγ, v, by
    simpa only [neg_neg, exp_log hγ.1] using (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun n ↦ hH.mem_Icc (v n))).mpr hmulH⟩

private theorem pow_sub_pow_le_of_one_sub_le {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 1 ≤ C) (h1 : 1 - a ≤ C * (1 - b)) (n : ℕ) : b ^ n - a ^ n ≤ C - 1 := by
  cases n with
  | zero => simp [sub_nonneg.mpr hC]
  | succ m =>
    have hb0 : 0 ≤ b := ha.trans hab
    have hsum_le : ∑ i ∈ Finset.range (m + 1), b ^ i * a ^ (m - i) ≤ (m + 1 : ℝ) * b ^ m :=
      (Finset.sum_le_sum fun i hi ↦ by
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc b ^ i * a ^ (m - i) ≤ b ^ i * b ^ (m - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb0 i)
          _ = b ^ m := by rw [← pow_add, Nat.add_sub_of_le him]).trans_eq (by simp)
    have hgeom_eq : b ^ (m + 1) - a ^ (m + 1) =
        (b - a) * ∑ i ∈ Finset.range (m + 1), b ^ i * a ^ (m - i) := by
      rw [mul_comm]; simpa [Nat.add_sub_cancel] using (geom_sum₂_mul b a (m + 1)).symm
    have hbm_le : ((m + 1 : ℝ) * b ^ m) * (1 - b) ≤ 1 := by
      have hsum_ge : (m + 1 : ℝ) * b ^ m ≤ ∑ i ∈ Finset.range (m + 1), b ^ i := by
        simpa using Finset.sum_le_sum fun i hi ↦
          pow_le_pow_of_le_one hb0 hb (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have hmul := mul_le_mul_of_nonneg_right hsum_ge (sub_nonneg.mpr hb)
      linarith [geom_sum_mul b (m + 1), pow_nonneg hb0 (m + 1)]
    calc b ^ (m + 1) - a ^ (m + 1)
        ≤ (b - a) * ((m + 1 : ℝ) * b ^ m) :=
          hgeom_eq ▸ mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hab)
      _ ≤ (C - 1) * (((m + 1 : ℝ) * b ^ m) * (1 - b)) := by
          have := mul_le_mul_of_nonneg_right (by linarith : b - a ≤ (C - 1) * (1 - b))
            (by positivity : 0 ≤ (m + 1 : ℝ) * b ^ m)
          linarith
      _ ≤ C - 1 := by simpa using mul_le_mul_of_nonneg_left hbm_le (sub_nonneg.mpr hC)

/-- For cumulative distribution functions `G` and `H`, `|G x ^ n - H x ^ n|` is bounded above. -/
theorem bddAbove_range_abs_pow_sub {G H : ℝ → ℝ} (hG : IsCdf G) (hH : IsCdf H) (n : ℕ) :
    BddAbove (range fun x : ℝ ↦ |(G x) ^ n - (H x) ^ n|) := by
  refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
  exact abs_le.mpr
    ⟨by linarith [pow_nonneg (hG.nonneg x) n, pow_le_one₀ (n := n) (hH.nonneg x) (hH.le_one x)],
     by linarith [pow_nonneg (hH.nonneg x) n, pow_le_one₀ (n := n) (hG.nonneg x) (hG.le_one x)]⟩

/-- Convergence `sup_{x ∈ ℝ} |G x ^ n - H x ^ n| → 0` is equivalent to uniform convergence
`∀ ε > 0, ∀ᶠ n, ∀ x, |G x ^ n - H x ^ n| < ε`. -/
theorem tendsto_sSup_abs_pow_sub_iff {G H : ℝ → ℝ} (hG : IsCdf G) (hH : IsCdf H) :
    Tendsto (fun n : ℕ ↦ sSup (range fun x : ℝ ↦ |(G x) ^ n - (H x) ^ n|)) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |(G x) ^ n - (H x) ^ n| < ε := by
  have hnn (n : ℕ) : 0 ≤ sSup (range fun x : ℝ ↦ |(G x) ^ n - (H x) ^ n|) :=
    (abs_nonneg _).trans (le_csSup (bddAbove_range_abs_pow_sub hG hH n) ⟨0, rfl⟩)
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ (h ε hε).mono fun n hn x ↦ ?_, fun h ε hε ↦
    (h (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)] at hn
    exact (le_csSup (bddAbove_range_abs_pow_sub hG hH n) ⟨x, rfl⟩).trans_lt hn
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]
    exact (csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (hn x).le)).trans_lt
      (half_lt_self hε)

/-- Any two strictly tail-equivalent cumulative distribution functions satisfy
`sup_{x ∈ ℝ} |G x ^ n - H x ^ n| → 0` as `n → ∞`. -/
theorem IsStrictlyTailEquivalent.tendsto_sSup_abs_pow_sub {G H : ℝ → ℝ} (hG : IsCdf G)
    (hH : IsCdf H) (heq : IsStrictlyTailEquivalent G H) :
    Tendsto (fun n : ℕ ↦ sSup (range fun x : ℝ ↦ |(G x) ^ n - (H x) ^ n|)) atTop (𝓝 0) := by
  rw [tendsto_sSup_abs_pow_sub_iff hG hH]; intro ε hε
  let η : ℝ := min (1 / 4) (ε / 3)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : 2 * η < ε := by linarith [min_le_right (1 / 4) (ε / 3)]
  have hev : ∀ᶠ x in cdfRightEndpointLeftFilter G,
      (1 - η) * (1 - G x) ≤ 1 - H x ∧ 1 - H x ≤ (1 + η) * (1 - G x) := by
    filter_upwards [hG.eventually_lt_one_cdfRightEndpointLeftFilter,
      heq.2.eventually (Ioo_mem_nhds (sub_lt_self 1 hη_pos) (lt_add_of_pos_right 1 hη_pos))]
      with x hx hrat
    exact ⟨(le_div_iff₀ (sub_pos.mpr hx)).mp hrat.1.le, (div_le_iff₀ (sub_pos.mpr hx)).mp hrat.2.le⟩
  obtain ⟨x₀, hx₀_lt, hx₀_prop⟩ : ∃ x₀ : ℝ, (x₀ : EReal) < cdfRightEndpoint G ∧
      ∀ x : ℝ, x₀ < x → (x : EReal) < cdfRightEndpoint G →
        (1 - η) * (1 - G x) ≤ 1 - H x ∧ 1 - H x ≤ (1 + η) * (1 - G x) := by
    rcases eq_or_ne (cdfRightEndpoint G) ⊤ with htop | hntop
    · rw [cdfRightEndpointLeftFilter_of_eq_top htop, eventually_atTop] at hev
      obtain ⟨x₀, hx₀⟩ := hev; exact ⟨x₀, htop ▸ EReal.coe_lt_top x₀, fun x hx _ ↦ hx₀ x hx.le⟩
    · obtain ⟨r, hr⟩ : ∃ r : ℝ, cdfRightEndpoint G = (r : EReal) := by
        lift cdfRightEndpoint G to ℝ using ⟨hntop, hG.bot_lt_cdfRightEndpoint.ne'⟩ with r
        exact ⟨r, rfl⟩
      rw [cdfRightEndpointLeftFilter_of_eq_coe hr] at hev
      obtain ⟨a, har, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      exact ⟨a, hr ▸ EReal.coe_lt_coe_iff.mpr har,
        fun x hax hxr ↦ ha ⟨hax, EReal.coe_lt_coe_iff.mp (hr ▸ hxr)⟩⟩
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (hG.nonneg x₀)
      (hG.coe_lt_cdfRightEndpoint_iff.mp hx₀_lt)).eventually (Iio_mem_nhds hε),
    (tendsto_pow_atTop_nhds_zero_of_lt_one (hH.nonneg x₀)
      (hH.coe_lt_cdfRightEndpoint_iff.mp (heq.1 ▸ hx₀_lt))).eventually (Iio_mem_nhds hε)]
    with n hnG hnH x
  by_cases htop_x : cdfRightEndpoint G ≤ (x : EReal)
  · simpa [hG.cdfRightEndpoint_le_coe_iff.mp htop_x,
      hH.cdfRightEndpoint_le_coe_iff.mp (heq.1 ▸ htop_x)] using hε
  · have hx_lt : (x : EReal) < cdfRightEndpoint G := lt_of_not_ge htop_x
    by_cases hle_x₀ : x ≤ x₀
    · exact abs_lt.mpr
        ⟨by linarith [pow_nonneg (hG.nonneg x) n,
            pow_le_pow_left₀ (hH.nonneg x) (hH.monotone hle_x₀) n],
         by linarith [pow_nonneg (hH.nonneg x) n,
            pow_le_pow_left₀ (hG.nonneg x) (hG.monotone hle_x₀) n]⟩
    · obtain ⟨hlo, hhi⟩ := hx₀_prop x (lt_of_not_ge hle_x₀) hx_lt
      rcases le_total (G x) (H x) with hGH | hHG
      · have h1η : 0 < 1 - η := by linarith
        have hdiff := pow_sub_pow_le_of_one_sub_le (hG.nonneg x) hGH (hH.le_one x)
          ((one_le_inv₀ h1η).mpr (by linarith))
          (by rw [inv_mul_eq_div, le_div_iff₀ h1η]; linarith) n
        have hinv_le : (1 - η)⁻¹ - 1 ≤ 2 * η := by
          rw [show (1 - η)⁻¹ - 1 = η / (1 - η) by field_simp [h1η.ne']; ring, div_le_iff₀ h1η]
          nlinarith
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hG.nonneg x) hGH n))]
        linarith
      · have hdiff := pow_sub_pow_le_of_one_sub_le (hH.nonneg x) hHG (hG.le_one x)
          (by linarith : 1 ≤ 1 + η) hhi n
        rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hH.nonneg x) hHG n))]; linarith

/-- Common power-limit convergence `G (v n) ^ n → γ` and `H (v n) ^ n → γ` along any (not
necessarily monotone) sequence `v : ℕ → ℝ` with `γ ∈ (0, 1)` implies that `H` is O'Brien regular
and strictly tail-equivalent to the O'Brien-regular CDF `G`. -/
theorem isOBrienRegular_and_isStrictlyTailEquivalent_of_tendsto_pow {G H : ℝ → ℝ}
    (hG : IsOBrienRegular G) (hH : IsCdf H) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) {v : ℕ → ℝ}
    (hvG : Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ))
    (hvH : Tendsto (fun n : ℕ ↦ (H (v n)) ^ n) atTop (𝓝 γ)) :
    IsOBrienRegular H ∧ IsStrictlyTailEquivalent G H := by
  obtain ⟨hmulG, hvG_filt⟩ := tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow hG.1 hγ hvG
  obtain ⟨hmulH, hvH_filt⟩ := tendsto_mul_one_sub_and_leftFilter_of_tendsto_pow hH hγ hvH
  have hG1 := tendsto_apply_one_of_tendsto_mul_one_sub hmulG
  have hend : cdfRightEndpoint G = cdfRightEndpoint H :=
    tendsto_nhds_unique (tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hvG_filt)).1
      (tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hvH_filt)).1
  refine ⟨(isOBrienRegular_iff_exists_tendsto_pow hH).mpr ⟨γ, hγ, v, hvH⟩, hend,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  let τ : ℝ := -Real.log γ; have hτ : 0 < τ := neg_pos.mpr (Real.log_neg hγ.1 hγ.2)
  let ε' : ℝ := min ε (1 / 2); have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _; have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  let δ : ℝ := min (1 / 4) (ε' / (8 + 4 * ε'))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε'_pos (by linarith))
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_mul : δ * (8 + 4 * ε') ≤ ε' := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hδ_hi : (1 + δ) / (1 - δ) < 1 + ε' / 2 := by rw [div_lt_iff₀ (sub_pos.mpr hδ_lt1)]; nlinarith
  have hδ_lo : 1 - ε' / 2 < (1 - δ) / (1 + δ) := by
    rw [lt_div_iff₀ (by linarith : 0 < 1 + δ)]; nlinarith
  have hIoo := Ioo_mem_nhds (by nlinarith : (1 - δ) * τ < τ) (by nlinarith : τ < (1 + δ) * τ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (((hmulG.eventually hIoo).and (hmulH.eventually hIoo)).and
    ((hvG_filt.eventually hG.1.eventually_lt_one_cdfRightEndpointLeftFilter).and
      (eventually_ge_atTop (max 1 (⌈4 / ε'⌉₊ + 1)))))
  have hN_ge1 : 1 ≤ N := (le_max_left 1 _).trans (hN N le_rfl).2.2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans_le hN_ge1)
  have hN_inv : (N : ℝ)⁻¹ < ε' / 4 := by
    have hceil : (⌈4 / ε'⌉₊ : ℝ) + 1 ≤ N := by
      exact_mod_cast (le_max_right 1 _).trans (hN N le_rfl).2.2
    rw [inv_lt_iff_one_lt_mul₀ hN_pos]
    linarith [(div_lt_iff₀ hε'_pos).mp ((Nat.le_ceil _).trans_lt (by linarith) : 4 / ε' < N)]
  filter_upwards [hG.1.eventually_gt_cdfRightEndpointLeftFilter
      (hG.1.coe_lt_cdfRightEndpoint_iff.mpr (hN N le_rfl).2.1),
    hG.1.eventually_lt_one_cdfRightEndpointLeftFilter] with x hxN hx1
  have h1Gx_pos : 0 < 1 - G x := sub_pos.mpr hx1
  obtain ⟨j, hj_geN, hvj_le, hxv_lt⟩ := exists_index_sandwich_lt hG.1 hG1 hxN hx1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (zero_lt_one.trans_le (hN_ge1.trans hj_geN))
  have hm_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hNj := hN j hj_geN; have hNm := hN (j + 1) (hj_geN.trans (Nat.le_succ j))
  have h1Gm_pos : 0 < 1 - G (v (j + 1)) := sub_pos.mpr hNm.2.1; have h1Gj_pos := sub_pos.mpr hNj.2.1
  have h1Hm_pos : 0 < 1 - H (v (j + 1)) := by nlinarith [hNm.1.2.1, mul_pos (sub_pos.mpr hδ_lt1) hτ]
  have h1Hj_pos : 0 < 1 - H (v j) := by nlinarith [hNj.1.2.1, mul_pos (sub_pos.mpr hδ_lt1) hτ]
  have hmj_le : ((j + 1 : ℕ) : ℝ) / j ≤ 1 + ε' / 4 := by
    have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj_geN
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hj_pos.ne']
    linarith [div_le_div_of_nonneg_left zero_le_one hN_pos hjN, one_div (N : ℝ)]
  have hjm_ge : 1 - ε' / 4 ≤ (j : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    have hmN : (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj_geN.trans (Nat.le_succ j)
    rw [show (j : ℝ) / ((j + 1 : ℕ) : ℝ) = 1 - (((j + 1 : ℕ) : ℝ))⁻¹ by
      rw [inv_eq_one_div, Nat.cast_add, Nat.cast_one]; field_simp [hm_pos.ne']; ring]
    linarith [div_le_div_of_nonneg_left zero_le_one hN_pos hmN, one_div (N : ℝ),
      one_div ((j + 1 : ℕ) : ℝ)]
  have hhi_bound : (1 - H x) / (1 - G x) < 1 + ε' := by
    have h1 : (1 - H x) / (1 - G x) ≤ (((j + 1 : ℕ) : ℝ) / j) *
        (((j : ℝ) * (1 - H (v j))) / (((j + 1 : ℕ) : ℝ) * (1 - G (v (j + 1))))) := by
      rw [show (((j + 1 : ℕ) : ℝ) / j) *
          (((j : ℝ) * (1 - H (v j))) / (((j + 1 : ℕ) : ℝ) * (1 - G (v (j + 1))))) =
        (1 - H (v j)) / (1 - G (v (j + 1))) by field_simp [hj_pos.ne', hm_pos.ne', h1Gm_pos.ne']]
      exact (div_le_div_of_nonneg_right (by linarith [hH.monotone hvj_le]) h1Gx_pos.le).trans
        (div_le_div_of_nonneg_left h1Hj_pos.le h1Gm_pos (by linarith [hG.1.monotone hxv_lt.le]))
    have h3 : ((j : ℝ) * (1 - H (v j))) / (((j + 1 : ℕ) : ℝ) * (1 - G (v (j + 1)))) ≤
        (1 + δ) / (1 - δ) := by
      have := (div_le_div_of_nonneg_right hNj.1.2.2.le (mul_pos hm_pos h1Gm_pos).le).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hδ_lt1) hτ) hNm.1.1.1.le)
      rwa [mul_div_mul_right _ _ hτ.ne'] at this
    exact (h1.trans (mul_le_mul hmj_le h3 (by positivity) (by linarith))).trans_lt
      ((mul_lt_mul_of_pos_left hδ_hi (by linarith)).trans_le (by nlinarith))
  have hlo_bound : 1 - ε' < (1 - H x) / (1 - G x) := by
    have h1 : ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) *
        ((((j + 1 : ℕ) : ℝ) * (1 - H (v (j + 1)))) / ((j : ℝ) * (1 - G (v j)))) ≤
        (1 - H x) / (1 - G x) := by
      rw [show ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) *
          ((((j + 1 : ℕ) : ℝ) * (1 - H (v (j + 1)))) / ((j : ℝ) * (1 - G (v j)))) =
        (1 - H (v (j + 1))) / (1 - G (v j)) by field_simp [hj_pos.ne', hm_pos.ne', h1Gj_pos.ne']]
      exact (div_le_div_of_nonneg_left h1Hm_pos.le h1Gx_pos
        (by linarith [hG.1.monotone hvj_le])).trans
        (div_le_div_of_nonneg_right (by linarith [hH.monotone hxv_lt.le]) h1Gx_pos.le)
    have h3 : (1 - δ) / (1 + δ) ≤
        (((j + 1 : ℕ) : ℝ) * (1 - H (v (j + 1)))) / ((j : ℝ) * (1 - G (v j))) := by
      have := (div_le_div_of_nonneg_left (mul_pos (sub_pos.mpr hδ_lt1) hτ).le
        (mul_pos hj_pos h1Gj_pos) hNj.1.1.2.le).trans
        (div_le_div_of_nonneg_right hNm.1.2.1.le (mul_pos hj_pos h1Gj_pos).le)
      rwa [mul_div_mul_right _ _ hτ.ne'] at this
    exact (lt_of_lt_of_le (by nlinarith : 1 - ε' < (1 - ε' / 4) * (1 - ε' / 2))
      (mul_le_mul_of_nonneg_left hδ_lo.le (by linarith))).trans_le
      ((mul_le_mul hjm_ge h3 (div_nonneg (sub_nonneg.mpr hδ_lt1.le) (by linarith))
        (by positivity)).trans h1)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Characterization of strict tail-equivalence** (Doukhan–Jakubowski–Lang): for an O'Brien
regular CDF `G` and any CDF `H`, the following are equivalent:
1. `IsOBrienRegular H ∧ IsStrictlyTailEquivalent G H`;
2. there exist `γ ∈ (0, 1)` and a monotone sequence `v : ℕ → ℝ` with `G (v n) ^ n → γ` and
   `H (v n) ^ n → γ`;
3. `sup_{x ∈ ℝ} |G x ^ n - H x ^ n| → 0` as `n → ∞`. -/
theorem tfae_isStrictlyTailEquivalent {G H : ℝ → ℝ} (hG : IsOBrienRegular G) (hH : IsCdf H) :
    List.TFAE [
      IsOBrienRegular H ∧ IsStrictlyTailEquivalent G H,
      ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ v : ℕ → ℝ, Monotone v ∧
        Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ) ∧
        Tendsto (fun n : ℕ ↦ (H (v n)) ^ n) atTop (𝓝 γ),
      Tendsto (fun n : ℕ ↦ sSup (range fun x : ℝ ↦ |(G x) ^ n - (H x) ^ n|)) atTop (𝓝 0)] := by
  tfae_have 1 → 3
  | ⟨_, heq⟩ => heq.tendsto_sSup_abs_pow_sub hG.1 hH
  tfae_have 3 → 2
  | hsup => by
    obtain ⟨v, hv_mono, hvG⟩ := (isOBrienRegular_iff_forall_exists_monotone_tendsto_pow hG.1).mp hG
      (1 / 2) ⟨by norm_num, by norm_num⟩
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, v, hv_mono, hvG, ?_⟩
    have hdiff : Tendsto (fun n : ℕ ↦ (H (v n)) ^ n - (G (v n)) ^ n) atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact le_csSup (bddAbove_range_abs_pow_sub hG.1 hH n) ⟨v n, rfl⟩) hsup
    simpa using hdiff.add hvG
  tfae_have 2 → 1
  | ⟨γ, hγ, v, _, hvG, hvH⟩ =>
    isOBrienRegular_and_isStrictlyTailEquivalent_of_tendsto_pow hG hH hγ hvG hvH
  tfae_finish

/-- Pairwise equivalence between strict tail-equivalence (with O'Brien regularity) and common
monotone power convergence `G (v n) ^ n → γ`, `H (v n) ^ n → γ`. -/
theorem isStrictlyTailEquivalent_iff_exists_monotone_tendsto_pow {G H : ℝ → ℝ}
    (hG : IsOBrienRegular G) (hH : IsCdf H) :
    (IsOBrienRegular H ∧ IsStrictlyTailEquivalent G H) ↔
      ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ v : ℕ → ℝ, Monotone v ∧
        Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ) ∧
        Tendsto (fun n : ℕ ↦ (H (v n)) ^ n) atTop (𝓝 γ) :=
  (tfae_isStrictlyTailEquivalent hG hH).out 1 2
/-- Pairwise equivalence between strict tail-equivalence (with O'Brien regularity) and uniform
convergence `sup_{x ∈ ℝ} |G x ^ n - H x ^ n| → 0`. -/
theorem isStrictlyTailEquivalent_iff_tendsto_sSup_abs_pow_sub {G H : ℝ → ℝ}
    (hG : IsOBrienRegular G) (hH : IsCdf H) :
    (IsOBrienRegular H ∧ IsStrictlyTailEquivalent G H) ↔
      Tendsto (fun n : ℕ ↦ sSup (range fun x : ℝ ↦ |(G x) ^ n - (H x) ^ n|)) atTop (𝓝 0) :=
  (tfae_isStrictlyTailEquivalent hG hH).out 1 3

end StrictTailEquivalence

/-! ### 4. Long-Tailed and Subexponential Distributions, Chistyakov's Lemma, and Kesten's Bound -/

section LongTailedAndSubexponential

/-- A CDF `G : ℝ → ℝ` is *long-tailed* (`G ∈ ℒ`) if `HasInfiniteRightEndpoint G` and
`(1 - G (x - y)) / (1 - G x) → 1` as `x → +∞` for every `y : ℝ`. -/
def IsLongTailed (G : ℝ → ℝ) : Prop :=
  IsCdf G ∧ HasInfiniteRightEndpoint G ∧
    ∀ y : ℝ, Tendsto (fun x ↦ (1 - G (x - y)) / (1 - G x)) atTop (𝓝 1)
/-- Unfolding of `ProbabilityTheory.IsLongTailed`. -/
@[simp, grind =] theorem isLongTailed_iff {G : ℝ → ℝ} :
    IsLongTailed G ↔ IsCdf G ∧ HasInfiniteRightEndpoint G ∧
      ∀ y : ℝ, Tendsto (fun x ↦ (1 - G (x - y)) / (1 - G x)) atTop (𝓝 1) := Iff.rfl
/-- `IsLongTailed G` is equivalent to `(1 - G (x + y)) / (1 - G x) → 1` for all `y : ℝ`. -/
theorem isLongTailed_iff_add {G : ℝ → ℝ} :
    IsLongTailed G ↔ IsCdf G ∧ HasInfiniteRightEndpoint G ∧
      ∀ y : ℝ, Tendsto (fun x ↦ (1 - G (x + y)) / (1 - G x)) atTop (𝓝 1) :=
  ⟨fun ⟨hC, hI, h⟩ ↦ ⟨hC, hI, fun y ↦ by simpa [sub_neg_eq_add] using h (-y)⟩,
   fun ⟨hC, hI, h⟩ ↦ ⟨hC, hI, fun y ↦ by simpa [sub_eq_add_neg] using h (-y)⟩⟩
/-- `IsLongTailed G` is equivalent to `(1 - G (x - y)) / (1 - G x) → 1` for all positive `y > 0`. -/
theorem isLongTailed_iff_pos_sub {G : ℝ → ℝ} :
    IsLongTailed G ↔ IsCdf G ∧ HasInfiniteRightEndpoint G ∧
      ∀ y > (0 : ℝ), Tendsto (fun x ↦ (1 - G (x - y)) / (1 - G x)) atTop (𝓝 1) := by
  refine ⟨fun ⟨hC, hI, h⟩ ↦ ⟨hC, hI, fun y _ ↦ h y⟩, fun ⟨hC, hI, h⟩ ↦ ⟨hC, hI, fun y ↦ ?_⟩⟩
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · simpa [inv_one] using ((h (-y) (neg_pos.mpr hy)).comp
      (tendsto_atTop_add_const_right _ (-y) tendsto_id)).inv₀ one_ne_zero |>.congr fun x ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [inv_div]; congr 2; congr 1; ring
  · exact tendsto_const_nhds.congr fun x ↦ by rw [sub_zero, div_self (hI.one_sub_pos x).ne']
  · exact h y hy
/-- `IsLongTailed G` is equivalent to `(1 - G (x + y)) / (1 - G x) → 1` for all positive `y > 0`. -/
theorem isLongTailed_iff_pos_add {G : ℝ → ℝ} :
    IsLongTailed G ↔ IsCdf G ∧ HasInfiniteRightEndpoint G ∧
      ∀ y > (0 : ℝ), Tendsto (fun x ↦ (1 - G (x + y)) / (1 - G x)) atTop (𝓝 1) := by
  rw [isLongTailed_iff_pos_sub]
  refine ⟨fun ⟨hC, hI, h⟩ ↦ ⟨hC, hI, fun y hy ↦ ?_⟩, fun ⟨hC, hI, h⟩ ↦ ⟨hC, hI, fun y hy ↦ ?_⟩⟩
  · simpa [inv_one] using ((h y hy).comp
      (tendsto_atTop_add_const_right _ y tendsto_id)).inv₀ one_ne_zero |>.congr fun x ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [inv_div]; congr 2; congr 1; ring
  · simpa [inv_one] using ((h y hy).comp
      (tendsto_atTop_add_const_right _ (-y) tendsto_id)).inv₀ one_ne_zero |>.congr fun x ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [inv_div]; congr 2; congr 1; ring
/-- Every long-tailed distribution function is O'Brien regular. -/
theorem IsLongTailed.isOBrienRegular {G : ℝ → ℝ} (hG : IsLongTailed G) : IsOBrienRegular G := by
  have hfilt : cdfRightEndpointLeftFilter G = atTop :=
    cdfRightEndpointLeftFilter_of_eq_top (hG.1.cdfRightEndpoint_eq_top_iff.mpr hG.2.1)
  refine ⟨hG.1, hfilt ▸ hG.1.tendsto_atTop, hfilt ▸
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hG.2.2 1)
      (Eventually.of_forall fun x ↦
        (one_le_div (hG.2.1.one_sub_pos x)).mpr (by linarith [hG.1.cdfLeftLim_le_self x]))
      (Eventually.of_forall fun x ↦ div_le_div_of_nonneg_right
        (by linarith [hG.1.le_cdfLeftLim (sub_one_lt x)]) (hG.2.1.one_sub_pos x).le)⟩
/-- Strict tail-equivalence preserves the long-tailed property. -/
theorem IsLongTailed.of_isStrictlyTailEquivalent {G H : ℝ → ℝ} (hG : IsLongTailed G) (hH : IsCdf H)
    (heq : IsStrictlyTailEquivalent G H) : IsLongTailed H := by
  have htopG : cdfRightEndpoint G = ⊤ := hG.1.cdfRightEndpoint_eq_top_iff.mpr hG.2.1
  have hinfH : HasInfiniteRightEndpoint H :=
    hH.cdfRightEndpoint_eq_top_iff.mp (heq.1.symm.trans htopG)
  have hrat : Tendsto (fun x ↦ (1 - H x) / (1 - G x)) atTop (𝓝 1) :=
    cdfRightEndpointLeftFilter_of_eq_top htopG ▸ heq.2
  refine ⟨hH, hinfH, fun y ↦ ?_⟩
  have hprod := ((hrat.comp (tendsto_atTop_add_const_right _ (-y) tendsto_id)).mul (hG.2.2 y)).mul
    (hrat.inv₀ one_ne_zero)
  simp only [mul_one, inv_one] at hprod
  exact hprod.congr fun x ↦ by
    dsimp only [Function.comp_apply, id_eq]; rw [← sub_eq_add_neg]
    field_simp [(hG.2.1.one_sub_pos _).ne', (hG.2.1.one_sub_pos _).ne', (hinfH.one_sub_pos _).ne']
/-- For a long-tailed CDF `H` with integrable upper survival function on `(0, ∞)`, `1 - H x` is
asymptotically negligible compared to the integrated tail `∫ u in Ioi x, (1 - H u)`. -/
theorem IsLongTailed.tendsto_one_sub_div_setIntegral_Ioi {H : ℝ → ℝ} (hH : IsLongTailed H)
    (hint : IntegrableOn (fun u ↦ 1 - H u) (Ioi (0 : ℝ)) volume) :
    Tendsto (fun x ↦ (1 - H x) / ∫ u in Ioi x, (1 - H u)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let M : ℝ := 2 / ε; have hM : 0 < M := div_pos two_pos hε
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    ((isLongTailed_iff_add.mp hH).2.2 M).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with x hx hrat
  have hint_x : IntegrableOn (fun u ↦ 1 - H u) (Ioi x) volume := hint.mono_set (Ioi_subset_Ioi hx)
  have hsub : Ioc x (x + M) ⊆ Ioi x := fun _ hu ↦ hu.1
  have hlb : M * (1 - H (x + M)) ≤ ∫ u in Ioi x, (1 - H u) := by
    have hconst : ∫ _ in Ioc x (x + M), (1 - H (x + M)) = M * (1 - H (x + M)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
        ENNReal.toReal_ofReal hM.le, smul_eq_mul]
    exact (hconst ▸ setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hint_x.mono_set hsub) measurableSet_Ioc fun _ hu ↦ by linarith [hH.1.monotone hu.2]).trans
      (setIntegral_mono_set hint_x
        (Eventually.of_forall fun u ↦ sub_nonneg.mpr (hH.1.le_one u)) (Eventually.of_forall hsub))
  have hMtail_pos : 0 < M * (1 - H (x + M)) := mul_pos hM (hH.2.1.one_sub_pos _)
  have hpos : 0 < 1 - H x := hH.2.1.one_sub_pos x
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hpos.le (hMtail_pos.trans_le hlb).le)]
  refine (div_le_div_of_nonneg_left hpos.le hMtail_pos hlb).trans_lt ?_
  rw [div_lt_iff₀ hMtail_pos]
  have h3 : (1 / 2) * (1 - H x) < 1 - H (x + M) := (lt_div_iff₀ hpos).mp hrat
  have hM_mul : ε * M = 2 := by dsimp [M]; field_simp [hε.ne']
  nlinarith
/-- A Borel probability measure `μ` on `ℝ` has a *long right tail* (`μ ∈ ℒ`) if its CDF is
long-tailed (`IsLongTailed (cdf μ)`). -/
def HasLongRightTail (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsLongTailed (cdf μ)
/-- Equivalence between `HasLongRightTail μ` and `IsProbabilityMeasure μ ∧ IsLongTailed (cdf μ)`. -/
theorem hasLongRightTail_iff_isLongTailed {μ : Measure ℝ} :
    HasLongRightTail μ ↔ IsProbabilityMeasure μ ∧ IsLongTailed (cdf μ) := Iff.rfl
/-- A Borel probability measure `μ` on `ℝ` has a *subexponential right tail* (`μ ∈ 𝒮`) if it has a
long right tail and `(1 - cdf (μ ∗ μ) x) / (1 - cdf μ x) → 2` as `x → +∞`. -/
def HasSubexponentialRightTail (μ : Measure ℝ) : Prop :=
  HasLongRightTail μ ∧
    Tendsto (fun x : ℝ ↦ (1 - cdf (μ ∗ μ) x) / (1 - cdf μ x)) atTop (𝓝 2)
/-- Characterization of `HasSubexponentialRightTail` via `HasLongRightTail` and convolution-tail
ratio convergence. -/
theorem hasSubexponentialRightTail_iff_tendsto {μ : Measure ℝ} :
    HasSubexponentialRightTail μ ↔
      HasLongRightTail μ ∧
        Tendsto (fun x : ℝ ↦ (1 - cdf (μ ∗ μ) x) / (1 - cdf μ x)) atTop (𝓝 2) := Iff.rfl
/-- A Borel probability measure `μ` on `ℝ` is *subexponential* if `μ (Iic 0) = 0`, it has an
infinite right endpoint, and `(1 - cdf (μ.convolutionPower 2) x) / (1 - cdf μ x) → 2`. -/
def IsSubexponentialMeasure (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Iic (0 : ℝ)) = 0 ∧ HasInfiniteRightEndpoint (cdf μ) ∧
    Tendsto (fun x ↦ (1 - cdf (μ.convolutionPower 2) x) / (1 - cdf μ x)) atTop (𝓝 2)
/-- Unfolding of `ProbabilityTheory.IsSubexponentialMeasure`. -/
@[simp, grind =] theorem isSubexponentialMeasure_iff {μ : Measure ℝ} :
    IsSubexponentialMeasure μ ↔
      IsProbabilityMeasure μ ∧ μ (Iic (0 : ℝ)) = 0 ∧ HasInfiniteRightEndpoint (cdf μ) ∧
        Tendsto (fun x ↦ (1 - cdf (μ.convolutionPower 2) x) / (1 - cdf μ x)) atTop (𝓝 2) := Iff.rfl
/-- A CDF `H : ℝ → ℝ` is *subexponential* if it is strictly tail-equivalent to `cdf μ` for some
`IsSubexponentialMeasure μ`. -/
def IsSubexponentialCdf (H : ℝ → ℝ) : Prop :=
  IsCdf H ∧ ∃ μ : Measure ℝ, IsSubexponentialMeasure μ ∧ IsStrictlyTailEquivalent H (cdf μ)
/-- Unfolding of `ProbabilityTheory.IsSubexponentialCdf`. -/
@[simp, grind =] theorem isSubexponentialCdf_iff {H : ℝ → ℝ} :
    IsSubexponentialCdf H ↔
      IsCdf H ∧ ∃ μ : Measure ℝ, IsSubexponentialMeasure μ ∧ IsStrictlyTailEquivalent H (cdf μ) :=
  Iff.rfl
private theorem integrable_cdf_sub (μ ν : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (fun t ↦ cdf ν (x - t)) μ :=
  Integrable.of_bound
    (((monotone_cdf ν).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg ν _)]; exact cdf_le_one ν _)
private theorem integrable_one_sub_cdf_sub (μ ν : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (fun t ↦ 1 - cdf ν (x - t)) μ :=
  (integrable_const (1 : ℝ)).sub (integrable_cdf_sub μ ν x)
private theorem cdf_eq_zero_of_nonpos_of_Iic_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iic (0 : ℝ)) = 0) {x : ℝ} (hx : x ≤ 0) : cdf μ x = 0 :=
  (cdf_eq_real μ x) ▸ measureReal_mono_null (Iic_subset_Iic.mpr hx) (by simp [Measure.real, h0])
private theorem conv_Iic_zero_eq_zero {μ ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hμ : μ (Iic (0 : ℝ)) = 0) (hν : ν (Iic (0 : ℝ)) = 0) : (μ ∗ ν) (Iic (0 : ℝ)) = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iic]
  refine measure_mono_null (t := (Iic (0 : ℝ) ×ˢ univ) ∪ (univ ×ˢ Iic (0 : ℝ)))
    (fun ⟨a, b⟩ hab ↦ ?_) (measure_union_null (by rw [Measure.prod_prod, hμ, zero_mul])
      (by rw [Measure.prod_prod, hν, mul_zero]))
  simp only [mem_preimage, mem_Iic, mem_union, mem_prod, mem_univ, and_true, true_and] at hab ⊢
  by_contra! h; linarith [h.1, h.2]
private theorem convolutionPower_Iic_zero_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iic (0 : ℝ)) = 0) {n : ℕ} (hn : 1 ≤ n) : μ.convolutionPower n (Iic (0 : ℝ)) = 0 := by
  induction n with
  | zero => omega
  | succ k ih => cases k with
    | zero => simpa only [Nat.reduceAdd, Measure.convolutionPower_one] using hμ
    | succ m =>
      rw [Measure.convolutionPower_succ]
      exact conv_Iic_zero_eq_zero (ih (Nat.succ_le_succ (Nat.zero_le m))) hμ
private theorem one_sub_cdf_conv_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ (Iic (0 : ℝ)) = 0) (hν : ν (Iic (0 : ℝ)) = 0) {x : ℝ}
    (hx : 0 < x) :
    1 - cdf (μ ∗ ν) x = (1 - cdf μ x) + ∫ t in Ioc 0 x, (1 - cdf ν (x - t)) ∂μ := by
  have hint := integrable_one_sub_cdf_sub μ ν x
  have htotal : 1 - cdf (μ ∗ ν) x = ∫ t, (1 - cdf ν (x - t)) ∂μ := by
    rw [Measure.cdf_conv μ ν x, integral_sub (integrable_const 1) (integrable_cdf_sub μ ν x),
      integral_const, probReal_univ, one_smul]
  have hIoi0 : ∫ t, (1 - cdf ν (x - t)) ∂μ = ∫ t in Ioi (0 : ℝ), (1 - cdf ν (x - t)) ∂μ := by
    rw [← setIntegral_univ]
    refine setIntegral_congr_set (Filter.eventuallyEqSet_univ.mpr (ae_iff.mpr ?_)).symm
    have hcompl : {a : ℝ | ¬ (0 : ℝ) < a} = Iic 0 := by ext a; simp
    simpa only [mem_Ioi, hcompl] using hμ
  have hsplit : ∫ t in Ioi (0 : ℝ), (1 - cdf ν (x - t)) ∂μ =
      (∫ t in Ioc 0 x, (1 - cdf ν (x - t)) ∂μ) + (∫ t in Ioi x, (1 - cdf ν (x - t)) ∂μ) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have htail : ∫ t in Ioi x, (1 - cdf ν (x - t)) ∂μ = 1 - cdf μ x := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
        rw [cdf_eq_zero_of_nonpos_of_Iic_zero hν (by linarith [mem_Ioi.mp ht]), sub_zero],
      setIntegral_const, smul_eq_mul, mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf]
  linarith
private lemma convolutionPower_two (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.convolutionPower 2 = μ ∗ μ := by
  rw [Measure.convolutionPower_succ, Measure.convolutionPower_one]
/-- **Chistyakov's Lemma**: every subexponential law on `(0, ∞)` has a long-tailed CDF. -/
theorem IsSubexponentialMeasure.isLongTailed {μ : Measure ℝ} (hμ : IsSubexponentialMeasure μ) :
    IsLongTailed (cdf μ) := by
  let _ := hμ.1
  refine isLongTailed_iff_pos_sub.mpr ⟨isCdf_cdf μ, hμ.2.2.1, fun y hy ↦ ?_⟩
  have hF_lt1 : cdf μ y < 1 := (hasInfiniteRightEndpoint_iff.mp hμ.2.2.1) y
  have hupper_lim : Tendsto
      (fun x ↦ ((1 - cdf (μ.convolutionPower 2) x) / (1 - cdf μ x) - 1 - cdf μ y) /
        (cdf μ x - cdf μ y)) atTop (𝓝 1) := by
    have hnum : Tendsto (fun x ↦ (1 - cdf (μ.convolutionPower 2) x) / (1 - cdf μ x) - 1 - cdf μ y)
        atTop (𝓝 (1 - cdf μ y)) := by
      simpa [show (2 : ℝ) - 1 - cdf μ y = 1 - cdf μ y by ring] using
        (hμ.2.2.2.sub_const (1 : ℝ)).sub_const (cdf μ y)
    have h := hnum.div ((tendsto_cdf_atTop μ).sub_const (cdf μ y)) (sub_pos.mpr hF_lt1).ne'
    rw [div_self (sub_pos.mpr hF_lt1).ne'] at h; exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun x ↦ (one_le_div (hμ.2.2.1.one_sub_pos x)).mpr
      (by linarith [monotone_cdf μ (by linarith : x - y ≤ x)])) ?_
  filter_upwards [eventually_gt_atTop y,
    (tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hF_lt1)] with x hxy hFx
  have h1x : 0 < 1 - cdf μ x := hμ.2.2.1.one_sub_pos x
  have hsplit_eq : 1 - cdf (μ.convolutionPower 2) x =
      (1 - cdf μ x) + ∫ t in Ioc 0 x, (1 - cdf μ (x - t)) ∂μ :=
    convolutionPower_two μ ▸ one_sub_cdf_conv_eq hμ.2.1 hμ.2.1 (hy.trans hxy)
  have hint := integrable_one_sub_cdf_sub μ μ x
  have hint_split : ∫ t in Ioc 0 x, (1 - cdf μ (x - t)) ∂μ =
      (∫ t in Ioc 0 y, (1 - cdf μ (x - t)) ∂μ) + (∫ t in Ioc y x, (1 - cdf μ (x - t)) ∂μ) := by
    rw [← Ioc_union_Ioc_eq_Ioc hy.le hxy.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn]
  have hI1 : cdf μ y * (1 - cdf μ x) ≤ ∫ t in Ioc 0 y, (1 - cdf μ (x - t)) ∂μ := by
    have hconst : ∫ _ in Ioc 0 y, (1 - cdf μ x) ∂μ = cdf μ y * (1 - cdf μ x) := by
      rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioc_eq_cdf_sub μ hy.le,
        cdf_eq_zero_of_nonpos_of_Iic_zero hμ.2.1 le_rfl, sub_zero]
    exact hconst ▸ setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint.integrableOn
      measurableSet_Ioc fun t ht ↦ by linarith [monotone_cdf μ (by linarith [ht.1] : x - t ≤ x)]
  have hI2 : (cdf μ x - cdf μ y) * (1 - cdf μ (x - y)) ≤
      ∫ t in Ioc y x, (1 - cdf μ (x - t)) ∂μ := by
    have hconst : ∫ _ in Ioc y x, (1 - cdf μ (x - y)) ∂μ =
        (cdf μ x - cdf μ y) * (1 - cdf μ (x - y)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.measureReal_Ioc_eq_cdf_sub μ hxy.le]
    exact hconst ▸ setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint.integrableOn
      measurableSet_Ioc fun t ht ↦ by linarith [monotone_cdf μ (by linarith [ht.1] : x - t ≤ x - y)]
  have hdiv := div_le_div_of_nonneg_right
    (by linarith : cdf μ y * (1 - cdf μ x) + (cdf μ x - cdf μ y) * (1 - cdf μ (x - y)) ≤
      (1 - cdf (μ.convolutionPower 2) x) - (1 - cdf μ x)) h1x.le
  rw [add_div, mul_div_cancel_right₀ _ h1x.ne', sub_div, div_self h1x.ne'] at hdiv
  refine (le_div_iff₀ (sub_pos.mpr hFx)).mpr ?_
  linarith [show (cdf μ x - cdf μ y) * (1 - cdf μ (x - y)) / (1 - cdf μ x) =
    ((1 - cdf μ (x - y)) / (1 - cdf μ x)) * (cdf μ x - cdf μ y) by ring]
/-- Every subexponential probability measure on `(0, ∞)` has a subexponential right tail on `ℝ`. -/
theorem IsSubexponentialMeasure.hasSubexponentialRightTail {μ : Measure ℝ}
    (hμ : IsSubexponentialMeasure μ) : HasSubexponentialRightTail μ :=
  let _ := hμ.1; ⟨⟨hμ.1, hμ.isLongTailed⟩, convolutionPower_two μ ▸ hμ.2.2.2⟩
/-- A probability measure `μ` satisfies `IsSubexponentialMeasure μ` iff it has a subexponential
right tail and is supported on `(0, ∞)` (`μ (Iic 0) = 0`). -/
theorem isSubexponentialMeasure_iff_hasSubexponentialRightTail {μ : Measure ℝ} :
    IsSubexponentialMeasure μ ↔ HasSubexponentialRightTail μ ∧ μ (Iic (0 : ℝ)) = 0 :=
  ⟨fun h ↦ ⟨h.hasSubexponentialRightTail, h.2.1⟩, fun ⟨h, h0⟩ ↦
    let _ := h.1.1; ⟨h.1.1, h0, h.1.2.2.1, (convolutionPower_two μ).symm ▸ h.2⟩⟩
/-- Every subexponential CDF is long-tailed. -/
theorem IsSubexponentialCdf.isLongTailed {H : ℝ → ℝ} (hH : IsSubexponentialCdf H) :
    IsLongTailed H :=
  let ⟨hCdf, _, hμ, heq⟩ := hH; hμ.isLongTailed.of_isStrictlyTailEquivalent hCdf heq.symm
/-- Every subexponential CDF is O'Brien regular. -/
theorem IsSubexponentialCdf.isOBrienRegular {H : ℝ → ℝ} (hH : IsSubexponentialCdf H) :
    IsOBrienRegular H := hH.isLongTailed.isOBrienRegular

/-- **Convolution-power tail asymptotics for subexponential laws**: for every `n ≥ 1`,
`(1 - cdf (μ.convolutionPower n) x) / (1 - cdf μ x) → n` as `x → +∞`. -/
theorem IsSubexponentialMeasure.tendsto_convolutionPower_div {μ : Measure ℝ}
    (hμ : IsSubexponentialMeasure μ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x ↦ (1 - cdf (μ.convolutionPower n) x) / (1 - cdf μ x)) atTop (𝓝 (n : ℝ)) := by
  let _ := hμ.1; have hlong := hμ.isLongTailed
  induction n with
  | zero => omega
  | succ k ih => cases k with
    | zero =>
      simp only [Nat.reduceAdd, Measure.convolutionPower_one, Nat.cast_one]
      exact tendsto_const_nhds.congr fun x ↦ (div_self (hμ.2.2.1.one_sub_pos x).ne').symm
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hI_lim : Tendsto
          (fun x ↦ (∫ t in Ioc 0 x, (1 - cdf μ (x - t)) ∂μ) / (1 - cdf μ x)) atTop (𝓝 1) := by
        simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
          (hμ.2.2.2.sub_const (1 : ℝ)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
            have hsp := one_sub_cdf_conv_eq hμ.2.1 hμ.2.1 hx
            rw [← convolutionPower_two μ] at hsp
            field_simp [(hμ.2.2.1.one_sub_pos x).ne']; linarith)
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      let δ : ℝ := min 1 (ε / (4 * ((m + 1 : ℕ) : ℝ) + 8))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((ih hm1).eventually (Ioo_mem_nhds
        (sub_lt_self ((m + 1 : ℕ) : ℝ) hδ_pos) (lt_add_of_pos_right ((m + 1 : ℕ) : ℝ) hδ_pos)))
      let T : ℝ := max T₀ 1
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
      have htail_T : Tendsto (fun x ↦ (cdf μ x - cdf μ (x - T)) / (1 - cdf μ x)) atTop (𝓝 0) :=
        (by simpa using (hlong.2.2 T).sub_const (1 : ℝ) :
          Tendsto (fun x ↦ (1 - cdf μ (x - T)) / (1 - cdf μ x) - 1) atTop (𝓝 0)).congr fun x ↦ by
            field_simp [(hμ.2.2.1.one_sub_pos x).ne']; ring
      filter_upwards [eventually_gt_atTop T,
        hI_lim.eventually (Ioo_mem_nhds (sub_lt_self 1 hδ_pos) (lt_add_of_pos_right 1 hδ_pos)),
        htail_T.eventually (Iio_mem_nhds hδ_pos)] with x hxT hI_x hT_x
      have h1x_pos : 0 < 1 - cdf μ x := hμ.2.2.1.one_sub_pos x
      let ν := μ.convolutionPower (m + 1); let mR : ℝ := ((m + 1 : ℕ) : ℝ)
      have hsp := one_sub_cdf_conv_eq hμ.2.1 (convolutionPower_Iic_zero_eq_zero hμ.2.1 hm1)
        (hT_pos.trans hxT)
      rw [← Measure.convolutionPower_succ' μ (m + 1)] at hsp
      have hsplit_set (ρ : Measure ℝ) : ∫ t in Ioc 0 x, (1 - cdf ρ (x - t)) ∂μ =
          (∫ t in Ioc 0 (x - T), (1 - cdf ρ (x - t)) ∂μ) +
            (∫ t in Ioc (x - T) x, (1 - cdf ρ (x - t)) ∂μ) := by
        rw [← Ioc_union_Ioc_eq_Ioc (a := 0) (b := x - T) (c := x) (by linarith) (by linarith),
          setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (integrable_one_sub_cdf_sub μ ρ x).integrableOn
            (integrable_one_sub_cdf_sub μ ρ x).integrableOn]
      have hrem_le (ρ : Measure ℝ) : 0 ≤ ∫ t in Ioc (x - T) x, (1 - cdf ρ (x - t)) ∂μ ∧
          ∫ t in Ioc (x - T) x, (1 - cdf ρ (x - t)) ∂μ ≤ cdf μ x - cdf μ (x - T) := by
        refine ⟨setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sub_nonneg.mpr (cdf_le_one ρ _), ?_⟩
        have hconst : ∫ _ in Ioc (x - T) x, (1 : ℝ) ∂μ = cdf μ x - cdf μ (x - T) := by
          rw [setIntegral_const, smul_eq_mul, mul_one,
            Measure.measureReal_Ioc_eq_cdf_sub μ (by linarith)]
        exact hconst ▸ setIntegral_mono_on (integrable_one_sub_cdf_sub μ ρ x).integrableOn
          (integrableOn_const (measure_ne_top μ _)) measurableSet_Ioc fun t _ ↦ by
            linarith [cdf_nonneg ρ (x - t)]
      have hrem_n := hrem_le ν; have hrem_1 := hrem_le μ
      have hmain_lo : (mR - δ) * (∫ t in Ioc 0 (x - T), (1 - cdf μ (x - t)) ∂μ) ≤
          ∫ t in Ioc 0 (x - T), (1 - cdf ν (x - t)) ∂μ := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on ((integrable_one_sub_cdf_sub μ μ x).const_mul _).integrableOn
          (integrable_one_sub_cdf_sub μ _ x).integrableOn measurableSet_Ioc fun t ht ↦
            (le_div_iff₀ (hμ.2.2.1.one_sub_pos _)).mp
              (hT₀ (x - t) ((le_max_left T₀ 1).trans (by linarith [ht.2]))).1.le
      have hmain_hi : ∫ t in Ioc 0 (x - T), (1 - cdf ν (x - t)) ∂μ ≤
          (mR + δ) * (∫ t in Ioc 0 (x - T), (1 - cdf μ (x - t)) ∂μ) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (integrable_one_sub_cdf_sub μ _ x).integrableOn
          ((integrable_one_sub_cdf_sub μ μ x).const_mul _).integrableOn measurableSet_Ioc fun t ht ↦
            (div_le_iff₀ (hμ.2.2.1.one_sub_pos _)).mp
              (hT₀ (x - t) ((le_max_left T₀ 1).trans (by linarith [ht.2]))).2.le
      let J := (∫ t in Ioc 0 (x - T), (1 - cdf μ (x - t)) ∂μ) / (1 - cdf μ x)
      have hJ_hi : J < 1 + δ :=
        (div_le_div_of_nonneg_right (by linarith [hsplit_set μ, hrem_1.1])
          h1x_pos.le).trans_lt hI_x.2
      have hJ_lo : 1 - 2 * δ < J := by
        have h2 := div_le_div_of_nonneg_right (by linarith [hsplit_set μ, hrem_1.2] :
          (∫ t in Ioc 0 x, (1 - cdf μ (x - t)) ∂μ) - (cdf μ x - cdf μ (x - T)) ≤
            ∫ t in Ioc 0 (x - T), (1 - cdf μ (x - t)) ∂μ) h1x_pos.le
        rw [sub_div] at h2; linarith [hI_x.1, hT_x]
      have hratio_eq : (1 - cdf (μ.convolutionPower (m + 1 + 1)) x) / (1 - cdf μ x) =
          1 + (∫ t in Ioc 0 (x - T), (1 - cdf ν (x - t)) ∂μ) / (1 - cdf μ x) +
            (∫ t in Ioc (x - T) x, (1 - cdf ν (x - t)) ∂μ) / (1 - cdf μ x) := by
        rw [hsp, hsplit_set ν, add_div, add_div, div_self h1x_pos.ne', add_assoc]
      have hlo_all : 1 + (mR - δ) * J ≤
          (1 - cdf (μ.convolutionPower (m + 1 + 1)) x) / (1 - cdf μ x) := by
        have h1 := div_le_div_of_nonneg_right hmain_lo h1x_pos.le; rw [mul_div_assoc] at h1
        rw [hratio_eq]; linarith [div_nonneg hrem_n.1 h1x_pos.le]
      have hhi_all : (1 - cdf (μ.convolutionPower (m + 1 + 1)) x) / (1 - cdf μ x) ≤
          1 + (mR + δ) * J + δ := by
        have h1 := div_le_div_of_nonneg_right hmain_hi h1x_pos.le; rw [mul_div_assoc] at h1
        rw [hratio_eq]; linarith [(div_le_div_of_nonneg_right hrem_n.2 h1x_pos.le).trans_lt hT_x]
      have hδ_eps : δ * (4 * mR + 8) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hm_ge1 : (1 : ℝ) ≤ mR := by dsimp [mR]; exact_mod_cast hm1
      rw [Real.dist_eq, show ((m + 1 + 1 : ℕ) : ℝ) = mR + 1 by dsimp [mR]; push_cast; ring, abs_lt]
      have hm1_lo := mul_le_mul_of_nonneg_left hJ_lo.le (by linarith : 0 ≤ mR - δ)
      have hm1_hi := mul_le_mul_of_nonneg_left hJ_hi.le (by linarith : 0 ≤ mR + δ)
      exact ⟨by nlinarith, by nlinarith⟩

/-- **Kesten's Bound**: for any subexponential probability measure `μ` on `(0, ∞)` and `ε > 0`,
there exists `K > 0` such that for all `n ≥ 1` and `x : ℝ`,
`1 - cdf (μ.convolutionPower n) x ≤ K * (1 + ε) ^ n * (1 - cdf μ x)`. -/
theorem IsSubexponentialMeasure.exists_kesten_bound {μ : Measure ℝ}
    (hμ : IsSubexponentialMeasure μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ n ≥ 1, ∀ x : ℝ,
      1 - cdf (μ.convolutionPower n) x ≤ K * (1 + ε) ^ n * (1 - cdf μ x) := by
  let _ := hμ.1
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hμ.2.2.2.eventually (Iio_mem_nhds (by linarith : (2 : ℝ) < 2 + ε / 2)))
  let T : ℝ := max T₀ 1; have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_right T₀ 1)
  have hFT : 0 < 1 - cdf μ T := hμ.2.2.1.one_sub_pos T
  let D : ℝ := (1 - cdf μ T)⁻¹; let K : ℝ := max 1 (max D (2 / ε))
  have hK_ge1 : 1 ≤ K := le_max_left _ _; have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hK_geD : D ≤ K := (le_max_left D _).trans (le_max_right _ _)
  have hK_geE : 2 / ε ≤ K := (le_max_right D _).trans (le_max_right _ _)
  refine ⟨K, hK_pos, fun n hn ↦ ?_⟩
  induction n with
  | zero => omega
  | succ k ih => cases k with
    | zero =>
      intro x; simp only [Nat.reduceAdd, Measure.convolutionPower_one, pow_one]
      have : 1 ≤ K * (1 + ε) := by nlinarith
      nlinarith [hμ.2.2.1.one_sub_pos x]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hih := ih hm1; intro x
      by_cases hxT : x ≤ T
      · exact (by linarith [cdf_nonneg (μ.convolutionPower (m + 1 + 1)) x] : _ ≤ (1 : ℝ)).trans
          (((inv_mul_cancel₀ hFT.ne').symm.trans_le (mul_le_mul_of_nonneg_left
            (by linarith [monotone_cdf μ hxT]) (inv_pos.mpr hFT).le)).trans
            (mul_le_mul_of_nonneg_right (hK_geD.trans (le_mul_of_one_le_right hK_pos.le
              (one_le_pow₀ (by linarith)))) (hμ.2.2.1.one_sub_pos x).le))
      · have hx_gt : T < x := lt_of_not_ge hxT
        have h1x_pos : 0 < 1 - cdf μ x := hμ.2.2.1.one_sub_pos x
        have hsp := one_sub_cdf_conv_eq hμ.2.1 (convolutionPower_Iic_zero_eq_zero hμ.2.1 hm1)
          (hT_pos.trans hx_gt)
        rw [← Measure.convolutionPower_succ' μ (m + 1)] at hsp
        have hsp2 := one_sub_cdf_conv_eq hμ.2.1 hμ.2.1 (hT_pos.trans hx_gt)
        rw [← convolutionPower_two μ] at hsp2
        have hI_n_le : ∫ t in Ioc 0 x, (1 - cdf (μ.convolutionPower (m + 1)) (x - t)) ∂μ ≤
            K * (1 + ε) ^ (m + 1) * ∫ t in Ioc 0 x, (1 - cdf μ (x - t)) ∂μ := by
          rw [← integral_const_mul]
          exact setIntegral_mono_on (integrable_one_sub_cdf_sub μ _ x).integrableOn
            ((integrable_one_sub_cdf_sub μ μ x).const_mul _).integrableOn
            measurableSet_Ioc fun t _ ↦ hih (x - t)
        have hI2_le : ∫ t in Ioc 0 x, (1 - cdf μ (x - t)) ∂μ ≤ (1 + ε / 2) * (1 - cdf μ x) := by
          have := (div_lt_iff₀ h1x_pos).mp (hT₀ x ((le_max_left T₀ 1).trans hx_gt.le)); linarith
        have hKeps : 1 ≤ K * (1 + ε) ^ (m + 1) * (ε / 2) := by
          have : 1 ≤ K * (ε / 2) := by linarith [(div_le_iff₀ hε).mp hK_geE]
          nlinarith [one_le_pow₀ (n := m + 1) (by linarith : (1 : ℝ) ≤ 1 + ε)]
        have hmul := mul_le_mul_of_nonneg_left hI2_le (by positivity : 0 ≤ K * (1 + ε) ^ (m + 1))
        calc 1 - cdf (μ.convolutionPower (m + 1 + 1)) x
            ≤ (1 + K * (1 + ε) ^ (m + 1) * (1 + ε / 2)) * (1 - cdf μ x) := by nlinarith
          _ ≤ (K * (1 + ε) ^ (m + 1) * (ε / 2) + K * (1 + ε) ^ (m + 1) * (1 + ε / 2)) *
                (1 - cdf μ x) := by nlinarith
          _ = K * (1 + ε) ^ (m + 1 + 1) * (1 - cdf μ x) := by rw [pow_succ]; ring

end LongTailedAndSubexponential

/-! ### 5. Jump-Ratio Conditions $\Delta_0$ and $\Delta_\xi$ -/

section JumpConditions

/-- Jump-ratio condition `Δ₀`: `cdfJump F x / (1 - F x) → 0` along `cdfRightEndpointLeftFilter F`.
-/
def SatisfiesJumpConditionZero (F : ℝ → ℝ) : Prop :=
  Tendsto (fun x ↦ cdfJump F x / (1 - F x)) (cdfRightEndpointLeftFilter F) (𝓝 0)
/-- Unfolding of `ProbabilityTheory.SatisfiesJumpConditionZero`. -/
@[simp, grind =] theorem satisfiesJumpConditionZero_iff {F : ℝ → ℝ} :
    SatisfiesJumpConditionZero F ↔
      Tendsto (fun x ↦ cdfJump F x / (1 - F x)) (cdfRightEndpointLeftFilter F) (𝓝 0) := Iff.rfl
/-- Jump-ratio condition `Δ_ξ` (`ξ > 0`): `∃ M, ∀ x < F_*, cdfJump F x ≤ M * (1 - F x)^(1+ξ)`. -/
def SatisfiesJumpCondition (F : ℝ → ℝ) (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∃ M : ℝ, ∀ x : ℝ, (x : EReal) < cdfRightEndpoint F →
    cdfJump F x ≤ M * (1 - F x) ^ (1 + ξ)
/-- Unfolding of `ProbabilityTheory.SatisfiesJumpCondition`. -/
@[simp, grind =] theorem satisfiesJumpCondition_iff {F : ℝ → ℝ} {ξ : ℝ} :
    SatisfiesJumpCondition F ξ ↔
      0 < ξ ∧ ∃ M : ℝ, ∀ x : ℝ, (x : EReal) < cdfRightEndpoint F →
        cdfJump F x ≤ M * (1 - F x) ^ (1 + ξ) := Iff.rfl
/-- For a CDF `F` left-continuous at its right endpoint, O'Brien regularity is equivalent to `Δ₀`.
-/
theorem isOBrienRegular_iff_satisfiesJumpConditionZero {F : ℝ → ℝ} (hF : IsCdf F)
    (hleft : Tendsto F (cdfRightEndpointLeftFilter F) (𝓝 1)) :
    IsOBrienRegular F ↔ SatisfiesJumpConditionZero F := by
  have heq : (fun x ↦ (1 - cdfLeftLim F x) / (1 - F x)) =ᶠ[cdfRightEndpointLeftFilter F]
      (fun x ↦ 1 + cdfJump F x / (1 - F x)) :=
    hF.eventually_lt_one_cdfRightEndpointLeftFilter.mono fun x hx ↦ by
      dsimp only; rw [cdfJump_apply]; field_simp [(sub_pos.mpr hx).ne']; ring
  refine ⟨fun ⟨_, _, hreg⟩ ↦ by simpa using (hreg.congr' heq).sub_const (1 : ℝ),
    fun h0 ↦ ⟨hF, hleft, ?_⟩⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0
  rw [add_zero] at h1; exact h1.congr' heq.symm
/-- Jump-ratio condition `Δ_ξ` (`ξ > 0`) implies `Δ₀` for any CDF left-continuous at `F_*`. -/
theorem SatisfiesJumpCondition.satisfiesJumpConditionZero {F : ℝ → ℝ} {ξ : ℝ} (hF : IsCdf F)
    (hleft : Tendsto F (cdfRightEndpointLeftFilter F) (𝓝 1))
    (hξ : SatisfiesJumpCondition F ξ) : SatisfiesJumpConditionZero F := by
  obtain ⟨hξ_pos, M, hM⟩ := hξ
  have h1F_zero : Tendsto (fun x ↦ 1 - F x) (cdfRightEndpointLeftFilter F) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hleft
  have hcont : Continuous (fun u : ℝ ↦ M * u ^ ξ) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hξ_pos.le)
  have hupper : Tendsto (fun x ↦ M * (1 - F x) ^ ξ) (cdfRightEndpointLeftFilter F) (𝓝 0) := by
    simpa only [Function.comp_def, zero_rpow hξ_pos.ne', mul_zero] using
      (hcont.tendsto 0).comp h1F_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hF.eventually_lt_one_cdfRightEndpointLeftFilter.mono fun x hx ↦
      div_nonneg (hF.cdfJump_nonneg x) (sub_pos.mpr hx).le)
    (hF.eventually_lt_one_cdfRightEndpointLeftFilter.mono fun x hx ↦ ?_)
  have hpos : 0 < 1 - F x := sub_pos.mpr hx
  have hle := hM x (hF.coe_lt_cdfRightEndpoint_iff.mpr hx)
  rw [rpow_add hpos, rpow_one, ← mul_assoc] at hle; exact (div_le_iff₀ hpos).mpr (by linarith)
/-- `Δ_ξ` (`ξ > 0`) together with left-continuity at the right endpoint implies O'Brien regularity.
-/
theorem SatisfiesJumpCondition.isOBrienRegular {F : ℝ → ℝ} {ξ : ℝ} (hF : IsCdf F)
    (hleft : Tendsto F (cdfRightEndpointLeftFilter F) (𝓝 1))
    (hξ : SatisfiesJumpCondition F ξ) : IsOBrienRegular F :=
  (isOBrienRegular_iff_satisfiesJumpConditionZero hF hleft).mpr
    (hξ.satisfiesJumpConditionZero hF hleft)
/-- Every continuous function satisfies jump-ratio condition `Δ_ξ` for every `ξ > 0`. -/
theorem satisfiesJumpCondition_of_continuous {F : ℝ → ℝ} (hcont : Continuous F) {ξ : ℝ}
    (hξ : 0 < ξ) : SatisfiesJumpCondition F ξ :=
  ⟨hξ, 0, fun x _ ↦ by rw [cdfJump_eq_zero_of_continuousAt hcont.continuousAt, zero_mul]⟩

end JumpConditions

/-! ### 6. Super-Heavy Non-MDA Exclusion and Sharpness Witnesses -/

section SuperHeavyAndWitnesses

/-- No probability law with a super-heavy right tail belongs to the maximum domain of attraction of
`generalizedExtremeValueMeasure 0 1 ξ` for any shape parameter `ξ : ℝ`. -/
theorem IsSuperHeavyTailed.not_inMaxDomainOfAttraction_any_gev {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : IsSuperHeavyTailed (cdf μ)) (ξ : ℝ) :
    ¬ InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ) := by
  obtain ⟨hinf, hsh⟩ := isSuperHeavyTailed_iff.mp hμ
  intro hdoa
  rcases lt_trichotomy ξ 0 with hξ_neg | rfl | hξ_pos
  · have hα : 0 < (-ξ)⁻¹ := inv_pos.mpr (neg_pos.mpr hξ_neg)
    have hiff := inMaxDomainOfAttraction_reversedWeibullMeasure_iff_generalizedExtremeValueMeasure
      μ hα zero_lt_one 0
    rw [inv_inv, neg_neg] at hiff
    obtain ⟨x₀, hx₀, _⟩ :=
      (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_isRegularlyVaryingAtZero μ hα).mp
        (hiff.mpr hdoa)
    rw [(hasInfiniteRightEndpoint_cdf_iff_rightEndpoint_eq_top μ).mp hinf] at hx₀
    exact EReal.top_ne_coe x₀ hx₀
  · rw [generalizedExtremeValueMeasure_zero] at hdoa
    obtain ⟨h, hh⟩ :=
      (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail μ).mp hdoa
    rw [hasDeHaanAuxiliaryTail_iff, rightEndpointLeftFilter_of_eq_top
      ((hasInfiniteRightEndpoint_cdf_iff_rightEndpoint_eq_top μ).mp hinf)] at hh
    obtain ⟨hh_pos, hh_lim⟩ := hh
    have hh_small : ∀ᶠ t in atTop, h t < t / 4 := by
      have hS0 : 0 < survivalFun μ 0 := by rw [survivalFun_def]; exact hinf.one_sub_pos 0
      have hS_zero : Tendsto (survivalFun μ) atTop (𝓝 0) :=
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop μ) :
          Tendsto (fun t ↦ 1 - cdf μ t) atTop (𝓝 0)).congr fun t ↦ (survivalFun_def μ t).symm
      have hlim_neg4 : Tendsto (fun t ↦ survivalFun μ (t + -4 * h t) / survivalFun μ t)
          atTop (𝓝 (exp 4)) := by simpa using hh_lim (-4)
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hlim_neg4.eventually (Iio_mem_nhds (lt_add_one (exp 4))),
        hS_zero.eventually (Iio_mem_nhds (div_pos hS0 (by positivity : 0 < exp 4 + 1)))]
        with t ht hrat hSt
      by_contra! hge
      have hS_ge : survivalFun μ 0 ≤ survivalFun μ (t + (-4) * h t) := by
        rw [survivalFun_def, survivalFun_def]
        linarith [monotone_cdf μ (by linarith : t + (-4) * h t ≤ 0)]
      have hSt_pos : 0 < survivalFun μ t := by rw [survivalFun_def]; exact hinf.one_sub_pos t
      have hbig : exp 4 + 1 < survivalFun μ (t + (-4) * h t) / survivalFun μ t := by
        rw [lt_div_iff₀ hSt_pos]; linarith [(lt_div_iff₀ (by positivity : 0 < exp 4 + 1)).mp hSt]
      linarith
    have hexp4 : exp (-4 : ℝ) < 1 / 4 := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos 4) (by norm_num)]; linarith [add_one_le_exp (4 : ℝ)]
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hh_pos.and (hh_small.and
      ((hh_lim 4).eventually (Iio_mem_nhds hexp4))))
    let T : ℝ := max T₀ 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right T₀ 1)
    have hiter : ∀ k : ℕ, survivalFun μ ((2 : ℝ) ^ k * T) ≤ (1 / 4 : ℝ) ^ k * survivalFun μ T := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have htk : T ≤ (2 : ℝ) ^ k * T :=
          le_mul_of_one_le_left hT_pos.le (one_le_pow₀ (by norm_num))
        have ⟨_, hht, hrat⟩ := hT₀ _ ((le_max_left T₀ 1).trans htk)
        have hSt_pos : 0 < survivalFun μ ((2 : ℝ) ^ k * T) := by
          rw [survivalFun_def]; exact hinf.one_sub_pos _
        have hstep : survivalFun μ (2 * ((2 : ℝ) ^ k * T)) ≤
            (1 / 4) * survivalFun μ ((2 : ℝ) ^ k * T) :=
          (by rw [survivalFun_def, survivalFun_def]; linarith [monotone_cdf μ (by linarith :
            (2 : ℝ) ^ k * T + 4 * h ((2 : ℝ) ^ k * T) ≤ 2 * ((2 : ℝ) ^ k * T))] :
            survivalFun μ (2 * ((2 : ℝ) ^ k * T)) ≤
              survivalFun μ ((2 : ℝ) ^ k * T + 4 * h ((2 : ℝ) ^ k * T))).trans
            ((div_lt_iff₀ hSt_pos).mp hrat).le
        calc survivalFun μ ((2 : ℝ) ^ (k + 1) * T)
            = survivalFun μ (2 * ((2 : ℝ) ^ k * T)) := by rw [pow_succ]; ring_nf
          _ ≤ (1 / 4) * ((1 / 4 : ℝ) ^ k * survivalFun μ T) :=
              hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
          _ = (1 / 4 : ℝ) ^ (k + 1) * survivalFun μ T := by rw [pow_succ]; ring
    have hzero := (hsh 1 zero_lt_one).comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hT_pos)
    have hhalf : Tendsto (fun k : ℕ ↦ T * survivalFun μ T * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (T * survivalFun μ T)
    obtain ⟨k, hk1, hk2⟩ := ((hzero.eventually (Iio_mem_nhds (zero_lt_one' ℝ))).and
      (hhalf.eventually (Iio_mem_nhds (zero_lt_one' ℝ)))).exists
    have hx_pos : 0 < (2 : ℝ) ^ k * T := mul_pos (pow_pos two_pos k) hT_pos
    have hprod_lt1 : ((2 : ℝ) ^ k * T) * (1 - cdf μ ((2 : ℝ) ^ k * T)) < 1 := by
      calc ((2 : ℝ) ^ k * T) * (1 - cdf μ ((2 : ℝ) ^ k * T))
          ≤ ((2 : ℝ) ^ k * T) * ((1 / 4 : ℝ) ^ k * survivalFun μ T) := by
            rw [← survivalFun_def]; exact mul_le_mul_of_nonneg_left (hiter k) hx_pos.le
        _ = T * survivalFun μ T * (1 / 2 : ℝ) ^ k := by
            rw [show (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k by rw [← mul_pow]; norm_num]
            ring
        _ < 1 := hk2
    have hge1 : 1 < ((2 : ℝ) ^ k * T) ^ (-(1 / 1 : ℝ)) / (1 - cdf μ ((2 : ℝ) ^ k * T)) := by
      rw [div_one, rpow_neg hx_pos.le, rpow_one, inv_eq_one_div, div_div,
        one_lt_div (mul_pos hx_pos (hinf.one_sub_pos _))]; exact hprod_lt1
    exact lt_irrefl 1 (hge1.trans hk1)
  · have hα : 0 < ξ⁻¹ := inv_pos.mpr hξ_pos
    have hiff := inMaxDomainOfAttraction_frechetMeasure_iff_generalizedExtremeValueMeasure
      μ hα zero_lt_one 0
    rw [inv_inv] at hiff
    exact hμ.not_inMaxDomainOfAttraction_frechet hα (hiff.mpr hdoa)

/-- No super-heavy-tailed probability law belongs to `InMaxDomainOfAttraction` of
`generalizedExtremeValueMeasure m s ξ` for any location `m`, scale `0 < s`, and shape `ξ`. -/
theorem IsSuperHeavyTailed.not_inMaxDomainOfAttraction_generalizedExtremeValueMeasure
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : IsSuperHeavyTailed (cdf μ)) {s : ℝ} (hs : 0 < s)
    (m ξ : ℝ) : ¬ InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s ξ) := fun h ↦
  hμ.not_inMaxDomainOfAttraction_any_gev ξ
    ((inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff μ hs m ξ).mp h)
/-- Positive O'Brien-regularity witness: every `expMeasure r` (`r > 0`) is O'Brien regular. -/
theorem isOBrienRegular_cdf_expMeasure {r : ℝ} (hr : 0 < r) :
    IsOBrienRegular (cdf (expMeasure r)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  exact isOBrienRegular_of_continuous (isCdf_cdf _) (Measure.continuous_cdf_of_noAtoms _)
/-- Negative O'Brien-regularity witness: no Dirac point mass `Measure.dirac a` is O'Brien regular.
-/
theorem not_isOBrienRegular_cdf_dirac (a : ℝ) : ¬ IsOBrienRegular (cdf (Measure.dirac a)) := fun h ↦
  zero_ne_one (tendsto_nhds_unique (f := cdf (Measure.dirac a)) (l := 𝓝[<] a)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ (hx : _ < a) ↦ by
      rw [cdf_dirac, ite_eq_right hx.not_ge]))
    (by simpa only [cdfRightEndpointLeftFilter_cdf, rightEndpointLeftFilter_dirac] using h.2.1))
/-- Negative O'Brien-regularity witness with infinite right endpoint: no real pushforward of
`geometricMeasure p` (`p : unitInterval`) is O'Brien regular. -/
theorem not_isOBrienRegular_cdf_map_geometricMeasure (p : unitInterval) :
    ¬ IsOBrienRegular (cdf ((geometricMeasure p).map ((↑) : ℕ → ℝ))) := by
  let μ : Measure ℝ := (geometricMeasure p).map ((↑) : ℕ → ℝ)
  change ¬ IsOBrienRegular (cdf μ)
  have hmeas : Measurable ((↑) : ℕ → ℝ) := measurable_from_top
  let _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  by_cases hp0 : p = 0
  · subst hp0; rw [show μ = Measure.dirac 0 by simp [μ, geometricMeasure, Measure.map_dirac' hmeas]]
    exact not_isOBrienRegular_cdf_dirac 0
  by_cases hp1 : p = 1
  · subst hp1
    have hg1 : geometricMeasure (1 : unitInterval) = Measure.dirac 0 :=
      Measure.ext_of_singleton fun k ↦ by
        rw [geometricMeasure_singleton hp0, Measure.dirac_apply' _ (measurableSet_singleton k)]
        cases k <;> simp [zero_pow (Nat.succ_ne_zero _)]
    rw [show μ = Measure.dirac (0 : ℝ) by simp [μ, hg1, Measure.map_dirac' hmeas]]
    exact not_isOBrienRegular_cdf_dirac 0
  have hp_pos : (0 : ℝ) < p := lt_of_le_of_ne p.property.1 (Subtype.coe_ne_coe.mpr hp0).symm
  have hq_pos : (0 : ℝ) < 1 - p :=
      sub_pos.mpr (lt_of_le_of_ne p.property.2 (Subtype.coe_ne_coe.mpr hp1))
  have hgeom_sum (n : ℕ) : (geometricMeasure p).real {k : ℕ | n ≤ k} = (1 - (p : ℝ)) ^ n := by
    have hfin_eq : (geometricMeasure p).real (Finset.range n : Set ℕ) = 1 - (1 - (p : ℝ)) ^ n := by
      rw [show (Finset.range n : Set ℕ) = ⋃ k ∈ Finset.range n, ({k} : Set ℕ) by ext k; simp,
        measureReal_biUnion_finset (fun _ _ _ _ h ↦ disjoint_singleton.mpr h)
          (fun _ _ ↦ measurableSet_singleton _)]
      simp_rw [geometricMeasure_real_singleton hp0]
      rw [← Finset.sum_mul, geom_sum_eq (by linarith)]; field_simp [hp_pos.ne']; ring
    rw [show ({k : ℕ | n ≤ k} : Set ℕ) = (Finset.range n : Set ℕ)ᶜ by ext k; simp,
      probReal_compl_eq_one_sub (Finset.measurableSet _), hfin_eq]; ring
  have hsurv (n : ℕ) : 1 - cdf μ (n : ℝ) = (1 - (p : ℝ)) ^ (n + 1) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, map_measureReal_apply hmeas measurableSet_Ioi,
      show (((↑) : ℕ → ℝ) ⁻¹' Ioi (n : ℝ)) = {k : ℕ | n + 1 ≤ k} by
        ext k; simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, Nat.cast_lt, Nat.succ_le_iff],
      hgeom_sum (n + 1)]
  have hleft_surv (n : ℕ) : 1 - cdfLeftLim (cdf μ) (n : ℝ) = (1 - (p : ℝ)) ^ n := by
    rw [cdfLeftLim_cdf, ← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio,
      map_measureReal_apply hmeas measurableSet_Ici,
      show (((↑) : ℕ → ℝ) ⁻¹' Ici (n : ℝ)) = {k : ℕ | n ≤ k} by
        ext k; simp only [mem_preimage, mem_Ici, mem_ofPred_eq, Nat.cast_le], hgeom_sum n]
  have hinf : HasInfiniteRightEndpoint (cdf μ) := hasInfiniteRightEndpoint_iff.mpr fun x ↦
    (monotone_cdf μ ((le_max_left x 0).trans (Nat.le_ceil _))).trans_lt
      (by linarith [hsurv ⌈max x 0⌉₊, pow_pos hq_pos (⌈max x 0⌉₊ + 1)])
  intro hreg
  have htop := (isCdf_cdf μ).cdfRightEndpoint_eq_top_iff.mpr hinf
  have hlim_q : Tendsto (fun n : ℕ ↦ (1 - cdfLeftLim (cdf μ) (n : ℝ)) / (1 - cdf μ (n : ℝ)))
      atTop (𝓝 (1 - (p : ℝ))⁻¹) := tendsto_const_nhds.congr fun n ↦ by
    rw [hleft_surv n, hsurv n, pow_succ, div_mul_eq_div_div,
      div_self (pow_pos hq_pos n).ne', one_div]
  have heq1 : (1 - (p : ℝ))⁻¹ = 1 := tendsto_nhds_unique hlim_q
    ((cdfRightEndpointLeftFilter_of_eq_top htop ▸ hreg.2.2).comp tendsto_natCast_atTop_atTop)
  linarith [show 1 - (p : ℝ) = 1 by rw [← inv_inv (1 - (p : ℝ)), heq1, inv_one]]
/-- Positive subexponential witness: every `paretoMeasure x₀ α` (`x₀ > 0`, `α > 0`) is
subexponential. -/
theorem isSubexponentialMeasure_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    IsSubexponentialMeasure (paretoMeasure x₀ α) := by
  let _ := isProbabilityMeasure_paretoMeasure hx₀ hα
  have hIic0 : paretoMeasure x₀ α (Iic (0 : ℝ)) = 0 := (measureReal_eq_zero_iff
    (h := measure_ne_top _ _)).mp (by
      rw [← cdf_eq_real, cdf_paretoMeasure_eq hx₀ hα 0, ite_eq_left hx₀])
  have hpow : Tendsto (fun x : ℝ ↦ x ^ α * (paretoMeasure x₀ α).real (Ioi x)) atTop (𝓝 (x₀ ^ α)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop x₀).mono fun x hx ↦ by
      dsimp only; have hx_pos : 0 < x := hx₀.trans_le hx
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_paretoMeasure_eq hx₀ hα x,
        ite_eq_right (not_lt.mpr hx), sub_sub_cancel, div_rpow hx₀.le hx_pos.le,
        mul_div_cancel₀ _ (rpow_pos_of_pos hx_pos α).ne'])
  have hconv : Tendsto (fun x : ℝ ↦
      x ^ α * (paretoMeasure x₀ α ∗ paretoMeasure x₀ α).real (Ioi x)) atTop (𝓝 (2 * x₀ ^ α)) := by
    simpa [probReal_univ, two_mul] using Measure.tendsto_rpow_mul_conv_real_Ioi_of_tendsto hpow hpow
  refine ⟨inferInstance, hIic0, hasInfiniteRightEndpoint_cdf_paretoMeasure hx₀ hα, ?_⟩
  have hdiv := hconv.div hpow (rpow_pos_of_pos hx₀ α).ne'
  rw [mul_div_cancel_right₀ _ (rpow_pos_of_pos hx₀ α).ne'] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_); dsimp only [Pi.div_apply]
  rw [Measure.convolutionPower_succ, Measure.convolutionPower_one,
    Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf,
    mul_div_mul_left _ _ (rpow_pos_of_pos hx α).ne']
/-- Positive long-tailed witness: every `paretoMeasure x₀ α` (`x₀ > 0`, `α > 0`) is long-tailed. -/
theorem isLongTailed_cdf_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    IsLongTailed (cdf (paretoMeasure x₀ α)) :=
  (isSubexponentialMeasure_paretoMeasure hx₀ hα).isLongTailed
/-- Negative long-tailed witness: no positive-rate exponential law `expMeasure r` is long-tailed. -/
theorem not_isLongTailed_cdf_expMeasure {r : ℝ} (hr : 0 < r) :
    ¬ IsLongTailed (cdf (expMeasure r)) := fun hlong ↦ by
  have hlim_e : Tendsto (fun x ↦ (1 - cdf (expMeasure r) (x - 1)) / (1 - cdf (expMeasure r) x))
      atTop (𝓝 (exp r)) := tendsto_const_nhds.congr'
    ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      dsimp only; rw [cdf_expMeasure_eq hr (x - 1), cdf_expMeasure_eq hr x,
        ite_eq_left (by linarith : 0 ≤ x - 1), ite_eq_left (by linarith : 0 ≤ x),
        sub_sub_cancel, sub_sub_cancel, ← exp_sub]; congr 1; ring)
  linarith [tendsto_nhds_unique hlim_e (hlong.2.2 1), add_one_le_exp r]
/-- Negative subexponential witness: no positive-rate exponential law `expMeasure r` is
subexponential. -/
theorem not_isSubexponentialMeasure_expMeasure {r : ℝ} (hr : 0 < r) :
    ¬ IsSubexponentialMeasure (expMeasure r) := fun h ↦
  not_isLongTailed_cdf_expMeasure hr h.isLongTailed
end SuperHeavyAndWitnesses
end ProbabilityTheory
