/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Survival.MonotoneHazard
public import PaperLib.Statistics.Survival.Orderings
public import TauCeti.Probability.Distributions.LogLogistic.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Odds Functions and Monotone Odds-Rate Aging Classes

The odds function `oddsFun μ x = cdf μ x / survivalFun μ x` and the increasing odds rate (`IsIOR`)
and decreasing odds rate (`IsDOR`) nonparametric aging classes for real measures on `ℝ`, together
with stochastic-order equivalences, derivative monotonicity/antitonicity characterizations, the
`IsIFR → IsIOR` aging-hierarchy bridge, and exponential and log-logistic evaluations and separation
witnesses, formalized unconditionally under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.oddsFun`: odds function $O_\mu(x) = F_\mu(x) / S_\mu(x)$ on `Measure ℝ`
  (taking the totalized value `0` where $S_\mu(x) = 0$).
* `ProbabilityTheory.IsIOR`, `ProbabilityTheory.IsDOR`: convexity and concavity aging classes for
  `oddsFun μ` on `{t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}`.

## Main results

* `ProbabilityTheory.oddsFun_eq_inv_survivalFun_sub_one`,
  `ProbabilityTheory.oddsFun_eq_exp_cumHazardFun_sub_one`: reciprocal-survival and exponential
  cumulative-hazard identities under `0 < survivalFun μ x`.
* `ProbabilityTheory.monotoneOn_oddsFun`, `ProbabilityTheory.continuousWithinAt_oddsFun`,
  `ProbabilityTheory.hasDerivAt_oddsFun`: monotonicity, right-continuity, and derivative formula.
* `ProbabilityTheory.survivalFun_le_iff_oddsFun_le`,
  `ProbabilityTheory.stochOrderLe_iff_oddsFun_le`: pointwise and global first-order stochastic
  dominance equivalences via reversed odds ordering.
* `ProbabilityTheory.isIOR_iff_monotoneOn_oddsRate`,
  `ProbabilityTheory.isDOR_iff_antitoneOn_oddsRate`: odds-rate derivative characterizations.
* `ProbabilityTheory.isIOR_of_isIFR`: every `IsIFR` measure is `IsIOR`.
* `ProbabilityTheory.isIOR_expMeasure`, `ProbabilityTheory.not_isDOR_expMeasure`,
  `ProbabilityTheory.isIOR_logLogisticMeasure_iff`,
  `ProbabilityTheory.isDOR_logLogisticMeasure_iff`,
  `ProbabilityTheory.exists_isIOR_and_not_isIFR`, `ProbabilityTheory.exists_isIOR_and_not_isDOR`,
  `ProbabilityTheory.exists_isDOR_and_not_isIOR`: exponential and log-logistic characterizations
  and strict separation witnesses.

## References

* [S. Bennett, *Analysis of survival data by the proportional odds model*][bennett1983] (1983),
  Statistics in Medicine 2(2), 273–277, doi:10.1002/sim.4780020223.
* [S. N. U. A. Kirmani and R. C. Gupta, *On the Proportional Odds Model in Survival
  Analysis*][kirmanigupta2001] (2001), Annals of the Institute of Statistical Mathematics 53(2),
  203–216, doi:10.1023/a:1012458303498.
* [Y. Wang, A. M. Hossain, and W. J. Zimmer, *Monotone Log-Odds Rate Distributions in Reliability
  Analysis*][wang2003] (2003), Communications in Statistics – Theory and Methods 32(11),
  2227–2244, doi:10.1081/sta-120024477.
* [A. W. Marshall and I. Olkin, *Life Distributions*][marshallolkin2007] (2007), Springer,
  doi:10.1007/978-0-387-68477-2.
* [T. Lando, I. Arab, and P. E. Oliveira, *Properties of increasing odds rate distributions with a
  statistical application*][lando2022] (2022), Journal of Statistical Planning and Inference 221,
  121–133, doi:10.1016/j.jspi.2022.05.004.
* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic orders and shape
  properties for a new distorted proportional odds model*, arXiv:2411.03828 (2025) (source
  licensed under CC BY 4.0).

## Tags

survival analysis, odds function, increasing odds rate, decreasing odds rate, stochastic order,
log-logistic
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Odds function and elementary analytic properties -/

section OddsFunction

/-- The odds function $O_\mu(x) = F_\mu(x) / S_\mu(x)$ of a real measure $\mu$ (taking the
totalized value `0` where $S_\mu(x) = 0$). -/
noncomputable def oddsFun (μ : Measure ℝ) (x : ℝ) : ℝ :=
  cdf μ x / survivalFun μ x

/-- Definitional expansion of `oddsFun`. -/
theorem oddsFun_def (μ : Measure ℝ) (x : ℝ) :
    oddsFun μ x = cdf μ x / survivalFun μ x := by rfl

/-- Pointwise evaluation of `oddsFun`. -/
@[simp, grind =]
theorem oddsFun_apply (μ : Measure ℝ) (x : ℝ) :
    oddsFun μ x = cdf μ x / survivalFun μ x := by rfl

/-- The odds function is everywhere nonnegative. -/
theorem oddsFun_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ oddsFun μ x :=
  div_nonneg (cdf_nonneg μ x) (survivalFun_nonneg μ x)

/-- Where survival vanishes, `oddsFun` evaluates to `0` by totalized division by zero. -/
theorem oddsFun_of_survivalFun_eq_zero {μ : Measure ℝ} {x : ℝ}
    (hx : survivalFun μ x = 0) : oddsFun μ x = 0 := by
  simp [hx]

/-- Where survival is strictly positive, $O_\mu(x) = S_\mu(x)^{-1} - 1$. -/
theorem oddsFun_eq_inv_survivalFun_sub_one {μ : Measure ℝ} {x : ℝ}
    (hx : 0 < survivalFun μ x) :
    oddsFun μ x = (survivalFun μ x)⁻¹ - 1 := by
  have hcdf : cdf μ x = 1 - survivalFun μ x := by rw [survivalFun_def, sub_sub_cancel]
  rw [oddsFun_apply, hcdf, sub_div, one_div, div_self hx.ne']

/-- Where survival is strictly positive, $O_\mu(x) = \exp(\Lambda_\mu(x)) - 1$. -/
theorem oddsFun_eq_exp_cumHazardFun_sub_one {μ : Measure ℝ} {x : ℝ}
    (hx : 0 < survivalFun μ x) :
    oddsFun μ x = Real.exp (cumHazardFun μ x) - 1 := by
  rw [oddsFun_eq_inv_survivalFun_sub_one hx, survivalFun_eq_exp_neg_cumHazardFun hx,
    ← Real.exp_neg, neg_neg]

/-- The odds function is monotone nondecreasing on `{x | 0 < survivalFun μ x}`. -/
theorem monotoneOn_oddsFun (μ : Measure ℝ) :
    MonotoneOn (oddsFun μ) {x : ℝ | 0 < survivalFun μ x} := by
  intro x hx y hy hxy
  rw [oddsFun_eq_inv_survivalFun_sub_one hx, oddsFun_eq_inv_survivalFun_sub_one hy]
  exact sub_le_sub_right (inv_anti₀ hy (antitone_survivalFun μ hxy)) 1

/-- The odds function is right-continuous at every point `t` with `0 < survivalFun μ t`. -/
theorem continuousWithinAt_oddsFun {μ : Measure ℝ} {t : ℝ} (ht : 0 < survivalFun μ t) :
    ContinuousWithinAt (oddsFun μ) (Set.Ici t) t :=
  ((cdf μ).right_continuous t).div (rightContinuous_survivalFun μ t) ht.ne'

/-- Derivative `d / survivalFun μ x ^ 2` of `oddsFun μ` where `cdf μ` has derivative `d` and
`0 < survivalFun μ x`. -/
theorem hasDerivAt_oddsFun {μ : Measure ℝ} {x d : ℝ}
    (hd : HasDerivAt (cdf μ) d x) (hx : 0 < survivalFun μ x) :
    HasDerivAt (oddsFun μ) (d / survivalFun μ x ^ 2) x := by
  have heqS : survivalFun μ = fun t ↦ 1 - cdf μ t := funext (survivalFun_def μ)
  have hS : HasDerivAt (survivalFun μ) (-d) x := heqS ▸ hd.const_sub 1
  have heqO : oddsFun μ = fun t ↦ cdf μ t / survivalFun μ t := funext (oddsFun_apply μ)
  rw [heqO]
  convert hd.div hS hx.ne' using 1
  rw [survivalFun_def]
  ring

end OddsFunction

/-! ### Stochastic-order bridges and concrete family evaluations -/

section OrdersAndEvaluations

/-- At any point `x` where both `survivalFun μ x` and `survivalFun ν x` are strictly positive,
`survivalFun μ x ≤ survivalFun ν x ↔ oddsFun ν x ≤ oddsFun μ x`. -/
theorem survivalFun_le_iff_oddsFun_le {μ ν : Measure ℝ} {x : ℝ}
    (hμ : 0 < survivalFun μ x) (hν : 0 < survivalFun ν x) :
    survivalFun μ x ≤ survivalFun ν x ↔ oddsFun ν x ≤ oddsFun μ x := by
  rw [oddsFun_eq_inv_survivalFun_sub_one hν, oddsFun_eq_inv_survivalFun_sub_one hμ,
    sub_le_sub_iff_right, inv_le_inv₀ hν hμ]

/-- For measures with globally positive survival functions, first-order stochastic dominance
`StochOrderLe μ ν` is equivalent to reversed pointwise odds ordering
`∀ x, oddsFun ν x ≤ oddsFun μ x`. -/
theorem stochOrderLe_iff_oddsFun_le {μ ν : Measure ℝ}
    (hμ : ∀ x, 0 < survivalFun μ x) (hν : ∀ x, 0 < survivalFun ν x) :
    StochOrderLe μ ν ↔ ∀ x, oddsFun ν x ≤ oddsFun μ x := by
  rw [stochOrderLe_iff]
  exact forall_congr' fun x ↦ survivalFun_le_iff_oddsFun_le (hμ x) (hν x)

/-- On `[0, ∞)`, the odds function of `expMeasure r` (`r > 0`) is `Real.exp (r * x) - 1`. -/
theorem oddsFun_expMeasure {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    oddsFun (expMeasure r) x = Real.exp (r * x) - 1 := by
  rw [oddsFun_eq_exp_cumHazardFun_sub_one (survivalFun_expMeasure_pos hr x),
    cumHazardFun_expMeasure_of_nonneg hr hx]

/-- Below zero, the odds function of `expMeasure r` (`r > 0`) vanishes. -/
theorem oddsFun_expMeasure_of_neg {r x : ℝ} (hr : 0 < r) (hx : x < 0) :
    oddsFun (expMeasure r) x = 0 := by
  rw [oddsFun_eq_exp_cumHazardFun_sub_one (survivalFun_expMeasure_pos hr x),
    cumHazardFun_expMeasure_of_neg hr hx, Real.exp_zero, sub_self]

/-- For positive parameters `a > 0` and `b > 0`, the survival function of `logLogisticMeasure a b`
is strictly positive everywhere on `ℝ`. -/
theorem survivalFun_logLogisticMeasure_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 < survivalFun (TauCeti.Probability.logLogisticMeasure a b) x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [survivalFun_def, TauCeti.Probability.one_sub_cdf_logLogisticMeasure ha hb hx]
    have hpow : 0 ≤ (x / a) ^ b := Real.rpow_nonneg (div_nonneg hx ha.le) b
    positivity
  · rw [survivalFun_def, TauCeti.Probability.cdf_logLogisticMeasure_eq ha hb x,
      ite_eq_left hx.le, sub_zero]
    exact zero_lt_one

/-- On `[0, ∞)`, `survivalFun (logLogisticMeasure a b) x = (1 + (x / a) ^ b)⁻¹`. -/
theorem survivalFun_logLogisticMeasure_of_nonneg {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) :
    survivalFun (TauCeti.Probability.logLogisticMeasure a b) x = (1 + (x / a) ^ b)⁻¹ := by
  rw [survivalFun_def, TauCeti.Probability.one_sub_cdf_logLogisticMeasure ha hb hx]

/-- On `[0, ∞)`, the odds function of `logLogisticMeasure a b` (`a > 0`, `b > 0`) is
`(x / a) ^ b`. -/
theorem oddsFun_logLogisticMeasure {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    oddsFun (TauCeti.Probability.logLogisticMeasure a b) x = (x / a) ^ b := by
  rw [oddsFun_eq_inv_survivalFun_sub_one (survivalFun_logLogisticMeasure_pos ha hb x),
    survivalFun_logLogisticMeasure_of_nonneg ha hb hx, inv_inv, add_sub_cancel_left]

end OrdersAndEvaluations

/-! ### Increasing and decreasing odds rate classes and derivative criteria -/

section MonotoneOddsClasses

/-- Increasing odds rate (IOR) aging class: `oddsFun μ` is convex on
`{t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}`. -/
class IsIOR (μ : Measure ℝ) : Prop where
  /-- Convexity of `oddsFun μ` on `[0, ∞) ∩ {t | 0 < survivalFun μ t}`. -/
  convexOn_oddsFun : ConvexOn ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} (oddsFun μ)

/-- Decreasing odds rate (DOR) aging class: `oddsFun μ` is concave on
`{t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}`. -/
class IsDOR (μ : Measure ℝ) : Prop where
  /-- Concavity of `oddsFun μ` on `[0, ∞) ∩ {t | 0 < survivalFun μ t}`. -/
  concaveOn_oddsFun : ConcaveOn ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} (oddsFun μ)

/-- Characterization of `IsIOR μ` via convexity of `oddsFun μ`. -/
@[simp, grind =]
theorem isIOR_iff {μ : Measure ℝ} :
    IsIOR μ ↔ ConvexOn ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} (oddsFun μ) :=
  ⟨fun h ↦ h.convexOn_oddsFun, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsDOR μ` via concavity of `oddsFun μ`. -/
@[simp, grind =]
theorem isDOR_iff {μ : Measure ℝ} :
    IsDOR μ ↔ ConcaveOn ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} (oddsFun μ) :=
  ⟨fun h ↦ h.concaveOn_oddsFun, fun h ↦ ⟨h⟩⟩

/-- Convexity of `oddsFun μ` under `[IsIOR μ]`. -/
theorem convexOn_oddsFun_of_isIOR (μ : Measure ℝ) [IsIOR μ] :
    ConvexOn ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} (oddsFun μ) :=
  IsIOR.convexOn_oddsFun

/-- Concavity of `oddsFun μ` under `[IsDOR μ]`. -/
theorem concaveOn_oddsFun_of_isDOR (μ : Measure ℝ) [IsDOR μ] :
    ConcaveOn ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} (oddsFun μ) :=
  IsDOR.concaveOn_oddsFun

private theorem convex_posSurvivalDomain_odds (μ : Measure ℝ) :
    Convex ℝ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} :=
  Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩

private theorem convex_posPosSurvivalDomain_odds (μ : Measure ℝ) :
    Convex ℝ {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} :=
  Set.OrdConnected.convex ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le hz.1, hy.2.trans_le (antitone_survivalFun μ hz.2)⟩⟩

private theorem continuousOn_oddsFun_of_survivalFun {μ : Measure ℝ}
    (hcont : ContinuousOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}) :
    ContinuousOn (oddsFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := by
  have hcont_cdf : ContinuousOn (cdf μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} := by
    have heq : (cdf μ : ℝ → ℝ) = fun t ↦ 1 - survivalFun μ t :=
      funext fun t ↦ by rw [survivalFun_def, sub_sub_cancel]
    rw [heq]
    exact continuousOn_const.sub hcont
  exact hcont_cdf.div hcont fun _ ht ↦ ht.2.ne'

private theorem interior_posSurvivalDomain_subset (μ : Measure ℝ) :
    interior {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t} ⊆
      {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} := fun x hx ↦ by
  obtain ⟨y, hyx, hyD⟩ := Eventually.exists_lt (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨hyD.1.trans_lt hyx, (interior_subset hx).2⟩

/-- Odds-rate monotonicity characterization of `IsIOR`: when `survivalFun μ` is continuous on
`{t | 0 ≤ t ∧ 0 < survivalFun μ t}` and `cdf μ` has derivative `f t` on
`{t | 0 < t ∧ 0 < survivalFun μ t}`, `IsIOR μ` holds if and only if the odds rate
`f t / survivalFun μ t ^ 2` is monotone on `{t | 0 < t ∧ 0 < survivalFun μ t}`. -/
theorem isIOR_iff_monotoneOn_oddsRate {μ : Measure ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t})
    (hderiv : ∀ t, 0 < t → 0 < survivalFun μ t → HasDerivAt (cdf μ) (f t) t) :
    IsIOR μ ↔
      MonotoneOn (fun t ↦ f t / survivalFun μ t ^ 2)
        {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} := by
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  set D' : Set ℝ := {t : ℝ | 0 < t ∧ 0 < survivalFun μ t}
  have hD'_sub : D' ⊆ D := fun _ ht ↦ ⟨ht.1.le, ht.2⟩
  have hderiv_O : ∀ t ∈ D', HasDerivAt (oddsFun μ) (f t / survivalFun μ t ^ 2) t :=
    fun t ht ↦ hasDerivAt_oddsFun (hderiv t ht.1 ht.2) ht.2
  rw [isIOR_iff]
  constructor
  · intro hconv
    have hconv' : ConvexOn ℝ D' (oddsFun μ) :=
      hconv.subset hD'_sub (convex_posPosSurvivalDomain_odds μ)
    have hmono := hconv'.monotoneOn_deriv (fun t ht ↦ (hderiv_O t ht).differentiableAt)
    intro x hx y hy hxy
    dsimp only
    rw [← (hderiv_O x hx).deriv, ← (hderiv_O y hy).deriv]
    exact hmono hx hy hxy
  · intro hmono
    have hint_sub : interior D ⊆ D' := interior_posSurvivalDomain_subset μ
    have hcont_O : ContinuousOn (oddsFun μ) D := continuousOn_oddsFun_of_survivalFun hcont
    have hdiff_O : DifferentiableOn ℝ (oddsFun μ) (interior D) :=
      fun t ht ↦ (hderiv_O t (hint_sub ht)).differentiableAt.differentiableWithinAt
    have hmono_deriv : MonotoneOn (deriv (oddsFun μ)) (interior D) := by
      intro x hx y hy hxy
      rw [(hderiv_O x (hint_sub hx)).deriv, (hderiv_O y (hint_sub hy)).deriv]
      exact hmono (hint_sub hx) (hint_sub hy) hxy
    exact hmono_deriv.convexOn_of_deriv (convex_posSurvivalDomain_odds μ) hcont_O hdiff_O

/-- Odds-rate antitonicity characterization of `IsDOR`: when `survivalFun μ` is continuous on
`{t | 0 ≤ t ∧ 0 < survivalFun μ t}` and `cdf μ` has derivative `f t` on
`{t | 0 < t ∧ 0 < survivalFun μ t}`, `IsDOR μ` holds if and only if the odds rate
`f t / survivalFun μ t ^ 2` is antitone on `{t | 0 < t ∧ 0 < survivalFun μ t}`. -/
theorem isDOR_iff_antitoneOn_oddsRate {μ : Measure ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t})
    (hderiv : ∀ t, 0 < t → 0 < survivalFun μ t → HasDerivAt (cdf μ) (f t) t) :
    IsDOR μ ↔
      AntitoneOn (fun t ↦ f t / survivalFun μ t ^ 2)
        {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} := by
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  set D' : Set ℝ := {t : ℝ | 0 < t ∧ 0 < survivalFun μ t}
  have hD'_sub : D' ⊆ D := fun _ ht ↦ ⟨ht.1.le, ht.2⟩
  have hderiv_O : ∀ t ∈ D', HasDerivAt (oddsFun μ) (f t / survivalFun μ t ^ 2) t :=
    fun t ht ↦ hasDerivAt_oddsFun (hderiv t ht.1 ht.2) ht.2
  rw [isDOR_iff]
  constructor
  · intro hconc
    have hconc' : ConcaveOn ℝ D' (oddsFun μ) :=
      hconc.subset hD'_sub (convex_posPosSurvivalDomain_odds μ)
    have hanti := hconc'.antitoneOn_deriv (fun t ht ↦ (hderiv_O t ht).differentiableAt)
    intro x hx y hy hxy
    dsimp only
    rw [← (hderiv_O x hx).deriv, ← (hderiv_O y hy).deriv]
    exact hanti hx hy hxy
  · intro hanti
    have hint_sub : interior D ⊆ D' := interior_posSurvivalDomain_subset μ
    have hcont_O : ContinuousOn (oddsFun μ) D := continuousOn_oddsFun_of_survivalFun hcont
    have hdiff_O : DifferentiableOn ℝ (oddsFun μ) (interior D) :=
      fun t ht ↦ (hderiv_O t (hint_sub ht)).differentiableAt.differentiableWithinAt
    have hanti_deriv : AntitoneOn (deriv (oddsFun μ)) (interior D) := by
      intro x hx y hy hxy
      rw [(hderiv_O x (hint_sub hx)).deriv, (hderiv_O y (hint_sub hy)).deriv]
      exact hanti (hint_sub hx) (hint_sub hy) hxy
    exact hanti_deriv.concaveOn_of_deriv (convex_posSurvivalDomain_odds μ) hcont_O hdiff_O

end MonotoneOddsClasses

/-! ### Aging hierarchy bridge and concrete separation witnesses -/

section HierarchyAndWitnesses

/-- Every `IsIFR` measure is `IsIOR`: on `{t | 0 ≤ t ∧ 0 < survivalFun μ t}`, `cumHazardFun μ`
is convex and `oddsFun μ t = Real.exp (cumHazardFun μ t) - 1`. -/
theorem isIOR_of_isIFR {μ : Measure ℝ} [IsIFR μ] : IsIOR μ := by
  set D : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t}
  have hD : Convex ℝ D := convex_posSurvivalDomain_odds μ
  have hΛ : ConvexOn ℝ D (cumHazardFun μ) := isIFR_iff_convexOn_cumHazardFun.mp ‹IsIFR μ›
  rw [isIOR_iff]
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ D := hD hx hy ha hb hab
  rw [oddsFun_eq_exp_cumHazardFun_sub_one hxy.2, oddsFun_eq_exp_cumHazardFun_sub_one hx.2,
    oddsFun_eq_exp_cumHazardFun_sub_one hy.2]
  have hconv_Λ := hΛ.2 hx hy ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (cumHazardFun μ x)) (mem_univ (cumHazardFun μ y)) ha hb hab
  have hmono : Real.exp (cumHazardFun μ (a • x + b • y)) ≤
      Real.exp (a • cumHazardFun μ x + b • cumHazardFun μ y) :=
    Real.exp_le_exp.mpr hconv_Λ
  simp only [smul_eq_mul] at hexp hmono ⊢
  linarith

/-- Every positive-rate exponential law is IOR. -/
theorem isIOR_expMeasure {r : ℝ} (hr : 0 < r) : IsIOR (expMeasure r) :=
  @isIOR_of_isIFR _ (isIFR_expMeasure hr)

/-- No positive-rate exponential law is DOR. -/
theorem not_isDOR_expMeasure {r : ℝ} (hr : 0 < r) : ¬ IsDOR (expMeasure r) := by
  rw [isDOR_iff]; intro hconc
  have h0 : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (expMeasure r) t} :=
    ⟨le_rfl, survivalFun_expMeasure_pos hr 0⟩
  have h2 : (2 / r : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (expMeasure r) t} :=
    ⟨div_nonneg zero_le_two hr.le, survivalFun_expMeasure_pos hr (2 / r)⟩
  have hineq := hconc.2 h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 / r) = 1 / r := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hmid, oddsFun_expMeasure hr le_rfl, oddsFun_expMeasure hr (div_nonneg zero_le_two hr.le),
    oddsFun_expMeasure hr (div_nonneg zero_le_one hr.le), mul_zero,
    mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne', Real.exp_zero] at hineq
  have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  simp only [smul_eq_mul] at hineq
  rw [hexp2] at hineq
  nlinarith

private theorem posSurvivalDomain_logLogisticMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (TauCeti.Probability.logLogisticMeasure a b) t} =
      Set.Ici 0 := by
  ext t
  simp [survivalFun_logLogisticMeasure_pos ha hb t]

private theorem oddsFun_logLogisticMeasure_eq_inv_mul_rpow {a b t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (ht : 0 ≤ t) :
    oddsFun (TauCeti.Probability.logLogisticMeasure a b) t = (a ^ b)⁻¹ * t ^ b := by
  rw [oddsFun_logLogisticMeasure ha hb ht, Real.div_rpow ht ha.le, div_eq_inv_mul]

/-- A log-logistic law `logLogisticMeasure a b` with `a > 0` and `1 ≤ b` is IOR. -/
theorem isIOR_logLogisticMeasure {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    IsIOR (TauCeti.Probability.logLogisticMeasure a b) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  rw [isIOR_iff, posSurvivalDomain_logLogisticMeasure ha hb0]
  have hscale : 0 ≤ (a ^ b)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg ha.le b)
  refine ((convexOn_rpow hb).smul hscale).congr fun t (ht : 0 ≤ t) ↦ ?_
  exact (oddsFun_logLogisticMeasure_eq_inv_mul_rpow ha hb0 ht).symm

/-- A log-logistic law `logLogisticMeasure a b` with `a > 0` and `1 < b` is *not* DOR. -/
theorem not_isDOR_logLogisticMeasure_of_one_lt {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    ¬ IsDOR (TauCeti.Probability.logLogisticMeasure a b) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [isDOR_iff, posSurvivalDomain_logLogisticMeasure ha hb0]; intro hconc
  have hineq := hconc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hstrict : (1 / 2 : ℝ) ^ b < 1 / 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hb
  have hmid_nn : 0 ≤ (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) := by norm_num
  rw [oddsFun_logLogisticMeasure_eq_inv_mul_rpow ha hb0 hmid_nn,
    oddsFun_logLogisticMeasure_eq_inv_mul_rpow ha hb0 le_rfl,
    oddsFun_logLogisticMeasure_eq_inv_mul_rpow ha hb0 zero_le_one] at hineq
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.zero_rpow hb0.ne', Real.one_rpow]
    at hineq
  have hmul := mul_lt_mul_of_pos_left hstrict (inv_pos.mpr (Real.rpow_pos_of_pos ha b))
  linarith

/-- Exact characterization of `IsIOR` for the log-logistic family (`a > 0`, `b > 0`). -/
theorem isIOR_logLogisticMeasure_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsIOR (TauCeti.Probability.logLogisticMeasure a b) ↔ 1 ≤ b := by
  refine ⟨fun h ↦ not_lt.mp fun hlt ↦ ?_, isIOR_logLogisticMeasure ha⟩
  rw [isIOR_iff, posSurvivalDomain_logLogisticMeasure ha hb] at h
  have hineq := h.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hstrict : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ b := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hlt
  have hmid_nn : 0 ≤ (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) := by norm_num
  rw [oddsFun_logLogisticMeasure_eq_inv_mul_rpow ha hb hmid_nn,
    oddsFun_logLogisticMeasure_eq_inv_mul_rpow ha hb le_rfl,
    oddsFun_logLogisticMeasure_eq_inv_mul_rpow ha hb zero_le_one] at hineq
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.zero_rpow hb.ne', Real.one_rpow]
    at hineq
  have hmul := mul_lt_mul_of_pos_left hstrict (inv_pos.mpr (Real.rpow_pos_of_pos ha b))
  linarith

/-- A log-logistic law `logLogisticMeasure a b` with `a > 0` and `0 < b ≤ 1` is DOR. -/
theorem isDOR_logLogisticMeasure {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    IsDOR (TauCeti.Probability.logLogisticMeasure a b) := by
  rw [isDOR_iff, posSurvivalDomain_logLogisticMeasure ha hb0]
  have hscale : 0 ≤ (a ^ b)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg ha.le b)
  refine ((Real.concaveOn_rpow hb0.le hb1).smul hscale).congr fun t (ht : 0 ≤ t) ↦ ?_
  exact (oddsFun_logLogisticMeasure_eq_inv_mul_rpow ha hb0 ht).symm

/-- A log-logistic law `logLogisticMeasure a b` with `a > 0` and `0 < b < 1` is *not* IOR. -/
theorem not_isIOR_logLogisticMeasure_of_lt_one {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    ¬ IsIOR (TauCeti.Probability.logLogisticMeasure a b) := fun h ↦
  hb1.not_ge ((isIOR_logLogisticMeasure_iff ha hb0).mp h)

/-- Exact characterization of `IsDOR` for the log-logistic family (`a > 0`, `b > 0`). -/
theorem isDOR_logLogisticMeasure_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsDOR (TauCeti.Probability.logLogisticMeasure a b) ↔ b ≤ 1 :=
  ⟨fun h ↦ not_lt.mp fun hgt ↦ not_isDOR_logLogisticMeasure_of_one_lt ha hgt h,
    isDOR_logLogisticMeasure ha hb⟩

/-- The unit log-logistic law `logLogisticMeasure 1 1` is *not* IFR. -/
theorem not_isIFR_logLogisticMeasure_one_one :
    ¬ IsIFR (TauCeti.Probability.logLogisticMeasure 1 1) := by
  rw [isIFR_iff]; intro h
  have hle := h (s := 0) (t := 1) (δ := 1) le_rfl zero_le_one zero_le_one
  rw [zero_add] at hle
  have hS0 : survivalFun (TauCeti.Probability.logLogisticMeasure 1 1) 0 = 1 := by
    rw [survivalFun_logLogisticMeasure_of_nonneg one_pos one_pos le_rfl]; norm_num
  have hS1 : survivalFun (TauCeti.Probability.logLogisticMeasure 1 1) 1 = 1 / 2 := by
    rw [survivalFun_logLogisticMeasure_of_nonneg one_pos one_pos zero_le_one]; norm_num
  have hS2 : survivalFun (TauCeti.Probability.logLogisticMeasure 1 1) (1 + 1) = 1 / 3 := by
    rw [survivalFun_logLogisticMeasure_of_nonneg one_pos one_pos (by norm_num)]; norm_num
  simp_rw [hS2, hS0, hS1] at hle
  norm_num at hle

/-- Strict hierarchy witness: a probability measure on `[0, ∞)` that is `IsIOR` yet not
`IsIFR`. -/
theorem exists_isIOR_and_not_isIFR :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsIOR μ ∧ ¬ IsIFR μ := by
  refine ⟨TauCeti.Probability.logLogisticMeasure 1 1,
    TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure one_pos one_pos, ?_,
    isIOR_logLogisticMeasure one_pos le_rfl, not_isIFR_logLogisticMeasure_one_one⟩
  exact measure_mono_null Set.Iio_subset_Iic_self
    (TauCeti.Probability.logLogisticMeasure_Iic_zero 1 1)

/-- Strict separation witness: a probability measure on `[0, ∞)` that is IOR and not DOR. -/
theorem exists_isIOR_and_not_isDOR :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsIOR μ ∧ ¬ IsDOR μ := by
  refine ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos, ?_,
    isIOR_expMeasure one_pos, not_isDOR_expMeasure one_pos⟩
  exact measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx hlt ↦ hx.not_gt hlt)

/-- Strict separation witness: a probability measure on `[0, ∞)` that is DOR and not IOR. -/
theorem exists_isDOR_and_not_isIOR :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsDOR μ ∧ ¬ IsIOR μ := by
  refine ⟨TauCeti.Probability.logLogisticMeasure 1 (1 / 2),
    TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure one_pos (by norm_num), ?_,
    isDOR_logLogisticMeasure one_pos (by norm_num) (by norm_num),
    not_isIOR_logLogisticMeasure_of_lt_one one_pos (by norm_num) (by norm_num)⟩
  exact measure_mono_null Set.Iio_subset_Iic_self
    (TauCeti.Probability.logLogisticMeasure_Iic_zero 1 (1 / 2))

end HierarchyAndWitnesses

end ProbabilityTheory
