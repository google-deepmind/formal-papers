module

public import PaperLib.InformationTheory.Entropy.Extropy.PastLifetime
public import PaperLib.InformationTheory.Entropy.Extropy.Weighted
public import PaperLib.Statistics.Survival.HazardAging
public import PaperLib.Statistics.Survival.Orderings
public import PaperLib.Statistics.Survival.ReversedHazard
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Hazard
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Hazard
import TauCeti.Probability.Distributions.Weibull.Hazard
import TauCeti.Probability.Hazard

/-!
# Relative Aging Orders and Cumulative Ratio Bridges

Density-based hazard rates (`densityHazardRate`, unified with
`PaperLib.InformationTheory.hazardRate`) bridged to `ProbabilityTheory.hazardRate`, a derivative
characterization of `ProbabilityTheory.IsDRHR` in terms of
`PaperLib.InformationTheory.reversedHazardRate` and `ProbabilityTheory.revHazardRate` extending
`PaperLib.Statistics.Survival.ReversedHazard`, relative aging orders in hazard rate
(`RelHazardRateLe`, bridged to `ProbabilityTheory.AgingFasterLe`) and reversed hazard rate
(`RelReversedHazardRateLe`), inheritance of `IsIFR` and `IsDRHR` under relative aging,
Fubini-based cumulative hazard and reversed cumulative hazard (`cumRevHazardFun`) ratio
monotonicity bridges (Khaledi et al. 2009 Lemma 2.1 and Hazra--Misra 2021 Lemma), and
non-vacuity and sharpness witnesses on exponential, uniform, Weibull, and Lomax laws.

## Main declarations

- `ProbabilityTheory.densityHazardRate`, `ProbabilityTheory.densityHazardRate_def`,
  `ProbabilityTheory.densityHazardRate_eq_informationTheory_hazardRate`: density-based hazard rate
  $r_\mu(t) = f(t) / S_\mu(t)$, unified with `PaperLib.InformationTheory.hazardRate`, with
  `isIFR_iff_monotoneOn_densityHazardRate`, `isDFR_iff_antitoneOn_densityHazardRate`,
  `integral_densityHazardRate_eq_cumHazardFun`, and pointwise agreement with
  `ProbabilityTheory.hazardRate`.
- `ProbabilityTheory.reversedHazardRate_eq_revHazardRate`,
  `ProbabilityTheory.revHazardRate_eq_reversedHazardRate`,
  `ProbabilityTheory.integral_revHazardRate_Ioi_eq_cumRevHazardFun`: bridges between
  `PaperLib.InformationTheory.reversedHazardRate`, `ProbabilityTheory.revHazardRate`, and
  `ProbabilityTheory.cumRevHazardFun`.
- `ProbabilityTheory.isDRHR_iff_antitoneOn_reversedHazardRate`,
  `ProbabilityTheory.isDRHR_iff_antitoneOn_revHazardRate_of_hasDerivAt`: reversed-hazard-rate
  antitonicity characterization of `ProbabilityTheory.IsDRHR` on `(0, ∞)` via pointwise CDF
  derivatives.
- `ProbabilityTheory.RelHazardRateLe`, `ProbabilityTheory.RelReversedHazardRateLe`,
  `ProbabilityTheory.relReversedHazardRateLe_iff_revHazardRate`: relative aging orders in hazard
  rate and reversed hazard rate, with `agingFasterLe_of_relHazardRateLe`,
  `relHazardRateLe_of_agingFasterLe`, `isIFR_of_relHazardRateLe`, and
  `isDRHR_of_relReversedHazardRateLe`.
- `ProbabilityTheory.cumHazardFun_mul_le_of_relHazardRateLe`,
  `ProbabilityTheory.antitoneOn_cumHazardFun_div_of_relHazardRateLe`: Khaledi et al. (2009)
  cumulative hazard ratio comparison.
- `ProbabilityTheory.cumRevHazardFun_mul_le_of_relReversedHazardRateLe`,
  `ProbabilityTheory.monotoneOn_cumRevHazardFun_div_of_relReversedHazardRateLe`,
  `ProbabilityTheory.neg_log_cdf_mul_le_of_relReversedHazardRateLe`,
  `ProbabilityTheory.monotoneOn_neg_log_cdf_div_of_relReversedHazardRateLe`: Hazra--Misra (2021)
  reversed cumulative hazard ratio comparison.

## References

* Mohamed Kayid, *Stochastic comparisons of record values based on their relative aging*,
  arXiv:2406.15196 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory PaperLib.InformationTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Density-based hazard rate and monotone hazard characterizations -/

section HazardRate

/-- Density-based hazard rate $r_\mu(t) = f(t) / S_\mu(t)$ associated to a measure `μ` and
density `f` (unified with `PaperLib.InformationTheory.hazardRate`; evaluates to `0` where
`survivalFun μ t = 0` by totalized division). -/
noncomputable def densityHazardRate (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  PaperLib.InformationTheory.hazardRate μ f t

/-- Definitional expansion of `densityHazardRate`. -/
theorem densityHazardRate_def (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    densityHazardRate μ f t = f t / survivalFun μ t :=
  PaperLib.InformationTheory.hazardRate_def μ f t

/-- Identification between `ProbabilityTheory.densityHazardRate` and
`PaperLib.InformationTheory.hazardRate`. -/
theorem densityHazardRate_eq_informationTheory_hazardRate (μ : Measure ℝ) (f : ℝ → ℝ)
    (t : ℝ) :
    densityHazardRate μ f t = PaperLib.InformationTheory.hazardRate μ f t := by
  rw [densityHazardRate_def, PaperLib.InformationTheory.hazardRate_def]

/-- The density-based hazard rate is nonnegative wherever `f` is nonnegative. -/
theorem densityHazardRate_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {t : ℝ} (hf : 0 ≤ f t) :
    0 ≤ densityHazardRate μ f t :=
  div_nonneg hf (survivalFun_nonneg μ t)

/-- Wherever survival vanishes, `densityHazardRate` evaluates to `0` by totalized division. -/
theorem densityHazardRate_of_survivalFun_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ} {t : ℝ}
    (ht : survivalFun μ t = 0) : densityHazardRate μ f t = 0 := by
  simp [densityHazardRate_def, ht]

/-- Constant hazard rate of a positive-rate exponential law on `[0, ∞)`: `r` for `0 ≤ t`. -/
theorem densityHazardRate_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    densityHazardRate (expMeasure r) (exponentialPDFReal r) t = r := by
  rw [densityHazardRate_def, survivalFun_def]
  exact TauCeti.Probability.exponentialPDFReal_div_one_sub_cdf hr ht

/-- Where `cdf μ` has right-hand derivative `f t` and survival is positive, `hazardRate μ t`
agrees with `densityHazardRate μ f t`. -/
theorem hazardRate_eq_densityHazardRate_of_hasDerivWithinAt {μ : Measure ℝ} {f : ℝ → ℝ}
    {t : ℝ} (hd : HasDerivWithinAt (cdf μ) (f t) (Set.Ici t) t)
    (ht : 0 < survivalFun μ t) :
    ProbabilityTheory.hazardRate μ t = densityHazardRate μ f t := by
  rw [densityHazardRate_def]; exact hazardRate_eq_div_of_hasDerivWithinAt hd ht

/-- Where `cdf μ` has two-sided derivative `f t` and survival is positive, `hazardRate μ t`
agrees with `densityHazardRate μ f t`. -/
theorem hazardRate_eq_densityHazardRate_of_hasDerivAt {μ : Measure ℝ} {f : ℝ → ℝ}
    {t : ℝ} (hd : HasDerivAt (cdf μ) (f t) t) (ht : 0 < survivalFun μ t) :
    ProbabilityTheory.hazardRate μ t = densityHazardRate μ f t :=
  hazardRate_eq_densityHazardRate_of_hasDerivWithinAt hd.hasDerivWithinAt ht

/-- `IsIFR μ` is equivalent to monotonicity of `densityHazardRate μ f` on
`{t | 0 < t ∧ 0 < survivalFun μ t}` when `survivalFun μ` is continuous on
`{t | 0 ≤ t ∧ 0 < survivalFun μ t}` and `cdf μ` has derivative `f t` on
`{t | 0 < t ∧ 0 < survivalFun μ t}`. -/
theorem isIFR_iff_monotoneOn_densityHazardRate {μ : Measure ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t})
    (hderiv : ∀ t, 0 < t → 0 < survivalFun μ t → HasDerivAt (cdf μ) (f t) t) :
    IsIFR μ ↔
      MonotoneOn (densityHazardRate μ f) {t : ℝ | 0 < t ∧ 0 < survivalFun μ t} := by
  have hfn : densityHazardRate μ f = fun t ↦ f t / survivalFun μ t :=
    funext (densityHazardRate_def μ f)
  rw [hfn]
  exact isIFR_iff_monotoneOn_hazard hcont hderiv

/-- `IsDFR μ` is equivalent to antitonicity of `densityHazardRate μ f` on `(0, ∞)` when
`survivalFun μ` is positive and continuous on `[0, ∞)` and `cdf μ` has derivative `f t` on
`(0, ∞)`. -/
theorem isDFR_iff_antitoneOn_densityHazardRate {μ : Measure ℝ} {f : ℝ → ℝ}
    (hpos : ∀ t ≥ 0, 0 < survivalFun μ t)
    (hcont : ContinuousOn (survivalFun μ) (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt (cdf μ) (f t) t) :
    IsDFR μ ↔ AntitoneOn (densityHazardRate μ f) (Set.Ioi 0) := by
  have hfn : densityHazardRate μ f = fun t ↦ f t / survivalFun μ t :=
    funext (densityHazardRate_def μ f)
  rw [hfn]
  exact isDFR_iff_antitoneOn_hazard hpos hcont hderiv

/-- Integral of `densityHazardRate μ f` over `0..x` equals `cumHazardFun μ x` for a probability
law on `[0, ∞)` presented by a nonnegative density `f`, wherever `0 < survivalFun μ x`. -/
theorem integral_densityHazardRate_eq_cumHazardFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) {x : ℝ} (hSx : 0 < survivalFun μ x) :
    ∫ t in (0 : ℝ)..x, densityHazardRate μ f t = cumHazardFun μ x := by
  have hfn : densityHazardRate μ f = fun t ↦ f t / (1 - cdf μ t) := by
    funext t; rw [densityHazardRate_def, survivalFun_def]
  rw [hfn, cumHazardFun_def, survivalFun_def]
  exact TauCeti.Probability.integral_div_one_sub_cdf_of_eq_withDensity hμ hfm hnn h0
    (survivalFun_pos_iff_cdf_lt_one.mp hSx)

end HazardRate

/-! ### Reversed hazard rate antitonicity characterization of `IsDRHR` -/

section ReversedHazardDerivativeExtension

private theorem convex_posPosCdfDomain (μ : Measure ℝ) :
    Convex ℝ {t : ℝ | 0 < t ∧ 0 < cdf μ t} :=
  Set.OrdConnected.convex ⟨fun _ hx _ _ _ hz ↦
    ⟨hx.1.trans_le hz.1, hx.2.trans_le (monotone_cdf μ hz.1)⟩⟩

/-- Reversed-hazard-rate antitonicity characterization of `IsDRHR` for laws with `cdf μ 0 = 0`:
when `cdf μ` is continuous on `(0, ∞)` and has derivative `f t` on `{t | 0 < t ∧ 0 < cdf μ t}`,
`IsDRHR μ` holds if and only if `reversedHazardRate μ f` is antitone on
`{t | 0 < t ∧ 0 < cdf μ t}`. -/
theorem isDRHR_iff_antitoneOn_reversedHazardRate {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ0 : cdf μ 0 = 0)
    (hcont : ContinuousOn (cdf μ) (Set.Ioi 0))
    (hderiv : ∀ t, 0 < t → 0 < cdf μ t → HasDerivAt (cdf μ) (f t) t) :
    IsDRHR μ ↔
      AntitoneOn (reversedHazardRate μ f) {t : ℝ | 0 < t ∧ 0 < cdf μ t} := by
  set D : Set ℝ := {t : ℝ | 0 < t ∧ 0 < cdf μ t}
  have hD_eq : {t : ℝ | 0 < cdf μ t} = D := by
    ext t
    refine ⟨fun ht ↦ ⟨?_, ht⟩, fun ht ↦ ht.2⟩
    by_contra! ht0
    exact ht.not_ge ((monotone_cdf μ ht0).trans hμ0.le)
  have hderiv_log : ∀ t ∈ D,
      HasDerivAt (fun s ↦ Real.log (cdf μ s)) (reversedHazardRate μ f t) t := fun t ht ↦ by
    rw [reversedHazardRate_def]
    exact (hderiv t ht.1 ht.2).log ht.2.ne'
  rw [isDRHR_iff_concaveOn_log_cdf, hD_eq]
  constructor
  · intro hconc
    have hanti := hconc.antitoneOn_deriv (fun t ht ↦ (hderiv_log t ht).differentiableAt)
    intro x hx y hy hxy
    rw [← (hderiv_log x hx).deriv, ← (hderiv_log y hy).deriv]
    exact hanti hx hy hxy
  · intro hanti
    have hint_sub : interior D ⊆ D := interior_subset
    have hD_sub : D ⊆ Set.Ioi 0 := fun _ ht ↦ ht.1
    have hcont_log : ContinuousOn (fun t ↦ Real.log (cdf μ t)) D :=
      (hcont.mono hD_sub).log fun _ ht ↦ ht.2.ne'
    have hdiff_log : DifferentiableOn ℝ (fun t ↦ Real.log (cdf μ t)) (interior D) :=
      fun t ht ↦ (hderiv_log t (hint_sub ht)).differentiableAt.differentiableWithinAt
    have hanti_deriv : AntitoneOn (deriv (fun t ↦ Real.log (cdf μ t))) (interior D) := by
      intro x hx y hy hxy
      rw [(hderiv_log x (hint_sub hx)).deriv, (hderiv_log y (hint_sub hy)).deriv]
      exact hanti (hint_sub hx) (hint_sub hy) hxy
    exact hanti_deriv.concaveOn_of_deriv (convex_posPosCdfDomain μ) hcont_log hdiff_log

/-- Pointwise identification between `PaperLib.InformationTheory.reversedHazardRate` and
`ProbabilityTheory.revHazardRate`. -/
theorem reversedHazardRate_eq_revHazardRate (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    PaperLib.InformationTheory.reversedHazardRate μ f t = revHazardRate f μ t := by
  rw [PaperLib.InformationTheory.reversedHazardRate_def, revHazardRate_def]

/-- Pointwise identification between `ProbabilityTheory.revHazardRate` and
`PaperLib.InformationTheory.reversedHazardRate`. -/
theorem revHazardRate_eq_reversedHazardRate (f : ℝ → ℝ) (μ : Measure ℝ) (t : ℝ) :
    revHazardRate f μ t = PaperLib.InformationTheory.reversedHazardRate μ f t := by
  rw [revHazardRate_def, PaperLib.InformationTheory.reversedHazardRate_def]

/-- Wherever `0 < cdf μ t` for a probability law `μ` presented by a nonnegative density `f`,
the improper integral of `revHazardRate f μ` on `(t, ∞)` equals `cumRevHazardFun μ t`. -/
theorem integral_revHazardRate_Ioi_eq_cumRevHazardFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {t : ℝ} (htF : 0 < cdf μ t) :
    ∫ s in Set.Ioi t, revHazardRate f μ s = cumRevHazardFun μ t := by
  simp only [revHazardRate_eq_reversedHazardRate, cumRevHazardFun_def]
  exact integral_reversedHazardRate_Ioi hμ hfm hnn htF

/-- Reversed-hazard-rate antitonicity characterization of `IsDRHR` in terms of
`ProbabilityTheory.revHazardRate` via pointwise CDF derivatives on `(0, ∞)`. -/
theorem isDRHR_iff_antitoneOn_revHazardRate_of_hasDerivAt {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ0 : cdf μ 0 = 0) (hcont : ContinuousOn (cdf μ) (Set.Ioi 0))
    (hderiv : ∀ t, 0 < t → 0 < cdf μ t → HasDerivAt (cdf μ) (f t) t) :
    IsDRHR μ ↔ AntitoneOn (revHazardRate f μ) {t : ℝ | 0 < t ∧ 0 < cdf μ t} := by
  rw [isDRHR_iff_antitoneOn_reversedHazardRate hμ0 hcont hderiv,
    show PaperLib.InformationTheory.reversedHazardRate μ f = revHazardRate f μ from
      funext (reversedHazardRate_eq_revHazardRate μ f)]

end ReversedHazardDerivativeExtension

/-! ### Relative hazard rate and relative reversed hazard rate orders -/

section RelativeAgingOrders

/-- Relative hazard rate order (`μ ≤_c ν`): the hazard-rate ratio $r_\mu(t) / r_\nu(t)$ is
monotone nondecreasing on $\{t \ge 0 : S_\mu(t) > 0 \land r_\nu(t) > 0\}$. -/
def RelHazardRateLe (μ ν : Measure ℝ) (f g : ℝ → ℝ) : Prop :=
  MonotoneOn (fun t ↦ densityHazardRate μ f t / densityHazardRate ν g t)
    {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t ∧ 0 < densityHazardRate ν g t}

/-- Definitional expansion of `RelHazardRateLe`. -/
theorem relHazardRateLe_def {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    RelHazardRateLe μ ν f g ↔
      MonotoneOn (fun t ↦ densityHazardRate μ f t / densityHazardRate ν g t)
        {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t ∧ 0 < densityHazardRate ν g t} :=
  Iff.rfl

/-- Characterization of `RelHazardRateLe μ ν f g`. -/
@[simp, grind =]
theorem relHazardRateLe_iff {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    RelHazardRateLe μ ν f g ↔
      MonotoneOn (fun t ↦ densityHazardRate μ f t / densityHazardRate ν g t)
        {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t ∧ 0 < densityHazardRate ν g t} :=
  Iff.rfl

/-- `RelHazardRateLe` is reflexive. -/
theorem relHazardRateLe_refl (μ : Measure ℝ) (f : ℝ → ℝ) : RelHazardRateLe μ μ f f := by
  intro s hs t ht _
  dsimp only
  rw [div_self hs.2.2.ne', div_self ht.2.2.ne']

/-- `RelHazardRateLe` is transitive under intermediate positivity of `densityHazardRate ν g` and
`survivalFun ν`. -/
theorem relHazardRateLe_trans {μ ν ρ : Measure ℝ} {f g k : ℝ → ℝ}
    (h₁ : RelHazardRateLe μ ν f g) (h₂ : RelHazardRateLe ν ρ g k)
    (hν_S : ∀ t ≥ 0, 0 < survivalFun μ t → 0 < survivalFun ν t)
    (hν_r : ∀ t ≥ 0, 0 < survivalFun μ t →
      0 < densityHazardRate ρ k t → 0 < densityHazardRate ν g t)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) :
    RelHazardRateLe μ ρ f k := by
  intro s hs t ht hst
  have hsν : s ∈ {u : ℝ | 0 ≤ u ∧ 0 < survivalFun μ u ∧ 0 < densityHazardRate ν g u} :=
    ⟨hs.1, hs.2.1, hν_r s hs.1 hs.2.1 hs.2.2⟩
  have htν : t ∈ {u : ℝ | 0 ≤ u ∧ 0 < survivalFun μ u ∧ 0 < densityHazardRate ν g u} :=
    ⟨ht.1, ht.2.1, hν_r t ht.1 ht.2.1 ht.2.2⟩
  have hsρ : s ∈ {u : ℝ | 0 ≤ u ∧ 0 < survivalFun ν u ∧ 0 < densityHazardRate ρ k u} :=
    ⟨hs.1, hν_S s hs.1 hs.2.1, hs.2.2⟩
  have htρ : t ∈ {u : ℝ | 0 ≤ u ∧ 0 < survivalFun ν u ∧ 0 < densityHazardRate ρ k u} :=
    ⟨ht.1, hν_S t ht.1 ht.2.1, ht.2.2⟩
  have h1 := h₁ hsν htν hst
  have h2 := h₂ hsρ htρ hst
  have hmul : (densityHazardRate μ f s / densityHazardRate ν g s) *
        (densityHazardRate ν g s / densityHazardRate ρ k s) ≤
      (densityHazardRate μ f t / densityHazardRate ν g t) *
        (densityHazardRate ν g t / densityHazardRate ρ k t) :=
    mul_le_mul h1 h2 (div_nonneg hsν.2.2.le hs.2.2.le)
      (div_nonneg (densityHazardRate_nonneg (hf_nn t ht.1)) htν.2.2.le)
  rwa [div_mul_div_cancel₀ hsν.2.2.ne', div_mul_div_cancel₀ htν.2.2.ne'] at hmul

private lemma survivalFun_pos_of_densityHazardRate_pos {μ : Measure ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : 0 < densityHazardRate μ f t) : 0 < survivalFun μ t := by
  refine (survivalFun_nonneg μ t).lt_of_ne' fun h0 ↦ ?_
  rw [densityHazardRate_of_survivalFun_eq_zero h0] at h
  exact lt_irrefl 0 h

/-- Under positive survival and `densityHazardRate ν g` on `(0, ∞)` and right-hand CDF
derivatives `f, g`, `RelHazardRateLe μ ν f g` implies `AgingFasterLe μ ν`. -/
theorem agingFasterLe_of_relHazardRateLe {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hrel : RelHazardRateLe μ ν f g)
    (hSμ : ∀ t > 0, 0 < survivalFun μ t)
    (hrν : ∀ t > 0, 0 < densityHazardRate ν g t)
    (hderiv_μ : ∀ t > 0, HasDerivWithinAt (cdf μ) (f t) (Set.Ici t) t)
    (hderiv_ν : ∀ t > 0, HasDerivWithinAt (cdf ν) (g t) (Set.Ici t) t) :
    AgingFasterLe μ ν := by
  rw [agingFasterLe_iff]
  intro s hs t ht hst
  dsimp only
  have hSνs := survivalFun_pos_of_densityHazardRate_pos (hrν s hs)
  have hSνt := survivalFun_pos_of_densityHazardRate_pos (hrν t ht)
  rw [hazardRate_eq_densityHazardRate_of_hasDerivWithinAt (hderiv_μ s hs) (hSμ s hs),
    hazardRate_eq_densityHazardRate_of_hasDerivWithinAt (hderiv_ν s hs) hSνs,
    hazardRate_eq_densityHazardRate_of_hasDerivWithinAt (hderiv_μ t ht) (hSμ t ht),
    hazardRate_eq_densityHazardRate_of_hasDerivWithinAt (hderiv_ν t ht) hSνt]
  exact hrel ⟨hs.le, hSμ s hs, hrν s hs⟩ ⟨ht.le, hSμ t ht, hrν t ht⟩ hst

/-- Conversely, under right-continuity of `f, g` at `0` and right-hand CDF derivatives `f, g` on
`(0, ∞)`, `AgingFasterLe μ ν` implies `RelHazardRateLe μ ν f g`. -/
theorem relHazardRateLe_of_agingFasterLe {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (haging : AgingFasterLe μ ν)
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hg_cont : ContinuousWithinAt g (Set.Ici 0) 0)
    (hderiv_μ : ∀ t > 0, 0 < survivalFun μ t → HasDerivWithinAt (cdf μ) (f t) (Set.Ici t) t)
    (hderiv_ν : ∀ t > 0, 0 < survivalFun ν t → HasDerivWithinAt (cdf ν) (g t) (Set.Ici t) t) :
    RelHazardRateLe μ ν f g := by
  rw [relHazardRateLe_iff]
  intro s hs t ht hst
  dsimp only
  have hSνs := survivalFun_pos_of_densityHazardRate_pos hs.2.2
  have hSνt := survivalFun_pos_of_densityHazardRate_pos ht.2.2
  rcases hs.1.eq_or_lt with hs0 | hs_pos
  · rcases ht.1.eq_or_lt with ht0 | ht_pos
    · rw [← hs0, ← ht0]
    · rw [← hs0] at hs hSνs ⊢
      have hg_cont_r : ContinuousWithinAt (densityHazardRate ν g) (Set.Ici 0) 0 := by
        have hfn : densityHazardRate ν g = fun u ↦ g u / survivalFun ν u :=
          funext (densityHazardRate_def ν g)
        rw [hfn]
        exact hg_cont.div (rightContinuous_survivalFun ν 0) hSνs.ne'
      have hf_cont_r : ContinuousWithinAt (densityHazardRate μ f) (Set.Ici 0) 0 := by
        have hfn : densityHazardRate μ f = fun u ↦ f u / survivalFun μ u :=
          funext (densityHazardRate_def μ f)
        rw [hfn]
        exact hf_cont.div (rightContinuous_survivalFun μ 0) hs.2.1.ne'
      have hrat_tend : Tendsto (fun u ↦ densityHazardRate μ f u / densityHazardRate ν g u)
          (𝓝[>] 0) (𝓝 (densityHazardRate μ f 0 / densityHazardRate ν g 0)) :=
        (hf_cont_r.div hg_cont_r hs.2.2.ne').tendsto.mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hev_pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < densityHazardRate ν g u :=
        (hg_cont_r.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
          (Ioi_mem_nhds hs.2.2)
      have hev_le : ∀ᶠ u in 𝓝[>] (0 : ℝ),
          densityHazardRate μ f u / densityHazardRate ν g u ≤
            densityHazardRate μ f t / densityHazardRate ν g t := by
        filter_upwards [hev_pos, Ioo_mem_nhdsGT ht_pos] with u hu_r hu_Ioo
        have huSμ : 0 < survivalFun μ u := ht.2.1.trans_le (antitone_survivalFun μ hu_Ioo.2.le)
        have huSν : 0 < survivalFun ν u := survivalFun_pos_of_densityHazardRate_pos hu_r
        rw [← hazardRate_eq_densityHazardRate_of_hasDerivWithinAt
            (hderiv_μ u hu_Ioo.1 huSμ) huSμ,
          ← hazardRate_eq_densityHazardRate_of_hasDerivWithinAt
            (hderiv_ν u hu_Ioo.1 huSν) huSν,
          ← hazardRate_eq_densityHazardRate_of_hasDerivWithinAt
            (hderiv_μ t ht_pos ht.2.1) ht.2.1,
          ← hazardRate_eq_densityHazardRate_of_hasDerivWithinAt
            (hderiv_ν t ht_pos hSνt) hSνt]
        exact (agingFasterLe_iff.mp haging) hu_Ioo.1 ht_pos hu_Ioo.2.le
      exact le_of_tendsto hrat_tend hev_le
  · have ht_pos : 0 < t := hs_pos.trans_le hst
    rw [← hazardRate_eq_densityHazardRate_of_hasDerivWithinAt (hderiv_μ s hs_pos hs.2.1) hs.2.1,
      ← hazardRate_eq_densityHazardRate_of_hasDerivWithinAt (hderiv_ν s hs_pos hSνs) hSνs,
      ← hazardRate_eq_densityHazardRate_of_hasDerivWithinAt (hderiv_μ t ht_pos ht.2.1) ht.2.1,
      ← hazardRate_eq_densityHazardRate_of_hasDerivWithinAt (hderiv_ν t ht_pos hSνt) hSνt]
    exact (agingFasterLe_iff.mp haging) hs_pos ht_pos hst

/-- Inheritance of `IsIFR` under relative hazard-rate ordering: if `ν` is `IsIFR` and
`RelHazardRateLe μ ν f g`, with positive survival and hazard rates and continuous survival
functions and derivatives on `(0, ∞)`, then `μ` is `IsIFR`. -/
theorem isIFR_of_relHazardRateLe {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hν : IsIFR ν) (hrel : RelHazardRateLe μ ν f g)
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hg_pos : ∀ t > 0, 0 < survivalFun μ t → 0 < densityHazardRate ν g t)
    (hν_pos : ∀ t > 0, 0 < survivalFun μ t → 0 < survivalFun ν t)
    (hcont_μ : ContinuousOn (survivalFun μ) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun μ t})
    (hcont_ν : ContinuousOn (survivalFun ν) {t : ℝ | 0 ≤ t ∧ 0 < survivalFun ν t})
    (hderiv_μ : ∀ t, 0 < t → 0 < survivalFun μ t → HasDerivAt (cdf μ) (f t) t)
    (hderiv_ν : ∀ t, 0 < t → 0 < survivalFun ν t → HasDerivAt (cdf ν) (g t) t) :
    IsIFR μ := by
  have hν_mono : MonotoneOn (densityHazardRate ν g) {t : ℝ | 0 < t ∧ 0 < survivalFun ν t} :=
    (isIFR_iff_monotoneOn_densityHazardRate hcont_ν hderiv_ν).mp hν
  rw [isIFR_iff_monotoneOn_densityHazardRate hcont_μ hderiv_μ]
  intro s hs t ht hst
  have hg_s := hg_pos s hs.1 hs.2
  have hg_t := hg_pos t ht.1 ht.2
  have hq := hrel ⟨hs.1.le, hs.2, hg_s⟩ ⟨ht.1.le, ht.2, hg_t⟩ hst
  have hr := hν_mono ⟨hs.1, hν_pos s hs.1 hs.2⟩ ⟨ht.1, hν_pos t ht.1 ht.2⟩ hst
  have hprod : (densityHazardRate μ f s / densityHazardRate ν g s) * densityHazardRate ν g s ≤
      (densityHazardRate μ f t / densityHazardRate ν g t) * densityHazardRate ν g t :=
    mul_le_mul hq hr hg_s.le
      (div_nonneg (densityHazardRate_nonneg (hf_nn t ht.1.le)) hg_t.le)
  rwa [div_mul_cancel₀ _ hg_s.ne', div_mul_cancel₀ _ hg_t.ne'] at hprod

/-- Relative reversed hazard rate order (`μ ≤_b ν`): the reversed hazard-rate ratio
$\tau_\mu(t) / \tau_\nu(t)$ is antitone nonincreasing on
$\{t > 0 : F_\mu(t) > 0 \land \tau_\nu(t) > 0\}$. -/
def RelReversedHazardRateLe (μ ν : Measure ℝ) (f g : ℝ → ℝ) : Prop :=
  AntitoneOn (fun t ↦ reversedHazardRate μ f t / reversedHazardRate ν g t)
    {t : ℝ | 0 < t ∧ 0 < cdf μ t ∧ 0 < reversedHazardRate ν g t}

/-- Definitional expansion of `RelReversedHazardRateLe`. -/
theorem relReversedHazardRateLe_def {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    RelReversedHazardRateLe μ ν f g ↔
      AntitoneOn (fun t ↦ reversedHazardRate μ f t / reversedHazardRate ν g t)
        {t : ℝ | 0 < t ∧ 0 < cdf μ t ∧ 0 < reversedHazardRate ν g t} :=
  Iff.rfl

/-- Characterization of `RelReversedHazardRateLe μ ν f g`. -/
@[simp, grind =]
theorem relReversedHazardRateLe_iff {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    RelReversedHazardRateLe μ ν f g ↔
      AntitoneOn (fun t ↦ reversedHazardRate μ f t / reversedHazardRate ν g t)
        {t : ℝ | 0 < t ∧ 0 < cdf μ t ∧ 0 < reversedHazardRate ν g t} :=
  Iff.rfl

/-- Characterization of `RelReversedHazardRateLe μ ν f g` in terms of
`ProbabilityTheory.revHazardRate`. -/
theorem relReversedHazardRateLe_iff_revHazardRate {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    RelReversedHazardRateLe μ ν f g ↔
      AntitoneOn (fun t ↦ revHazardRate f μ t / revHazardRate g ν t)
        {t : ℝ | 0 < t ∧ 0 < cdf μ t ∧ 0 < revHazardRate g ν t} := by
  simp only [relReversedHazardRateLe_iff, revHazardRate_eq_reversedHazardRate]

/-- `RelReversedHazardRateLe` is reflexive. -/
theorem relReversedHazardRateLe_refl (μ : Measure ℝ) (f : ℝ → ℝ) :
    RelReversedHazardRateLe μ μ f f := by
  intro s hs t ht _
  dsimp only
  rw [div_self hs.2.2.ne', div_self ht.2.2.ne']

/-- `RelReversedHazardRateLe` is transitive under intermediate positivity of
`reversedHazardRate ν g` and `cdf ν`. -/
theorem relReversedHazardRateLe_trans {μ ν ρ : Measure ℝ} {f g k : ℝ → ℝ}
    (h₁ : RelReversedHazardRateLe μ ν f g) (h₂ : RelReversedHazardRateLe ν ρ g k)
    (hν_F : ∀ t > 0, 0 < cdf μ t → 0 < cdf ν t)
    (hν_r : ∀ t > 0, 0 < cdf μ t → 0 < reversedHazardRate ρ k t → 0 < reversedHazardRate ν g t)
    (hf_nn : ∀ t > 0, 0 ≤ f t) :
    RelReversedHazardRateLe μ ρ f k := by
  intro s hs t ht hst
  have hsν : s ∈ {u : ℝ | 0 < u ∧ 0 < cdf μ u ∧ 0 < reversedHazardRate ν g u} :=
    ⟨hs.1, hs.2.1, hν_r s hs.1 hs.2.1 hs.2.2⟩
  have htν : t ∈ {u : ℝ | 0 < u ∧ 0 < cdf μ u ∧ 0 < reversedHazardRate ν g u} :=
    ⟨ht.1, ht.2.1, hν_r t ht.1 ht.2.1 ht.2.2⟩
  have hsρ : s ∈ {u : ℝ | 0 < u ∧ 0 < cdf ν u ∧ 0 < reversedHazardRate ρ k u} :=
    ⟨hs.1, hν_F s hs.1 hs.2.1, hs.2.2⟩
  have htρ : t ∈ {u : ℝ | 0 < u ∧ 0 < cdf ν u ∧ 0 < reversedHazardRate ρ k u} :=
    ⟨ht.1, hν_F t ht.1 ht.2.1, ht.2.2⟩
  have h1 := h₁ hsν htν hst
  have h2 := h₂ hsρ htρ hst
  have hmul : (reversedHazardRate μ f t / reversedHazardRate ν g t) *
        (reversedHazardRate ν g t / reversedHazardRate ρ k t) ≤
      (reversedHazardRate μ f s / reversedHazardRate ν g s) *
        (reversedHazardRate ν g s / reversedHazardRate ρ k s) :=
    mul_le_mul h1 h2 (div_nonneg htν.2.2.le ht.2.2.le)
      (div_nonneg (reversedHazardRate_nonneg (hf_nn s hs.1)) hsν.2.2.le)
  rwa [div_mul_div_cancel₀ htν.2.2.ne', div_mul_div_cancel₀ hsν.2.2.ne'] at hmul

/-- Inheritance of `IsDRHR` under relative reversed hazard-rate ordering: if `ν` is `IsDRHR`,
`RelReversedHazardRateLe μ ν f g`, `cdf μ 0 = 0`, `f ≥ 0` on `(0, ∞)`, `cdf ν` and
`reversedHazardRate ν g` are positive where `0 < cdf μ t` on `(0, ∞)`, `cdf μ` is continuous on
`(0, ∞)`, and `cdf μ, cdf ν` have derivatives `f, g` on their positive-CDF sets in `(0, ∞)`,
then `μ` is `IsDRHR`. -/
theorem isDRHR_of_relReversedHazardRateLe {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hν : IsDRHR ν) (hrel : RelReversedHazardRateLe μ ν f g)
    (hμ0 : cdf μ 0 = 0)
    (hf_nn : ∀ t > 0, 0 ≤ f t)
    (hg_pos : ∀ t > 0, 0 < cdf μ t → 0 < reversedHazardRate ν g t)
    (hν_pos : ∀ t > 0, 0 < cdf μ t → 0 < cdf ν t)
    (hcont_μ : ContinuousOn (cdf μ) (Set.Ioi 0))
    (hderiv_μ : ∀ t, 0 < t → 0 < cdf μ t → HasDerivAt (cdf μ) (f t) t)
    (hderiv_ν : ∀ t, 0 < t → 0 < cdf ν t → HasDerivAt (cdf ν) (g t) t) :
    IsDRHR μ := by
  have hν_all : ConcaveOn ℝ {t : ℝ | 0 < cdf ν t} (fun t ↦ Real.log (cdf ν t)) :=
    isDRHR_iff_concaveOn_log_cdf.mp hν
  have hν_conc :
      ConcaveOn ℝ {t : ℝ | 0 < t ∧ 0 < cdf ν t} (fun t ↦ Real.log (cdf ν t)) :=
    ⟨convex_posPosCdfDomain ν, fun _ hx _ hy _ _ ha hb hab ↦ hν_all.2 hx.2 hy.2 ha hb hab⟩
  have hderiv_log : ∀ t ∈ {t : ℝ | 0 < t ∧ 0 < cdf ν t},
      HasDerivAt (fun s ↦ Real.log (cdf ν s)) (reversedHazardRate ν g t) t := fun t ht ↦ by
    rw [reversedHazardRate_def]
    exact (hderiv_ν t ht.1 ht.2).log ht.2.ne'
  have hν_anti_deriv := hν_conc.antitoneOn_deriv fun t ht ↦ (hderiv_log t ht).differentiableAt
  have hν_anti : AntitoneOn (reversedHazardRate ν g) {t : ℝ | 0 < t ∧ 0 < cdf ν t} := by
    intro x hx y hy hxy
    rw [← (hderiv_log x hx).deriv, ← (hderiv_log y hy).deriv]
    exact hν_anti_deriv hx hy hxy
  rw [isDRHR_iff_antitoneOn_reversedHazardRate hμ0 hcont_μ hderiv_μ]
  intro s hs t ht hst
  have hg_s := hg_pos s hs.1 hs.2
  have hg_t := hg_pos t ht.1 ht.2
  have hq := hrel ⟨hs.1, hs.2, hg_s⟩ ⟨ht.1, ht.2, hg_t⟩ hst
  have hr := hν_anti ⟨hs.1, hν_pos s hs.1 hs.2⟩ ⟨ht.1, hν_pos t ht.1 ht.2⟩ hst
  have hprod : (reversedHazardRate μ f t / reversedHazardRate ν g t) * reversedHazardRate ν g t ≤
      (reversedHazardRate μ f s / reversedHazardRate ν g s) * reversedHazardRate ν g s :=
    mul_le_mul hq hr hg_t.le (div_nonneg (reversedHazardRate_nonneg (hf_nn s hs.1)) hg_s.le)
  rwa [div_mul_cancel₀ _ hg_t.ne', div_mul_cancel₀ _ hg_s.ne'] at hprod

end RelativeAgingOrders

/-! ### Khaledi et al. (2009) and Hazra--Misra (2021) cumulative ratio bridges -/

section CumulativeRatioBridges

private theorem intervalIntegrable_densityHazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a b : ℝ} (hS : ∀ t ∈ Set.uIcc a b, 0 < survivalFun μ t) :
    IntervalIntegrable (densityHazardRate μ f) volume a b := by
  have hfn : densityHazardRate μ f = fun t ↦ f t / (1 - cdf μ t) := by
    funext t; rw [densityHazardRate_def, survivalFun_def]
  rw [hfn]
  exact TauCeti.Probability.intervalIntegrable_div_one_sub_cdf_of_eq_withDensity hμ hfm hnn a b
    (fun t ht ↦ survivalFun_pos_iff_cdf_lt_one.mp (hS t ht))

private theorem integrableOn_densityHazardRate_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ t ∈ Set.Icc a b, 0 < survivalFun μ t) :
    IntegrableOn (densityHazardRate μ f) (Set.Ioc a b) :=
  (intervalIntegrable_densityHazardRate hμ hfm hnn
    (fun t ht ↦ hS t (Set.uIcc_of_le hab ▸ ht))).1

/-- **Khaledi et al. (2009) Lemma 2.1 (cross-multiplied cumulative hazard form):**
For probability measures `μ, ν` on `[0, ∞)` with nonnegative densities `f, g`, if
`RelHazardRateLe μ ν f g` and `0 < s ≤ t` with positive survival at `t` and positive
`densityHazardRate ν g` on `(0, t]`, then
`cumHazardFun ν t * cumHazardFun μ s ≤ cumHazardFun ν s * cumHazardFun μ t`.
Proved by Fubini/Tonelli on `(0, s] × (s, t]`. -/
theorem cumHazardFun_mul_le_of_relHazardRateLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hrel : RelHazardRateLe μ ν f g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hSμt : 0 < survivalFun μ t) (hSνt : 0 < survivalFun ν t)
    (hrν : ∀ u ∈ Set.Ioc 0 t, 0 < densityHazardRate ν g u) :
    cumHazardFun ν t * cumHazardFun μ s ≤ cumHazardFun ν s * cumHazardFun μ t := by
  have hSμ : ∀ u ∈ Set.Icc 0 t, 0 < survivalFun μ u := fun _ hu ↦
    hSμt.trans_le (antitone_survivalFun μ hu.2)
  have hSν : ∀ u ∈ Set.Icc 0 t, 0 < survivalFun ν u := fun _ hu ↦
    hSνt.trans_le (antitone_survivalFun ν hu.2)
  have hμs_eq := integral_densityHazardRate_eq_cumHazardFun hμ hfm hnn_f hμ0 (hSμ s ⟨hs.le, hst⟩)
  have hμt_eq := integral_densityHazardRate_eq_cumHazardFun hμ hfm hnn_f hμ0 hSμt
  have hνs_eq := integral_densityHazardRate_eq_cumHazardFun hν hgm hnn_g hν0 (hSν s ⟨hs.le, hst⟩)
  have hνt_eq := integral_densityHazardRate_eq_cumHazardFun hν hgm hnn_g hν0 hSνt
  have hi_rμ_0s : IntegrableOn (densityHazardRate μ f) (Set.Ioc 0 s) :=
    integrableOn_densityHazardRate_Ioc hμ hfm hnn_f hs.le
      fun u hu ↦ hSμ u ⟨hu.1, hu.2.trans hst⟩
  have hi_rμ_st : IntegrableOn (densityHazardRate μ f) (Set.Ioc s t) :=
    integrableOn_densityHazardRate_Ioc hμ hfm hnn_f hst
      fun u hu ↦ hSμ u ⟨hs.le.trans hu.1, hu.2⟩
  have hi_rν_0s : IntegrableOn (densityHazardRate ν g) (Set.Ioc 0 s) :=
    integrableOn_densityHazardRate_Ioc hν hgm hnn_g hs.le
      fun u hu ↦ hSν u ⟨hu.1, hu.2.trans hst⟩
  have hi_rν_st : IntegrableOn (densityHazardRate ν g) (Set.Ioc s t) :=
    integrableOn_densityHazardRate_Ioc hν hgm hnn_g hst
      fun u hu ↦ hSν u ⟨hs.le.trans hu.1, hu.2⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) s) (Set.Ioc s t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
  have hμ_split : cumHazardFun μ t =
      (∫ u in Set.Ioc 0 s, densityHazardRate μ f u) +
        ∫ u in Set.Ioc s t, densityHazardRate μ f u := by
    rw [← hμt_eq, intervalIntegral.integral_of_le (hs.le.trans hst),
      ← Set.Ioc_union_Ioc_eq_Ioc hs.le hst,
      setIntegral_union hdisj measurableSet_Ioc hi_rμ_0s hi_rμ_st]
  have hν_split : cumHazardFun ν t =
      (∫ u in Set.Ioc 0 s, densityHazardRate ν g u) +
        ∫ u in Set.Ioc s t, densityHazardRate ν g u := by
    rw [← hνt_eq, intervalIntegral.integral_of_le (hs.le.trans hst),
      ← Set.Ioc_union_Ioc_eq_Ioc hs.le hst,
      setIntegral_union hdisj measurableSet_Ioc hi_rν_0s hi_rν_st]
  set Iμ1 := ∫ u in Set.Ioc 0 s, densityHazardRate μ f u
  set Iμ2 := ∫ u in Set.Ioc s t, densityHazardRate μ f u
  set Iν1 := ∫ u in Set.Ioc 0 s, densityHazardRate ν g u
  set Iν2 := ∫ u in Set.Ioc s t, densityHazardRate ν g u
  have hcross : Iν2 * Iμ1 ≤ Iν1 * Iμ2 := by
    have hprod_lhs : Iν2 * Iμ1 = ∫ p in Set.Ioc 0 s ×ˢ Set.Ioc s t,
        densityHazardRate μ f p.1 * densityHazardRate ν g p.2 ∂(volume.prod volume) := by
      rw [setIntegral_prod_mul (densityHazardRate μ f) (densityHazardRate ν g)
        (Set.Ioc 0 s) (Set.Ioc s t), mul_comm]
    have hprod_rhs : Iν1 * Iμ2 = ∫ p in Set.Ioc 0 s ×ˢ Set.Ioc s t,
        densityHazardRate ν g p.1 * densityHazardRate μ f p.2 ∂(volume.prod volume) :=
      (setIntegral_prod_mul (densityHazardRate ν g) (densityHazardRate μ f)
        (Set.Ioc 0 s) (Set.Ioc s t)).symm
    rw [hprod_lhs, hprod_rhs]
    have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ densityHazardRate μ f p.1 * densityHazardRate ν g p.2)
        (Set.Ioc 0 s ×ˢ Set.Ioc s t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]; exact hi_rμ_0s.mul_prod hi_rν_st
    have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦ densityHazardRate ν g p.1 * densityHazardRate μ f p.2)
        (Set.Ioc 0 s ×ˢ Set.Ioc s t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]; exact hi_rν_0s.mul_prod hi_rμ_st
    refine setIntegral_mono_on hi1 hi2 (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
    have hp1 : p.1 ∈ Set.Ioc 0 t := ⟨hp.1.1, hp.1.2.trans hst⟩
    have hp2 : p.2 ∈ Set.Ioc 0 t := ⟨hs.trans hp.2.1, hp.2.2⟩
    have hq := hrel ⟨hp1.1.le, hSμ p.1 ⟨hp1.1.le, hp1.2⟩, hrν p.1 hp1⟩
      ⟨hp2.1.le, hSμ p.2 ⟨hp2.1.le, hp2.2⟩, hrν p.2 hp2⟩ (hp.1.2.trans hp.2.1.le)
    rw [div_le_div_iff₀ (hrν p.1 hp1) (hrν p.2 hp2)] at hq
    simpa only [mul_comm (densityHazardRate ν g p.1)] using hq
  rw [hν_split, hμ_split, ← hμs_eq, ← hνs_eq, intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_of_le hs.le]
  linarith

/-- **Khaledi et al. (2009) Lemma 2.1 (quotient antitonicity form):**
Under the hypotheses of `cumHazardFun_mul_le_of_relHazardRateLe`, if `0 < cumHazardFun μ s`, then
`cumHazardFun ν t / cumHazardFun μ t ≤ cumHazardFun ν s / cumHazardFun μ s`. -/
theorem antitoneOn_cumHazardFun_div_of_relHazardRateLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f) (hμ0 : μ (Set.Iio 0) = 0)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g) (hν0 : ν (Set.Iio 0) = 0)
    (hrel : RelHazardRateLe μ ν f g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hSμt : 0 < survivalFun μ t) (hSνt : 0 < survivalFun ν t)
    (hrν : ∀ u ∈ Set.Ioc 0 t, 0 < densityHazardRate ν g u)
    (hΛs : 0 < cumHazardFun μ s) :
    cumHazardFun ν t / cumHazardFun μ t ≤ cumHazardFun ν s / cumHazardFun μ s := by
  have hSμs : 0 < survivalFun μ s := hSμt.trans_le (antitone_survivalFun μ hst)
  have hΛt : 0 < cumHazardFun μ t :=
    hΛs.trans_le (monotoneOn_cumHazardFun μ hSμs hSμt hst)
  rw [div_le_div_iff₀ hΛt hΛs]
  exact cumHazardFun_mul_le_of_relHazardRateLe hμ hfm hnn_f hμ0 hν hgm hnn_g hν0 hrel hs hst
    hSμt hSνt hrν

/-- **Hazra--Misra (2021) Lemma (cross-multiplied `-log F` form):**
For probability measures `μ, ν` with nonnegative densities `f, g`, if
`RelReversedHazardRateLe μ ν f g` and `0 < s ≤ t` with positive CDFs and positive
`reversedHazardRate ν g` on `(s, ∞)` (and `0 < cdf μ s`, `0 < cdf ν s`), then
`(-Real.log (cdf ν s)) * (-Real.log (cdf μ t)) ≤ (-Real.log (cdf ν t)) * (-Real.log (cdf μ s))`.
Proved by Fubini/Tonelli on `(s, t] × (t, ∞)`. -/
theorem neg_log_cdf_mul_le_of_relReversedHazardRateLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g)
    (hrel : RelReversedHazardRateLe μ ν f g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hFs : 0 < cdf μ s ∧ 0 < cdf ν s)
    (hpos : ∀ u ∈ Set.Ioi s, 0 < cdf μ u ∧ 0 < cdf ν u ∧ 0 < reversedHazardRate ν g u) :
    (-Real.log (cdf ν s)) * (-Real.log (cdf μ t)) ≤
      (-Real.log (cdf ν t)) * (-Real.log (cdf μ s)) := by
  have hFμt : 0 < cdf μ t := hFs.1.trans_le (monotone_cdf μ hst)
  have hFνt : 0 < cdf ν t := hFs.2.trans_le (monotone_cdf ν hst)
  have hμs_eq := integral_reversedHazardRate_Ioi hμ hfm hnn_f hFs.1
  have hμt_eq := integral_reversedHazardRate_Ioi hμ hfm hnn_f hFμt
  have hνs_eq := integral_reversedHazardRate_Ioi hν hgm hnn_g hFs.2
  have hνt_eq := integral_reversedHazardRate_Ioi hν hgm hnn_g hFνt
  have hi_τμ_s := integrableOn_reversedHazardRate_Ioi hμ hfm hnn_f hFs.1
  have hi_τμ_t := integrableOn_reversedHazardRate_Ioi hμ hfm hnn_f hFμt
  have hi_τμ_st : IntegrableOn (reversedHazardRate μ f) (Set.Ioc s t) :=
    hi_τμ_s.mono_set Set.Ioc_subset_Ioi_self
  have hi_τν_s := integrableOn_reversedHazardRate_Ioi hν hgm hnn_g hFs.2
  have hi_τν_t := integrableOn_reversedHazardRate_Ioi hν hgm hnn_g hFνt
  have hi_τν_st : IntegrableOn (reversedHazardRate ν g) (Set.Ioc s t) :=
    hi_τν_s.mono_set Set.Ioc_subset_Ioi_self
  have hμ_split : -Real.log (cdf μ s) =
      (∫ u in Set.Ioc s t, reversedHazardRate μ f u) +
        ∫ u in Set.Ioi t, reversedHazardRate μ f u := by
    rw [← hμs_eq, ← Set.Ioc_union_Ioi_eq_Ioi hst,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi_τμ_st hi_τμ_t]
  have hν_split : -Real.log (cdf ν s) =
      (∫ u in Set.Ioc s t, reversedHazardRate ν g u) +
        ∫ u in Set.Ioi t, reversedHazardRate ν g u := by
    rw [← hνs_eq, ← Set.Ioc_union_Ioi_eq_Ioi hst,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi_τν_st hi_τν_t]
  set Jμ1 := ∫ u in Set.Ioc s t, reversedHazardRate μ f u
  set Jμ2 := ∫ u in Set.Ioi t, reversedHazardRate μ f u
  set Jν1 := ∫ u in Set.Ioc s t, reversedHazardRate ν g u
  set Jν2 := ∫ u in Set.Ioi t, reversedHazardRate ν g u
  have hcross : Jν1 * Jμ2 ≤ Jν2 * Jμ1 := by
    have hprod_lhs : Jν1 * Jμ2 = ∫ p in Set.Ioc s t ×ˢ Set.Ioi t,
        reversedHazardRate ν g p.1 * reversedHazardRate μ f p.2 ∂(volume.prod volume) :=
      (setIntegral_prod_mul (reversedHazardRate ν g) (reversedHazardRate μ f)
        (Set.Ioc s t) (Set.Ioi t)).symm
    have hprod_rhs : Jν2 * Jμ1 = ∫ p in Set.Ioc s t ×ˢ Set.Ioi t,
        reversedHazardRate μ f p.1 * reversedHazardRate ν g p.2 ∂(volume.prod volume) := by
      rw [setIntegral_prod_mul (reversedHazardRate μ f) (reversedHazardRate ν g)
        (Set.Ioc s t) (Set.Ioi t), mul_comm]
    rw [hprod_lhs, hprod_rhs]
    have hi1 :
        IntegrableOn (fun p : ℝ × ℝ ↦ reversedHazardRate ν g p.1 * reversedHazardRate μ f p.2)
          (Set.Ioc s t ×ˢ Set.Ioi t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]; exact hi_τν_st.mul_prod hi_τμ_t
    have hi2 :
        IntegrableOn (fun p : ℝ × ℝ ↦ reversedHazardRate μ f p.1 * reversedHazardRate ν g p.2)
          (Set.Ioc s t ×ˢ Set.Ioi t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]; exact hi_τμ_st.mul_prod hi_τν_t
    refine setIntegral_mono_on hi1 hi2 (measurableSet_Ioc.prod measurableSet_Ioi) fun p hp ↦ ?_
    have h1 := hpos p.1 hp.1.1
    have h2 := hpos p.2 (hst.trans_lt hp.2)
    have hq := hrel ⟨hs.trans hp.1.1, h1.1, h1.2.2⟩
      ⟨hs.trans (hst.trans_lt hp.2), h2.1, h2.2.2⟩ (hp.1.2.trans hp.2.le)
    rw [div_le_div_iff₀ h2.2.2 h1.2.2] at hq
    linarith
  rw [hν_split, hμ_split, ← hμt_eq, ← hνt_eq]
  linarith

/-- **Hazra--Misra (2021) Lemma (quotient monotonicity form):**
Under the hypotheses of `neg_log_cdf_mul_le_of_relReversedHazardRateLe`, if `cdf μ t < 1`, then
`(-Real.log (cdf ν s)) / (-Real.log (cdf μ s)) ≤ (-Real.log (cdf ν t)) / (-Real.log (cdf μ t))`.
-/
theorem monotoneOn_neg_log_cdf_div_of_relReversedHazardRateLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g)
    (hrel : RelReversedHazardRateLe μ ν f g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hFs : 0 < cdf μ s ∧ 0 < cdf ν s)
    (hpos : ∀ u ∈ Set.Ioi s, 0 < cdf μ u ∧ 0 < cdf ν u ∧ 0 < reversedHazardRate ν g u)
    (hμt1 : cdf μ t < 1) :
    (-Real.log (cdf ν s)) / (-Real.log (cdf μ s)) ≤
      (-Real.log (cdf ν t)) / (-Real.log (cdf μ t)) := by
  have hμs1 : cdf μ s < 1 := (monotone_cdf μ hst).trans_lt hμt1
  have hden_s : 0 < -Real.log (cdf μ s) := neg_pos.mpr (Real.log_neg hFs.1 hμs1)
  have hden_t : 0 < -Real.log (cdf μ t) :=
    neg_pos.mpr (Real.log_neg (hFs.1.trans_le (monotone_cdf μ hst)) hμt1)
  rw [div_le_div_iff₀ hden_s hden_t]
  exact neg_log_cdf_mul_le_of_relReversedHazardRateLe hμ hfm hnn_f hν hgm hnn_g hrel hs hst hFs hpos

/-- **Hazra--Misra (2021) Lemma (cross-multiplied `cumRevHazardFun` form):**
For probability measures `μ, ν` with nonnegative densities `f, g`, if
`RelReversedHazardRateLe μ ν f g` and `0 < s ≤ t` with positive CDFs and positive
`revHazardRate g ν` on `(s, ∞)` (and `0 < cdf μ s`, `0 < cdf ν s`), then
`cumRevHazardFun ν s * cumRevHazardFun μ t ≤ cumRevHazardFun ν t * cumRevHazardFun μ s`. -/
theorem cumRevHazardFun_mul_le_of_relReversedHazardRateLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g)
    (hrel : RelReversedHazardRateLe μ ν f g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hFs : 0 < cdf μ s ∧ 0 < cdf ν s)
    (hpos : ∀ u ∈ Set.Ioi s, 0 < cdf μ u ∧ 0 < cdf ν u ∧ 0 < revHazardRate g ν u) :
    cumRevHazardFun ν s * cumRevHazardFun μ t ≤
      cumRevHazardFun ν t * cumRevHazardFun μ s := by
  simp only [cumRevHazardFun_def]
  exact neg_log_cdf_mul_le_of_relReversedHazardRateLe hμ hfm hnn_f hν hgm hnn_g hrel hs hst hFs
    (by simpa only [revHazardRate_eq_reversedHazardRate] using hpos)

/-- **Hazra--Misra (2021) Lemma (quotient monotonicity form for `cumRevHazardFun`):**
Under the hypotheses of `cumRevHazardFun_mul_le_of_relReversedHazardRateLe`, if `cdf μ t < 1`,
then `cumRevHazardFun ν s / cumRevHazardFun μ s ≤ cumRevHazardFun ν t / cumRevHazardFun μ t`. -/
theorem monotoneOn_cumRevHazardFun_div_of_relReversedHazardRateLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn_f : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hnn_g : 0 ≤ᵐ[volume] g)
    (hrel : RelReversedHazardRateLe μ ν f g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hFs : 0 < cdf μ s ∧ 0 < cdf ν s)
    (hpos : ∀ u ∈ Set.Ioi s, 0 < cdf μ u ∧ 0 < cdf ν u ∧ 0 < revHazardRate g ν u)
    (hμt1 : cdf μ t < 1) :
    cumRevHazardFun ν s / cumRevHazardFun μ s ≤
      cumRevHazardFun ν t / cumRevHazardFun μ t := by
  simp only [cumRevHazardFun_def]
  exact monotoneOn_neg_log_cdf_div_of_relReversedHazardRateLe hμ hfm hnn_f hν hgm hnn_g hrel hs
    hst hFs (by simpa only [revHazardRate_eq_reversedHazardRate] using hpos) hμt1

end CumulativeRatioBridges

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness for `RelHazardRateLe`: any two positive-rate exponential laws satisfy
`RelHazardRateLe (expMeasure r₁) (expMeasure r₂) (exponentialPDFReal r₁) (exponentialPDFReal r₂)`.
-/
theorem relHazardRateLe_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    RelHazardRateLe (expMeasure r₁) (expMeasure r₂)
      (exponentialPDFReal r₁) (exponentialPDFReal r₂) := by
  intro s hs t ht _
  dsimp only
  rw [densityHazardRate_expMeasure hr₁ hs.1, densityHazardRate_expMeasure hr₂ hs.1,
    densityHazardRate_expMeasure hr₁ ht.1, densityHazardRate_expMeasure hr₂ ht.1]

/-- Strict positive witness for `RelHazardRateLe`: `weibullMeasure 2 1` ages faster than
`expMeasure 1`. -/
theorem relHazardRateLe_weibull_two_exp_one :
    RelHazardRateLe (TauCeti.Probability.weibullMeasure 2 1) (expMeasure 1)
      (TauCeti.Probability.weibullPDFReal 2 1) (exponentialPDFReal 1) := by
  intro s hs t ht hst
  dsimp only
  rw [densityHazardRate_expMeasure one_pos hs.1, densityHazardRate_expMeasure one_pos ht.1,
    div_one, div_one]
  rcases hs.1.eq_or_lt with hs0 | hs_pos
  · rw [← hs0, densityHazardRate_def, TauCeti.Probability.weibullPDFReal_of_nonpos le_rfl,
      zero_div]
    exact densityHazardRate_nonneg (TauCeti.Probability.weibullPDFReal_nonneg 2 1 t)
  · have ht_pos : 0 < t := hs_pos.trans_le hst
    rw [densityHazardRate_def, densityHazardRate_def, survivalFun_def, survivalFun_def,
      TauCeti.Probability.weibullPDFReal_div_one_sub_cdf two_pos one_pos hs_pos,
      TauCeti.Probability.weibullPDFReal_div_one_sub_cdf two_pos one_pos ht_pos]
    norm_num; linarith

/-- Negative witness for `RelHazardRateLe`: `expMeasure 1` does not dominate
`weibullMeasure 2 1` in the relative hazard rate order. -/
theorem not_relHazardRateLe_exp_one_weibull_two :
    ¬ RelHazardRateLe (expMeasure 1) (TauCeti.Probability.weibullMeasure 2 1)
      (exponentialPDFReal 1) (TauCeti.Probability.weibullPDFReal 2 1) := fun h ↦ by
  have hm : ∀ {t : ℝ}, 0 < t →
      t ∈ {u : ℝ | 0 ≤ u ∧ 0 < survivalFun (expMeasure 1) u ∧
        0 < densityHazardRate (TauCeti.Probability.weibullMeasure 2 1)
          (TauCeti.Probability.weibullPDFReal 2 1) u} := fun {t} ht ↦
    ⟨ht.le, survivalFun_expMeasure_pos one_pos t, by
      rw [densityHazardRate_def, survivalFun_def,
        TauCeti.Probability.weibullPDFReal_div_one_sub_cdf two_pos one_pos ht]
      positivity⟩
  have hle := h (hm one_pos) (hm two_pos) one_le_two
  dsimp only at hle
  rw [densityHazardRate_expMeasure one_pos zero_le_one,
    densityHazardRate_expMeasure one_pos zero_le_two,
    densityHazardRate_def, densityHazardRate_def, survivalFun_def, survivalFun_def,
    TauCeti.Probability.weibullPDFReal_div_one_sub_cdf two_pos one_pos one_pos,
    TauCeti.Probability.weibullPDFReal_div_one_sub_cdf two_pos one_pos two_pos] at hle
  norm_num at hle

private lemma reversedHazardRate_expMeasure {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    reversedHazardRate (expMeasure r) (exponentialPDFReal r) u =
      r * Real.exp (-r * u) / (1 - Real.exp (-r * u)) := by
  rw [reversedHazardRate_def, cdf_expMeasure_eq hr u, ite_eq_left hu.le]
  simp [exponentialPDFReal, gammaPDFReal, hu.le, neg_mul]

private lemma reversedHazardRate_exp_two_div_one {u : ℝ} (hu : 0 < u) :
    reversedHazardRate (expMeasure 2) (exponentialPDFReal 2) u /
      reversedHazardRate (expMeasure 1) (exponentialPDFReal 1) u =
      2 / (Real.exp u + 1) := by
  rw [reversedHazardRate_expMeasure two_pos hu, reversedHazardRate_expMeasure one_pos hu]
  have hsq : Real.exp (-2 * u) = Real.exp (-u) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h1 : 1 - Real.exp (-u) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  have h2 : (1 - Real.exp (-u)) * (1 + Real.exp (-u)) ≠ 0 := by
    have : 1 - Real.exp (-u) ^ 2 ≠ 0 := by
      rw [← hsq]; exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    rwa [show 1 - Real.exp (-u) ^ 2 = (1 - Real.exp (-u)) * (1 + Real.exp (-u)) by ring] at this
  have hinv : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  simp only [one_mul]
  rw [hsq, show 1 - Real.exp (-u) ^ 2 = (1 - Real.exp (-u)) * (1 + Real.exp (-u)) by ring]
  field_simp
  rw [mul_add, hinv, mul_one]

/-- Positive witness for `RelReversedHazardRateLe`: `expMeasure 2` is smaller than `expMeasure 1`
in the relative reversed hazard rate order. -/
theorem relReversedHazardRateLe_exp_two_one :
    RelReversedHazardRateLe (expMeasure 2) (expMeasure 1)
      (exponentialPDFReal 2) (exponentialPDFReal 1) := by
  intro s hs t ht hst
  dsimp only
  rw [reversedHazardRate_exp_two_div_one hs.1, reversedHazardRate_exp_two_div_one ht.1]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

/-- Negative witness for `RelReversedHazardRateLe`: `expMeasure 1` does not precede
`expMeasure 2` in the relative reversed hazard rate order. -/
theorem not_relReversedHazardRateLe_exp_one_two :
    ¬ RelReversedHazardRateLe (expMeasure 1) (expMeasure 2)
      (exponentialPDFReal 1) (exponentialPDFReal 2) := fun h ↦ by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos
  have hm : ∀ {u : ℝ}, 0 < u →
      u ∈ {t : ℝ | 0 < t ∧ 0 < cdf (expMeasure 1) t ∧
        0 < reversedHazardRate (expMeasure 2) (exponentialPDFReal 2) t} := fun {u} hu ↦
    ⟨hu,
      by rw [cdf_expMeasure_eq one_pos u, ite_eq_left hu.le]
         exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
      by rw [reversedHazardRate_expMeasure two_pos hu]
         exact div_pos (mul_pos two_pos (Real.exp_pos _))
           (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))⟩
  have hle := h (hm one_pos) (hm two_pos) one_le_two
  dsimp only at hle
  have hrat : ∀ u : ℝ, 0 < u →
      reversedHazardRate (expMeasure 1) (exponentialPDFReal 1) u /
        reversedHazardRate (expMeasure 2) (exponentialPDFReal 2) u =
        (Real.exp u + 1) / 2 := fun u hu ↦ by
    rw [← inv_div, reversedHazardRate_exp_two_div_one hu, inv_div]
  rw [hrat 1 one_pos, hrat 2 two_pos] at hle
  have hexp_lt : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr one_lt_two
  linarith

private lemma cdf_uniformMeasure_zero_eq_min {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    cdf (TauCeti.Probability.uniformMeasure 0 a) t = min t a / a := by
  rw [TauCeti.Probability.cdf_uniformMeasure ha, sub_zero, sub_zero, ite_eq_right (not_le.mpr ht)]
  split_ifs with h
  · rw [min_eq_right h, div_self ha.ne']
  · rw [min_eq_left (not_le.mp h).le]

/-- Positive witness for `RevHazardRateLe`: for `0 < a ≤ b`, `uniformMeasure 0 a` is
dominated by `uniformMeasure 0 b` in the reversed hazard rate order. -/
theorem revHazardRateLe_uniformMeasure {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    RevHazardRateLe (TauCeti.Probability.uniformMeasure 0 a)
      (TauCeti.Probability.uniformMeasure 0 b) := by
  have hb : 0 < b := ha.trans_le hab
  rw [revHazardRateLe_iff]
  intro s t hst
  rcases le_or_gt s 0 with hs0 | hs
  · rw [TauCeti.Probability.cdf_uniformMeasure ha (x := s), ite_eq_left hs0,
      TauCeti.Probability.cdf_uniformMeasure hb (x := s), ite_eq_left hs0, mul_zero, zero_mul]
  · rw [cdf_uniformMeasure_zero_eq_min ha (hs.trans_le hst),
      cdf_uniformMeasure_zero_eq_min hb hs, cdf_uniformMeasure_zero_eq_min ha hs,
      cdf_uniformMeasure_zero_eq_min hb (hs.trans_le hst), div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos ha hb) (mul_pos ha hb)]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos ha hb).le
    rcases le_total a s with has | hsa
    · rw [min_eq_right (has.trans hst), min_eq_right has]
      exact mul_le_mul_of_nonneg_left (min_le_min_right b hst) ha.le
    · rcases le_total a t with hat | hta
      · rw [min_eq_right hat, min_eq_left hsa, min_eq_left (hsa.trans hab)]
        rw [mul_comm a s]
        exact mul_le_mul_of_nonneg_left (le_min hat hab) hs.le
      · rw [min_eq_left hta, min_eq_left (hta.trans hab),
          min_eq_left hsa, min_eq_left (hsa.trans hab)]
        exact (mul_comm t s).le

/-- Negative witness for `RevHazardRateLe`: `uniformMeasure 0 2` is not dominated by
`uniformMeasure 0 1` in the reversed hazard rate order. -/
theorem not_revHazardRateLe_uniformMeasure_two_one :
    ¬ RevHazardRateLe (TauCeti.Probability.uniformMeasure 0 2)
      (TauCeti.Probability.uniformMeasure 0 1) := fun h ↦ by
  have hle := revHazardRateLe_iff.mp h (s := 1) (t := 2) one_le_two
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_two,
    TauCeti.Probability.cdf_uniformMeasure zero_lt_two,
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one] at hle
  norm_num at hle

/-- Positive witness for `IsDRHR`: every Lomax law `generalizedParetoMeasure s ξ` with `0 < s`
and `0 ≤ ξ` (Pareto Type II) is `IsDRHR`. -/
theorem isDRHR_lomax {s ξ : ℝ} (hs : 0 < s) (hξ : 0 ≤ ξ) :
    IsDRHR (TauCeti.Probability.generalizedParetoMeasure s ξ) := by
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · rw [TauCeti.Probability.generalizedParetoMeasure_zero]
    exact isDRHR_expMeasure (inv_pos.mpr hs)
  · let _ : IsProbabilityMeasure (TauCeti.Probability.generalizedParetoMeasure s ξ) :=
      TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure hs ξ
    rw [isDRHR_iff_antitoneOn_reversedHazardRate
      (by
        rw [TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs hξ_pos.ne'
          le_rfl (by norm_num)]
        norm_num)
      (TauCeti.Probability.continuous_cdf_generalizedParetoMeasure hs ξ).continuousOn
      (fun t ht _ ↦ TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
        (by rw [TauCeti.Probability.generalizedParetoMeasure_eq_withDensity,
          funext (TauCeti.Probability.generalizedParetoPDF_eq_ofReal s ξ)])
        (TauCeti.Probability.measurable_generalizedParetoPDFReal s ξ).aemeasurable
        (ae_of_all _ (TauCeti.Probability.generalizedParetoPDFReal_nonneg s ξ))
        (ContinuousAt.congr
          ((((continuousAt_const.add
            ((continuousAt_const.mul continuousAt_id).div_const s)).rpow_const
            (Or.inl (by positivity : 1 + ξ * t / s ≠ 0))).div_const s))
          (by
            filter_upwards [isOpen_Ioi.mem_nhds ht] with y (hy : 0 < y)
            have hyw : 0 < 1 + ξ * y / s := by positivity
            exact (TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hs
              hξ_pos.ne' hy hyw).symm)))]
    intro x hx y hy hxy
    have hxw : 0 < 1 + ξ * x / s := by have := hx.1; positivity
    have hyw : 0 < 1 + ξ * y / s := by have := hy.1; positivity
    have hcdf_x : cdf (TauCeti.Probability.generalizedParetoMeasure s ξ) x =
        1 - (1 + ξ * x / s) ^ (-1 / ξ) :=
      TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs hξ_pos.ne' hx.1.le hxw
    have hcdf_y : cdf (TauCeti.Probability.generalizedParetoMeasure s ξ) y =
        1 - (1 + ξ * y / s) ^ (-1 / ξ) :=
      TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs hξ_pos.ne' hy.1.le hyw
    have hfx : TauCeti.Probability.generalizedParetoPDFReal s ξ x =
        (1 + ξ * x / s) ^ (-ξ⁻¹ - 1) / s :=
      TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hs hξ_pos.ne' hx.1 hxw
    have hfy : TauCeti.Probability.generalizedParetoPDFReal s ξ y =
        (1 + ξ * y / s) ^ (-ξ⁻¹ - 1) / s :=
      TauCeti.Probability.generalizedParetoPDFReal_of_shape_ne_zero hs hξ_pos.ne' hy.1 hyw
    rw [reversedHazardRate_def, reversedHazardRate_def, hcdf_x, hcdf_y, hfx, hfy]
    have hneg_inv : -1 / ξ < 0 := div_neg_of_neg_of_pos (by norm_num) hξ_pos
    have hnum : (1 + ξ * y / s) ^ (-ξ⁻¹ - 1) / s ≤ (1 + ξ * x / s) ^ (-ξ⁻¹ - 1) / s :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hxw (by gcongr) (by linarith [inv_pos.mpr hξ_pos])) hs.le
    have hden_x_pos : 0 < 1 - (1 + ξ * x / s) ^ (-1 / ξ) := by
      have : (1 + ξ * x / s) ^ (-1 / ξ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith [div_pos (mul_pos hξ_pos hx.1) hs]) hneg_inv
      linarith
    have hden_le : 1 - (1 + ξ * x / s) ^ (-1 / ξ) ≤ 1 - (1 + ξ * y / s) ^ (-1 / ξ) := by
      have : (1 + ξ * y / s) ^ (-1 / ξ) ≤ (1 + ξ * x / s) ^ (-1 / ξ) :=
        Real.rpow_le_rpow_of_nonpos hxw (by gcongr) hneg_inv.le
      linarith
    exact div_le_div₀ (by positivity) hnum hden_x_pos hden_le

/-- Negative witness for `IsDRHR`: the symmetric two-point mixture
`2⁻¹ • Measure.dirac 1 + 2⁻¹ • Measure.dirac 2` is not `IsDRHR`. -/
theorem not_isDRHR_twoDirac :
    ¬ IsDRHR ((2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) := fun h ↦ by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hcdf : ∀ t : ℝ, cdf μ t =
      (if 1 ≤ t then (2⁻¹ : ℝ) else 0) + (if 2 ≤ t then (2⁻¹ : ℝ) else 0) := fun t ↦ by
    rw [cdf_eq_real, measureReal_def]
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_apply, Set.indicator_apply]
    by_cases h1 : 1 ≤ t <;> by_cases h2 : 2 ≤ t <;> simp [h1, h2]
  have hle := (@isDRHR_iff μ).mp h (s := 1) (t := 3 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num)
  rw [hcdf, hcdf, hcdf, hcdf] at hle
  norm_num at hle

/-- Positive witness for `RelReversedHazardRateLe`: for `0 < a ≤ b`, `uniformMeasure 0 a`
precedes `uniformMeasure 0 b` in the relative reversed hazard rate order (their reversed hazard
ratio is `1` on `(0, a]` and `0` on `(a, b]`). -/
theorem relReversedHazardRateLe_uniformMeasure {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    RelReversedHazardRateLe (TauCeti.Probability.uniformMeasure 0 a)
      (TauCeti.Probability.uniformMeasure 0 b)
      (TauCeti.Probability.uniformPDFReal 0 a) (TauCeti.Probability.uniformPDFReal 0 b) := by
  have hb : 0 < b := ha.trans_le hab
  have hτ : ∀ {c t : ℝ}, 0 < c → 0 < t → t ≤ c →
      reversedHazardRate (TauCeti.Probability.uniformMeasure 0 c)
        (TauCeti.Probability.uniformPDFReal 0 c) t = t⁻¹ := fun {c t} hc ht htc ↦ by
    rw [reversedHazardRate_def, TauCeti.Probability.uniformPDFReal_of_mem ⟨ht, htc⟩,
      TauCeti.Probability.cdf_uniformMeasure hc, sub_zero, sub_zero,
      ite_eq_right (not_le.mpr ht)]
    by_cases hct : c ≤ t
    · have : t = c := le_antisymm htc hct; subst this
      rw [ite_eq_left le_rfl, div_one]
    · rw [ite_eq_right hct]; field_simp
  have hval : ∀ {t : ℝ},
      t ∈ {u : ℝ | 0 < u ∧ 0 < cdf (TauCeti.Probability.uniformMeasure 0 a) u ∧
        0 < reversedHazardRate (TauCeti.Probability.uniformMeasure 0 b)
          (TauCeti.Probability.uniformPDFReal 0 b) u} →
      reversedHazardRate (TauCeti.Probability.uniformMeasure 0 a)
          (TauCeti.Probability.uniformPDFReal 0 a) t /
        reversedHazardRate (TauCeti.Probability.uniformMeasure 0 b)
          (TauCeti.Probability.uniformPDFReal 0 b) t =
        if t ≤ a then 1 else 0 := fun {t} ht ↦ by
    have htb : t ≤ b := by
      by_contra hbt
      have h0 : TauCeti.Probability.uniformPDFReal 0 b t = 0 :=
        TauCeti.Probability.uniformPDFReal_of_notMem fun h ↦ hbt h.2
      have := ht.2.2
      rw [reversedHazardRate_def, h0, zero_div] at this
      exact lt_irrefl 0 this
    rw [hτ hb ht.1 htb]
    by_cases hta : t ≤ a
    · rw [ite_eq_left hta, hτ ha ht.1 hta, div_self (inv_ne_zero ht.1.ne')]
    · rw [ite_eq_right hta, reversedHazardRate_def,
        TauCeti.Probability.uniformPDFReal_of_notMem fun h ↦ hta h.2, zero_div, zero_div]
  intro s hs t ht hst
  dsimp only
  rw [hval hs, hval ht]
  split_ifs <;> linarith

end Witnesses

end ProbabilityTheory
