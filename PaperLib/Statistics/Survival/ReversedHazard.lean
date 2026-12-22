module

public import PaperLib.Probability.Cdf.Distortion
public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.Orderings
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Dirac

/-!
# Reversed Hazard Rates, Mean Inactivity Time, and Proportional Reversed Hazards

Reversed-hazard reliability functionals (`cumRevHazardFun`, `revHazardFun`, `revHazardRate`,
`meanInactivityTime`), division-free reversed hazard aging classes (`IsDRHR`, `IsIRHR`), the
reversed hazard rate stochastic order (`RevHazardRateLe`), and the proportional reversed hazard
rate power family (`propRevHazardMeasure`) for real Borel measures on `ℝ`.

## Main declarations

- `ProbabilityTheory.cumRevHazardFun`, `ProbabilityTheory.revHazardFun`,
  `ProbabilityTheory.revHazardRate`: cumulative reversed hazard $-\log F_\mu(t)$, Radon--Nikodym
  reversed hazard function, and density-ratio reversed hazard rate $f(t) / F_\mu(t)$, with
  almost-everywhere identification, differentiation, and CDF-ratio reconstruction.
- `ProbabilityTheory.meanInactivityTime`,
  `ProbabilityTheory.integral_sub_cond_Iic_eq_meanInactivityTime`: mean inactivity time (mean past
  life) $\bigl(\int_{(0, t]} F_\mu(u)\,\mathrm{d}u\bigr) / F_\mu(t)$, Tonelli conditional
  expectation bridge on `ProbabilityTheory.cond μ (Set.Iic t)`, and uniform/power-beta closed forms.
- `ProbabilityTheory.IsDRHR`, `ProbabilityTheory.IsIRHR`: division-free decreasing and increasing
  reversed hazard rate aging classes, with quotient, cumulative-reversed-hazard convexity, and
  reversed-hazard-rate antitonicity equivalences, Block--Savits--Singh global IRHR impossibility
  (`not_isIRHR`), and uniform, exponential, power-beta, and bimodal witnesses.
- `ProbabilityTheory.RevHazardRateLe`: division-free reversed hazard rate order
  $\mu \le_{\mathrm{rh}} \nu$, with unconditional transitivity, CDF-ratio and density-ratio
  characterizations, stochastic-order and likelihood-ratio bridges, and Nanda--Shaked
  strict-monotone pushforward invariance.
- `ProbabilityTheory.propRevHazardMeasure`: proportional reversed hazard rate (PRHR) power model
  with CDF $F_\mu(x)^\tau$, preservation of nonnegativity, right endpoints, atomlessness, and
  DRHR aging, explicit Lebesgue density $\tau F_\mu(x)^{\tau - 1} f(x)$, $\le_{\mathrm{rh}}$
  monotonicity in $\tau$, and i.i.d. sample-maximum order-statistic identification.

## References

* Suchandan Kayal, *Failure extropy, dynamic failure extropy and their weighted versions*,
  arXiv:2104.13705 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Cumulative reversed hazard and reversed hazard functions -/

section ReversedHazardDefs

/-- Cumulative reversed hazard function $\widetilde{\Lambda}_\mu(t) = -\log F_\mu(t)$ of a real
Borel measure $\mu$ (equal to `0` when $F_\mu(t) = 0$ by totalization of `Real.log`). -/
noncomputable def cumRevHazardFun (μ : Measure ℝ) (t : ℝ) : ℝ := -Real.log (cdf μ t)

/-- Definitional expansion of `cumRevHazardFun`. -/
theorem cumRevHazardFun_def (μ : Measure ℝ) (t : ℝ) :
    cumRevHazardFun μ t = -Real.log (cdf μ t) := by rfl

/-- Where the cumulative distribution function equals `1`, `cumRevHazardFun` vanishes. -/
theorem cumRevHazardFun_of_cdf_eq_one {μ : Measure ℝ} {t : ℝ} (ht : cdf μ t = 1) :
    cumRevHazardFun μ t = 0 := by simp [cumRevHazardFun_def, ht]

/-- Where the cumulative distribution function vanishes, `cumRevHazardFun` evaluates to `0` by
totalization of `Real.log`. -/
theorem cumRevHazardFun_of_cdf_eq_zero {μ : Measure ℝ} {t : ℝ} (ht : cdf μ t = 0) :
    cumRevHazardFun μ t = 0 := by simp [cumRevHazardFun_def, ht]

/-- The cumulative reversed hazard function is everywhere nonnegative on `ℝ`. -/
theorem cumRevHazardFun_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ cumRevHazardFun μ t :=
  neg_nonneg.mpr (Real.log_nonpos (cdf_nonneg μ t) (cdf_le_one μ t))

/-- The cumulative reversed hazard function is antitone on `{t : ℝ | 0 < cdf μ t}`. -/
theorem antitoneOn_cumRevHazardFun (μ : Measure ℝ) :
    AntitoneOn (cumRevHazardFun μ) {t : ℝ | 0 < cdf μ t} :=
  fun _ hs _ _ hst ↦ neg_le_neg (Real.log_le_log hs (monotone_cdf μ hst))

/-- Wherever `0 < cdf μ t`, the CDF is recovered as `cdf μ t = exp (-cumRevHazardFun μ t)`. -/
theorem cdf_eq_exp_neg_cumRevHazardFun {μ : Measure ℝ} {t : ℝ} (ht : 0 < cdf μ t) :
    cdf μ t = Real.exp (-cumRevHazardFun μ t) := by
  rw [cumRevHazardFun_def, neg_neg, Real.exp_log ht]

/-- Radon--Nikodym reversed hazard function `(μ.rnDeriv volume t).toReal / cdf μ t` of a real
Borel measure `μ` with respect to Lebesgue measure. -/
noncomputable def revHazardFun (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (μ.rnDeriv volume t).toReal / cdf μ t

/-- Definitional expansion of `revHazardFun`. -/
theorem revHazardFun_def (μ : Measure ℝ) (t : ℝ) :
    revHazardFun μ t = (μ.rnDeriv volume t).toReal / cdf μ t := by rfl

/-- The Radon--Nikodym reversed hazard function is everywhere nonnegative on `ℝ`. -/
theorem revHazardFun_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ revHazardFun μ t :=
  div_nonneg ENNReal.toReal_nonneg (cdf_nonneg μ t)

/-- Where `cdf μ t = 0`, `revHazardFun μ t` vanishes under totalized division. -/
theorem revHazardFun_of_cdf_eq_zero {μ : Measure ℝ} {t : ℝ} (ht : cdf μ t = 0) :
    revHazardFun μ t = 0 := by simp [revHazardFun_def, ht]

/-- Reversed hazard rate `f t / cdf μ t` associated with an explicit density `f : ℝ → ℝ`. -/
noncomputable def revHazardRate (f : ℝ → ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ := f t / cdf μ t

/-- Definitional expansion of `revHazardRate`. -/
theorem revHazardRate_def (f : ℝ → ℝ) (μ : Measure ℝ) (t : ℝ) :
    revHazardRate f μ t = f t / cdf μ t := by rfl

/-- Nonnegativity of `revHazardRate f μ t` whenever `0 ≤ f t`. -/
theorem revHazardRate_nonneg {f : ℝ → ℝ} (μ : Measure ℝ) {t : ℝ} (hf : 0 ≤ f t) :
    0 ≤ revHazardRate f μ t := div_nonneg hf (cdf_nonneg μ t)

/-- Where `cdf μ t = 0`, `revHazardRate f μ t` vanishes under totalized division. -/
theorem revHazardRate_of_cdf_eq_zero (f : ℝ → ℝ) {μ : Measure ℝ} {t : ℝ} (ht : cdf μ t = 0) :
    revHazardRate f μ t = 0 := by simp [revHazardRate_def, ht]

/-- Almost-everywhere identification of `revHazardFun μ` with `revHazardRate f μ` for any measure
presented as `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))` with `0 ≤ᵐ[volume] f`. -/
theorem revHazardFun_ae_eq_revHazardRate {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) :
    revHazardFun μ =ᵐ[volume] revHazardRate f μ := by
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) := by
    rw [hμ]; exact Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal
  filter_upwards [hrn, hnn] with x hx hfx
  rw [revHazardFun_def, revHazardRate_def, hx, ENNReal.toReal_ofReal hfx]

/-- Pointwise derivative of `cumRevHazardFun μ`: when `cdf μ` has derivative `f t` at `t` and
`0 < cdf μ t`, `cumRevHazardFun μ` has derivative `-revHazardRate f μ t` at `t`. -/
theorem hasDerivAt_cumRevHazardFun {μ : Measure ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hd : HasDerivAt (cdf μ) (f t) t) (ht : 0 < cdf μ t) :
    HasDerivAt (cumRevHazardFun μ) (-revHazardRate f μ t) t := by
  rw [show cumRevHazardFun μ = fun s ↦ -Real.log (cdf μ s) from funext (cumRevHazardFun_def μ),
    revHazardRate_def]
  exact (hd.log ht.ne').neg

/-- Interval integrability of `revHazardRate f μ` across any compact interval of positive CDF. -/
theorem intervalIntegrable_revHazardRate {μ : Measure ℝ} {f : ℝ → ℝ} {a x : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a x)
    (hF : ∀ t ∈ Set.uIcc a x, 0 < cdf μ t)
    (hf : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt (cdf μ) (f t) t) :
    IntervalIntegrable (revHazardRate f μ) volume a x :=
  hac.intervalIntegrable_div_of_ae_hasDerivAt (fun t ht ↦ (hF t ht).ne') hf

/-- Integral of `revHazardRate f μ` over `a..x` equals `cumRevHazardFun μ a - cumRevHazardFun μ x`
whenever `cdf μ` is absolutely continuous and strictly positive on `uIcc a x`. -/
theorem integral_revHazardRate_eq_cumRevHazardFun_sub {μ : Measure ℝ} {f : ℝ → ℝ} {a x : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a x)
    (hF : ∀ t ∈ Set.uIcc a x, 0 < cdf μ t)
    (hf : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt (cdf μ) (f t) t) :
    ∫ t in a..x, revHazardRate f μ t = cumRevHazardFun μ a - cumRevHazardFun μ x := by
  change ∫ t in a..x, f t / cdf μ t = _
  rw [hac.integral_div_eq_log_sub_log (fun t ht ↦ (hF t ht).ne') hf,
    cumRevHazardFun_def, cumRevHazardFun_def]
  ring

/-- Exponential CDF-ratio reconstruction
`cdf μ a / cdf μ x = exp (-∫ t in a..x, revHazardRate f μ t)` across an interval of positive CDF. -/
theorem cdf_div_cdf_eq_exp_neg_integral_revHazardRate {μ : Measure ℝ} {f : ℝ → ℝ} {a x : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a x)
    (hF : ∀ t ∈ Set.uIcc a x, 0 < cdf μ t)
    (hf : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt (cdf μ) (f t) t) :
    cdf μ a / cdf μ x = Real.exp (-∫ t in a..x, revHazardRate f μ t) := by
  rw [integral_revHazardRate_eq_cumRevHazardFun_sub hac hF hf, cumRevHazardFun_def,
    cumRevHazardFun_def, show -(-Real.log (cdf μ a) - -Real.log (cdf μ x)) =
      Real.log (cdf μ a) - Real.log (cdf μ x) by ring,
    Real.exp_sub, Real.exp_log (hF a left_mem_uIcc), Real.exp_log (hF x right_mem_uIcc)]

/-- Reversed-hazard CDF reconstruction
`cdf μ a = cdf μ x * exp (-∫ t in a..x, revHazardRate f μ t)` across an interval of positive CDF. -/
theorem cdf_eq_mul_exp_neg_integral_revHazardRate {μ : Measure ℝ} {f : ℝ → ℝ} {a x : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a x)
    (hF : ∀ t ∈ Set.uIcc a x, 0 < cdf μ t)
    (hf : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt (cdf μ) (f t) t) :
    cdf μ a = cdf μ x * Real.exp (-∫ t in a..x, revHazardRate f μ t) := by
  rw [← cdf_div_cdf_eq_exp_neg_integral_revHazardRate hac hF hf,
    mul_div_cancel₀ _ (hF x right_mem_uIcc).ne']

/-- Reversed-hazard CDF reconstruction for a probability law with density `f`: for `a ≤ b` and
`0 < cdf μ a`, `cdf μ a = cdf μ b * exp (-∫ t in a..b, revHazardRate f μ t)`. -/
theorem cdf_eq_mul_exp_neg_integral_revHazardRate_of_eq_withDensity {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {a b : ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (hab : a ≤ b) (ha : 0 < cdf μ a) :
    cdf μ a = cdf μ b * Real.exp (-∫ t in a..b, revHazardRate f μ t) :=
  cdf_eq_mul_exp_neg_integral_revHazardRate
    (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hnn a b)
    (fun _ ht ↦ ha.trans_le (monotone_cdf μ ((Set.uIcc_of_le hab ▸ ht).1)))
    ((TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn).mono fun _ ht _ ↦ ht)

end ReversedHazardDefs

/-! ### 2. Mean inactivity time (mean past life) -/

section MeanInactivityTime

/-- Mean inactivity time (mean past life)
$m_{I,\mu}(t) = \bigl(\int_{(0, t]} F_\mu(u)\,\mathrm{d}u\bigr) / F_\mu(t)$ of a real Borel
measure $\mu$ at threshold $t \in \mathbb{R}$. -/
noncomputable def meanInactivityTime (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ u in Set.Ioc 0 t, cdf μ u) / cdf μ t

/-- Definitional expansion of `meanInactivityTime`. -/
theorem meanInactivityTime_def (μ : Measure ℝ) (t : ℝ) :
    meanInactivityTime μ t = (∫ u in Set.Ioc 0 t, cdf μ u) / cdf μ t := by rfl

/-- At any nonpositive threshold `t ≤ 0`, `(0, t]` is empty and `meanInactivityTime` vanishes. -/
theorem meanInactivityTime_of_nonpos {μ : Measure ℝ} {t : ℝ} (ht : t ≤ 0) :
    meanInactivityTime μ t = 0 := by
  rw [meanInactivityTime_def, Set.Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty, zero_div]

/-- Mean inactivity time vanishes at `0`. -/
@[simp, grind =]
theorem meanInactivityTime_zero (μ : Measure ℝ) : meanInactivityTime μ 0 = 0 :=
  meanInactivityTime_of_nonpos le_rfl

/-- Where `cdf μ t = 0`, `meanInactivityTime μ t` evaluates to `0` by totalized division. -/
theorem meanInactivityTime_of_cdf_eq_zero {μ : Measure ℝ} {t : ℝ} (ht : cdf μ t = 0) :
    meanInactivityTime μ t = 0 := by simp [meanInactivityTime_def, ht]

/-- `cdf μ` is Lebesgue integrable on every bounded interval `(a, b]`. -/
theorem integrableOn_cdf_Ioc (μ : Measure ℝ) (a b : ℝ) :
    IntegrableOn (cdf μ) (Set.Ioc a b) :=
  (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
    (monotone_cdf μ).measurable.aestronglyMeasurable
    (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (cdf_nonneg μ u)]; exact cdf_le_one μ u)

/-- Mean inactivity time is everywhere nonnegative on `ℝ`. -/
theorem meanInactivityTime_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ meanInactivityTime μ t :=
  div_nonneg (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ cdf_nonneg μ u) (cdf_nonneg μ t)

/-- For every `0 ≤ t`, the mean inactivity time satisfies `meanInactivityTime μ t ≤ t`. -/
theorem meanInactivityTime_le_self {μ : Measure ℝ} {t : ℝ} (ht : 0 ≤ t) :
    meanInactivityTime μ t ≤ t := by
  rcases (cdf_nonneg μ t).eq_or_lt with ht0 | ht_pos
  · rw [meanInactivityTime_of_cdf_eq_zero ht0.symm]; exact ht
  · rw [meanInactivityTime_def, div_le_iff₀ ht_pos]
    refine (setIntegral_mono_on (integrableOn_cdf_Ioc μ 0 t)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun u hu ↦ monotone_cdf μ hu.2).trans_eq ?_
    simp [Real.volume_real_Ioc_of_le ht]

/-- Interval-integral representation of `meanInactivityTime` for `0 ≤ t`. -/
theorem meanInactivityTime_eq_intervalIntegral_div {μ : Measure ℝ} {t : ℝ} (ht : 0 ≤ t) :
    meanInactivityTime μ t = (∫ u in (0 : ℝ)..t, cdf μ u) / cdf μ t := by
  rw [meanInactivityTime_def, intervalIntegral.integral_of_le ht]

/-- Tonelli past-life identity on `[0, ∞)`: for a probability measure `μ` with `μ (Set.Iio 0) = 0`,
`∫ x in Set.Iic t, (t - x) ∂μ = ∫ u in Set.Ioc 0 t, cdf μ u`. -/
theorem setIntegral_sub_Iic_eq_setIntegral_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (t : ℝ) :
    ∫ x in Set.Iic t, (t - x) ∂μ = ∫ u in Set.Ioc 0 t, cdf μ u := by
  let g : ℝ → ℝ := (Set.Iic t).indicator fun x ↦ t - x
  have hg_meas : Measurable g := (measurable_const.sub measurable_id).indicator measurableSet_Iic
  have hg_nn : 0 ≤ᵐ[μ] g := ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ Set.Iic t
    · simp [g, hx, sub_nonneg.mpr (mem_Iic.mp hx)]
    · simp [g, hx]
  rw [← integral_indicator measurableSet_Iic,
    integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ cdf_nonneg μ u)
      (monotone_cdf μ).measurable.aestronglyMeasurable]
  congr 1
  have hae0 : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; convert h0 using 2; ext x; simp
  let K : ℝ → ℝ → ℝ≥0∞ := fun u x ↦ if x ≤ u then 1 else 0
  have hK : AEMeasurable (Function.uncurry fun x u ↦ K u x)
      (μ.prod (volume.restrict (Set.Ioc 0 t))) :=
    (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      measurable_const measurable_const).aemeasurable
  have hlhs : ∫⁻ x, ENNReal.ofReal (g x) ∂μ =
      ∫⁻ x, ∫⁻ u in Set.Ioc 0 t, K u x ∂volume ∂μ := by
    refine lintegral_congr_ae (hae0.mono fun x hx0 ↦ ?_)
    dsimp only [g]
    have hsec : (fun u : ℝ ↦ K u x) = (Set.Ici x).indicator (fun _ ↦ 1) := by
      ext u; by_cases hxu : x ≤ u <;> simp [K, hxu]
    rw [hsec, lintegral_indicator measurableSet_Ici, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ici]
    by_cases hxt : x ≤ t
    · rw [Set.indicator_of_mem (mem_Iic.mpr hxt)]
      rcases hx0.eq_or_lt with rfl | hxpos
      · rw [Set.inter_eq_right.mpr fun u (hu : u ∈ Set.Ioc 0 t) ↦ hu.1.le,
          Real.volume_Ioc, sub_zero]
      · have hset : Set.Ici x ∩ Set.Ioc 0 t = Set.Icc x t := by
          ext u; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hxpos.trans_le h1, h2⟩⟩
        rw [hset, Real.volume_Icc]
    · have hemp : Set.Ici x ∩ Set.Ioc 0 t = ∅ :=
        Set.eq_empty_of_forall_notMem fun u ⟨h1, _, h3⟩ ↦ hxt (h1.trans h3)
      rw [Set.indicator_of_notMem (show x ∉ Set.Iic t from hxt), hemp,
        measure_empty, ENNReal.ofReal_zero]
  have hrhs : ∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (cdf μ u) =
      ∫⁻ u in Set.Ioc 0 t, ∫⁻ x, K u x ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    have hsec : (fun x : ℝ ↦ K u x) = (Set.Iic u).indicator (fun _ ↦ 1) := by
      ext x; by_cases hxu : x ≤ u <;> simp [K, hxu]
    rw [hsec, lintegral_indicator measurableSet_Iic, setLIntegral_one, ofReal_cdf]
  rw [hlhs, lintegral_lintegral_swap hK, ← hrhs]

/-- Conditional expectation bridge for mean inactivity time: for a probability measure `μ` carried
on `[0, ∞)` with `0 ≤ t` and `0 < cdf μ t`, the expectation of `t - X` under
`ProbabilityTheory.cond μ (Set.Iic t)` equals `meanInactivityTime μ t`. -/
theorem integral_sub_cond_Iic_eq_meanInactivityTime {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) (hpos : 0 < cdf μ t) :
    ∫ x, (t - x) ∂(ProbabilityTheory.cond μ (Set.Iic t)) = meanInactivityTime μ t := by
  refine mul_left_cancel₀ hpos.ne' ?_
  have hcond : cdf μ t * ∫ x, (t - x) ∂(ProbabilityTheory.cond μ (Set.Iic t)) =
      ∫ x in Set.Iic t, (t - x) ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← cdf_eq_real, mul_inv_cancel_left₀ hpos.ne']
  rw [hcond, setIntegral_sub_Iic_eq_setIntegral_cdf h0 t, ← intervalIntegral.integral_of_le ht,
    meanInactivityTime_eq_intervalIntegral_div ht, mul_div_cancel₀ _ hpos.ne']

/-- Closed-form mean inactivity time of `TauCeti.Probability.uniformMeasure 0 b`: equal to `t / 2`
for `0 < t` and `t ≤ b`. -/
theorem meanInactivityTime_uniformMeasure {b t : ℝ} (ht : 0 < t) (htb : t ≤ b) :
    meanInactivityTime (TauCeti.Probability.uniformMeasure 0 b) t = t / 2 := by
  have hb : 0 < b := ht.trans_le htb
  have hcdf_eq : ∀ u ∈ Set.Icc (0 : ℝ) b,
      cdf (TauCeti.Probability.uniformMeasure 0 b) u = u / b := fun u hu ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure hb]
    by_cases hu0 : u ≤ 0
    · rw [le_antisymm hu0 hu.1, ite_eq_left le_rfl, zero_div]
    · by_cases hub : b ≤ u
      · rw [le_antisymm hu.2 hub, ite_eq_right (not_le.mpr hb), ite_eq_left le_rfl,
          div_self hb.ne']
      · rw [ite_eq_right hu0, ite_eq_right hub, sub_zero, sub_zero]
  rw [meanInactivityTime_eq_intervalIntegral_div ht.le, hcdf_eq t ⟨ht.le, htb⟩]
  have hcongr : ∫ u in (0 : ℝ)..t, cdf (TauCeti.Probability.uniformMeasure 0 b) u =
      ∫ u in (0 : ℝ)..t, u / b :=
    intervalIntegral.integral_congr fun u hu ↦
      hcdf_eq u ⟨(Set.uIcc_of_le ht.le ▸ hu).1, (Set.uIcc_of_le ht.le ▸ hu).2.trans htb⟩
  rw [hcongr, intervalIntegral.integral_div, integral_id]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  field_simp [ht.ne', hb.ne']

/-- Closed-form mean inactivity time of the power law `ProbabilityTheory.betaMeasure a 1`: equal to
`t / (a + 1)` for `0 < a`, `0 < t`, and `t ≤ 1`. -/
theorem meanInactivityTime_betaMeasure_one_right {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (ht1 : t ≤ 1) :
    meanInactivityTime (betaMeasure a 1) t = t / (a + 1) := by
  rw [meanInactivityTime_eq_intervalIntegral_div ht.le,
    TauCeti.Probability.cdf_betaMeasure_one_right ha ⟨ht.le, ht1⟩]
  have hcongr : ∫ u in (0 : ℝ)..t, cdf (betaMeasure a 1) u = ∫ u in (0 : ℝ)..t, u ^ a :=
    intervalIntegral.integral_congr fun u hu ↦ TauCeti.Probability.cdf_betaMeasure_one_right ha
      ⟨(Set.uIcc_of_le ht.le ▸ hu).1, (Set.uIcc_of_le ht.le ▸ hu).2.trans ht1⟩
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  have ht_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht a
  rw [hcongr, integral_rpow (Or.inl (by linarith : -1 < a)), Real.zero_rpow ha1.ne', sub_zero,
    Real.rpow_add ht a 1, Real.rpow_one]
  field_simp [ha1.ne', ht_pos.ne']

end MeanInactivityTime

/-! ### 3. Reversed hazard aging classes (`IsDRHR` and `IsIRHR`) -/

section ReversedHazardAging

/-- Division-free decreasing reversed hazard rate (DRHR) aging class: for all $s \le t$ and
$\delta \ge 0$, $F_\mu(t + \delta) F_\mu(s) \le F_\mu(s + \delta) F_\mu(t)$ (log-concavity of
$F_\mu$). -/
class IsDRHR (μ : Measure ℝ) : Prop where
  /-- Cross-multiplied CDF log-concavity inequality on `ℝ`. -/
  cdf_mul_le : ∀ ⦃s t δ : ℝ⦄, s ≤ t → 0 ≤ δ →
    cdf μ (t + δ) * cdf μ s ≤ cdf μ (s + δ) * cdf μ t

/-- Division-free increasing reversed hazard rate (IRHR) aging class: for all $s \le t$ and
$\delta \ge 0$, $F_\mu(s + \delta) F_\mu(t) \le F_\mu(t + \delta) F_\mu(s)$. -/
class IsIRHR (μ : Measure ℝ) : Prop where
  /-- Cross-multiplied CDF log-convexity inequality on `ℝ`. -/
  cdf_mul_le : ∀ ⦃s t δ : ℝ⦄, s ≤ t → 0 ≤ δ →
    cdf μ (s + δ) * cdf μ t ≤ cdf μ (t + δ) * cdf μ s

/-- Characterization of `IsDRHR μ` by cross-multiplied CDF inequalities. -/
@[simp, grind =]
theorem isDRHR_iff {μ : Measure ℝ} :
    IsDRHR μ ↔ ∀ ⦃s t δ : ℝ⦄, s ≤ t → 0 ≤ δ →
      cdf μ (t + δ) * cdf μ s ≤ cdf μ (s + δ) * cdf μ t :=
  ⟨fun h ↦ h.cdf_mul_le, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsIRHR μ` by cross-multiplied CDF inequalities. -/
@[simp, grind =]
theorem isIRHR_iff {μ : Measure ℝ} :
    IsIRHR μ ↔ ∀ ⦃s t δ : ℝ⦄, s ≤ t → 0 ≤ δ →
      cdf μ (s + δ) * cdf μ t ≤ cdf μ (t + δ) * cdf μ s :=
  ⟨fun h ↦ h.cdf_mul_le, fun h ↦ ⟨h⟩⟩

/-- Cross-multiplied CDF inequality under `[IsDRHR μ]`. -/
theorem cdf_add_mul_le_of_isDRHR (μ : Measure ℝ) [IsDRHR μ] {s t δ : ℝ}
    (hst : s ≤ t) (hδ : 0 ≤ δ) :
    cdf μ (t + δ) * cdf μ s ≤ cdf μ (s + δ) * cdf μ t :=
  IsDRHR.cdf_mul_le hst hδ

/-- Quotient characterization of `IsDRHR`: `IsDRHR μ` holds if and only if for every `0 ≤ δ`,
`t ↦ cdf μ (t + δ) / cdf μ t` is antitone on `{t : ℝ | 0 < cdf μ t}`. -/
theorem isDRHR_iff_antitoneOn_div {μ : Measure ℝ} :
    IsDRHR μ ↔ ∀ ⦃δ : ℝ⦄, 0 ≤ δ →
      AntitoneOn (fun t ↦ cdf μ (t + δ) / cdf μ t) {t : ℝ | 0 < cdf μ t} := by
  rw [isDRHR_iff]
  refine ⟨fun h δ hδ s hs t ht hst ↦ (div_le_div_iff₀ ht hs).mpr (h hst hδ),
    fun h s t δ hst hδ ↦ ?_⟩
  rcases (cdf_nonneg μ s).eq_or_lt with hs0 | hs_pos
  · rw [← hs0, mul_zero]; exact mul_nonneg (cdf_nonneg μ (s + δ)) (cdf_nonneg μ t)
  · have ht_pos : 0 < cdf μ t := hs_pos.trans_le (monotone_cdf μ hst)
    exact (div_le_div_iff₀ ht_pos hs_pos).mp (h hδ hs_pos ht_pos hst)

private theorem convex_posCdfDomain (μ : Measure ℝ) : Convex ℝ {t : ℝ | 0 < cdf μ t} :=
  Set.OrdConnected.convex ⟨fun _ hx _ _ _ hz ↦ hx.trans_le (monotone_cdf μ hz.1)⟩

private theorem dyadic_convex_rev {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hmid : ∀ ⦃x y : ℝ⦄, x ∈ D → y ∈ D → f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ∀ n k : ℕ, k ≤ 2 ^ n → ∀ ⦃x y : ℝ⦄, x ∈ D → y ∈ D →
      f ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * f x + ((k : ℝ) / (2 : ℝ) ^ n) * f y := by
  intro n; induction n with
  | zero => intro k hk _ _ _ _; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp
  | succ n ih =>
    intro k hk x y hx hy
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmD : (x + y) / 2 ∈ D := by
      rw [show (x + y) / 2 = (2 : ℝ)⁻¹ * x + (2 : ℝ)⁻¹ * y by ring]
      exact hD hx hy (by positivity) (by positivity) (by norm_num)
    by_cases hle : k ≤ 2 ^ n
    · rw [show (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * y =
          (1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * ((x + y) / 2) by
        rw [pow_succ]; field_simp; ring]
      refine (ih k hle hx hmD).trans ((add_le_add_right
        (mul_le_mul_of_nonneg_left (hmid hx hy) (by positivity)) _).trans_eq ?_)
      rw [pow_succ]; field_simp; ring
    · set k' : ℕ := k - 2 ^ n
      have hk'le : k' ≤ 2 ^ n := by omega
      have hkcast : (k : ℝ) = (2 : ℝ) ^ n + (k' : ℝ) := by
        exact_mod_cast (show k = 2 ^ n + k' by omega)
      have hc : 0 ≤ 1 - (k' : ℝ) / (2 : ℝ) ^ n :=
        sub_nonneg.mpr ((div_le_one hpow).mpr (by exact_mod_cast hk'le))
      rw [show (1 - (k : ℝ) / (2 : ℝ) ^ (n + 1)) * x + ((k : ℝ) / (2 : ℝ) ^ (n + 1)) * y =
          (1 - (k' : ℝ) / (2 : ℝ) ^ n) * ((x + y) / 2) + ((k' : ℝ) / (2 : ℝ) ^ n) * y by
        rw [hkcast, pow_succ]; field_simp; ring]
      refine (ih k' hk'le hmD hy).trans ((add_le_add_left
        (mul_le_mul_of_nonneg_left (hmid hx hy) hc) _).trans_eq ?_)
      rw [hkcast, pow_succ]; field_simp; ring

private theorem convexOn_of_midpoint_rc_rev {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hmid : ∀ ⦃x y : ℝ⦄, x ∈ D → y ∈ D → f ((x + y) / 2) ≤ (f x + f y) / 2)
    (hrc : ∀ t ∈ D, ContinuousWithinAt f (Set.Ici t) t) : ConvexOn ℝ D f := by
  have hord : ∀ ⦃u v : ℝ⦄, u ∈ D → v ∈ D → u < v → ∀ ⦃c d : ℝ⦄, 0 ≤ c → 0 ≤ d → c + d = 1 →
      f (c • u + d • v) ≤ c • f u + d • f v := by
    intro u v hu hv huv c d hc hd hcd
    have hc_eq : c = 1 - d := by linarith
    subst hc_eq
    rcases hd.eq_or_lt with rfl | hd_pos
    · simp
    · rcases (show d ≤ 1 by linarith).eq_or_lt with rfl | hd_lt
      · simp
      · set z : ℝ := (1 - d) * u + d * v
        have hzD : z ∈ D := hD hu hv (by linarith) hd_pos.le (by ring)
        let q : ℕ → ℝ := fun n ↦ ((Nat.ceil ((2 : ℝ) ^ n * d) : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hq_ge : ∀ n, d ≤ q n := fun n ↦
          (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Nat.le_ceil _)
        have hq_le1 : ∀ n, Nat.ceil ((2 : ℝ) ^ n * d) ≤ 2 ^ n := fun n ↦ by
          refine Nat.ceil_le.mpr ?_
          have h1 : (2 : ℝ) ^ n * d ≤ (2 : ℝ) ^ n * 1 :=
            mul_le_mul_of_nonneg_left hd_lt.le (by positivity)
          simpa using h1
        have hq_lt : ∀ n, q n < d + (2⁻¹ : ℝ) ^ n := fun n ↦ by
          have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          refine (div_lt_div_of_pos_right (Nat.ceil_lt_add_one
            (mul_nonneg (by positivity) hd_pos.le : 0 ≤ (2 : ℝ) ^ n * d)) hpow).trans_eq ?_
          rw [add_div, mul_div_cancel_left₀ _ hpow.ne', one_div, inv_pow]
        have hq_lim : Tendsto q atTop (𝓝 d) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
            hq_ge (fun n ↦ (hq_lt n).le)
          simpa using tendsto_const_nhds.add
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
        let zseq : ℕ → ℝ := fun n ↦ (1 - q n) * u + q n * v
        have hz_ge : ∀ n, z ≤ zseq n := fun n ↦ by
          have : 0 ≤ (q n - d) * (v - u) :=
            mul_nonneg (sub_nonneg.mpr (hq_ge n)) (sub_nonneg.mpr huv.le)
          linarith [show zseq n - z = (q n - d) * (v - u) by ring]
        have hfz_lim : Tendsto (fun n ↦ f (zseq n)) atTop (𝓝 (f z)) :=
          (hrc z hzD).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((tendsto_const_nhds.sub hq_lim).mul_const u).add (hq_lim.mul_const v))
            (Eventually.of_forall hz_ge))
        have hrhs_lim :
            Tendsto (fun n ↦ (1 - q n) * f u + q n * f v) atTop (𝓝 ((1 - d) * f u + d * f v)) :=
          ((tendsto_const_nhds.sub hq_lim).mul_const (f u)).add (hq_lim.mul_const (f v))
        simpa only [smul_eq_mul, z] using le_of_tendsto_of_tendsto hfz_lim hrhs_lim
          (Eventually.of_forall fun n ↦
            dyadic_convex_rev hD hmid n (Nat.ceil ((2 : ℝ) ^ n * d)) (hq_le1 n) hu hv)
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hord hx hy hxy ha hb hab
  · rw [← add_smul, ← add_smul, hab, one_smul, one_smul]
  · rw [add_comm (a • x), add_comm (a • f x)]; exact hord hy hx hyx hb ha (by linarith)

private theorem cumRevHazardFun_quad_le_iff {μ : Measure ℝ} {s t δ : ℝ}
    (hst : s ≤ t) (hδ : 0 ≤ δ) (hs : 0 < cdf μ s) :
    cumRevHazardFun μ (s + δ) + cumRevHazardFun μ t ≤
        cumRevHazardFun μ (t + δ) + cumRevHazardFun μ s ↔
      cdf μ (t + δ) * cdf μ s ≤ cdf μ (s + δ) * cdf μ t := by
  have ht : 0 < cdf μ t := hs.trans_le (monotone_cdf μ hst)
  have hsd : 0 < cdf μ (s + δ) := hs.trans_le (monotone_cdf μ (le_add_of_nonneg_right hδ))
  have htd : 0 < cdf μ (t + δ) := ht.trans_le (monotone_cdf μ (le_add_of_nonneg_right hδ))
  rw [cumRevHazardFun_def, cumRevHazardFun_def, cumRevHazardFun_def, cumRevHazardFun_def,
    ← Real.log_le_log_iff (mul_pos htd hs) (mul_pos hsd ht),
    Real.log_mul htd.ne' hs.ne', Real.log_mul hsd.ne' ht.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Cumulative-reversed-hazard convexity characterization of `IsDRHR`: `IsDRHR μ` holds if and only
if `cumRevHazardFun μ` is convex on `{t : ℝ | 0 < cdf μ t}`. -/
theorem isDRHR_iff_convexOn_cumRevHazardFun {μ : Measure ℝ} :
    IsDRHR μ ↔ ConvexOn ℝ {t : ℝ | 0 < cdf μ t} (cumRevHazardFun μ) := by
  set D : Set ℝ := {t : ℝ | 0 < cdf μ t}
  constructor
  · intro h
    refine convexOn_of_midpoint_rc_rev (convex_posCdfDomain μ) ?_ fun t ht ↦ by
      rw [show cumRevHazardFun μ = fun s ↦ -Real.log (cdf μ s) from funext (cumRevHazardFun_def μ)]
      exact (((cdf μ).right_continuous t).log (ht : 0 < cdf μ t).ne').neg
    have hmid_ord : ∀ ⦃u v : ℝ⦄, u ∈ D → v ∈ D → u ≤ v →
        cumRevHazardFun μ ((u + v) / 2) ≤ (cumRevHazardFun μ u + cumRevHazardFun μ v) / 2 := by
      intro u v hu _ huv
      have hδ : 0 ≤ (v - u) / 2 := by linarith
      have hquad := (cumRevHazardFun_quad_le_iff (μ := μ) (s := u) (t := (u + v) / 2)
        (δ := (v - u) / 2) (by linarith) hδ hu).mpr (cdf_add_mul_le_of_isDRHR μ (by linarith) hδ)
      rw [show u + (v - u) / 2 = (u + v) / 2 by ring,
        show (u + v) / 2 + (v - u) / 2 = v by ring] at hquad
      linarith
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · exact hmid_ord hx hy hxy
    · rw [add_comm x y, add_comm (cumRevHazardFun μ x)]; exact hmid_ord hy hx hyx
  · intro hconv
    rw [isDRHR_iff]; intro s t δ hst hδ
    rcases (cdf_nonneg μ s).eq_or_lt with hs0 | hs_pos
    · rw [← hs0, mul_zero]; exact mul_nonneg (cdf_nonneg μ (s + δ)) (cdf_nonneg μ t)
    · refine (cumRevHazardFun_quad_le_iff hst hδ hs_pos).mp ?_
      rcases hst.eq_or_lt with rfl | hst'
      · linarith
      rcases hδ.eq_or_lt with rfl | hδ'
      · simp [add_comm]
      have hden : 0 < t + δ - s := by linarith
      set lam : ℝ := (t - s) / (t + δ - s)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
      have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
      have htdD : t + δ ∈ D :=
        hs_pos.trans_le (monotone_cdf μ (hst.trans (le_add_of_nonneg_right hδ)))
      have h1 := hconv.2 hs_pos htdD hlam1 hlam0 (by ring)
      have h2 := hconv.2 hs_pos htdD hlam0 hlam1 (by ring)
      rw [show (1 - lam) • s + lam • (t + δ) = t by simp only [smul_eq_mul, lam]; field_simp; ring]
        at h1
      rw [show lam • s + (1 - lam) • (t + δ) = s + δ by
        simp only [smul_eq_mul, lam]; field_simp; ring] at h2
      simp only [smul_eq_mul] at h1 h2; linarith

/-- Log-concavity characterization of `IsDRHR`: `IsDRHR μ` holds if and only if `t ↦ log (cdf μ t)`
is concave on `{t : ℝ | 0 < cdf μ t}`. -/
theorem isDRHR_iff_concaveOn_log_cdf {μ : Measure ℝ} :
    IsDRHR μ ↔ ConcaveOn ℝ {t : ℝ | 0 < cdf μ t} (fun t ↦ Real.log (cdf μ t)) := by
  rw [isDRHR_iff_convexOn_cumRevHazardFun, ← neg_convexOn_iff,
    show -(fun t : ℝ ↦ Real.log (cdf μ t)) = cumRevHazardFun μ by
      ext t; simp [cumRevHazardFun_def]]

/-- Reversed-hazard-rate antitonicity characterization of `IsDRHR` for probability laws with
nonnegative Lebesgue density `f` continuous on `{t : ℝ | 0 < cdf μ t}`. -/
theorem isDRHR_iff_antitoneOn_revHazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f)
    (hcont : ContinuousOn f {t : ℝ | 0 < cdf μ t}) :
    IsDRHR μ ↔ AntitoneOn (revHazardRate f μ) {t : ℝ | 0 < cdf μ t} := by
  let _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hcdf_cont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  set D : Set ℝ := {t : ℝ | 0 < cdf μ t}
  have hopen : IsOpen D := isOpen_Ioi.preimage hcdf_cont
  have hderiv : ∀ t ∈ D, HasDerivAt (cumRevHazardFun μ) (-revHazardRate f μ t) t := fun t ht ↦
    hasDerivAt_cumRevHazardFun
      (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn
        ((hcont t ht).continuousAt (hopen.mem_nhds ht))) ht
  rw [isDRHR_iff_convexOn_cumRevHazardFun]
  constructor
  · intro hconv x hx y hy hxy
    have hle := hconv.monotoneOn_deriv (fun t ht ↦ (hderiv t ht).differentiableAt) hx hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv] at hle
    exact neg_le_neg_iff.mp hle
  · intro hanti
    have hcont_Λ : ContinuousOn (cumRevHazardFun μ) D := by
      rw [show cumRevHazardFun μ = fun t ↦ -Real.log (cdf μ t) from funext (cumRevHazardFun_def μ)]
      exact (hcdf_cont.continuousOn.log fun t (ht : 0 < cdf μ t) ↦ ht.ne').neg
    have hdiff_Λ : DifferentiableOn ℝ (cumRevHazardFun μ) (interior D) := by
      rw [hopen.interior_eq]
      exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    have hmono_deriv : MonotoneOn (deriv (cumRevHazardFun μ)) (interior D) := by
      rw [hopen.interior_eq]; intro x hx y hy hxy
      rw [(hderiv x hx).deriv, (hderiv y hy).deriv]; exact neg_le_neg (hanti hx hy hxy)
    exact hmono_deriv.convexOn_of_deriv (convex_posCdfDomain μ) hcont_Λ hdiff_Λ

/-- **Block--Savits--Singh global IRHR impossibility:** no Borel measure on `ℝ` satisfies global
`IsIRHR` across all of `ℝ`. -/
theorem not_isIRHR (μ : Measure ℝ) : ¬ IsIRHR μ := fun h ↦ by
  obtain ⟨t₀, ht₀⟩ := ((tendsto_cdf_atTop μ).eventually
    (eventually_gt_nhds (show (3 / 4 : ℝ) < 1 by norm_num))).exists
  obtain ⟨s', hs'⟩ := ((tendsto_cdf_atBot μ).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  set s₀ : ℝ := min s' t₀
  have hs₀_lt : cdf μ s₀ < 1 / 4 := (monotone_cdf μ (min_le_left s' t₀)).trans_lt hs'
  have hmul := h.cdf_mul_le (min_le_right s' t₀) (sub_nonneg.mpr (min_le_right s' t₀))
  rw [add_sub_cancel] at hmul
  nlinarith [cdf_nonneg μ s₀, cdf_nonneg μ (t₀ + (t₀ - s₀)), cdf_le_one μ (t₀ + (t₀ - s₀))]

/-- Every Dirac point mass on `ℝ` satisfies `IsDRHR`. -/
instance isDRHR_dirac (a : ℝ) : IsDRHR (Measure.dirac a) := by
  rw [isDRHR_iff]; intro s t δ hst hδ
  rw [TauCeti.Probability.cdf_dirac, TauCeti.Probability.cdf_dirac,
    TauCeti.Probability.cdf_dirac, TauCeti.Probability.cdf_dirac]
  by_cases hsa : a ≤ s
  · rw [ite_eq_left (by linarith), ite_eq_left hsa, ite_eq_left (by linarith),
      ite_eq_left (by linarith)]
  · rw [ite_eq_right hsa, mul_zero]; split_ifs <;> norm_num

/-- The zero measure on `ℝ` satisfies `IsDRHR`. -/
instance isDRHR_zero : IsDRHR (0 : Measure ℝ) := by
  rw [isDRHR_iff]; intro s t δ hst hδ
  rw [cdf_zero, cdf_zero, cdf_zero, cdf_zero]
  by_cases hs0 : 0 ≤ s
  · rw [ite_eq_left (by linarith), ite_eq_left hs0, ite_eq_left (by linarith),
      ite_eq_left (by linarith)]
  · rw [ite_eq_right hs0, mul_zero]; split_ifs <;> norm_num

private lemma min_add_mul_le_min_add_mul {u v δ L : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    min (v + δ) L * min u L ≤ min (u + δ) L * min v L := by
  by_cases huL : L ≤ u
  · rw [min_eq_right huL, min_eq_right (huL.trans huv),
      min_eq_right (huL.trans (le_add_of_nonneg_right hδ)),
      min_eq_right ((huL.trans huv).trans (le_add_of_nonneg_right hδ))]
  · push Not at huL; rw [min_eq_left huL.le]
    by_cases hvL : L ≤ v
    · rw [min_eq_right hvL, min_eq_right (hvL.trans (le_add_of_nonneg_right hδ)), mul_comm L u]
      exact mul_le_mul_of_nonneg_right (le_min (le_add_of_nonneg_right hδ) huL.le) hL
    · push Not at hvL; rw [min_eq_left hvL.le]
      by_cases hudL : L ≤ u + δ
      · rw [min_eq_right hudL, min_eq_right (hudL.trans (add_le_add_left huv δ))]
        exact mul_le_mul_of_nonneg_left huv hL
      · push Not at hudL; rw [min_eq_left hudL.le]
        have hle : min (v + δ) L ≤ v + δ := min_le_left _ _; nlinarith

private lemma cdf_uniformMeasure_eq_min {a b x : ℝ} (hab : a < b) :
    cdf (TauCeti.Probability.uniformMeasure a b) x =
      if x ≤ a then 0 else min (x - a) (b - a) / (b - a) := by
  rw [TauCeti.Probability.cdf_uniformMeasure hab]
  split_ifs with h1 h2
  · rfl
  · rw [min_eq_right (sub_le_sub_right h2 a), div_self (sub_pos.mpr hab).ne']
  · rw [min_eq_left (sub_le_sub_right (not_le.mp h2).le a)]

/-- Every uniform law `TauCeti.Probability.uniformMeasure a b` on `ℝ` satisfies `IsDRHR`. -/
instance isDRHR_uniformMeasure (a b : ℝ) : IsDRHR (TauCeti.Probability.uniformMeasure a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [TauCeti.Probability.uniformMeasure_eq_zero_of_le hba]; infer_instance
  · rw [isDRHR_iff]; intro s t δ hst hδ
    have hL : 0 < b - a := sub_pos.mpr hab
    by_cases hsa : s ≤ a
    · rw [TauCeti.Probability.cdf_uniformMeasure hab (x := s), ite_eq_left hsa, mul_zero]
      exact mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _)
    · push Not at hsa
      rw [cdf_uniformMeasure_eq_min hab, cdf_uniformMeasure_eq_min hab,
        cdf_uniformMeasure_eq_min hab, cdf_uniformMeasure_eq_min hab,
        ite_eq_right (not_le.mpr (hsa.trans_le (hst.trans (le_add_of_nonneg_right hδ)))),
        ite_eq_right (not_le.mpr hsa),
        ite_eq_right (not_le.mpr (hsa.trans_le (le_add_of_nonneg_right hδ))),
        ite_eq_right (not_le.mpr (hsa.trans_le hst)),
        div_mul_div_comm, div_mul_div_comm,
        show t + δ - a = t - a + δ by ring, show s + δ - a = s - a + δ by ring]
      exact div_le_div_of_nonneg_right
        (min_add_mul_le_min_add_mul (sub_nonneg.mpr hsa.le) (sub_le_sub_right hst a) hδ hL.le)
        (mul_pos hL hL).le

/-- Every positive-rate exponential law `expMeasure r` (`0 < r`) satisfies `IsDRHR`. -/
theorem isDRHR_expMeasure {r : ℝ} (hr : 0 < r) : IsDRHR (expMeasure r) := by
  rw [isDRHR_iff]; intro s t δ hst hδ
  by_cases hs : 0 ≤ s
  · have ht : 0 ≤ t := hs.trans hst
    rw [cdf_expMeasure_eq hr, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr,
      ite_eq_left (add_nonneg ht hδ), ite_eq_left hs,
      ite_eq_left (add_nonneg hs hδ), ite_eq_left ht,
      show Real.exp (-(r * (s + δ))) = Real.exp (-(r * s)) * Real.exp (-(r * δ)) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-(r * (t + δ))) = Real.exp (-(r * t)) * Real.exp (-(r * δ)) by
        rw [← Real.exp_add]; congr 1; ring]
    have h1 : Real.exp (-(r * t)) ≤ Real.exp (-(r * s)) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(r * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · rw [cdf_expMeasure_eq hr (x := s), ite_eq_right hs, mul_zero]
    exact mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _)

private lemma cdf_betaMeasure_one_right_eq_min {a x : ℝ} (ha : 0 < a) :
    cdf (betaMeasure a 1) x = if x ≤ 0 then 0 else min x 1 ^ a := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [ite_eq_left hx0, TauCeti.Probability.cdf_betaMeasure_eq ha one_pos,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' 1 hx0]
  · rw [ite_eq_right (not_le.mpr hx0)]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [min_eq_left hx1, TauCeti.Probability.cdf_betaMeasure_one_right ha ⟨hx0.le, hx1⟩]
    · rw [min_eq_right hx1.le, Real.one_rpow, TauCeti.Probability.cdf_betaMeasure_eq ha one_pos,
        TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le one_pos hx1.le]

/-- Every power-function law `ProbabilityTheory.betaMeasure a 1` (`0 < a`) satisfies `IsDRHR`. -/
theorem isDRHR_betaMeasure_one_right {a : ℝ} (ha : 0 < a) : IsDRHR (betaMeasure a 1) := by
  rw [isDRHR_iff]; intro s t δ hst hδ
  by_cases hs : s ≤ 0
  · rw [cdf_betaMeasure_one_right_eq_min ha (x := s), ite_eq_left hs, mul_zero]
    exact mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _)
  · push Not at hs
    rw [cdf_betaMeasure_one_right_eq_min ha, cdf_betaMeasure_one_right_eq_min ha,
      cdf_betaMeasure_one_right_eq_min ha, cdf_betaMeasure_one_right_eq_min ha,
      ite_eq_right (not_le.mpr (hs.trans_le (hst.trans (le_add_of_nonneg_right hδ)))),
      ite_eq_right (not_le.mpr hs),
      ite_eq_right (not_le.mpr (hs.trans_le (le_add_of_nonneg_right hδ))),
      ite_eq_right (not_le.mpr (hs.trans_le hst)),
      ← Real.mul_rpow (le_min (by linarith) zero_le_one) (le_min hs.le zero_le_one),
      ← Real.mul_rpow (le_min (by linarith) zero_le_one) (le_min (hs.le.trans hst) zero_le_one)]
    exact Real.rpow_le_rpow
      (mul_nonneg (le_min (by linarith) zero_le_one) (le_min hs.le zero_le_one))
      (min_add_mul_le_min_add_mul hs.le hst hδ zero_le_one) ha.le

/-- Genuine negative witness: there exists an atomless Borel probability measure carried on
`[0, ∞)` that fails `IsDRHR` (realized by a bimodal mixture of disjoint uniform laws). -/
theorem exists_not_isDRHR :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      μ (Set.Iio 0) = 0 ∧ ¬ IsDRHR μ := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 2 3) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  let _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 2 3) := by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 0 1 +
    (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 2 3
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hnoAtoms : NullSingletonClass μ := ⟨fun x ↦ by simp [μ, measure_singleton x]⟩
  have hIio : μ (Set.Iio 0) = 0 := by
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one,
      TauCeti.Probability.uniformMeasure_Iio (by norm_num : (2 : ℝ) < 3)
        (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_eq_zero.mpr (by norm_num), ENNReal.ofReal_eq_zero.mpr (by norm_num)]
    simp
  have hcdf_mix : ∀ x : ℝ, cdf μ x =
      (cdf (TauCeti.Probability.uniformMeasure 0 1) x +
        cdf (TauCeti.Probability.uniformMeasure 2 3) x) / 2 := fun x ↦ by
    rw [cdf_eq_real, cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, measureReal_def]
    simp only [μ, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hnot : ¬ IsDRHR μ := by
    rw [isDRHR_iff]; intro h
    have hle := h (s := 1) (t := 2) (δ := 1) (by norm_num) zero_le_one
    norm_num [hcdf_mix, TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
      TauCeti.Probability.cdf_uniformMeasure (show (2 : ℝ) < 3 by norm_num)] at hle
  exact ⟨μ, hprob, hnoAtoms, hIio, hnot⟩

end ReversedHazardAging

/-! ### 4. Reversed hazard rate order (`RevHazardRateLe`) -/

section ReversedHazardOrder

/-- Division-free reversed hazard rate order $\mu \le_{\mathrm{rh}} \nu$: for all $s \le t$ in
$\mathbb{R}$, $F_\mu(t) F_\nu(s) \le F_\mu(s) F_\nu(t)$. -/
def RevHazardRateLe (μ ν : Measure ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ≤ t → cdf μ t * cdf ν s ≤ cdf μ s * cdf ν t

/-- Definitional expansion of `RevHazardRateLe`. -/
theorem revHazardRateLe_def {μ ν : Measure ℝ} :
    RevHazardRateLe μ ν ↔ ∀ ⦃s t : ℝ⦄, s ≤ t → cdf μ t * cdf ν s ≤ cdf μ s * cdf ν t := Iff.rfl

/-- Characterization of `RevHazardRateLe μ ν` by cross-multiplied CDF inequalities. -/
@[simp, grind =]
theorem revHazardRateLe_iff {μ ν : Measure ℝ} :
    RevHazardRateLe μ ν ↔ ∀ ⦃s t : ℝ⦄, s ≤ t → cdf μ t * cdf ν s ≤ cdf μ s * cdf ν t := Iff.rfl

/-- `RevHazardRateLe` is reflexive on `Measure ℝ`. -/
theorem revHazardRateLe_refl (μ : Measure ℝ) : RevHazardRateLe μ μ := fun _ _ _ ↦ by rw [mul_comm]

/-- Pointwise CDF inequality `cdf ν s ≤ cdf μ s` implied by `RevHazardRateLe μ ν`. -/
theorem cdf_le_of_revHazardRateLe {μ ν : Measure ℝ} (h : RevHazardRateLe μ ν) (s : ℝ) :
    cdf ν s ≤ cdf μ s := by
  have hev : ∀ᶠ t : ℝ in atTop, cdf μ t * cdf ν s ≤ cdf μ s * cdf ν t := by
    filter_upwards [Ici_mem_atTop s] with t ht using h ht
  simpa using le_of_tendsto_of_tendsto ((tendsto_cdf_atTop μ).mul_const (cdf ν s))
    (tendsto_const_nhds.mul (tendsto_cdf_atTop ν)) hev

/-- Reversed hazard rate ordering implies usual first-order stochastic dominance `StochOrderLe`. -/
theorem stochOrderLe_of_revHazardRateLe {μ ν : Measure ℝ} (h : RevHazardRateLe μ ν) :
    StochOrderLe μ ν :=
  stochOrderLe_iff_cdf_le.mpr (cdf_le_of_revHazardRateLe h)

/-- `RevHazardRateLe` is unconditionally transitive on `Measure ℝ`. -/
theorem revHazardRateLe_trans {μ ν ρ : Measure ℝ}
    (h₁ : RevHazardRateLe μ ν) (h₂ : RevHazardRateLe ν ρ) : RevHazardRateLe μ ρ := by
  intro s t hst
  rcases (cdf_nonneg ρ s).eq_or_lt with hρs0 | hρs_pos
  · rw [← hρs0, mul_zero]; exact mul_nonneg (cdf_nonneg μ s) (cdf_nonneg ρ t)
  · have hνs : 0 < cdf ν s := hρs_pos.trans_le (cdf_le_of_revHazardRateLe h₂ s)
    have hνt : 0 < cdf ν t := hνs.trans_le (monotone_cdf ν hst)
    refine le_of_mul_le_mul_right ?_ (mul_pos hνs hνt)
    calc (cdf μ t * cdf ρ s) * (cdf ν s * cdf ν t)
        = (cdf μ t * cdf ν s) * (cdf ν t * cdf ρ s) := by ring
      _ ≤ (cdf μ s * cdf ν t) * (cdf ν s * cdf ρ t) :=
          mul_le_mul (h₁ hst) (h₂ hst)
            (mul_nonneg (cdf_nonneg ν t) (cdf_nonneg ρ s))
            (mul_nonneg (cdf_nonneg μ s) (cdf_nonneg ν t))
      _ = (cdf μ s * cdf ρ t) * (cdf ν s * cdf ν t) := by ring

/-- CDF-ratio monotonicity characterization of `RevHazardRateLe`: `RevHazardRateLe μ ν` holds if
and only if `0 < cdf ν t → 0 < cdf μ t` everywhere and `t ↦ cdf ν t / cdf μ t` is monotone on
`{t : ℝ | 0 < cdf μ t}`. -/
theorem revHazardRateLe_iff_monotoneOn_div {μ ν : Measure ℝ} :
    RevHazardRateLe μ ν ↔
      (∀ t, 0 < cdf ν t → 0 < cdf μ t) ∧
        MonotoneOn (fun t ↦ cdf ν t / cdf μ t) {t : ℝ | 0 < cdf μ t} := by
  constructor
  · intro h
    exact ⟨fun t hνt ↦ hνt.trans_le (cdf_le_of_revHazardRateLe h t), fun _ hs _ ht hst ↦
      (div_le_div_iff₀ hs ht).mpr (by simpa [mul_comm] using h hst)⟩
  · rintro ⟨hpos, hmono⟩ s t hst
    rcases (cdf_nonneg μ s).eq_or_lt with hμs0 | hμs_pos
    · have hνs0 : cdf ν s = 0 :=
        le_antisymm (le_of_not_gt fun hνs ↦ hμs0.not_lt (hpos s hνs)) (cdf_nonneg ν s)
      rw [← hμs0, hνs0, mul_zero, zero_mul]
    · have hμt_pos : 0 < cdf μ t := hμs_pos.trans_le (monotone_cdf μ hst)
      linarith [(div_le_div_iff₀ hμs_pos hμt_pos).mp (hmono hμs_pos hμt_pos hst)]

/-- Reversed-hazard-rate characterization of `RevHazardRateLe` for probability measures with
Lebesgue densities `f, g` continuous on `{t : ℝ | 0 < cdf μ t ∧ 0 < cdf ν t}`. -/
theorem revHazardRateLe_iff_revHazardRate_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_nn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hgm : AEMeasurable g) (hg_nn : 0 ≤ᵐ[volume] g)
    (hf_cont : ContinuousOn f {t : ℝ | 0 < cdf μ t ∧ 0 < cdf ν t})
    (hg_cont : ContinuousOn g {t : ℝ | 0 < cdf μ t ∧ 0 < cdf ν t}) :
    RevHazardRateLe μ ν ↔
      ∀ t, 0 < cdf μ t → 0 < cdf ν t → revHazardRate f μ t ≤ revHazardRate g ν t := by
  let _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  let _ : NullSingletonClass ν := by rw [hν]; infer_instance
  have hcdf_μ : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hcdf_ν : Continuous (cdf ν) := Measure.continuous_cdf_of_noAtoms ν
  set S : Set ℝ := {t : ℝ | 0 < cdf μ t ∧ 0 < cdf ν t}
  have hS_open : IsOpen S := (isOpen_Ioi.preimage hcdf_μ).inter (isOpen_Ioi.preimage hcdf_ν)
  constructor
  · intro h t hμt hνt
    have htS : t ∈ S := ⟨hμt, hνt⟩
    have hdf := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hf_nn
      ((hf_cont t htS).continuousAt (hS_open.mem_nhds htS))
    have hdg := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hν hgm hg_nn
      ((hg_cont t htS).continuousAt (hS_open.mem_nhds htS))
    let φ : ℝ → ℝ := fun x ↦ Real.log (cdf ν x) - Real.log (cdf μ x)
    have hφ_deriv : HasDerivAt φ (revHazardRate g ν t - revHazardRate f μ t) t := by
      rw [revHazardRate_def, revHazardRate_def]; exact (hdg.log hνt.ne').fun_sub (hdf.log hμt.ne')
    have hφ_mono : MonotoneOn φ S := fun x hx y hy hxy ↦ by
      have hlog := Real.log_le_log (mul_pos hy.1 hx.2) (h hxy)
      rw [Real.log_mul hy.1.ne' hx.2.ne', Real.log_mul hx.1.ne' hy.2.ne'] at hlog
      dsimp only [φ]; linarith
    have hnhds : {δ : ℝ | t + δ ∈ S} ∈ 𝓝 (0 : ℝ) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hS_open.mem_nhds htS)
    have hslope : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 ≤ δ⁻¹ • (φ (t + δ) - φ t) := by
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with δ hδS hδ0
      exact smul_nonneg (inv_nonneg.mpr hδ0.le)
        (sub_nonneg.mpr (hφ_mono htS hδS (le_add_of_nonneg_right hδ0.le)))
    linarith [ge_of_tendsto hφ_deriv.tendsto_slope_zero_right hslope]
  · intro hle
    have hmul_on_S : ∀ ⦃x y : ℝ⦄, x ≤ y → 0 < cdf μ x → 0 < cdf ν x →
        cdf μ y * cdf ν x ≤ cdf μ x * cdf ν y := by
      intro x y hxy hμx hνx
      have hμ_int : ∀ u ∈ Set.uIcc x y, 0 < cdf μ u :=
        fun u hu ↦ hμx.trans_le (monotone_cdf μ ((Set.uIcc_of_le hxy ▸ hu).1))
      have hν_int : ∀ u ∈ Set.uIcc x y, 0 < cdf ν u :=
        fun u hu ↦ hνx.trans_le (monotone_cdf ν ((Set.uIcc_of_le hxy ▸ hu).1))
      have hac_μ := TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
        hμ hfm hf_nn x y
      have hac_ν := TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
        hν hgm hg_nn x y
      have hdf_ae : ∀ᵐ t, t ∈ Set.uIoc x y → HasDerivAt (cdf μ) (f t) t :=
        (TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hf_nn).mono fun _ ht _ ↦ ht
      have hdg_ae : ∀ᵐ t, t ∈ Set.uIoc x y → HasDerivAt (cdf ν) (g t) t :=
        (TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hν hgm hg_nn).mono fun _ ht _ ↦ ht
      have hint_le : ∫ u in x..y, revHazardRate f μ u ≤ ∫ u in x..y, revHazardRate g ν u :=
        intervalIntegral.integral_mono_on hxy (intervalIntegrable_revHazardRate hac_μ hμ_int hdf_ae)
          (intervalIntegrable_revHazardRate hac_ν hν_int hdg_ae) fun u hu ↦
          hle u (hμ_int u (by rwa [Set.uIcc_of_le hxy])) (hν_int u (by rwa [Set.uIcc_of_le hxy]))
      change ∫ u in x..y, f u / cdf μ u ≤ ∫ u in x..y, g u / cdf ν u at hint_le
      rw [hac_μ.integral_div_eq_log_sub_log (fun u hu ↦ (hμ_int u hu).ne') hdf_ae,
        hac_ν.integral_div_eq_log_sub_log (fun u hu ↦ (hν_int u hu).ne') hdg_ae] at hint_le
      have hμy : 0 < cdf μ y := hμx.trans_le (monotone_cdf μ hxy)
      have hνy : 0 < cdf ν y := hνx.trans_le (monotone_cdf ν hxy)
      rw [← Real.log_le_log_iff (mul_pos hμy hνx) (mul_pos hμx hνy),
        Real.log_mul hμy.ne' hνx.ne', Real.log_mul hμx.ne' hνy.ne']; linarith
    have hpos : ∀ t, 0 < cdf ν t → 0 < cdf μ t := by
      intro t₀ hνt₀; by_contra hnot
      have hμt₀ : cdf μ t₀ = 0 := le_antisymm (not_lt.mp hnot) (cdf_nonneg μ t₀)
      set Z : Set ℝ := {x : ℝ | cdf μ x = 0}
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds (zero_lt_one' ℝ)))
      have hZ_bdd : BddAbove Z := ⟨M, fun x (hx : cdf μ x = 0) ↦
        le_of_not_gt fun hMx ↦ by linarith [hM x hMx.le]⟩
      set a := sSup Z
      have ha_zero : cdf μ a = 0 := (isClosed_singleton.preimage hcdf_μ).csSup_mem ⟨t₀, hμt₀⟩ hZ_bdd
      have hνa : 0 < cdf ν a := hνt₀.trans_le (monotone_cdf ν (le_csSup hZ_bdd hμt₀))
      have hab : a < a + 1 := lt_add_one a
      have hμb : 0 < cdf μ (a + 1) := lt_of_le_of_ne (cdf_nonneg μ _) fun hb0 ↦
        hab.not_ge (le_csSup hZ_bdd hb0.symm)
      have hev : ∀ᶠ x in 𝓝[>] a, cdf μ (a + 1) * cdf ν x ≤ cdf μ x * cdf ν (a + 1) := by
        filter_upwards [Ioo_mem_nhdsGT hab] with x hx
        exact hmul_on_S hx.2.le (lt_of_le_of_ne (cdf_nonneg μ x) fun hx0 ↦
          hx.1.not_ge (le_csSup hZ_bdd hx0.symm)) (hνa.trans_le (monotone_cdf ν hx.1.le))
      have hcontra := le_of_tendsto_of_tendsto
        (tendsto_const_nhds.mul (hcdf_ν.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
        ((hcdf_μ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const _) hev
      rw [ha_zero, zero_mul] at hcontra; exact (mul_pos hμb hνa).not_ge hcontra
    intro s t hst
    rcases (cdf_nonneg ν s).eq_or_lt with hνs0 | hνs_pos
    · rw [← hνs0, mul_zero]; exact mul_nonneg (cdf_nonneg μ s) (cdf_nonneg ν t)
    · exact hmul_on_S hst (hpos s hνs_pos) hνs_pos

/-- Likelihood-ratio dominance `IsLikelihoodRatioDominated f g` between densities with respect to
any common reference measure `ρ` implies reversed hazard rate ordering `RevHazardRateLe μ ν`. -/
theorem revHazardRateLe_of_isLikelihoodRatioDominated {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hν : ν = ρ.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hfm : AEMeasurable f ρ) (hgm : AEMeasurable g ρ)
    (hlr : IsLikelihoodRatioDominated f g) : RevHazardRateLe μ ν := by
  intro s t hst
  have hcross : μ (Set.Ioc s t) * ν (Set.Iic s) ≤ μ (Set.Iic s) * ν (Set.Ioc s t) := by
    rw [hμ, hν, withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Iic,
      withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ioc]
    calc (∫⁻ y in Set.Ioc s t, ENNReal.ofReal (f y) ∂ρ) *
            ∫⁻ x in Set.Iic s, ENNReal.ofReal (g x) ∂ρ
        = ∫⁻ x in Set.Iic s, ∫⁻ y in Set.Ioc s t,
            ENNReal.ofReal (f y) * ENNReal.ofReal (g x) ∂ρ ∂ρ := by
          rw [← lintegral_const_mul'' _ hgm.restrict.ennreal_ofReal]
          exact lintegral_congr fun x ↦ (lintegral_mul_const'' _ hfm.restrict.ennreal_ofReal).symm
      _ ≤ ∫⁻ x in Set.Iic s, ∫⁻ y in Set.Ioc s t,
            ENNReal.ofReal (f x) * ENNReal.ofReal (g y) ∂ρ ∂ρ :=
          setLIntegral_mono' measurableSet_Iic fun x hx ↦
            setLIntegral_mono' measurableSet_Ioc fun y hy ↦ by
              rw [← ENNReal.ofReal_mul (hlr.nonneg_left y),
                ← ENNReal.ofReal_mul (hlr.nonneg_left x)]
              exact ENNReal.ofReal_le_ofReal (hlr.mul_le_mul (hx.trans hy.1.le))
      _ = (∫⁻ x in Set.Iic s, ENNReal.ofReal (f x) ∂ρ) *
            ∫⁻ y in Set.Ioc s t, ENNReal.ofReal (g y) ∂ρ := by
          rw [lintegral_congr fun x ↦ lintegral_const_mul'' _ hgm.restrict.ennreal_ofReal]
          exact lintegral_mul_const'' _ hfm.restrict.ennreal_ofReal
  have hreal : μ.real (Set.Ioc s t) * ν.real (Set.Iic s) ≤
      μ.real (Set.Iic s) * ν.real (Set.Ioc s t) := by
    rw [measureReal_def, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hcross
  rw [← cdf_eq_real, ← cdf_eq_real, Measure.measureReal_Ioc_eq_cdf_sub μ hst,
    Measure.measureReal_Ioc_eq_cdf_sub ν hst] at hreal
  linarith

private lemma preimage_Iic_cases_of_monotone {ξ : ℝ → ℝ} (hcont : Continuous ξ)
    (hmono : Monotone ξ) (y : ℝ) :
    ξ ⁻¹' Set.Iic y = ∅ ∨ ξ ⁻¹' Set.Iic y = Set.univ ∨
      ∃ x, ξ ⁻¹' Set.Iic y = Set.Iic x := by
  set S : Set ℝ := ξ ⁻¹' Set.Iic y
  by_cases hne : S.Nonempty
  · by_cases huniv : S = Set.univ
    · exact Or.inr (Or.inl huniv)
    · obtain ⟨z, hz⟩ : ∃ z, z ∉ S := Set.nonempty_compl.mpr huniv
      have hbdd : BddAbove S := ⟨z, fun x (hx : ξ x ≤ y) ↦
        le_of_not_gt fun hzx ↦ hz ((hmono hzx.le).trans hx)⟩
      have hmem : sSup S ∈ S := (isClosed_Iic.preimage hcont).csSup_mem hne hbdd
      exact Or.inr (Or.inr ⟨sSup S, Set.ext fun x ↦
        ⟨fun hx ↦ le_csSup hbdd hx, fun hx ↦ (hmono hx).trans hmem⟩⟩)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- **Nanda--Shaked monotone pushforward invariance:** for any continuous strictly increasing map
`ξ : ℝ → ℝ` and real probability measures `μ, ν`, `RevHazardRateLe μ ν` implies
`RevHazardRateLe (μ.map ξ) (ν.map ξ)`. -/
theorem revHazardRateLe_map_of_strictMono {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ξ : ℝ → ℝ}
    (hcont : Continuous ξ) (hmono : StrictMono ξ) (h : RevHazardRateLe μ ν) :
    RevHazardRateLe (μ.map ξ) (ν.map ξ) := by
  intro s t hst
  rw [Measure.cdf_map μ ξ hcont.measurable.aemeasurable,
    Measure.cdf_map ν ξ hcont.measurable.aemeasurable,
    Measure.cdf_map μ ξ hcont.measurable.aemeasurable,
    Measure.cdf_map ν ξ hcont.measurable.aemeasurable]
  rcases preimage_Iic_cases_of_monotone hcont hmono.monotone s with hs_emp | hs_univ | ⟨xs, hxs⟩
  · simp [hs_emp]
  · rw [hs_univ, Set.eq_univ_of_subset (preimage_mono (Iic_subset_Iic.mpr hst)) hs_univ,
      probReal_univ, probReal_univ]
  · rcases preimage_Iic_cases_of_monotone hcont hmono.monotone t with ht_emp | ht_univ | ⟨xt, hxt⟩
    · have hsub : Set.Iic xs ⊆ (∅ : Set ℝ) := by
        rw [← hxs, ← ht_emp]; exact preimage_mono (Iic_subset_Iic.mpr hst)
      exact (Set.notMem_empty xs (hsub le_rfl)).elim
    · rw [ht_univ, hxs, probReal_univ, probReal_univ, ← cdf_eq_real, ← cdf_eq_real,
        one_mul, mul_one]
      exact cdf_le_of_revHazardRateLe h xs
    · have hx_le : xs ≤ xt := by
        have hsub : Set.Iic xs ⊆ Set.Iic xt := by
          rw [← hxs, ← hxt]; exact preimage_mono (Iic_subset_Iic.mpr hst)
        exact hsub le_rfl
      rw [hxs, hxt, ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real]
      exact h hx_le

end ReversedHazardOrder

/-! ### 5. Proportional reversed hazard rate (PRHR) power model (`propRevHazardMeasure`) -/

section PropRevHazardMeasure

/-- Proportional reversed hazard rate (PRHR) power model associated with a probability measure
$\mu$ and positive exponent $\tau > 0$: the Lebesgue--Stieltjes probability measure on `ℝ` with
cumulative distribution function $x \mapsto F_\mu(x)^\tau$ (defaulting to `0` when $\tau \le 0$ or
$\mu$ is not a probability measure). -/
noncomputable def propRevHazardMeasure (μ : Measure ℝ) (τ : ℝ) : Measure ℝ := by
  classical
  exact if h : IsProbabilityMeasure μ ∧ 0 < τ then
    ((isCdf_cdf μ).comp_isDistortionFun (isDistortionFun_rpow h.2)).toStieltjesFunction.measure
  else 0

/-- Definitional unfolding of `propRevHazardMeasure` for `[IsProbabilityMeasure μ]` and `0 < τ`. -/
theorem propRevHazardMeasure_def (μ : Measure ℝ) [hμ : IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : 0 < τ) :
    propRevHazardMeasure μ τ = ((isCdf_cdf μ).comp_isDistortionFun
      (isDistortionFun_rpow hτ)).toStieltjesFunction.measure := by
  classical
  unfold propRevHazardMeasure
  split_ifs with h
  · rfl
  · exact (h ⟨hμ, hτ⟩).elim

/-- At any nonpositive exponent `τ ≤ 0`, `propRevHazardMeasure μ τ` is the zero measure. -/
theorem propRevHazardMeasure_of_nonpos (μ : Measure ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    propRevHazardMeasure μ τ = 0 := by
  classical
  unfold propRevHazardMeasure
  split_ifs with h
  · exact (hτ.not_gt h.2).elim
  · rfl

/-- The PRHR power measure of the zero measure is zero for every exponent `τ`. -/
@[simp]
theorem propRevHazardMeasure_zero_left (τ : ℝ) : propRevHazardMeasure 0 τ = 0 := by
  classical
  unfold propRevHazardMeasure
  split_ifs with h
  · have hm := h.1.measure_univ; simp at hm
  · rfl

/-- For `[IsProbabilityMeasure μ]` and `0 < τ`, `propRevHazardMeasure μ τ` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_propRevHazardMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ : ℝ} (hτ : 0 < τ) : IsProbabilityMeasure (propRevHazardMeasure μ τ) := by
  rw [propRevHazardMeasure_def μ hτ]; exact IsCdf.isProbabilityMeasure_measure _

/-- Exact cumulative distribution function `cdf (propRevHazardMeasure μ τ) x = cdf μ x ^ τ` for
`[IsProbabilityMeasure μ]` and `0 < τ`. -/
@[simp]
theorem cdf_propRevHazardMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : 0 < τ) (x : ℝ) : cdf (propRevHazardMeasure μ τ) x = cdf μ x ^ τ := by
  rw [propRevHazardMeasure_def μ hτ]; exact congrFun (IsCdf.cdf_measure _) x

/-- At unit exponent `τ = 1`, `propRevHazardMeasure μ 1 = μ` for every probability measure `μ`. -/
@[simp]
theorem propRevHazardMeasure_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    propRevHazardMeasure μ 1 = μ := by
  let _ : IsProbabilityMeasure (propRevHazardMeasure μ 1) :=
    isProbabilityMeasure_propRevHazardMeasure one_pos
  exact Measure.eq_of_cdf _ _ (by ext x; simp [cdf_propRevHazardMeasure one_pos])

/-- Nonnegative-support preservation: if `μ (Set.Iio 0) = 0`, then
`propRevHazardMeasure μ τ (Set.Iio 0) = 0` for every `0 < τ`. -/
theorem propRevHazardMeasure_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : 0 < τ) (h0 : μ (Set.Iio 0) = 0) :
    propRevHazardMeasure μ τ (Set.Iio 0) = 0 := by
  let _ : IsProbabilityMeasure (propRevHazardMeasure μ τ) :=
    isProbabilityMeasure_propRevHazardMeasure hτ
  have hle : (propRevHazardMeasure μ τ).real (Set.Iio 0) ≤ 0 :=
    (Measure.measureReal_Iio_le_iff_forall_cdf_le _).mpr fun y hy ↦ by
      rw [cdf_propRevHazardMeasure hτ,
        Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ h0 hy, Real.zero_rpow hτ.ne']
  exact (measureReal_eq_zero_iff (μ := propRevHazardMeasure μ τ)).mp
    (le_antisymm hle measureReal_nonneg)

/-- Right support endpoint invariance: `rightEndpoint (propRevHazardMeasure μ τ) = rightEndpoint μ`
for `[IsProbabilityMeasure μ]` and `0 < τ`. -/
theorem rightEndpoint_propRevHazardMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : 0 < τ) : rightEndpoint (propRevHazardMeasure μ τ) = rightEndpoint μ := by
  rw [rightEndpoint_def, rightEndpoint_def]; congr 2; ext x
  simp only [mem_ofPred_eq, cdf_propRevHazardMeasure hτ]
  refine ⟨fun h ↦ lt_of_not_ge fun hge ↦ ?_, fun h ↦ Real.rpow_lt_one (cdf_nonneg μ x) h hτ⟩
  rw [le_antisymm (cdf_le_one μ x) hge, Real.one_rpow] at h; exact lt_irrefl 1 h

/-- Atomlessness preservation: if `μ` is an atomless probability measure and `0 < τ`, then
`propRevHazardMeasure μ τ` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_propRevHazardMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ : ℝ} (hτ : 0 < τ) :
    NullSingletonClass (propRevHazardMeasure μ τ) := by
  let _ : IsProbabilityMeasure (propRevHazardMeasure μ τ) :=
    isProbabilityMeasure_propRevHazardMeasure hτ
  have hcont : Continuous (cdf (propRevHazardMeasure μ τ)) := by
    rw [show (cdf (propRevHazardMeasure μ τ) : ℝ → ℝ) = fun x ↦ cdf μ x ^ τ from
      funext (cdf_propRevHazardMeasure hτ)]
    exact (Real.continuous_rpow_const hτ.le).comp (Measure.continuous_cdf_of_noAtoms μ)
  exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff _ x).mp hcont.continuousAt⟩

/-- Explicit Lebesgue density of the PRHR power measure: if `μ` has nonnegative `AEMeasurable`
Lebesgue density `f` and `0 < τ`, then `propRevHazardMeasure μ τ` has Lebesgue density
`x ↦ τ * cdf μ x ^ (τ - 1) * f x`. -/
theorem propRevHazardMeasure_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hnn : 0 ≤ᵐ[volume] f) (hfm : AEMeasurable f) {τ : ℝ} (hτ : 0 < τ) :
    propRevHazardMeasure μ τ =
      volume.withDensity fun x ↦ ENNReal.ofReal (τ * cdf μ x ^ (τ - 1) * f x) := by
  let _ : IsProbabilityMeasure (propRevHazardMeasure μ τ) :=
    isProbabilityMeasure_propRevHazardMeasure hτ
  let _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  have hcdf_cont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  let g : ℝ → ℝ := fun x ↦ τ * cdf μ x ^ (τ - 1) * f x
  let η : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hg_m : AEMeasurable g := by
    have hm : Measurable fun x ↦ τ * cdf μ x ^ (τ - 1) :=
      ((monotone_cdf μ).measurable.pow_const (τ - 1)).const_mul τ
    exact hm.aemeasurable.mul hfm
  have hg_nn : 0 ≤ᵐ[volume] g := hnn.mono fun x hx ↦
    mul_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (cdf_nonneg μ x) _)) hx
  have hZ_null : ∀ {s : Set ℝ}, MeasurableSet s → μ s = 0 → η s = 0 := fun {s} hs hμs ↦ by
    rw [hμ, withDensity_apply _ hs, lintegral_eq_zero_iff' hfm.restrict.ennreal_ofReal] at hμs
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hg_m.restrict.ennreal_ofReal]
    filter_upwards [hμs, ae_restrict_of_ae hnn] with x hx0 hfx
    simp [g, le_antisymm (ENNReal.ofReal_eq_zero.mp hx0) hfx]
  have hIoc_pos : ∀ {a b : ℝ}, a ≤ b → 0 < cdf μ a →
      η (Set.Ioc a b) = ENNReal.ofReal (cdf μ b ^ τ - cdf μ a ^ τ) := fun {a b} hab ha_pos ↦ by
    have hF_pos : ∀ x ∈ Set.uIcc a b, 0 < cdf μ x :=
      fun x hx ↦ ha_pos.trans_le (monotone_cdf μ ((Set.uIcc_of_le hab ▸ hx).1))
    have hac_pow : AbsolutelyContinuousOnInterval (fun x ↦ cdf μ x ^ τ) a b :=
      (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
        hμ hfm hnn a b).comp_of_contDiffAt (φ := fun u : ℝ ↦ u ^ τ)
        fun _ ⟨x, hx, hxu⟩ ↦ Real.contDiffAt_rpow_const_of_ne (hxu ▸ (hF_pos x hx).ne')
    have hderiv_ae : ∀ᵐ x, x ∈ Set.uIoc a b → HasDerivAt (fun z ↦ cdf μ z ^ τ) (g x) x := by
      filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn]
        with x hx hmem
      simpa [g, mul_comm, mul_left_comm, mul_assoc] using
        hx.rpow_const (Or.inl (hF_pos x (Set.uIoc_subset_uIcc hmem)).ne')
    have hint : IntegrableOn g (Set.Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        (hac_pow.intervalIntegrable_of_ae_hasDerivAt hderiv_ae)
    have hftc := hac_pow.integral_eq_sub_of_ae_hasDerivAt hderiv_ae
    rw [intervalIntegral.integral_of_le hab] at hftc
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_ae hg_nn), hftc]
  have h_exhaust : ∀ {x : ℝ} (sn : ℕ → ℝ), Antitone sn → (∀ n, sn n < x) →
      (∀ n, 0 < cdf μ (sn n)) → Tendsto (fun n ↦ cdf μ (sn n)) atTop (𝓝 0) →
      η (⋃ n : ℕ, Set.Ioc (sn n) x) = ENNReal.ofReal (cdf μ x ^ τ) := by
    intro x sn hanti hlt hpos hlim0
    have hmono : Monotone (fun n ↦ Set.Ioc (sn n) x) :=
      fun _ _ hmn ↦ Set.Ioc_subset_Ioc_left (hanti hmn)
    have hstep : ∀ n, η (Set.Ioc (sn n) x) = ENNReal.ofReal (cdf μ x ^ τ - cdf μ (sn n) ^ τ) :=
      fun n ↦ hIoc_pos (hlt n).le (hpos n)
    have hlim_val : Tendsto (fun n ↦ η (Set.Ioc (sn n) x)) atTop
        (𝓝 (ENNReal.ofReal (cdf μ x ^ τ))) := by
      simp_rw [hstep]
      exact ENNReal.tendsto_ofReal
        (by simpa using tendsto_const_nhds.sub (Tendsto.rpow_const_nhds_zero hlim0 hτ))
    rw [hmono.measure_iUnion]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hmn ↦ measure_mono (hmono hmn)) hlim_val
  have hIic : ∀ x : ℝ, η (Set.Iic x) = propRevHazardMeasure μ τ (Set.Iic x) := fun x ↦ by
    rw [← ofReal_cdf (propRevHazardMeasure μ τ) x, cdf_propRevHazardMeasure hτ]
    rcases (cdf_nonneg μ x).eq_or_lt with hx0 | hx_pos
    · rw [← hx0, Real.zero_rpow hτ.ne', ENNReal.ofReal_zero]
      exact hZ_null measurableSet_Iic (by rw [← ofReal_cdf μ x, ← hx0, ENNReal.ofReal_zero])
    · by_cases hZ : ∃ z, cdf μ z = 0
      · obtain ⟨z₀, hz₀⟩ := hZ
        set Z : Set ℝ := {z : ℝ | cdf μ z = 0}
        obtain ⟨M, hM⟩ := eventually_atTop.mp
          ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds (zero_lt_one' ℝ)))
        have hZ_bdd : BddAbove Z := ⟨M, fun z (hz : cdf μ z = 0) ↦
          le_of_not_gt fun hMz ↦ by linarith [hM z hMz.le]⟩
        set c := sSup Z
        have hc0 : cdf μ c = 0 := (isClosed_singleton.preimage hcdf_cont).csSup_mem ⟨z₀, hz₀⟩ hZ_bdd
        have hcx : c < x := lt_of_le_of_ne (le_of_not_gt fun hxc ↦
          hx_pos.not_ge ((monotone_cdf μ hxc.le).trans hc0.le)) fun h_eq ↦ by
          rw [h_eq] at hc0; exact hx_pos.ne' hc0
        rw [← Set.Iic_union_Ioc_eq_Iic hcx.le,
          measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
          hZ_null measurableSet_Iic (by rw [← ofReal_cdf μ c, hc0, ENNReal.ofReal_zero]), zero_add]
        let cn : ℕ → ℝ := fun n ↦ c + (x - c) / (2 : ℝ) ^ (n + 1)
        have hcn_gt : ∀ n, c < cn n := fun n ↦
          lt_add_of_pos_right c (div_pos (sub_pos.mpr hcx) (by positivity))
        have hcn_lim : Tendsto cn atTop (𝓝 c) := by
          have h0 : Tendsto (fun n : ℕ ↦ (x - c) * (2⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))
          simpa [cn, div_eq_mul_inv, inv_pow] using tendsto_const_nhds.add h0
        have hiUnion : (⋃ n : ℕ, Set.Ioc (cn n) x) = Set.Ioc c x := Set.ext fun y ↦ by
          simp only [mem_iUnion, mem_Ioc]
          refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨(hcn_gt n).trans h1, h2⟩, fun ⟨hcy, hyx⟩ ↦ ?_⟩
          obtain ⟨n, hn⟩ := (hcn_lim.eventually (eventually_lt_nhds hcy)).exists
          exact ⟨n, hn, hyx⟩
        rw [← hiUnion]
        refine h_exhaust cn (fun _ _ hmn ↦ by dsimp only [cn]; gcongr; norm_num) (fun n ↦ ?_)
          (fun n ↦ lt_of_le_of_ne (cdf_nonneg μ _) fun h0n ↦
            (hcn_gt n).not_ge (le_csSup hZ_bdd h0n.symm))
          (hc0 ▸ hcdf_cont.continuousAt.tendsto.comp hcn_lim)
        have hdiv := div_lt_self (sub_pos.mpr hcx)
          (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : n + 1 ≠ 0))
        dsimp only [cn]; linarith
      · push Not at hZ
        let an : ℕ → ℝ := fun n ↦ x - (n : ℝ) - 1
        have hiUnion : (⋃ n : ℕ, Set.Ioc (an n) x) = Set.Iic x := Set.ext fun y ↦ by
          simp only [mem_iUnion, mem_Ioc, mem_Iic]
          refine ⟨fun ⟨_, _, hyx⟩ ↦ hyx, fun hyx ↦ ?_⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (x - y); exact ⟨n, by dsimp only [an]; linarith, hyx⟩
        have han_bot : Tendsto an atTop atBot := tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr <|
          let ⟨N, hN⟩ := exists_nat_ge (x - B)
          ⟨N, fun n hn ↦ by dsimp only [an]; linarith [Nat.cast_le (α := ℝ).mpr hn]⟩
        rw [← hiUnion]
        exact h_exhaust an
          (fun _ _ hmn ↦ by dsimp only [an]; linarith [Nat.cast_le (α := ℝ).mpr hmn])
          (fun n ↦ by dsimp only [an]; linarith [Nat.cast_nonneg (α := ℝ) n])
          (fun n ↦ lt_of_le_of_ne (cdf_nonneg μ _) (hZ _).symm)
          ((tendsto_cdf_atBot μ).comp han_bot)
  have huniv : η Set.univ = 1 := by
    have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨⌈y⌉₊, Nat.le_ceil y⟩
    have hmono_Iic : Monotone (fun n : ℕ ↦ Set.Iic (n : ℝ)) :=
      fun m n hmn ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)
    rw [← hunion, hmono_Iic.measure_iUnion]
    simp_rw [hIic]
    rw [← hmono_Iic.measure_iUnion, hunion, measure_univ]
  let _ : IsProbabilityMeasure η := ⟨huniv⟩
  exact Measure.eq_of_cdf _ _ (by ext x; rw [cdf_eq_real, cdf_eq_real, measureReal_def,
    measureReal_def, hIic x])

/-- Preservation of `IsDRHR` under the PRHR power transform `propRevHazardMeasure μ τ` (`0 < τ`). -/
theorem isDRHR_propRevHazardMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsDRHR μ]
    {τ : ℝ} (hτ : 0 < τ) : IsDRHR (propRevHazardMeasure μ τ) := by
  rw [isDRHR_iff]; intro s t δ hst hδ
  simp only [cdf_propRevHazardMeasure hτ]
  rw [← Real.mul_rpow (cdf_nonneg μ (t + δ)) (cdf_nonneg μ s),
    ← Real.mul_rpow (cdf_nonneg μ (s + δ)) (cdf_nonneg μ t)]
  exact Real.rpow_le_rpow (mul_nonneg (cdf_nonneg μ (t + δ)) (cdf_nonneg μ s))
    (cdf_add_mul_le_of_isDRHR μ hst hδ) hτ.le

/-- Monotonicity of `propRevHazardMeasure` in `RevHazardRateLe` with respect to the exponent:
for `0 < τ₁ ≤ τ₂`, `RevHazardRateLe (propRevHazardMeasure μ τ₁) (propRevHazardMeasure μ τ₂)`. -/
theorem revHazardRateLe_propRevHazardMeasure_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    RevHazardRateLe (propRevHazardMeasure μ τ₁) (propRevHazardMeasure μ τ₂) := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
  intro s t hst
  rw [cdf_propRevHazardMeasure hτ₁, cdf_propRevHazardMeasure hτ₂,
    cdf_propRevHazardMeasure hτ₁, cdf_propRevHazardMeasure hτ₂]
  rcases (cdf_nonneg μ s).eq_or_lt with hs0 | hs_pos
  · rw [← hs0, Real.zero_rpow hτ₂.ne', Real.zero_rpow hτ₁.ne', mul_zero, zero_mul]
  · have ht_pos : 0 < cdf μ t := hs_pos.trans_le (monotone_cdf μ hst)
    rw [show cdf μ s ^ τ₂ = cdf μ s ^ τ₁ * cdf μ s ^ (τ₂ - τ₁) by
        rw [← Real.rpow_add hs_pos, add_sub_cancel],
      show cdf μ t ^ τ₂ = cdf μ t ^ τ₁ * cdf μ t ^ (τ₂ - τ₁) by
        rw [← Real.rpow_add ht_pos, add_sub_cancel]]
    have hpow_le : cdf μ s ^ (τ₂ - τ₁) ≤ cdf μ t ^ (τ₂ - τ₁) :=
      Real.rpow_le_rpow hs_pos.le (monotone_cdf μ hst) (sub_nonneg.mpr hτ)
    have hpos_prod : 0 ≤ cdf μ t ^ τ₁ * cdf μ s ^ τ₁ :=
      mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg hs_pos.le _)
    calc cdf μ t ^ τ₁ * (cdf μ s ^ τ₁ * cdf μ s ^ (τ₂ - τ₁))
        = (cdf μ t ^ τ₁ * cdf μ s ^ τ₁) * cdf μ s ^ (τ₂ - τ₁) := by ring
      _ ≤ (cdf μ t ^ τ₁ * cdf μ s ^ τ₁) * cdf μ t ^ (τ₂ - τ₁) :=
          mul_le_mul_of_nonneg_left hpow_le hpos_prod
      _ = cdf μ s ^ τ₁ * (cdf μ t ^ τ₁ * cdf μ t ^ (τ₂ - τ₁)) := by ring

/-- Identification of the i.i.d. sample maximum order statistic `orderStatistic ⟨n - 1, _⟩` with
`propRevHazardMeasure μ (n : ℝ)` for every `1 ≤ n`. -/
theorem map_max_pi_eq_propRevHazardMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ TauCeti.orderStatistic ⟨n - 1, by omega⟩ x) =
      propRevHazardMeasure μ (n : ℝ) := by
  rcases n with _ | m
  · omega
  · have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    let _ : IsProbabilityMeasure (propRevHazardMeasure μ ((m + 1 : ℕ) : ℝ)) :=
      isProbabilityMeasure_propRevHazardMeasure hn_pos
    have hmeas : Measurable (fun x : Fin (m + 1) → ℝ ↦
        TauCeti.orderStatistic ⟨(m + 1) - 1, by omega⟩ x) := TauCeti.measurable_orderStatistic _
    let _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin (m + 1) ↦ μ).map
        (fun x ↦ TauCeti.orderStatistic ⟨(m + 1) - 1, by omega⟩ x)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
    have hlast : (fun x : Fin (m + 1) → ℝ ↦ TauCeti.orderStatistic ⟨(m + 1) - 1, by omega⟩ x) =
        fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i := by
      ext x
      have hidx : (⟨(m + 1) - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
      rw [hidx, TauCeti.orderStatistic_last]
    refine Measure.eq_of_cdf _ _ ?_
    ext t
    rw [hlast]
    have hi : iIndepFun (fun i (y : Fin (m + 1) → ℝ) ↦ y i)
        (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hmax_cdf := TauCeti.Probability.cdf_max_iid hi
      (fun i ↦ (measurePreserving_eval (fun _ : Fin (m + 1) ↦ μ) i).hasLaw) t
    rw [cdf_propRevHazardMeasure hn_pos, Real.rpow_natCast]
    simp

end PropRevHazardMeasure

end ProbabilityTheory
