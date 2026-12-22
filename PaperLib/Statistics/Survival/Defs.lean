module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Relations
public import TauCeti.Probability.StochasticOrder.Basic
public import TauCeti.Probability.StochasticOrder.Conditional
public import TauCeti.Probability.StochasticOrder.Coupling
public import TauCeti.Probability.StochasticOrder.Density
public import TauCeti.Probability.StochasticOrder.Dispersive
public import TauCeti.Probability.StochasticOrder.HazardRate
public import TauCeti.Probability.StochasticOrder.Integral
public import TauCeti.Probability.StochasticOrder.LikelihoodRatio
public import TauCeti.Probability.StochasticOrder.Mixture
public import TauCeti.Probability.StochasticOrder.Sequential
public import TauCeti.Probability.StochasticOrder.UpperSets
public import TauCeti.Probability.StochasticOrder.WeakLimit

import TauCeti.Probability.Distributions.Minimum

/-!
# Survival Functions, Cumulative Hazards, Mean Residual Life, and Aging Classes

Foundational survival-analysis functionals (`survivalFun`, `cumHazardFun`, `rmst`,
`meanResidualLife`) and nonparametric aging classes (`IsNBU`, `IsNWU`) for real measures on `ℝ`,
built on `ProbabilityTheory.cdf` and `TauCeti`'s hazard, stochastic-order, and extrema APIs.

## Main declarations

- `ProbabilityTheory.survivalFun`, `ProbabilityTheory.cumHazardFun`: survival and cumulative hazard.
- `ProbabilityTheory.rmst`, `ProbabilityTheory.meanResidualLife`: RMST and mean residual life.
- `ProbabilityTheory.IsNBU`, `ProbabilityTheory.IsNWU`: NBU and NWU aging classes on `Measure ℝ`.
- `ProbabilityTheory.twoExpMixture`: two-rate exponential mixture (`IsNWU` and `¬ IsNBU`).

## References

* Aida Calviño, *Inference for a Step-Stress Model With Type-II and Progressive Type-II
  Censoring and Lognormally Distributed Lifetimes*, arXiv:2005.06860 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Core definitions and elementary evaluations -/

section CoreDefs
/-- The survival function $S_\mu(t) = 1 - F_\mu(t)$ of a real measure $\mu$. -/
noncomputable def survivalFun (μ : Measure ℝ) (t : ℝ) : ℝ := 1 - cdf μ t

/-- Definitional expansion of `survivalFun`. -/
theorem survivalFun_def (μ : Measure ℝ) (t : ℝ) : survivalFun μ t = 1 - cdf μ t := by rfl

/-- Survival function of the zero measure, equal to `0` on `[0, ∞)` and `1` on `(-∞, 0)`. -/
@[simp, grind =]
theorem survivalFun_zero (t : ℝ) : survivalFun (0 : Measure ℝ) t = if 0 ≤ t then 0 else 1 := by
  rw [survivalFun_def, cdf_zero]; split_ifs <;> norm_num

/-- Survival function of a Dirac mass at `a`, equal to `1` for `t < a` and `0` for `a ≤ t`. -/
@[simp]
theorem survivalFun_dirac (a t : ℝ) :
    survivalFun (Measure.dirac a) t = if t < a then 1 else 0 := by
  rw [survivalFun_def, cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : t < a
  · rw [ite_eq_left h, Set.indicator_of_notMem (by simp [not_le.mpr h]), ENNReal.toReal_zero,
      sub_zero]
  · rw [ite_eq_right h, Set.indicator_of_mem (by simp [not_lt.mp h]), Pi.one_apply,
      ENNReal.toReal_one, sub_self]

/-- Cumulative hazard $\Lambda_\mu(t) = -\log S_\mu(t)$ (equal to `0` when $S_\mu(t) = 0$). -/
noncomputable def cumHazardFun (μ : Measure ℝ) (t : ℝ) : ℝ := -Real.log (survivalFun μ t)

/-- Definitional expansion of `cumHazardFun`. -/
theorem cumHazardFun_def (μ : Measure ℝ) (t : ℝ) :
    cumHazardFun μ t = -Real.log (survivalFun μ t) := by rfl

/-- At any point of unit survival, the cumulative hazard vanishes. -/
theorem cumHazardFun_of_survivalFun_eq_one {μ : Measure ℝ} {t : ℝ} (ht : survivalFun μ t = 1) :
    cumHazardFun μ t = 0 := by simp [cumHazardFun_def, ht]

/-- At any point of zero survival, `cumHazardFun` evaluates to `0` by totalization of `Real.log`. -/
theorem cumHazardFun_of_survivalFun_eq_zero {μ : Measure ℝ} {t : ℝ} (ht : survivalFun μ t = 0) :
    cumHazardFun μ t = 0 := by simp [cumHazardFun_def, ht]

/-- Totalized cumulative hazard of a Dirac point mass vanishes everywhere on `ℝ`. -/
@[simp]
theorem cumHazardFun_dirac (a t : ℝ) : cumHazardFun (Measure.dirac a) t = 0 := by
  rw [cumHazardFun_def, survivalFun_dirac]; split_ifs <;> simp

/-- Restricted mean survival time $\int_{(0, \tau]} S_\mu(t)\,\mathrm{d}t$ up to horizon $\tau$. -/
noncomputable def rmst (μ : Measure ℝ) (τ : ℝ) : ℝ := ∫ t in Set.Ioc 0 τ, survivalFun μ t

/-- Definitional expansion of `rmst`. -/
theorem rmst_def (μ : Measure ℝ) (τ : ℝ) : rmst μ τ = ∫ t in Set.Ioc 0 τ, survivalFun μ t := by rfl

/-- At any nonpositive horizon `τ ≤ 0`, `(0, τ]` is empty and `rmst` vanishes. -/
theorem rmst_of_nonpos {μ : Measure ℝ} {τ : ℝ} (hτ : τ ≤ 0) : rmst μ τ = 0 := by
  rw [rmst_def, Set.Ioc_eq_empty (not_lt.mpr hτ), setIntegral_empty]

/-- Restricted mean survival time vanishes at horizon `0`. -/
@[simp, grind =]
theorem rmst_zero (μ : Measure ℝ) : rmst μ 0 = 0 := rmst_of_nonpos le_rfl

/-- Mean residual life $m_\mu(t) = (\int_{(t, \infty)} S_\mu(u)\,\mathrm{d}u) / S_\mu(t)$. -/
noncomputable def meanResidualLife (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ u in Set.Ioi t, survivalFun μ u) / survivalFun μ t

/-- Definitional expansion of `meanResidualLife`. -/
theorem meanResidualLife_def (μ : Measure ℝ) (t : ℝ) :
    meanResidualLife μ t = (∫ u in Set.Ioi t, survivalFun μ u) / survivalFun μ t := by rfl

/-- Where survival vanishes, `meanResidualLife` evaluates to `0` by totalized division by zero. -/
theorem meanResidualLife_of_survivalFun_eq_zero {μ : Measure ℝ} {t : ℝ}
    (ht : survivalFun μ t = 0) : meanResidualLife μ t = 0 := by simp [meanResidualLife_def, ht]
end CoreDefs

/-! ### Analytic, jump, determination, and stochastic-order properties -/

section GeneralMeasure
/-- The survival function of any real measure is antitone. -/
theorem antitone_survivalFun (μ : Measure ℝ) : Antitone (survivalFun μ) :=
  fun _ _ h ↦ sub_le_sub_left (monotone_cdf μ h) 1

/-- The survival function of any real measure is Borel measurable. -/
@[fun_prop]
theorem measurable_survivalFun (μ : Measure ℝ) : Measurable (survivalFun μ) :=
  (antitone_survivalFun μ).measurable

/-- The survival function is everywhere nonnegative. -/
theorem survivalFun_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ survivalFun μ t :=
  sub_nonneg.mpr (cdf_le_one μ t)

/-- The survival function is everywhere bounded above by `1`. -/
theorem survivalFun_le_one (μ : Measure ℝ) (t : ℝ) : survivalFun μ t ≤ 1 :=
  sub_le_self 1 (cdf_nonneg μ t)

/-- Survival at `t` is strictly positive if and only if `cdf μ t < 1`. -/
theorem survivalFun_pos_iff_cdf_lt_one {μ : Measure ℝ} {t : ℝ} :
    0 < survivalFun μ t ↔ cdf μ t < 1 := sub_pos

/-- The survival function is right-continuous at every point `t : ℝ`. -/
theorem rightContinuous_survivalFun (μ : Measure ℝ) (t : ℝ) :
    ContinuousWithinAt (survivalFun μ) (Set.Ici t) t :=
  continuousWithinAt_const.sub ((cdf μ).right_continuous t)

/-- As $t \to -\infty$, the survival function tends to `1`. -/
theorem tendsto_survivalFun_atBot (μ : Measure ℝ) : Tendsto (survivalFun μ) atBot (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atBot μ); rwa [sub_zero] at h

/-- As $t \to +\infty$, the survival function tends to `0`. -/
theorem tendsto_survivalFun_atTop (μ : Measure ℝ) : Tendsto (survivalFun μ) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop μ); rwa [sub_self] at h

/-- The cumulative hazard function is everywhere nonnegative. -/
theorem cumHazardFun_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ cumHazardFun μ t :=
  neg_nonneg.mpr (Real.log_nonpos (survivalFun_nonneg μ t) (survivalFun_le_one μ t))

/-- The cumulative hazard function is monotone on `{t | 0 < survivalFun μ t}`. -/
theorem monotoneOn_cumHazardFun (μ : Measure ℝ) :
    MonotoneOn (cumHazardFun μ) {t | 0 < survivalFun μ t} :=
  fun _ _ _ ht hst ↦ neg_le_neg (Real.log_le_log ht (antitone_survivalFun μ hst))

/-- Wherever survival is strictly positive, $S_\mu(t) = \exp(-\Lambda_\mu(t))$. -/
theorem survivalFun_eq_exp_neg_cumHazardFun {μ : Measure ℝ} {t : ℝ} (ht : 0 < survivalFun μ t) :
    survivalFun μ t = Real.exp (-cumHazardFun μ t) := by
  rw [cumHazardFun_def, neg_neg, Real.exp_log ht]
end GeneralMeasure

section ProbabilityMeasure
/-- For a probability measure `μ`, `survivalFun μ t` equals `μ.real (Set.Ioi t)`. -/
theorem survivalFun_eq_measureReal_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    survivalFun μ t = μ.real (Set.Ioi t) :=
  (Measure.measureReal_Ioi_eq_one_sub_cdf μ t).symm

/-- Approaching `t` strictly from the left, `survivalFun μ` tends to `μ.real (Set.Ici t)`. -/
theorem tendsto_survivalFun_nhdsLT (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Tendsto (survivalFun μ) (𝓝[<] t) (𝓝 (μ.real (Set.Ici t))) := by
  have hlim : 1 - leftLim (cdf μ) t = μ.real (Set.Ici t) := by
    rw [Measure.leftLim_cdf, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  rw [← hlim]; exact tendsto_const_nhds.sub ((cdf μ).mono.tendsto_leftLim t)

/-- The left limit of `survivalFun μ` at `t` equals `μ.real (Set.Ici t)`. -/
theorem leftLim_survivalFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    leftLim (survivalFun μ) t = μ.real (Set.Ici t) :=
  leftLim_eq_of_tendsto (tendsto_survivalFun_nhdsLT μ t)

/-- The singleton mass `μ.real {t}` equals `μ.real (Set.Ici t) - survivalFun μ t`. -/
theorem measureReal_singleton_eq_sub_survivalFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) : μ.real {t} = μ.real (Set.Ici t) - survivalFun μ t := by
  have hdiff : ({t} : Set ℝ) = Set.Ici t \ Set.Ioi t := by ext x; simp [le_antisymm_iff]
  rw [hdiff, measureReal_sdiff Set.Ioi_subset_Ici_self measurableSet_Ioi,
    survivalFun_eq_measureReal_Ioi]

/-- `survivalFun μ` is continuous at `t` if and only if `μ {t} = 0`. -/
theorem continuousAt_survivalFun_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ContinuousAt (survivalFun μ) t ↔ μ {t} = 0 := by
  rw [← Measure.continuousAt_cdf_iff μ t]
  refine ⟨fun h ↦ ?_, fun h ↦ continuousAt_const.sub h⟩
  have hcdf : (cdf μ : ℝ → ℝ) = fun s ↦ 1 - survivalFun μ s := by
    ext s; rw [survivalFun_def, sub_sub_cancel]
  rw [hcdf]; exact continuousAt_const.sub h

/-- For an atomless real probability measure, `survivalFun μ` is continuous on `ℝ`. -/
theorem continuous_survivalFun_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (survivalFun μ) :=
  continuous_const.sub (Measure.continuous_cdf_of_noAtoms μ)

/-- A probability measure assigning zero mass to `(-∞, c]` has unit survival at `c`. -/
theorem survivalFun_eq_one_of_measure_Iic_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : μ (Set.Iic c) = 0) : survivalFun μ c = 1 := by
  rw [survivalFun_def, cdf_eq_real, measureReal_def, hc, ENNReal.toReal_zero, sub_zero]

/-- An atomless probability law carried by `[0, ∞)` has survival probability `1` at `0`. -/
theorem survivalFun_zero_eq_one_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) : survivalFun μ 0 = 1 :=
  TauCeti.Probability.one_sub_cdf_zero_eq_one h0

/-- An atomless probability law carried by `[0, ∞)` has cumulative hazard `0` at `0`. -/
theorem cumHazardFun_zero_eq_zero_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0) : cumHazardFun μ 0 = 0 :=
  cumHazardFun_of_survivalFun_eq_one (survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0)

/-- Two real probability measures are equal if and only if their survival functions agree. -/
theorem survivalFun_eq_iff (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∀ t, survivalFun μ t = survivalFun ν t) ↔ μ = ν := by
  rw [← Measure.cdf_eq_iff μ ν, StieltjesFunction.ext_iff]
  exact forall_congr' fun t ↦ by rw [survivalFun_def, survivalFun_def, sub_right_inj]

/-- Strassen coupling characterization of first-order stochastic dominance via `survivalFun`. -/
theorem exists_isCoupling_ae_fst_le_snd_iff_survivalFun_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (ℝ × ℝ), TauCeti.IsCoupling π μ ν ∧ ∀ᵐ z ∂π, z.1 ≤ z.2) ↔
      ∀ t, survivalFun μ t ≤ survivalFun ν t := by
  rw [Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν]
  exact forall_congr' fun t ↦ by rw [survivalFun_def, survivalFun_def, sub_le_sub_iff_left]
end ProbabilityMeasure

/-! ### Hazard reconstruction, independent minima, and exponential closed forms -/

section HazardAndMinima
/-- Derivative `d / survivalFun μ t` of `cumHazardFun μ` where `cdf μ` has derivative `d`. -/
theorem hasDerivAt_cumHazardFun {μ : Measure ℝ} {t d : ℝ} (hd : HasDerivAt (cdf μ) d t)
    (ht : 0 < survivalFun μ t) : HasDerivAt (cumHazardFun μ) (d / survivalFun μ t) t :=
  TauCeti.Probability.hasDerivAt_neg_log_one_sub_cdf hd (survivalFun_pos_iff_cdf_lt_one.mp ht)

/-- Interval integrability of the hazard ratio `f / survivalFun μ` on `a..x`. -/
theorem intervalIntegrable_div_survivalFun {μ : Measure ℝ} {f : ℝ → ℝ} {a x : ℝ}
    (hS : ∀ t ∈ Set.uIcc a x, 0 < survivalFun μ t)
    (hf : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt (cdf μ) (f t) t) :
    IntervalIntegrable (fun t ↦ f t / survivalFun μ t) volume a x :=
  TauCeti.Probability.intervalIntegrable_div_one_sub_cdf
    (fun t ht ↦ survivalFun_pos_iff_cdf_lt_one.mp (hS t ht)) hf

/-- Exponential hazard reconstruction of `survivalFun` across an interval of positive survival. -/
theorem survivalFun_eq_mul_exp_neg_integral {μ : Measure ℝ} {f : ℝ → ℝ} {a x : ℝ}
    (hac : AbsolutelyContinuousOnInterval (cdf μ) a x)
    (hS : ∀ t ∈ Set.uIcc a x, 0 < survivalFun μ t)
    (hf : ∀ᵐ t, t ∈ Set.uIoc a x → HasDerivAt (cdf μ) (f t) t) :
    survivalFun μ x = survivalFun μ a * Real.exp (-∫ t in a..x, f t / survivalFun μ t) :=
  TauCeti.Probability.one_sub_cdf_eq_mul_exp_neg_integral hac
    (fun t ht ↦ survivalFun_pos_iff_cdf_lt_one.mp (hS t ht)) hf

/-- Density hazard reconstruction of `survivalFun` on `[0, ∞)` where survival is positive. -/
theorem survivalFun_eq_exp_neg_integral_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {x : ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0)
    (hSx : 0 < survivalFun μ x) :
    survivalFun μ x = Real.exp (-∫ t in (0 : ℝ)..x, f t / survivalFun μ t) :=
  TauCeti.Probability.one_sub_cdf_eq_exp_neg_integral_of_eq_withDensity hμ hfm hnn h0
    (survivalFun_pos_iff_cdf_lt_one.mp hSx)

/-- Integral representation of `cumHazardFun` on `[0, ∞)` for a law with density `f`. -/
theorem cumHazardFun_eq_integral_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {x : ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0)
    (hSx : 0 < survivalFun μ x) :
    cumHazardFun μ x = ∫ t in (0 : ℝ)..x, f t / survivalFun μ t :=
  (TauCeti.Probability.integral_div_one_sub_cdf_of_eq_withDensity hμ hfm hnn h0
    (survivalFun_pos_iff_cdf_lt_one.mp hSx)).symm

/-- Survival function of the minimum of a nonempty finite independent family. -/
theorem survivalFun_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) (t : ℝ) :
    survivalFun (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) t =
      ∏ i, survivalFun (μ i) t := by
  rw [survivalFun_def, TauCeti.Probability.cdf_min_indep hindep hlaw, sub_sub_cancel]; rfl

/-- Cumulative hazard of an independent finite minimum where all marginal survivals are positive. -/
theorem cumHazardFun_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) {t : ℝ}
    (hS : ∀ i, 0 < survivalFun (μ i) t) :
    cumHazardFun (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) t =
      ∑ i, cumHazardFun (μ i) t :=
  TauCeti.Probability.neg_log_one_sub_cdf_min_indep hindep hlaw
    (fun i ↦ survivalFun_pos_iff_cdf_lt_one.mp (hS i))

/-- Below zero, a positive-rate exponential law has unit survival probability. -/
theorem survivalFun_expMeasure_of_neg {r t : ℝ} (hr : 0 < r) (ht : t < 0) :
    survivalFun (expMeasure r) t = 1 := by
  rw [survivalFun_def, cdf_expMeasure_eq hr, ite_eq_right (not_le.mpr ht), sub_zero]

/-- On `[0, ∞)`, a positive-rate exponential law has survival probability $\exp(-r t)$. -/
theorem survivalFun_expMeasure_of_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    survivalFun (expMeasure r) t = Real.exp (-r * t) := by
  rw [survivalFun_def, cdf_expMeasure_eq hr, ite_eq_left ht, neg_mul, sub_sub_cancel]

/-- A positive-rate exponential law has strictly positive survival at every finite point. -/
theorem survivalFun_expMeasure_pos {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < survivalFun (expMeasure r) t :=
  survivalFun_pos_iff_cdf_lt_one.mpr (TauCeti.Probability.cdf_expMeasure_lt_one hr t)

/-- Below zero, the cumulative hazard of a positive-rate exponential law vanishes. -/
theorem cumHazardFun_expMeasure_of_neg {r t : ℝ} (hr : 0 < r) (ht : t < 0) :
    cumHazardFun (expMeasure r) t = 0 :=
  cumHazardFun_of_survivalFun_eq_one (survivalFun_expMeasure_of_neg hr ht)

/-- On `[0, ∞)`, the cumulative hazard of a positive-rate exponential law is $r t$. -/
theorem cumHazardFun_expMeasure_of_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    cumHazardFun (expMeasure r) t = r * t := by
  rw [cumHazardFun_def, survivalFun_expMeasure_of_nonneg hr ht, Real.log_exp]; ring

/-- Cauchy functional equation for `survivalFun (expMeasure r)` on `[0, ∞)`. -/
theorem survivalFun_expMeasure_add {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survivalFun (expMeasure r) (s + t) =
      survivalFun (expMeasure r) s * survivalFun (expMeasure r) t := by
  rw [survivalFun_expMeasure_of_nonneg hr (add_nonneg hs ht),
    survivalFun_expMeasure_of_nonneg hr hs, survivalFun_expMeasure_of_nonneg hr ht, ← Real.exp_add]
  congr 1; ring
end HazardAndMinima

/-! ### Restricted mean survival time and mean residual life -/

section RMSTAndMRL
private lemma ae_nonneg_of_measure_Iio_zero_eq_zero {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; convert h0 using 2; ext x; simp

private lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt)

private theorem setLIntegral_Ioi_shift (g : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ u in Set.Ioi t, g u = ∫⁻ v in Set.Ioi (0 : ℝ), g (t + v) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self
      (fun v ↦ (Set.Ioi (0 : ℝ)).indicator (fun v ↦ g (t + v)) v) (-t)]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Set.Ioi t
  · have hu0 : -t + u ∈ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu0, add_neg_cancel_left]
  · have hu0 : -t + u ∉ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hu ⊢; linarith
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu0]

private theorem setIntegral_survivalFun_Ioi_shift (μ : Measure ℝ) (t : ℝ) :
    ∫ u in Set.Ioi t, survivalFun μ u = ∫ v in Set.Ioi (0 : ℝ), survivalFun μ (t + v) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self
      (fun v ↦ (Set.Ioi (0 : ℝ)).indicator (fun v ↦ survivalFun μ (t + v)) v) (-t)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ Set.Ioi t
  · have hu0 : -t + u ∈ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi] at hu ⊢; linarith
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu0, add_neg_cancel_left]
  · have hu0 : -t + u ∉ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hu ⊢; linarith
    rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu0]

/-- `survivalFun μ` is Lebesgue integrable on every bounded interval `(a, b]`. -/
theorem integrableOn_survivalFun_Ioc (μ : Measure ℝ) (a b : ℝ) :
    IntegrableOn (survivalFun μ) (Set.Ioc a b) :=
  (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
    (measurable_survivalFun μ).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (survivalFun_nonneg μ t)]; exact survivalFun_le_one μ t)

/-- The restricted mean survival time is nonnegative for every measure and horizon. -/
theorem rmst_nonneg (μ : Measure ℝ) (τ : ℝ) : 0 ≤ rmst μ τ := by
  rw [rmst_def]; exact setIntegral_nonneg measurableSet_Ioc fun t _ ↦ survivalFun_nonneg μ t

/-- For every nonnegative horizon `0 ≤ τ`, `rmst μ τ ≤ τ`. -/
theorem rmst_le {μ : Measure ℝ} {τ : ℝ} (hτ : 0 ≤ τ) : rmst μ τ ≤ τ := by
  rw [rmst_def]
  refine (setIntegral_mono_on (integrableOn_survivalFun_Ioc μ 0 τ)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
    fun t _ ↦ survivalFun_le_one μ t).trans_eq ?_
  simp [Real.volume_real_Ioc_of_le hτ]

/-- The restricted mean survival time `τ ↦ rmst μ τ` is monotone on `ℝ`. -/
theorem monotone_rmst (μ : Measure ℝ) : Monotone (rmst μ) := by
  intro τ₁ τ₂ hle
  rcases le_or_gt τ₁ 0 with hτ₁ | hτ₁
  · rw [rmst_of_nonpos hτ₁]; exact rmst_nonneg μ τ₂
  · rw [rmst_def, rmst_def]
    exact setIntegral_mono_set (integrableOn_survivalFun_Ioc μ 0 τ₂)
      (ae_of_all _ fun t ↦ survivalFun_nonneg μ t)
      (Eventually.of_forall (Set.Ioc_subset_Ioc_right hle))

/-- For a probability law carried by `[0, ∞)`, every truncation `x ↦ min x τ` is integrable. -/
theorem integrable_min_const_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (τ : ℝ) : Integrable (fun x : ℝ ↦ min x τ) μ := by
  refine (integrable_const (|τ|)).mono' (by fun_prop) ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero_eq_zero h0] with x hx
  rw [Real.norm_eq_abs, abs_le]
  rcases le_or_gt 0 τ with hτ | hτ
  · exact ⟨(neg_nonpos.mpr (abs_nonneg τ)).trans (le_min hx hτ),
      (min_le_right x τ).trans (le_abs_self τ)⟩
  · rw [min_eq_right (hτ.le.trans hx), abs_of_neg hτ]; exact ⟨by linarith, by linarith⟩

/-- Layer-cake representation of RMST on `[0, ∞)`: `rmst μ τ = ∫ x, min x τ ∂μ` for `0 ≤ τ`. -/
theorem rmst_eq_integral_min {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {τ : ℝ} (hτ : 0 ≤ τ) : rmst μ τ = ∫ x, min x τ ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ ↦ min x τ :=
    (ae_nonneg_of_measure_Iio_zero_eq_zero h0).mono fun _ hx ↦ le_min hx hτ
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Ioc 0 τ))
    (ae_of_all _ fun t ↦ survivalFun_nonneg μ t) (measurable_survivalFun μ).aestronglyMeasurable
  have h2 := integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop)
  rw [rmst_def, h1, h2, lintegral_eq_lintegral_meas_lt μ hnn (by fun_prop),
    ← setLIntegral_congr Ioo_ae_eq_Ioc, ← Ioi_inter_Iio, inter_comm,
    ← setLIntegral_indicator measurableSet_Iio]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  by_cases ht : t < τ
  · rw [Set.indicator_of_mem ht, survivalFun_eq_measureReal_Ioi, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    congr 1; ext x; simp [lt_min_iff, ht]
  · have hemp : {x : ℝ | t < min x τ} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ ht (lt_of_lt_of_le hx (min_le_right _ _))
    rw [Set.indicator_of_notMem ht, hemp, measure_empty]

private theorem lintegral_ofReal_survivalFun_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ∫⁻ u in Set.Ioi t, ENNReal.ofReal (survivalFun μ u) =
      ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂μ := by
  rw [setLIntegral_Ioi_shift, lintegral_eq_lintegral_meas_lt μ (f := fun x : ℝ ↦ max (x - t) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1; ext x
  simp only [mem_Ioi, mem_ofPred_eq, lt_max_iff, hs.not_gt, or_false]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For an integrable real probability law `μ`, `survivalFun μ` is integrable on `(t, ∞)`. -/
theorem integrableOn_survivalFun_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t : ℝ) : IntegrableOn (survivalFun μ) (Set.Ioi t) := by
  have hmax : Integrable (fun x : ℝ ↦ max (x - t) 0) μ :=
    (hint.sub (integrable_const t)).sup (integrable_zero _ _ _)
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (measurable_survivalFun μ).aestronglyMeasurable
    (ae_of_all _ fun u ↦ survivalFun_nonneg μ u), lintegral_ofReal_survivalFun_Ioi μ t]
  exact (lintegral_ofReal_ne_top_iff_integrable hmax.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr hmax

/-- Shifted layer-cake identity: `∫ u in Ioi t, survivalFun μ u = ∫ x in Ioi t, (x - t) ∂μ`. -/
theorem integral_survivalFun_Ioi_eq_setIntegral_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t : ℝ) :
    ∫ u in Set.Ioi t, survivalFun μ u = ∫ x in Set.Ioi t, (x - t) ∂μ := by
  have hmax : Integrable (fun x : ℝ ↦ max (x - t) 0) μ :=
    (hint.sub (integrable_const t)).sup (integrable_zero _ _ _)
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Ioi t))
    (ae_of_all _ fun u ↦ survivalFun_nonneg μ u) (measurable_survivalFun μ).aestronglyMeasurable
  have h2 := integral_eq_lintegral_of_nonneg_ae
    (μ := μ) (ae_of_all _ fun x : ℝ ↦ le_max_right (x - t) 0) hmax.aestronglyMeasurable
  rw [h1, lintegral_ofReal_survivalFun_Ioi μ t, ← h2, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioi t
  · simp [hx, max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)]
  · simp [hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]

/-- Conditional-excess representation of `meanResidualLife` for an integrable probability law. -/
theorem meanResidualLife_eq_div_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t : ℝ) :
    meanResidualLife μ t = (∫ x in Set.Ioi t, (x - t) ∂μ) / μ.real (Set.Ioi t) := by
  rw [meanResidualLife_def, integral_survivalFun_Ioi_eq_setIntegral_sub hint t,
    survivalFun_eq_measureReal_Ioi]

/-- Identity `survivalFun μ t * meanResidualLife μ t = ∫ u in Ioi t, survivalFun μ u`. -/
theorem survivalFun_mul_meanResidualLife_eq {μ : Measure ℝ} {t : ℝ} (ht : 0 < survivalFun μ t) :
    survivalFun μ t * meanResidualLife μ t = ∫ u in Set.Ioi t, survivalFun μ u := by
  rw [meanResidualLife_def, mul_div_cancel₀ _ ht.ne']

/-- For an integrable probability law `μ`, `survivalFun μ` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_survivalFun_Ioi_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) : IntegrableOn (survivalFun μ) (Set.Ioi 0) :=
  integrableOn_survivalFun_Ioi hint 0

/-- Tail-integral expectation formula on `[0, ∞)`: `∫ t in Ioi 0, survivalFun μ t = ∫ x, x ∂μ`. -/
theorem integral_survivalFun_Ioi_zero_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    ∫ t in Set.Ioi 0, survivalFun μ t = ∫ x, x ∂μ := by
  rw [integral_survivalFun_Ioi_eq_setIntegral_sub hint 0, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_measure_Iio_zero_eq_zero h0] with x hx
  rcases hx.eq_or_lt with rfl | hpos <;> simp [*]

/-- As $\tau \to +\infty$, `rmst μ τ` on `[0, ∞)` converges to $\int x\,\mathrm{d}\mu(x)$. -/
theorem tendsto_rmst_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    Tendsto (rmst μ) atTop (𝓝 (∫ x, x ∂μ)) := by
  rw [← integral_survivalFun_Ioi_zero_eq_integral h0 hint]
  have hdom : Integrable (survivalFun μ) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_survivalFun_Ioi_zero hint
  have heq : ∀ᶠ τ : ℝ in atTop,
      rmst μ τ = ∫ t in Set.Ioi 0, (Set.Ioc 0 τ).indicator (survivalFun μ) t := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with τ _
    rw [rmst_def, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioc 0 τ
    · simp [ht, ht.1]
    · by_cases ht0 : t ∈ Set.Ioi 0 <;> simp [ht, ht0]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (survivalFun μ) ?_ ?_ hdom ?_
  · exact Eventually.of_forall fun _ ↦
      (measurable_survivalFun μ).aestronglyMeasurable.indicator measurableSet_Ioc
  · refine Eventually.of_forall fun τ ↦ ae_of_all _ fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc 0 τ <;>
      simp [ht, abs_of_nonneg (survivalFun_nonneg μ t), survivalFun_nonneg μ t]
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop t] with τ (hτ : t ≤ τ)
    exact (Set.indicator_of_mem (mem_Ioc.mpr ⟨ht, hτ⟩) _).symm

/-- Closed-form exponential RMST: `(1 - exp (-r * τ)) / r` for `0 < r` and `0 ≤ τ`. -/
theorem rmst_expMeasure {r τ : ℝ} (hr : 0 < r) (hτ : 0 ≤ τ) :
    rmst (expMeasure r) τ = (1 - Real.exp (-r * τ)) / r := by
  rw [rmst_def]
  have hcongr : ∫ t in Set.Ioc 0 τ, survivalFun (expMeasure r) t =
      ∫ t in (0 : ℝ)..τ, Real.exp (-r * t) := by
    rw [intervalIntegral.integral_of_le hτ]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      survivalFun_expMeasure_of_nonneg hr ht.1.le
  have hderiv : ∀ t ∈ Set.uIcc 0 τ,
      HasDerivAt (fun s ↦ -Real.exp (-(r * s)) / r) (Real.exp (-r * t)) t := fun t _ ↦ by
    have hd := (hasDerivAt_neg_exp_mul_exp (r := r) (x := t)).div_const r
    rwa [mul_div_cancel_left₀ _ hr.ne', ← neg_mul] at hd
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
  simp only [mul_zero, neg_zero, Real.exp_zero, neg_mul]; ring

/-- Constant mean residual life of the exponential distribution: `r⁻¹` for `0 < r` and `0 ≤ t`. -/
theorem meanResidualLife_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    meanResidualLife (expMeasure r) t = r⁻¹ := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint : Integrable id (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ fun x ↦ pow_one x)
  rw [meanResidualLife_def, setIntegral_survivalFun_Ioi_shift]
  have hmul : ∫ v in Set.Ioi (0 : ℝ), survivalFun (expMeasure r) (t + v) =
      survivalFun (expMeasure r) t * ∫ v in Set.Ioi (0 : ℝ), survivalFun (expMeasure r) v := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦
      survivalFun_expMeasure_add hr ht hv.le
  rw [hmul, integral_survivalFun_Ioi_zero_eq_integral (expMeasure_Iio_zero r) hint,
    TauCeti.Probability.integral_id_expMeasure hr,
    mul_div_cancel_left₀ _ (survivalFun_expMeasure_pos hr t).ne']
end RMSTAndMRL

/-! ### Aging classes `IsNBU` and `IsNWU` -/

section AgingClasses
/-- New-better-than-used aging class: $S_\mu(s + t) \le S_\mu(s) S_\mu(t)$ for all $s, t \ge 0$. -/
class IsNBU (μ : Measure ℝ) : Prop where
  /-- Submultiplicativity of `survivalFun μ` on `[0, ∞)`. -/
  survivalFun_add_le :
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → survivalFun μ (s + t) ≤ survivalFun μ s * survivalFun μ t

/-- New-worse-than-used aging class: $S_\mu(s) S_\mu(t) \le S_\mu(s + t)$ for all $s, t \ge 0$. -/
class IsNWU (μ : Measure ℝ) : Prop where
  /-- Supermultiplicativity of `survivalFun μ` on `[0, ∞)`. -/
  survivalFun_mul_le_add :
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → survivalFun μ s * survivalFun μ t ≤ survivalFun μ (s + t)

/-- Characterization of `IsNBU μ` by submultiplicativity of `survivalFun μ` on `[0, ∞)`. -/
@[simp, grind =]
theorem isNBU_iff {μ : Measure ℝ} :
    IsNBU μ ↔ ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
      survivalFun μ (s + t) ≤ survivalFun μ s * survivalFun μ t :=
  ⟨fun h ↦ h.survivalFun_add_le, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsNWU μ` by supermultiplicativity of `survivalFun μ` on `[0, ∞)`. -/
@[simp, grind =]
theorem isNWU_iff {μ : Measure ℝ} :
    IsNWU μ ↔ ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
      survivalFun μ s * survivalFun μ t ≤ survivalFun μ (s + t) :=
  ⟨fun h ↦ h.survivalFun_mul_le_add, fun h ↦ ⟨h⟩⟩

/-- Submultiplicativity of `survivalFun` on `[0, ∞)` under `[IsNBU μ]`. -/
theorem survivalFun_add_le (μ : Measure ℝ) [IsNBU μ] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survivalFun μ (s + t) ≤ survivalFun μ s * survivalFun μ t := IsNBU.survivalFun_add_le hs ht

/-- Supermultiplicativity of `survivalFun` on `[0, ∞)` under `[IsNWU μ]`. -/
theorem survivalFun_mul_le_add (μ : Measure ℝ) [IsNWU μ] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survivalFun μ s * survivalFun μ t ≤ survivalFun μ (s + t) := IsNWU.survivalFun_mul_le_add hs ht

/-- Cumulative-hazard superadditivity equivalence on `s, t ≥ 0` with `0 < survivalFun μ (s + t)`. -/
theorem cumHazardFun_add_ge_iff_survivalFun_add_le {μ : Measure ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < survivalFun μ (s + t)) :
    cumHazardFun μ s + cumHazardFun μ t ≤ cumHazardFun μ (s + t) ↔
      survivalFun μ (s + t) ≤ survivalFun μ s * survivalFun μ t := by
  have hs_pos : 0 < survivalFun μ s :=
    hst.trans_le (antitone_survivalFun μ (le_add_of_nonneg_right ht))
  have ht_pos : 0 < survivalFun μ t :=
    hst.trans_le (antitone_survivalFun μ (le_add_of_nonneg_left hs))
  rw [cumHazardFun_def, cumHazardFun_def, cumHazardFun_def,
    ← Real.log_le_log_iff hst (mul_pos hs_pos ht_pos), Real.log_mul hs_pos.ne' ht_pos.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Cumulative-hazard subadditivity equivalence on `s, t ≥ 0` with `0 < survivalFun μ (s + t)`. -/
theorem cumHazardFun_add_le_iff_survivalFun_mul_le_add {μ : Measure ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < survivalFun μ (s + t)) :
    cumHazardFun μ (s + t) ≤ cumHazardFun μ s + cumHazardFun μ t ↔
      survivalFun μ s * survivalFun μ t ≤ survivalFun μ (s + t) := by
  have hs_pos : 0 < survivalFun μ s :=
    hst.trans_le (antitone_survivalFun μ (le_add_of_nonneg_right ht))
  have ht_pos : 0 < survivalFun μ t :=
    hst.trans_le (antitone_survivalFun μ (le_add_of_nonneg_left hs))
  rw [cumHazardFun_def, cumHazardFun_def, cumHazardFun_def,
    ← Real.log_le_log_iff (mul_pos hs_pos ht_pos) hst, Real.log_mul hs_pos.ne' ht_pos.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Cumulative-hazard superadditivity of an `IsNBU` measure wherever `0 < survivalFun μ (s + t)`. -/
theorem cumHazardFun_add_ge_of_isNBU {μ : Measure ℝ} [IsNBU μ] {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < survivalFun μ (s + t)) :
    cumHazardFun μ s + cumHazardFun μ t ≤ cumHazardFun μ (s + t) :=
  (cumHazardFun_add_ge_iff_survivalFun_add_le hs ht hst).mpr (survivalFun_add_le μ hs ht)

/-- Cumulative-hazard subadditivity of an `IsNWU` measure wherever `0 < survivalFun μ (s + t)`. -/
theorem cumHazardFun_add_le_of_isNWU {μ : Measure ℝ} [IsNWU μ] {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < survivalFun μ (s + t)) :
    cumHazardFun μ (s + t) ≤ cumHazardFun μ s + cumHazardFun μ t :=
  (cumHazardFun_add_le_iff_survivalFun_mul_le_add hs ht hst).mpr (survivalFun_mul_le_add μ hs ht)

/-- Global cumulative-hazard characterization of `IsNBU`. -/
theorem isNBU_iff_cumHazardFun {μ : Measure ℝ} :
    IsNBU μ ↔ ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → 0 < survivalFun μ (s + t) →
      cumHazardFun μ s + cumHazardFun μ t ≤ cumHazardFun μ (s + t) := by
  rw [isNBU_iff]
  refine ⟨fun h s t hs ht hst ↦
    (cumHazardFun_add_ge_iff_survivalFun_add_le hs ht hst).mpr (h hs ht), fun h s t hs ht ↦ ?_⟩
  rcases (survivalFun_nonneg μ (s + t)).eq_or_lt with hzero | hpos
  · rw [← hzero]; exact mul_nonneg (survivalFun_nonneg μ s) (survivalFun_nonneg μ t)
  · exact (cumHazardFun_add_ge_iff_survivalFun_add_le hs ht hpos).mp (h hs ht hpos)

/-- Global cumulative-hazard characterization of `IsNWU`. -/
theorem isNWU_iff_cumHazardFun {μ : Measure ℝ} :
    IsNWU μ ↔ ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → 0 < survivalFun μ s → 0 < survivalFun μ t →
      0 < survivalFun μ (s + t) ∧ cumHazardFun μ (s + t) ≤ cumHazardFun μ s + cumHazardFun μ t := by
  rw [isNWU_iff]
  constructor
  · intro h s t hs ht hs_pos ht_pos
    have hst : 0 < survivalFun μ (s + t) := (mul_pos hs_pos ht_pos).trans_le (h hs ht)
    exact ⟨hst, (cumHazardFun_add_le_iff_survivalFun_mul_le_add hs ht hst).mpr (h hs ht)⟩
  · intro h s t hs ht
    rcases (survivalFun_nonneg μ s).eq_or_lt with hs0 | hs_pos
    · rw [← hs0, zero_mul]; exact survivalFun_nonneg μ (s + t)
    · rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | ht_pos
      · rw [← ht0, mul_zero]; exact survivalFun_nonneg μ (s + t)
      · exact (cumHazardFun_add_le_iff_survivalFun_mul_le_add hs ht
          (h hs ht hs_pos ht_pos).1).mp (h hs ht hs_pos ht_pos).2

/-- Any `IsNWU` measure with `0 < survivalFun μ 0` has positive survival at every real point `t`. -/
theorem survivalFun_pos_of_isNWU {μ : Measure ℝ} [IsNWU μ] (h0 : 0 < survivalFun μ 0) (t : ℝ) :
    0 < survivalFun μ t := by
  obtain ⟨δ, hδ, hIcc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (rightContinuous_survivalFun μ 0 (Ioi_mem_nhds h0))
  have hδpos : 0 < survivalFun μ δ := hIcc ⟨hδ.le, le_rfl⟩
  have hnat : ∀ n : ℕ, 0 < survivalFun μ ((n : ℝ) * δ) := fun n ↦ by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ by push_cast; ring]
      exact (mul_pos ih hδpos).trans_le
        (survivalFun_mul_le_add μ (mul_nonneg (Nat.cast_nonneg n) hδ.le) hδ.le)
  obtain ⟨n, hn⟩ := exists_nat_ge (t / δ)
  exact (hnat n).trans_le (antitone_survivalFun μ ((div_le_iff₀ hδ).mp hn))
end AgingClasses

/-! ### NBUE / NWUE mean residual life comparisons and closure under independent minima -/

section AgingProperties
private theorem integrableOn_survivalFun_add_Ioi_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (t : ℝ) :
    IntegrableOn (fun v ↦ survivalFun μ (t + v)) (Set.Ioi 0) := by
  have hmeas : Measurable fun v : ℝ ↦ survivalFun μ (t + v) :=
    (measurable_survivalFun μ).comp (measurable_const.add measurable_id)
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (ae_of_all _ fun v ↦ survivalFun_nonneg μ (t + v)),
    ← setLIntegral_Ioi_shift (fun u ↦ ENNReal.ofReal (survivalFun μ u)) t]
  exact (lintegral_ofReal_ne_top_iff_integrable
    (measurable_survivalFun μ).aestronglyMeasurable
    (ae_of_all _ fun u ↦ survivalFun_nonneg μ u)).mpr (integrableOn_survivalFun_Ioi hint t)

/-- Initial mean residual life `meanResidualLife μ 0 = ∫ x, x ∂μ` when `μ (Set.Iic 0) = 0`. -/
theorem meanResidualLife_zero_eq_integral_of_measure_Iic_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iic 0) = 0) (hint : Integrable id μ) :
    meanResidualLife μ 0 = ∫ x, x ∂μ := by
  rw [meanResidualLife_def, survivalFun_eq_one_of_measure_Iic_eq_zero h0, div_one,
    integral_survivalFun_Ioi_zero_eq_integral (measure_mono_null Set.Iio_subset_Iic_self h0) hint]

/-- For an integrable atomless probability law on `[0, ∞)`, `meanResidualLife μ 0 = ∫ x, x ∂μ`. -/
theorem meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) : meanResidualLife μ 0 = ∫ x, x ∂μ := by
  rw [meanResidualLife_def, survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0, div_one,
    integral_survivalFun_Ioi_zero_eq_integral h0 hint]

private theorem meanResidualLife_le_integral_Ioi_zero_of_isNBU {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsNBU μ] (hint : Integrable id μ) {t : ℝ} (ht : 0 ≤ t) :
    meanResidualLife μ t ≤ ∫ v in Set.Ioi (0 : ℝ), survivalFun μ v := by
  rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | ht_pos
  · rw [meanResidualLife_of_survivalFun_eq_zero ht0.symm]
    exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg μ u
  · rw [meanResidualLife_def, div_le_iff₀' ht_pos, setIntegral_survivalFun_Ioi_shift μ t,
      ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_survivalFun_add_Ioi_zero hint t)
      ((integrableOn_survivalFun_Ioi_zero hint).const_mul _)
      measurableSet_Ioi fun v (hv : 0 < v) ↦ survivalFun_add_le μ ht hv.le

/-- Every integrable `IsNBU` probability law satisfies $m_\mu(t) \le m_\mu(0)$ for all $t \ge 0$. -/
theorem meanResidualLife_le_zero_of_isNBU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNBU μ]
    (hint : Integrable id μ) {t : ℝ} (ht : 0 ≤ t) :
    meanResidualLife μ t ≤ meanResidualLife μ 0 := by
  rcases (survivalFun_nonneg μ 0).eq_or_lt with h0 | h0_pos
  · have ht0 : survivalFun μ t = 0 :=
      le_antisymm ((antitone_survivalFun μ ht).trans h0.symm.le) (survivalFun_nonneg μ t)
    rw [meanResidualLife_of_survivalFun_eq_zero ht0,
      meanResidualLife_of_survivalFun_eq_zero h0.symm]
  · refine (meanResidualLife_le_integral_Ioi_zero_of_isNBU hint ht).trans ?_
    rw [meanResidualLife_def, le_div_iff₀ h0_pos]
    exact mul_le_of_le_one_right
      (setIntegral_nonneg measurableSet_Ioi fun v _ ↦ survivalFun_nonneg μ v)
      (survivalFun_le_one μ 0)

/-- NBUE inequality on `[0, ∞)`: `meanResidualLife μ t ≤ ∫ x, x ∂μ` for all `t ≥ 0`. -/
theorem meanResidualLife_le_integral_of_isNBU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNBU μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {t : ℝ} (ht : 0 ≤ t) :
    meanResidualLife μ t ≤ ∫ x, x ∂μ := by
  rw [← integral_survivalFun_Ioi_zero_eq_integral h0 hint]
  exact meanResidualLife_le_integral_Ioi_zero_of_isNBU hint ht

/-- NWUE expectation bound `∫ x, x ∂μ ≤ meanResidualLife μ t` on `[0, ∞)`. -/
theorem integral_le_meanResidualLife_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNWU μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {t : ℝ} (ht : 0 ≤ t)
    (ht_pos : 0 < survivalFun μ t) : ∫ x, x ∂μ ≤ meanResidualLife μ t := by
  rw [← integral_survivalFun_Ioi_zero_eq_integral h0 hint, meanResidualLife_def,
    le_div_iff₀' ht_pos, setIntegral_survivalFun_Ioi_shift μ t, ← integral_const_mul]
  exact setIntegral_mono_on ((integrableOn_survivalFun_Ioi_zero hint).const_mul _)
    (integrableOn_survivalFun_add_Ioi_zero hint t)
    measurableSet_Ioi fun v (hv : 0 < v) ↦ survivalFun_mul_le_add μ ht hv.le

/-- Initial mean residual life bound `meanResidualLife μ 0 ≤ meanResidualLife μ t` under `IsNWU`. -/
theorem meanResidualLife_zero_le_of_isNWU {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsNWU μ]
    (hS0 : survivalFun μ 0 = 1) (hint : Integrable id μ) {t : ℝ} (ht : 0 ≤ t) :
    meanResidualLife μ 0 ≤ meanResidualLife μ t := by
  have ht_pos : 0 < survivalFun μ t := survivalFun_pos_of_isNWU (by linarith) t
  rw [meanResidualLife_def μ 0, hS0, div_one, meanResidualLife_def μ t, le_div_iff₀' ht_pos,
    setIntegral_survivalFun_Ioi_shift μ t, ← integral_const_mul]
  exact setIntegral_mono_on ((integrableOn_survivalFun_Ioi_zero hint).const_mul _)
    (integrableOn_survivalFun_add_Ioi_zero hint t)
    measurableSet_Ioi fun v (hv : 0 < v) ↦ survivalFun_mul_le_add μ ht hv.le

/-- Closure of `IsNBU` under nonempty finite independent minima. -/
theorem isNBU_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsNBU (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) :
    IsNBU (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) := by
  rw [isNBU_iff]; intro s t hs ht
  rw [survivalFun_min_indep hindep hlaw (s + t), survivalFun_min_indep hindep hlaw s,
    survivalFun_min_indep hindep hlaw t, ← Finset.prod_mul_distrib]
  gcongr with i
  · intro j _; exact survivalFun_nonneg (μ j) (s + t)
  · exact survivalFun_add_le (μ i) hs ht

/-- Closure of `IsNWU` under nonempty finite independent minima. -/
theorem isNWU_min_indep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} {X : ι → Ω → ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsNWU (μ i)]
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (μ i) P) :
    IsNWU (P.map fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω) := by
  rw [isNWU_iff]; intro s t hs ht
  rw [survivalFun_min_indep hindep hlaw (s + t), survivalFun_min_indep hindep hlaw s,
    survivalFun_min_indep hindep hlaw t, ← Finset.prod_mul_distrib]
  gcongr with i
  · intro j _; exact mul_nonneg (survivalFun_nonneg (μ j) s) (survivalFun_nonneg (μ j) t)
  · exact survivalFun_mul_le_add (μ i) hs ht

/-- Product-measure closure of `IsNBU` under coordinate minima. -/
instance isNBU_map_min_pi {ι : Type*} [Fintype ι] [Nonempty ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsNBU (μ i)] :
    IsNBU ((Measure.pi μ).map fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i) :=
  isNBU_min_indep (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable)
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval μ i).map_eq⟩

/-- Product-measure closure of `IsNWU` under coordinate minima. -/
instance isNWU_map_min_pi {ι : Type*} [Fintype ι] [Nonempty ι] {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsNWU (μ i)] :
    IsNWU ((Measure.pi μ).map fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i) :=
  isNWU_min_indep (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable)
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval μ i).map_eq⟩
end AgingProperties

/-! ### Boundary and separation witnesses on `Measure ℝ` -/

section AgingWitnesses
/-- Every positive-rate exponential law is NBU (memoryless boundary `IsNBU ∧ IsNWU`). -/
theorem isNBU_expMeasure {r : ℝ} (hr : 0 < r) : IsNBU (expMeasure r) :=
  isNBU_iff.mpr fun _ _ hs ht ↦ (survivalFun_expMeasure_add hr hs ht).le

/-- Every positive-rate exponential law is NWU (memoryless boundary `IsNBU ∧ IsNWU`). -/
theorem isNWU_expMeasure {r : ℝ} (hr : 0 < r) : IsNWU (expMeasure r) :=
  isNWU_iff.mpr fun _ _ hs ht ↦ (survivalFun_expMeasure_add hr hs ht).ge

/-- Every Dirac point mass `Measure.dirac a` on `ℝ` is NBU. -/
instance isNBU_dirac (a : ℝ) : IsNBU (Measure.dirac a) := by
  rw [isNBU_iff]; intro s t hs ht
  rw [survivalFun_dirac, survivalFun_dirac, survivalFun_dirac]
  by_cases hst : s + t < a
  · rw [ite_eq_left hst, ite_eq_left (lt_of_le_of_lt (le_add_of_nonneg_right ht) hst),
      ite_eq_left (lt_of_le_of_lt (le_add_of_nonneg_left hs) hst), mul_one]
  · rw [ite_eq_right hst]; positivity

/-- A Dirac point mass `Measure.dirac a` at any `0 < a` is *not* NWU. -/
theorem not_isNWU_dirac_of_pos {a : ℝ} (ha : 0 < a) : ¬ IsNWU (Measure.dirac a) := by
  rw [isNWU_iff]; intro h
  have hle := h (s := a / 2) (t := a / 2) (by linarith) (by linarith)
  rw [add_halves, survivalFun_dirac, survivalFun_dirac,
    ite_eq_left (half_lt_self ha), ite_eq_right (lt_irrefl a)] at hle
  norm_num at hle

/-- `Measure.dirac a` is NWU if and only if `a ≤ 0` (so survival vanishes on `[0, ∞)`). -/
theorem isNWU_dirac_iff {a : ℝ} : IsNWU (Measure.dirac a) ↔ a ≤ 0 := by
  refine ⟨fun h ↦ not_lt.mp fun ha ↦ not_isNWU_dirac_of_pos ha h, fun ha ↦ ?_⟩
  rw [isNWU_iff]; intro s t hs ht
  rw [survivalFun_dirac, survivalFun_dirac, survivalFun_dirac,
    ite_eq_right (not_lt.mpr (ha.trans hs)), ite_eq_right (not_lt.mpr (ha.trans ht)),
    ite_eq_right (not_lt.mpr (ha.trans (add_nonneg hs ht)))]
  norm_num

/-- Mixture `(1/2) • expMeasure 1 + (1/2) • expMeasure 2`, witnessing `IsNWU` and `¬ IsNBU`. -/
noncomputable def twoExpMixture : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • expMeasure 1 + (2⁻¹ : ℝ≥0∞) • expMeasure 2

/-- Definitional expansion of `twoExpMixture`. -/
theorem twoExpMixture_def :
    twoExpMixture = (2⁻¹ : ℝ≥0∞) • expMeasure 1 + (2⁻¹ : ℝ≥0∞) • expMeasure 2 := by rfl

/-- `twoExpMixture` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_twoExpMixture : IsProbabilityMeasure twoExpMixture := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos
  refine ⟨?_⟩; rw [twoExpMixture_def]; simp [ENNReal.inv_two_add_inv_two]

/-- `twoExpMixture` assigns zero mass to `(-∞, 0)`. -/
theorem twoExpMixture_Iio_zero : twoExpMixture (Set.Iio 0) = 0 := by
  rw [twoExpMixture_def]; simp [expMeasure_Iio_zero 1, expMeasure_Iio_zero 2]

/-- On `[0, ∞)`, `survivalFun twoExpMixture t = (exp (-t) + exp (-2 * t)) / 2`. -/
theorem survivalFun_twoExpMixture_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    survivalFun twoExpMixture t = (Real.exp (-t) + Real.exp (-2 * t)) / 2 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, twoExpMixture_def]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hfin1 : (2⁻¹ : ℝ≥0∞) * expMeasure 1 (Set.Ioi t) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hfin2 : (2⁻¹ : ℝ≥0∞) * expMeasure 2 (Set.Ioi t) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def, ← measureReal_def,
    ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi,
    survivalFun_expMeasure_of_nonneg one_pos ht, survivalFun_expMeasure_of_nonneg two_pos ht,
    neg_one_mul]
  ring

private theorem survivalFun_twoExpMixture_sub_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    survivalFun twoExpMixture (s + t) -
      survivalFun twoExpMixture s * survivalFun twoExpMixture t =
        Real.exp (-s) * Real.exp (-t) * (1 - Real.exp (-s)) * (1 - Real.exp (-t)) / 4 := by
  rw [survivalFun_twoExpMixture_of_nonneg hs, survivalFun_twoExpMixture_of_nonneg ht,
    survivalFun_twoExpMixture_of_nonneg (add_nonneg hs ht)]
  have husq : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hvsq : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have huv : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by rw [neg_add, Real.exp_add]
  have huv2 : Real.exp (-2 * (s + t)) = Real.exp (-s) ^ 2 * Real.exp (-t) ^ 2 := by
    rw [show -2 * (s + t) = -2 * s + -2 * t by ring, Real.exp_add, husq, hvsq]
  rw [husq, hvsq, huv, huv2]; ring

/-- The exponential mixture `twoExpMixture` satisfies `IsNWU`. -/
instance isNWU_twoExpMixture : IsNWU twoExpMixture := by
  rw [isNWU_iff]; intro s t hs ht
  have hu_le : 0 ≤ 1 - Real.exp (-s) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hv_le : 0 ≤ 1 - Real.exp (-t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hgap : 0 ≤ survivalFun twoExpMixture (s + t) -
      survivalFun twoExpMixture s * survivalFun twoExpMixture t := by
    rw [survivalFun_twoExpMixture_sub_mul hs ht]
    have := Real.exp_pos (-s); have := Real.exp_pos (-t); positivity
  linarith

/-- The exponential mixture `twoExpMixture` is *not* NBU (witnessed at `s = 1`, `t = 1`). -/
theorem not_isNBU_twoExpMixture : ¬ IsNBU twoExpMixture := by
  rw [isNBU_iff]; intro h
  have hle := h (s := 1) (t := 1) zero_le_one zero_le_one
  have hu_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hu_lt : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hgap : 0 < survivalFun twoExpMixture (1 + 1) -
      survivalFun twoExpMixture 1 * survivalFun twoExpMixture 1 := by
    rw [survivalFun_twoExpMixture_sub_mul zero_le_one zero_le_one]; positivity
  linarith

/-- Strict separation witness: a probability measure on `[0, ∞)` that is NBU and not NWU. -/
theorem exists_isNBU_and_not_isNWU :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsNBU μ ∧ ¬ IsNWU μ :=
  ⟨Measure.dirac 1, inferInstance, by simp, inferInstance, not_isNWU_dirac_of_pos one_pos⟩

/-- Strict separation witness: a probability measure on `[0, ∞)` that is NWU and not NBU. -/
theorem exists_isNWU_and_not_isNBU :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ IsNWU μ ∧ ¬ IsNBU μ :=
  ⟨twoExpMixture, inferInstance, twoExpMixture_Iio_zero, inferInstance, not_isNBU_twoExpMixture⟩
end AgingWitnesses
end ProbabilityTheory
