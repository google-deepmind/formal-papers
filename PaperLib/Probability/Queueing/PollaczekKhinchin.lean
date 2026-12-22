module

public import PaperLib.Probability.Queueing.StationaryLindley
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Stationary Pollaczek–Khinchin Theory for the $M/G/1$ Queue

This module develops the exact stationary theory of the single-server $M/G/1$ queue with Poisson
arrivals of rate $\lambda > 0$ and i.i.d. nonnegative service times with law $\mu_S$, built on
`StationaryLindley` and `TauCeti`'s exponential and gamma distribution APIs:

1. **Increment law and Loynes stationarity**: the $M/G/1$ Lindley increment distribution
   `mg1IncrementLaw`, stationary waiting-time law `mg1StationaryWait`, traffic intensity
   `mg1TrafficIntensity`, Pollaczek–Khinchin mean waiting and response time formulas
   `mg1MeanWaitFormula` and `mg1MeanResponseTime`, Laplace–Stieltjes transforms `serviceLaplace`
   and `mg1WaitLaplace`, negative drift under $\rho < 1$, and uniqueness of the invariant measure.
2. **Exponential-absorption kernel and Pollaczek–Khinchin LST**: evaluation of the exponential
   absorption integral $\int \exp(-\theta \max(0, u - a))\,\mathrm{Exp}(\lambda)(\mathrm{d}a)$,
   Fubini identity for the atom at zero $\pi_W(\{0\}) = 1 - \rho$, and the exact Takács /
   Pollaczek–Khinchin Laplace–Stieltjes transform across all $\theta > 0$ (including $\theta =
   \lambda$ by continuity).
3. **Pollaczek–Khinchin mean waiting and response time theorems**: finite-mean integrability of the
   stationary waiting time under $L^2(\mu_S)$ service times and exact mean waiting-time and
   response-time formulas via monotone and dominated convergence.
4. **Canonical specializations and concrete witnesses**: closed-form $M/M/1$, $M/D/1$, $M/\Gamma/1$
   specializations, the $1/2$ waiting-time comparison between $M/D/1$ and $M/M/1$ at equal mean,
   and numerical witnesses.

## Main declarations

* `ProbabilityTheory.mg1IncrementLaw`, `ProbabilityTheory.mg1StationaryWait`,
  `ProbabilityTheory.mg1TrafficIntensity`, `ProbabilityTheory.mg1MeanWaitFormula`,
  `ProbabilityTheory.mg1MeanResponseTime`, `ProbabilityTheory.serviceLaplace`,
  `ProbabilityTheory.mg1WaitLaplace`.
* `ProbabilityTheory.isProbabilityMeasure_mg1IncrementLaw`,
  `ProbabilityTheory.isProbabilityMeasure_mg1StationaryWait`,
  `ProbabilityTheory.integrable_id_mg1IncrementLaw`,
  `ProbabilityTheory.integral_id_mg1IncrementLaw`,
  `ProbabilityTheory.integral_id_mg1IncrementLaw_neg`,
  `ProbabilityTheory.invariant_mg1StationaryWait`,
  `ProbabilityTheory.eq_mg1StationaryWait_of_invariant`.
* `ProbabilityTheory.integral_exp_neg_mul_max_zero_sub_expMeasure`,
  `ProbabilityTheory.mg1StationaryWait_real_singleton_zero_eq_mul_laplace`,
  `ProbabilityTheory.sub_mul_mg1WaitLaplace_eq_mul_real_singleton_zero`,
  `ProbabilityTheory.mg1StationaryWait_real_singleton_zero`,
  `ProbabilityTheory.mg1WaitLaplace_eq`.
* `ProbabilityTheory.integrable_id_mg1StationaryWait`,
  `ProbabilityTheory.integral_id_mg1StationaryWait`,
  `ProbabilityTheory.integral_id_add_mg1StationaryWait`.
* `ProbabilityTheory.integral_id_mg1StationaryWait_expMeasure`,
  `ProbabilityTheory.integral_id_add_mg1StationaryWait_expMeasure`,
  `ProbabilityTheory.integral_id_mg1StationaryWait_dirac`,
  `ProbabilityTheory.integral_id_mg1StationaryWait_dirac_eq_half_expMeasure`,
  `ProbabilityTheory.integral_id_mg1StationaryWait_gammaMeasure`,
  `ProbabilityTheory.integral_id_add_mg1StationaryWait_gammaMeasure`.

## References

* Alejandro Cohen, Guillaume Thiran, Homa Esfahanizadeh, Muriel Médard, *Stream Distributed
  Coded Computing*, arXiv:2103.01921 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Definitions, Increment Law, and Loynes Stationarity -/

section MG1Definitions

/-- The $M/G/1$ Lindley increment distribution $\mathrm{law}(S - A)$ where $S \sim \mu_S$ and
$A \sim \mathrm{Exp}(\lambda)$ are independent. -/
def mg1IncrementLaw (lam : ℝ) (μS : Measure ℝ) : Measure ℝ :=
  (μS.prod (expMeasure lam)).map (fun p : ℝ × ℝ ↦ p.1 - p.2)

/-- Definitional unfolding of `ProbabilityTheory.mg1IncrementLaw`. -/
lemma mg1IncrementLaw_def (lam : ℝ) (μS : Measure ℝ) :
    mg1IncrementLaw lam μS = (μS.prod (expMeasure lam)).map (fun p : ℝ × ℝ ↦ p.1 - p.2) := rfl

/-- Evaluation of `ProbabilityTheory.mg1IncrementLaw` on a measurable set. -/
@[simp, grind =]
lemma mg1IncrementLaw_apply (lam : ℝ) (μS : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    mg1IncrementLaw lam μS s =
      (μS.prod (expMeasure lam)) ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s) := by
  rw [mg1IncrementLaw_def,
    Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2) hs]

/-- The canonical stationary waiting-time distribution $\pi_W$ of the $M/G/1$ queue with arrival
rate $\lambda$ and service-time law $\mu_S$. -/
def mg1StationaryWait (lam : ℝ) (μS : Measure ℝ) : Measure ℝ :=
  lindleyStationaryMeasure (mg1IncrementLaw lam μS)

/-- Definitional unfolding of `ProbabilityTheory.mg1StationaryWait`. -/
lemma mg1StationaryWait_def (lam : ℝ) (μS : Measure ℝ) :
    mg1StationaryWait lam μS = lindleyStationaryMeasure (mg1IncrementLaw lam μS) := rfl

/-- `mg1StationaryWait lam μS` assigns zero mass to `(-∞, 0)`. -/
@[simp, grind =]
lemma mg1StationaryWait_Iio_zero (lam : ℝ) (μS : Measure ℝ) :
    mg1StationaryWait lam μS (Set.Iio 0) = 0 :=
  lindleyStationaryMeasure_Iio_zero (mg1IncrementLaw lam μS)

/-- The traffic intensity $\rho = \lambda \mathbb{E}[S]$ of an $M/G/1$ queue. -/
def mg1TrafficIntensity (lam : ℝ) (μS : Measure ℝ) : ℝ :=
  lam * ∫ s, s ∂μS

/-- Definitional unfolding of `ProbabilityTheory.mg1TrafficIntensity`. -/
lemma mg1TrafficIntensity_def (lam : ℝ) (μS : Measure ℝ) :
    mg1TrafficIntensity lam μS = lam * ∫ s, s ∂μS := rfl

/-- The Pollaczek–Khinchin mean waiting-time formula
$\frac{\lambda \mathbb{E}[S^2]}{2(1 - \rho)}$. -/
def mg1MeanWaitFormula (lam : ℝ) (μS : Measure ℝ) : ℝ :=
  (lam * ∫ s, s ^ 2 ∂μS) / (2 * (1 - mg1TrafficIntensity lam μS))

/-- Definitional unfolding of `ProbabilityTheory.mg1MeanWaitFormula`. -/
lemma mg1MeanWaitFormula_def (lam : ℝ) (μS : Measure ℝ) :
    mg1MeanWaitFormula lam μS =
      (lam * ∫ s, s ^ 2 ∂μS) / (2 * (1 - mg1TrafficIntensity lam μS)) := rfl

/-- The Pollaczek–Khinchin mean response-time formula $W_Q + \mathbb{E}[S]$. -/
def mg1MeanResponseTime (lam : ℝ) (μS : Measure ℝ) : ℝ :=
  mg1MeanWaitFormula lam μS + ∫ s, s ∂μS

/-- Definitional unfolding of `ProbabilityTheory.mg1MeanResponseTime`. -/
lemma mg1MeanResponseTime_def (lam : ℝ) (μS : Measure ℝ) :
    mg1MeanResponseTime lam μS = mg1MeanWaitFormula lam μS + ∫ s, s ∂μS := rfl

/-- The Laplace–Stieltjes transform $\varphi_S(\theta) = \int e^{-\theta s}\,\mu_S(\mathrm{d}s)$
of a service-time measure $\mu_S$. -/
def serviceLaplace (μS : Measure ℝ) (θ : ℝ) : ℝ :=
  ∫ s, Real.exp (-(θ * s)) ∂μS

/-- Definitional unfolding of `ProbabilityTheory.serviceLaplace`. -/
lemma serviceLaplace_def (μS : Measure ℝ) :
    serviceLaplace μS = fun θ ↦ ∫ s, Real.exp (-(θ * s)) ∂μS := rfl

/-- Pointwise evaluation of `ProbabilityTheory.serviceLaplace`. -/
@[simp, grind =]
lemma serviceLaplace_apply (μS : Measure ℝ) (θ : ℝ) :
    serviceLaplace μS θ = ∫ s, Real.exp (-(θ * s)) ∂μS := rfl

/-- The Laplace–Stieltjes transform
$\varphi_W(\theta) = \int e^{-\theta w}\,\pi_W(\mathrm{d}w)$ of the stationary $M/G/1$ waiting-time
measure $\pi_W$. -/
def mg1WaitLaplace (lam : ℝ) (μS : Measure ℝ) (θ : ℝ) : ℝ :=
  ∫ w, Real.exp (-(θ * w)) ∂(mg1StationaryWait lam μS)

/-- Definitional unfolding of `ProbabilityTheory.mg1WaitLaplace`. -/
lemma mg1WaitLaplace_def (lam : ℝ) (μS : Measure ℝ) :
    mg1WaitLaplace lam μS = fun θ ↦ ∫ w, Real.exp (-(θ * w)) ∂(mg1StationaryWait lam μS) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.mg1WaitLaplace`. -/
@[simp, grind =]
lemma mg1WaitLaplace_apply (lam : ℝ) (μS : Measure ℝ) (θ : ℝ) :
    mg1WaitLaplace lam μS θ = ∫ w, Real.exp (-(θ * w)) ∂(mg1StationaryWait lam μS) := rfl

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 by ext x; simp]
  exact hsupp

/-- For `0 < lam` and a probability measure `μS`, `mg1IncrementLaw lam μS` is a probability
measure. -/
theorem isProbabilityMeasure_mg1IncrementLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) : IsProbabilityMeasure (mg1IncrementLaw lam μS) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [mg1IncrementLaw_def]
  infer_instance

/-- For `0 < lam` and a probability measure `μS`, `mg1StationaryWait lam μS` is a probability
measure. -/
theorem isProbabilityMeasure_mg1StationaryWait {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) : IsProbabilityMeasure (mg1StationaryWait lam μS) := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam
  rw [mg1StationaryWait_def]
  infer_instance

/-- Under `0 < lam` and integrable service times `id ∈ L¹(μS)`, the $M/G/1$ increment law has
integrable identity function. -/
theorem integrable_id_mg1IncrementLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS) :
    Integrable id (mg1IncrementLaw lam μS) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hExp : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa using integrable_pow_expMeasure hlam 1
  rw [mg1IncrementLaw_def, integrable_map_measure aestronglyMeasurable_id
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2).aemeasurable]
  exact (hS.comp_fst (expMeasure lam)).sub (hExp.comp_snd μS)

/-- Under `0 < lam` and integrable service times, the mean $M/G/1$ increment is
$\mathbb{E}[S] - \lambda^{-1}$. -/
theorem integral_id_mg1IncrementLaw {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS) :
    ∫ z, z ∂(mg1IncrementLaw lam μS) = ∫ s, s ∂μS - lam⁻¹ := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hExp : Integrable (fun x : ℝ ↦ x) (expMeasure lam) := by
    simpa using integrable_pow_expMeasure hlam 1
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μS.prod (expMeasure lam)) :=
    hS.comp_fst (expMeasure lam)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μS.prod (expMeasure lam)) :=
    hExp.comp_snd μS
  have hmap := integral_map (μ := μS.prod (expMeasure lam))
    (φ := fun p : ℝ × ℝ ↦ p.1 - p.2) (f := fun z : ℝ ↦ z)
    (by fun_prop) aestronglyMeasurable_id
  rw [mg1IncrementLaw_def, hmap, integral_sub h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp [integral_id_expMeasure hlam]

/-- Under subcritical traffic intensity $\rho = \lambda \mathbb{E}[S] < 1$, the $M/G/1$ increment
has strictly negative drift. -/
theorem integral_id_mg1IncrementLaw_neg {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    ∫ z, z ∂(mg1IncrementLaw lam μS) < 0 := by
  rw [integral_id_mg1IncrementLaw hlam hS, sub_lt_zero]
  have h1 : lam * ∫ s, s ∂μS < 1 := by simpa [mg1TrafficIntensity_def] using hrho
  calc ∫ s, s ∂μS = lam⁻¹ * (lam * ∫ s, s ∂μS) := by field_simp [hlam.ne']
    _ < lam⁻¹ * 1 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hlam)
    _ = lam⁻¹ := mul_one _

/-- Existence of stationary waiting-time law: `mg1StationaryWait lam μS` is invariant for the
$M/G/1$ Lindley kernel under subcritical traffic intensity $\rho < 1$. -/
theorem invariant_mg1StationaryWait {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    (lindleyKernel (mg1IncrementLaw lam μS)).Invariant (mg1StationaryWait lam μS) := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam
  exact invariant_lindleyStationaryMeasure (integrable_id_mg1IncrementLaw hlam hS)
    (integral_id_mg1IncrementLaw_neg hlam hS hrho)

/-- Uniqueness of the stationary $M/G/1$ waiting-time law under subcritical traffic intensity
$\rho < 1$. -/
theorem eq_mg1StationaryWait_of_invariant {μS π : Measure ℝ} [IsProbabilityMeasure μS]
    [IsProbabilityMeasure π] {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1)
    (hπ : (lindleyKernel (mg1IncrementLaw lam μS)).Invariant π) :
    π = mg1StationaryWait lam μS := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam
  exact eq_lindleyStationaryMeasure_of_invariant (integrable_id_mg1IncrementLaw hlam hS)
    (integral_id_mg1IncrementLaw_neg hlam hS hrho) hπ

/-- Strict positivity of the idle-server probability `(mg1StationaryWait lam μS).real {0}` under
subcritical traffic intensity $\rho < 1$. -/
theorem mg1StationaryWait_real_singleton_zero_pos {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    0 < (mg1StationaryWait lam μS).real {0} := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam
  exact lindleyStationaryMeasure_real_singleton_zero_pos (integrable_id_mg1IncrementLaw hlam hS)
    (integral_id_mg1IncrementLaw_neg hlam hS hrho)

end MG1Definitions

/-! ### 2. Exponential-Absorption Kernel and Pollaczek–Khinchin LST -/

section PollaczekKhinchinLST

/-- Exponential-absorption kernel identity: for `0 < lam`, `0 ≤ u`, `0 < θ`, `θ ≠ lam`,
`∫ a, exp (-(θ * max 0 (u - a))) ∂(expMeasure lam)` equals
`(θ * exp (-(lam * u)) - lam * exp (-(θ * u))) / (θ - lam)`. -/
theorem integral_exp_neg_mul_max_zero_sub_expMeasure {lam u θ : ℝ} (hlam : 0 < lam) (hu : 0 ≤ u)
    (hθ : 0 < θ) (hne : θ ≠ lam) :
    ∫ a, Real.exp (-(θ * max 0 (u - a))) ∂(expMeasure lam) =
      (θ * Real.exp (-(lam * u)) - lam * Real.exp (-(θ * u))) / (θ - lam) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let f : ℝ → ℝ := fun a ↦ Real.exp (-(θ * max 0 (u - a)))
  have hf_meas : Measurable f := by fun_prop
  have hf_int : Integrable f (expMeasure lam) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun a ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hθ.le (le_max_left 0 _)))
  have hsplit : ∫ a, f a ∂(expMeasure lam) =
      (∫ a in Set.Iic u, f a ∂(expMeasure lam)) + (∫ a in Set.Ioi u, f a ∂(expMeasure lam)) := by
    simpa only [Set.compl_Iic] using (integral_add_compl measurableSet_Iic hf_int).symm
  have hIoi : ∫ a in Set.Ioi u, f a ∂(expMeasure lam) = Real.exp (-(lam * u)) := by
    have hcongr : ∫ a in Set.Ioi u, f a ∂(expMeasure lam) =
        ∫ _ in Set.Ioi u, (1 : ℝ) ∂(expMeasure lam) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
      have hle : u - a ≤ 0 := by linarith [Set.mem_Ioi.mp ha]
      simp [f, max_eq_left hle]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, measureReal_Ioi_expMeasure hlam u,
      ite_eq_left hu]
  have hIic : ∫ a in Set.Iic u, f a ∂(expMeasure lam) =
      (lam * Real.exp (-(lam * u)) - lam * Real.exp (-(θ * u))) / (θ - lam) := by
    rw [← integral_indicator measurableSet_Iic, integral_expMeasure_eq_integral_Ioi hlam]
    let g : ℝ → ℝ := fun a ↦ lam * Real.exp (-(θ * u)) * Real.exp ((θ - lam) * a)
    have hcongr : ∫ a in Set.Ioi 0, (lam * Real.exp (-(lam * a))) •
        (Set.Iic u).indicator f a =
        ∫ a in Set.Ioi 0, (Set.Ioc 0 u).indicator g a := by
      refine setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
      have ha0 : 0 < a := Set.mem_Ioi.mp ha
      rw [smul_eq_mul]
      by_cases hau : a ≤ u
      · have hm1 : a ∈ Set.Iic u := hau
        have hm2 : a ∈ Set.Ioc 0 u := ⟨ha0, hau⟩
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
        dsimp only [f, g]
        rw [max_eq_right (sub_nonneg.mpr hau)]
        have hexp : -(lam * a) + -(θ * (u - a)) = -(θ * u) + (θ - lam) * a := by ring
        rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add, mul_assoc]
      · have hm1 : a ∉ Set.Iic u := hau
        have hm2 : a ∉ Set.Ioc 0 u := fun h ↦ hau h.2
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, mul_zero]
    rw [hcongr, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hu]
    have hne' : θ - lam ≠ 0 := sub_ne_zero.mpr hne
    have hderiv : ∀ x ∈ Set.uIcc 0 u,
        HasDerivAt (fun a ↦ Real.exp ((θ - lam) * a) / (θ - lam))
          (Real.exp ((θ - lam) * x)) x := fun x _ ↦ by
      have hd : HasDerivAt (fun a ↦ Real.exp ((θ - lam) * a) / (θ - lam))
          (Real.exp ((θ - lam) * x) * ((θ - lam) * 1) / (θ - lam)) x :=
        (((hasDerivAt_id x).const_mul (θ - lam)).exp).div_const (θ - lam)
      refine hd.congr_deriv ?_
      field_simp [hne']
    have hint_g : IntervalIntegrable (fun a ↦ Real.exp ((θ - lam) * a)) volume 0 u :=
      Continuous.intervalIntegrable (by fun_prop) 0 u
    calc ∫ a in (0 : ℝ)..u, lam * Real.exp (-(θ * u)) * Real.exp ((θ - lam) * a)
        = (lam * Real.exp (-(θ * u))) * ∫ a in (0 : ℝ)..u, Real.exp ((θ - lam) * a) :=
          intervalIntegral.integral_const_mul _ _
      _ = (lam * Real.exp (-(θ * u))) *
            (Real.exp ((θ - lam) * u) / (θ - lam) - Real.exp ((θ - lam) * 0) / (θ - lam)) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
      _ = (lam * Real.exp (-(lam * u)) - lam * Real.exp (-(θ * u))) / (θ - lam) := by
          have hexp : -(θ * u) + (θ - lam) * u = -(lam * u) := by ring
          simp only [mul_zero, Real.exp_zero]
          calc (lam * Real.exp (-(θ * u))) *
                (Real.exp ((θ - lam) * u) / (θ - lam) - 1 / (θ - lam))
              = (lam * (Real.exp (-(θ * u)) * Real.exp ((θ - lam) * u)) -
                  lam * Real.exp (-(θ * u))) / (θ - lam) := by ring
            _ = (lam * Real.exp (-(lam * u)) - lam * Real.exp (-(θ * u))) / (θ - lam) := by
                rw [← Real.exp_add, hexp]
  rw [hsplit, hIic, hIoi]
  have hne' : θ - lam ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  ring

private lemma integrable_exp_neg_mul_of_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iio 0) = 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun x ↦ Real.exp (-(θ * x))) μ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_of_Iio_zero hsupp] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hθ hx)

private lemma continuousAt_laplace_of_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iio 0) = 0) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ContinuousAt (fun θ ↦ ∫ x, Real.exp (-(θ * x)) ∂μ) θ₀ := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · exact Eventually.of_forall fun _ ↦
      (by fun_prop : Continuous fun x ↦ Real.exp (_)).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds hθ₀] with θ hθ
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (Set.mem_Ioi.mp hθ).le hx)
  · filter_upwards with x
    exact ((continuous_id.mul continuous_const).neg.rexp).continuousAt

private lemma integral_mg1StationaryWait_eq_prod {μS : Measure ℝ} [IsProbabilityMeasure μS]
    {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∀ x, 0 ≤ x → ‖f x‖ ≤ 1) :
    ∫ w, f w ∂(mg1StationaryWait lam μS) =
      ∫ w, ∫ s, ∫ a, f (max 0 (w + s - a)) ∂(expMeasure lam) ∂μS ∂(mg1StationaryWait lam μS) := by
  let π := mg1StationaryWait lam μS
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mg1StationaryWait hlam
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have _ : IsProbabilityMeasure (mg1IncrementLaw lam μS) :=
    isProbabilityMeasure_mg1IncrementLaw hlam
  have hinv := invariant_mg1StationaryWait hlam hS hrho
  have hcomp_eq : lindleyKernel (mg1IncrementLaw lam μS) ∘ₘ π =
      (π.prod (mg1IncrementLaw lam μS)).map (Function.uncurry lindleyStep) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.map_apply measurable_lindleyStep hs, Measure.prod_apply (measurable_lindleyStep hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [lindleyKernel_apply, Measure.map_apply (measurable_lindleyStep_left x) hs]; rfl
  have hf_int_step : Integrable (fun p : ℝ × ℝ ↦ f (lindleyStep p.1 p.2))
      (π.prod (mg1IncrementLaw lam μS)) :=
    Integrable.of_bound (hf_meas.comp measurable_lindleyStep).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ hf_bdd _ (lindleyStep_nonneg p.1 p.2))
  have hstep1 : ∫ w, f w ∂π =
      ∫ w, ∫ z, f (lindleyStep w z) ∂(mg1IncrementLaw lam μS) ∂π := by
    calc ∫ w, f w ∂π
        = ∫ w, f w ∂(lindleyKernel (mg1IncrementLaw lam μS) ∘ₘ π) := by rw [hinv.def]
      _ = ∫ w, f w ∂((π.prod (mg1IncrementLaw lam μS)).map (Function.uncurry lindleyStep)) := by
          rw [hcomp_eq]
      _ = ∫ p, f (lindleyStep p.1 p.2) ∂(π.prod (mg1IncrementLaw lam μS)) :=
          integral_map measurable_lindleyStep.aemeasurable hf_meas.aestronglyMeasurable
      _ = ∫ w, ∫ z, f (lindleyStep w z) ∂(mg1IncrementLaw lam μS) ∂π :=
          integral_prod _ hf_int_step
  have hstep2 (w : ℝ) : ∫ z, f (lindleyStep w z) ∂(mg1IncrementLaw lam μS) =
      ∫ s, ∫ a, f (max 0 (w + s - a)) ∂(expMeasure lam) ∂μS := by
    have hf_sub : Integrable (fun q : ℝ × ℝ ↦ f (lindleyStep w (q.1 - q.2)))
        (μS.prod (expMeasure lam)) :=
      Integrable.of_bound
        ((hf_meas.comp (measurable_lindleyStep_left w)).comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable 1
        (ae_of_all _ fun q ↦ hf_bdd _ (lindleyStep_nonneg _ _))
    have hmap := integral_map (μ := μS.prod (expMeasure lam))
      (φ := fun p : ℝ × ℝ ↦ p.1 - p.2) (f := fun z ↦ f (lindleyStep w z))
      (by fun_prop) (hf_meas.comp (measurable_lindleyStep_left w)).aestronglyMeasurable
    rw [mg1IncrementLaw_def, hmap, integral_prod _ hf_sub]
    refine integral_congr_ae (ae_of_all _ fun s ↦ integral_congr_ae (ae_of_all _ fun a ↦ ?_))
    simp only [lindleyStep_apply, add_sub_assoc]
  rw [hstep1]
  exact integral_congr_ae (ae_of_all _ hstep2)

/-- Under subcritical traffic intensity $\rho < 1$ and nonnegative service times, the idle-server
probability satisfies $\pi_W(\{0\}) = \varphi_W(\lambda)\,\varphi_S(\lambda)$. -/
theorem mg1StationaryWait_real_singleton_zero_eq_mul_laplace {μS : Measure ℝ}
    [IsProbabilityMeasure μS] (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam)
    (hS : Integrable id μS) (hrho : mg1TrafficIntensity lam μS < 1) :
    (mg1StationaryWait lam μS).real {0} =
      mg1WaitLaplace lam μS lam * serviceLaplace μS lam := by
  let π := mg1StationaryWait lam μS
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mg1StationaryWait hlam
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let ind0 : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ ↦ 1)
  have hind0_meas : Measurable ind0 := measurable_const.indicator (MeasurableSet.singleton 0)
  have hind0_bdd (x : ℝ) (_ : 0 ≤ x) : ‖ind0 x‖ ≤ 1 := by
    by_cases hx : x = 0 <;> simp [ind0, hx]
  have hreal : π.real {0} = ∫ w, ind0 w ∂π := by
    change π.real {0} = ∫ w, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) w ∂π
    rw [integral_indicator_one (MeasurableSet.singleton 0)]
  have hprod := integral_mg1StationaryWait_eq_prod hlam hS hrho hind0_meas hind0_bdd
  have hinner (u : ℝ) (hu : 0 ≤ u) :
      ∫ a, ind0 (max 0 (u - a)) ∂(expMeasure lam) = Real.exp (-(lam * u)) := by
    have hind_eq : (fun a ↦ ind0 (max 0 (u - a))) = (Set.Ici u).indicator (1 : ℝ → ℝ) := by
      ext a
      by_cases ha : u ≤ a
      · have h0 : max 0 (u - a) = 0 := max_eq_left (sub_nonpos.mpr ha)
        dsimp only [ind0]
        rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr h0), Set.indicator_of_mem ha]
        rfl
      · simp [ind0, ha]
    rw [hind_eq, integral_indicator_one measurableSet_Ici]
    have hIci_Ioi : (Set.Ici u : Set ℝ) =ᵐ[expMeasure lam] Set.Ioi u := by
      have hne : ∀ᵐ x ∂expMeasure lam, x ≠ u := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with x hx
      exact ⟨fun h ↦ lt_of_le_of_ne h hx.symm, fun h ↦ le_of_lt h⟩
    rw [measureReal_congr hIci_Ioi, measureReal_Ioi_expMeasure hlam u, ite_eq_left hu]
  have hS_exp : Integrable (fun s ↦ Real.exp (-(lam * s))) μS :=
    integrable_exp_neg_mul_of_nonneg hsupp hlam.le
  have hW_exp : Integrable (fun w ↦ Real.exp (-(lam * w))) π :=
    integrable_exp_neg_mul_of_nonneg (mg1StationaryWait_Iio_zero lam μS) hlam.le
  rw [hreal, hprod]
  have houter : ∫ w, ∫ s, ∫ a, ind0 (max 0 (w + s - a)) ∂(expMeasure lam) ∂μS ∂π =
      ∫ w, Real.exp (-(lam * w)) * serviceLaplace μS lam ∂π := by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_of_Iio_zero (mg1StationaryWait_Iio_zero lam μS)] with w hw
    calc ∫ s, ∫ a, ind0 (max 0 (w + s - a)) ∂(expMeasure lam) ∂μS
        = ∫ s, Real.exp (-(lam * w)) * Real.exp (-(lam * s)) ∂μS := by
          refine integral_congr_ae ?_
          filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
          rw [hinner (w + s) (add_nonneg hw hs), mul_add, neg_add, Real.exp_add]
      _ = Real.exp (-(lam * w)) * serviceLaplace μS lam := by
          rw [integral_const_mul, serviceLaplace_apply]
  rw [houter, integral_mul_const, mg1WaitLaplace_apply]

/-- Takács / Pollaczek–Khinchin functional equation for $\theta > 0$ with $\theta \ne \lambda$:
$(\theta - \lambda(1 - \varphi_S(\theta)))\,\varphi_W(\theta) = \theta\,\pi_W(\{0\})$. -/
theorem sub_mul_mg1WaitLaplace_eq_mul_real_singleton_zero {μS : Measure ℝ}
    [IsProbabilityMeasure μS] (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam)
    (hS : Integrable id μS) (hrho : mg1TrafficIntensity lam μS < 1) {θ : ℝ} (hθ : 0 < θ)
    (hne : θ ≠ lam) :
    (θ - lam * (1 - serviceLaplace μS θ)) * mg1WaitLaplace lam μS θ =
      θ * (mg1StationaryWait lam μS).real {0} := by
  let π := mg1StationaryWait lam μS
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mg1StationaryWait hlam
  have hprod := integral_mg1StationaryWait_eq_prod hlam hS hrho
    (f := fun x ↦ Real.exp (-(θ * x))) (by fun_prop) (fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hθ.le hx))
  have hS_lam : Integrable (fun s ↦ Real.exp (-(lam * s))) μS :=
    integrable_exp_neg_mul_of_nonneg hsupp hlam.le
  have hS_θ : Integrable (fun s ↦ Real.exp (-(θ * s))) μS :=
    integrable_exp_neg_mul_of_nonneg hsupp hθ.le
  have hW_lam : Integrable (fun w ↦ Real.exp (-(lam * w))) π :=
    integrable_exp_neg_mul_of_nonneg (mg1StationaryWait_Iio_zero lam μS) hlam.le
  have hW_θ : Integrable (fun w ↦ Real.exp (-(θ * w))) π :=
    integrable_exp_neg_mul_of_nonneg (mg1StationaryWait_Iio_zero lam μS) hθ.le
  have hmid (w : ℝ) (hw : 0 ≤ w) :
      ∫ s, ∫ a, Real.exp (-(θ * max 0 (w + s - a))) ∂(expMeasure lam) ∂μS =
        (θ * Real.exp (-(lam * w)) * serviceLaplace μS lam -
          lam * Real.exp (-(θ * w)) * serviceLaplace μS θ) / (θ - lam) := by
    have hcongr : ∫ s, ∫ a, Real.exp (-(θ * max 0 (w + s - a))) ∂(expMeasure lam) ∂μS =
        ∫ s, ((θ * Real.exp (-(lam * w))) * Real.exp (-(lam * s)) -
          (lam * Real.exp (-(θ * w))) * Real.exp (-(θ * s))) / (θ - lam) ∂μS := by
      refine integral_congr_ae ?_
      filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
      rw [integral_exp_neg_mul_max_zero_sub_expMeasure hlam (add_nonneg hw hs) hθ hne]
      have e1 : Real.exp (-(lam * (w + s))) = Real.exp (-(lam * w)) * Real.exp (-(lam * s)) := by
        rw [mul_add, neg_add, Real.exp_add]
      have e2 : Real.exp (-(θ * (w + s))) = Real.exp (-(θ * w)) * Real.exp (-(θ * s)) := by
        rw [mul_add, neg_add, Real.exp_add]
      rw [e1, e2]; ring
    rw [hcongr, integral_div, integral_sub (hS_lam.const_mul _) (hS_θ.const_mul _),
      integral_const_mul, integral_const_mul, serviceLaplace_apply, serviceLaplace_apply]
  have heq : mg1WaitLaplace lam μS θ =
      (θ * mg1WaitLaplace lam μS lam * serviceLaplace μS lam -
        lam * mg1WaitLaplace lam μS θ * serviceLaplace μS θ) / (θ - lam) := by
    calc mg1WaitLaplace lam μS θ
        = ∫ w, Real.exp (-(θ * w)) ∂π := mg1WaitLaplace_apply lam μS θ
      _ = ∫ w, ((θ * serviceLaplace μS lam) * Real.exp (-(lam * w)) -
            (lam * serviceLaplace μS θ) * Real.exp (-(θ * w))) / (θ - lam) ∂π := by
          rw [hprod]
          refine integral_congr_ae ?_
          filter_upwards [ae_nonneg_of_Iio_zero (mg1StationaryWait_Iio_zero lam μS)] with w hw
          rw [hmid w hw]; ring
      _ = (θ * mg1WaitLaplace lam μS lam * serviceLaplace μS lam -
            lam * mg1WaitLaplace lam μS θ * serviceLaplace μS θ) / (θ - lam) := by
          rw [integral_div, integral_sub (hW_lam.const_mul _) (hW_θ.const_mul _),
            integral_const_mul, integral_const_mul, ← mg1WaitLaplace_apply,
            ← mg1WaitLaplace_apply]
          ring
  have hne' : θ - lam ≠ 0 := sub_ne_zero.mpr hne
  have hclear := (eq_div_iff hne').mp heq
  rw [mg1StationaryWait_real_singleton_zero_eq_mul_laplace hsupp hlam hS hrho]
  linarith

/-- Positivity of the Pollaczek–Khinchin denominator $\theta - \lambda(1 - \varphi_S(\theta)) > 0$
for all $\theta > 0$ when $\rho = \lambda \mathbb{E}[S] < 1$. -/
theorem sub_mul_one_sub_serviceLaplace_pos {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) {θ : ℝ} (hθ : 0 < θ) :
    0 < θ - lam * (1 - serviceLaplace μS θ) := by
  have hS_θ : Integrable (fun s ↦ Real.exp (-(θ * s))) μS :=
    integrable_exp_neg_mul_of_nonneg hsupp hθ.le
  have hle : 1 - serviceLaplace μS θ ≤ θ * ∫ s, s ∂μS := by
    have h1 : (1 : ℝ) - serviceLaplace μS θ = ∫ s, (1 - Real.exp (-(θ * s))) ∂μS := by
      rw [serviceLaplace_apply, integral_sub (integrable_const 1) hS_θ, integral_const,
        probReal_univ, one_smul]
    have h2 : θ * ∫ s, s ∂μS = ∫ s, θ * s ∂μS := (integral_const_mul θ _).symm
    rw [h1, h2]
    refine integral_mono_ae ((integrable_const 1).sub hS_θ) (hS.const_mul θ)
      (ae_of_all _ fun s ↦ ?_)
    linarith [Real.add_one_le_exp (-(θ * s))]
  have hmul : lam * (1 - serviceLaplace μS θ) ≤ mg1TrafficIntensity lam μS * θ := by
    calc lam * (1 - serviceLaplace μS θ)
        ≤ lam * (θ * ∫ s, s ∂μS) := mul_le_mul_of_nonneg_left hle hlam.le
      _ = mg1TrafficIntensity lam μS * θ := by rw [mg1TrafficIntensity_def]; ring
  nlinarith

private lemma tendsto_one_sub_exp_neg_mul_div (s : ℝ) :
    Tendsto (fun θ : ℝ ↦ (1 - Real.exp (-(θ * s))) / θ) (𝓝[>] 0) (𝓝 s) := by
  have hd : HasDerivAt (fun θ : ℝ ↦ 1 - Real.exp (-(θ * s))) s 0 := by
    have h0 := (((hasDerivAt_id (0 : ℝ)).mul_const s).neg.exp).const_sub (1 : ℝ)
    convert h0 using 1 <;> simp
  have hslope := hd.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  simp [slope_def_field]

private lemma tendsto_one_sub_serviceLaplace_div {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) (hS : Integrable id μS) :
    Tendsto (fun θ : ℝ ↦ (1 - serviceLaplace μS θ) / θ) (𝓝[>] 0) (𝓝 (∫ s, s ∂μS)) := by
  have heq : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      (1 - serviceLaplace μS θ) / θ = ∫ s, (1 - Real.exp (-(θ * s))) / θ ∂μS := by
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    have hS_θ : Integrable (fun s ↦ Real.exp (-(θ * s))) μS :=
      integrable_exp_neg_mul_of_nonneg hsupp hθ.le
    have h1 : (1 : ℝ) - serviceLaplace μS θ = ∫ s, (1 - Real.exp (-(θ * s))) ∂μS := by
      rw [serviceLaplace_apply, integral_sub (integrable_const 1) hS_θ, integral_const,
        probReal_univ, one_smul]
    rw [h1, ← integral_div]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  refine tendsto_integral_filter_of_dominated_convergence id ?_ ?_ hS ?_
  · exact Eventually.of_forall fun θ ↦ (by fun_prop : Continuous fun s ↦ _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
    have hnn : 0 ≤ (1 - Real.exp (-(θ * s))) / θ :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le hs))))
        hθ.le
    have hle : (1 - Real.exp (-(θ * s))) / θ ≤ s :=
      (div_le_iff₀ hθ).mpr (by linarith [Real.add_one_le_exp (-(θ * s))])
    rwa [Real.norm_of_nonneg hnn]
  · filter_upwards with s
    exact tendsto_one_sub_exp_neg_mul_div s

/-- **Idle-server probability theorem**: under subcritical traffic intensity $\rho < 1$ and
nonnegative service times, $\pi_W(\{0\}) = 1 - \rho$. -/
theorem mg1StationaryWait_real_singleton_zero {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    (mg1StationaryWait lam μS).real {0} = 1 - mg1TrafficIntensity lam μS := by
  let π := mg1StationaryWait lam μS
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mg1StationaryWait hlam
  have hW_lim : Tendsto (mg1WaitLaplace lam μS) (𝓝[>] 0) (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _w : ℝ, (1 : ℝ) ∂π := by simp
    rw [h1]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · exact Eventually.of_forall fun θ ↦
        (by fun_prop : Continuous fun w ↦ Real.exp (-(θ * w))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      filter_upwards [ae_nonneg_of_Iio_zero (mg1StationaryWait_Iio_zero lam μS)] with w hw
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hθ.le hw)
    · filter_upwards with w
      simpa using ((continuous_id.mul continuous_const).neg.rexp).tendsto 0 |>.mono_left
        nhdsWithin_le_nhds
  have hS_lim := tendsto_one_sub_serviceLaplace_div hsupp hS
  have hLHS_lim : Tendsto (fun θ : ℝ ↦
      (1 - lam * ((1 - serviceLaplace μS θ) / θ)) * mg1WaitLaplace lam μS θ)
      (𝓝[>] 0) (𝓝 (1 - mg1TrafficIntensity lam μS)) := by
    have hval : (1 - lam * ∫ s, s ∂μS) * 1 = 1 - mg1TrafficIntensity lam μS := by
      rw [mg1TrafficIntensity_def, mul_one]
    rw [← hval]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hS_lim)).mul hW_lim
  have hev : (fun θ : ℝ ↦ (1 - lam * ((1 - serviceLaplace μS θ) / θ)) * mg1WaitLaplace lam μS θ)
      =ᶠ[𝓝[>] 0] fun _ ↦ π.real {0} := by
    have hmem : Set.Ioo (0 : ℝ) lam ∈ 𝓝[>] 0 := by
      rw [← Set.Ioi_inter_Iio]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlam))
    filter_upwards [hmem] with θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hne : θ ≠ lam := hθ.2.ne
    have hrel := sub_mul_mg1WaitLaplace_eq_mul_real_singleton_zero hsupp hlam hS hrho hθ0 hne
    have hdiv : (1 - lam * ((1 - serviceLaplace μS θ) / θ)) * mg1WaitLaplace lam μS θ =
        ((θ - lam * (1 - serviceLaplace μS θ)) * mg1WaitLaplace lam μS θ) / θ := by
      field_simp [hθ0.ne']
    rw [hdiv, hrel, mul_div_cancel_left₀ _ hθ0.ne']
  exact (tendsto_nhds_unique (hLHS_lim.congr' hev) tendsto_const_nhds).symm

/-- **Pollaczek–Khinchin Laplace–Stieltjes transform**: for all $\theta > 0$ under subcritical
traffic intensity $\rho < 1$ and nonnegative service times,
$\varphi_W(\theta) = \frac{(1 - \rho)\theta}{\theta - \lambda(1 - \varphi_S(\theta))}$. -/
theorem mg1WaitLaplace_eq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS : Integrable id μS)
    (hrho : mg1TrafficIntensity lam μS < 1) {θ : ℝ} (hθ : 0 < θ) :
    mg1WaitLaplace lam μS θ =
      ((1 - mg1TrafficIntensity lam μS) * θ) / (θ - lam * (1 - serviceLaplace μS θ)) := by
  let denom (t : ℝ) : ℝ := t - lam * (1 - serviceLaplace μS t)
  have hne_formula {t : ℝ} (ht : 0 < t) (htne : t ≠ lam) :
      mg1WaitLaplace lam μS t = ((1 - mg1TrafficIntensity lam μS) * t) / denom t := by
    have hpos := sub_mul_one_sub_serviceLaplace_pos hsupp hlam hS hrho ht
    have hrel := sub_mul_mg1WaitLaplace_eq_mul_real_singleton_zero hsupp hlam hS hrho ht htne
    rw [mg1StationaryWait_real_singleton_zero hsupp hlam hS hrho] at hrel
    rw [eq_div_iff hpos.ne', mul_comm]
    linarith
  by_cases htl : θ = lam
  · rw [htl]
    have _ : IsProbabilityMeasure (mg1StationaryWait lam μS) :=
      isProbabilityMeasure_mg1StationaryWait hlam
    have hcont_W : ContinuousAt (mg1WaitLaplace lam μS) lam :=
      continuousAt_laplace_of_nonneg (mg1StationaryWait_Iio_zero lam μS) hlam
    have hcont_S : ContinuousAt (serviceLaplace μS) lam :=
      continuousAt_laplace_of_nonneg hsupp hlam
    have hcont_denom : ContinuousAt denom lam :=
      continuousAt_id.sub (continuousAt_const.mul (continuousAt_const.sub hcont_S))
    have hpos_lam := sub_mul_one_sub_serviceLaplace_pos hsupp hlam hS hrho hlam
    have hcont_RHS : ContinuousAt
        (fun t ↦ ((1 - mg1TrafficIntensity lam μS) * t) / denom t) lam :=
      (continuousAt_const.mul continuousAt_id).div hcont_denom hpos_lam.ne'
    have hev : mg1WaitLaplace lam μS =ᶠ[𝓝[≠] lam]
        fun t ↦ ((1 - mg1TrafficIntensity lam μS) * t) / denom t := by
      have hmem : Set.Ioi (0 : ℝ) ∩ {lam}ᶜ ∈ 𝓝[≠] lam :=
        inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hlam)) self_mem_nhdsWithin
      filter_upwards [hmem] with t ht
      exact hne_formula ht.1 ht.2
    exact tendsto_nhds_unique (hcont_W.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont_RHS.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · exact hne_formula hθ htl

end PollaczekKhinchinLST

/-! ### 3. Pollaczek–Khinchin Mean Waiting and Response Time Theorems -/

section PollaczekKhinchinMean

private lemma sub_add_exp_neg_nonneg (x : ℝ) : 0 ≤ x - 1 + Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma hasDerivAt_sub_one_add_exp_neg (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u - 1 + Real.exp (-u)) (1 - Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  simpa [sub_eq_add_neg] using h1.fun_add h2

private lemma sub_add_exp_neg_le_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    x - 1 + Real.exp (-x) ≤ x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (t - 1 + Real.exp (-t))
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t ↦ ?_) fun t ↦ ?_
    · fun_prop
    · have hd : HasDerivAt g (t - 1 + Real.exp (-t)) t := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        exact (h1.fun_sub (hasDerivAt_sub_one_add_exp_neg t)).congr_deriv (by ring)
      rw [hd.deriv]
      exact sub_add_exp_neg_nonneg t
  have h0 : g 0 ≤ g x := hg_mono hx
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub,
    neg_zero, Real.exp_zero] at h0
  linarith

private lemma sq_div_two_sub_le_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 - (x - 1 + Real.exp (-x)) ≤ x ^ 3 / 6 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - (t ^ 2 / 2 - (t - 1 + Real.exp (-t)))
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have hd : HasDerivAt g (t ^ 2 / 2 - (t - 1 + Real.exp (-t))) t := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (t ^ 2 / 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const 6).congr_deriv ?_
        norm_num; ring
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - (t - 1 + Real.exp (-t)))
          (t - 1 + Real.exp (-t)) t := by
        have h2a : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        exact (h2a.fun_sub (hasDerivAt_sub_one_add_exp_neg t)).congr_deriv (by ring)
      exact h1.fun_sub h2
    rw [hd.deriv]
    exact sub_nonneg.mpr (sub_add_exp_neg_le_sq_div_two (interior_subset ht))
  have h0 : g 0 ≤ g x := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub,
    neg_zero, Real.exp_zero] at h0
  linarith

private lemma tendsto_sub_add_exp_neg_div_sq (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun θ : ℝ ↦ (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2) (𝓝[>] 0) (𝓝 (s ^ 2 / 2)) := by
  have hlo : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      s ^ 2 / 2 - θ * s ^ 3 / 6 ≤ (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    have h3 := sq_div_two_sub_le_cube_div_six (mul_nonneg hθ.le hs)
    have hdiv := div_le_div_of_nonneg_right h3 (pow_pos hθ 2).le
    have hl : (s ^ 2 / 2 - (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2) =
        ((θ * s) ^ 2 / 2 - (θ * s - 1 + Real.exp (-(θ * s)))) / θ ^ 2 := by
      field_simp [hθ.ne']
    have hr : ((θ * s) ^ 3 / 6) / θ ^ 2 = θ * s ^ 3 / 6 := by
      field_simp [hθ.ne']
    linarith
  have hhi : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2 ≤ s ^ 2 / 2 := by
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    have h2 := sub_add_exp_neg_le_sq_div_two (mul_nonneg hθ.le hs)
    have hdiv := div_le_div_of_nonneg_right h2 (pow_pos hθ 2).le
    have hr : ((θ * s) ^ 2 / 2) / θ ^ 2 = s ^ 2 / 2 := by field_simp [hθ.ne']
    linarith
  have hlim_lo : Tendsto (fun θ : ℝ ↦ s ^ 2 / 2 - θ * s ^ 3 / 6) (𝓝[>] 0) (𝓝 (s ^ 2 / 2)) := by
    have hid : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((hid.mul_const (s ^ 3)).div_const 6).const_sub (s ^ 2 / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi

private lemma tendsto_one_sub_mg1WaitLaplace_div {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS2 : MemLp id 2 μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    Tendsto (fun θ : ℝ ↦ (1 - mg1WaitLaplace lam μS θ) / θ)
      (𝓝[>] 0) (𝓝 (mg1MeanWaitFormula lam μS)) := by
  have hS : Integrable id μS := memLp_one_iff_integrable.mp (hS2.mono_exponent one_le_two)
  have hS_sq : Integrable (fun s : ℝ ↦ s ^ 2) μS :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mp hS2
  have hnum_lim : Tendsto (fun θ : ℝ ↦
      lam * ∫ s, (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2 ∂μS)
      (𝓝[>] 0) (𝓝 (lam * ((∫ s, s ^ 2 ∂μS) / 2))) := by
    refine tendsto_const_nhds.mul ?_
    have hbound : Integrable (fun s : ℝ ↦ s ^ 2 / 2) μS := hS_sq.div_const 2
    rw [show (∫ s, s ^ 2 ∂μS) / 2 = ∫ s, s ^ 2 / 2 ∂μS by rw [integral_div]]
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ s ^ 2 / 2) ?_ ?_
      hbound ?_
    · exact Eventually.of_forall fun θ ↦ (by fun_prop : Continuous fun s ↦ _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
      have hnn : 0 ≤ (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2 :=
        div_nonneg (sub_add_exp_neg_nonneg _) (pow_pos hθ 2).le
      have hle : (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2 ≤ s ^ 2 / 2 := by
        have h2 := sub_add_exp_neg_le_sq_div_two (mul_nonneg hθ.le hs)
        have hdiv := div_le_div_of_nonneg_right h2 (pow_pos hθ 2).le
        have hr : ((θ * s) ^ 2 / 2) / θ ^ 2 = s ^ 2 / 2 := by field_simp [hθ.ne']
        linarith
      rwa [Real.norm_of_nonneg hnn]
    · filter_upwards [ae_nonneg_of_Iio_zero hsupp] with s hs
      exact tendsto_sub_add_exp_neg_div_sq s hs
  have hden_lim : Tendsto (fun θ : ℝ ↦ 1 - lam * ((1 - serviceLaplace μS θ) / θ))
      (𝓝[>] 0) (𝓝 (1 - mg1TrafficIntensity lam μS)) := by
    simpa [mg1TrafficIntensity_def] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_one_sub_serviceLaplace_div hsupp hS))
  have hquot_lim : Tendsto (fun θ : ℝ ↦
      (lam * ∫ s, (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2 ∂μS) /
        (1 - lam * ((1 - serviceLaplace μS θ) / θ)))
      (𝓝[>] 0) (𝓝 (mg1MeanWaitFormula lam μS)) := by
    have hval : (lam * ((∫ s, s ^ 2 ∂μS) / 2)) / (1 - mg1TrafficIntensity lam μS) =
        mg1MeanWaitFormula lam μS := by
      rw [mg1MeanWaitFormula_def]
      field_simp [sub_ne_zero.mpr hrho.ne']
    rw [← hval]
    exact hnum_lim.div hden_lim (sub_ne_zero.mpr hrho.ne')
  refine hquot_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hS_θ : Integrable (fun s ↦ Real.exp (-(θ * s))) μS :=
    integrable_exp_neg_mul_of_nonneg hsupp hθ.le
  have hden_pos := sub_mul_one_sub_serviceLaplace_pos hsupp hlam hS hrho hθ
  have hnum_eq : lam * ∫ s, (θ * s - 1 + Real.exp (-(θ * s))) / θ ^ 2 ∂μS =
      (mg1TrafficIntensity lam μS * θ - lam * (1 - serviceLaplace μS θ)) / θ ^ 2 := by
    have hS' : Integrable (fun s : ℝ ↦ s) μS := hS
    have hint : ∫ s, (θ * s - 1 + Real.exp (-(θ * s))) ∂μS =
        θ * ∫ s, s ∂μS - (1 - serviceLaplace μS θ) := by
      have hi1 : Integrable (fun s ↦ θ * s - 1) μS := (hS'.const_mul θ).sub (integrable_const 1)
      rw [integral_add hi1 hS_θ, integral_sub (hS'.const_mul θ) (integrable_const 1),
        integral_const_mul, integral_const, probReal_univ, one_smul, serviceLaplace_apply]
      ring
    rw [integral_div, hint, mg1TrafficIntensity_def]
    ring
  have hden_eq : 1 - lam * ((1 - serviceLaplace μS θ) / θ) =
      (θ - lam * (1 - serviceLaplace μS θ)) / θ := by
    field_simp [hθ.ne']
  rw [hnum_eq, hden_eq, mg1WaitLaplace_eq hsupp hlam hS hrho hθ]
  field_simp [hθ.ne', hden_pos.ne']
  ring

private lemma intervalIntegral_exp_neg_mul {t w : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..w, Real.exp (-(t * u)) = (1 - Real.exp (-(t * w))) / t := by
  have hderiv : ∀ x ∈ Set.uIcc 0 w,
      HasDerivAt (fun u ↦ -Real.exp (-(t * u)) / t) (Real.exp (-(t * x))) x := fun x _ ↦ by
    have hd : HasDerivAt (fun u ↦ -Real.exp (-(t * u)) / t)
        (-(Real.exp (-(t * x)) * -(t * 1)) / t) x :=
      ((((hasDerivAt_id x).const_mul t).neg.exp).neg).div_const t
    refine hd.congr_deriv ?_
    field_simp [ht.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 w)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

private lemma antitoneOn_one_sub_exp_neg_mul_div {w : ℝ} (hw : 0 ≤ w) :
    AntitoneOn (fun t : ℝ ↦ (1 - Real.exp (-(t * w))) / t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [← intervalIntegral_exp_neg_mul ht₁, ← intervalIntegral_exp_neg_mul ht₂]
  refine intervalIntegral.integral_mono_on hw
    (Continuous.intervalIntegrable (by fun_prop) 0 w)
    (Continuous.intervalIntegrable (by fun_prop) 0 w) fun u hu ↦ ?_
  exact Real.exp_le_exp.mpr (by nlinarith [hu.1])

private lemma lintegral_id_mg1StationaryWait_eq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS2 : MemLp id 2 μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    ∫⁻ w, ENNReal.ofReal w ∂(mg1StationaryWait lam μS) =
      ENNReal.ofReal (mg1MeanWaitFormula lam μS) := by
  let π := mg1StationaryWait lam μS
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mg1StationaryWait hlam
  let θ : ℕ → ℝ := fun n ↦ lam / (n + 2 : ℝ)
  have hθ_pos (n : ℕ) : 0 < θ n := div_pos hlam (by positivity)
  have hθ_anti : Antitone θ := fun m n hmn ↦
    div_le_div_of_nonneg_left hlam.le (by positivity) (by gcongr)
  have hθ_lim : Tendsto θ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hθ_pos⟩
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [θ] using tendsto_const_nhds.div_atTop hnat
  let f : ℕ → ℝ → ℝ := fun n w ↦ (1 - Real.exp (-(θ n * w))) / θ n
  let F : ℕ → ℝ → ℝ≥0∞ := fun n w ↦ ENNReal.ofReal (f n w)
  have hF_meas (n : ℕ) : AEMeasurable (F n) π :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable (f n))).aemeasurable
  have hF_mono : ∀ᵐ w ∂π, Monotone fun n ↦ F n w := by
    filter_upwards [ae_nonneg_of_Iio_zero (mg1StationaryWait_Iio_zero lam μS)] with w hw m n hmn
    exact ENNReal.ofReal_le_ofReal
      (antitoneOn_one_sub_exp_neg_mul_div hw (hθ_pos n) (hθ_pos m) (hθ_anti hmn))
  have hF_tendsto : ∀ᵐ w ∂π, Tendsto (fun n ↦ F n w) atTop (𝓝 (ENNReal.ofReal w)) := by
    filter_upwards with w
    exact (ENNReal.continuous_ofReal.tendsto w).comp
      ((tendsto_one_sub_exp_neg_mul_div w).comp hθ_lim)
  have hl_lim := lintegral_tendsto_of_tendsto_of_monotone hF_meas hF_mono hF_tendsto
  have hl_eq (n : ℕ) : ∫⁻ w, F n w ∂π =
      ENNReal.ofReal ((1 - mg1WaitLaplace lam μS (θ n)) / θ n) := by
    have hW_int : Integrable (fun w ↦ Real.exp (-(θ n * w))) π :=
      integrable_exp_neg_mul_of_nonneg (mg1StationaryWait_Iio_zero lam μS) (hθ_pos n).le
    have hf_int : Integrable (f n) π :=
      ((integrable_const 1).sub hW_int).div_const (θ n)
    have hf_nn : 0 ≤ᵐ[π] f n := by
      filter_upwards [ae_nonneg_of_Iio_zero (mg1StationaryWait_Iio_zero lam μS)] with w hw
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (hθ_pos n).le hw)))) (hθ_pos n).le
    have hint_eq : ∫ w, f n w ∂π = (1 - mg1WaitLaplace lam μS (θ n)) / θ n := by
      simp only [f]
      rw [integral_div, integral_sub (integrable_const 1) hW_int, integral_const, probReal_univ,
        one_smul, mg1WaitLaplace_apply]
    rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  have hr_lim : Tendsto (fun n ↦ ∫⁻ w, F n w ∂π) atTop
      (𝓝 (ENNReal.ofReal (mg1MeanWaitFormula lam μS))) := by
    simp_rw [hl_eq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_one_sub_mg1WaitLaplace_div hsupp hlam hS2 hrho).comp hθ_lim)
  exact tendsto_nhds_unique hl_lim hr_lim

/-- **Integrability of the stationary $M/G/1$ waiting time**: under subcritical traffic intensity
$\rho < 1$, nonnegative service times, and finite second service moment $S \in L^2(\mu_S)$, the
identity function is integrable with respect to `mg1StationaryWait lam μS`. -/
theorem integrable_id_mg1StationaryWait {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS2 : MemLp id 2 μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    Integrable id (mg1StationaryWait lam μS) := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  change ∫⁻ w, ‖w‖ₑ ∂mg1StationaryWait lam μS < ∞
  have heq : (fun w : ℝ ↦ ‖w‖ₑ) =ᵐ[mg1StationaryWait lam μS] fun w ↦ ENNReal.ofReal w := by
    filter_upwards [ae_nonneg_of_Iio_zero (mg1StationaryWait_Iio_zero lam μS)] with w hw
    exact Real.eNorm_eq_ofReal hw
  rw [lintegral_congr_ae heq, lintegral_id_mg1StationaryWait_eq hsupp hlam hS2 hrho]
  exact ENNReal.ofReal_lt_top

/-- **Pollaczek–Khinchin mean waiting-time formula**: under $\rho < 1$, nonnegative service times,
and $S \in L^2(\mu_S)$,
$\int w\,\pi_W(\mathrm{d}w) = \frac{\lambda \mathbb{E}[S^2]}{2(1 - \rho)}$. -/
theorem integral_id_mg1StationaryWait {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS2 : MemLp id 2 μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    ∫ w, w ∂(mg1StationaryWait lam μS) = mg1MeanWaitFormula lam μS := by
  have hW_int := integrable_id_mg1StationaryWait hsupp hlam hS2 hrho
  have hW_nn : 0 ≤ᵐ[mg1StationaryWait lam μS] id :=
    ae_nonneg_of_Iio_zero (mg1StationaryWait_Iio_zero lam μS)
  have hformula_nn : 0 ≤ mg1MeanWaitFormula lam μS := by
    rw [mg1MeanWaitFormula_def]
    exact div_nonneg (mul_nonneg hlam.le (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by positivity) (sub_pos.mpr hrho).le)
  have heq := ofReal_integral_eq_lintegral_ofReal hW_int hW_nn
  change ENNReal.ofReal (∫ w, w ∂mg1StationaryWait lam μS) =
    ∫⁻ w, ENNReal.ofReal w ∂mg1StationaryWait lam μS at heq
  rw [lintegral_id_mg1StationaryWait_eq hsupp hlam hS2 hrho] at heq
  have h1 := congrArg ENNReal.toReal heq
  have hW_int_nn : 0 ≤ ∫ w, w ∂mg1StationaryWait lam μS := integral_nonneg_of_ae hW_nn
  rw [ENNReal.toReal_ofReal hW_int_nn, ENNReal.toReal_ofReal hformula_nn] at h1
  exact h1

/-- **Pollaczek–Khinchin mean response-time formula**: under $\rho < 1$, nonnegative service times,
and $S \in L^2(\mu_S)$,
$\int w\,\pi_W(\mathrm{d}w) + \int s\,\mu_S(\mathrm{d}s) = \mathrm{mg1MeanResponseTime}$. -/
theorem integral_id_add_mg1StationaryWait {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS2 : MemLp id 2 μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    (∫ w, w ∂(mg1StationaryWait lam μS)) + (∫ s, s ∂μS) = mg1MeanResponseTime lam μS := by
  rw [integral_id_mg1StationaryWait hsupp hlam hS2 hrho, mg1MeanResponseTime_def]

end PollaczekKhinchinMean

/-! ### 4. Canonical $M/M/1$, $M/D/1$, and $M/\Gamma/1$ Specializations and Witnesses -/

section Specializations

private lemma expMeasure_Iio_zero (μ : ℝ) : expMeasure μ (Set.Iio 0) = 0 := by
  rw [show (Set.Iio (0 : ℝ)) = {a : ℝ | ¬ (0 : ℝ) ≤ a} by ext a; simp, ← ae_iff]
  filter_upwards [ae_pos_expMeasure μ] with x hx
  exact hx.le

private lemma gammaMeasure_Iio_zero (k r : ℝ) : gammaMeasure k r (Set.Iio 0) = 0 := by
  rw [show (Set.Iio (0 : ℝ)) = {a : ℝ | ¬ (0 : ℝ) ≤ a} by ext a; simp, ← ae_iff]
  filter_upwards [ae_pos_gammaMeasure k r] with x hx
  exact hx.le

/-- Traffic intensity of the $M/M/1$ queue ($\mu_S = \mathrm{Exp}(\mu)$) is $\lambda / \mu$. -/
theorem mg1TrafficIntensity_expMeasure {lam μ : ℝ} (hμ : 0 < μ) :
    mg1TrafficIntensity lam (expMeasure μ) = lam / μ := by
  rw [mg1TrafficIntensity_def, integral_id_expMeasure hμ, div_eq_mul_inv]

/-- Service-time Laplace–Stieltjes transform for $\mathrm{Exp}(\mu)$ is $\mu / (\mu + \theta)$. -/
theorem serviceLaplace_expMeasure {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 ≤ θ) :
    serviceLaplace (expMeasure μ) θ = μ / (μ + θ) := by
  have h := mgf_id_expMeasure hμ (show -θ < μ by linarith)
  simpa [serviceLaplace_apply, mgf, neg_mul, sub_neg_eq_add] using h

/-- Stationary waiting-time Laplace–Stieltjes transform for the $M/M/1$ queue with
$0 < \lambda < \mu$. -/
theorem mg1WaitLaplace_expMeasure {lam μ θ : ℝ} (hlam : 0 < lam) (hlt : lam < μ)
    (hθ : 0 < θ) :
    mg1WaitLaplace lam (expMeasure μ) θ =
      (1 - lam / μ) * (μ + θ) / (μ - lam + θ) := by
  have hμ : 0 < μ := hlam.trans hlt
  have _ : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have hS : Integrable id (expMeasure μ) := by
    change Integrable (fun x : ℝ ↦ x) (expMeasure μ)
    simpa using integrable_pow_expMeasure hμ 1
  have hrho : mg1TrafficIntensity lam (expMeasure μ) < 1 := by
    rw [mg1TrafficIntensity_expMeasure hμ, div_lt_one hμ]; exact hlt
  rw [mg1WaitLaplace_eq (expMeasure_Iio_zero μ) hlam hS hrho hθ,
    mg1TrafficIntensity_expMeasure hμ, serviceLaplace_expMeasure hμ hθ.le]
  have hμθ : μ + θ ≠ 0 := by positivity
  have hden : μ - lam + θ ≠ 0 := by linarith
  have h1 : 1 - μ / (μ + θ) = θ / (μ + θ) := by field_simp; ring
  have h2 : θ - lam * (θ / (μ + θ)) = θ * (μ - lam + θ) / (μ + θ) := by field_simp; ring
  rw [h1, h2]
  field_simp

/-- **$M/M/1$ stationary mean waiting time**: for $0 < \lambda < \mu$,
$\int w\,\pi_W(\mathrm{d}w) = \frac{\lambda}{\mu(\mu - \lambda)}$. -/
theorem integral_id_mg1StationaryWait_expMeasure {lam μ : ℝ} (hlam : 0 < lam) (hlt : lam < μ) :
    ∫ w, w ∂(mg1StationaryWait lam (expMeasure μ)) = lam / (μ * (μ - lam)) := by
  have hμ : 0 < μ := hlam.trans hlt
  have _ : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have hrho : mg1TrafficIntensity lam (expMeasure μ) < 1 := by
    rw [mg1TrafficIntensity_expMeasure hμ, div_lt_one hμ]; exact hlt
  rw [integral_id_mg1StationaryWait (expMeasure_Iio_zero μ) hlam (memLp_id_expMeasure hμ) hrho,
    mg1MeanWaitFormula_def, mg1TrafficIntensity_expMeasure hμ, integral_sq_expMeasure hμ]
  have hsub : μ - lam ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp

/-- **$M/M/1$ stationary mean response time**: for $0 < \lambda < \mu$,
$\int w\,\pi_W(\mathrm{d}w) + \int s\,\mathrm{Exp}(\mu)(\mathrm{d}s) = (\mu - \lambda)^{-1}$. -/
theorem integral_id_add_mg1StationaryWait_expMeasure {lam μ : ℝ} (hlam : 0 < lam) (hlt : lam < μ) :
    (∫ w, w ∂(mg1StationaryWait lam (expMeasure μ))) +
      (∫ s, s ∂(expMeasure μ)) = (μ - lam)⁻¹ := by
  have hμ : 0 < μ := hlam.trans hlt
  rw [integral_id_mg1StationaryWait_expMeasure hlam hlt, integral_id_expMeasure hμ]
  have hsub : μ - lam ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp
  ring

/-- Traffic intensity of the $M/D/1$ queue ($\mu_S = \delta_d$) is $\lambda d$. -/
theorem mg1TrafficIntensity_dirac (lam d : ℝ) :
    mg1TrafficIntensity lam (Measure.dirac d) = lam * d := by
  simp [mg1TrafficIntensity_def]

/-- **$M/D/1$ stationary mean waiting time**: for $0 < \lambda$, $0 \le d$, and $\lambda d < 1$,
$\int w\,\pi_W(\mathrm{d}w) = \frac{\lambda d^2}{2(1 - \lambda d)}$. -/
theorem integral_id_mg1StationaryWait_dirac {lam d : ℝ} (hlam : 0 < lam) (hd : 0 ≤ d)
    (hrho : lam * d < 1) :
    ∫ w, w ∂(mg1StationaryWait lam (Measure.dirac d)) = lam * d ^ 2 / (2 * (1 - lam * d)) := by
  have hsupp : Measure.dirac d (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp [not_lt.mpr hd]
  have hS2 : MemLp id 2 (Measure.dirac d) :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr
      (integrable_dirac (by simp))
  have hrho' : mg1TrafficIntensity lam (Measure.dirac d) < 1 := by
    rwa [mg1TrafficIntensity_dirac]
  rw [integral_id_mg1StationaryWait hsupp hlam hS2 hrho', mg1MeanWaitFormula_def,
    mg1TrafficIntensity_dirac]
  simp

/-- **$M/D/1$ vs $M/M/1$ mean waiting-time comparison**: at equal mean service time $d = \mu^{-1}$,
the $M/D/1$ stationary mean waiting time is half the $M/M/1$ stationary mean waiting time. -/
theorem integral_id_mg1StationaryWait_dirac_eq_half_expMeasure {lam μ : ℝ}
    (hlam : 0 < lam) (hlt : lam < μ) :
    ∫ w, w ∂(mg1StationaryWait lam (Measure.dirac μ⁻¹)) =
      (1 / 2 : ℝ) * ∫ w, w ∂(mg1StationaryWait lam (expMeasure μ)) := by
  have hμ : 0 < μ := hlam.trans hlt
  have hrho : lam * μ⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hμ]; exact hlt
  rw [integral_id_mg1StationaryWait_dirac hlam (inv_nonneg.mpr hμ.le) hrho,
    integral_id_mg1StationaryWait_expMeasure hlam hlt]
  have hsub : μ - lam ≠ 0 := sub_ne_zero.mpr hlt.ne'
  field_simp

/-- Traffic intensity of the $M/\Gamma/1$ queue ($\mu_S = \Gamma(k, r)$) is $\lambda k / r$. -/
theorem mg1TrafficIntensity_gammaMeasure {lam k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    mg1TrafficIntensity lam (gammaMeasure k r) = lam * k / r := by
  rw [mg1TrafficIntensity_def, integral_id_gammaMeasure hk hr, mul_div_assoc]

/-- **$M/\Gamma/1$ stationary mean waiting time**: for $0 < \lambda$, $0 < k$, $0 < r$ with
$\lambda k / r < 1$,
$\int w\,\pi_W(\mathrm{d}w) = \frac{\lambda k (k + 1)}{2 r (r - \lambda k)}$. -/
theorem integral_id_mg1StationaryWait_gammaMeasure {lam k r : ℝ} (hlam : 0 < lam)
    (hk : 0 < k) (hr : 0 < r) (hrho : lam * k / r < 1) :
    ∫ w, w ∂(mg1StationaryWait lam (gammaMeasure k r)) =
      lam * k * (k + 1) / (2 * r * (r - lam * k)) := by
  have _ : IsProbabilityMeasure (gammaMeasure k r) := isProbabilityMeasure_gammaMeasure hk hr
  have hrho' : mg1TrafficIntensity lam (gammaMeasure k r) < 1 := by
    rwa [mg1TrafficIntensity_gammaMeasure hk hr]
  rw [integral_id_mg1StationaryWait (gammaMeasure_Iio_zero k r) hlam
      (memLp_id_gammaMeasure hk hr) hrho',
    mg1MeanWaitFormula_def, mg1TrafficIntensity_gammaMeasure hk hr,
    integral_sq_gammaMeasure hk hr]
  have hsub : r - lam * k ≠ 0 := by
    have : lam * k < r := (div_lt_one hr).mp hrho
    linarith
  field_simp

/-- **$M/\Gamma/1$ stationary mean response time**: for $0 < \lambda$, $0 < k$, $0 < r$ with
$\lambda k / r < 1$, mean response time equals
$\frac{k(2r - \lambda k + \lambda)}{2r(r - \lambda k)}$. -/
theorem integral_id_add_mg1StationaryWait_gammaMeasure {lam k r : ℝ} (hlam : 0 < lam)
    (hk : 0 < k) (hr : 0 < r) (hrho : lam * k / r < 1) :
    (∫ w, w ∂(mg1StationaryWait lam (gammaMeasure k r))) +
      (∫ s, s ∂(gammaMeasure k r)) =
      k * (2 * r - lam * k + lam) / (2 * r * (r - lam * k)) := by
  rw [integral_id_mg1StationaryWait_gammaMeasure hlam hk hr hrho, integral_id_gammaMeasure hk hr]
  have hsub : r - lam * k ≠ 0 := by
    have : lam * k < r := (div_lt_one hr).mp hrho
    linarith
  field_simp
  ring

end Specializations

/-! ### 5. Concrete Witnesses -/

section Witness

/-- Concrete non-vacuity witness for $M/M/1$ at $\lambda = 1, \mu = 2$: $\rho = 1/2$,
$\pi_W(\{0\}) = 1/2$, $\varphi_W(1) = 3/4$, $\mathbb{E}[W] = 1/2$, and mean response time
equals $1$. -/
theorem mg1_expMeasure_one_two_witness :
    mg1TrafficIntensity 1 (expMeasure 2) = 1 / 2 ∧
      (mg1StationaryWait 1 (expMeasure 2)).real {0} = 1 / 2 ∧
      mg1WaitLaplace 1 (expMeasure 2) 1 = 3 / 4 ∧
      ∫ w, w ∂(mg1StationaryWait 1 (expMeasure 2)) = 1 / 2 ∧
      (∫ w, w ∂(mg1StationaryWait 1 (expMeasure 2))) + (∫ s, s ∂(expMeasure 2)) = 1 := by
  have _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hS : Integrable id (expMeasure (2 : ℝ)) := by
    change Integrable (fun x : ℝ ↦ x) (expMeasure 2)
    simpa using integrable_pow_expMeasure (by positivity : (0 : ℝ) < 2) 1
  have hrho : mg1TrafficIntensity 1 (expMeasure 2) < 1 := by
    rw [mg1TrafficIntensity_expMeasure (by positivity)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mg1TrafficIntensity_expMeasure (by positivity)]
  · rw [mg1StationaryWait_real_singleton_zero (expMeasure_Iio_zero 2) one_pos hS hrho,
      mg1TrafficIntensity_expMeasure (by positivity)]
    norm_num
  · rw [mg1WaitLaplace_expMeasure one_pos (by norm_num) one_pos]
    norm_num
  · rw [integral_id_mg1StationaryWait_expMeasure one_pos (by norm_num)]
    norm_num
  · rw [integral_id_add_mg1StationaryWait_expMeasure one_pos (by norm_num)]
    norm_num

/-- Concrete non-vacuity witness for $M/D/1$ at $\lambda = 1, d = 1/2$: $\rho = 1/2$,
$\pi_W(\{0\}) = 1/2$, $\mathbb{E}[W] = 1/4$ (half of the $M/M/1$ witness), and mean response time
equals $3/4$. -/
theorem mg1_dirac_one_half_witness :
    mg1TrafficIntensity 1 (Measure.dirac (1 / 2)) = 1 / 2 ∧
      (mg1StationaryWait 1 (Measure.dirac (1 / 2))).real {0} = 1 / 2 ∧
      ∫ w, w ∂(mg1StationaryWait 1 (Measure.dirac (1 / 2))) = 1 / 4 ∧
      (∫ w, w ∂(mg1StationaryWait 1 (Measure.dirac (1 / 2)))) +
        (∫ s, s ∂(Measure.dirac (1 / 2))) = 3 / 4 := by
  have hsupp : Measure.dirac (1 / 2 : ℝ) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]; norm_num
  have hS : Integrable id (Measure.dirac (1 / 2 : ℝ)) := integrable_dirac (by simp)
  have hrho : mg1TrafficIntensity 1 (Measure.dirac (1 / 2)) < 1 := by
    rw [mg1TrafficIntensity_dirac]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mg1TrafficIntensity_dirac]; norm_num
  · rw [mg1StationaryWait_real_singleton_zero hsupp one_pos hS hrho, mg1TrafficIntensity_dirac]
    norm_num
  · rw [integral_id_mg1StationaryWait_dirac one_pos (by norm_num) (by norm_num)]
    norm_num
  · rw [integral_id_mg1StationaryWait_dirac one_pos (by norm_num) (by norm_num)]
    simp only [integral_dirac]
    norm_num

/-- Concrete non-vacuity witness for $M/\Gamma/1$ (Erlang-2 service) at
$\lambda = 1, k = 2, r = 4$: $\rho = 1/2$, $\mathbb{E}[W] = 3/8$, and mean response time
equals $7/8$. -/
theorem mg1_gammaMeasure_erlang2_witness :
    mg1TrafficIntensity 1 (gammaMeasure 2 4) = 1 / 2 ∧
      ∫ w, w ∂(mg1StationaryWait 1 (gammaMeasure 2 4)) = 3 / 8 ∧
      (∫ w, w ∂(mg1StationaryWait 1 (gammaMeasure 2 4))) +
        (∫ s, s ∂(gammaMeasure 2 4)) = 7 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mg1TrafficIntensity_gammaMeasure (by positivity) (by positivity)]; norm_num
  · rw [integral_id_mg1StationaryWait_gammaMeasure one_pos (by positivity) (by positivity)
      (by norm_num)]
    norm_num
  · rw [integral_id_add_mg1StationaryWait_gammaMeasure one_pos (by positivity) (by positivity)
      (by norm_num)]
    norm_num

end Witness

end ProbabilityTheory

end
