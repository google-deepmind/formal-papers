module

public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic

/-!
# Negative-Moment Finiteness, Smoothness, and Differential Recurrence for Yor's Functional

This module establishes the compact-interval uniform bounds, continuity, first-order differential
recurrence, and all-order `C^∞((0, ∞), ℝ)` smoothness of the negative moments
`M_m^(μ)(t) = E[(A_t^(μ))^(-m)]` (`0 < m`, `0 < t`) of Yor's exponential functional of drifted
Brownian motion in Lean with standard axioms (Donati-Martin, Matsumoto, and Yor 2000, *Statist.
Probab. Lett.* 49, 45–52, Proposition 2.1; Dufresne 2001, *Adv. Appl. Probab.* 33, 223–241).

Rather than requiring continuous-semimartingale stochastic localization, the proof combines:
1. Law universality of `expBrownianFunctional μ B t` across all `IsBrownianReal` realizations via
   cylindrical π-system uniqueness and measurable `limsup` functional extensions of left-endpoint
   Riemann sums.
2. Pathwise additive-multiplicative splitting `A_{t + h}^(μ)(B) = A_h^(μ)(B) + E_h · A_t^(μ)(B̃)`
   together with Markov shift independence `IsPreBrownianReal.indepFun_shift` between `(B_h, A_h)`
   and `A_t^(μ)(B̃)`.
3. A two-sided quadratic convexity sandwich for `x ↦ x^(-m)` on `[a, ∞)` and fourth-moment
   control of `A_h^(μ)(B) / h` via Jensen's inequality and Brownian scaling, yielding a continuous
   right-derivative on `(0, ∞)` upgraded to `HasDerivAt` and `ContDiffOn ℝ ∞` by the fundamental
   theorem of calculus and induction on differentiation order.

## Main declarations

* `ProbabilityTheory.IsBrownianReal.map_expBrownianFunctional_eq`,
  `ProbabilityTheory.IsBrownianReal.integral_rpow_expBrownianFunctional_eq`: universality of the
  marginal distribution and real moments of `expBrownianFunctional μ B t` across Brownian spaces.
* `ProbabilityTheory.negMomentExpBrownianFunctional`,
  `ProbabilityTheory.negMomentExpBrownianFunctional_def`,
  `ProbabilityTheory.negMomentExpBrownianFunctional_apply`,
  `ProbabilityTheory.negMomentExpBrownianFunctional_coe`,
  `ProbabilityTheory.IsBrownianReal.negMomentExpBrownianFunctional_pos`.
* `ProbabilityTheory.IsBrownianReal.antitoneOn_negMomentExpBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.negMomentExpBrownianFunctional_le_mul_exp`,
  `ProbabilityTheory.IsBrownianReal.negMomentExpBrownianFunctional_le_of_mem_Icc`,
  `ProbabilityTheory.IsBrownianReal.sSup_negMomentExpBrownianFunctional_Icc_le`,
  `ProbabilityTheory.IsBrownianReal.continuousAt_negMomentExpBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.continuousOn_negMomentExpBrownianFunctional`.
* `ProbabilityTheory.IsBrownianReal.hasDerivAt_negMomentExpBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.deriv_negMomentExpBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.negMomentExpBrownianFunctional_add_one`,
  `ProbabilityTheory.IsBrownianReal.neg_moment_recurrence_expBrownianFunctional`,
  `ProbabilityTheory.IsBrownianReal.contDiffOn_negMomentExpBrownianFunctional`.

## References

* Jared C. Bronski, Lingyun Ding, Richard M. McLaughlin, *Correlation function of a random
  scalar field evolving with a rapidly fluctuating Gaussian process*, arXiv:2202.11223 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Measurable Path-Space Extension, Law Universality, and Shift Independence -/

section LawAndShift

private def pathRiemannSum (μ : ℝ) (t : ℝ≥0) (n : ℕ) (f : ℝ≥0 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    ((t : ℝ) / ((n : ℝ) + 1)) *
      Real.exp (2 * (f ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) +
        μ * (((i : ℝ≥0) * t / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ)))

private lemma measurable_pathRiemannSum (μ : ℝ) (t : ℝ≥0) (n : ℕ) :
    Measurable (pathRiemannSum μ t n) := by
  refine Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ ?_
  have heval : Measurable (fun f : ℝ≥0 → ℝ ↦ f ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))) :=
    measurable_pi_apply _
  fun_prop

private def pathExpFunctional (μ : ℝ) (t : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ :=
  (limsup (fun n : ℕ ↦ ENNReal.ofReal (pathRiemannSum μ t n f)) atTop).toReal

private lemma measurable_pathExpFunctional (μ : ℝ) (t : ℝ≥0) :
    Measurable (pathExpFunctional μ t) :=
  ENNReal.measurable_toReal.comp
    (Measurable.limsup fun n ↦ ENNReal.measurable_ofReal.comp (measurable_pathRiemannSum μ t n))

private lemma grid_subinterval_mem_local {t δ : ℝ} (ht : 0 ≤ t) {n : ℕ}
    (hstep_lt : t / ((n : ℝ) + 1) < δ) {i : ℕ} (hi : i < n + 1) {s : ℝ}
    (hs : s ∈ Icc ((i : ℝ) * t / ((n : ℝ) + 1)) (((i + 1 : ℕ) : ℝ) * t / ((n : ℝ) + 1))) :
    (i : ℝ) * t / ((n : ℝ) + 1) ∈ Icc 0 t ∧ s ∈ Icc 0 t ∧
      dist ((i : ℝ) * t / ((n : ℝ) + 1)) s < δ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hai : (i : ℝ) * t / ((n : ℝ) + 1) ∈ Icc 0 t := ⟨by positivity, by
    rw [div_le_iff₀ hn1]; have : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi.le
    nlinarith⟩
  have hstep : ((i + 1 : ℕ) : ℝ) * t / ((n : ℝ) + 1) - (i : ℝ) * t / ((n : ℝ) + 1) =
      t / ((n : ℝ) + 1) := by push_cast; ring
  refine ⟨hai, ⟨hai.1.trans hs.1, hs.2.trans ?_⟩, ?_⟩
  · rw [div_le_iff₀ hn1]; have : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi
    nlinarith
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1)]
    linarith [sub_le_sub_right hs.2 ((i : ℝ) * t / ((n : ℝ) + 1)), hstep, hstep_lt]

private lemma tendsto_pathRiemannSum_of_continuous {μ : ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ pathRiemannSum μ t n f) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (2 * (f s.toNNReal + μ * s)))) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · simp [pathRiemannSum]
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht_pos
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * (f s.toNNReal + μ * s))
  have hg : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul
      ((hf.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))
  rw [Metric.tendsto_atTop]; intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (t : ℝ))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a (i : ℕ) : ℝ := (i : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a (n + 1) = (t : ℝ) := by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp
  have hstep (i : ℕ) : a (i + 1) - a i = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn1]
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ s in (0 : ℝ)..(t : ℝ), g s =
      ∑ i ∈ Finset.range (n + 1), ∫ s in a i..a (i + 1), g s := by
    rw [← ha0, ← haN]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      fun i _ ↦ hg.intervalIntegrable (a i) (a (i + 1))).symm
  have hsum_eq : pathRiemannSum μ t n f =
      ∑ i ∈ Finset.range (n + 1), ∫ _ in a i..a (i + 1), g (a i) := by
    dsimp only [pathRiemannSum, g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hstep i]
    have hcoe : ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) = (a i).toNNReal := by
      apply NNReal.eq; rw [Real.coe_toNNReal _ (by dsimp [a]; positivity)]; simp [a]
    rw [hcoe, Real.coe_toNNReal (a i) (by dsimp [a]; positivity)]
  rw [Real.dist_eq, hsum_eq, hint_split, ← Finset.sum_sub_distrib]
  have hcell (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      |(∫ _ in a i..a (i + 1), g (a i)) - ∫ s in a i..a (i + 1), g s| ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    have hle_ai : a i ≤ a (i + 1) := by linarith [hstep i, div_nonneg htR.le hn1.le]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a i) (b := a (i + 1))
      (f := fun s ↦ g (a i) - g s) (C := ε / (2 * (t : ℝ))) (fun s hs ↦ by
        rw [uIoc_of_le hle_ai] at hs
        have hinfo := grid_subinterval_mem_local htR.le hstep_lt (Finset.mem_range.mp hi)
          ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ (a i) hinfo.1 s hinfo.2.1 hinfo.2.2).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_ai), hstep i] at hnorm; linarith
  calc
    |∑ i ∈ Finset.range (n + 1),
        ((∫ _ in a i..a (i + 1), g (a i)) - ∫ s in a i..a (i + 1), g s)|
        ≤ ∑ _i ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
    _ = ε / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    _ < ε := half_lt_self hε

private lemma pathExpFunctional_eq_of_continuous {Ω : Type*} (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    {ω : Ω} (hcont : Continuous (B · ω)) :
    pathExpFunctional μ t (B · ω) = expBrownianFunctional μ B t ω := by
  have htend := tendsto_pathRiemannSum_of_continuous (μ := μ) hcont t
  have hE : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (pathRiemannSum μ t n (B · ω))) atTop
      (𝓝 (ENNReal.ofReal (expBrownianFunctional μ B t ω))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp htend
  rw [pathExpFunctional, hE.limsup_eq,
    ENNReal.toReal_ofReal (expBrownianFunctional_nonneg μ B t ω)]

private lemma grid_le_self (h₀ : ℝ≥0) {n i : ℕ} (hi : i < n + 1) :
    (i : ℝ≥0) * h₀ / ((n : ℝ≥0) + 1) ≤ h₀ := by
  rw [div_le_iff₀ (by positivity)]
  have hle : (i : ℝ≥0) ≤ (n : ℝ≥0) + 1 := by exact_mod_cast hi.le
  exact (mul_le_mul_of_nonneg_right hle (zero_le : (0 : ℝ≥0) ≤ h₀)).trans_eq (mul_comm _ _)

private def iicRiemannSum (μ : ℝ) (h₀ : ℝ≥0) (n : ℕ) (g : Set.Iic h₀ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    ((h₀ : ℝ) / ((n : ℝ) + 1)) *
      let s : Set.Iic h₀ :=
        if hi : i < n + 1 then ⟨(i : ℝ≥0) * h₀ / ((n : ℝ≥0) + 1), grid_le_self h₀ hi⟩
        else ⟨(0 : ℝ≥0), (zero_le : (0 : ℝ≥0) ≤ h₀)⟩
      Real.exp (2 * (g s + μ * ((s : ℝ≥0) : ℝ)))

private lemma measurable_iicRiemannSum (μ : ℝ) (h₀ : ℝ≥0) (n : ℕ) :
    Measurable (iicRiemannSum μ h₀ n) := by
  refine Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ ?_
  dsimp only
  let s : Set.Iic h₀ :=
    if hi : i < n + 1 then ⟨(i : ℝ≥0) * h₀ / ((n : ℝ≥0) + 1), grid_le_self h₀ hi⟩
    else ⟨(0 : ℝ≥0), (zero_le : (0 : ℝ≥0) ≤ h₀)⟩
  have heval : Measurable (fun g : Set.Iic h₀ → ℝ ↦ g s) := measurable_pi_apply s
  fun_prop

private def iicExpFunctional (μ : ℝ) (h₀ : ℝ≥0) (g : Set.Iic h₀ → ℝ) : ℝ :=
  (limsup (fun n : ℕ ↦ ENNReal.ofReal (iicRiemannSum μ h₀ n g)) atTop).toReal

private lemma measurable_iicExpFunctional (μ : ℝ) (h₀ : ℝ≥0) :
    Measurable (iicExpFunctional μ h₀) :=
  ENNReal.measurable_toReal.comp
    (Measurable.limsup fun n ↦ ENNReal.measurable_ofReal.comp (measurable_iicRiemannSum μ h₀ n))

private lemma iicExpFunctional_eq_of_continuous {Ω : Type*} (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (h₀ : ℝ≥0)
    {ω : Ω} (hcont : Continuous (B · ω)) :
    iicExpFunctional μ h₀ (fun s : Set.Iic h₀ ↦ B s ω) = expBrownianFunctional μ B h₀ ω := by
  have heq (n : ℕ) : iicRiemannSum μ h₀ n (fun s : Set.Iic h₀ ↦ B s ω) =
      pathRiemannSum μ h₀ n (B · ω) := by
    dsimp only [iicRiemannSum, pathRiemannSum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    simp [hi_lt]
  simp_rw [iicExpFunctional, heq]
  exact pathExpFunctional_eq_of_continuous μ B h₀ hcont

private lemma map_pi_eq_of_isPreBrownianReal
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P₁) (hB₂ : IsPreBrownianReal B₂ P₂) :
    P₁.map (fun ω t ↦ (hB₁.aemeasurable t).mk (B₁ t) ω) =
      P₂.map (fun ω t ↦ (hB₂.aemeasurable t).mk (B₂ t) ω) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have := hB₂.isGaussianProcess.isProbabilityMeasure
  let X₁ : Ω₁ → (ℝ≥0 → ℝ) := fun ω t ↦ (hB₁.aemeasurable t).mk (B₁ t) ω
  let X₂ : Ω₂ → (ℝ≥0 → ℝ) := fun ω t ↦ (hB₂.aemeasurable t).mk (B₂ t) ω
  have hX₁_meas : Measurable X₁ := measurable_pi_iff.mpr fun t ↦ (hB₁.aemeasurable t).measurable_mk
  have hX₂_meas : Measurable X₂ := measurable_pi_iff.mpr fun t ↦ (hB₂.aemeasurable t).measurable_mk
  have : IsProbabilityMeasure (P₁.map X₁) :=
    ⟨by rw [Measure.map_apply hX₁_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (measurableCylinders fun _ : ℝ≥0 ↦ ℝ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun C hC ↦ ?_) ?_
  · have hm_cyl : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
    rw [Measure.map_apply hX₁_meas hm_cyl, Measure.map_apply hX₂_meas hm_cyl]
    have hlaw₁ : HasLaw (I.restrict ∘ X₁) (BrownianReal.projectiveFamily I) P₁ := by
      refine (hB₁.hasLaw I).congr ?_
      filter_upwards [ae_all_iff.mpr fun i : I ↦ (hB₁.aemeasurable i).ae_eq_mk] with ω hω
      exact funext fun i ↦ (hω i).symm
    have hlaw₂ : HasLaw (I.restrict ∘ X₂) (BrownianReal.projectiveFamily I) P₂ := by
      refine (hB₂.hasLaw I).congr ?_
      filter_upwards [ae_all_iff.mpr fun i : I ↦ (hB₂.aemeasurable i).ae_eq_mk] with ω hω
      exact funext fun i ↦ (hω i).symm
    have hpre₁ : X₁ ⁻¹' cylinder I S = (I.restrict ∘ X₁) ⁻¹' S := rfl
    have hpre₂ : X₂ ⁻¹' cylinder I S = (I.restrict ∘ X₂) ⁻¹' S := rfl
    rw [hpre₁, hpre₂, ← Measure.map_apply (I.measurable_restrict.comp hX₁_meas) hS,
      ← Measure.map_apply (I.measurable_restrict.comp hX₂_meas) hS, hlaw₁.map_eq, hlaw₂.map_eq]
  · rw [Measure.map_apply hX₁_meas MeasurableSet.univ,
      Measure.map_apply hX₂_meas MeasurableSet.univ]
    simp

private lemma hae_pathExpFunctional_comp_mk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) (t : ℝ≥0) :
    expBrownianFunctional μ B t =ᵐ[P]
      (pathExpFunctional μ t ∘ fun ω s ↦ (hB.toIsPreBrownianReal.aemeasurable s).mk (B s) ω) := by
  have hgrid : ∀ᵐ ω ∂P, ∀ (n : ℕ) (i : Fin (n + 1)),
      (hB.toIsPreBrownianReal.aemeasurable ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))).mk
        (B ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1))) ω =
        B ((i : ℝ≥0) * t / ((n : ℝ≥0) + 1)) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦
      (hB.toIsPreBrownianReal.aemeasurable _).ae_eq_mk.symm
  filter_upwards [hB.cont, hgrid] with ω hcont hg
  dsimp only [Function.comp_apply]
  rw [← pathExpFunctional_eq_of_continuous μ B t hcont, pathExpFunctional, pathExpFunctional]
  congr 2; ext n; congr 1
  dsimp only [pathRiemannSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hg n ⟨i, Finset.mem_range.mp hi⟩]

/-- **Law universality of Yor's exponential functional**: for any two Brownian motions
`hB₁ : IsBrownianReal B₁ P₁` and `hB₂ : IsBrownianReal B₂ P₂` (possibly on different probability
spaces), `expBrownianFunctional μ B₁ t` under `P₁` and `expBrownianFunctional μ B₂ t` under `P₂`
have the exact same pushforward law on `ℝ`. -/
theorem IsBrownianReal.map_expBrownianFunctional_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsBrownianReal B₁ P₁) (hB₂ : IsBrownianReal B₂ P₂) (μ : ℝ) (t : ℝ≥0) :
    P₁.map (expBrownianFunctional μ B₁ t) = P₂.map (expBrownianFunctional μ B₂ t) := by
  let X₁ : Ω₁ → (ℝ≥0 → ℝ) :=
    fun ω s ↦ (hB₁.toIsPreBrownianReal.aemeasurable s).mk (B₁ s) ω
  let X₂ : Ω₂ → (ℝ≥0 → ℝ) :=
    fun ω s ↦ (hB₂.toIsPreBrownianReal.aemeasurable s).mk (B₂ s) ω
  have hX₁_meas : Measurable X₁ :=
    measurable_pi_iff.mpr fun s ↦ (hB₁.toIsPreBrownianReal.aemeasurable s).measurable_mk
  have hX₂_meas : Measurable X₂ :=
    measurable_pi_iff.mpr fun s ↦ (hB₂.toIsPreBrownianReal.aemeasurable s).measurable_mk
  rw [Measure.map_congr (hae_pathExpFunctional_comp_mk hB₁ μ t),
    Measure.map_congr (hae_pathExpFunctional_comp_mk hB₂ μ t),
    ← Measure.map_map (measurable_pathExpFunctional μ t) hX₁_meas,
    ← Measure.map_map (measurable_pathExpFunctional μ t) hX₂_meas,
    map_pi_eq_of_isPreBrownianReal hB₁.toIsPreBrownianReal hB₂.toIsPreBrownianReal]

/-- **Moment universality of Yor's exponential functional**: for any two Brownian motions
`hB₁ : IsBrownianReal B₁ P₁` and `hB₂ : IsBrownianReal B₂ P₂` and any `μ, p : ℝ` and `t : ℝ≥0`,
`E₁[(A_t^(μ)(B₁))^p] = E₂[(A_t^(μ)(B₂))^p]`. -/
theorem IsBrownianReal.integral_rpow_expBrownianFunctional_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsBrownianReal B₁ P₁) (hB₂ : IsBrownianReal B₂ P₂) (μ : ℝ) (t : ℝ≥0) (p : ℝ) :
    ∫ ω, (expBrownianFunctional μ B₁ t ω) ^ p ∂P₁ =
      ∫ ω, (expBrownianFunctional μ B₂ t ω) ^ p ∂P₂ := by
  have hm₁ := hB₁.aemeasurable_expBrownianFunctional μ t
  have hm₂ := hB₂.aemeasurable_expBrownianFunctional μ t
  have hf : Measurable (fun x : ℝ ↦ x ^ p) := measurable_id.pow_const p
  rw [← integral_map hm₁ hf.aestronglyMeasurable, ← integral_map hm₂ hf.aestronglyMeasurable,
    hB₁.map_expBrownianFunctional_eq hB₂ μ t]

/-- **Markov shift independence for Yor's exponential functional**: for any `h₀, t₀ : ℝ≥0`, the
post-`h₀` exponential functional `expBrownianFunctional μ (fun v ω ↦ B (h₀ + v) ω - B h₀ ω) t₀`
is independent of the pre-`h₀` pair `(B h₀, expBrownianFunctional μ B h₀)`. -/
private theorem indepFun_shift_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) (h₀ t₀ : ℝ≥0) :
    IndepFun (expBrownianFunctional μ (fun v ω ↦ B (h₀ + v) ω - B h₀ ω) t₀)
      (fun ω ↦ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P := by
  have hind := hB.toIsPreBrownianReal.indepFun_shift h₀
  let Ψ : (Set.Iic h₀ → ℝ) → ℝ × ℝ :=
    fun g ↦ (g ⟨h₀, le_rfl⟩, iicExpFunctional μ h₀ g)
  have hΨ_meas : Measurable Ψ :=
    (measurable_pi_apply ⟨h₀, le_rfl⟩).prodMk (measurable_iicExpFunctional μ h₀)
  have hcomp := hind.comp (measurable_pathExpFunctional μ t₀) hΨ_meas
  refine hcomp.congr ?_ ?_
  · filter_upwards [(hB.shift h₀).cont] with ω hcont
    exact pathExpFunctional_eq_of_continuous μ (fun v ω' ↦ B (h₀ + v) ω' - B h₀ ω') t₀ hcont
  · filter_upwards [hB.cont] with ω hcont
    exact Prod.ext rfl (iicExpFunctional_eq_of_continuous μ B h₀ hcont)

/-- **Pathwise additive-multiplicative splitting** of Yor's exponential functional across `h₀ + t₀`:
`A_{h₀ + t₀}^(μ)(B) = A_{h₀}^(μ)(B) + exp(2(B_{h₀} + μ h₀)) · A_{t₀}^(μ)(B_{h₀ + ·} - B_{h₀})`. -/
private theorem expBrownianFunctional_add_eq
    {Ω : Type*} (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (h₀ t₀ : ℝ≥0) {ω : Ω}
    (hcont : Continuous (B · ω)) :
    expBrownianFunctional μ B (h₀ + t₀) ω =
      expBrownianFunctional μ B h₀ ω +
        Real.exp (2 * (B h₀ ω + μ * (h₀ : ℝ))) *
          expBrownianFunctional μ (fun v ω' ↦ B (h₀ + v) ω' - B h₀ ω') t₀ ω := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * (B s.toNNReal ω + μ * s))
  have hg : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul
      ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))
  rw [expBrownianFunctional_apply, NNReal.coe_add,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 h₀) (hg.intervalIntegrable h₀ ((h₀ : ℝ) + (t₀ : ℝ)))]
  congr 1
  have hshift := intervalIntegral.integral_comp_add_right g (h₀ : ℝ) (a := (0 : ℝ)) (b := (t₀ : ℝ))
  rw [zero_add, add_comm (t₀ : ℝ) (h₀ : ℝ)] at hshift
  rw [← hshift, expBrownianFunctional_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (NNReal.coe_nonneg t₀)] at hu
  dsimp only [g]
  have htime : (u + (h₀ : ℝ)).toNNReal = h₀ + u.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (add_nonneg hu.1 (NNReal.coe_nonneg h₀)),
      Real.coe_toNNReal _ hu.1, add_comm]
  rw [htime, ← Real.exp_add]
  congr 1; ring

end LawAndShift

/-! ### 2. Negative-Moment Function, Compact-Interval Bounds, and Continuity -/

section NegativeMomentsAndContinuity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Negative moment function** `M_m^(μ)(t) = E[(A_t^(μ))^(-m)]` of Yor's exponential functional
at real horizon `t : ℝ` (via `t.toNNReal`) and exponent `-m`. -/
def negMomentExpBrownianFunctional (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m : ℝ) (t : ℝ) :
    ℝ :=
  ∫ ω, (expBrownianFunctional μ B t.toNNReal ω) ^ (-m) ∂P

theorem negMomentExpBrownianFunctional_def (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    negMomentExpBrownianFunctional μ B P m =
      fun t : ℝ ↦ ∫ ω, (expBrownianFunctional μ B t.toNNReal ω) ^ (-m) ∂P := rfl

@[simp, grind =]
theorem negMomentExpBrownianFunctional_apply (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (m t : ℝ) :
    negMomentExpBrownianFunctional μ B P m t =
      ∫ ω, (expBrownianFunctional μ B t.toNNReal ω) ^ (-m) ∂P := rfl

@[grind =]
theorem negMomentExpBrownianFunctional_coe (μ : ℝ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (m : ℝ) (t : ℝ≥0) :
    negMomentExpBrownianFunctional μ B P m (t : ℝ) =
      ∫ ω, (expBrownianFunctional μ B t ω) ^ (-m) ∂P := by
  simp [negMomentExpBrownianFunctional]

/-- Strict positivity of `negMomentExpBrownianFunctional μ B P m t` for `0 < t`. -/
theorem IsBrownianReal.negMomentExpBrownianFunctional_pos {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ m : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < negMomentExpBrownianFunctional μ B P m t :=
  hB.integral_rpow_expBrownianFunctional_pos μ (Real.toNNReal_pos.mpr ht) (-m)

/-- Monotone decrease of `t ↦ negMomentExpBrownianFunctional μ B P m t` on `(0, ∞)` when `0 ≤ m`. -/
theorem IsBrownianReal.antitoneOn_negMomentExpBrownianFunctional {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    AntitoneOn (negMomentExpBrownianFunctional μ B P m) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [negMomentExpBrownianFunctional_apply, negMomentExpBrownianFunctional_apply]
  have ht₁_nn : 0 < t₁.toNNReal := Real.toNNReal_pos.mpr ht₁
  have ht₂_nn : 0 < t₂.toNNReal := Real.toNNReal_pos.mpr ht₂
  refine integral_mono_ae
    (hB.integrable_rpow_expBrownianFunctional μ ht₂_nn (-m))
    (hB.integrable_rpow_expBrownianFunctional μ ht₁_nn (-m)) ?_
  filter_upwards [hB.cont] with ω hcont
  have hA₁_pos : 0 < expBrownianFunctional μ B t₁.toNNReal ω :=
    expBrownianFunctional_pos ht₁_nn hcont
  have hA_le : expBrownianFunctional μ B t₁.toNNReal ω ≤ expBrownianFunctional μ B t₂.toNNReal ω :=
    (strictMono_expBrownianFunctional hcont).monotone (Real.toNNReal_le_toNNReal hle)
  have hA₂_pos : 0 < expBrownianFunctional μ B t₂.toNNReal ω := hA₁_pos.trans_le hA_le
  rw [Real.rpow_def_of_pos hA₁_pos, Real.rpow_def_of_pos hA₂_pos]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right (Real.log_le_log hA₁_pos hA_le) (neg_nonpos.mpr hm))

private lemma integral_expBrownianFunctional_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ν : ℝ) (T : ℝ≥0) :
    ∫ ω, expBrownianFunctional ν B T ω ∂P ≤ (T : ℝ) * Real.exp (|2 * ν + 2| * (T : ℝ)) := by
  rcases eq_or_ne ν (-1) with rfl | hν
  · rw [hB.integral_expBrownianFunctional_neg_one T]
    exact le_mul_of_one_le_right (NNReal.coe_nonneg T) (Real.one_le_exp (by positivity))
  · have hc : 2 * ν + 2 ≠ 0 := fun h ↦ hν (by linarith)
    have hint : (∫ s in (0 : ℝ)..(T : ℝ), Real.exp ((2 * ν + 2) * s)) =
        (Real.exp ((2 * ν + 2) * (T : ℝ)) - 1) / (2 * ν + 2) := by
      rw [intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp, mul_zero,
        Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
    rw [hB.integral_expBrownianFunctional_of_ne_neg_one hν T, ← hint]
    have hle := intervalIntegral.integral_mono_on (NNReal.coe_nonneg T)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuous_const.intervalIntegrable (μ := volume) _ _)
      fun s hs ↦ Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_abs_self (2 * ν + 2)) hs.1).trans
          (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)))
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle

private lemma rpow_neg_tangent_lower_bound {m q u : ℝ} (hm : 0 < m) (hq : 0 < q) (hu : 0 < u) :
    q ^ (-m) - m * q ^ (-m - 1) * (u - q) ≤ u ^ (-m) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (-m) - q ^ (-m) + m * q ^ (-m - 1) * (x - q)
  have hg_q : g q = 0 := by simp [g]
  have hg_deriv {x : ℝ} (hx : 0 < x) :
      HasDerivAt g ((-m) * x ^ (-m - 1) + m * q ^ (-m - 1)) x := by
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := -m) (Or.inl hx.ne')
    have h2 : HasDerivAt (fun y : ℝ ↦ -q ^ (-m) + m * q ^ (-m - 1) * (y - q))
        (m * q ^ (-m - 1)) x := by
      simpa using (((hasDerivAt_id x).sub_const q).const_mul (m * q ^ (-m - 1))).const_add
        (-q ^ (-m))
    exact (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Pi.add_apply, g]; ring)
  have hsign_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      y ^ (-m - 1) ≤ x ^ (-m - 1) := by
    have hy : 0 < y := hx.trans_le hxy
    rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Real.log_le_log hx hxy) (by linarith))
  suffices 0 ≤ g u by dsimp [g] at this; linarith
  rcases le_total u q with huq | hqu
  · have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u q)
      (fun x hx ↦ (hg_deriv (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv (hu.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        nlinarith [hsign_le (hu.trans hx.1) hx.2.le])
    simpa [hg_q] using hanti ⟨le_rfl, huq⟩ ⟨huq, le_rfl⟩ huq
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q u)
      (fun x hx ↦ (hg_deriv (hq.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv (hq.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        nlinarith [hsign_le hq hx.1.le])
    simpa [hg_q] using hmono ⟨le_rfl, hqu⟩ ⟨hqu, le_rfl⟩ hqu

/-- **Pointwise negative-moment quantitative bound**: for `0 < m` and `0 < t`,
`E[(A_t^(μ))^(-m)] ≤ t^(-m) * exp((2 m |μ| + 2 m²) t)`. -/
theorem IsBrownianReal.negMomentExpBrownianFunctional_le_mul_exp
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 0 < t) :
    negMomentExpBrownianFunctional μ B P m t ≤
      t ^ (-m) * Real.exp ((2 * m * |μ| + 2 * m ^ 2) * t) := by
  have ht_nn : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hm_neg : -m ≠ 0 := neg_ne_zero.mpr hm.ne'
  let B_m : ℝ≥0 → Ω → ℝ := fun u ω ↦ (-m) * B (((-m)⁻¹ ^ 2).toNNReal * u) ω
  have hBm : IsBrownianReal B_m P := hB.scale hm_neg
  let T_m : ℝ≥0 := ((-m) ^ 2).toNNReal * t.toNNReal
  have hpt : ∀ᵐ ω ∂P,
      (expBrownianFunctional μ B t.toNNReal ω) ^ (-m) ≤
        (t ^ (-m - 1) * (-m)⁻¹ ^ 2) *
          expBrownianFunctional ((-m * μ) / (-m) ^ 2) B_m T_m ω := by
    filter_upwards [hB.cont] with ω hcont
    have hA_pos : 0 < expBrownianFunctional μ B t.toNNReal ω :=
      expBrownianFunctional_pos ht_nn hcont
    let q : ℝ := expBrownianFunctional μ B t.toNNReal ω / t
    have hq_pos : 0 < q := div_pos hA_pos ht
    let u_fn : ℝ → ℝ := fun s ↦ Real.exp (2 * (B s.toNNReal ω + μ * s))
    have hu_cont : Continuous u_fn :=
      Real.continuous_exp.comp (continuous_const.mul
        ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))
    have hint_le : ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), (q ^ (-m) - m * q ^ (-m - 1) * (u_fn s - q)) ≤
        ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), (u_fn s) ^ (-m) :=
      intervalIntegral.integral_mono_on (NNReal.coe_nonneg _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        ((hu_cont.rpow_const fun _ ↦ Or.inl (Real.exp_pos _).ne').intervalIntegrable _ _)
        fun s _ ↦ rpow_neg_tangent_lower_bound hm hq_pos (Real.exp_pos _)
    have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    have hlhs : ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), (q ^ (-m) - m * q ^ (-m - 1) * (u_fn s - q)) =
        t * q ^ (-m) := by
      have hsub1 := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := (t.toNNReal : ℝ))
        (μ := volume) (f := fun _ ↦ q ^ (-m)) (g := fun s ↦ m * q ^ (-m - 1) * (u_fn s - q))
        (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hsub2 := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := (t.toNNReal : ℝ))
        (μ := volume) (f := u_fn) (g := fun _ ↦ q) (hu_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      rw [hsub1, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsub2,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      change (t.toNNReal : ℝ) * q ^ (-m) - m * q ^ (-m - 1) *
        (expBrownianFunctional μ B t.toNNReal ω - (t.toNNReal : ℝ) * q) = t * q ^ (-m)
      rw [ht_coe]
      dsimp only [q]
      rw [mul_div_cancel₀ _ ht.ne', sub_self, mul_zero, sub_zero]
    have hrhs : ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), (u_fn s) ^ (-m) =
        (-m)⁻¹ ^ 2 * expBrownianFunctional ((-m * μ) / (-m) ^ 2) B_m T_m ω := by
      have hcongr : (∫ s in (0 : ℝ)..(t.toNNReal : ℝ), (u_fn s) ^ (-m)) =
          ∫ s in (0 : ℝ)..(t.toNNReal : ℝ), Real.exp (2 * ((-m) * B s.toNNReal ω + (-m * μ) * s)) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          dsimp [u_fn]; rw [← Real.exp_mul]; congr 1; ring
      rw [hcongr, integral_exp_two_mul_eq_expBrownianFunctional hm_neg (-m * μ) B t.toNNReal ω]
    rw [hlhs, hrhs] at hint_le
    have hAm : (expBrownianFunctional μ B t.toNNReal ω) ^ (-m) =
        t ^ (-m - 1) * (t * q ^ (-m)) := by
      have htq : expBrownianFunctional μ B t.toNNReal ω = t * q := (mul_div_cancel₀ _ ht.ne').symm
      conv_lhs => rw [htq]
      rw [Real.mul_rpow ht.le hq_pos.le, ← mul_assoc, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    rw [hAm, mul_assoc (t ^ (-m - 1)) ((-m)⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_left hint_le (Real.rpow_pos_of_pos ht (-m - 1)).le
  have hint_le := integral_mono_ae
    (hB.integrable_rpow_expBrownianFunctional μ ht_nn (-m))
    ((hBm.integrable_expBrownianFunctional _ T_m).const_mul _) hpt
  rw [negMomentExpBrownianFunctional_apply]
  refine hint_le.trans ?_
  rw [integral_const_mul]
  have hTm_coe : (T_m : ℝ) = m ^ 2 * t := by
    simp only [T_m, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ ht.le]
    ring
  have h1 := mul_le_mul_of_nonneg_left
    (integral_expBrownianFunctional_le hBm ((-m * μ) / (-m) ^ 2) T_m)
    (by positivity : 0 ≤ t ^ (-m - 1) * (-m)⁻¹ ^ 2)
  refine h1.trans ?_
  rw [hTm_coe]
  have hcoef : (t ^ (-m - 1) * (-m)⁻¹ ^ 2) * (m ^ 2 * t) = t ^ (-m) := by
    have hinv : (-m)⁻¹ ^ 2 * m ^ 2 = 1 := by field_simp [hm.ne']
    have htpow : t ^ (-m - 1) * t = t ^ (-m) := by
      rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    calc
      (t ^ (-m - 1) * (-m)⁻¹ ^ 2) * (m ^ 2 * t) = (t ^ (-m - 1) * t) * ((-m)⁻¹ ^ 2 * m ^ 2) := by
        ring
      _ = t ^ (-m) := by rw [htpow, hinv, mul_one]
  rw [← mul_assoc, hcoef]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos ht (-m)).le
  have h_arg : |2 * ((-m * μ) / (-m) ^ 2) + 2| * (m ^ 2 * t) = |-2 * m * μ + 2 * m ^ 2| * t := by
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm
    calc
      |2 * ((-m * μ) / (-m) ^ 2) + 2| * (m ^ 2 * t)
          = (|2 * ((-m * μ) / m ^ 2) + 2| * |m ^ 2|) * t := by
            rw [neg_sq, abs_of_pos hm2_pos]; ring
      _ = |(2 * ((-m * μ) / m ^ 2) + 2) * m ^ 2| * t := by rw [← abs_mul]
      _ = |-2 * m * μ + 2 * m ^ 2| * t := by
            congr 2; field_simp [hm.ne']
  rw [h_arg]
  refine mul_le_mul_of_nonneg_right ?_ ht.le
  calc
    |-2 * m * μ + 2 * m ^ 2| ≤ |-2 * m * μ| + |2 * m ^ 2| := abs_add_le _ _
    _ = 2 * m * |μ| + 2 * m ^ 2 := by
      rw [show -2 * m * μ = (-2 * m) * μ by ring, abs_mul,
        abs_of_neg (by linarith : -2 * m < 0), abs_of_pos (by positivity : 0 < 2 * m ^ 2)]
      ring

/-- **Uniform compact-interval negative-moment bound**: for `0 < m`, `0 < t₀`, and
`t ∈ Icc t₀ t₁`, `E[(A_t^(μ))^(-m)] ≤ 2 * t₀^(-m) * exp((2 m |μ| + 2 m²) t₁)`. -/
theorem IsBrownianReal.negMomentExpBrownianFunctional_le_of_mem_Icc
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m t₀ t₁ t : ℝ}
    (hm : 0 < m) (ht₀ : 0 < t₀) (ht : t ∈ Icc t₀ t₁) :
    negMomentExpBrownianFunctional μ B P m t ≤
      2 * t₀ ^ (-m) * Real.exp ((2 * m * |μ| + 2 * m ^ 2) * t₁) := by
  have ht_pos : 0 < t := ht₀.trans_le ht.1
  have h1 := hB.negMomentExpBrownianFunctional_le_mul_exp μ hm ht_pos
  have ht_rpow : t ^ (-m) ≤ t₀ ^ (-m) := by
    rw [Real.rpow_def_of_pos ht_pos, Real.rpow_def_of_pos ht₀]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (Real.log_le_log ht₀ ht.1) (neg_nonpos.mpr hm.le))
  have hexp_le : Real.exp ((2 * m * |μ| + 2 * m ^ 2) * t) ≤
      Real.exp ((2 * m * |μ| + 2 * m ^ 2) * t₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have hprod : t ^ (-m) * Real.exp ((2 * m * |μ| + 2 * m ^ 2) * t) ≤
      t₀ ^ (-m) * Real.exp ((2 * m * |μ| + 2 * m ^ 2) * t₁) :=
    mul_le_mul ht_rpow hexp_le (Real.exp_pos _).le (Real.rpow_pos_of_pos ht₀ (-m)).le
  have hpos : 0 < t₀ ^ (-m) * Real.exp ((2 * m * |μ| + 2 * m ^ 2) * t₁) :=
    mul_pos (Real.rpow_pos_of_pos ht₀ (-m)) (Real.exp_pos _)
  linarith

/-- **Supremum compact-interval negative-moment bound**: for `0 < m` and `0 < t₀ ≤ t₁`,
`sSup_{t ∈ [t₀, t₁]} E[(A_t^(μ))^(-m)] ≤ 2 * t₀^(-m) * exp((2 m |μ| + 2 m²) t₁)`. -/
theorem IsBrownianReal.sSup_negMomentExpBrownianFunctional_Icc_le
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m t₀ t₁ : ℝ}
    (hm : 0 < m) (ht₀ : 0 < t₀) (ht₀₁ : t₀ ≤ t₁) :
    sSup (negMomentExpBrownianFunctional μ B P m '' Icc t₀ t₁) ≤
      2 * t₀ ^ (-m) * Real.exp ((2 * m * |μ| + 2 * m ^ 2) * t₁) := by
  refine csSup_le ((nonempty_Icc.mpr ht₀₁).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hB.negMomentExpBrownianFunctional_le_of_mem_Icc μ hm ht₀ ht

/-- **Continuity of negative moments at every `t > 0`** by dominated convergence. -/
theorem IsBrownianReal.continuousAt_negMomentExpBrownianFunctional
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (negMomentExpBrownianFunctional μ B P m) t := by
  rw [ContinuousAt, negMomentExpBrownianFunctional_def]
  let t₀ : ℝ≥0 := ⟨t / 2, by positivity⟩
  have ht₀_pos : 0 < t₀ := by exact_mod_cast half_pos ht
  have hnhds : Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (half_lt_self ht)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ (expBrownianFunctional μ B t₀ ω) ^ (-m)) ?_ ?_
    (hB.integrable_rpow_expBrownianFunctional μ ht₀_pos (-m)) ?_
  · filter_upwards [hnhds] with s _
    exact ((hB.aemeasurable_expBrownianFunctional μ s.toNNReal).pow_const (-m)).aestronglyMeasurable
  · filter_upwards [hnhds] with s hs
    filter_upwards [hB.cont] with ω hcont
    have ht₀_le : t₀ ≤ s.toNNReal := by
      rw [← NNReal.coe_le_coe]
      change t / 2 ≤ (s.toNNReal : ℝ)
      rw [Real.coe_toNNReal s ((half_pos ht).trans hs).le]
      exact hs.le
    have hA₀_pos : 0 < expBrownianFunctional μ B t₀ ω := expBrownianFunctional_pos ht₀_pos hcont
    have hA_le : expBrownianFunctional μ B t₀ ω ≤ expBrownianFunctional μ B s.toNNReal ω :=
      (strictMono_expBrownianFunctional hcont).monotone ht₀_le
    have hAs_pos : 0 < expBrownianFunctional μ B s.toNNReal ω := hA₀_pos.trans_le hA_le
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hAs_pos (-m)).le,
      Real.rpow_def_of_pos hAs_pos, Real.rpow_def_of_pos hA₀_pos]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (Real.log_le_log hA₀_pos hA_le) (neg_nonpos.mpr hm.le))
  · filter_upwards [hB.cont] with ω hcont
    have hAt_pos : 0 < expBrownianFunctional μ B t.toNNReal ω :=
      expBrownianFunctional_pos (Real.toNNReal_pos.mpr ht) hcont
    have hcA : Continuous (fun s : ℝ ↦ expBrownianFunctional μ B s.toNNReal ω) :=
      (continuous_expBrownianFunctional hcont).comp continuous_real_toNNReal
    exact (hcA.continuousAt.rpow continuousAt_const (Or.inl hAt_pos.ne')).tendsto

/-- **Continuity of negative moments on `(0, ∞)`**. -/
theorem IsBrownianReal.continuousOn_negMomentExpBrownianFunctional
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m) :
    ContinuousOn (negMomentExpBrownianFunctional μ B P m) (Ioi 0) :=
  fun _ ht ↦ (hB.continuousAt_negMomentExpBrownianFunctional μ hm ht).continuousWithinAt

end NegativeMomentsAndContinuity

/-! ### 3. First-Order Differential Recurrence and Smoothness on `(0, ∞)` -/

section Recurrence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two-sided quadratic convexity sandwich for `x ↦ x^(-m)` (`0 < m`) at `a > 0` and increment
`v ≥ 0`:
`0 ≤ (a + v)^(-m) - a^(-m) + m * a^(-(m + 1)) * v ≤ (m * (m + 1) / 2) * a^(-(m + 2)) * v²`. -/
private lemma rpow_neg_quadratic_sandwich {m a v : ℝ} (hm : 0 < m) (ha : 0 < a) (hv : 0 ≤ v) :
    0 ≤ (a + v) ^ (-m) - a ^ (-m) + m * a ^ (-(m + 1)) * v ∧
      (a + v) ^ (-m) - a ^ (-m) + m * a ^ (-(m + 1)) * v ≤
        (m * (m + 1) / 2) * a ^ (-(m + 2)) * v ^ 2 := by
  have h1 : 0 ≤ (a + v) ^ (-m) - a ^ (-m) + m * a ^ (-(m + 1)) * v := by
    have htan := rpow_neg_tangent_lower_bound hm ha (add_pos_of_pos_of_nonneg ha hv)
    have hexp : -m - 1 = -(m + 1) := by ring
    rw [hexp] at htan; linarith
  refine ⟨h1, ?_⟩
  let g₁ : ℝ → ℝ := fun w ↦
    m * (m + 1) * a ^ (-(m + 2)) * w - m * (a ^ (-(m + 1)) - (a + w) ^ (-(m + 1)))
  have hg₁_0 : g₁ 0 = 0 := by simp [g₁]
  have hg₁_deriv {w : ℝ} (hw : 0 ≤ w) :
      HasDerivAt g₁ (m * (m + 1) * (a ^ (-(m + 2)) - (a + w) ^ (-(m + 2)))) w := by
    have haw : 0 < a + w := add_pos_of_pos_of_nonneg ha hw
    have hd1 : HasDerivAt (fun x : ℝ ↦ m * (m + 1) * a ^ (-(m + 2)) * x)
        (m * (m + 1) * a ^ (-(m + 2))) w := by
      simpa using (hasDerivAt_id w).const_mul (m * (m + 1) * a ^ (-(m + 2)))
    have hd2 : HasDerivAt (fun x : ℝ ↦ (a + x) ^ (-(m + 1)))
        ((-(m + 1)) * (a + w) ^ (-(m + 1) - 1)) w := by
      simpa using ((hasDerivAt_id w).const_add a).rpow_const (Or.inl haw.ne')
    have hd3 : HasDerivAt (fun x : ℝ ↦ m * (a ^ (-(m + 1)) - (a + x) ^ (-(m + 1))))
        (m * (m + 1) * (a + w) ^ (-(m + 2))) w := by
      refine ((hd2.const_sub (a ^ (-(m + 1)))).const_mul m).congr_deriv ?_
      have hexp : -(m + 1) - 1 = -(m + 2) := by ring
      rw [hexp]; ring
    exact (hd1.sub hd3).congr_deriv (by ring)
  have hg₁_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ g₁ w := by
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
      (fun x hx ↦ (hg₁_deriv hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg₁_deriv (interior_subset hx).1).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have haw : 0 < a + x := add_pos ha hx.1
        have hle : (a + x) ^ (-(m + 2)) ≤ a ^ (-(m + 2)) := by
          rw [Real.rpow_def_of_pos haw, Real.rpow_def_of_pos ha]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
            (Real.log_le_log ha (by linarith [hx.1])) (by linarith))
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hle))
    simpa [hg₁_0] using hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
  let g₂ : ℝ → ℝ := fun w ↦
    (m * (m + 1) / 2) * a ^ (-(m + 2)) * w ^ 2 -
      ((a + w) ^ (-m) - a ^ (-m) + m * a ^ (-(m + 1)) * w)
  have hg₂_0 : g₂ 0 = 0 := by simp [g₂]
  have hg₂_deriv {w : ℝ} (hw : 0 ≤ w) : HasDerivAt g₂ (g₁ w) w := by
    have haw : 0 < a + w := add_pos_of_pos_of_nonneg ha hw
    have hd1 : HasDerivAt (fun x : ℝ ↦ (m * (m + 1) / 2) * a ^ (-(m + 2)) * x ^ 2)
        (m * (m + 1) * a ^ (-(m + 2)) * w) w := by
      refine ((hasDerivAt_pow 2 w).const_mul ((m * (m + 1) / 2) * a ^ (-(m + 2)))).congr_deriv ?_
      push_cast; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ (a + x) ^ (-m)) ((-m) * (a + w) ^ (-(m + 1))) w := by
      refine (((hasDerivAt_id w).const_add a).rpow_const (p := -m) (Or.inl haw.ne')).congr_deriv ?_
      dsimp only [id]
      have hexp : -m - 1 = -(m + 1) := by ring
      rw [hexp]; ring
    have hd3 : HasDerivAt (fun x : ℝ ↦ -a ^ (-m) + m * a ^ (-(m + 1)) * x)
        (m * a ^ (-(m + 1))) w := by
      simpa using ((hasDerivAt_id w).const_mul (m * a ^ (-(m + 1)))).const_add (-a ^ (-m))
    exact (hd1.sub ((hd2.add hd3).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring))).congr_deriv
      (by dsimp [g₁]; ring)
  have hg₂_nonneg : 0 ≤ g₂ v := by
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v)
      (fun x hx ↦ (hg₂_deriv hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg₂_deriv (interior_subset hx).1).hasDerivWithinAt)
      (fun x hx ↦ hg₁_nonneg (interior_subset hx).1)
    simpa [hg₂_0] using hmono ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
  dsimp only [g₂] at hg₂_nonneg
  linarith

/-- Gaussian exponential moment `E[exp(c * (B_{h₀} + μ h₀))] = exp((c μ + c² / 2) h₀)`. -/
private lemma integrable_and_integral_exp_drift_eval {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (μ c : ℝ) (h₀ : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ)))) P ∧
      ∫ ω, Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ))) ∂P =
        Real.exp ((c * μ + c ^ 2 / 2) * (h₀ : ℝ)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmgf := mgf_gaussianReal (hB.hasLaw_eval h₀) c
  have hint0 : Integrable (fun ω ↦ Real.exp (c * B h₀ ω)) P :=
    mgf_pos_iff.mp (hmgf ▸ Real.exp_pos _)
  simp only [mgf, zero_mul, zero_add] at hmgf
  have hsplit : (fun ω ↦ Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ)))) =
      fun ω ↦ Real.exp (c * μ * (h₀ : ℝ)) * Real.exp (c * B h₀ ω) :=
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  refine ⟨hint0.const_mul _, ?_⟩
  rw [integral_const_mul, hmgf, ← Real.exp_add]
  congr 1; ring

/-- Fourth-moment bound `E[(A_{h₀}^(μ)(B) / h₀)⁴] ≤ exp(|8 μ + 32| h₀)` for `0 < h₀` via Jensen's
inequality and Brownian scaling at `c = 4`. -/
private lemma integrable_and_integral_div_pow_four_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {h₀ : ℝ≥0} (hh₀ : 0 < h₀) :
    Integrable (fun ω ↦ (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4) P ∧
      ∫ ω, (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4 ∂P ≤
        Real.exp (|8 * μ + 32| * (h₀ : ℝ)) := by
  have hhR : 0 < (h₀ : ℝ) := NNReal.coe_pos.mpr hh₀
  have hc4 : (4 : ℝ) ≠ 0 := by norm_num
  let B₄ : ℝ≥0 → Ω → ℝ := fun u ω ↦ 4 * B (((4 : ℝ)⁻¹ ^ 2).toNNReal * u) ω
  have hB₄ : IsBrownianReal B₄ P := hB.scale hc4
  let T₄ : ℝ≥0 := ((4 : ℝ) ^ 2).toNNReal * h₀
  have hpt : ∀ᵐ ω ∂P,
      (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4 ≤
        (1 / (16 * (h₀ : ℝ))) * expBrownianFunctional ((4 * μ) / 4 ^ 2) B₄ T₄ ω := by
    filter_upwards [hB.cont] with ω hcont
    let q : ℝ := expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)
    let u_fn : ℝ → ℝ := fun s ↦ Real.exp (2 * (B s.toNNReal ω + μ * s))
    have hu_cont : Continuous u_fn :=
      Real.continuous_exp.comp (continuous_const.mul
        ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))
    have hconv (u : ℝ) : q ^ 4 + 4 * q ^ 3 * (u - q) ≤ u ^ 4 := by
      nlinarith [sq_nonneg (u - q), sq_nonneg (u + q), sq_nonneg q,
        mul_nonneg (sq_nonneg (u - q)) (add_nonneg (sq_nonneg (u + q))
          (mul_nonneg zero_le_two (sq_nonneg q)))]
    have hint_le : ∫ s in (0 : ℝ)..(h₀ : ℝ), (q ^ 4 + 4 * q ^ 3 * (u_fn s - q)) ≤
        ∫ s in (0 : ℝ)..(h₀ : ℝ), (u_fn s) ^ 4 :=
      intervalIntegral.integral_mono_on hhR.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun s _ ↦ hconv (u_fn s)
    have hlhs : ∫ s in (0 : ℝ)..(h₀ : ℝ), (q ^ 4 + 4 * q ^ 3 * (u_fn s - q)) =
        (h₀ : ℝ) * q ^ 4 := by
      have hadd := intervalIntegral.integral_add (a := (0 : ℝ)) (b := (h₀ : ℝ)) (μ := volume)
        (f := fun _ ↦ q ^ 4) (g := fun s ↦ 4 * q ^ 3 * (u_fn s - q))
        (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := (h₀ : ℝ)) (μ := volume)
        (f := u_fn) (g := fun _ ↦ q) (hu_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hsub,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      change (h₀ : ℝ) * q ^ 4 + 4 * q ^ 3 * (expBrownianFunctional μ B h₀ ω - (h₀ : ℝ) * q) =
        (h₀ : ℝ) * q ^ 4
      dsimp only [q]
      rw [mul_div_cancel₀ _ hhR.ne', sub_self, mul_zero, add_zero]
    have hrhs : ∫ s in (0 : ℝ)..(h₀ : ℝ), (u_fn s) ^ 4 =
        (1 / 16 : ℝ) * expBrownianFunctional ((4 * μ) / 4 ^ 2) B₄ T₄ ω := by
      have hcongr : (∫ s in (0 : ℝ)..(h₀ : ℝ), (u_fn s) ^ 4) =
          ∫ s in (0 : ℝ)..(h₀ : ℝ), Real.exp (2 * (4 * B s.toNNReal ω + (4 * μ) * s)) :=
        intervalIntegral.integral_congr fun s _ ↦ by
          dsimp [u_fn]; rw [← Real.rpow_natCast, ← Real.exp_mul]; congr 1; push_cast; ring
      rw [hcongr, integral_exp_two_mul_eq_expBrownianFunctional hc4 (4 * μ) B h₀ ω]
      exact congrArg (· * expBrownianFunctional ((4 * μ) / 4 ^ 2) B₄ T₄ ω) (by norm_num)
    rw [hlhs, hrhs] at hint_le
    rw [show q ^ 4 = (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4 from rfl] at hint_le
    have hdiv : (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4 ≤
        ((1 / 16 : ℝ) * expBrownianFunctional ((4 * μ) / 4 ^ 2) B₄ T₄ ω) / (h₀ : ℝ) :=
      (le_div_iff₀ hhR).mpr (by linarith)
    exact hdiv.trans_eq (by ring)
  have hmaj_int : Integrable
      (fun ω ↦ (1 / (16 * (h₀ : ℝ))) * expBrownianFunctional ((4 * μ) / 4 ^ 2) B₄ T₄ ω) P :=
    (hB₄.integrable_expBrownianFunctional _ T₄).const_mul _
  have haemeas : AEMeasurable (fun ω ↦ (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4) P :=
    ((hB.aemeasurable_expBrownianFunctional μ h₀).div_const (h₀ : ℝ)).pow_const 4
  have hint : Integrable (fun ω ↦ (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4) P :=
    hmaj_int.mono' haemeas.aestronglyMeasurable
      (hpt.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hω)
  refine ⟨hint, (integral_mono_ae hint hmaj_int hpt).trans ?_⟩
  rw [integral_const_mul]
  have hT₄_coe : (T₄ : ℝ) = 16 * (h₀ : ℝ) := by simp [T₄]; norm_num
  refine (mul_le_mul_of_nonneg_left
    (integral_expBrownianFunctional_le hB₄ ((4 * μ) / 4 ^ 2) T₄) (by positivity)).trans_eq ?_
  rw [hT₄_coe]
  have hexp_eq : |2 * (4 * μ / 4 ^ 2) + 2| * (16 * (h₀ : ℝ)) = |8 * μ + 32| * (h₀ : ℝ) := by
    calc
      |2 * (4 * μ / 4 ^ 2) + 2| * (16 * (h₀ : ℝ))
          = (|2 * (4 * μ / 4 ^ 2) + 2| * |(16 : ℝ)|) * (h₀ : ℝ) := by norm_num; ring
      _ = |(2 * (4 * μ / 4 ^ 2) + 2) * 16| * (h₀ : ℝ) := by rw [← abs_mul]
      _ = |8 * μ + 32| * (h₀ : ℝ) := by congr 2; ring
  rw [hexp_eq]; field_simp [hhR.ne']

/-- Reusable integrability and `L²`/expectation bound for
`ω ↦ exp(c * (B_{h₀} + μ h₀)) * (A_{h₀}^(μ)(B) / h₀)²` when `0 < h₀`. -/
private lemma integrable_and_integral_exp_mul_div_sq_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ c : ℝ) {h₀ : ℝ≥0} (hh₀ : 0 < h₀) :
    Integrable (fun ω ↦ Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ))) *
        (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2) P ∧
      ∫ ω, Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ))) *
          (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2 ∂P ≤
        (1 / 2) * Real.exp ((2 * c * μ + (2 * c) ^ 2 / 2) * (h₀ : ℝ)) +
          (1 / 2) * Real.exp (|8 * μ + 32| * (h₀ : ℝ)) := by
  have hE := integrable_and_integral_exp_drift_eval hB.toIsPreBrownianReal μ (2 * c) h₀
  have hA4 := integrable_and_integral_div_pow_four_le hB μ hh₀
  have hdom : Integrable (fun ω ↦
      (1 / 2 : ℝ) * Real.exp ((2 * c) * (B h₀ ω + μ * (h₀ : ℝ))) +
        (1 / 2 : ℝ) * (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4) P :=
    (hE.1.const_mul (1 / 2 : ℝ)).add (hA4.1.const_mul (1 / 2 : ℝ))
  have hpt (ω : Ω) :
      Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ))) *
          (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2 ≤
        (1 / 2 : ℝ) * Real.exp ((2 * c) * (B h₀ ω + μ * (h₀ : ℝ))) +
          (1 / 2 : ℝ) * (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4 := by
    let a := Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ)))
    let b := (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2
    have ha2 : a ^ 2 = Real.exp ((2 * c) * (B h₀ ω + μ * (h₀ : ℝ))) := by
      dsimp [a]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hb2 : b ^ 2 = (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 4 := by dsimp [b]; ring
    rw [← ha2, ← hb2]; nlinarith [sq_nonneg (a - b)]
  have hm : AEMeasurable (fun ω ↦ Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ))) *
      (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      (((hB.toIsPreBrownianReal.aemeasurable h₀).add_const _).const_mul c)).mul
      (((hB.aemeasurable_expBrownianFunctional μ h₀).div_const (h₀ : ℝ)).pow_const 2)
  have hint := hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]; exact hpt ω)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_add (hE.1.const_mul _) (hA4.1.const_mul _), integral_const_mul, integral_const_mul,
    hE.2]
  linarith [hA4.2]

private lemma integrable_exp_mul_div {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ c : ℝ) {h₀ : ℝ≥0} (hh₀ : 0 < h₀) :
    Integrable (fun ω ↦ Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ))) *
      (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ))) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hsq := (integrable_and_integral_exp_mul_div_sq_le hB μ (2 * c) hh₀).1
  have hm : AEMeasurable (fun ω ↦ Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ))) *
      (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ))) P :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      (((hB.toIsPreBrownianReal.aemeasurable h₀).add_const _).const_mul c)).mul
      ((hB.aemeasurable_expBrownianFunctional μ h₀).div_const (h₀ : ℝ))
  refine ((integrable_const (1 : ℝ)).add hsq).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  let x := Real.exp (c * (B h₀ ω + μ * (h₀ : ℝ))) * (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ))
  have hx2 : x ^ 2 = Real.exp ((2 * c) * (B h₀ ω + μ * (h₀ : ℝ))) *
      (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2 := by
    dsimp [x]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  simp only [Pi.add_apply, Real.norm_eq_abs]
  change |x| ≤ 1 + Real.exp ((2 * c) * (B h₀ ω + μ * (h₀ : ℝ))) *
    (expBrownianFunctional μ B h₀ ω / (h₀ : ℝ)) ^ 2
  nlinarith [sq_abs x, abs_nonneg x, hx2]

/-- Small-horizon `L¹` limit `E[exp(-2(m + 1)(B_h + μ h)) · (A_h / h)] → 1` as `h → 0⁺`, proved
via uniform `L²` boundedness and truncation. -/
private lemma tendsto_integral_exp_mul_div_nhdsGT_zero {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ m : ℝ) :
    Tendsto
      (fun h : ℝ ↦ ∫ ω,
        Real.exp (-2 * (m + 1) * (B h.toNNReal ω + μ * h)) *
          (expBrownianFunctional μ B h.toNNReal ω / h) ∂P)
      (𝓝[>] 0) (𝓝 1) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let c : ℝ := -2 * (m + 1)
  let X (h : ℝ) (ω : Ω) : ℝ :=
    Real.exp (c * (B h.toNNReal ω + μ * h)) * (expBrownianFunctional μ B h.toNNReal ω / h)
  let M : ℝ :=
    (1 / 2) * Real.exp |4 * c * μ + (4 * c) ^ 2 / 2| + (1 / 2) * Real.exp |8 * μ + 32| + 1
  have hM_pos : 1 ≤ M := by
    dsimp [M]; linarith [Real.exp_pos |4 * c * μ + (4 * c) ^ 2 / 2|, Real.exp_pos |8 * μ + 32|]
  have hX_prop {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
      AEMeasurable (X h) P ∧ Integrable (X h) P ∧ Integrable (fun ω ↦ (X h ω) ^ 2) P ∧
        (∀ ω, 0 ≤ X h ω) ∧ ∫ ω, (X h ω) ^ 2 ∂P ≤ M := by
    have hh_nn : 0 < h.toNNReal := Real.toNNReal_pos.mpr hh0
    have hh_coe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh0.le
    have hmeas : AEMeasurable (X h) P :=
      ((Real.continuous_exp.measurable.comp_aemeasurable
        (((hB.toIsPreBrownianReal.aemeasurable h.toNNReal).add_const (μ * h)).const_mul c)).mul
        ((hB.aemeasurable_expBrownianFunctional μ h.toNNReal).div_const h))
    have hX_int : Integrable (X h) P := by
      simpa [X, hh_coe] using integrable_exp_mul_div hB μ c hh_nn
    have hsq_pair := integrable_and_integral_exp_mul_div_sq_le hB μ (2 * c) hh_nn
    rw [hh_coe] at hsq_pair
    have hsq_eq : (fun ω ↦ (X h ω) ^ 2) = fun ω ↦
        Real.exp ((2 * c) * (B h.toNNReal ω + μ * h)) *
          (expBrownianFunctional μ B h.toNNReal ω / h) ^ 2 :=
      funext fun ω ↦ by dsimp [X]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    rw [← hsq_eq] at hsq_pair
    have hnn (ω : Ω) : 0 ≤ X h ω :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (expBrownianFunctional_nonneg μ B _ ω) hh0.le)
    have hsq_le : ∫ ω, (X h ω) ^ 2 ∂P ≤ M := by
      refine hsq_pair.2.trans ?_
      have he1 : Real.exp ((2 * (2 * c) * μ + (2 * (2 * c)) ^ 2 / 2) * h) ≤
          Real.exp |4 * c * μ + (4 * c) ^ 2 / 2| :=
        Real.exp_le_exp.mpr (by
          have ha : (2 * (2 * c) * μ + (2 * (2 * c)) ^ 2 / 2) * h =
              (4 * c * μ + (4 * c) ^ 2 / 2) * h := by ring
          rw [ha]
          calc
            (4 * c * μ + (4 * c) ^ 2 / 2) * h ≤ |4 * c * μ + (4 * c) ^ 2 / 2| * h :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hh0.le
            _ ≤ |4 * c * μ + (4 * c) ^ 2 / 2| * 1 :=
              mul_le_mul_of_nonneg_left hh1 (abs_nonneg _)
            _ = |4 * c * μ + (4 * c) ^ 2 / 2| := mul_one _)
      have he2 : Real.exp (|8 * μ + 32| * h) ≤ Real.exp |8 * μ + 32| :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg _) hh1)
      dsimp [M]; linarith
    exact ⟨hmeas, hX_int, hsq_pair.1, hnn, hsq_le⟩
  have hX_lim : ∀ᵐ ω ∂P, Tendsto (fun h : ℝ ↦ X h ω) (𝓝[>] 0) (𝓝 1) := by
    filter_upwards [hB.cont, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcont hB0
    have hE_lim : Tendsto (fun h : ℝ ↦ Real.exp (c * (B h.toNNReal ω + μ * h)))
        (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun h : ℝ ↦ Real.exp (c * (B h.toNNReal ω + μ * h))) :=
        Real.continuous_exp.comp (continuous_const.mul
          ((hcont.comp continuous_real_toNNReal).add (continuous_const.mul continuous_id)))
      have h0 : Real.exp (c * (B (0 : ℝ).toNNReal ω + μ * 0)) = 1 := by simp [hB0]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0])
    have hA_lim : Tendsto (fun h : ℝ ↦ expBrownianFunctional μ B h.toNNReal ω / h)
        (𝓝[>] 0) (𝓝 1) := by
      have hd := (hasDerivWithinAt_expBrownianFunctional (μ := μ) hcont 0).mono Ioi_subset_Ici_self
      rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _), NNReal.coe_zero] at hd
      have hval : Real.exp (2 * (B 0 ω + μ * 0)) = 1 := by simp [hB0]
      rw [hval] at hd
      exact hd.congr fun h ↦ by simp [slope_def_field, div_eq_inv_mul]
    simpa only [X, one_mul] using hE_lim.mul hA_lim
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := max (2 * M / ε) 2
  have hK_pos : 0 < K := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hmin1 : min (1 : ℝ) K = 1 := min_eq_left (le_trans (by norm_num) (le_max_right _ _))
  have hIoo_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hmin_tend : Tendsto (fun h : ℝ ↦ ∫ ω, min (X h ω) K ∂P) (𝓝[>] 0) (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _ω, min (1 : ℝ) K ∂P := by simp [hmin1]
    rw [h1]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
      (integrable_const K) ?_
    · filter_upwards [hIoo_mem] with h hh
      exact ((hX_prop hh.1 hh.2.le).1.min aemeasurable_const).aestronglyMeasurable
    · filter_upwards [hIoo_mem] with h hh
      exact Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min ((hX_prop hh.1 hh.2.le).2.2.2.1 ω) hK_pos.le)]
        exact min_le_right _ _
    · filter_upwards [hX_lim] with ω hω using hω.min tendsto_const_nhds
  rw [Metric.tendsto_nhds] at hmin_tend
  filter_upwards [hIoo_mem, hmin_tend (ε / 2) (half_pos hε)] with h hh hdist
  obtain ⟨hmX, hiX, hiX2, hnnX, hleM⟩ := hX_prop hh.1 hh.2.le
  have hmin_int : Integrable (fun ω ↦ min (X h ω) K) P :=
    (integrable_const K).mono' (hmX.min aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (hnnX ω) hK_pos.le)]; exact min_le_right _ _)
  have htail : |∫ ω, X h ω ∂P - ∫ ω, min (X h ω) K ∂P| ≤ ε / 2 := by
    have hineq (ω : Ω) : 0 ≤ X h ω - min (X h ω) K ∧
        X h ω - min (X h ω) K ≤ (X h ω) ^ 2 / K := by
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_or_gt (X h ω) K with hxK | hKx
      · rw [min_eq_left hxK, sub_self]; positivity
      · rw [min_eq_right hKx.le, le_div_iff₀ hK_pos]; nlinarith [hnnX ω]
    rw [← integral_sub hiX hmin_int, abs_of_nonneg (integral_nonneg fun ω ↦ (hineq ω).1)]
    calc
      ∫ ω, (X h ω - min (X h ω) K) ∂P ≤ ∫ ω, (X h ω) ^ 2 / K ∂P :=
        integral_mono (hiX.sub hmin_int) (hiX2.div_const K) fun ω ↦ (hineq ω).2
      _ = (∫ ω, (X h ω) ^ 2 ∂P) / K := integral_div K _
      _ ≤ M / (2 * M / ε) :=
        div_le_div₀ (by positivity) hleM (by positivity) (le_max_left _ _)
      _ = ε / 2 := by
        have hM_ne : M ≠ 0 := (lt_of_lt_of_le zero_lt_one hM_pos).ne'
        field_simp [hM_ne, hε.ne']
  rw [Real.dist_eq] at hdist ⊢
  linarith [abs_sub_le (∫ ω, X h ω ∂P) (∫ ω, min (X h ω) K ∂P) 1]

/-- Small-horizon remainder limit `E[exp(-2(m + 2)(B_h + μ h)) · A_h² / h] → 0` as `h → 0⁺`. -/
private lemma tendsto_integral_exp_mul_sq_div_nhdsGT_zero {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ m : ℝ) :
    Tendsto
      (fun h : ℝ ↦ ∫ ω,
        Real.exp (-2 * (m + 2) * (B h.toNNReal ω + μ * h)) *
          (expBrownianFunctional μ B h.toNNReal ω) ^ 2 / h ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := -2 * (m + 2)
  let B_const : ℝ :=
    (1 / 2) * Real.exp |2 * c * μ + (2 * c) ^ 2 / 2| + (1 / 2) * Real.exp |8 * μ + 32|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun h : ℝ ↦ B_const * h) (𝓝[>] 0) (𝓝 0) by
      simpa using (continuous_id.tendsto (0 : ℝ)).const_mul B_const |>.mono_left nhdsWithin_le_nhds)
    ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    exact integral_nonneg fun ω ↦
      div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hh.1.le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    have hh_nn : 0 < h.toNNReal := Real.toNNReal_pos.mpr hh.1
    have hh_coe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh.1.le
    have hsq := integrable_and_integral_exp_mul_div_sq_le hB μ c hh_nn
    rw [hh_coe] at hsq
    have hrew : (fun ω ↦ Real.exp (-2 * (m + 2) * (B h.toNNReal ω + μ * h)) *
        (expBrownianFunctional μ B h.toNNReal ω) ^ 2 / h) =
        fun ω ↦ h * (Real.exp (c * (B h.toNNReal ω + μ * h)) *
          (expBrownianFunctional μ B h.toNNReal ω / h) ^ 2) :=
      funext fun ω ↦ by dsimp [c]; field_simp [hh.1.ne']
    rw [hrew, integral_const_mul]
    have he1 : Real.exp ((2 * c * μ + (2 * c) ^ 2 / 2) * h) ≤
        Real.exp |2 * c * μ + (2 * c) ^ 2 / 2| :=
      Real.exp_le_exp.mpr (by
        calc
          (2 * c * μ + (2 * c) ^ 2 / 2) * h ≤ |2 * c * μ + (2 * c) ^ 2 / 2| * h :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hh.1.le
          _ ≤ |2 * c * μ + (2 * c) ^ 2 / 2| * 1 :=
            mul_le_mul_of_nonneg_left hh.2.le (abs_nonneg _)
          _ = |2 * c * μ + (2 * c) ^ 2 / 2| := mul_one _)
    have he2 : Real.exp (|8 * μ + 32| * h) ≤ Real.exp |8 * μ + 32| :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (abs_nonneg _) hh.2.le)
    have hbd_int : ∫ ω, Real.exp (c * (B h.toNNReal ω + μ * h)) *
        (expBrownianFunctional μ B h.toNNReal ω / h) ^ 2 ∂P ≤ B_const := by
      dsimp [B_const]; linarith [hsq.2]
    exact (mul_le_mul_of_nonneg_left hbd_int hh.1.le).trans_eq (mul_comm _ _)

/-- **Right-derivative of `negMomentExpBrownianFunctional` on `(0, ∞)`**. -/
private theorem hasDerivWithinAt_Ioi_negMomentExpBrownianFunctional
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (negMomentExpBrownianFunctional μ B P m)
      (-m * negMomentExpBrownianFunctional μ B P (m + 1) t +
        2 * m * (m - μ) * negMomentExpBrownianFunctional μ B P m t)
      (Ioi t) t := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let Mf := negMomentExpBrownianFunctional μ B P
  let L : ℝ := -m * Mf (m + 1) t + 2 * m * (m - μ) * Mf m t
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _)]
  suffices hh_lim : Tendsto (fun h : ℝ ↦ (Mf m (t + h) - Mf m t) / h) (𝓝[>] 0) (𝓝 L) by
    have hcont_sub : Continuous (fun s : ℝ ↦ s - t) := continuous_id.sub continuous_const
    have hmap : Tendsto (fun s : ℝ ↦ s - t) (𝓝[>] t) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (hcont_sub.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.mpr hs
    refine (hh_lim.comp hmap).congr fun s ↦ ?_
    simp [Function.comp_apply, slope_def_field, Mf]
  let t₀ : ℝ≥0 := t.toNNReal
  have ht₀_pos : 0 < t₀ := Real.toNNReal_pos.mpr ht
  let J₁ (h : ℝ) : ℝ :=
    ∫ ω, Real.exp (-2 * (m + 1) * (B h.toNNReal ω + μ * h)) *
      (expBrownianFunctional μ B h.toNNReal ω / h) ∂P
  let J₂ (h : ℝ) : ℝ :=
    ∫ ω, Real.exp (-2 * (m + 2) * (B h.toNNReal ω + μ * h)) *
      (expBrownianFunctional μ B h.toNNReal ω) ^ 2 / h ∂P
  let J₃ (h : ℝ) : ℝ := (Real.exp (2 * m * (m - μ) * h) - 1) / h
  have hJ₁_lim : Tendsto J₁ (𝓝[>] 0) (𝓝 1) := tendsto_integral_exp_mul_div_nhdsGT_zero hB μ m
  have hJ₂_lim : Tendsto J₂ (𝓝[>] 0) (𝓝 0) := tendsto_integral_exp_mul_sq_div_nhdsGT_zero hB μ m
  have hJ₃_lim : Tendsto J₃ (𝓝[>] 0) (𝓝 (2 * m * (m - μ))) := by
    have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (2 * m * (m - μ) * h)) (2 * m * (m - μ)) 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).const_mul (2 * m * (m - μ))).exp).congr_deriv ?_
      simp [id]
    simpa [J₃, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  let lo (h : ℝ) : ℝ := -m * Mf (m + 1) t * J₁ h + J₃ h * Mf m t
  let hi (h : ℝ) : ℝ := lo h + (m * (m + 1) / 2) * Mf (m + 2) t * J₂ h
  have hlo_lim : Tendsto lo (𝓝[>] 0) (𝓝 L) := by
    simpa [lo, L] using (hJ₁_lim.const_mul (-m * Mf (m + 1) t)).add (hJ₃_lim.mul_const (Mf m t))
  have hhi_lim : Tendsto hi (𝓝[>] 0) (𝓝 L) := by
    simpa [hi] using hlo_lim.add (hJ₂_lim.const_mul ((m * (m + 1) / 2) * Mf (m + 2) t))
  have hbounds : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      lo h ≤ (Mf m (t + h) - Mf m t) / h ∧ (Mf m (t + h) - Mf m t) / h ≤ hi h := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    let h₀ : ℝ≥0 := h.toNNReal
    have hh₀_pos : 0 < h₀ := Real.toNNReal_pos.mpr hh.1
    have hh_coe : (h₀ : ℝ) = h := Real.coe_toNNReal h hh.1.le
    let B_sh : ℝ≥0 → Ω → ℝ := fun v ω ↦ B (h₀ + v) ω - B h₀ ω
    have hB_sh : IsBrownianReal B_sh P := hB.shift h₀
    let A_sh : Ω → ℝ := expBrownianFunctional μ B_sh t₀
    let E_h : Ω → ℝ := fun ω ↦ Real.exp (2 * (B h₀ ω + μ * h))
    let V_h : Ω → ℝ := fun ω ↦ (E_h ω)⁻¹ * expBrownianFunctional μ B h₀ ω
    have hind_base : IndepFun A_sh (fun ω ↦ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P :=
      indepFun_shift_expBrownianFunctional hB μ h₀ t₀
    have hth_nn : (t + h).toNNReal = h₀ + t₀ := by
      apply NNReal.eq
      rw [NNReal.coe_add, hh_coe, Real.coe_toNNReal t ht.le,
        Real.coe_toNNReal (t + h) (add_pos ht hh.1).le, add_comm]
    have hsplit_ae : ∀ᵐ ω ∂P,
        (expBrownianFunctional μ B (h₀ + t₀) ω) ^ (-m) =
          (E_h ω) ^ (-m) * (A_sh ω + V_h ω) ^ (-m) := by
      filter_upwards [hB.cont] with ω hcont
      have hsplit := expBrownianFunctional_add_eq μ B h₀ t₀ hcont
      rw [hh_coe] at hsplit
      have hfactor : expBrownianFunctional μ B (h₀ + t₀) ω = E_h ω * (A_sh ω + V_h ω) := by
        rw [hsplit]
        change expBrownianFunctional μ B h₀ ω + E_h ω * A_sh ω = E_h ω * (A_sh ω + V_h ω)
        have hE_ne : E_h ω ≠ 0 := (Real.exp_pos _).ne'
        dsimp only [V_h]
        field_simp [hE_ne]
        ring
      have hAV_nn : 0 ≤ A_sh ω + V_h ω :=
        add_nonneg (expBrownianFunctional_nonneg _ _ _ _)
          (mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (expBrownianFunctional_nonneg _ _ _ _))
      rw [hfactor, Real.mul_rpow (Real.exp_pos _).le hAV_nn]
    have hM_eq (q : ℝ) : Mf q t = ∫ ω, (A_sh ω) ^ (-q) ∂P :=
      hB.integral_rpow_expBrownianFunctional_eq hB_sh μ t₀ (-q)
    have hint1 : Integrable (fun ω ↦ (E_h ω) ^ (-m) * (A_sh ω + V_h ω) ^ (-m)) P :=
      (hB.integrable_rpow_expBrownianFunctional μ
        (add_pos_of_pos_of_nonneg hh₀_pos (zero_le : (0 : ℝ≥0) ≤ t₀)) (-m)).congr hsplit_ae
    have hint2 : Integrable (fun ω ↦ (A_sh ω) ^ (-m)) P :=
      hB_sh.integrable_rpow_expBrownianFunctional μ ht₀_pos (-m)
    have hint_diff : Integrable
        (fun ω ↦ ((E_h ω) ^ (-m) * (A_sh ω + V_h ω) ^ (-m) - (A_sh ω) ^ (-m)) / h) P :=
      (hint1.sub hint2).div_const h
    have hdiff_eq : (Mf m (t + h) - Mf m t) / h =
        ∫ ω, (((E_h ω) ^ (-m) * (A_sh ω + V_h ω) ^ (-m) - (A_sh ω) ^ (-m)) / h) ∂P := by
      rw [hM_eq m]
      dsimp only [Mf]
      rw [negMomentExpBrownianFunctional_apply, hth_nn, integral_congr_ae hsplit_ae,
        ← integral_sub hint1 hint2, ← integral_div]
    let g₁ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-2 * (m + 1) * (p.1 + μ * h)) * (p.2 / h)
    let g₂ : ℝ × ℝ → ℝ := fun p ↦ ((Real.exp (2 * (p.1 + μ * h))) ^ (-m) - 1) / h
    let g₃ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-2 * (m + 2) * (p.1 + μ * h)) * p.2 ^ 2 / h
    have hg₁_m : Measurable g₁ := by dsimp only [g₁]; fun_prop
    have hg₂_m : Measurable g₂ := by dsimp only [g₂]; fun_prop
    have hg₃_m : Measurable g₃ := by dsimp only [g₃]; fun_prop
    have hind₁ : IndepFun (fun ω ↦ A_sh ω ^ (-(m + 1)))
        (fun ω ↦ g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P :=
      hind_base.comp (measurable_id.pow_const (-(m + 1))) hg₁_m
    have hind₂ : IndepFun (fun ω ↦ A_sh ω ^ (-m))
        (fun ω ↦ g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P :=
      hind_base.comp (measurable_id.pow_const (-m)) hg₂_m
    have hind₃ : IndepFun (fun ω ↦ A_sh ω ^ (-(m + 2)))
        (fun ω ↦ g₃ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P :=
      hind_base.comp (measurable_id.pow_const (-(m + 2))) hg₃_m
    have hi_A1 := hB_sh.integrable_rpow_expBrownianFunctional μ ht₀_pos (-(m + 1))
    have hi_A2 := hB_sh.integrable_rpow_expBrownianFunctional μ ht₀_pos (-(m + 2))
    have hi_g1 : Integrable (fun ω ↦ g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P := by
      simpa [g₁, hh_coe] using integrable_exp_mul_div hB μ (-2 * (m + 1)) hh₀_pos
    have hEm_int := integrable_and_integral_exp_drift_eval hB.toIsPreBrownianReal μ (-2 * m) h₀
    rw [hh_coe] at hEm_int
    have hEm_pt (ω : Ω) : (E_h ω) ^ (-m) = Real.exp (-2 * m * (B h₀ ω + μ * h)) := by
      dsimp [E_h]; rw [← Real.exp_mul]; congr 1; ring
    have hi_g2 : Integrable (fun ω ↦ g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P := by
      dsimp [g₂]; simp_rw [show ∀ ω, (Real.exp (2 * (B h₀ ω + μ * h))) ^ (-m) =
        Real.exp (-2 * m * (B h₀ ω + μ * h)) from hEm_pt]
      exact (hEm_int.1.sub (integrable_const 1)).div_const h
    have hi_g3 : Integrable (fun ω ↦ g₃ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P := by
      have hsq := (integrable_and_integral_exp_mul_div_sq_le hB μ (-2 * (m + 2)) hh₀_pos).1
      rw [hh_coe] at hsq
      refine (hsq.const_mul h).congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp [g₃]; field_simp [hh.1.ne']
    have hprod1 : Integrable (fun ω ↦ -m * (A_sh ω) ^ (-(m + 1)) *
        g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P := by
      simpa [mul_assoc] using (hind₁.integrable_mul hi_A1 hi_g1).const_mul (-m)
    have hprod2 : Integrable (fun ω ↦ g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω) *
        (A_sh ω) ^ (-m)) P := hind₂.symm.integrable_mul hi_g2 hint2
    have hint_lo : Integrable (fun ω ↦ -m * (A_sh ω) ^ (-(m + 1)) *
        g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω) +
        g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω) * (A_sh ω) ^ (-m)) P := hprod1.add hprod2
    have hint_rem : Integrable (fun ω ↦ (m * (m + 1) / 2) * (A_sh ω) ^ (-(m + 2)) *
        g₃ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) P := by
      simpa [mul_assoc] using (hind₃.integrable_mul hi_A2 hi_g3).const_mul (m * (m + 1) / 2)
    have hlo_int_eq : lo h = ∫ ω, (-m * (A_sh ω) ^ (-(m + 1)) *
        g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω) +
        g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω) * (A_sh ω) ^ (-m)) ∂P := by
      rw [integral_add hprod1 hprod2]
      have h1 : ∫ ω, -m * (A_sh ω) ^ (-(m + 1)) *
          g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω) ∂P = -m * Mf (m + 1) t * J₁ h := by
        rw [show (fun ω ↦ -m * (A_sh ω) ^ (-(m + 1)) *
            g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) =
            fun ω ↦ -m * ((A_sh ω) ^ (-(m + 1)) *
              g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) from funext fun _ ↦ mul_assoc _ _ _,
          integral_const_mul,
          hind₁.integral_fun_mul_eq_mul_integral hi_A1.aestronglyMeasurable
            hi_g1.aestronglyMeasurable,
          ← hM_eq (m + 1)]
        dsimp [J₁, g₁, h₀]; ring
      have h2 : ∫ ω, g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω) * (A_sh ω) ^ (-m) ∂P =
          J₃ h * Mf m t := by
        rw [hind₂.symm.integral_fun_mul_eq_mul_integral hi_g2.aestronglyMeasurable
          hint2.aestronglyMeasurable, ← hM_eq m]
        congr 1; dsimp [g₂, J₃]
        simp_rw [show ∀ ω, (Real.exp (2 * (B h₀ ω + μ * h))) ^ (-m) =
          Real.exp (-2 * m * (B h₀ ω + μ * h)) from hEm_pt]
        rw [integral_div, integral_sub hEm_int.1 (integrable_const 1), hEm_int.2, integral_const,
          probReal_univ, one_smul]
        congr 3; ring
      dsimp only [lo]; rw [h1, h2]
    have hrem_int_eq : (m * (m + 1) / 2) * Mf (m + 2) t * J₂ h =
        ∫ ω, (m * (m + 1) / 2) * (A_sh ω) ^ (-(m + 2)) *
          g₃ (B h₀ ω, expBrownianFunctional μ B h₀ ω) ∂P := by
      rw [show (fun ω ↦ (m * (m + 1) / 2) * (A_sh ω) ^ (-(m + 2)) *
          g₃ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) =
          fun ω ↦ (m * (m + 1) / 2) * ((A_sh ω) ^ (-(m + 2)) *
            g₃ (B h₀ ω, expBrownianFunctional μ B h₀ ω)) from funext fun _ ↦ mul_assoc _ _ _,
        integral_const_mul,
        hind₃.integral_fun_mul_eq_mul_integral hi_A2.aestronglyMeasurable
          hi_g3.aestronglyMeasurable,
        ← hM_eq (m + 2)]
      dsimp [J₂, g₃, h₀]; ring
    have hpt_sand : ∀ᵐ ω ∂P,
        -m * (A_sh ω) ^ (-(m + 1)) * g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω) +
            g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω) * (A_sh ω) ^ (-m) ≤
          ((E_h ω) ^ (-m) * (A_sh ω + V_h ω) ^ (-m) - (A_sh ω) ^ (-m)) / h ∧
        ((E_h ω) ^ (-m) * (A_sh ω + V_h ω) ^ (-m) - (A_sh ω) ^ (-m)) / h ≤
          (-m * (A_sh ω) ^ (-(m + 1)) * g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω) +
            g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω) * (A_sh ω) ^ (-m)) +
            (m * (m + 1) / 2) * (A_sh ω) ^ (-(m + 2)) *
              g₃ (B h₀ ω, expBrownianFunctional μ B h₀ ω) := by
      filter_upwards [hB_sh.cont] with ω hcont_sh
      have hA_pos : 0 < A_sh ω := expBrownianFunctional_pos ht₀_pos hcont_sh
      have hV_nn : 0 ≤ V_h ω :=
        mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (expBrownianFunctional_nonneg _ _ _ _)
      have hsand := rpow_neg_quadratic_sandwich hm hA_pos hV_nn
      have hEV : (E_h ω) ^ (-m) * (V_h ω / h) = g₁ (B h₀ ω, expBrownianFunctional μ B h₀ ω) := by
        dsimp [E_h, V_h, g₁]; rw [← Real.exp_mul, ← Real.exp_neg]
        have hexp : Real.exp (2 * (B h₀ ω + μ * h) * -m) * Real.exp (-(2 * (B h₀ ω + μ * h))) =
            Real.exp (-2 * (m + 1) * (B h₀ ω + μ * h)) := by rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (2 * (B h₀ ω + μ * h) * -m) *
              (Real.exp (-(2 * (B h₀ ω + μ * h))) * expBrownianFunctional μ B h₀ ω / h)
              = (Real.exp (2 * (B h₀ ω + μ * h) * -m) * Real.exp (-(2 * (B h₀ ω + μ * h)))) *
                  (expBrownianFunctional μ B h₀ ω / h) := by ring
          _ = _ := by rw [hexp]
      have hEV2 : (E_h ω) ^ (-m) * ((V_h ω) ^ 2 / h) =
          g₃ (B h₀ ω, expBrownianFunctional μ B h₀ ω) := by
        dsimp [E_h, V_h, g₃]; rw [mul_pow, ← Real.exp_mul, ← Real.exp_neg, sq (Real.exp _)]
        have hexp : Real.exp (2 * (B h₀ ω + μ * h) * -m) *
            (Real.exp (-(2 * (B h₀ ω + μ * h))) * Real.exp (-(2 * (B h₀ ω + μ * h)))) =
            Real.exp (-2 * (m + 2) * (B h₀ ω + μ * h)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc
          Real.exp (2 * (B h₀ ω + μ * h) * -m) *
              (Real.exp (-(2 * (B h₀ ω + μ * h))) * Real.exp (-(2 * (B h₀ ω + μ * h))) *
                expBrownianFunctional μ B h₀ ω ^ 2 / h)
              = (Real.exp (2 * (B h₀ ω + μ * h) * -m) *
                  (Real.exp (-(2 * (B h₀ ω + μ * h))) * Real.exp (-(2 * (B h₀ ω + μ * h))))) *
                  expBrownianFunctional μ B h₀ ω ^ 2 / h := by ring
          _ = _ := by rw [hexp]
      have hrew1 : (E_h ω) ^ (-m) *
          (((A_sh ω + V_h ω) ^ (-m) - (A_sh ω) ^ (-m) + m * (A_sh ω) ^ (-(m + 1)) * V_h ω) / h) =
          ((E_h ω) ^ (-m) * (A_sh ω + V_h ω) ^ (-m) - (A_sh ω) ^ (-m)) / h -
            (-m * (A_sh ω) ^ (-(m + 1)) * ((E_h ω) ^ (-m) * (V_h ω / h)) +
              g₂ (B h₀ ω, expBrownianFunctional μ B h₀ ω) * (A_sh ω) ^ (-m)) := by
        dsimp [g₂, E_h]; field_simp [hh.1.ne']; ring
      have hrew2 : (E_h ω) ^ (-m) *
          ((m * (m + 1) / 2) * (A_sh ω) ^ (-(m + 2)) * (V_h ω) ^ 2 / h) =
          (m * (m + 1) / 2) * (A_sh ω) ^ (-(m + 2)) * ((E_h ω) ^ (-m) * ((V_h ω) ^ 2 / h)) := by
        ring
      have hEh_nn : 0 ≤ (E_h ω) ^ (-m) := (Real.rpow_pos_of_pos (Real.exp_pos _) (-m)).le
      have h1 := mul_nonneg hEh_nn (div_nonneg hsand.1 hh.1.le)
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsand.2 hh.1.le) hEh_nn
      rw [hrew1, hEV] at h1
      rw [hrew1, hrew2, hEV, hEV2] at h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · rw [hlo_int_eq, hdiff_eq]
      exact integral_mono_ae hint_lo hint_diff (hpt_sand.mono fun _ h ↦ h.1)
    · dsimp only [hi]
      rw [hdiff_eq, hlo_int_eq, hrem_int_eq, ← integral_add hint_lo hint_rem]
      exact integral_mono_ae hint_diff (hint_lo.add hint_rem) (hpt_sand.mono fun _ h ↦ h.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- **Two-sided derivative of `negMomentExpBrownianFunctional`**: for every standard Brownian motion
`hB : IsBrownianReal B P`, drift `μ : ℝ`, `0 < m`, and `0 < t`,
`d/dt M_m^(μ)(t) = -m * M_{m + 1}^(μ)(t) + 2 * m * (m - μ) * M_m^(μ)(t)`. -/
theorem IsBrownianReal.hasDerivAt_negMomentExpBrownianFunctional
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (negMomentExpBrownianFunctional μ B P m)
      (-m * negMomentExpBrownianFunctional μ B P (m + 1) t +
        2 * m * (m - μ) * negMomentExpBrownianFunctional μ B P m t) t := by
  let f := negMomentExpBrownianFunctional μ B P m
  let f' : ℝ → ℝ := fun s ↦
    -m * negMomentExpBrownianFunctional μ B P (m + 1) s +
      2 * m * (m - μ) * negMomentExpBrownianFunctional μ B P m s
  have hf_cont : ContinuousOn f (Ioi 0) :=
    hB.continuousOn_negMomentExpBrownianFunctional μ hm
  have hf'_cont : ContinuousOn f' (Ioi 0) :=
    ((hB.continuousOn_negMomentExpBrownianFunctional μ (by linarith : 0 < m + 1)).const_mul
      (-m)).add ((hB.continuousOn_negMomentExpBrownianFunctional μ hm).const_mul (2 * m * (m - μ)))
  let g : ℝ → ℝ := fun s ↦ f' (max s (t / 4))
  have hg_cont : Continuous g :=
    hf'_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦
      lt_of_lt_of_le (by positivity : 0 < t / 4) (le_max_right s (t / 4))
  let a : ℝ := t / 2
  have ha_pos : 0 < a := half_pos ht
  have hgt : g t = f' t := by
    dsimp [g]; rw [max_eq_left (by linarith : t / 4 ≤ t)]
  have hftc_deriv := (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a t)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add (f a)
  rw [hgt] at hftc_deriv
  refine hftc_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (by linarith : t / 4 < t)] with x hx
  have huIcc_sub : uIcc a x ⊆ Ici (t / 4) := fun y hy ↦ by
    rcases le_total a x with hax | hxa
    · rw [uIcc_of_le hax] at hy; change t / 4 ≤ y; dsimp [a] at hy; linarith [hy.1, ht]
    · rw [uIcc_of_ge hxa] at hy; change t / 4 ≤ y; linarith [hy.1, show t / 4 < x from hx]
  have huIcc_pos : uIcc a x ⊆ Ioi 0 := fun y hy ↦
    lt_of_lt_of_le (by positivity : 0 < t / 4) (huIcc_sub hy)
  have hg_eq : ∫ y in a..x, g y = ∫ y in a..x, f' y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      dsimp [g]; rw [max_eq_left (huIcc_sub hy)]
  have hsub := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf_cont.mono huIcc_pos)
    (fun y hy ↦ hasDerivWithinAt_Ioi_negMomentExpBrownianFunctional hB μ hm
      (huIcc_pos (Ioo_subset_Icc_self hy)))
    ((hf'_cont.mono huIcc_pos).intervalIntegrable)
  change f x = f a + ∫ y in a..x, g y
  linarith [hg_eq, hsub]

/-- Explicit derivative formula for `negMomentExpBrownianFunctional` at `0 < t` (`0 < m`). -/
theorem IsBrownianReal.deriv_negMomentExpBrownianFunctional
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 0 < t) :
    deriv (negMomentExpBrownianFunctional μ B P m) t =
      -m * negMomentExpBrownianFunctional μ B P (m + 1) t +
        2 * m * (m - μ) * negMomentExpBrownianFunctional μ B P m t :=
  (hB.hasDerivAt_negMomentExpBrownianFunctional μ hm ht).deriv

/-- Rearranged recurrence `M_{m + 1}^(μ)(t) = 2(m - μ) M_m^(μ)(t) - (1 / m) (M_m^(μ))'(t)` for
`0 < m` and `0 < t`. -/
theorem IsBrownianReal.negMomentExpBrownianFunctional_add_one
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 0 < t) :
    negMomentExpBrownianFunctional μ B P (m + 1) t =
      2 * (m - μ) * negMomentExpBrownianFunctional μ B P m t -
        (1 / m) * deriv (negMomentExpBrownianFunctional μ B P m) t := by
  rw [hB.deriv_negMomentExpBrownianFunctional μ hm ht]
  field_simp [hm.ne']
  ring

/-- **Donati-Martin–Matsumoto–Yor / Dufresne Negative-Moment Differential Recurrence**
(Donati-Martin, Matsumoto, and Yor 2000, *Statist. Probab. Lett.* 49, 45–52, Proposition 2.1;
Dufresne 2001, *Adv. Appl. Probab.* 33, 223–241): for every standard Brownian motion
`hB : IsBrownianReal B P`, drift `μ : ℝ`, `0 < m`, and `0 < t`,
`E[(A_t^(μ))^(-(m + 1))] = 2(m - μ) E[(A_t^(μ))^(-m)] - (1 / m) d/dt E[(A_t^(μ))^(-m)]`. -/
theorem IsBrownianReal.neg_moment_recurrence_expBrownianFunctional
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m)
    {t : ℝ} (ht : 0 < t) :
    ∫ ω, (expBrownianFunctional μ B t.toNNReal ω) ^ (-(m + 1)) ∂P =
      2 * (m - μ) * (∫ ω, (expBrownianFunctional μ B t.toNNReal ω) ^ (-m) ∂P) -
        (1 / m) * deriv (fun s : ℝ ↦ ∫ ω, (expBrownianFunctional μ B s.toNNReal ω) ^ (-m) ∂P) t :=
  hB.negMomentExpBrownianFunctional_add_one μ hm ht

end Recurrence

section Smoothness

open scoped ContDiff

/-- **All-order `C^∞((0, ∞), ℝ)` smoothness of negative moments**: for every standard Brownian
motion `hB : IsBrownianReal B P`, drift `μ : ℝ`, and `0 < m`,
`ContDiffOn ℝ ∞ (negMomentExpBrownianFunctional μ B P m) (Ioi 0)`. -/
theorem IsBrownianReal.contDiffOn_negMomentExpBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (μ : ℝ) {m : ℝ} (hm : 0 < m) :
    ContDiffOn ℝ ∞ (negMomentExpBrownianFunctional μ B P m) (Ioi 0) := by
  have hfin : ∀ (k : ℕ) {q : ℝ}, 0 < q →
      ContDiffOn ℝ k (negMomentExpBrownianFunctional μ B P q) (Ioi 0) := by
    intro k
    induction k with
    | zero =>
      intro q hq
      exact contDiffOn_zero.mpr (hB.continuousOn_negMomentExpBrownianFunctional μ hq)
    | succ k ih =>
      intro q hq
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun t ht ↦ (hB.hasDerivAt_negMomentExpBrownianFunctional μ hq
        ht).differentiableAt.differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
      refine (((ih (by linarith : 0 < q + 1)).const_smul (-q)).add
        ((ih hq).const_smul (2 * q * (q - μ)))).congr fun t ht ↦ ?_
      simp only [smul_eq_mul]
      exact hB.deriv_negMomentExpBrownianFunctional μ hq ht
  exact contDiffOn_infty.mpr fun k ↦ hfin k hm

end Smoothness

end ProbabilityTheory
