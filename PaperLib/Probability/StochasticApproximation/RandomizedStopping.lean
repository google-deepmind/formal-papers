/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Smooth Stochastic Descent and Randomized Stopping Complexity Rates

This module develops the Ghadimi–Lan smooth stochastic descent and randomized-stopping complexity
theory on arbitrary complete real inner product spaces:

1. **Discrete step-size partial-sum bounds**: harmonic and inverse-square-root finite sum
   inequalities governing $\tau_k = \alpha / \sqrt{k + 1}$ and $\tau_k = \alpha / \sqrt{N}$.
2. **Smooth stochastic one-step descent**: conditional and expected one-step descent inequalities
   for `TauCeti.HasLipschitzGrad L W gradW` under adapted drift and square-integrable
   martingale-difference noise, using exact conditional Hilbert orthogonality
   $\mathbb{E}[\langle d_k, e_k \rangle \mid \mathcal{F}_k] = 0$.
3. **Finite-horizon weighted telescoping and randomized stopping**: deterministic weighted
   telescoping, canonical step-weighted and uniform probability measures on `Fin N`, product-measure
   expectation identities, and general independent randomized-stopping expectation identities.
4. **Ghadimi–Lan complexity rates and witnesses**: explicit non-asymptotic
   $O(1 / \sqrt{N}) + \rho / c$ and $O(\ln N / \sqrt{N}) + \rho / c$ rates, together with
   nontrivial positive and hypothesis-sharpness counterexample witnesses.

## Main declarations

* `ProbabilityTheory.polyStepSize_half_eq`, `ProbabilityTheory.sum_inv_succ_le_one_add_log`,
  `ProbabilityTheory.sqrt_le_sum_inv_sqrt_succ`, `ProbabilityTheory.stepClock_polyStepSize_half_ge`,
  `ProbabilityTheory.inv_sqrt_step_sum_sq_div_sum_le`,
  `ProbabilityTheory.const_step_sum_sq_div_sum_eq`: discrete partial-sum bounds.
* `ProbabilityTheory.condExp_smooth_step_le`, `ProbabilityTheory.integral_smooth_step_le`,
  `ProbabilityTheory.condExp_smooth_lyapunov_step_le`,
  `ProbabilityTheory.integral_smooth_lyapunov_step_le`: smooth stochastic one-step descent bounds.
* `ProbabilityTheory.weighted_sum_le_of_one_step_descent`,
  `ProbabilityTheory.stepWeightedMeasure`, `ProbabilityTheory.uniformFinMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureStepWeightedMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureUniformFinMeasure`,
  `ProbabilityTheory.integral_prod_stepWeightedMeasure`,
  `ProbabilityTheory.integral_prod_uniformFinMeasure`,
  `ProbabilityTheory.integral_stopping_eq_weighted_avg`: weighted telescoping, stopping measures,
  and expectation identities.
* `ProbabilityTheory.randomizedStopping_rate_of_descent`,
  `ProbabilityTheory.randomizedStopping_rate_const_step`,
  `ProbabilityTheory.randomizedStopping_rate_inv_sqrt_step`,
  `ProbabilityTheory.randomizedStopping_rate_const_step_prod`,
  `ProbabilityTheory.randomizedStopping_rate_inv_sqrt_step_prod`: Ghadimi–Lan randomized-stopping
  complexity rates.
* `ProbabilityTheory.exists_nontrivial_smooth_stochastic_descent_witness`,
  `ProbabilityTheory.exists_stepWeightedMeasure_ne_uniformFinMeasure`,
  `ProbabilityTheory.not_forall_sum_inv_succ_le_log`,
  `ProbabilityTheory.exists_biased_noise_violating_smooth_step_le`,
  `ProbabilityTheory.exists_dependent_stopping_ne_weighted_avg`: positive and sharpness witnesses.

## References

* Qiang Li, Hoi-To Wai, *State Dependent Performative Prediction with Stochastic Approximation*,
  arXiv:2110.00800 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Discrete step-size partial-sum bounds -/

section DiscreteStepSums

/-- Identification of `polyStepSize α 1 (1 / 2)` with `k ↦ α / √(k + 1)`. -/
theorem polyStepSize_half_eq (α : ℝ) (k : ℕ) :
    polyStepSize α 1 (1 / 2) k = α / Real.sqrt ((k : ℝ) + 1) := by
  rw [polyStepSize_apply, Real.sqrt_eq_rpow]

/-- Logarithmic upper bound on the harmonic partial sum: for `N ≥ 1`,
`∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log N`. -/
theorem sum_inv_succ_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : ((k : ℝ) + 1)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne', inv_div] at hlog
      have hdiff : (1 : ℝ) - (k : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1)⁻¹ := by
        field_simp [hk1_pos.ne']; ring
      linarith
    push_cast; linarith

/-- Lower bound on the inverse-square-root partial sum: for every `N : ℕ`,
`Real.sqrt N ≤ ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹`. -/
theorem sqrt_le_sum_inv_sqrt_succ (N : ℕ) :
    Real.sqrt N ≤ ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hsum :
        ∑ _ ∈ Finset.range N, (Real.sqrt N)⁻¹ ≤
          ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hk1_le)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    exact le_trans (by rw [← div_eq_mul_inv, le_div_iff₀ hsqrt_pos,
      Real.mul_self_sqrt hN_pos.le]) hsum

/-- Lower bound on `stepClock (polyStepSize α 1 (1 / 2)) N` for `0 ≤ α`. -/
theorem stepClock_polyStepSize_half_ge {α : ℝ} (hα : 0 ≤ α) (N : ℕ) :
    α * Real.sqrt N ≤ stepClock (polyStepSize α 1 (1 / 2)) N := by
  rw [stepClock_def]
  have hrewrite :
      ∑ k ∈ Finset.range N, polyStepSize α 1 (1 / 2) k =
        α * ∑ k ∈ Finset.range N, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [polyStepSize_half_eq, div_eq_mul_inv]
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sum_inv_sqrt_succ N) hα

/-- Ratio bound for `τ k = α / √(k + 1)` with `0 < α` and `N ≥ 1`:
`(∑ k < N, (τ k) ^ 2) / (∑ k < N, τ k) ≤ α * (1 + Real.log N) / Real.sqrt N`. -/
theorem inv_sqrt_step_sum_sq_div_sum_le {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N, (α / Real.sqrt ((k : ℝ) + 1)) ^ 2) /
        (∑ k ∈ Finset.range N, α / Real.sqrt ((k : ℝ) + 1)) ≤
      α * (1 + Real.log N) / Real.sqrt N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hnum_le :
      ∑ k ∈ Finset.range N, (α / Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ α ^ 2 * (1 + Real.log N) := by
    have hsq :
        ∑ k ∈ Finset.range N, (α / Real.sqrt ((k : ℝ) + 1)) ^ 2 =
          α ^ 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), div_eq_mul_inv]
    rw [hsq]; exact mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hN) (sq_nonneg α)
  have hden_ge : α * Real.sqrt N ≤ ∑ k ∈ Finset.range N, α / Real.sqrt ((k : ℝ) + 1) := by
    have h := stepClock_polyStepSize_half_ge hα.le N; rw [stepClock_def] at h
    exact h.trans_eq (Finset.sum_congr rfl fun k _ ↦ polyStepSize_half_eq α k)
  have hlog_nn : 0 ≤ 1 + Real.log N := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)]
  calc
    (∑ k ∈ Finset.range N, (α / Real.sqrt ((k : ℝ) + 1)) ^ 2) /
        (∑ k ∈ Finset.range N, α / Real.sqrt ((k : ℝ) + 1))
      ≤ (α ^ 2 * (1 + Real.log N)) / (α * Real.sqrt N) :=
        div_le_div₀ (mul_nonneg (sq_nonneg α) hlog_nn) hnum_le (mul_pos hα hsqrt_pos) hden_ge
    _ = α * (1 + Real.log N) / Real.sqrt N := by field_simp [hα.ne', hsqrt_pos.ne']

/-- Exact sum-of-squares-to-sum ratio for `τ k = α / √N` with `0 < α` and `N ≥ 1`. -/
theorem const_step_sum_sq_div_sum_eq {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    (∑ _ ∈ Finset.range N, (α / Real.sqrt N) ^ 2) /
        (∑ _ ∈ Finset.range N, α / Real.sqrt N) =
      α / Real.sqrt N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  field_simp [hN_pos.ne', hα.ne', hsqrt_pos.ne']

end DiscreteStepSums

/-! ### Smooth stochastic one-step descent on Hilbert spaces -/

section SmoothRegularity

variable {Ω H : Type*} {m : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma memLp_grad_of_hasLipschitzGrad {P : Measure Ω} [IsFiniteMeasure P]
    {L : ℝ} {W : H → ℝ} {gradW : H → H} (hW : TauCeti.HasLipschitzGrad L W gradW)
    {X : Ω → H} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ gradW (X ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradW 0‖ + L * ‖X ω‖) 2 P :=
    (memLp_const ‖gradW 0‖).add (hX.norm.const_mul L)
  refine hbd.mono' (hW.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := hW.lipschitz (X ω) 0; rw [sub_zero] at hlip
  linarith [norm_le_insert' (gradW (X ω)) (gradW 0)]

private lemma integrable_of_hasLipschitzGrad {P : Measure Ω} [IsFiniteMeasure P]
    {L : ℝ} {W : H → ℝ} {gradW : H → H} (hW : TauCeti.HasLipschitzGrad L W gradW)
    {X : Ω → H} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ W (X ω)) P := by
  have hdom : Integrable (fun ω ↦ |W 0| + ‖gradW 0‖ * ‖X ω‖ + (L / 2) * ‖X ω‖ ^ 2) P :=
    ((integrable_const |W 0|).add ((hX.integrable one_le_two).norm.const_mul ‖gradW 0‖)).add
      ((hX.integrable_norm_pow (by norm_num)).const_mul (L / 2))
  refine hdom.mono' (hW.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hW.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (gradW 0) (X ω)
  have h1 : |W (X ω)| ≤ |W (X ω) - W 0 - ⟪gradW 0, X ω⟫| + |W 0 + ⟪gradW 0, X ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (W (X ω) - W 0 - ⟪gradW 0, X ω⟫) (W 0 + ⟪gradW 0, X ω⟫)
  linarith [abs_add_le (W 0) ⟪gradW 0, X ω⟫]

end SmoothRegularity

section SmoothStochasticStep

variable {Ω H : Type*} {m : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma condExp_const_mul_inner_ae_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m} {k : ℕ} {X e : Ω → H} (a : ℝ)
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 P) (he_L2 : MemLp e 2 P)
    (he_zero : P[e | ℱ k] =ᵐ[P] 0) :
    P[fun ω ↦ a * ⟪X ω, e ω⟫ | ℱ k] =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ ⟪X ω, e ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX_L2 he_L2)
  have hpull : P[fun ω ↦ ⟪X ω, e ω⟫ | ℱ k] =ᵐ[P] fun ω ↦ ⟪X ω, P[e | ℱ k] ω⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_meas hint (he_L2.integrable one_le_two)
  filter_upwards [condExp_smul a (fun ω ↦ ⟪X ω, e ω⟫) (ℱ k), hpull, he_zero] with ω hs hp hz
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hs hz ⊢
  change P[a • fun ω ↦ ⟪X ω, e ω⟫ | ℱ k] ω = 0
  rw [hs, hp, hz, inner_zero_right, mul_zero]

/-- **Smooth stochastic one-step conditional descent:** for `TauCeti.HasLipschitzGrad L W gradW`,
adapted `z k, d k ∈ L^2(P; H)`, noise `e k ∈ L^2(P; H)` with `P[e k | ℱ k] =ᵐ[P] 0`, update
`z (k + 1) =ᵐ[P] z k + τ k • (d k + e k)`, and conditional second-moment bounds `C_d ^ 2` and
`σ ^ 2`, we have `P[W (z (k + 1)) | ℱ k] ≤ᵐ[P] W (z k) + τ k * ⟪gradW (z k), d k⟫ +
(L / 2) * (τ k) ^ 2 * (C_d ^ 2 + σ ^ 2)`. -/
theorem condExp_smooth_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ : ℝ} {W : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {τ : ℕ → ℝ} {k : ℕ}
    (hz_meas : StronglyMeasurable[ℱ k] (z k)) (hd_meas : StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : MemLp (z k) 2 P) (hd_L2 : MemLp (d k) 2 P) (he_L2 : MemLp (e k) 2 P)
    (he_zero : P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : z (k + 1) =ᵐ[P] fun ω ↦ z k ω + τ k • (d k ω + e k ω))
    (hd_bd : P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    P[fun ω ↦ W (z (k + 1) ω) | ℱ k] ≤ᵐ[P]
      fun ω ↦ W (z k ω) + τ k * ⟪gradW (z k ω), d k ω⟫ +
        (L / 2) * (τ k) ^ 2 * (C_d ^ 2 + σ ^ 2) := by
  have hz1_L2 : MemLp (z (k + 1)) 2 P :=
    (hz_L2.add ((hd_L2.add he_L2).const_smul (τ k))).ae_eq hstep.symm
  have hWz1_int := integrable_of_hasLipschitzGrad hW hz1_L2
  have hWz_int := integrable_of_hasLipschitzGrad hW hz_L2
  have hgrad_meas := hW.continuous_grad.comp_stronglyMeasurable hz_meas
  have hgrad_L2 := memLp_grad_of_hasLipschitzGrad hW hz_L2
  have hgd_int : Integrable (fun ω ↦ ⟪gradW (z k ω), d k ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hd_L2)
  have hge_int : Integrable (fun ω ↦ ⟪gradW (z k ω), e k ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 he_L2)
  have hde_int : Integrable (fun ω ↦ ⟪d k ω, e k ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hd_L2 he_L2)
  have hd_sq_int : Integrable (fun ω ↦ ‖d k ω‖ ^ 2) P := hd_L2.integrable_norm_pow (by norm_num)
  have he_sq_int : Integrable (fun ω ↦ ‖e k ω‖ ^ 2) P := he_L2.integrable_norm_pow (by norm_num)
  let c₂ : ℝ := (L / 2) * (τ k) ^ 2
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg (div_nonneg hW.nonneg zero_le_two) (sq_nonneg _)
  let q : Ω → ℝ := ((fun ω ↦ ‖d k ω‖ ^ 2) + fun ω ↦ 2 * ⟪d k ω, e k ω⟫) + fun ω ↦ ‖e k ω‖ ^ 2
  have hq_int : Integrable q P := (hd_sq_int.add (hde_int.const_mul 2)).add he_sq_int
  let rhs : Ω → ℝ :=
    (((fun ω ↦ W (z k ω)) + fun ω ↦ τ k * ⟪gradW (z k ω), d k ω⟫) +
      fun ω ↦ τ k * ⟪gradW (z k ω), e k ω⟫) + c₂ • q
  have hrhs_int : Integrable rhs P :=
    ((hWz_int.add (hgd_int.const_mul (τ k))).add (hge_int.const_mul (τ k))).add (hq_int.smul c₂)
  have hae_le : (fun ω ↦ W (z (k + 1) ω)) ≤ᵐ[P] rhs := by
    filter_upwards [hstep] with ω hω
    have hdesc := hW.apply_le_add_inner_add_div_norm_sq (z k ω) (z k ω + τ k • (d k ω + e k ω))
    rw [add_sub_cancel_left, ← hω] at hdesc
    have hlin : ⟪gradW (z k ω), τ k • (d k ω + e k ω)⟫ =
        τ k * ⟪gradW (z k ω), d k ω⟫ + τ k * ⟪gradW (z k ω), e k ω⟫ := by
      rw [real_inner_smul_right, inner_add_right, mul_add]
    have hquad : ‖τ k • (d k ω + e k ω)‖ ^ 2 =
        (τ k) ^ 2 * ((‖d k ω‖ ^ 2 + 2 * ⟪d k ω, e k ω⟫) + ‖e k ω‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real]
    rw [hlin, hquad] at hdesc
    simp only [rhs, q, c₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hcond_W : P[fun ω ↦ W (z k ω) | ℱ k] = fun ω ↦ W (z k ω) :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hW.continuous.comp_stronglyMeasurable hz_meas) hWz_int
  have hcond_gd : P[fun ω ↦ τ k * ⟪gradW (z k ω), d k ω⟫ | ℱ k] =
      fun ω ↦ τ k * ⟪gradW (z k ω), d k ω⟫ :=
    condExp_of_stronglyMeasurable (ℱ.le k)
      ((hgrad_meas.inner hd_meas).const_mul (τ k)) (hgd_int.const_mul (τ k))
  filter_upwards [condExp_mono hWz1_int hrhs_int hae_le (m := ℱ k),
    condExp_add ((hWz_int.add (hgd_int.const_mul (τ k))).add (hge_int.const_mul (τ k)))
      (hq_int.smul c₂) (ℱ k),
    condExp_add (hWz_int.add (hgd_int.const_mul (τ k))) (hge_int.const_mul (τ k)) (ℱ k),
    condExp_add hWz_int (hgd_int.const_mul (τ k)) (ℱ k),
    condExp_smul c₂ q (ℱ k),
    condExp_add (hd_sq_int.add (hde_int.const_mul 2)) he_sq_int (ℱ k),
    condExp_add hd_sq_int (hde_int.const_mul 2) (ℱ k),
    condExp_const_mul_inner_ae_eq_zero (τ k) hgrad_meas hgrad_L2 he_L2 he_zero,
    condExp_const_mul_inner_ae_eq_zero (2 : ℝ) hd_meas hd_L2 he_L2 he_zero,
    hd_bd, he_bd] with ω hm h1 h2 h3 h4 h5 h6 hge hde hdω heω
  simp only [rhs, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm h1 h2 h3 h4 h5 h6
  simp only [Pi.zero_apply] at hge hde
  rw [h1, h2, h3, h4, h5, h6, hcond_W, hcond_gd, hge, hde] at hm
  dsimp only [c₂] at hc₂_nn hm; nlinarith

/-- **Smooth stochastic one-step expected descent:** expectation form of
`ProbabilityTheory.condExp_smooth_step_le`. -/
theorem integral_smooth_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ : ℝ} {W : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {τ : ℕ → ℝ} {k : ℕ}
    (hz_meas : StronglyMeasurable[ℱ k] (z k)) (hd_meas : StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : MemLp (z k) 2 P) (hd_L2 : MemLp (d k) 2 P) (he_L2 : MemLp (e k) 2 P)
    (he_zero : P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : z (k + 1) =ᵐ[P] fun ω ↦ z k ω + τ k • (d k ω + e k ω))
    (hd_bd : P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    ∫ ω, W (z (k + 1) ω) ∂P ≤
      ∫ ω, W (z k ω) ∂P + τ k * ∫ ω, ⟪gradW (z k ω), d k ω⟫ ∂P +
        (L / 2) * (τ k) ^ 2 * (C_d ^ 2 + σ ^ 2) := by
  have hcond :=
    condExp_smooth_step_le hW hz_meas hd_meas hz_L2 hd_L2 he_L2 he_zero hstep hd_bd he_bd
  have hWz_int := integrable_of_hasLipschitzGrad hW hz_L2
  have hgd_int : Integrable (fun ω ↦ ⟪gradW (z k ω), d k ω⟫) P :=
    memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 (memLp_grad_of_hasLipschitzGrad hW hz_L2) hd_L2)
  have hint := integral_mono_ae integrable_condExp
    ((hWz_int.add (hgd_int.const_mul (τ k))).add (integrable_const _)) hcond
  rw [integral_condExp (ℱ.le k)] at hint
  simp only [Pi.add_apply] at hint
  refine hint.trans_eq ?_
  rw [integral_add (f := fun ω ↦ W (z k ω) + τ k * ⟪gradW (z k ω), d k ω⟫)
      (g := fun _ ↦ (L / 2) * (τ k) ^ 2 * (C_d ^ 2 + σ ^ 2))
      (hWz_int.add (hgd_int.const_mul (τ k))) (integrable_const _),
    integral_add (f := fun ω ↦ W (z k ω)) (g := fun ω ↦ τ k * ⟪gradW (z k ω), d k ω⟫)
      hWz_int (hgd_int.const_mul (τ k)),
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **Conditional smooth Lyapunov one-step descent:** specialization of
`ProbabilityTheory.condExp_smooth_step_le` when `0 ≤ τ k` and
`⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ` almost everywhere. -/
theorem condExp_smooth_lyapunov_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ c ρ : ℝ} {W V : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {τ : ℕ → ℝ} {k : ℕ}
    (hτ : 0 ≤ τ k)
    (hz_meas : StronglyMeasurable[ℱ k] (z k)) (hd_meas : StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : MemLp (z k) 2 P) (hd_L2 : MemLp (d k) 2 P) (he_L2 : MemLp (e k) 2 P)
    (he_zero : P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : z (k + 1) =ᵐ[P] fun ω ↦ z k ω + τ k • (d k ω + e k ω))
    (hd_bd : P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hdesc : ∀ᵐ ω ∂P, ⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ) :
    P[fun ω ↦ W (z (k + 1) ω) | ℱ k] ≤ᵐ[P]
      fun ω ↦ W (z k ω) - c * τ k * V (z k ω) +
        (L / 2) * (τ k) ^ 2 * (C_d ^ 2 + σ ^ 2) + τ k * ρ := by
  filter_upwards [condExp_smooth_step_le hW hz_meas hd_meas hz_L2 hd_L2 he_L2 he_zero hstep hd_bd
    he_bd, hdesc] with ω hω hdω
  linarith [mul_le_mul_of_nonneg_left hdω hτ]

/-- **Expected smooth Lyapunov one-step descent:** specialization of
`ProbabilityTheory.integral_smooth_step_le` when `0 ≤ τ k`, `V (z k)` is integrable, and
`⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ` almost everywhere. -/
theorem integral_smooth_lyapunov_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ c ρ : ℝ} {W V : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {τ : ℕ → ℝ} {k : ℕ}
    (hτ : 0 ≤ τ k)
    (hz_meas : StronglyMeasurable[ℱ k] (z k)) (hd_meas : StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : MemLp (z k) 2 P) (hd_L2 : MemLp (d k) 2 P) (he_L2 : MemLp (e k) 2 P)
    (he_zero : P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : z (k + 1) =ᵐ[P] fun ω ↦ z k ω + τ k • (d k ω + e k ω))
    (hd_bd : P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hV_int : Integrable (fun ω ↦ V (z k ω)) P)
    (hdesc : ∀ᵐ ω ∂P, ⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ) :
    ∫ ω, W (z (k + 1) ω) ∂P ≤
      ∫ ω, W (z k ω) ∂P - c * τ k * ∫ ω, V (z k ω) ∂P +
        (L / 2) * (τ k) ^ 2 * (C_d ^ 2 + σ ^ 2) + τ k * ρ := by
  have hint :=
    integral_smooth_step_le hW hz_meas hd_meas hz_L2 hd_L2 he_L2 he_zero hstep hd_bd he_bd
  have hgd_int : Integrable (fun ω ↦ ⟪gradW (z k ω), d k ω⟫) P :=
    memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 (memLp_grad_of_hasLipschitzGrad hW hz_L2) hd_L2)
  have hdesc_int : ∫ ω, ⟪gradW (z k ω), d k ω⟫ ∂P ≤ -c * ∫ ω, V (z k ω) ∂P + ρ := by
    have h1 := integral_mono_ae hgd_int ((hV_int.const_mul (-c)).add (integrable_const ρ)) hdesc
    simp only [Pi.add_apply] at h1
    refine h1.trans_eq ?_
    rw [integral_add (f := fun ω ↦ -c * V (z k ω)) (g := fun _ ↦ ρ)
        (hV_int.const_mul (-c)) (integrable_const ρ),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith [mul_le_mul_of_nonneg_left hdesc_int hτ]

end SmoothStochasticStep

/-! ### Finite-horizon weighted telescoping and randomized stopping measures -/

section WeightedTelescoping

/-- **Finite-horizon weighted telescoping:** if `c > 0`, `W_min ≤ W N`, and
`W (k + 1) ≤ W k - c * τ k * V k + B * (τ k) ^ 2 + τ k * ρ` for all `k < N`, then
`∑ k < N, τ k * V k ≤ c⁻¹ * (W 0 - W_min + B * ∑ k < N, (τ k) ^ 2) + c⁻¹ * ρ * ∑ k < N, τ k`. -/
theorem weighted_sum_le_of_one_step_descent {W V τ : ℕ → ℝ} {c W_min B ρ : ℝ} {N : ℕ}
    (hc : 0 < c) (hW_min : W_min ≤ W N)
    (hstep : ∀ k < N, W (k + 1) ≤ W k - c * τ k * V k + B * (τ k) ^ 2 + τ k * ρ) :
    ∑ k ∈ Finset.range N, τ k * V k ≤
      c⁻¹ * (W 0 - W_min + B * ∑ k ∈ Finset.range N, (τ k) ^ 2) +
        c⁻¹ * ρ * ∑ k ∈ Finset.range N, τ k := by
  have hsum :
      ∑ k ∈ Finset.range N, c * (τ k * V k) ≤
        ∑ k ∈ Finset.range N, ((W k - W (k + 1)) + B * (τ k) ^ 2 + ρ * τ k) :=
    Finset.sum_le_sum fun k hk ↦ by linarith [hstep k (Finset.mem_range.mp hk)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' W N, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)
  rw [inv_mul_cancel_left₀ hc.ne'] at hmul
  have hinv_nn : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  exact hmul.trans (by nlinarith)

end WeightedTelescoping

section StoppingMeasures

/-- Step-proportional probability measure on `Fin N` assigning mass
`τ k / ∑ j ∈ Finset.range N, τ j` to each index `k : Fin N`. -/
noncomputable def stepWeightedMeasure (τ : ℕ → ℝ) (N : ℕ)
    (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j) : Measure (Fin N) :=
  (PMF.ofFintype (fun k : Fin N ↦ ENNReal.ofReal (τ k / ∑ j ∈ Finset.range N, τ j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun k : Fin N ↦ τ k / ∑ j ∈ Finset.range N, τ j)
      (fun k _ ↦ div_nonneg (hτ k k.isLt) hsum.le),
      ← Finset.sum_div, Fin.sum_univ_eq_sum_range, div_self hsum.ne',
      ENNReal.ofReal_one])).toMeasure

/-- Definitional expansion of `ProbabilityTheory.stepWeightedMeasure`. -/
theorem stepWeightedMeasure_def (τ : ℕ → ℝ) (N : ℕ)
    (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j) :
    stepWeightedMeasure τ N hτ hsum =
      (PMF.ofFintype (fun k : Fin N ↦ ENNReal.ofReal (τ k / ∑ j ∈ Finset.range N, τ j)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
          (f := fun k : Fin N ↦ τ k / ∑ j ∈ Finset.range N, τ j)
          (fun k _ ↦ div_nonneg (hτ k k.isLt) hsum.le),
          ← Finset.sum_div, Fin.sum_univ_eq_sum_range, div_self hsum.ne',
          ENNReal.ofReal_one])).toMeasure := rfl

/-- `ProbabilityTheory.stepWeightedMeasure` is a probability measure on `Fin N`. -/
instance instIsProbabilityMeasureStepWeightedMeasure (τ : ℕ → ℝ) (N : ℕ)
    (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j) :
    IsProbabilityMeasure (stepWeightedMeasure τ N hτ hsum) := by
  rw [stepWeightedMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure _

/-- Singleton mass of `ProbabilityTheory.stepWeightedMeasure`. -/
@[simp, grind =]
theorem stepWeightedMeasure_apply_singleton (τ : ℕ → ℝ) (N : ℕ)
    (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j) (k : Fin N) :
    stepWeightedMeasure τ N hτ hsum {k} =
      ENNReal.ofReal (τ k / ∑ j ∈ Finset.range N, τ j) := by
  rw [stepWeightedMeasure_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    PMF.ofFintype_apply]

/-- Real singleton mass of `ProbabilityTheory.stepWeightedMeasure`. -/
@[simp, grind =]
theorem stepWeightedMeasure_real_singleton (τ : ℕ → ℝ) (N : ℕ)
    (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j) (k : Fin N) :
    (stepWeightedMeasure τ N hτ hsum).real {k} = τ k / ∑ j ∈ Finset.range N, τ j := by
  rw [measureReal_def, stepWeightedMeasure_apply_singleton,
    ENNReal.toReal_ofReal (div_nonneg (hτ k k.isLt) hsum.le)]

/-- Integral of any real-valued function on `Fin N` with respect to `stepWeightedMeasure`. -/
theorem integral_stepWeightedMeasure (τ : ℕ → ℝ) (N : ℕ)
    (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j) (f : Fin N → ℝ) :
    ∫ k, f k ∂(stepWeightedMeasure τ N hτ hsum) =
      (∑ k : Fin N, τ k * f k) / ∑ j ∈ Finset.range N, τ j := by
  rw [stepWeightedMeasure_def, PMF.integral_eq_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [PMF.ofFintype_apply, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg (hτ k k.isLt) hsum.le), div_mul_eq_mul_div]

/-- Uniform probability measure on `Fin N` for `N ≥ 1`, assigning mass `N⁻¹` to each `k : Fin N`. -/
noncomputable def uniformFinMeasure (N : ℕ) (hN : 1 ≤ N) : Measure (Fin N) :=
  (PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top N))).toMeasure

/-- Definitional expansion of `ProbabilityTheory.uniformFinMeasure`. -/
theorem uniformFinMeasure_def (N : ℕ) (hN : 1 ≤ N) :
    uniformFinMeasure N hN =
      (PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top N))).toMeasure := rfl

/-- `ProbabilityTheory.uniformFinMeasure` is a probability measure on `Fin N`. -/
instance instIsProbabilityMeasureUniformFinMeasure (N : ℕ) (hN : 1 ≤ N) :
    IsProbabilityMeasure (uniformFinMeasure N hN) := by
  rw [uniformFinMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure _

/-- Singleton mass of `ProbabilityTheory.uniformFinMeasure`. -/
@[simp, grind =]
theorem uniformFinMeasure_apply_singleton (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    uniformFinMeasure N hN {k} = (N : ℝ≥0∞)⁻¹ := by
  rw [uniformFinMeasure_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    PMF.ofFintype_apply]

/-- Real singleton mass of `ProbabilityTheory.uniformFinMeasure`. -/
@[simp, grind =]
theorem uniformFinMeasure_real_singleton (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    (uniformFinMeasure N hN).real {k} = (N : ℝ)⁻¹ := by
  rw [measureReal_def, uniformFinMeasure_apply_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Any positive constant step-size schedule induces `ProbabilityTheory.uniformFinMeasure`. -/
theorem uniformFinMeasure_eq_stepWeightedMeasure {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    uniformFinMeasure N hN =
      stepWeightedMeasure (fun _ ↦ c) N (fun _ _ ↦ hc.le)
        (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_pos (Nat.cast_pos.mpr (by omega)) hc) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [uniformFinMeasure_apply_singleton, stepWeightedMeasure_apply_singleton,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    div_mul_eq_div_div_swap, div_self hc.ne', one_div, ENNReal.ofReal_inv_of_pos hN_pos,
    ENNReal.ofReal_natCast]

/-- Integral of any real-valued function on `Fin N` with respect to `uniformFinMeasure`. -/
theorem integral_uniformFinMeasure (N : ℕ) (hN : 1 ≤ N) (f : Fin N → ℝ) :
    ∫ k, f k ∂(uniformFinMeasure N hN) = (N : ℝ)⁻¹ * ∑ k : Fin N, f k := by
  rw [uniformFinMeasure_def, PMF.integral_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [PMF.ofFintype_apply, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end StoppingMeasures

/-! ### Product-measure and independent randomized-stopping expectation identities -/

section StoppingExpectations

variable {Ω : Type*} {m : MeasurableSpace Ω}

private lemma integrable_prod_fin {P : Measure Ω} {N : ℕ}
    {μ : Measure (Fin N)} [IsFiniteMeasure μ] {V : ℕ → Ω → ℝ}
    (hV : ∀ k < N, Integrable (V k) P) :
    Integrable (fun p : Ω × Fin N ↦ V p.2 p.1) (P.prod μ) := by
  have hsum_eq : (fun p : Ω × Fin N ↦ V p.2 p.1) =
      fun p ↦ ∑ k : Fin N, (Set.univ ×ˢ ({k} : Set (Fin N))).indicator (fun q ↦ V k q.1) p := by
    ext ⟨ω, j⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum_eq]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    ((hV k k.isLt).comp_fst μ).indicator (MeasurableSet.univ.prod (measurableSet_singleton k))

/-- **Product-measure step-weighted expectation identity:** integrating `(ω, k) ↦ V k ω` against
`P.prod (stepWeightedMeasure τ N hτ hsum)` equals the step-weighted average
`(∑ k < N, τ k * ∫ ω, V k ω ∂P) / (∑ k < N, τ k)`. -/
theorem integral_prod_stepWeightedMeasure {P : Measure Ω} [IsFiniteMeasure P]
    {τ : ℕ → ℝ} {N : ℕ} (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j)
    {V : ℕ → Ω → ℝ} (hV : ∀ k < N, Integrable (V k) P) :
    ∫ p, V p.2 p.1 ∂(P.prod (stepWeightedMeasure τ N hτ hsum)) =
      (∑ k ∈ Finset.range N, τ k * ∫ ω, V k ω ∂P) / ∑ k ∈ Finset.range N, τ k := by
  rw [integral_prod_symm _ (integrable_prod_fin hV), integral_stepWeightedMeasure,
    Fin.sum_univ_eq_sum_range (fun k ↦ τ k * ∫ ω, V k ω ∂P)]

/-- **Product-measure uniform expectation identity:** integrating `(ω, k) ↦ V k ω` against
`P.prod (uniformFinMeasure N hN)` equals `N⁻¹ * ∑ k < N, ∫ ω, V k ω ∂P`. -/
theorem integral_prod_uniformFinMeasure {P : Measure Ω} [IsFiniteMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {V : ℕ → Ω → ℝ} (hV : ∀ k < N, Integrable (V k) P) :
    ∫ p, V p.2 p.1 ∂(P.prod (uniformFinMeasure N hN)) =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ ω, V k ω ∂P := by
  rw [integral_prod_symm _ (integrable_prod_fin hV), integral_uniformFinMeasure,
    Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ω, V k ω ∂P)]

/-- **Independent randomized-stopping expectation identity:** if `R : Ω → Fin N` is measurable
with `P {ω | R ω = k} = ENNReal.ofReal (p k)` (`0 ≤ p k`) and `R` is independent of `V k` for
every `k : Fin N` with `V k` integrable, then
`∫ ω, V (R ω) ω ∂P = ∑ k ∈ Finset.range N, p k * ∫ ω, V k ω ∂P`. -/
theorem integral_stopping_eq_weighted_avg {P : Measure Ω} [IsFiniteMeasure P]
    {N : ℕ} {R : Ω → Fin N} {p : ℕ → ℝ} {V : ℕ → Ω → ℝ}
    (hR : Measurable R) (hp_nn : ∀ k < N, 0 ≤ p k)
    (hR_law : ∀ k : Fin N, P {ω | R ω = k} = ENNReal.ofReal (p k))
    (hV_int : ∀ k < N, Integrable (V k) P) (hind : ∀ k : Fin N, IndepFun R (V k) P) :
    ∫ ω, V (R ω) ω ∂P = ∑ k ∈ Finset.range N, p k * ∫ ω, V k ω ∂P := by
  let ind : Fin N → Ω → ℝ := fun k ω ↦ ({k} : Set (Fin N)).indicator (fun _ ↦ (1 : ℝ)) (R ω)
  have hind_meas : ∀ k : Fin N, Measurable (ind k) := fun k ↦
    (measurable_const.indicator (measurableSet_singleton k)).comp hR
  have hind_int : ∀ k : Fin N, Integrable (ind k) P := fun k ↦
    (integrable_const (1 : ℝ)).mono' (hind_meas k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by dsimp only [ind]; by_cases h : R ω = k <;> simp [h])
  have hind_indep : ∀ k : Fin N, IndepFun (ind k) (V k) P := fun k ↦
    (hind k).comp (measurable_const.indicator (measurableSet_singleton k)) measurable_id
  have hsplit : (fun ω ↦ V (R ω) ω) = fun ω ↦ ∑ k : Fin N, ind k ω * V k ω := by
    ext ω; rw [Finset.sum_eq_single (R ω)]
    · simp [ind]
    · intro k _ hk; simp [ind, hk.symm]
    · intro h; exact absurd (Finset.mem_univ (R ω)) h
  rw [hsplit, integral_finsetSum Finset.univ (f := fun k ω ↦ ind k ω * V k ω)
      (fun k _ ↦ (hind_indep k).integrable_mul (hind_int k) (hV_int k k.isLt)),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ p k * ∫ ω, V k ω ∂P)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hind_indep k).integral_fun_mul_eq_mul_integral (hind_meas k).aestronglyMeasurable
    (hV_int k k.isLt).aestronglyMeasurable]
  congr 1
  have hpre : ind k = (R ⁻¹' {k}).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h : R ω = k <;> simp [ind, h]
  rw [hpre, integral_indicator_one (hR (measurableSet_singleton k)), measureReal_def]
  exact (congrArg ENNReal.toReal (hR_law k)).trans (ENNReal.toReal_ofReal (hp_nn k k.isLt))

end StoppingExpectations

/-! ### Ghadimi–Lan randomized-stopping complexity rates -/

section RateAlgebra

private lemma rate_of_weighted_sum_bound {Δ B S_τ S_sq c ρ : ℝ}
    (hc : 0 < c) (hS_pos : 0 < S_τ)
    (htel : S_τ * Δ ≤ c⁻¹ * (B + S_sq) + c⁻¹ * ρ * S_τ) :
    Δ ≤ (B + S_sq) / (c * S_τ) + ρ / c := by
  have hdiv := div_le_div_of_nonneg_right htel hS_pos.le
  rw [mul_div_cancel_left₀ _ hS_pos.ne'] at hdiv
  exact hdiv.trans_eq (by field_simp [hc.ne', hS_pos.ne'])

private lemma inv_sqrt_rate_algebra {Ω H : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L C_d σ c ρ W_min α : ℝ} {W : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z₀ : Ω → H} (hz₀ : MemLp z₀ 2 P)
    (hW_min : ∀ x, W_min ≤ W x) {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α) (hc : 0 < c) :
    ((∫ ω, W (z₀ ω) ∂P - W_min) + (L / 2) * (C_d ^ 2 + σ ^ 2) *
          ∑ k ∈ Finset.range N, (α / Real.sqrt ((k : ℝ) + 1)) ^ 2) /
        (c * ∑ k ∈ Finset.range N, α / Real.sqrt ((k : ℝ) + 1)) + ρ / c ≤
      ((∫ ω, W (z₀ ω) ∂P - W_min) +
          (L / 2) * (C_d ^ 2 + σ ^ 2) * α ^ 2 * (1 + Real.log N)) /
        (c * α * Real.sqrt N) + ρ / c := by
  let τ : ℕ → ℝ := fun k ↦ α / Real.sqrt ((k : ℝ) + 1)
  let Δ : ℝ := ∫ ω, W (z₀ ω) ∂P - W_min
  let B : ℝ := (L / 2) * (C_d ^ 2 + σ ^ 2)
  have hΔ : 0 ≤ Δ := by
    have hle := integral_mono (integrable_const W_min) (integrable_of_hasLipschitzGrad hW hz₀)
      fun ω ↦ hW_min (z₀ ω)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact sub_nonneg.mpr hle
  have hB : 0 ≤ B :=
    mul_nonneg (div_nonneg hW.nonneg zero_le_two) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsum_ge : α * Real.sqrt N ≤ ∑ k ∈ Finset.range N, τ k := by
    have h := stepClock_polyStepSize_half_ge hα.le N; rw [stepClock_def] at h
    exact h.trans_eq (Finset.sum_congr rfl fun k _ ↦ polyStepSize_half_eq α k)
  have hsum_pos : 0 < ∑ k ∈ Finset.range N, τ k := (mul_pos hα hsqrt_pos).trans_le hsum_ge
  have hterm1 : Δ / (c * ∑ k ∈ Finset.range N, τ k) ≤ Δ / (c * α * Real.sqrt N) := by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_left hΔ (mul_pos hc (mul_pos hα hsqrt_pos))
      (mul_le_mul_of_nonneg_left hsum_ge hc.le)
  have hterm2 :
      (B * ∑ k ∈ Finset.range N, (τ k) ^ 2) / (c * ∑ k ∈ Finset.range N, τ k) ≤
        (B * α ^ 2 * (1 + Real.log N)) / (c * α * Real.sqrt N) := by
    have h1 : (B * ∑ k ∈ Finset.range N, (τ k) ^ 2) / (c * ∑ k ∈ Finset.range N, τ k) =
        c⁻¹ * B * ((∑ k ∈ Finset.range N, (τ k) ^ 2) / ∑ k ∈ Finset.range N, τ k) := by
      field_simp [hc.ne', hsum_pos.ne']
    have h2 : (B * α ^ 2 * (1 + Real.log N)) / (c * α * Real.sqrt N) =
        c⁻¹ * B * (α * (1 + Real.log N) / Real.sqrt N) := by
      field_simp [hc.ne', hα.ne', hsqrt_pos.ne']
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (inv_sqrt_step_sum_sq_div_sum_le hα hN)
      (mul_nonneg (inv_nonneg.mpr hc.le) hB)
  have hadd1 := add_div Δ (B * ∑ k ∈ Finset.range N, (τ k) ^ 2) (c * ∑ k ∈ Finset.range N, τ k)
  have hadd2 := add_div Δ (B * α ^ 2 * (1 + Real.log N)) (c * α * Real.sqrt N)
  dsimp only [τ, Δ, B] at hterm1 hterm2 hadd1 hadd2
  linarith

private lemma const_step_sum_eq (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ _ ∈ Finset.range N, (α / Real.sqrt N) = α * Real.sqrt N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hdiv : (N : ℝ) / Real.sqrt N = Real.sqrt N :=
    (div_eq_iff hsqrt_pos.ne').mpr (Real.mul_self_sqrt hN_pos.le).symm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc', mul_comm (N : ℝ),
    mul_div_assoc, hdiv]

private lemma const_step_rate_algebra {Δ B c ρ α : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    (Δ + B * ∑ _ ∈ Finset.range N, (α / Real.sqrt N) ^ 2) /
        (c * ∑ _ ∈ Finset.range N, α / Real.sqrt N) + ρ / c =
      (Δ + B * α ^ 2) / (c * α * Real.sqrt N) + ρ / c := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hnum : ∑ _ ∈ Finset.range N, (α / Real.sqrt N) ^ 2 = α ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, Real.sq_sqrt hN_pos.le,
      mul_div_cancel₀ _ hN_pos.ne']
  rw [hnum, const_step_sum_eq α hN, mul_assoc]

end RateAlgebra

section GhadimiLanRates

variable {Ω H : Type*} {m : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma randomizedStopping_rate_of_smooth_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ c ρ W_min : ℝ} {W V : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {τ : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hc : 0 < c) (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j)
    (hW_min : ∀ x, W_min ≤ W x)
    (hz_meas : ∀ k < N, StronglyMeasurable[ℱ k] (z k))
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : ∀ k < N, MemLp (z k) 2 P) (hd_L2 : ∀ k < N, MemLp (d k) 2 P)
    (he_L2 : ∀ k < N, MemLp (e k) 2 P) (he_zero : ∀ k < N, P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : ∀ k < N, z (k + 1) =ᵐ[P] fun ω ↦ z k ω + τ k • (d k ω + e k ω))
    (hd_bd : ∀ k < N, P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : ∀ k < N, P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hV_int : ∀ k < N, Integrable (fun ω ↦ V (z k ω)) P)
    (hdesc : ∀ k < N, ∀ᵐ ω ∂P, ⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ) :
    (∑ k ∈ Finset.range N, τ k * ∫ ω, V (z k ω) ∂P) / (∑ k ∈ Finset.range N, τ k) ≤
      ((∫ ω, W (z 0 ω) ∂P - W_min) +
          (L / 2) * (C_d ^ 2 + σ ^ 2) * ∑ k ∈ Finset.range N, (τ k) ^ 2) /
        (c * ∑ k ∈ Finset.range N, τ k) + ρ / c := by
  have hzN_L2 : MemLp (z N) 2 P := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    exact ((hz_L2 m' (Nat.lt_succ_self m')).add
      (((hd_L2 m' (Nat.lt_succ_self m')).add (he_L2 m' (Nat.lt_succ_self m'))).const_smul
        (τ m'))).ae_eq (hstep m' (Nat.lt_succ_self m')).symm
  have hWN_ge : W_min ≤ ∫ ω, W (z N ω) ∂P := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const W_min) (integrable_of_hasLipschitzGrad hW hzN_L2)
        fun ω ↦ hW_min (z N ω)
  have htel := weighted_sum_le_of_one_step_descent
    (W := fun k ↦ ∫ ω, W (z k ω) ∂P) (V := fun k ↦ ∫ ω, V (z k ω) ∂P)
    (τ := τ) (c := c) (W_min := W_min) (B := (L / 2) * (C_d ^ 2 + σ ^ 2)) (ρ := ρ) (N := N)
    hc hWN_ge fun k hk ↦ by
      linarith [integral_smooth_lyapunov_step_le hW (hτ k hk) (hz_meas k hk) (hd_meas k hk)
        (hz_L2 k hk) (hd_L2 k hk) (he_L2 k hk) (he_zero k hk) (hstep k hk)
        (hd_bd k hk) (he_bd k hk) (hV_int k hk) (hdesc k hk)]
  have hmul_eq :
      (∑ k ∈ Finset.range N, τ k) *
          ((∑ k ∈ Finset.range N, τ k * ∫ ω, V (z k ω) ∂P) / ∑ k ∈ Finset.range N, τ k) =
        ∑ k ∈ Finset.range N, τ k * ∫ ω, V (z k ω) ∂P :=
    mul_div_cancel₀ _ hsum.ne'
  exact rate_of_weighted_sum_bound hc hsum (hmul_eq.symm ▸ htel)

/-- General finite-horizon randomized-stopping rate bound for smooth stochastic descent under any
nonnegative step-size schedule `τ : ℕ → ℝ` with `0 < ∑ j < N, τ j`. -/
theorem randomizedStopping_rate_of_descent {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ c ρ W_min : ℝ} {W V : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {τ : ℕ → ℝ} {N : ℕ}
    (hc : 0 < c) (hτ : ∀ k < N, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range N, τ j)
    (hW_min : ∀ x, W_min ≤ W x)
    (hz_meas : ∀ k < N, StronglyMeasurable[ℱ k] (z k))
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : ∀ k < N, MemLp (z k) 2 P) (hd_L2 : ∀ k < N, MemLp (d k) 2 P)
    (he_L2 : ∀ k < N, MemLp (e k) 2 P) (he_zero : ∀ k < N, P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : ∀ k < N, z (k + 1) =ᵐ[P] fun ω ↦ z k ω + τ k • (d k ω + e k ω))
    (hd_bd : ∀ k < N, P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : ∀ k < N, P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hV_int : ∀ k < N, Integrable (fun ω ↦ V (z k ω)) P)
    (hdesc : ∀ k < N, ∀ᵐ ω ∂P, ⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ)
    {R : Ω → Fin N} (hR : Measurable R)
    (hR_law : ∀ k : Fin N, P {ω | R ω = k} = ENNReal.ofReal (τ k / ∑ j ∈ Finset.range N, τ j))
    (hind : ∀ k : Fin N, IndepFun R (fun ω ↦ V (z k ω)) P) :
    ∫ ω, V (z (R ω) ω) ∂P ≤
      ((∫ ω, W (z 0 ω) ∂P - W_min) +
          (L / 2) * (C_d ^ 2 + σ ^ 2) * ∑ k ∈ Finset.range N, (τ k) ^ 2) /
        (c * ∑ k ∈ Finset.range N, τ k) + ρ / c := by
  have hN : 1 ≤ N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; simp at hsum
  have hstop := integral_stopping_eq_weighted_avg (V := fun k ω ↦ V (z k ω))
    (p := fun k ↦ τ k / ∑ j ∈ Finset.range N, τ j)
    hR (fun k hk ↦ div_nonneg (hτ k hk) hsum.le) hR_law hV_int hind
  have hsum_eq :
      ∑ k ∈ Finset.range N, (τ k / ∑ j ∈ Finset.range N, τ j) * ∫ ω, V (z k ω) ∂P =
        (∑ k ∈ Finset.range N, τ k * ∫ ω, V (z k ω) ∂P) / ∑ j ∈ Finset.range N, τ j := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ div_mul_eq_mul_div _ _ _
  rw [hstop, hsum_eq]
  exact randomizedStopping_rate_of_smooth_sum hW hN hc hτ hsum hW_min hz_meas hd_meas hz_L2
    hd_L2 he_L2 he_zero hstep hd_bd he_bd hV_int hdesc

/-- **Ghadimi–Lan constant-step randomized-stopping rate (`O(1 / √N) + ρ / c`):** for
`τ k = α / √N` (`0 < α`, `N ≥ 1`) and an independent uniform stopping index `R : Ω → Fin N`. -/
theorem randomizedStopping_rate_const_step {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ c ρ W_min α : ℝ} {W V : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {N : ℕ}
    (hN : 1 ≤ N) (hα : 0 < α) (hc : 0 < c) (hW_min : ∀ x, W_min ≤ W x)
    (hz_meas : ∀ k < N, StronglyMeasurable[ℱ k] (z k))
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : ∀ k < N, MemLp (z k) 2 P) (hd_L2 : ∀ k < N, MemLp (d k) 2 P)
    (he_L2 : ∀ k < N, MemLp (e k) 2 P) (he_zero : ∀ k < N, P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : ∀ k < N, z (k + 1) =ᵐ[P] fun ω ↦ z k ω + (α / Real.sqrt N) • (d k ω + e k ω))
    (hd_bd : ∀ k < N, P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : ∀ k < N, P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hV_int : ∀ k < N, Integrable (fun ω ↦ V (z k ω)) P)
    (hdesc : ∀ k < N, ∀ᵐ ω ∂P, ⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ)
    {R : Ω → Fin N} (hR : Measurable R)
    (hR_unif : ∀ k : Fin N, P {ω | R ω = k} = (N : ℝ≥0∞)⁻¹)
    (hind : ∀ k : Fin N, IndepFun R (fun ω ↦ V (z k ω)) P) :
    ∫ ω, V (z (R ω) ω) ∂P ≤
      ((∫ ω, W (z 0 ω) ∂P - W_min) + (L / 2) * (C_d ^ 2 + σ ^ 2) * α ^ 2) /
        (c * α * Real.sqrt N) + ρ / c := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsum_τ : ∑ _ ∈ Finset.range N, (α / Real.sqrt N) = α * Real.sqrt N :=
    const_step_sum_eq α hN
  have hR_law : ∀ k : Fin N, P {ω | R ω = k} =
      ENNReal.ofReal ((α / Real.sqrt N) / ∑ _ ∈ Finset.range N, (α / Real.sqrt N)) := fun k ↦ by
    rw [hR_unif k, hsum_τ,
      show (α / Real.sqrt N) / (α * Real.sqrt N) = (N : ℝ)⁻¹ from by
        calc (α / Real.sqrt N) / (α * Real.sqrt N)
            = (α / α) * (Real.sqrt N * Real.sqrt N)⁻¹ := by ring
          _ = (N : ℝ)⁻¹ := by rw [div_self hα.ne', one_mul, Real.mul_self_sqrt hN_pos.le],
      ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
  exact (randomizedStopping_rate_of_descent hW (τ := fun _ ↦ α / Real.sqrt N) hc
    (fun _ _ ↦ div_nonneg hα.le hsqrt_pos.le) (by rw [hsum_τ]; exact mul_pos hα hsqrt_pos)
    hW_min hz_meas hd_meas hz_L2 hd_L2 he_L2 he_zero hstep hd_bd he_bd hV_int hdesc hR
    hR_law hind).trans_eq (const_step_rate_algebra hN)

/-- **Ghadimi–Lan inverse-square-root randomized-stopping rate (`O(ln N / √N) + ρ / c`):** for
`τ k = α / √(k + 1)` (`0 < α`, `N ≥ 1`) and an independent step-proportional stopping index
`R : Ω → Fin N`. -/
theorem randomizedStopping_rate_inv_sqrt_step {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ c ρ W_min α : ℝ} {W V : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {N : ℕ}
    (hN : 1 ≤ N) (hα : 0 < α) (hc : 0 < c) (hW_min : ∀ x, W_min ≤ W x)
    (hz_meas : ∀ k < N, StronglyMeasurable[ℱ k] (z k))
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : ∀ k < N, MemLp (z k) 2 P) (hd_L2 : ∀ k < N, MemLp (d k) 2 P)
    (he_L2 : ∀ k < N, MemLp (e k) 2 P) (he_zero : ∀ k < N, P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : ∀ k < N,
      z (k + 1) =ᵐ[P] fun ω ↦ z k ω + (α / Real.sqrt ((k : ℝ) + 1)) • (d k ω + e k ω))
    (hd_bd : ∀ k < N, P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : ∀ k < N, P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hV_int : ∀ k < N, Integrable (fun ω ↦ V (z k ω)) P)
    (hdesc : ∀ k < N, ∀ᵐ ω ∂P, ⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ)
    {R : Ω → Fin N} (hR : Measurable R)
    (hR_law : ∀ k : Fin N, P {ω | R ω = k} =
      ENNReal.ofReal ((α / Real.sqrt ((k : ℝ) + 1)) /
        ∑ j ∈ Finset.range N, (α / Real.sqrt ((j : ℝ) + 1))))
    (hind : ∀ k : Fin N, IndepFun R (fun ω ↦ V (z k ω)) P) :
    ∫ ω, V (z (R ω) ω) ∂P ≤
      ((∫ ω, W (z 0 ω) ∂P - W_min) +
          (L / 2) * (C_d ^ 2 + σ ^ 2) * α ^ 2 * (1 + Real.log N)) /
        (c * α * Real.sqrt N) + ρ / c := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsum_pos : 0 < ∑ j ∈ Finset.range N, α / Real.sqrt ((j : ℝ) + 1) := by
    have h := stepClock_polyStepSize_half_ge hα.le N; rw [stepClock_def] at h
    exact (mul_pos hα hsqrt_pos).trans_le
      (h.trans_eq (Finset.sum_congr rfl fun k _ ↦ polyStepSize_half_eq α k))
  exact (randomizedStopping_rate_of_descent hW (τ := fun k ↦ α / Real.sqrt ((k : ℝ) + 1)) hc
    (fun k _ ↦ div_nonneg hα.le (Real.sqrt_nonneg _)) hsum_pos hW_min hz_meas hd_meas hz_L2
    hd_L2 he_L2 he_zero hstep hd_bd he_bd hV_int hdesc hR hR_law hind).trans
    (inv_sqrt_rate_algebra hW (hz_L2 0 (by omega)) hW_min hN hα hc)

/-- Product-measure realization of `ProbabilityTheory.randomizedStopping_rate_const_step` on
`P.prod (uniformFinMeasure N hN)` with zero external stopping-variable hypotheses. -/
theorem randomizedStopping_rate_const_step_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ c ρ W_min α : ℝ} {W V : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {N : ℕ}
    (hN : 1 ≤ N) (hα : 0 < α) (hc : 0 < c) (hW_min : ∀ x, W_min ≤ W x)
    (hz_meas : ∀ k < N, StronglyMeasurable[ℱ k] (z k))
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : ∀ k < N, MemLp (z k) 2 P) (hd_L2 : ∀ k < N, MemLp (d k) 2 P)
    (he_L2 : ∀ k < N, MemLp (e k) 2 P) (he_zero : ∀ k < N, P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : ∀ k < N, z (k + 1) =ᵐ[P] fun ω ↦ z k ω + (α / Real.sqrt N) • (d k ω + e k ω))
    (hd_bd : ∀ k < N, P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : ∀ k < N, P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hV_int : ∀ k < N, Integrable (fun ω ↦ V (z k ω)) P)
    (hdesc : ∀ k < N, ∀ᵐ ω ∂P, ⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ) :
    ∫ p, V (z p.2 p.1) ∂(P.prod (uniformFinMeasure N hN)) ≤
      ((∫ ω, W (z 0 ω) ∂P - W_min) + (L / 2) * (C_d ^ 2 + σ ^ 2) * α ^ 2) /
        (c * α * Real.sqrt N) + ρ / c := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsum_pos : 0 < ∑ _ ∈ Finset.range N, (α / Real.sqrt N) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; positivity
  have hprod :
      ∫ p, V (z p.2 p.1) ∂(P.prod (uniformFinMeasure N hN)) =
        (∑ k ∈ Finset.range N, (α / Real.sqrt N) * ∫ ω, V (z k ω) ∂P) /
          ∑ _ ∈ Finset.range N, (α / Real.sqrt N) := by
    rw [integral_prod_uniformFinMeasure hN (V := fun k ω ↦ V (z k ω)) hV_int,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hα.ne', hsqrt_pos.ne', hN_pos.ne']
  rw [hprod]
  exact (randomizedStopping_rate_of_smooth_sum hW hN hc
    (fun _ _ ↦ div_nonneg hα.le hsqrt_pos.le) hsum_pos hW_min hz_meas hd_meas hz_L2 hd_L2
    he_L2 he_zero hstep hd_bd he_bd hV_int hdesc).trans_eq (const_step_rate_algebra hN)

/-- Product-measure realization of `ProbabilityTheory.randomizedStopping_rate_inv_sqrt_step` on
`P.prod (stepWeightedMeasure ...)` with zero external stopping-variable hypotheses. -/
theorem randomizedStopping_rate_inv_sqrt_step_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L C_d σ c ρ W_min α : ℝ} {W V : H → ℝ} {gradW : H → H}
    (hW : TauCeti.HasLipschitzGrad L W gradW) {z d e : ℕ → Ω → H} {N : ℕ}
    (hN : 1 ≤ N) (hα : 0 < α) (hc : 0 < c) (hW_min : ∀ x, W_min ≤ W x)
    (hz_meas : ∀ k < N, StronglyMeasurable[ℱ k] (z k))
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hz_L2 : ∀ k < N, MemLp (z k) 2 P) (hd_L2 : ∀ k < N, MemLp (d k) 2 P)
    (he_L2 : ∀ k < N, MemLp (e k) 2 P) (he_zero : ∀ k < N, P[e k | ℱ k] =ᵐ[P] 0)
    (hstep : ∀ k < N,
      z (k + 1) =ᵐ[P] fun ω ↦ z k ω + (α / Real.sqrt ((k : ℝ) + 1)) • (d k ω + e k ω))
    (hd_bd : ∀ k < N, P[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ C_d ^ 2)
    (he_bd : ∀ k < N, P[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hV_int : ∀ k < N, Integrable (fun ω ↦ V (z k ω)) P)
    (hdesc : ∀ k < N, ∀ᵐ ω ∂P, ⟪gradW (z k ω), d k ω⟫ ≤ -c * V (z k ω) + ρ)
    (hτ_nn : ∀ k < N, 0 ≤ α / Real.sqrt ((k : ℝ) + 1))
    (hsum_pos : 0 < ∑ j ∈ Finset.range N, α / Real.sqrt ((j : ℝ) + 1)) :
    ∫ p, V (z p.2 p.1) ∂(P.prod (stepWeightedMeasure
        (fun k ↦ α / Real.sqrt ((k : ℝ) + 1)) N hτ_nn hsum_pos)) ≤
      ((∫ ω, W (z 0 ω) ∂P - W_min) +
          (L / 2) * (C_d ^ 2 + σ ^ 2) * α ^ 2 * (1 + Real.log N)) /
        (c * α * Real.sqrt N) + ρ / c := by
  rw [integral_prod_stepWeightedMeasure hτ_nn hsum_pos (V := fun k ω ↦ V (z k ω)) hV_int]
  exact (randomizedStopping_rate_of_smooth_sum hW hN hc hτ_nn hsum_pos hW_min hz_meas hd_meas
    hz_L2 hd_L2 he_L2 he_zero hstep hd_bd he_bd hV_int hdesc).trans
    (inv_sqrt_rate_algebra hW (hz_L2 0 (by omega)) hW_min hN hα hc)

end GhadimiLanRates

/-! ### Nontrivial positive and sharpness witnesses -/

section Witnesses

private noncomputable def rsFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def rsFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_rsFairCoinMeasure :
    IsProbabilityMeasure rsFairCoinMeasure where
  measure_univ := by simp [rsFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_rsFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂rsFairCoinMeasure = (f true + f false) / 2 := by
  have hinv : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure hinv
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure hinv
  rw [rsFairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma condExp_bot_rsFairCoin (f : Bool → ℝ) :
    rsFairCoinMeasure[f | rsFairCoinFiltration 0] = fun _ ↦ (f true + f false) / 2 := by
  have hprob := isProbabilityMeasure_rsFairCoinMeasure
  change rsFairCoinMeasure[f | ⊥] = _
  rw [condExp_bot' (f := f)]
  ext _
  simp only [integral_rsFairCoinMeasure, measureReal_def, hprob.measure_univ,
    ENNReal.toReal_one, inv_one, one_smul]

/-- **Positive non-vacuity witness:** on the fair-coin space `Bool` and `H = ℝ` with
`W x = x ^ 2 / 2`, there exist adapted iterates, nonzero drift, and nontrivial zero-mean noise
satisfying every hypothesis of `condExp_smooth_step_le` with `∫ ‖e 0‖^2 = 1` and strictly
decreasing expected potential. -/
theorem exists_nontrivial_smooth_stochastic_descent_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (z d e : ℕ → Bool → ℝ) (τ : ℕ → ℝ),
      TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) id ∧
      StronglyMeasurable[ℱ 0] (z 0) ∧ StronglyMeasurable[ℱ 0] (d 0) ∧
      MemLp (z 0) 2 P ∧ MemLp (d 0) 2 P ∧ MemLp (e 0) 2 P ∧
      P[e 0 | ℱ 0] =ᵐ[P] 0 ∧
      (z 1 =ᵐ[P] fun b ↦ z 0 b + τ 0 • (d 0 b + e 0 b)) ∧
      (P[fun b ↦ ‖d 0 b‖ ^ 2 | ℱ 0] ≤ᵐ[P] fun _ ↦ (2 : ℝ) ^ 2) ∧
      (P[fun b ↦ ‖e 0 b‖ ^ 2 | ℱ 0] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2) ∧
      ∫ b, ‖e 0 b‖ ^ 2 ∂P = 1 ∧
      ∫ b, (z 1 b) ^ 2 / 2 ∂P < ∫ b, (z 0 b) ^ 2 / 2 ∂P := by
  have hprob := isProbabilityMeasure_rsFairCoinMeasure
  let z : ℕ → Bool → ℝ := fun k b ↦
    match k with | 0 => 2 | _ + 1 => 2 + (1 / 2 : ℝ) * (-2 + if b then 1 else -1)
  let d : ℕ → Bool → ℝ := fun _ _ ↦ -2
  let e : ℕ → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  let τ : ℕ → ℝ := fun _ ↦ 1 / 2
  refine ⟨rsFairCoinMeasure, hprob, rsFairCoinFiltration, z, d, e, τ,
    by simpa only [Real.norm_eq_abs, sq_abs] using
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)),
    stronglyMeasurable_const, stronglyMeasurable_const, memLp_const (2 : ℝ),
    memLp_const (-2 : ℝ), MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num [e]),
    by rw [condExp_bot_rsFairCoin]; exact Eventually.of_forall fun _ ↦ by norm_num [e],
    Eventually.of_forall fun b ↦ by simp [z, d, e, τ],
    by rw [condExp_bot_rsFairCoin]; exact Eventually.of_forall fun _ ↦ by norm_num [d],
    by rw [condExp_bot_rsFairCoin]; exact Eventually.of_forall fun _ ↦ by norm_num [e],
    by simp only [e, Real.norm_eq_abs, sq_abs, integral_rsFairCoinMeasure]; norm_num,
    by simp only [z, integral_rsFairCoinMeasure]; norm_num⟩

/-- **Non-degeneracy witness for stopping measures:** on `Fin 2`, `stepWeightedMeasure` with
non-uniform weights `(1, 3)` is strictly distinct from `uniformFinMeasure 2`. -/
theorem exists_stepWeightedMeasure_ne_uniformFinMeasure :
    ∃ (τ : ℕ → ℝ) (hτ : ∀ k < 2, 0 ≤ τ k) (hsum : 0 < ∑ j ∈ Finset.range 2, τ j),
      stepWeightedMeasure τ 2 hτ hsum ≠ uniformFinMeasure 2 (by omega) := by
  let τ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 3
  have hτ : ∀ k < 2, 0 ≤ τ k := fun k _ ↦ by dsimp only [τ]; split_ifs <;> norm_num
  have hsum : 0 < ∑ j ∈ Finset.range 2, τ j := by simp [τ, Finset.sum_range_succ]; norm_num
  refine ⟨τ, hτ, hsum, fun heq ↦ ?_⟩
  have h0 := congrArg (fun μ : Measure (Fin 2) ↦ μ.real {(0 : Fin 2)}) heq
  rw [stepWeightedMeasure_real_singleton, uniformFinMeasure_real_singleton] at h0
  simp [τ, Finset.sum_range_succ] at h0; norm_num at h0

/-- **Sharpness witness for harmonic sum bound:** the `+ 1` offset in
`ProbabilityTheory.sum_inv_succ_le_one_add_log` cannot be omitted (equality holds at `N = 1`). -/
theorem not_forall_sum_inv_succ_le_log :
    ¬ (∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ ≤ Real.log N) := fun h ↦ by
  have h1 := h 1 le_rfl; norm_num at h1

/-- **Sharpness witness for zero-mean noise in smooth descent:** dropping `P[e 0 | ℱ 0] =ᵐ[P] 0`
invalidates `ProbabilityTheory.condExp_smooth_step_le`. -/
theorem exists_biased_noise_violating_smooth_step_le :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (z d e : ℕ → Bool → ℝ) (τ : ℕ → ℝ),
      TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) id ∧
      (z 1 =ᵐ[P] fun b ↦ z 0 b + τ 0 • (d 0 b + e 0 b)) ∧
      (P[fun b ↦ ‖d 0 b‖ ^ 2 | ℱ 0] ≤ᵐ[P] fun _ ↦ (0 : ℝ) ^ 2) ∧
      (P[fun b ↦ ‖e 0 b‖ ^ 2 | ℱ 0] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2) ∧
      ¬ (P[fun b ↦ (z 1 b) ^ 2 / 2 | ℱ 0] ≤ᵐ[P]
          fun b ↦ (z 0 b) ^ 2 / 2 + τ 0 * ⟪id (z 0 b), d 0 b⟫ +
            (1 / 2 : ℝ) * (τ 0) ^ 2 * ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2)) := by
  have hprob := isProbabilityMeasure_rsFairCoinMeasure
  let z : ℕ → Bool → ℝ := fun k _ ↦ match k with | 0 => 1 | _ + 1 => 2
  let d : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let e : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let τ : ℕ → ℝ := fun _ ↦ 1
  refine ⟨rsFairCoinMeasure, hprob, rsFairCoinFiltration, z, d, e, τ,
    by simpa only [Real.norm_eq_abs, sq_abs] using
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)),
    Eventually.of_forall fun _ ↦ by norm_num [z, d, e, τ],
    by rw [condExp_bot_rsFairCoin]; exact Eventually.of_forall fun _ ↦ by norm_num [d],
    by rw [condExp_bot_rsFairCoin]; exact Eventually.of_forall fun _ ↦ by norm_num [e],
    fun hle ↦ ?_⟩
  rw [condExp_bot_rsFairCoin] at hle
  obtain ⟨b, hb⟩ := hle.exists
  simp only [z, d, τ, id_eq, mul_zero, inner_zero_right] at hb; norm_num at hb

/-- **Sharpness witness for independence in randomized stopping:** dropping `IndepFun R (V k) P`
invalidates `ProbabilityTheory.integral_stopping_eq_weighted_avg` for uniform `R` on `Fin 2`. -/
theorem exists_dependent_stopping_ne_weighted_avg :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (R : Bool → Fin 2) (V : ℕ → Bool → ℝ),
      Measurable R ∧
      (∀ k : Fin 2, P {b | R b = k} = ENNReal.ofReal ((2 : ℝ)⁻¹)) ∧
      (∀ k < 2, Integrable (V k) P) ∧
      ∫ b, V (R b) b ∂P ≠ ∑ k ∈ Finset.range 2, (2 : ℝ)⁻¹ * ∫ b, V k b ∂P := by
  have hprob := isProbabilityMeasure_rsFairCoinMeasure
  let R : Bool → Fin 2 := fun b ↦ if b then 1 else 0
  let V : ℕ → Bool → ℝ := fun k b ↦
    match k with | 0 => if b then 0 else 1 | _ + 1 => if b then 1 else 0
  refine ⟨rsFairCoinMeasure, hprob, R, V, Measurable.of_discrete, ?_, fun _ _ ↦ .of_finite, ?_⟩
  · intro k
    fin_cases k
    · change rsFairCoinMeasure {b : Bool | R b = 0} = ENNReal.ofReal (2 : ℝ)⁻¹
      have hset : {b : Bool | R b = 0} = {false} := by ext b; cases b <;> simp [R]
      rw [hset]; simp [rsFairCoinMeasure, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    · change rsFairCoinMeasure {b : Bool | R b = 1} = ENNReal.ofReal (2 : ℝ)⁻¹
      have hset : {b : Bool | R b = 1} = {true} := by ext b; cases b <;> simp [R]
      rw [hset]; simp [rsFairCoinMeasure, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  · have hlhs : ∫ b, V (R b) b ∂rsFairCoinMeasure = 1 := by
      simp only [integral_rsFairCoinMeasure, R, V]; norm_num
    have hrhs : ∑ k ∈ Finset.range 2, (2 : ℝ)⁻¹ * ∫ b, V k b ∂rsFairCoinMeasure = 1 / 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        integral_rsFairCoinMeasure, V]; norm_num
    rw [hlhs, hrhs]; norm_num

end Witnesses

end ProbabilityTheory
