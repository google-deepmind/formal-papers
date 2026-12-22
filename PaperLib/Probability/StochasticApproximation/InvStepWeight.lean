/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.HasLawExists
import TauCeti.Probability.Independence.CondExp

/-!
# Inverse-Step Weighted Stochastic Gradient Descent and Dominated Differentiation

This module formalizes inverse-step-size weighted randomized stopping for stochastic gradient
descent on arbitrary complete real inner product spaces and dominated gradient-expectation
interchange under independence:

1. **Inverse-step weighted probability measure (`invStepWeightedMeasure`)**: normalization of
   weights $p_k \propto \eta_k^{-1}$ on `Fin K` via `ProbabilityTheory.stepWeightedMeasure`,
   together with its singleton mass formulas, probability-measure instance, and integral and
   product-integral identities.
2. **Discrete Abel double-sum and square-root partial-sum bounds**: exact identity
   $\sum_{m=0}^{K-1} \sum_{k=m}^{K-1} (k + 1)^{-1} = K$, lower bound
   $\frac{2}{3} K^{3/2} \le \sum_{k=0}^{K-1} \sqrt{k + 1}$, upper bound
   $\sum_{k=0}^{K-1} (k + 1)^{-1/2} \le 2\sqrt{K}$, and the ratio bound
   $(\sum_{k=0}^{K-1} \eta_k) / (\sum_{k=0}^{K-1} \eta_k^{-1}) \le 3 c^2 / K$ for
   $\eta_k = c / \sqrt{k + 1}$.
3. **Wang–Magnússon–Johansson (2021) Theorem 3.5 (`O(1 / √K)` rate without logarithmic factor)**:
   on any complete real inner product space `H`, for bounded `L`-smooth objectives
   `φ : H → ℝ` (`TauCeti.HasLipschitzGrad L φ gradφ`), adapted iterates `w k`, and unbiased
   stochastic gradients `g k` with bounded conditional second moments, inverse-step weighted
   averaging with $\eta_k = c / \sqrt{k + 1}$ yields $\mathcal{O}(1 / \sqrt{K})$ expected squared
   gradient norm at both `w k` and `w (k + 1)` and for any independent `invStepWeightedMeasure`
   stopping index `R : Ω → Fin K`.
4. **Dominated gradient-expectation interchange**: local uniform Lipschitz domination implies
   integrability of the pointwise gradient and interchange of `HasGradientAt` with Bochner
   integration (`hasGradientAt_integral_of_lipschitz`), together with a conditional-expectation
   unbiasedness bridge under independence (`condExp_hasGradientAt_of_indep`,
   `condExp_hasGradientAt_of_indepFun`).
5. **Positive and sharpness witnesses**: concrete non-vacuity witness on a bounded smooth
   objective with nontrivial gradient variance, plus sharpness counterexamples showing that
   boundedness of `φ` and diminishing step sizes cannot be omitted.

## Main declarations

* `ProbabilityTheory.invStepWeightedMeasure`, `ProbabilityTheory.invStepWeightedMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureInvStepWeightedMeasure`,
  `ProbabilityTheory.invStepWeightedMeasure_apply_singleton`,
  `ProbabilityTheory.invStepWeightedMeasure_real_singleton`,
  `ProbabilityTheory.integral_invStepWeightedMeasure`,
  `ProbabilityTheory.integral_prod_invStepWeightedMeasure`: inverse-step weighted stopping
  measure on `Fin K` and its expectation formulas.
* `ProbabilityTheory.sum_range_sum_Ico_mul_eq`, `ProbabilityTheory.sum_range_sum_Ico_inv_succ`,
  `ProbabilityTheory.two_div_three_mul_rpow_le_sum_sqrt_succ`,
  `ProbabilityTheory.sum_inv_sqrt_succ_le`, `ProbabilityTheory.inv_sqrt_sum_inv_ratio_le`:
  discrete Abel double-sum identities and square-root partial-sum bounds.
* `ProbabilityTheory.condExp_sgd_step_le`, `ProbabilityTheory.integral_sgd_step_le`,
  `ProbabilityTheory.invStepWeighted_sum_integral_norm_grad_sq_le`,
  `ProbabilityTheory.invStepWeighted_succ_sum_integral_norm_grad_sq_le`,
  `ProbabilityTheory.invStepWeighted_randomizedStopping_rate`,
  `ProbabilityTheory.invStepWeighted_succ_sum_integral_norm_grad_sq_isBigO`,
  `ProbabilityTheory.invStepWeighted_randomizedStopping_isBigO`: Wang–Magnússon–Johansson
  `O(1 / √K)` convergence bounds and asymptotic `IsBigO` theorems.
* `ProbabilityTheory.hasGradientAt_integral_of_lipschitz`,
  `ProbabilityTheory.condExp_hasGradientAt_of_indep`,
  `ProbabilityTheory.condExp_hasGradientAt_of_indepFun`: dominated gradient-expectation
  interchange and conditional unbiasedness under independence.
* `ProbabilityTheory.exists_invStepWeighted_sgd_witness`,
  `ProbabilityTheory.exists_unbounded_smooth_invStepWeighted_rate_fails`,
  `ProbabilityTheory.exists_const_step_invStepWeighted_rate_fails`: positive and sharpness
  witnesses.

## References

* Yves Rychener, Daniel Kuhn, Tobias Sutter, *End-to-End Learning for Stochastic Optimization: A
  Bayesian Perspective*, arXiv:2306.04174 (2023) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Finset MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Inverse-step weighted stopping measure on `Fin K` -/

section InvStepWeightedMeasure

/-- Inverse-step weighted probability measure on `Fin K` (`1 ≤ K`) assigning mass proportional to
`(η k)⁻¹` for `∀ k < K, 0 < η k`. -/
@[expose] noncomputable def invStepWeightedMeasure (η : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hη : ∀ k < K, 0 < η k) : Measure (Fin K) :=
  stepWeightedMeasure (fun k ↦ (η k)⁻¹) K
    (fun k hk ↦ (inv_pos.mpr (hη k hk)).le)
    (Finset.sum_pos (fun j hj ↦ inv_pos.mpr (hη j (Finset.mem_range.mp hj)))
      ⟨0, Finset.mem_range.mpr (by omega)⟩)

/-- Definitional expansion of `ProbabilityTheory.invStepWeightedMeasure`. -/
theorem invStepWeightedMeasure_def (η : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hη : ∀ k < K, 0 < η k) :
    invStepWeightedMeasure η K hK hη =
      stepWeightedMeasure (fun k ↦ (η k)⁻¹) K
        (fun k hk ↦ (inv_pos.mpr (hη k hk)).le)
        (Finset.sum_pos (fun j hj ↦ inv_pos.mpr (hη j (Finset.mem_range.mp hj)))
          ⟨0, Finset.mem_range.mpr (by omega)⟩) :=
  rfl

/-- `ProbabilityTheory.invStepWeightedMeasure` is a probability measure on `Fin K`. -/
instance instIsProbabilityMeasureInvStepWeightedMeasure (η : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hη : ∀ k < K, 0 < η k) : IsProbabilityMeasure (invStepWeightedMeasure η K hK hη) := by
  rw [invStepWeightedMeasure_def]
  exact instIsProbabilityMeasureStepWeightedMeasure _ _ _ _

/-- Singleton mass of `ProbabilityTheory.invStepWeightedMeasure`. -/
@[simp, grind =]
theorem invStepWeightedMeasure_apply_singleton (η : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hη : ∀ k < K, 0 < η k) (k : Fin K) :
    invStepWeightedMeasure η K hK hη {k} =
      ENNReal.ofReal ((η k)⁻¹ / ∑ j ∈ Finset.range K, (η j)⁻¹) := by
  rw [invStepWeightedMeasure_def, stepWeightedMeasure_apply_singleton]

/-- Real singleton mass of `ProbabilityTheory.invStepWeightedMeasure`. -/
@[simp, grind =]
theorem invStepWeightedMeasure_real_singleton (η : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hη : ∀ k < K, 0 < η k) (k : Fin K) :
    (invStepWeightedMeasure η K hK hη).real {k} =
      (η k)⁻¹ / ∑ j ∈ Finset.range K, (η j)⁻¹ := by
  rw [invStepWeightedMeasure_def, stepWeightedMeasure_real_singleton]

/-- Integral of any real-valued function on `Fin K` with respect to
`ProbabilityTheory.invStepWeightedMeasure`. -/
theorem integral_invStepWeightedMeasure (η : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K)
    (hη : ∀ k < K, 0 < η k) (f : Fin K → ℝ) :
    ∫ k, f k ∂(invStepWeightedMeasure η K hK hη) =
      (∑ k : Fin K, (η k)⁻¹ * f k) / ∑ j ∈ Finset.range K, (η j)⁻¹ := by
  rw [invStepWeightedMeasure_def, integral_stepWeightedMeasure]

/-- Product-measure expectation identity for `ProbabilityTheory.invStepWeightedMeasure`. -/
theorem integral_prod_invStepWeightedMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {η : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hη : ∀ k < K, 0 < η k) {V : ℕ → Ω → ℝ} (hV : ∀ k < K, Integrable (V k) P) :
    ∫ p, V p.2 p.1 ∂(P.prod (invStepWeightedMeasure η K hK hη)) =
      (∑ k ∈ Finset.range K, (η k)⁻¹ * ∫ ω, V k ω ∂P) / ∑ k ∈ Finset.range K, (η k)⁻¹ := by
  rw [invStepWeightedMeasure_def, integral_prod_stepWeightedMeasure _ _ hV]

end InvStepWeightedMeasure

/-! ### Discrete Abel double-sum identities and square-root partial-sum bounds -/

section DiscreteIdentities

/-- Abel double-sum index-swap identity:
`∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, f k = ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * f k`. -/
theorem sum_range_sum_Ico_mul_eq (f : ℕ → ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, f k =
      ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.Ico_succ_singleton,
      Finset.sum_singleton]
    have hsplit :
        ∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m (K + 1), f k =
          (∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, f k) + (K : ℝ) * f K := by
      calc
        ∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m (K + 1), f k
          = ∑ m ∈ Finset.range K, ((∑ k ∈ Finset.Ico m K, f k) + f K) := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              exact Finset.sum_Ico_succ_top (Finset.mem_range.mp hm).le f
        _ = (∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, f k) + (K : ℝ) * f K := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsplit, ih]
    ring

/-- Exact Abel double-sum identity for inverse successor integers:
`∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, ((k : ℝ) + 1)⁻¹ = K`. -/
theorem sum_range_sum_Ico_inv_succ (K : ℕ) :
    ∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, ((k : ℝ) + 1)⁻¹ = K := by
  rw [sum_range_sum_Ico_mul_eq]
  have hcongr :
      ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ = ∑ _ ∈ Finset.range K, (1 : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- Lower bound on the sum of consecutive square roots: for every `K : ℕ`,
`(2 / 3 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ k ∈ Finset.range K, Real.sqrt ((k : ℝ) + 1)`. -/
theorem two_div_three_mul_rpow_le_sum_sqrt_succ (K : ℕ) :
    (2 / 3 : ℝ) * (K : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ k ∈ Finset.range K, Real.sqrt ((k : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add_left ih _)
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hK1_nn : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := Nat.cast_nonneg (K + 1)
    rw [rpow_three_halves_eq_mul_sqrt hK_nn, rpow_three_halves_eq_mul_sqrt hK1_nn]
    push_cast
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · norm_num
    · have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
      have hsq :
          ((2 * (K : ℝ) - 1) * Real.sqrt ((K : ℝ) + 1)) ^ 2 ≤ (2 * (K : ℝ) * Real.sqrt K) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1),
          Real.sq_sqrt hK_nn]
        nlinarith [sq_nonneg (K : ℝ)]
      have hnonneg_r : 0 ≤ 2 * (K : ℝ) * Real.sqrt K := by positivity
      have hmul : (2 * (K : ℝ) - 1) * Real.sqrt ((K : ℝ) + 1) ≤ 2 * (K : ℝ) * Real.sqrt K := by
        nlinarith [abs_le_of_sq_le_sq' hsq hnonneg_r]
      linarith

/-- Upper bound on the inverse-square-root partial sum: for every `K : ℕ`,
`∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt K`. -/
theorem sum_inv_sqrt_succ_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hsqrt_pos : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq :
        (2 * Real.sqrt K * Real.sqrt ((K : ℝ) + 1)) ^ 2 ≤ (2 * (K : ℝ) + 1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK_nn,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1)]
      ring_nf; linarith
    have hmul : 2 * Real.sqrt K * Real.sqrt ((K : ℝ) + 1) ≤ 2 * (K : ℝ) + 1 := by
      nlinarith [abs_le_of_sq_le_sq' hsq (by positivity : (0 : ℝ) ≤ 2 * K + 1)]
    have hdiv : 2 * Real.sqrt K + (Real.sqrt ((K : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt ((K : ℝ) + 1) := by
      rw [← mul_le_mul_iff_left₀ hsqrt_pos, add_mul, inv_mul_cancel₀ hsqrt_pos.ne']
      have hsq_K1 : Real.sqrt ((K : ℝ) + 1) * Real.sqrt ((K : ℝ) + 1) = (K : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      linarith
    push_cast
    exact hdiv

/-- Ratio bound for inverse-step weighting under `η k = c / √(k + 1)` with `0 < c` and `1 ≤ K`:
`(∑ k < K, η k) / (∑ k < K, (η k)⁻¹) ≤ 3 * c ^ 2 / K`. -/
theorem inv_sqrt_sum_inv_ratio_le {c : ℝ} (hc : 0 < c) {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.range K, c / Real.sqrt ((k : ℝ) + 1)) /
        (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      3 * c ^ 2 / K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hnum_le : ∑ k ∈ Finset.range K, c / Real.sqrt ((k : ℝ) + 1) ≤ 2 * c * Real.sqrt K := by
    have hrew : ∑ k ∈ Finset.range K, c / Real.sqrt ((k : ℝ) + 1) =
        c * ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ div_eq_mul_inv c _
    rw [hrew]
    calc
      c * ∑ k ∈ Finset.range K, (Real.sqrt ((k : ℝ) + 1))⁻¹
        ≤ c * (2 * Real.sqrt K) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le K) hc.le
      _ = 2 * c * Real.sqrt K := by ring
  have hden_ge :
      (2 / (3 * c)) * K * Real.sqrt K ≤
        ∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    have hrew : ∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹ =
        c⁻¹ * ∑ k ∈ Finset.range K, Real.sqrt ((k : ℝ) + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [inv_div, div_eq_inv_mul]
    rw [hrew]
    have hlo := two_div_three_mul_rpow_le_sum_sqrt_succ K
    rw [rpow_three_halves_eq_mul_sqrt hK_pos.le] at hlo
    calc
      (2 / (3 * c)) * K * Real.sqrt K
        = c⁻¹ * ((2 / 3 : ℝ) * (K * Real.sqrt K)) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ∑ k ∈ Finset.range K, Real.sqrt ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc.le)
  have hden_pos : 0 < (2 / (3 * c)) * K * Real.sqrt K := by positivity
  calc
    (∑ k ∈ Finset.range K, c / Real.sqrt ((k : ℝ) + 1)) /
        (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹)
      ≤ (2 * c * Real.sqrt K) / ((2 / (3 * c)) * K * Real.sqrt K) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = 3 * c ^ 2 / K := by field_simp [hc.ne', hK_pos.ne', hsqrt_pos.ne']

end DiscreteIdentities

/-! ### Wang–Magnússon–Johansson `O(1 / √K)` convergence rate -/

section WangMagnussonJohansson

private lemma inv_step_sum_pos {η : ℕ → ℝ} {K : ℕ} (hK : 1 ≤ K) (hη : ∀ k < K, 0 < η k) :
    0 < ∑ j ∈ Finset.range K, (η j)⁻¹ :=
  Finset.sum_pos (fun j hj ↦ inv_pos.mpr (hη j (Finset.mem_range.mp hj)))
    ⟨0, Finset.mem_range.mpr (by omega)⟩

variable {Ω H : Type*} {m : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma memLp_grad_of_smooth {P : Measure Ω} [IsFiniteMeasure P]
    {L : ℝ} {φ : H → ℝ} {gradφ : H → H} (hφ : TauCeti.HasLipschitzGrad L φ gradφ)
    {X : Ω → H} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ gradφ (X ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradφ 0‖ + L * ‖X ω‖) 2 P :=
    (memLp_const ‖gradφ 0‖).add (hX.norm.const_mul L)
  refine hbd.mono' (hφ.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := hφ.lipschitz (X ω) 0
  rw [sub_zero] at hlip
  linarith [norm_le_insert' (gradφ (X ω)) (gradφ 0)]

private lemma sgd_condExp_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L G : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ) {w g : ℕ → Ω → H} {k : ℕ}
    (hw_meas : StronglyMeasurable[ℱ k] (w k)) (hw_L2 : MemLp (w k) 2 P)
    (hg_L2 : MemLp (g k) 2 P) (hg_unbiased : P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradφ (w k ω))
    (hg_bd : P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G ^ 2) :
    StronglyMeasurable[ℱ k] (fun ω ↦ -gradφ (w k ω)) ∧
      MemLp (fun ω ↦ -gradφ (w k ω)) 2 P ∧
      MemLp (fun ω ↦ gradφ (w k ω) - g k ω) 2 P ∧
      P[fun ω ↦ gradφ (w k ω) - g k ω | ℱ k] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖-gradφ (w k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P] (fun _ ↦ G ^ 2) ∧
      P[fun ω ↦ ‖gradφ (w k ω) - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] (fun _ ↦ G ^ 2) := by
  have hgrad_meas : StronglyMeasurable[ℱ k] (fun ω ↦ gradφ (w k ω)) :=
    hφ.continuous_grad.comp_stronglyMeasurable hw_meas
  have hgrad_L2 : MemLp (fun ω ↦ gradφ (w k ω)) 2 P := memLp_grad_of_smooth hφ hw_L2
  have he_L2 : MemLp (fun ω ↦ gradφ (w k ω) - g k ω) 2 P := hgrad_L2.sub hg_L2
  have he_zero : P[fun ω ↦ gradφ (w k ω) - g k ω | ℱ k] =ᵐ[P] 0 := by
    have hcond_g : P[fun ω ↦ gradφ (w k ω) | ℱ k] = fun ω ↦ gradφ (w k ω) :=
      condExp_of_stronglyMeasurable (ℱ.le k) hgrad_meas (hgrad_L2.integrable one_le_two)
    filter_upwards [condExp_sub (hgrad_L2.integrable one_le_two)
      (hg_L2.integrable one_le_two) (ℱ k), hg_unbiased] with ω hs hu
    simp only [Pi.sub_apply, Pi.zero_apply] at hs hu ⊢
    change P[(fun ω' ↦ gradφ (w k ω')) - g k | ℱ k] ω = 0
    rw [hs, hcond_g, hu, sub_self]
  have hpyth :
      P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] =ᵐ[P]
        fun ω ↦ ‖gradφ (w k ω)‖ ^ 2 + P[fun ω' ↦ ‖gradφ (w k ω') - g k ω'‖ ^ 2 | ℱ k] ω := by
    have hgrad_sq_int : Integrable (fun ω ↦ ‖gradφ (w k ω)‖ ^ 2) P :=
      hgrad_L2.integrable_norm_pow (by norm_num)
    have he_sq_int : Integrable (fun ω ↦ ‖gradφ (w k ω) - g k ω‖ ^ 2) P :=
      he_L2.integrable_norm_pow (by norm_num)
    have hge_int : Integrable (fun ω ↦ ⟪gradφ (w k ω), gradφ (w k ω) - g k ω⟫) P :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 he_L2)
    have hcond_grad_sq : P[fun ω ↦ ‖gradφ (w k ω)‖ ^ 2 | ℱ k] = fun ω ↦ ‖gradφ (w k ω)‖ ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hgrad_meas.norm.pow 2) hgrad_sq_int
    have hpull :
        P[fun ω ↦ ⟪gradφ (w k ω), gradφ (w k ω) - g k ω⟫ | ℱ k] =ᵐ[P]
          fun ω ↦ ⟪gradφ (w k ω), P[fun ω' ↦ gradφ (w k ω') - g k ω' | ℱ k] ω⟫ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgrad_meas hge_int
        (he_L2.integrable one_le_two)
    have hsplit : (fun ω ↦ ‖g k ω‖ ^ 2) =
        ((fun ω ↦ ‖gradφ (w k ω)‖ ^ 2) -
          fun ω ↦ 2 * ⟪gradφ (w k ω), gradφ (w k ω) - g k ω⟫) +
          fun ω ↦ ‖gradφ (w k ω) - g k ω‖ ^ 2 := by
      ext ω
      simp only [Pi.add_apply, Pi.sub_apply]
      have hsub : g k ω = gradφ (w k ω) - (gradφ (w k ω) - g k ω) := by abel
      conv_lhs => rw [hsub, norm_sub_sq_real]
    rw [hsplit]
    filter_upwards [condExp_add (hgrad_sq_int.sub (hge_int.const_mul 2)) he_sq_int (ℱ k),
      condExp_sub hgrad_sq_int (hge_int.const_mul 2) (ℱ k),
      condExp_smul (2 : ℝ) (fun ω ↦ ⟪gradφ (w k ω), gradφ (w k ω) - g k ω⟫) (ℱ k),
      hpull, he_zero] with ω h1 h2 hs hp hz
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      at h1 h2 hs hp hz
    rw [h1, h2, hcond_grad_sq]
    change (‖gradφ (w k ω)‖ ^ 2 -
        P[(2 : ℝ) • fun ω' ↦ ⟪gradφ (w k ω'), gradφ (w k ω') - g k ω'⟫ | ℱ k] ω) +
        P[fun ω' ↦ ‖gradφ (w k ω') - g k ω'‖ ^ 2 | ℱ k] ω =
      ‖gradφ (w k ω)‖ ^ 2 + P[fun ω' ↦ ‖gradφ (w k ω') - g k ω'‖ ^ 2 | ℱ k] ω
    rw [hs, hp, hz, inner_zero_right, mul_zero, sub_zero]
  have he_nn : 0 ≤ᵐ[P] P[fun ω ↦ ‖gradφ (w k ω) - g k ω‖ ^ 2 | ℱ k] :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  refine ⟨hgrad_meas.neg, hgrad_L2.neg, he_L2, he_zero, ?_, ?_⟩
  · have hcond_neg_sq :
        P[fun ω ↦ ‖-gradφ (w k ω)‖ ^ 2 | ℱ k] = fun ω ↦ ‖gradφ (w k ω)‖ ^ 2 := by
      simp only [norm_neg]
      exact condExp_of_stronglyMeasurable (ℱ.le k) (hgrad_meas.norm.pow 2)
        (hgrad_L2.integrable_norm_pow (by norm_num))
    rw [hcond_neg_sq]
    filter_upwards [hg_bd, hpyth, he_nn] with ω hω hp he
    simp only [Pi.zero_apply] at he
    linarith
  · filter_upwards [hg_bd, hpyth] with ω hω hp
    have hnn : 0 ≤ ‖gradφ (w k ω)‖ ^ 2 := sq_nonneg _
    linarith

/-- **One-step conditional SGD descent:** deduced from `ProbabilityTheory.condExp_smooth_step_le`
by decomposing `-g k = (-gradφ (w k)) + (gradφ (w k) - g k)`. -/
theorem condExp_sgd_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L G η : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ) {w g : ℕ → Ω → H} {k : ℕ}
    (hw_meas : StronglyMeasurable[ℱ k] (w k)) (hw_L2 : MemLp (w k) 2 P)
    (hg_L2 : MemLp (g k) 2 P) (hg_unbiased : P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradφ (w k ω))
    (hstep : w (k + 1) =ᵐ[P] fun ω ↦ w k ω - η • g k ω)
    (hg_bd : P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G ^ 2) :
    P[fun ω ↦ φ (w (k + 1) ω) | ℱ k] ≤ᵐ[P]
      fun ω ↦ φ (w k ω) - η * ‖gradφ (w k ω)‖ ^ 2 + L * η ^ 2 * G ^ 2 := by
  obtain ⟨hd_meas, hd_L2, he_L2, he_zero, hd_bd, he_bd⟩ :=
    sgd_condExp_bounds hφ hw_meas hw_L2 hg_L2 hg_unbiased hg_bd
  have hstep' : w (k + 1) =ᵐ[P]
      fun ω ↦ w k ω + η • (-gradφ (w k ω) + (gradφ (w k ω) - g k ω)) := by
    filter_upwards [hstep] with ω hω
    rw [hω, show -gradφ (w k ω) + (gradφ (w k ω) - g k ω) = -g k ω by abel, smul_neg,
      sub_eq_add_neg]
  have hsmooth := condExp_smooth_step_le hφ (τ := fun _ ↦ η) (d := fun j ω ↦ -gradφ (w j ω))
    (e := fun j ω ↦ gradφ (w j ω) - g j ω) (C_d := G) (σ := G)
    hw_meas hd_meas hw_L2 hd_L2 he_L2 he_zero hstep' hd_bd he_bd
  filter_upwards [hsmooth] with ω hω
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at hω
  linarith

/-- **One-step expected SGD descent:** deduced from `ProbabilityTheory.integral_smooth_step_le`
by decomposing `-g k = (-gradφ (w k)) + (gradφ (w k) - g k)`. -/
theorem integral_sgd_step_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L G η : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ) {w g : ℕ → Ω → H} {k : ℕ}
    (hw_meas : StronglyMeasurable[ℱ k] (w k)) (hw_L2 : MemLp (w k) 2 P)
    (hg_L2 : MemLp (g k) 2 P) (hg_unbiased : P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradφ (w k ω))
    (hstep : w (k + 1) =ᵐ[P] fun ω ↦ w k ω - η • g k ω)
    (hg_bd : P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G ^ 2) :
    ∫ ω, φ (w (k + 1) ω) ∂P ≤
      ∫ ω, φ (w k ω) ∂P - η * ∫ ω, ‖gradφ (w k ω)‖ ^ 2 ∂P + L * η ^ 2 * G ^ 2 := by
  obtain ⟨hd_meas, hd_L2, he_L2, he_zero, hd_bd, he_bd⟩ :=
    sgd_condExp_bounds hφ hw_meas hw_L2 hg_L2 hg_unbiased hg_bd
  have hstep' : w (k + 1) =ᵐ[P]
      fun ω ↦ w k ω + η • (-gradφ (w k ω) + (gradφ (w k ω) - g k ω)) := by
    filter_upwards [hstep] with ω hω
    rw [hω, show -gradφ (w k ω) + (gradφ (w k ω) - g k ω) = -g k ω by abel, smul_neg,
      sub_eq_add_neg]
  have hsmooth := integral_smooth_step_le hφ (τ := fun _ ↦ η) (d := fun j ω ↦ -gradφ (w j ω))
    (e := fun j ω ↦ gradφ (w j ω) - g j ω) (C_d := G) (σ := G)
    hw_meas hd_meas hw_L2 hd_L2 he_L2 he_zero hstep' hd_bd he_bd
  have hint_neg : ∫ ω, ⟪gradφ (w k ω), -gradφ (w k ω)⟫ ∂P = -∫ ω, ‖gradφ (w k ω)‖ ^ 2 ∂P := by
    simp_rw [inner_neg_right, real_inner_self_eq_norm_sq, integral_neg]
  rw [hint_neg] at hsmooth
  linarith

omit [CompleteSpace H] in
private lemma memLp_succ_of_step {P : Measure Ω} {w g : ℕ → Ω → H} {η : ℝ} {k : ℕ}
    (hw : MemLp (w k) 2 P) (hg : MemLp (g k) 2 P)
    (hstep : w (k + 1) =ᵐ[P] fun ω ↦ w k ω - η • g k ω) :
    MemLp (w (k + 1)) 2 P :=
  (hw.sub (hg.const_smul η)).ae_eq hstep.symm

omit [CompleteSpace H] in
private lemma integral_phi_bound_of_memLp {P : Measure Ω} [IsProbabilityMeasure P]
    {L φ_min φ_max : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ) (hφ_bd : ∀ x, φ_min ≤ φ x ∧ φ x ≤ φ_max)
    {X : Ω → H} (hX : MemLp X 2 P) :
    φ_min ≤ ∫ ω, φ (X ω) ∂P ∧ ∫ ω, φ (X ω) ∂P ≤ φ_max := by
  have hint : Integrable (fun ω ↦ φ (X ω)) P := by
    refine memLp_one_iff_integrable.mp ?_
    refine MemLp.of_bound (hφ.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
      (max |φ_min| |φ_max|) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h0 := (hφ_bd (X ω)).1
    have h1 := (hφ_bd (X ω)).2
    constructor
    · linarith [neg_le_abs φ_min, le_max_left |φ_min| |φ_max|]
    · linarith [le_abs_self φ_max, le_max_right |φ_min| |φ_max|]
  constructor
  · have h := integral_mono (integrable_const φ_min) hint fun ω ↦ (hφ_bd (X ω)).1
    simpa only [integral_const, probReal_univ, one_smul] using h
  · have h := integral_mono hint (integrable_const φ_max) fun ω ↦ (hφ_bd (X ω)).2
    simpa only [integral_const, probReal_univ, one_smul] using h

/-- **Wang–Magnússon–Johansson (2021) Theorem 3.5 (iterate `w k`):** for bounded `L`-smooth
`φ : H → ℝ` on a complete real inner product space `H`, inverse-step weighted averaging under
`η k = c / √(k + 1)` eliminates the logarithmic factor and yields an explicit `O(1 / √K)` bound. -/
theorem invStepWeighted_sum_integral_norm_grad_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L φ_min φ_max G c : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ)
    (hφ_bd : ∀ x, φ_min ≤ φ x ∧ φ x ≤ φ_max)
    {w g : ℕ → Ω → H} {K : ℕ} (hK : 1 ≤ K) (hc : 0 < c)
    (hw_meas : ∀ k < K, StronglyMeasurable[ℱ k] (w k))
    (hw_L2 : ∀ k < K, MemLp (w k) 2 P)
    (hg_L2 : ∀ k < K, MemLp (g k) 2 P)
    (hg_unbiased : ∀ k < K, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradφ (w k ω))
    (hstep : ∀ k < K, w (k + 1) =ᵐ[P] fun ω ↦ w k ω - (c / Real.sqrt ((k : ℝ) + 1)) • g k ω)
    (hg_bd : ∀ k < K, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G ^ 2) :
    (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹ *
        ∫ ω, ‖gradφ (w k ω)‖ ^ 2 ∂P) /
      (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      (3 / 2 : ℝ) * ((φ_max - φ_min) / c + c * L * G ^ 2) / Real.sqrt K := by
  let η : ℕ → ℝ := fun k ↦ c / Real.sqrt ((k : ℝ) + 1)
  let V : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradφ (w k ω)‖ ^ 2 ∂P
  let W : ℕ → ℝ := fun k ↦ ∫ ω, φ (w k ω) ∂P
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hwK_L2 : MemLp (w K) 2 P := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    rw [hm']
    exact memLp_succ_of_step (hw_L2 m' (by omega)) (hg_L2 m' (by omega)) (hstep m' (by omega))
  have hW_bd : ∀ k ≤ K, φ_min ≤ W k ∧ W k ≤ φ_max := fun k hk ↦ by
    rcases lt_or_eq_of_le hk with hk_lt | rfl
    · exact integral_phi_bound_of_memLp hφ hφ_bd (hw_L2 k hk_lt)
    · exact integral_phi_bound_of_memLp hφ hφ_bd hwK_L2
  have htail : ∀ m ∈ Finset.range K,
      ∑ k ∈ Finset.Ico m K, η k * V k ≤
        (φ_max - φ_min) + c ^ 2 * L * G ^ 2 * ∑ k ∈ Finset.Ico m K, ((k : ℝ) + 1)⁻¹ := by
    intro m hm
    have hm_lt : m < K := Finset.mem_range.mp hm
    have hstep_sum :
        ∑ k ∈ Finset.Ico m K, η k * V k ≤
          ∑ k ∈ Finset.Ico m K, ((W k - W (k + 1)) + L * (η k) ^ 2 * G ^ 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < K := (Finset.mem_Ico.mp hk).2
      have hd := integral_sgd_step_le hφ (hw_meas k hk_lt) (hw_L2 k hk_lt) (hg_L2 k hk_lt)
        (hg_unbiased k hk_lt) (hstep k hk_lt) (hg_bd k hk_lt)
      dsimp only [W, V, η]
      linarith
    have htel_W : ∑ k ∈ Finset.Ico m K, (W k - W (k + 1)) = W m - W K := by
      rw [Finset.sum_Ico_eq_sub _ hm_lt.le, Finset.sum_range_sub' W K,
        Finset.sum_range_sub' W m]
      ring
    have hsq_sum :
        ∑ k ∈ Finset.Ico m K, L * (η k) ^ 2 * G ^ 2 =
          c ^ 2 * L * G ^ 2 * ∑ k ∈ Finset.Ico m K, ((k : ℝ) + 1)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [η]
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
      ring
    rw [Finset.sum_add_distrib, htel_W, hsq_sum] at hstep_sum
    have hWm := (hW_bd m hm_lt.le).2
    have hWK := (hW_bd K le_rfl).1
    linarith
  have hdouble :
      ∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, η k * V k ≤
        (K : ℝ) * ((φ_max - φ_min) + c ^ 2 * L * G ^ 2) := by
    calc
      ∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, η k * V k
        ≤ ∑ m ∈ Finset.range K,
            ((φ_max - φ_min) + c ^ 2 * L * G ^ 2 * ∑ k ∈ Finset.Ico m K, ((k : ℝ) + 1)⁻¹) :=
          Finset.sum_le_sum htail
      _ = (K : ℝ) * (φ_max - φ_min) +
            c ^ 2 * L * G ^ 2 * ∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, ((k : ℝ) + 1)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ = (K : ℝ) * ((φ_max - φ_min) + c ^ 2 * L * G ^ 2) := by
          rw [sum_range_sum_Ico_inv_succ]; ring
  have hswap :
      ∑ m ∈ Finset.range K, ∑ k ∈ Finset.Ico m K, η k * V k =
        c ^ 2 * ∑ k ∈ Finset.range K, (η k)⁻¹ * V k := by
    rw [sum_range_sum_Ico_mul_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hsqrt_k_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk_pos
    dsimp only [η]
    calc
      ((k : ℝ) + 1) * (c / Real.sqrt ((k : ℝ) + 1) * V k)
        = c * (((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 1)) * V k := by ring
      _ = c * Real.sqrt ((k : ℝ) + 1) * V k := by
          rw [show ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 1) = Real.sqrt ((k : ℝ) + 1) from
            (div_eq_iff hsqrt_k_pos.ne').mpr (Real.mul_self_sqrt hk_pos.le).symm]
      _ = c ^ 2 * ((c / Real.sqrt ((k : ℝ) + 1))⁻¹ * V k) := by
          field_simp [hc.ne', hsqrt_k_pos.ne']
  have hden_ge :
      c⁻¹ * ((2 / 3 : ℝ) * K * Real.sqrt K) ≤ ∑ k ∈ Finset.range K, (η k)⁻¹ := by
    have hrew : ∑ k ∈ Finset.range K, (η k)⁻¹ =
        c⁻¹ * ∑ k ∈ Finset.range K, Real.sqrt ((k : ℝ) + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [η]; rw [inv_div, div_eq_inv_mul]
    rw [hrew]
    have hlo := two_div_three_mul_rpow_le_sum_sqrt_succ K
    rw [rpow_three_halves_eq_mul_sqrt hK_pos.le, ← mul_assoc] at hlo
    exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc.le)
  have hnum_nn : 0 ≤ (K : ℝ) * ((φ_max - φ_min) + c ^ 2 * L * G ^ 2) := by
    have hφ_le : φ_min ≤ φ_max := (hφ_bd 0).1.trans (hφ_bd 0).2
    have hL : 0 ≤ L := hφ.nonneg
    positivity
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hsum_le :
      ∑ k ∈ Finset.range K, (η k)⁻¹ * V k ≤
        ((K : ℝ) * ((φ_max - φ_min) + c ^ 2 * L * G ^ 2)) / c ^ 2 := by
    rw [le_div_iff₀ hc2_pos]
    linarith [hswap ▸ hdouble]
  calc
    (∑ k ∈ Finset.range K, (η k)⁻¹ * V k) / ∑ k ∈ Finset.range K, (η k)⁻¹
      ≤ (((K : ℝ) * ((φ_max - φ_min) + c ^ 2 * L * G ^ 2)) / c ^ 2) /
          (c⁻¹ * ((2 / 3 : ℝ) * K * Real.sqrt K)) :=
        div_le_div₀ (div_nonneg hnum_nn hc2_pos.le) hsum_le (by positivity) hden_ge
    _ = (3 / 2 : ℝ) * ((φ_max - φ_min) / c + c * L * G ^ 2) / Real.sqrt K := by
        field_simp [hc.ne', hK_pos.ne', hsqrtK_pos.ne']

/-- **Wang–Magnússon–Johansson (2021) Theorem 3.5 (shifted iterate `w (k + 1)`):** inverse-step
weighted averaging of `‖gradφ (w (k + 1))‖ ^ 2` satisfies an explicit `O(1 / √K)` bound. -/
theorem invStepWeighted_succ_sum_integral_norm_grad_sq_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L φ_min φ_max G c : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ)
    (hφ_bd : ∀ x, φ_min ≤ φ x ∧ φ x ≤ φ_max)
    {w g : ℕ → Ω → H} {K : ℕ} (hK : 1 ≤ K) (hc : 0 < c)
    (hw_meas : ∀ k < K, StronglyMeasurable[ℱ k] (w k))
    (hw_L2 : ∀ k < K, MemLp (w k) 2 P)
    (hg_L2 : ∀ k < K, MemLp (g k) 2 P)
    (hg_unbiased : ∀ k < K, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradφ (w k ω))
    (hstep : ∀ k < K, w (k + 1) =ᵐ[P] fun ω ↦ w k ω - (c / Real.sqrt ((k : ℝ) + 1)) • g k ω)
    (hg_bd : ∀ k < K, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G ^ 2) :
    (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹ *
        ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P) /
      (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      (3 * ((φ_max - φ_min) / c + c * L * G ^ 2 + 2 * c ^ 2 * L ^ 2 * G ^ 2)) / Real.sqrt K := by
  let η : ℕ → ℝ := fun k ↦ c / Real.sqrt ((k : ℝ) + 1)
  have hstep_int : ∀ k < K,
      ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖gradφ (w k ω)‖ ^ 2 ∂P + 2 * L ^ 2 * (η k) ^ 2 * G ^ 2 := by
    intro k hk
    have hw1_L2 : MemLp (w (k + 1)) 2 P :=
      memLp_succ_of_step (hw_L2 k hk) (hg_L2 k hk) (hstep k hk)
    have hgrad1_int : Integrable (fun ω ↦ ‖gradφ (w (k + 1) ω)‖ ^ 2) P :=
      (memLp_grad_of_smooth hφ hw1_L2).integrable_norm_pow (by norm_num)
    have hgrad0_int : Integrable (fun ω ↦ ‖gradφ (w k ω)‖ ^ 2) P :=
      (memLp_grad_of_smooth hφ (hw_L2 k hk)).integrable_norm_pow (by norm_num)
    have hg_sq_int : Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P :=
      (hg_L2 k hk).integrable_norm_pow (by norm_num)
    have hη_nn : 0 ≤ η k := div_nonneg hc.le (Real.sqrt_nonneg _)
    have hae_le :
        (fun ω ↦ ‖gradφ (w (k + 1) ω)‖ ^ 2) ≤ᵐ[P]
          fun ω ↦ 2 * ‖gradφ (w k ω)‖ ^ 2 + 2 * L ^ 2 * (η k) ^ 2 * ‖g k ω‖ ^ 2 := by
      filter_upwards [hstep k hk] with ω hω
      have hlip : ‖gradφ (w (k + 1) ω) - gradφ (w k ω)‖ ≤ L * ‖w (k + 1) ω - w k ω‖ :=
        hφ.lipschitz _ _
      have hdiff : ‖w (k + 1) ω - w k ω‖ = η k * ‖g k ω‖ := by
        rw [hω, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη_nn]
      have htri : ‖gradφ (w (k + 1) ω)‖ ≤ ‖gradφ (w k ω)‖ + L * η k * ‖g k ω‖ := by
        have h1 := norm_le_insert' (gradφ (w (k + 1) ω)) (gradφ (w k ω))
        rw [hdiff] at hlip
        linarith
      have hsq : ‖gradφ (w (k + 1) ω)‖ ^ 2 ≤ (‖gradφ (w k ω)‖ + L * η k * ‖g k ω‖) ^ 2 := by
        nlinarith [norm_nonneg (gradφ (w (k + 1) ω)), norm_nonneg (gradφ (w k ω)),
          hφ.nonneg, norm_nonneg (g k ω)]
      have h2ab :
          (‖gradφ (w k ω)‖ + L * η k * ‖g k ω‖) ^ 2 ≤
            2 * ‖gradφ (w k ω)‖ ^ 2 + 2 * (L * η k * ‖g k ω‖) ^ 2 := by
        nlinarith [sq_nonneg (‖gradφ (w k ω)‖ - L * η k * ‖g k ω‖)]
      linarith [show (L * η k * ‖g k ω‖) ^ 2 = L ^ 2 * (η k) ^ 2 * ‖g k ω‖ ^ 2 by ring]
    have hg_int_le : ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ G ^ 2 := by
      have hm := integral_mono_ae integrable_condExp (integrable_const (G ^ 2)) (hg_bd k hk)
      rw [integral_condExp (ℱ.le k), integral_const, probReal_univ, one_smul] at hm
      exact hm
    have hint_le := integral_mono_ae hgrad1_int
      ((hgrad0_int.const_mul 2).add (hg_sq_int.const_mul (2 * L ^ 2 * (η k) ^ 2))) hae_le
    dsimp only [Pi.add_apply] at hint_le
    have hadd := integral_add (hgrad0_int.const_mul 2)
      (hg_sq_int.const_mul (2 * L ^ 2 * (η k) ^ 2))
    simp only [integral_const_mul] at hadd
    linarith [mul_le_mul_of_nonneg_left hg_int_le (by positivity : 0 ≤ 2 * L ^ 2 * (η k) ^ 2)]
  have hden_pos : 0 < ∑ k ∈ Finset.range K, (η k)⁻¹ :=
    inv_step_sum_pos hK fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (by positivity))
  have hweighted_le :
      (∑ k ∈ Finset.range K, (η k)⁻¹ * ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P) /
          ∑ k ∈ Finset.range K, (η k)⁻¹ ≤
        2 * ((∑ k ∈ Finset.range K, (η k)⁻¹ * ∫ ω, ‖gradφ (w k ω)‖ ^ 2 ∂P) /
            ∑ k ∈ Finset.range K, (η k)⁻¹) +
          2 * L ^ 2 * G ^ 2 * ((∑ k ∈ Finset.range K, η k) / ∑ k ∈ Finset.range K, (η k)⁻¹) := by
    have hsum :
        ∑ k ∈ Finset.range K, (η k)⁻¹ * ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P ≤
          2 * ∑ k ∈ Finset.range K, (η k)⁻¹ * ∫ ω, ‖gradφ (w k ω)‖ ^ 2 ∂P +
            2 * L ^ 2 * G ^ 2 * ∑ k ∈ Finset.range K, η k := by
      have hterm :
          ∑ k ∈ Finset.range K, (η k)⁻¹ * ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P ≤
            ∑ k ∈ Finset.range K,
              (2 * ((η k)⁻¹ * ∫ ω, ‖gradφ (w k ω)‖ ^ 2 ∂P) + 2 * L ^ 2 * G ^ 2 * η k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < K := Finset.mem_range.mp hk
        have hη_pos : 0 < η k := div_pos hc (Real.sqrt_pos.mpr (by positivity))
        have hmul := mul_le_mul_of_nonneg_left (hstep_int k hk_lt) (inv_pos.mpr hη_pos).le
        have hcancel : (η k)⁻¹ * (2 * L ^ 2 * (η k) ^ 2 * G ^ 2) = 2 * L ^ 2 * G ^ 2 * η k := by
          field_simp [hη_pos.ne']
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hterm
      exact hterm
    have hdiv := div_le_div_of_nonneg_right hsum hden_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    exact hdiv
  have h1 := invStepWeighted_sum_integral_norm_grad_sq_le hφ hφ_bd hK hc hw_meas hw_L2 hg_L2
    hg_unbiased hstep hg_bd
  have h2 := inv_sqrt_sum_inv_ratio_le hc hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hsqrt_le_K : Real.sqrt K ≤ K := by
    have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h1s : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt h1K
    nlinarith [Real.mul_self_sqrt hK_pos.le]
  have hratio_sqrt : (∑ k ∈ Finset.range K, η k) / ∑ k ∈ Finset.range K, (η k)⁻¹ ≤
      3 * c ^ 2 / Real.sqrt K :=
    h2.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hK_pos) hsqrt_le_K)
  have hcoeff_nn : 0 ≤ 2 * L ^ 2 * G ^ 2 := by positivity
  calc
    (∑ k ∈ Finset.range K, (η k)⁻¹ * ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P) /
        ∑ k ∈ Finset.range K, (η k)⁻¹
      ≤ 2 * ((3 / 2 : ℝ) * ((φ_max - φ_min) / c + c * L * G ^ 2) / Real.sqrt K) +
          2 * L ^ 2 * G ^ 2 * (3 * c ^ 2 / Real.sqrt K) := by
        linarith [mul_le_mul_of_nonneg_left hratio_sqrt hcoeff_nn]
    _ = (3 * ((φ_max - φ_min) / c + c * L * G ^ 2 + 2 * c ^ 2 * L ^ 2 * G ^ 2)) /
          Real.sqrt K := by
        ring

/-- **Wang–Magnússon–Johansson (2021) Theorem 3.5 (randomized stopping):** for an independent
stopping index `R : Ω → Fin K` distributed according to `invStepWeightedMeasure`, the expected
squared gradient norm at `w ((R ω : ℕ) + 1)` is bounded by `C₂ / √K`. -/
theorem invStepWeighted_randomizedStopping_rate {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L φ_min φ_max G c : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ)
    (hφ_bd : ∀ x, φ_min ≤ φ x ∧ φ x ≤ φ_max)
    {w g : ℕ → Ω → H} {K : ℕ} (hK : 1 ≤ K) (hc : 0 < c)
    (hw_meas : ∀ k < K, StronglyMeasurable[ℱ k] (w k))
    (hw_L2 : ∀ k < K, MemLp (w k) 2 P)
    (hg_L2 : ∀ k < K, MemLp (g k) 2 P)
    (hg_unbiased : ∀ k < K, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradφ (w k ω))
    (hstep : ∀ k < K, w (k + 1) =ᵐ[P] fun ω ↦ w k ω - (c / Real.sqrt ((k : ℝ) + 1)) • g k ω)
    (hg_bd : ∀ k < K, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G ^ 2)
    {R : Ω → Fin K} (hR : Measurable R)
    (hR_law : P.map R = invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
      (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k)
        zero_lt_one))))
    (hind : ∀ k : Fin K, IndepFun R (fun ω ↦ ‖gradφ (w ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    ∫ ω, ‖gradφ (w ((R ω : ℕ) + 1) ω)‖ ^ 2 ∂P ≤
      (3 * ((φ_max - φ_min) / c + c * L * G ^ 2 + 2 * c ^ 2 * L ^ 2 * G ^ 2)) / Real.sqrt K := by
  let η : ℕ → ℝ := fun k ↦ c / Real.sqrt ((k : ℝ) + 1)
  have hη_pos : ∀ k < K, 0 < η k :=
    fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k)
      zero_lt_one))
  let p : ℕ → ℝ := fun k ↦ (η k)⁻¹ / ∑ j ∈ Finset.range K, (η j)⁻¹
  have hden_pos : 0 < ∑ j ∈ Finset.range K, (η j)⁻¹ := inv_step_sum_pos hK hη_pos
  have hp_nn : ∀ k < K, 0 ≤ p k :=
    fun k hk ↦ div_nonneg (inv_pos.mpr (hη_pos k hk)).le hden_pos.le
  have hR_sing : ∀ k : Fin K, P {ω | R ω = k} = ENNReal.ofReal (p k) := by
    intro k
    have hmap := congrArg (fun μ : Measure (Fin K) ↦ μ {k}) hR_law
    rw [Measure.map_apply hR (measurableSet_singleton k),
      invStepWeightedMeasure_apply_singleton] at hmap
    exact hmap
  have hV_int : ∀ k < K, Integrable (fun ω ↦ ‖gradφ (w (k + 1) ω)‖ ^ 2) P := fun k hk ↦
    (memLp_grad_of_smooth hφ (memLp_succ_of_step (hw_L2 k hk) (hg_L2 k hk)
      (hstep k hk))).integrable_norm_pow (by norm_num)
  have hstop := integral_stopping_eq_weighted_avg
    (V := fun k ω ↦ ‖gradφ (w (k + 1) ω)‖ ^ 2) hR hp_nn hR_sing hV_int hind
  have hsum_eq :
      ∑ k ∈ Finset.range K, p k * ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P =
        (∑ k ∈ Finset.range K, (η k)⁻¹ * ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P) /
          ∑ j ∈ Finset.range K, (η j)⁻¹ := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ div_mul_eq_mul_div _ _ _
  rw [hstop, hsum_eq]
  exact invStepWeighted_succ_sum_integral_norm_grad_sq_le hφ hφ_bd hK hc hw_meas hw_L2 hg_L2
    hg_unbiased hstep hg_bd

/-- Asymptotic `O(1 / √K)` form of `invStepWeighted_succ_sum_integral_norm_grad_sq_le`. -/
theorem invStepWeighted_succ_sum_integral_norm_grad_sq_isBigO {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {L φ_min φ_max G c : ℝ} {φ : H → ℝ}
    {gradφ : H → H} (hφ : TauCeti.HasLipschitzGrad L φ gradφ)
    (hφ_bd : ∀ x, φ_min ≤ φ x ∧ φ x ≤ φ_max)
    {w g : ℕ → Ω → H} (hc : 0 < c)
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    (hw_L2 : ∀ k, MemLp (w k) 2 P)
    (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hg_unbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradφ (w k ω))
    (hstep : ∀ k, w (k + 1) =ᵐ[P] fun ω ↦ w k ω - (c / Real.sqrt ((k : ℝ) + 1)) • g k ω)
    (hg_bd : ∀ k, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G ^ 2) :
    (fun K : ℕ ↦
      (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹ *
          ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P) /
        (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹))
      =O[atTop] fun K : ℕ ↦ (1 : ℝ) / Real.sqrt K := by
  let C₂ : ℝ := 3 * ((φ_max - φ_min) / c + c * L * G ^ 2 + 2 * c ^ 2 * L ^ 2 * G ^ 2)
  refine IsBigO.of_bound C₂ (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
  have hle := invStepWeighted_succ_sum_integral_norm_grad_sq_le hφ hφ_bd hK hc
    (fun k _ ↦ hw_meas k) (fun k _ ↦ hw_L2 k) (fun k _ ↦ hg_L2 k)
    (fun k _ ↦ hg_unbiased k) (fun k _ ↦ hstep k) (fun k _ ↦ hg_bd k)
  have hden_nn : 0 ≤ ∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹ :=
    Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (div_nonneg hc.le (Real.sqrt_nonneg _))
  have hlhs_nn :
      0 ≤ (∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹ *
          ∫ ω, ‖gradφ (w (k + 1) ω)‖ ^ 2 ∂P) /
        ∑ k ∈ Finset.range K, (c / Real.sqrt ((k : ℝ) + 1))⁻¹ :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
      (inv_nonneg.mpr (div_nonneg hc.le (Real.sqrt_nonneg _)))
      (integral_nonneg fun _ ↦ sq_nonneg _)) hden_nn
  have hrhs_nn : 0 ≤ (1 : ℝ) / Real.sqrt K := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  simpa only [C₂, mul_one_div] using hle

/-- Asymptotic `O(1 / √K)` randomized-stopping form of
`ProbabilityTheory.invStepWeighted_randomizedStopping_rate`. -/
theorem invStepWeighted_randomizedStopping_isBigO {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m} {L φ_min φ_max G c : ℝ} {φ : H → ℝ} {gradφ : H → H}
    (hφ : TauCeti.HasLipschitzGrad L φ gradφ)
    (hφ_bd : ∀ x, φ_min ≤ φ x ∧ φ x ≤ φ_max)
    {w g : ℕ → Ω → H} (hc : 0 < c)
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    (hw_L2 : ∀ k, MemLp (w k) 2 P)
    (hg_L2 : ∀ k, MemLp (g k) 2 P)
    (hg_unbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ gradφ (w k ω))
    (hstep : ∀ k, w (k + 1) =ᵐ[P] fun ω ↦ w k ω - (c / Real.sqrt ((k : ℝ) + 1)) • g k ω)
    (hg_bd : ∀ k, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G ^ 2)
    (R : ∀ K : ℕ, 1 ≤ K → Ω → Fin K)
    (hR : ∀ K (hK : 1 ≤ K), Measurable (R K hK))
    (hR_law : ∀ K (hK : 1 ≤ K), P.map (R K hK) =
      invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
        (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k)
          zero_lt_one))))
    (hind : ∀ K (hK : 1 ≤ K) (k : Fin K),
      IndepFun (R K hK) (fun ω ↦ ‖gradφ (w ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    (fun K : ℕ ↦ if hK : 1 ≤ K then ∫ ω, ‖gradφ (w ((R K hK ω : ℕ) + 1) ω)‖ ^ 2 ∂P else 0)
      =O[atTop] fun K : ℕ ↦ (1 : ℝ) / Real.sqrt K := by
  let C₂ : ℝ := 3 * ((φ_max - φ_min) / c + c * L * G ^ 2 + 2 * c ^ 2 * L ^ 2 * G ^ 2)
  refine IsBigO.of_bound C₂ (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
  simp only [hK, ↓reduceDIte]
  have hle := invStepWeighted_randomizedStopping_rate hφ hφ_bd hK hc
    (fun k _ ↦ hw_meas k) (fun k _ ↦ hw_L2 k) (fun k _ ↦ hg_L2 k)
    (fun k _ ↦ hg_unbiased k) (fun k _ ↦ hstep k) (fun k _ ↦ hg_bd k)
    (hR K hK) (hR_law K hK) (hind K hK)
  have hlhs_nn : 0 ≤ ∫ ω, ‖gradφ (w ((R K hK ω : ℕ) + 1) ω)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hrhs_nn : 0 ≤ (1 : ℝ) / Real.sqrt K := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  simpa only [C₂, mul_one_div] using hle

end WangMagnussonJohansson

/-! ### Dominated gradient-expectation interchange and conditional unbiasedness -/

section DominatedGradient

/-- **Dominated gradient-expectation interchange:** on a finite measure space, if `F w₀` is
integrable, `F w` is `AE` strongly measurable near `w₀`, `w ↦ F w ω` has gradient `gradF ω` at
`w₀` almost everywhere, `gradF` is `AE` strongly measurable, and `w ↦ F w ω` is locally uniformly
Lipschitz around `w₀` almost everywhere, then `gradF` is integrable and
`HasGradientAt (fun w ↦ ∫ ω, F w ω ∂P) (∫ ω, gradF ω ∂P) w₀`. -/
theorem hasGradientAt_integral_of_lipschitz {Ω H : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Measure Ω} [IsFiniteMeasure P] {F : H → Ω → ℝ} {gradF : Ω → H} {w₀ : H}
    (hF_int : Integrable (F w₀) P)
    (hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) P)
    (h_grad : ∀ᵐ ω ∂P, HasGradientAt (fun w ↦ F w ω) (gradF ω) w₀)
    (hgrad_meas : AEStronglyMeasurable gradF P)
    (hlip : ∃ M r, 0 < r ∧ ∀ᵐ ω ∂P, ∀ w ∈ Metric.ball w₀ r, |F w ω - F w₀ ω| ≤ M * ‖w - w₀‖) :
    Integrable gradF P ∧ HasGradientAt (fun w ↦ ∫ ω, F w ω ∂P) (∫ ω, gradF ω ∂P) w₀ := by
  obtain ⟨M, r, hr, hlip_ae⟩ := hlip
  obtain ⟨δ, hδ, hmeas_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF_meas
  let ε : ℝ := min r δ
  have hε : 0 < ε := lt_min hr hδ
  have hball_mem : Metric.ball w₀ ε ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hε
  have hmeas_ε : ∀ w ∈ Metric.ball w₀ ε, AEStronglyMeasurable (F w) P := fun w hw ↦
    hmeas_ball w (Metric.ball_subset_ball (min_le_right r δ) hw)
  have hlip_ε : ∀ᵐ ω ∂P, ∀ w ∈ Metric.ball w₀ ε, ‖F w ω - F w₀ ω‖ ≤ M * ‖w - w₀‖ := by
    filter_upwards [hlip_ae] with ω hω w hw
    rw [Real.norm_eq_abs]
    exact hω w (Metric.ball_subset_ball (min_le_left r δ) hw)
  let toDualMap : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let F' : Ω → StrongDual ℝ H := fun ω ↦ InnerProductSpace.toDual ℝ H (gradF ω)
  have hF'_meas : AEStronglyMeasurable F' P :=
    toDualMap.continuous.comp_aestronglyMeasurable hgrad_meas
  have hF'_diff : ∀ᵐ ω ∂P, HasFDerivAt (fun w ↦ F w ω) (F' ω) w₀ :=
    h_grad.mono fun ω hω ↦ hω.hasFDerivAt
  obtain ⟨hF'_int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hball_mem hmeas_ε
    hF_int hF'_meas hlip_ε (integrable_const M) hF'_diff
  let symmMap : StrongDual ℝ H →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_int : Integrable gradF P := by
    have heq : gradF = fun ω ↦ symmMap (F' ω) := by
      ext ω; simp [symmMap, F']
    rw [heq]
    exact symmMap.integrable_comp hF'_int
  refine ⟨hgrad_int, ?_⟩
  have hint_eq : ∫ ω, F' ω ∂P = InnerProductSpace.toDual ℝ H (∫ ω, gradF ω ∂P) := by
    change ∫ ω, toDualMap (gradF ω) ∂P = toDualMap (∫ ω, gradF ω ∂P)
    exact toDualMap.integral_comp_comm hgrad_int
  rw [hint_eq] at hderiv
  exact hasGradientAt_iff_hasFDerivAt.mpr hderiv

/-- **Conditional-expectation gradient interchange under independence:** if `W` is
`𝒢`-measurable, `ξ` is independent of `𝒢` with law `ν`, and `(w, z) ↦ F w z` satisfies dominated
gradient interchange under `ν` with derivative `G w z`, then `∫ z, F w z ∂ν` has gradient
`∫ z, G w₀ z ∂ν` at every `w₀`, and `P[fun ω ↦ G (W ω) (ξ ω) | 𝒢] =ᵐ[P] fun ω ↦
gradient (fun w ↦ ∫ z, F w z ∂ν) (W ω)`. -/
theorem condExp_hasGradientAt_of_indep {Ω Ξ H : Type*}
    {𝒢 m : MeasurableSpace Ω} {mΞ : MeasurableSpace Ξ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    {P : Measure Ω} [IsFiniteMeasure P]
    (hm : 𝒢 ≤ m) {W : Ω → H} (hW : Measurable[𝒢] W) {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (hindep : Indep (mΞ.comap ξ) 𝒢 P)
    {ν : Measure Ξ} (hξ_law : P.map ξ = ν)
    {F : H → Ξ → ℝ} {G : H → Ξ → H}
    (hG_meas : StronglyMeasurable (Function.uncurry G))
    (hG_int : Integrable (fun ω ↦ G (W ω) (ξ ω)) P)
    (hF_int : ∀ w₀ : H, Integrable (fun z ↦ F w₀ z) ν)
    (hF_meas : ∀ w₀ : H, ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (fun z ↦ F w z) ν)
    (h_grad : ∀ w₀ : H, ∀ᵐ z ∂ν, HasGradientAt (fun w ↦ F w z) (G w₀ z) w₀)
    (hG_z_meas : ∀ w₀ : H, AEStronglyMeasurable (fun z ↦ G w₀ z) ν)
    (hlip : ∀ w₀ : H, ∃ M r, 0 < r ∧
      ∀ᵐ z ∂ν, ∀ w ∈ Metric.ball w₀ r, |F w z - F w₀ z| ≤ M * ‖w - w₀‖) :
    (∀ w₀ : H, Integrable (fun z ↦ G w₀ z) ν ∧
        HasGradientAt (fun w ↦ ∫ z, F w z ∂ν) (∫ z, G w₀ z ∂ν) w₀) ∧
      P[fun ω ↦ G (W ω) (ξ ω) | 𝒢] =ᵐ[P]
        fun ω ↦ gradient (fun w ↦ ∫ z, F w z ∂ν) (W ω) := by
  have hdiff : ∀ w₀ : H, Integrable (fun z ↦ G w₀ z) ν ∧
      HasGradientAt (fun w ↦ ∫ z, F w z ∂ν) (∫ z, G w₀ z ∂ν) w₀ := fun w₀ ↦
    @hasGradientAt_integral_of_lipschitz Ξ H mΞ _ _ _ ν
      (hξ_law ▸ Measure.isFiniteMeasure_map (μ := P) (f := ξ))
      (fun w z ↦ F w z) (G w₀) w₀ (hF_int w₀) (hF_meas w₀) (h_grad w₀)
      (hG_z_meas w₀) (hlip w₀)
  refine ⟨hdiff, ?_⟩
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (X := W) (Y := ξ) (f := Function.uncurry G) hm hW hξ hindep hG_meas
    (by simpa only [Function.uncurry_apply_pair] using hG_int)
  simp only [Function.uncurry_apply_pair, hξ_law] at hcond
  filter_upwards [hcond] with ω hω
  rw [hω, (hdiff (W ω)).2.gradient]

/-- **Conditional-expectation gradient interchange given `W` (`IndepFun` specialization):**
specializing `ProbabilityTheory.condExp_hasGradientAt_of_indep` to `𝒢 = MeasurableSpace.comap W ‹_›`
when `IndepFun ξ W P` yields `P[fun ω ↦ G (W ω) (ξ ω) | comap W] =ᵐ[P]
fun ω ↦ gradient (fun w ↦ ∫ ω', F w (ξ ω') ∂P) (W ω)`. -/
theorem condExp_hasGradientAt_of_indepFun {Ω Ξ H : Type*}
    {m : MeasurableSpace Ω} {mΞ : MeasurableSpace Ξ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → H} (hW : Measurable W) {ξ : Ω → Ξ} (hξ : Measurable ξ)
    (hindep : IndepFun ξ W P)
    {F : H → Ξ → ℝ} {G : H → Ξ → H}
    (hG_meas : StronglyMeasurable (Function.uncurry G))
    (hG_int : Integrable (fun ω ↦ G (W ω) (ξ ω)) P)
    (hF_int : ∀ w₀ : H, Integrable (fun ω ↦ F w₀ (ξ ω)) P)
    (hF_meas : ∀ w₀ : H, ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (fun ω ↦ F w (ξ ω)) P)
    (h_grad : ∀ w₀ : H, ∀ᵐ ω ∂P, HasGradientAt (fun w ↦ F w (ξ ω)) (G w₀ (ξ ω)) w₀)
    (hlip : ∀ w₀ : H, ∃ M r, 0 < r ∧
      ∀ᵐ ω ∂P, ∀ w ∈ Metric.ball w₀ r, |F w (ξ ω) - F w₀ (ξ ω)| ≤ M * ‖w - w₀‖) :
    (∀ w₀ : H, Integrable (fun ω ↦ G w₀ (ξ ω)) P ∧
        HasGradientAt (fun w ↦ ∫ ω', F w (ξ ω') ∂P) (∫ ω', G w₀ (ξ ω') ∂P) w₀) ∧
      P[fun ω ↦ G (W ω) (ξ ω) | MeasurableSpace.comap W inferInstance] =ᵐ[P]
        fun ω ↦ gradient (fun w ↦ ∫ ω', F w (ξ ω') ∂P) (W ω) := by
  have hG_z_meas : ∀ w₀ : H, StronglyMeasurable (fun z ↦ G w₀ z) := fun w₀ ↦
    hG_meas.comp_measurable (measurable_const.prodMk measurable_id)
  have hdiff : ∀ w₀ : H, Integrable (fun ω ↦ G w₀ (ξ ω)) P ∧
      HasGradientAt (fun w ↦ ∫ ω', F w (ξ ω') ∂P) (∫ ω', G w₀ (ξ ω') ∂P) w₀ := fun w₀ ↦
    hasGradientAt_integral_of_lipschitz (hF_int w₀) (hF_meas w₀) (h_grad w₀)
      ((hG_z_meas w₀).comp_measurable hξ).aestronglyMeasurable (hlip w₀)
  refine ⟨hdiff, ?_⟩
  have hW_comap : Measurable[MeasurableSpace.comap W inferInstance] W :=
    Measurable.of_comap_le le_rfl
  have hind : Indep (mΞ.comap ξ) (MeasurableSpace.comap W inferInstance) P := hindep
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (X := W) (Y := ξ) (f := Function.uncurry G) hW.comap_le hW_comap hξ hind hG_meas
    (by simpa only [Function.uncurry_apply_pair] using hG_int)
  simp only [Function.uncurry_apply_pair] at hcond
  filter_upwards [hcond] with ω hω
  have hmap : ∫ z, G (W ω) z ∂(P.map ξ) = ∫ ω', G (W ω) (ξ ω') ∂P :=
    integral_map hξ.aemeasurable (hG_z_meas (W ω)).aestronglyMeasurable
  rw [hω, hmap, (hdiff (W ω)).2.gradient]

end DominatedGradient

/-! ### Positive and sharpness witnesses -/

section Witnesses

private noncomputable def iswFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_iswFairCoinMeasure :
    IsProbabilityMeasure iswFairCoinMeasure where
  measure_univ := by simp [iswFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_iswFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂iswFairCoinMeasure = (f true + f false) / 2 := by
  have hinv : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure hinv
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure hinv
  rw [iswFairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma hasLipschitzGrad_sin :
    TauCeti.HasLipschitzGrad 1 Real.sin Real.cos := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hf := (Real.hasDerivAt_sin x).hasFDerivAt
    refine hf.congr_fderiv ?_
    ext
    simp
  · simpa only [Real.norm_eq_abs, one_mul] using Real.abs_cos_sub_cos_le x y

private lemma hasLipschitzGrad_neg_cos :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ -Real.cos x) Real.sin := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hf := (Real.hasDerivAt_cos x).neg.hasFDerivAt
    rw [neg_neg] at hf
    refine hf.congr_fderiv ?_
    ext
    simp
  · simpa only [Real.norm_eq_abs, one_mul] using Real.abs_sin_sub_sin_le x y

private lemma integral_prod_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [IsProbabilityMeasure ν] (f : α → ℝ)
    (hf : Integrable (fun p : α × β ↦ f p.1) (μ.prod ν)) :
    ∫ p : α × β, f p.1 ∂(μ.prod ν) = ∫ a : α, f a ∂μ := by
  rw [integral_prod _ hf]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma tendsto_one_div_sqrt_atTop_zero :
    Tendsto (fun K : ℕ ↦ (1 : ℝ) / Real.sqrt K) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun K : ℕ ↦ Real.sqrt K) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt_top

private noncomputable def witnessIter (k : ℕ) (b : Bool) : ℝ :=
  match k with
  | 0 => 0
  | m + 1 =>
    witnessIter m b - (1 / Real.sqrt ((m : ℝ) + 1)) *
      (if m = 0 then (1 + if b then (1 : ℝ) else -1) else Real.cos (witnessIter m b))

private noncomputable def witnessGrad (k : ℕ) (b : Bool) : ℝ :=
  if k = 0 then (1 + if b then (1 : ℝ) else -1) else Real.cos (witnessIter k b)

/-- **Positive non-vacuity witness:** on `Bool × Fin 2` equipped with the product of the fair-coin
measure and `invStepWeightedMeasure`, `φ = Real.sin` and `w`, `g`, `R = Prod.snd` satisfy every
hypothesis of `invStepWeighted_randomizedStopping_rate` with strictly positive initial gradient
energy, nonzero stochastic gradient variance, and strictly positive stopped gradient norm. -/
theorem exists_invStepWeighted_sgd_witness :
    ∃ (P : Measure (Bool × Fin 2)) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (w g : ℕ → Bool × Fin 2 → ℝ) (R : Bool × Fin 2 → Fin 2),
      TauCeti.HasLipschitzGrad 1 Real.sin Real.cos ∧
      (∀ x, (-1 : ℝ) ≤ Real.sin x ∧ Real.sin x ≤ 1) ∧
      (∀ k < 2, StronglyMeasurable[ℱ k] (w k)) ∧
      (∀ k < 2, MemLp (w k) 2 P) ∧
      (∀ k < 2, MemLp (g k) 2 P) ∧
      (∀ k < 2, P[g k | ℱ k] =ᵐ[P] fun ω ↦ Real.cos (w k ω)) ∧
      (∀ k < 2, w (k + 1) =ᵐ[P] fun ω ↦
        w k ω - ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) • g k ω) ∧
      (∀ k < 2, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (2 : ℝ) ^ 2) ∧
      Measurable R ∧
      P.map R = invStepWeightedMeasure (fun k ↦ (1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) 2
        (by norm_num) (fun k _ ↦ div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) ∧
      (∀ k : Fin 2, IndepFun R (fun ω ↦ ‖Real.cos (w ((k : ℕ) + 1) ω)‖ ^ 2) P) ∧
      ∫ ω, ‖Real.cos (w 0 ω)‖ ^ 2 ∂P = 1 ∧
      0 < ∫ ω, ‖Real.cos (w ((R ω : ℕ) + 1) ω)‖ ^ 2 ∂P ∧
      ∫ ω, ‖Real.cos (w ((R ω : ℕ) + 1) ω)‖ ^ 2 ∂P ≤
        (3 * ((1 - (-1 : ℝ)) / 1 + 1 * 1 * 2 ^ 2 + 2 * 1 ^ 2 * 1 ^ 2 * 2 ^ 2)) /
          Real.sqrt 2 := by
  have hprob_bool : IsProbabilityMeasure iswFairCoinMeasure :=
    isProbabilityMeasure_iswFairCoinMeasure
  let η : ℕ → ℝ := fun k ↦ (1 : ℝ) / Real.sqrt ((k : ℝ) + 1)
  have hη : ∀ k < 2, 0 < η k := fun k _ ↦ div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  let ν : Measure (Fin 2) := invStepWeightedMeasure η 2 (by norm_num) hη
  have hprob_ν : IsProbabilityMeasure ν := instIsProbabilityMeasureInvStepWeightedMeasure η 2 _ hη
  let P : Measure (Bool × Fin 2) := iswFairCoinMeasure.prod ν
  have hprob_P : IsProbabilityMeasure P :=
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ iswFairCoinMeasure ν hprob_bool hprob_ν
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Fin 2)) :=
    { seq := fun k ↦ match k with | 0 => ⊥ | _ + 1 => MeasurableSpace.comap Prod.fst ⊤
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ m =>
          cases j with
          | zero => omega
          | succ n => exact le_rfl
      le' := fun k ↦ by
        cases k with
        | zero => exact bot_le
        | succ _ => exact measurable_fst.comap_le }
  let w : ℕ → Bool × Fin 2 → ℝ := fun k p ↦ witnessIter k p.1
  let g : ℕ → Bool × Fin 2 → ℝ := fun k p ↦ witnessGrad k p.1
  let R : Bool × Fin 2 → Fin 2 := Prod.snd
  have hw_meas : ∀ k < 2, StronglyMeasurable[ℱ k] (w k) := by
    intro k _
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ m =>
      change StronglyMeasurable[ℱ (m + 1)] ((fun b : Bool ↦ witnessIter (m + 1) b) ∘ Prod.fst)
      exact (measurable_from_top.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hw_L2 : ∀ k < 2, MemLp (w k) 2 P := fun k hk ↦ by
    refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 2 (Eventually.of_forall ?_)
    intro ⟨b, r⟩
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · simp [w, witnessIter]
    · cases b <;> norm_num [w, witnessIter]
  have hg_L2 : ∀ k < 2, MemLp (g k) 2 P := fun k hk ↦ by
    refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 2 (Eventually.of_forall ?_)
    intro ⟨b, r⟩
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · cases b <;> norm_num [g, witnessGrad]
    · simp only [g, witnessGrad, one_ne_zero, ↓reduceIte, Real.norm_eq_abs]
      exact (Real.abs_cos_le_one _).trans (by norm_num)
  have hg_unbiased : ∀ k < 2, P[g k | ℱ k] =ᵐ[P] fun p ↦ Real.cos (w k p) := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · change P[g 0 | ⊥] =ᵐ[P] _
      rw [condExp_bot']
      refine Eventually.of_forall fun ⟨b, r⟩ ↦ ?_
      have hint_eq : ∫ p : Bool × Fin 2, g 0 p ∂P =
          ∫ b' : Bool, witnessGrad 0 b' ∂iswFairCoinMeasure :=
        integral_prod_fst_prob iswFairCoinMeasure ν (witnessGrad 0) .of_finite
      rw [hint_eq, integral_iswFairCoinMeasure]
      norm_num [witnessGrad, w, witnessIter]
    · have hg1_meas : StronglyMeasurable[ℱ 1] (g 1) := by
        change StronglyMeasurable[ℱ 1] ((fun b : Bool ↦ witnessGrad 1 b) ∘ Prod.fst)
        exact (measurable_from_top.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
      have heq : g 1 = fun p ↦ Real.cos (w 1 p) := by ext ⟨b, r⟩; simp [g, w, witnessGrad]
      rw [condExp_of_stronglyMeasurable (ℱ.le 1) hg1_meas ((hg_L2 1 hk).integrable one_le_two),
        heq]
  have hstep : ∀ k < 2, w (k + 1) =ᵐ[P] fun p ↦ w k p - η k • g k p := by
    intro k hk
    refine Eventually.of_forall fun ⟨b, r⟩ ↦ ?_
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl <;> simp [w, g, η, witnessIter, witnessGrad, smul_eq_mul]
  have hg_bd : ∀ k < 2, P[fun p ↦ ‖g k p‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (2 : ℝ) ^ 2 := by
    intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · change P[fun p ↦ ‖g 0 p‖ ^ 2 | ⊥] ≤ᵐ[P] _
      rw [condExp_bot']
      refine Eventually.of_forall fun _ ↦ ?_
      have hint_eq : ∫ p : Bool × Fin 2, ‖g 0 p‖ ^ 2 ∂P =
          ∫ b' : Bool, ‖witnessGrad 0 b'‖ ^ 2 ∂iswFairCoinMeasure :=
        integral_prod_fst_prob iswFairCoinMeasure ν (fun b' ↦ ‖witnessGrad 0 b'‖ ^ 2) .of_finite
      rw [hint_eq, integral_iswFairCoinMeasure]
      norm_num [witnessGrad]
    · have hg1_sq_meas : StronglyMeasurable[ℱ 1] (fun p ↦ ‖g 1 p‖ ^ 2) := by
        change StronglyMeasurable[ℱ 1] ((fun b : Bool ↦ ‖witnessGrad 1 b‖ ^ 2) ∘ Prod.fst)
        exact (measurable_from_top.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
      rw [condExp_of_stronglyMeasurable (ℱ.le 1) hg1_sq_meas
        ((hg_L2 1 hk).integrable_norm_pow (by norm_num))]
      refine Eventually.of_forall fun ⟨b, r⟩ ↦ ?_
      simp only [g, witnessGrad, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      linarith [Real.cos_sq_le_one (witnessIter 1 b)]
  have hR_law : P.map R = ν := by
    simp only [P, R, Measure.map_snd_prod, measure_univ, one_smul]
  have hind : ∀ k : Fin 2, IndepFun R (fun p ↦ ‖Real.cos (w ((k : ℕ) + 1) p)‖ ^ 2) P := by
    intro k
    have hprod_ind : (fun p : Bool × Fin 2 ↦ p.1) ⟂ᵢ[P] (fun p : Bool × Fin 2 ↦ p.2) :=
      indepFun_prod measurable_id measurable_id
    exact hprod_ind.symm.comp measurable_id
      (Measurable.of_discrete (f := fun b : Bool ↦ ‖Real.cos (witnessIter ((k : ℕ) + 1) b)‖ ^ 2))
  have hinit : ∫ p, ‖Real.cos (w 0 p)‖ ^ 2 ∂P = 1 := by
    simp [w, witnessIter, integral_const, probReal_univ]
  have hstop_pos : 0 < ∫ p, ‖Real.cos (w ((R p : ℕ) + 1) p)‖ ^ 2 ∂P := by
    have hsum_pos : 0 < ∑ j ∈ Finset.range 2, (η j)⁻¹ := inv_step_sum_pos (by norm_num) hη
    have hp_nn : ∀ k < 2, 0 ≤ (η k)⁻¹ / ∑ j ∈ Finset.range 2, (η j)⁻¹ :=
      fun k hk ↦ div_nonneg (inv_pos.mpr (hη k hk)).le hsum_pos.le
    have hR_sing : ∀ k : Fin 2, P {p | R p = k} =
        ENNReal.ofReal ((η k)⁻¹ / ∑ j ∈ Finset.range 2, (η j)⁻¹) := fun k ↦ by
      have hmap := congrArg (fun μ : Measure (Fin 2) ↦ μ {k}) hR_law
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        invStepWeightedMeasure_apply_singleton] at hmap
      exact hmap
    have hstop_eq := integral_stopping_eq_weighted_avg
      (V := fun k p ↦ ‖Real.cos (w (k + 1) p)‖ ^ 2) Measurable.of_discrete hp_nn hR_sing
      (fun _ _ ↦ .of_finite) hind
    rw [hstop_eq, Finset.sum_range_succ, Finset.sum_range_one]
    have h0_pos : 0 < ((η 0)⁻¹ / ∑ j ∈ Finset.range 2, (η j)⁻¹) *
        ∫ p, ‖Real.cos (w 1 p)‖ ^ 2 ∂P := by
      have hint1 : ∫ p, ‖Real.cos (w 1 p)‖ ^ 2 ∂P =
          ∫ b, ‖Real.cos (witnessIter 1 b)‖ ^ 2 ∂iswFairCoinMeasure :=
        integral_prod_fst_prob iswFairCoinMeasure ν
          (fun b ↦ ‖Real.cos (witnessIter 1 b)‖ ^ 2) .of_finite
      rw [hint1, integral_iswFairCoinMeasure]
      have hfalse : witnessIter 1 false = 0 := by norm_num [witnessIter]
      have hterm0 : 0 < (‖Real.cos (witnessIter 1 true)‖ ^ 2 +
          ‖Real.cos (witnessIter 1 false)‖ ^ 2) / 2 := by
        rw [hfalse, Real.cos_zero]
        norm_num
        nlinarith [sq_nonneg (Real.cos (witnessIter 1 true))]
      have hw0_pos : 0 < (η 0)⁻¹ / ∑ j ∈ Finset.range 2, (η j)⁻¹ :=
        div_pos (inv_pos.mpr (hη 0 (by norm_num))) hsum_pos
      exact mul_pos hw0_pos hterm0
    have h1_nn : 0 ≤ ((η 1)⁻¹ / ∑ j ∈ Finset.range 2, (η j)⁻¹) *
        ∫ p, ‖Real.cos (w 2 p)‖ ^ 2 ∂P :=
      mul_nonneg (hp_nn 1 (by norm_num)) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hrate := invStepWeighted_randomizedStopping_rate hasLipschitzGrad_sin
    (fun x ↦ ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩) (by norm_num : 1 ≤ 2) one_pos
    hw_meas hw_L2 hg_L2 hg_unbiased hstep hg_bd Measurable.of_discrete hR_law hind
  exact ⟨P, hprob_P, ℱ, w, g, R, hasLipschitzGrad_sin,
    fun x ↦ ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩, hw_meas, hw_L2, hg_L2, hg_unbiased,
    hstep, hg_bd, Measurable.of_discrete, hR_law, hind, hinit, hstop_pos, hrate⟩

/-- **Sharpness witness (unbounded objective):** on `Bool` with `φ = id` (`0`-smooth,
unbounded below) and diminishing step sizes `η k = 1 / √(k + 1)`, every hypothesis of
`invStepWeighted_sum_integral_norm_grad_sq_le` except boundedness of `φ` holds, yet the
inverse-step weighted average of `‖gradφ (w k)‖ ^ 2` equals `1` for every `K ≥ 1` and fails to
be `O(1 / √K)`. -/
theorem exists_unbounded_smooth_invStepWeighted_rate_fails :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (w g : ℕ → Bool → ℝ),
      TauCeti.HasLipschitzGrad 0 (id : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (w k)) ∧
      (∀ k, MemLp (w k) 2 P) ∧
      (∀ k, MemLp (g k) 2 P) ∧
      (∀ k, P[g k | ℱ k] =ᵐ[P] fun _ ↦ (1 : ℝ)) ∧
      (∀ k, w (k + 1) =ᵐ[P] fun b ↦ w k b - ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) • g k b) ∧
      (∀ k, P[fun b ↦ ‖g k b‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2) ∧
      (∀ K : ℕ, 1 ≤ K →
        (∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹ *
            ∫ _, ‖(1 : ℝ)‖ ^ 2 ∂P) /
          (∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹) = 1) ∧
      ¬ ((fun K : ℕ ↦
          (∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹ *
              ∫ _, ‖(1 : ℝ)‖ ^ 2 ∂P) /
            (∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹))
        =O[atTop] fun K : ℕ ↦ (1 : ℝ) / Real.sqrt K) := by
  have hprob : IsProbabilityMeasure iswFairCoinMeasure := isProbabilityMeasure_iswFairCoinMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun _ ↦ ⊥
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ bot_le }
  let w : ℕ → Bool → ℝ := fun k _ ↦ -∑ j ∈ Finset.range k, (1 : ℝ) / Real.sqrt ((j : ℝ) + 1)
  let g : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hsmooth : TauCeti.HasLipschitzGrad 0 (id : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) := by
    refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp⟩
    exact (hasFDerivAt_id x).congr_fderiv (by ext; simp)
  have huniv : iswFairCoinMeasure.real Set.univ = 1 := by
    rw [measureReal_def, hprob.measure_univ, ENNReal.toReal_one]
  have hval : ∀ K : ℕ, 1 ≤ K →
      (∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹ *
          ∫ _ : Bool, ‖(1 : ℝ)‖ ^ 2 ∂iswFairCoinMeasure) /
        (∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹) = 1 := by
    intro K hK
    have hden_pos : 0 < ∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹ :=
      inv_step_sum_pos hK fun k _ ↦ div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
    have hint1 : ∫ _ : Bool, ‖(1 : ℝ)‖ ^ 2 ∂iswFairCoinMeasure = 1 := by
      rw [integral_const, huniv, smul_eq_mul, one_mul, Real.norm_eq_abs, abs_one, one_pow]
    simp_rw [hint1, mul_one]
    exact div_self hden_pos.ne'
  refine ⟨iswFairCoinMeasure, hprob, ℱ, w, g, hsmooth, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ memLp_const _, fun _ ↦ memLp_const _, ?_, ?_, ?_, hval, ?_⟩
  · intro k
    change iswFairCoinMeasure[g k | ⊥] =ᵐ[iswFairCoinMeasure] _
    rw [condExp_bot']
    exact Eventually.of_forall fun _ ↦ by
      dsimp only [g]
      rw [integral_const, huniv, inv_one, one_smul, smul_eq_mul, mul_one]
  · intro k
    exact Eventually.of_forall fun _ ↦ by
      simp [w, g, Finset.sum_range_succ, smul_eq_mul]; ring
  · intro k
    change iswFairCoinMeasure[fun b ↦ ‖g k b‖ ^ 2 | ⊥] ≤ᵐ[iswFairCoinMeasure] _
    rw [condExp_bot']
    exact Eventually.of_forall fun _ ↦ by
      have h1 : (fun b : Bool ↦ ‖g k b‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext _; simp [g]
      rw [h1, integral_const, huniv, inv_one, one_smul, smul_eq_mul, mul_one]
      norm_num
  · intro hO
    have hlhs : Tendsto (fun K : ℕ ↦
        (∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹ *
            ∫ _ : Bool, ‖(1 : ℝ)‖ ^ 2 ∂iswFairCoinMeasure) /
          ∑ k ∈ Finset.range K, ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      hO.trans_tendsto tendsto_one_div_sqrt_atTop_zero
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      hlhs.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ hval K hK⟩)
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Sharpness witness (constant step size):** even for the bounded `1`-smooth objective
`φ x = -Real.cos x` (`-1 ≤ φ x ≤ 1`) and a constant step size `η k = Real.pi / 3 < 2 / L` with
bounded unbiased stochastic gradients (`‖g k‖ ≤ 1`), the inverse-step weighted average of
`‖gradφ (w k)‖ ^ 2` stays identically `1 / 4` for all `K ≥ 1` and fails to be `O(1 / √K)`. -/
theorem exists_const_step_invStepWeighted_rate_fails :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ ‹_›) (w g : ℕ → Ω → ℝ),
      TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ -Real.cos x) Real.sin ∧
      (∀ x, (-1 : ℝ) ≤ -Real.cos x ∧ -Real.cos x ≤ 1) ∧
      (0 < Real.pi / 3 ∧ Real.pi / 3 < 2) ∧
      (∀ k, StronglyMeasurable[ℱ k] (w k)) ∧
      (∀ k, MemLp (w k) 2 P) ∧
      (∀ k, MemLp (g k) 2 P) ∧
      (∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ Real.sin (w k ω)) ∧
      (∀ k, w (k + 1) =ᵐ[P] fun ω ↦ w k ω - (Real.pi / 3) • g k ω) ∧
      (∀ k, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2) ∧
      (∀ K : ℕ, 1 ≤ K →
        (∑ k ∈ Finset.range K, (Real.pi / 3)⁻¹ * ∫ ω, ‖Real.sin (w k ω)‖ ^ 2 ∂P) /
          (∑ _ ∈ Finset.range K, (Real.pi / 3)⁻¹) = 1 / 4) ∧
      ¬ ((fun K : ℕ ↦
          (∑ k ∈ Finset.range K, (Real.pi / 3)⁻¹ * ∫ ω, ‖Real.sin (w k ω)‖ ^ 2 ∂P) /
            (∑ _ ∈ Finset.range K, (Real.pi / 3)⁻¹))
        =O[atTop] fun K : ℕ ↦ (1 : ℝ) / Real.sqrt K) := by
  have hprob_bool : IsProbabilityMeasure iswFairCoinMeasure :=
    isProbabilityMeasure_iswFairCoinMeasure
  obtain ⟨Ω, _, P, X, hX_meas, hX_law, hX_indep, hP⟩ := exists_iid ℕ iswFairCoinMeasure
  let ℱ : Filtration ℕ ‹_› :=
    { seq := fun k ↦ ⨆ i ≤ k, MeasurableSpace.comap (X i) inferInstance
      mono' := fun _ _ hij ↦ biSup_mono fun _ ↦ ge_trans hij
      le' := fun _ ↦ iSup₂_le fun j _ ↦ (hX_meas j).comap_le }
  let w : ℕ → Ω → ℝ := fun k ω ↦ match k with
    | 0 => Real.pi / 6
    | _ + 1 => if X k ω then Real.pi / 6 else -(Real.pi / 6)
  let G_fn : ℝ × Bool → ℝ := fun p ↦
    (p.1 - if p.2 then Real.pi / 6 else -(Real.pi / 6)) / (Real.pi / 3)
  let g : ℕ → Ω → ℝ := fun k ω ↦ G_fn (w k ω, X (k + 1) ω)
  have hw_dich : ∀ k ω, w k ω = Real.pi / 6 ∨ w k ω = -(Real.pi / 6) := by
    intro k ω
    cases k with
    | zero => exact Or.inl rfl
    | succ m => cases hX : X (m + 1) ω <;> simp [w, hX]
  have hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k) := by
    intro k
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ m =>
      have hle : MeasurableSpace.comap (X (m + 1)) inferInstance ≤ ℱ (m + 1) :=
        le_iSup₂ (f := fun j (_ : j ≤ m + 1) ↦ MeasurableSpace.comap (X j) inferInstance)
          (m + 1) le_rfl
      have hX_nat : Measurable[ℱ (m + 1)] (X (m + 1)) := Measurable.of_comap_le hle
      change StronglyMeasurable[ℱ (m + 1)]
        ((fun b : Bool ↦ if b then Real.pi / 6 else -(Real.pi / 6)) ∘ X (m + 1))
      exact Measurable.of_discrete.stronglyMeasurable.comp_measurable hX_nat
  have hw_L2 : ∀ k, MemLp (w k) 2 P := fun k ↦
    MemLp.of_bound ((hw_meas k).mono (ℱ.le k)).aestronglyMeasurable (Real.pi / 6)
      (Eventually.of_forall fun ω ↦ by
        rcases hw_dich k ω with h | h
        · rw [h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        · rw [h, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)])
  have hg_bd_pt : ∀ k ω, |g k ω| ≤ 1 := by
    intro k ω
    dsimp only [g, G_fn]
    have hp : 0 < Real.pi / 3 := by positivity
    rcases hw_dich k ω with h | h <;> cases hX : X (k + 1) ω <;> rw [h]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show Real.pi / 6 - -(Real.pi / 6) = Real.pi / 3 by ring, div_self hp.ne', abs_one]
    · norm_num
    · norm_num
    · simp only [↓reduceIte]
      rw [show -(Real.pi / 6) - Real.pi / 6 = -(Real.pi / 3) by ring, neg_div,
        div_self hp.ne', abs_neg, abs_one]
  have hG_cont : Continuous G_fn := by
    refine Continuous.div_const (Continuous.sub continuous_fst ?_) _
    exact (continuous_of_discreteTopology (f := fun b : Bool ↦
      if b then Real.pi / 6 else -(Real.pi / 6))).comp continuous_snd
  have hg_sm : ∀ k, StronglyMeasurable (g k) := fun k ↦
    hG_cont.measurable.stronglyMeasurable.comp_measurable
      (((hw_meas k).mono (ℱ.le k)).measurable.prodMk (hX_meas (k + 1)))
  have hg_L2 : ∀ k, MemLp (g k) 2 P := fun k ↦
    MemLp.of_bound (hg_sm k).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hg_bd_pt k ω)
  have hg_unbiased : ∀ k, P[g k | ℱ k] =ᵐ[P] fun ω ↦ Real.sin (w k ω) := by
    intro k
    have hindep : Indep (MeasurableSpace.comap (X (k + 1)) inferInstance) (ℱ k) P := by
      suffices Indep (⨆ j ∈ ({k + 1} : Set ℕ), MeasurableSpace.comap (X j) inferInstance)
          (⨆ j ∈ {j | j ≤ k}, MeasurableSpace.comap (X j) inferInstance) P by
        simpa [ℱ] using this
      exact indep_iSup_of_disjoint (fun i ↦ (hX_meas i).comap_le) hX_indep (by simp)
    have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (X := w k) (Y := X (k + 1)) (f := G_fn) (ℱ.le k) (hw_meas k).measurable
      (hX_meas (k + 1)) hindep hG_cont.stronglyMeasurable
      ((hg_L2 k).integrable one_le_two)
    rw [(hX_law (k + 1)).map_eq] at hcond
    filter_upwards [hcond] with ω hω
    rw [hω, integral_iswFairCoinMeasure]
    rcases hw_dich k ω with h | h <;> rw [h]
    · have hp : 0 < Real.pi / 3 := by positivity
      have hcalc : (G_fn (Real.pi / 6, true) + G_fn (Real.pi / 6, false)) / 2 = 1 / 2 := by
        dsimp only [G_fn]
        simp only [↓reduceIte, Bool.false_eq_true, sub_self, zero_div, zero_add]
        rw [show Real.pi / 6 - -(Real.pi / 6) = Real.pi / 3 by ring, div_self hp.ne']
      rw [hcalc, Real.sin_pi_div_six]
    · have hp : 0 < Real.pi / 3 := by positivity
      have hcalc :
          (G_fn (-(Real.pi / 6), true) + G_fn (-(Real.pi / 6), false)) / 2 = -(1 / 2) := by
        dsimp only [G_fn]
        simp only [↓reduceIte, Bool.false_eq_true, sub_self, zero_div, add_zero]
        rw [show -(Real.pi / 6) - Real.pi / 6 = -(Real.pi / 3) by ring, neg_div,
          div_self hp.ne']
        norm_num
      rw [hcalc, Real.sin_neg, Real.sin_pi_div_six]
  have hstep : ∀ k, w (k + 1) =ᵐ[P] fun ω ↦ w k ω - (Real.pi / 3) • g k ω := by
    intro k
    refine Eventually.of_forall fun ω ↦ ?_
    have hp : (Real.pi / 3) ≠ 0 := by positivity
    dsimp only [g, G_fn]
    rw [smul_eq_mul, mul_div_cancel₀ _ hp]
    cases hX : X (k + 1) ω <;> simp [w, hX]
  have hg_bd : ∀ k, P[fun ω ↦ ‖g k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) ^ 2 := by
    intro k
    refine (condExp_mono ((hg_L2 k).integrable_norm_pow (by norm_num))
      (integrable_const ((1 : ℝ) ^ 2)) ?_).trans ?_
    · exact Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (g k ω), hg_bd_pt k ω]
    · rw [condExp_const (ℱ.le k)]
  have hval : ∀ K : ℕ, 1 ≤ K →
      (∑ k ∈ Finset.range K, (Real.pi / 3)⁻¹ * ∫ ω, ‖Real.sin (w k ω)‖ ^ 2 ∂P) /
        (∑ _ ∈ Finset.range K, (Real.pi / 3)⁻¹) = 1 / 4 := by
    intro K hK
    have hnorm_sq : ∀ k ω, ‖Real.sin (w k ω)‖ ^ 2 = (1 / 4 : ℝ) := fun k ω ↦ by
      rcases hw_dich k ω with h | h <;> rw [h]
      · rw [Real.sin_pi_div_six, Real.norm_eq_abs]; norm_num
      · rw [Real.sin_neg, Real.sin_pi_div_six, Real.norm_eq_abs, abs_neg]; norm_num
    have huniv : P.real Set.univ = 1 := by
      rw [measureReal_def, hP.measure_univ, ENNReal.toReal_one]
    have hint : ∀ k, ∫ ω, ‖Real.sin (w k ω)‖ ^ 2 ∂P = 1 / 4 := fun k ↦ by
      simp_rw [hnorm_sq k, integral_const, huniv, smul_eq_mul, one_mul]
    simp_rw [hint]
    have hp : (Real.pi / 3)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    field_simp [hp, hK0]
  refine ⟨Ω, inferInstance, P, hP, ℱ, w, g, hasLipschitzGrad_neg_cos,
    fun x ↦ ⟨by linarith [Real.cos_le_one x], by linarith [Real.neg_one_le_cos x]⟩,
    ⟨by positivity, by linarith [Real.pi_lt_four]⟩,
    hw_meas, hw_L2, hg_L2, hg_unbiased, hstep, hg_bd, hval, ?_⟩
  intro hO
  have hlhs : Tendsto (fun K : ℕ ↦
      (∑ k ∈ Finset.range K, (Real.pi / 3)⁻¹ * ∫ ω, ‖Real.sin (w k ω)‖ ^ 2 ∂P) /
        ∑ _ ∈ Finset.range K, (Real.pi / 3)⁻¹) atTop (𝓝 0) :=
    hO.trans_tendsto tendsto_one_div_sqrt_atTop_zero
  have h14 : Tendsto (fun _ : ℕ ↦ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    hlhs.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ hval K hK⟩)
  exact (by norm_num : (1 / 4 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds h14)

end Witnesses

end ProbabilityTheory
