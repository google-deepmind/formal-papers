/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.Process.SuccessorArray

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Markov Block-Shift Concentration, Graph Random Walks, and Translation Symmetry

This module provides reusable Markov-chain concentration and symmetry infrastructure on top of
`TauCeti`'s homogeneous Markov chain laws (`TauCeti.Probability.markovChainLaw`):

1. **Bounded-variable Laplace and Chernoff bounds**: chord-convexity bounds for `[0, c]`-valued
   random variables (`ProbabilityTheory.mul_integral_exp_mul_le`,
   `ProbabilityTheory.integral_exp_mul_le_of_ae_mem_Icc`,
   `ProbabilityTheory.integral_exp_mul_le_exp_of_ae_mem_Icc`), unit-interval and quadratic
   exponential relaxations (`Real.exp_sub_one_le_add_sq`, `Real.exp_neg_sub_one_le`,
   `ProbabilityTheory.integral_exp_mul_le_exp_quadratic`,
   `ProbabilityTheory.integral_exp_neg_mul_le_exp_quadratic`), and upper/lower Chernoff tail
   wrappers (`ProbabilityTheory.measureReal_ge_le_mul_exp_neg`,
   `ProbabilityTheory.measureReal_le_le_mul_exp`).
2. **Markov chain block-shift product MGF and tail bounds**: for a bounded path functional
   `g : (ℕ → α) → ℝ` depending only on coordinates `0..m` with a uniform one-block MGF bound
   `∀ x, ∫ ω, exp (t * g ω) ∂markovChainLaw (dirac x) κ ≤ C`, iterated conditioning against
   `MeasureTheory.Filtration.piLE` yields product MGF bounds across `k` shifted blocks `(j + r * s)`
   with `m ≤ s` (`MeasureTheory.Measure.integral_exp_mul_sum_shift_le_of_le`), zero-offset
   specialization (`MeasureTheory.Measure.integral_exp_mul_sum_block_le`), and upper/lower
   block-sum Chernoff tail bounds (`MeasureTheory.Measure.measureReal_sum_block_ge_le`,
   `MeasureTheory.Measure.measureReal_sum_block_le_le`,
   `MeasureTheory.Measure.measureReal_sum_block_le_le_of_nonpos`).
3. **Simple random walk kernel on locally finite graphs**: `SimpleGraph.srwPMF`,
   `SimpleGraph.srwKernel`, and `SimpleGraph.degreeMeasure`, with `@[simp]` evaluation API,
   detailed balance (`SimpleGraph.isReversible_srwKernel_degreeMeasure`), irreducibility from
   connectivity (`SimpleGraph.isIrreducible_count_srwKernel`), graph-automorphism invariance of
   `markovChainLaw`, `hittingAfter`, and `visitCount` laws, and spatial constancy on
   vertex-transitive graphs.
4. **Translation invariance for group random walks**: left-translation equivariance of
   `MeasureTheory.Measure.additiveWalk` and `markovChainLaw`, yielding spatially constant
   `n`-step return probabilities, `hittingAfter` return-time laws, and `visitCount` laws.
5. **Non-vacuity witnesses**: `completeGraph Bool` simple random walk and integer nearest-neighbor
   additive walk witnesses.

## Main declarations

- `Real.exp_sub_one_le_add_sq`, `Real.exp_neg_sub_one_le`,
  `ProbabilityTheory.mul_integral_exp_mul_le`,
  `ProbabilityTheory.exp_mul_le_one_add_mul_of_mem_Icc`,
  `ProbabilityTheory.integral_exp_mul_le_of_ae_mem_Icc`,
  `ProbabilityTheory.integral_exp_mul_le_exp_of_ae_mem_Icc`,
  `ProbabilityTheory.integral_exp_mul_le_one_add_of_ae_mem_Icc`,
  `ProbabilityTheory.integral_exp_mul_le_exp_of_ae_mem_Icc_one`,
  `ProbabilityTheory.integral_exp_mul_le_exp_quadratic`,
  `ProbabilityTheory.integral_exp_neg_mul_le_exp_quadratic`,
  `ProbabilityTheory.integral_exp_mul_le_one_add_sq_of_ae_abs_le_one`,
  `ProbabilityTheory.integral_exp_mul_le_exp_add_sq_of_ae_abs_le_one`,
  `ProbabilityTheory.exists_pos_integral_exp_mul_le_of_ae_abs_le_one`,
  `ProbabilityTheory.measureReal_ge_le_mul_exp_neg`,
  `ProbabilityTheory.measureReal_le_le_mul_exp`: bounded-variable Laplace and Chernoff bounds.
- `MeasureTheory.Measure.integral_exp_mul_sum_shift_le_of_le`,
  `MeasureTheory.Measure.integral_exp_mul_sum_block_le`,
  `MeasureTheory.Measure.measureReal_sum_shift_ge_le`,
  `MeasureTheory.Measure.measureReal_sum_block_ge_le`,
  `MeasureTheory.Measure.measureReal_sum_shift_le_le`,
  `MeasureTheory.Measure.measureReal_sum_block_le_le`,
  `MeasureTheory.Measure.measureReal_sum_shift_le_le_of_nonpos`,
  `MeasureTheory.Measure.measureReal_sum_block_le_le_of_nonpos`: Markov-chain block-shift
  exponential MGF and tail bounds.
- `SimpleGraph.srwPMF`, `SimpleGraph.srwKernel`, `SimpleGraph.degreeMeasure`,
  `SimpleGraph.isReversible_srwKernel_degreeMeasure`,
  `SimpleGraph.isIrreducible_count_srwKernel`,
  `SimpleGraph.markovChainLaw_dirac_srwKernel_map_iso`,
  `SimpleGraph.srwKernel_markovChainLaw_hittingAfter_le_eq_of_iso`,
  `SimpleGraph.srwKernel_markovChainLaw_hittingAfter_ne_top_eq_of_iso`,
  `SimpleGraph.srwKernel_markovChainLaw_visitCount_eq_of_iso`: simple random walk on locally
  finite simple graphs, reversibility, irreducibility, and automorphism / vertex-transitivity
  invariance.
- `MeasureTheory.Measure.additiveWalk_map_add_left`,
  `MeasureTheory.Measure.markovChainLaw_dirac_additiveWalk_map_add_left`,
  `MeasureTheory.Measure.additiveWalk_pow_apply_singleton_self`,
  `MeasureTheory.Measure.additiveWalk_markovChainLaw_hittingAfter_le_eq`,
  `MeasureTheory.Measure.additiveWalk_markovChainLaw_hittingAfter_ne_top_eq`,
  `MeasureTheory.Measure.additiveWalk_markovChainLaw_visitCount_eq`: left-translation invariance of
  additive group random walks.
- `SimpleGraph.exists_nontrivial_srwKernel_witness`,
  `MeasureTheory.Measure.exists_nontrivial_additiveWalk_witness`: `[Nontrivial]` witnesses.

## References

* Kazuki Okamura, *Asymptotic estimates for multiple point ranges of transient random walks on
  graphs*, arXiv:2606.00648 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Finset

namespace Real

/-- Quadratic upper bound for `exp t - 1` when `t ≤ 1`: `exp t - 1 ≤ t + t ^ 2`. -/
theorem exp_sub_one_le_add_sq {t : ℝ} (ht : t ≤ 1) :
    Real.exp t - 1 ≤ t + t ^ 2 := by
  have hb := Real.exp_le_one_add_add_sq_div_of_le ht (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 3)
  have hden : (2 * (1 - (1 : ℝ) / 3)) = 4 / 3 := by norm_num
  rw [hden] at hb
  nlinarith [sq_nonneg t]

/-- Quadratic upper bound for `exp (-t) - 1` on `[0, ∞)`: `exp (-t) - 1 ≤ -t + t ^ 2 / 2`. -/
theorem exp_neg_sub_one_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) - 1 ≤ -t + t ^ 2 / 2 := by
  have hb := Real.exp_le_one_add_add_sq_div_two_of_nonpos (neg_nonpos.mpr ht)
  linarith [show (-t) ^ 2 = t ^ 2 by ring]

end Real

namespace ProbabilityTheory

/-! ### Bounded-variable Laplace and Chernoff bounds -/

section BoundedMGF

/-- Pointwise chord-convexity bound on `[0, c]`: for `x ∈ [0, c]` (`0 ≤ c`) and `t : ℝ`,
`c * exp (t * x) ≤ c + x * (exp (t * c) - 1)`. -/
theorem mul_exp_mul_le_add_mul_exp_sub_one {x c t : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ Set.Icc (0 : ℝ) c) :
    c * Real.exp (t * x) ≤ c + x * (Real.exp (t * c) - 1) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0
    simp
  · set u : ℝ := x / c
    have hu0 : 0 ≤ u := div_nonneg hx.1 hc_pos.le
    have hu1 : u ≤ 1 := (div_le_one hc_pos).mpr hx.2
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * c))
      (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have hmul : u * (t * c) = t * x := by
      simp only [u]
      field_simp [hc_pos.ne']
    rw [hmul] at hconv
    have hscaled := mul_le_mul_of_nonneg_left hconv hc_pos.le
    have hlin : c * (1 - u + u * Real.exp (t * c)) = c + x * (Real.exp (t * c) - 1) := by
      simp only [u]
      field_simp [hc_pos.ne']
      ring
    exact hscaled.trans_eq hlin

/-- Division form of the `[0, c]` pointwise chord-convexity bound when `0 < c`:
`exp (t * x) ≤ 1 + (exp (t * c) - 1) * x / c`. -/
theorem exp_mul_le_one_add_div_of_mem_Icc {x c t : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Icc (0 : ℝ) c) :
    Real.exp (t * x) ≤ 1 + (Real.exp (t * c) - 1) * x / c := by
  refine le_of_mul_le_mul_left ?_ hc
  calc
    c * Real.exp (t * x) ≤ c + x * (Real.exp (t * c) - 1) :=
      mul_exp_mul_le_add_mul_exp_sub_one hc.le hx
    _ = c * (1 + (Real.exp (t * c) - 1) * x / c) := by
      field_simp [hc.ne']

/-- Pointwise unit-interval chord-convexity bound: for `x ∈ [0, 1]` and `t : ℝ`,
`exp (t * x) ≤ 1 + x * (exp t - 1)`. -/
theorem exp_mul_le_one_add_mul_of_mem_Icc {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (t * x) ≤ 1 + x * (Real.exp t - 1) := by
  simpa [mul_one, div_one, mul_comm] using exp_mul_le_one_add_div_of_mem_Icc zero_lt_one hx

section ProbabilityMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- Division-free `[0, c]` Laplace bound on `(Ω, μ)`: if `X ω ∈ [0, c]` a.e. (`0 ≤ c`),
then for all `t : ℝ`, `c * ∫ ω, exp (t * X ω) ∂μ ≤ c + (exp (t * c) - 1) * ∫ ω, X ω ∂μ`. -/
theorem mul_integral_exp_mul_le (hX : AEMeasurable X μ) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) c) (t : ℝ) :
    c * ∫ ω, Real.exp (t * X ω) ∂μ ≤ c + (Real.exp (t * c) - 1) * ∫ ω, X ω ∂μ := by
  have hXi : Integrable X μ := Integrable.of_mem_Icc 0 c hX hb
  have hexp : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX hb
  have hpt : ∀ᵐ ω ∂μ, c * Real.exp (t * X ω) ≤ c + (Real.exp (t * c) - 1) * X ω :=
    hb.mono fun ω hω ↦ by
      simpa [mul_comm] using mul_exp_mul_le_add_mul_exp_sub_one (t := t) hc hω
  have hint_rhs : Integrable (fun ω ↦ c + (Real.exp (t * c) - 1) * X ω) μ :=
    (integrable_const c).add (hXi.const_mul (Real.exp (t * c) - 1))
  calc
    c * ∫ ω, Real.exp (t * X ω) ∂μ = ∫ ω, c * Real.exp (t * X ω) ∂μ :=
      (integral_const_mul c _).symm
    _ ≤ ∫ ω, (c + (Real.exp (t * c) - 1) * X ω) ∂μ :=
      integral_mono_ae (hexp.const_mul c) hint_rhs hpt
    _ = c + (Real.exp (t * c) - 1) * ∫ ω, X ω ∂μ := by
      rw [integral_add (integrable_const c) (hXi.const_mul _), integral_const_mul]
      simp

/-- `[0, c]` Laplace linear bound for `0 < c`:
`∫ ω, exp (t * X ω) ∂μ ≤ 1 + (exp (t * c) - 1) * (∫ ω, X ω ∂μ) / c`. -/
theorem integral_exp_mul_le_of_ae_mem_Icc (hX : AEMeasurable X μ) {c : ℝ} (hc : 0 < c)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) c) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤
      1 + (Real.exp (t * c) - 1) * (∫ ω, X ω ∂μ) / c := by
  refine le_of_mul_le_mul_left ?_ hc
  calc
    c * ∫ ω, Real.exp (t * X ω) ∂μ ≤ c + (Real.exp (t * c) - 1) * ∫ ω, X ω ∂μ :=
      mul_integral_exp_mul_le hX hc.le hb t
    _ = c * (1 + (Real.exp (t * c) - 1) * (∫ ω, X ω ∂μ) / c) := by
      field_simp [hc.ne']

/-- `[0, c]` Laplace exponential bound for `0 < c`:
`∫ ω, exp (t * X ω) ∂μ ≤ exp ((exp (t * c) - 1) * (∫ ω, X ω ∂μ) / c)`. -/
theorem integral_exp_mul_le_exp_of_ae_mem_Icc (hX : AEMeasurable X μ) {c : ℝ} (hc : 0 < c)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) c) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤
      Real.exp ((Real.exp (t * c) - 1) * (∫ ω, X ω ∂μ) / c) :=
  (integral_exp_mul_le_of_ae_mem_Icc hX hc hb t).trans
    (by linarith [Real.add_one_le_exp ((Real.exp (t * c) - 1) * (∫ ω, X ω ∂μ) / c)])

/-- Unit-interval specialization (`c = 1`) of the `[0, c]` linear Laplace bound. -/
theorem integral_exp_mul_le_one_add_of_ae_mem_Icc (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ 1 + (Real.exp t - 1) * ∫ ω, X ω ∂μ := by
  simpa using integral_exp_mul_le_of_ae_mem_Icc hX zero_lt_one hb t

/-- Unit-interval specialization (`c = 1`) of the `[0, c]` exponential Laplace bound. -/
theorem integral_exp_mul_le_exp_of_ae_mem_Icc_one (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp ((Real.exp t - 1) * ∫ ω, X ω ∂μ) := by
  simpa using integral_exp_mul_le_exp_of_ae_mem_Icc hX zero_lt_one hb t

private theorem integral_exp_zero_bound (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 0)
    (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ = 1 ∧ ∫ ω, X ω ∂μ = 0 := by
  have hX0 : X =ᵐ[μ] 0 := hb.mono fun ω hω ↦ le_antisymm hω.2 hω.1
  have hmean : ∫ ω, X ω ∂μ = 0 := by simpa using integral_congr_ae hX0
  have hexp1 : (fun ω ↦ Real.exp (t * X ω)) =ᵐ[μ] 1 :=
    hX0.mono fun ω hω ↦ by simp [hω]
  exact ⟨by simpa using integral_congr_ae hexp1, hmean⟩

/-- Quadratic upper-tilt Laplace bound for `[0, c]`-valued random variables: when `0 ≤ c` and
`t * c ≤ 1`, `∫ ω, exp (t * X ω) ∂μ ≤ exp ((t + c * t ^ 2) * ∫ ω, X ω ∂μ)`. -/
theorem integral_exp_mul_le_exp_quadratic (hX : AEMeasurable X μ) {c t : ℝ} (hc : 0 ≤ c)
    (htc : t * c ≤ 1) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) c) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp ((t + c * t ^ 2) * ∫ ω, X ω ∂μ) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨h1, h0⟩ := integral_exp_zero_bound hb t
    simp [h1, h0]
  · have hmean_nn : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg_of_ae (hb.mono fun _ hω ↦ hω.1)
    refine (integral_exp_mul_le_exp_of_ae_mem_Icc hX hc_pos hb t).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hq := Real.exp_sub_one_le_add_sq htc
    have hmul : (Real.exp (t * c) - 1) * (∫ ω, X ω ∂μ) / c ≤
        (t * c + (t * c) ^ 2) * (∫ ω, X ω ∂μ) / c := by
      gcongr
    have halg : (t * c + (t * c) ^ 2) * (∫ ω, X ω ∂μ) / c =
        (t + c * t ^ 2) * ∫ ω, X ω ∂μ := by
      field_simp [hc_pos.ne']
    exact hmul.trans_eq halg

/-- Quadratic lower-tilt Laplace bound for `[0, c]`-valued random variables: for all `0 ≤ c`
and `0 ≤ t`,
`∫ ω, exp (-t * X ω) ∂μ ≤ exp ((-t + c * t ^ 2 / 2) * ∫ ω, X ω ∂μ)`. -/
theorem integral_exp_neg_mul_le_exp_quadratic (hX : AEMeasurable X μ) {c t : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) c) :
    ∫ ω, Real.exp (-t * X ω) ∂μ ≤
      Real.exp ((-t + c * t ^ 2 / 2) * ∫ ω, X ω ∂μ) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨h1, h0⟩ := integral_exp_zero_bound hb (-t)
    rw [h1, h0]
    simp
  · have hmean_nn : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg_of_ae (hb.mono fun _ hω ↦ hω.1)
    refine (integral_exp_mul_le_exp_of_ae_mem_Icc hX hc_pos hb (-t)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hq : Real.exp (-t * c) - 1 ≤ -(t * c) + (t * c) ^ 2 / 2 := by
      simpa only [neg_mul] using Real.exp_neg_sub_one_le (mul_nonneg ht hc_pos.le)
    have hmul : (Real.exp (-t * c) - 1) * (∫ ω, X ω ∂μ) / c ≤
        (-(t * c) + (t * c) ^ 2 / 2) * (∫ ω, X ω ∂μ) / c := by
      gcongr
    have halg : (-(t * c) + (t * c) ^ 2 / 2) * (∫ ω, X ω ∂μ) / c =
        (-t + c * t ^ 2 / 2) * ∫ ω, X ω ∂μ := by
      field_simp [hc_pos.ne']
    exact hmul.trans_eq halg

/-- Quadratic Laplace upper bound for `|X| ≤ 1` random variables: if `|t| ≤ 1` and `|X ω| ≤ 1`
a.e., then `∫ ω, exp (t * X ω) ∂μ ≤ 1 + t * ∫ ω, X ω ∂μ + t ^ 2`. -/
theorem integral_exp_mul_le_one_add_sq_of_ae_abs_le_one (hX : AEMeasurable X μ) {t : ℝ}
    (ht : |t| ≤ 1) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ 1) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ 1 + t * ∫ ω, X ω ∂μ + t ^ 2 := by
  have hIcc : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-1 : ℝ) 1 := hb.mono fun _ hω ↦ abs_le.mp hω
  have hXi : Integrable X μ := Integrable.of_mem_Icc (-1) 1 hX hIcc
  have hexp : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX hIcc
  have hpt : ∀ᵐ ω ∂μ, Real.exp (t * X ω) ≤ 1 + t * X ω + t ^ 2 := by
    filter_upwards [hb] with ω hω
    have htx : t * X ω ≤ 1 := by
      calc
        t * X ω ≤ |t * X ω| := le_abs_self _
        _ = |t| * |X ω| := abs_mul t (X ω)
        _ ≤ 1 * 1 := mul_le_mul ht hω (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsq : (t * X ω) ^ 2 ≤ t ^ 2 := by
      have hx2 : X ω ^ 2 ≤ 1 := by nlinarith [abs_le.mp hω]
      nlinarith [sq_nonneg t]
    linarith [Real.exp_sub_one_le_add_sq htx]
  have hint_rhs : Integrable (fun ω ↦ 1 + t * X ω + t ^ 2) μ :=
    ((integrable_const (1 : ℝ)).add (hXi.const_mul t)).add (integrable_const (t ^ 2))
  calc
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ ∫ ω, (1 + t * X ω + t ^ 2) ∂μ :=
      integral_mono_ae hexp hint_rhs hpt
    _ = (∫ ω, (1 + t * X ω) ∂μ) + ∫ _ω, t ^ 2 ∂μ :=
      integral_add ((integrable_const _).add (hXi.const_mul t)) (integrable_const _)
    _ = ((∫ _ω, (1 : ℝ) ∂μ) + ∫ ω, t * X ω ∂μ) + ∫ _ω, t ^ 2 ∂μ := by
      rw [integral_add (integrable_const _) (hXi.const_mul t)]
    _ = 1 + t * ∫ ω, X ω ∂μ + t ^ 2 := by
      rw [integral_const_mul]
      simp

/-- Exponential quadratic Laplace upper bound for `|X| ≤ 1` random variables: if `|t| ≤ 1` and
`|X ω| ≤ 1` a.e., then `∫ ω, exp (t * X ω) ∂μ ≤ exp (t * ∫ ω, X ω ∂μ + t ^ 2)`. -/
theorem integral_exp_mul_le_exp_add_sq_of_ae_abs_le_one (hX : AEMeasurable X μ) {t : ℝ}
    (ht : |t| ≤ 1) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ 1) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (t * ∫ ω, X ω ∂μ + t ^ 2) :=
  (integral_exp_mul_le_one_add_sq_of_ae_abs_le_one hX ht hb).trans
    (by linarith [Real.add_one_le_exp (t * ∫ ω, X ω ∂μ + t ^ 2)])

end ProbabilityMeasure

/-- **Uniform bounded-RV Laplace bound**: for every `ε > 0`, there exists `θ > 0` (depending only
on `ε`) such that for every probability space `(Ω, μ)` and every `X : Ω → ℝ` with `|X| ≤ 1` a.e.,
`∫ ω, exp (θ * X ω) ∂μ ≤ 1 + θ * (∫ ω, X ω ∂μ + ε) ≤ exp (θ * (∫ ω, X ω ∂μ + ε))`. -/
theorem exists_pos_integral_exp_mul_le_of_ae_abs_le_one {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {X : Ω → ℝ}, AEMeasurable X μ → (∀ᵐ ω ∂μ, |X ω| ≤ 1) →
        ∫ ω, Real.exp (θ * X ω) ∂μ ≤ 1 + θ * (∫ ω, X ω ∂μ + ε) ∧
          1 + θ * (∫ ω, X ω ∂μ + ε) ≤ Real.exp (θ * (∫ ω, X ω ∂μ + ε)) := by
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun μ _ X hX hb ↦ ?_⟩
  set θ := min 1 ε
  have hθ0 : 0 ≤ θ := (lt_min zero_lt_one hε).le
  have hθ1 : |θ| ≤ 1 := by rw [abs_of_nonneg hθ0]; exact min_le_left 1 ε
  have hθsq : θ ^ 2 ≤ θ * ε := by nlinarith [min_le_right (1 : ℝ) ε]
  have h1 := integral_exp_mul_le_one_add_sq_of_ae_abs_le_one hX hθ1 hb
  exact ⟨by linarith, by linarith [Real.add_one_le_exp (θ * (∫ ω, X ω ∂μ + ε))]⟩

section ChernoffWrappers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Upper-tail Chernoff wrapper from an explicit MGF bound: if `0 ≤ t`, `exp (t * S)` is
integrable, and `∫ ω, exp (t * S ω) ∂μ ≤ B`, then `μ.real {ω | a ≤ S ω} ≤ B * exp (-t * a)`. -/
theorem measureReal_ge_le_mul_exp_neg {S : Ω → ℝ} {t a B : ℝ} (ht : 0 ≤ t)
    (hint : Integrable (fun ω ↦ Real.exp (t * S ω)) μ)
    (hmgf : ∫ ω, Real.exp (t * S ω) ∂μ ≤ B) :
    μ.real {ω | a ≤ S ω} ≤ B * Real.exp (-t * a) := by
  have h := (measure_ge_le_exp_mul_mgf a ht hint).trans
    (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
  simpa [mul_comm] using h

/-- Lower-tail Chernoff wrapper from a negative-tilt MGF bound: if `0 ≤ t`, `exp (-t * S)` is
integrable, and `∫ ω, exp (-t * S ω) ∂μ ≤ B`, then `μ.real {ω | S ω ≤ a} ≤ B * exp (t * a)`. -/
theorem measureReal_le_le_mul_exp {S : Ω → ℝ} {t a B : ℝ} (ht : 0 ≤ t)
    (hint : Integrable (fun ω ↦ Real.exp (-t * S ω)) μ)
    (hmgf : ∫ ω, Real.exp (-t * S ω) ∂μ ≤ B) :
    μ.real {ω | S ω ≤ a} ≤ B * Real.exp (t * a) := by
  have h := (measure_le_le_exp_mul_mgf a (neg_nonpos.mpr ht) hint).trans
    (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
  simpa [mul_comm, neg_neg] using h

end ChernoffWrappers

end BoundedMGF

end ProbabilityTheory

namespace MeasureTheory.Measure

/-! ### Markov chain block-shift exponential and tail bounds -/

section MarkovBlockChernoff

variable {α : Type*} [MeasurableSpace α]

/-- Deterministic prefix extension agreeing with `w : Fin (n + 1) → α` on coordinates `0..n`
and clamping later coordinates to `w n`. Needs no `Inhabited` instance on `α`. -/
private def extendPrefix (n : ℕ) (w : Fin (n + 1) → α) : ℕ → α :=
  fun j ↦ w ⟨min j n, Nat.lt_succ_iff.mpr (min_le_right j n)⟩

private theorem measurable_extendPrefix (n : ℕ) : Measurable (extendPrefix (α := α) n) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

omit [MeasurableSpace α] in
private theorem extendPrefix_eval_eq (n : ℕ) (ω : ℕ → α) {i : ℕ} (hi : i ≤ n) :
    extendPrefix n (fun j : Fin (n + 1) ↦ ω j.val) i = ω i := by
  simp [extendPrefix, min_eq_left hi]

/-- A measurable real function on `ℕ → α` that depends only on coordinates `0..n` is strongly
measurable with respect to `Filtration.piLE n`. -/
theorem stronglyMeasurable_piLE_of_eqOn_le {n : ℕ} {f : (ℕ → α) → ℝ} (hf : Measurable f)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ n, ω₁ i = ω₂ i) → f ω₁ = f ω₂) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ α) n] f := by
  have hfac : f = (f ∘ extendPrefix n) ∘ fun ω (j : Fin (n + 1)) ↦ ω j.val := by
    funext ω
    exact (hdep (extendPrefix n (fun j : Fin (n + 1) ↦ ω j.val)) ω
      fun i hi ↦ extendPrefix_eval_eq n ω hi).symm
  have hcomp : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) n] f := by
    rw [hfac, Filtration.piLE_eq_comap_prefix]
    exact (hf.comp (measurable_extendPrefix n)).comp (comap_measurable _)
  exact hcomp.stronglyMeasurable

private theorem integrable_exp_mul_sum_shift (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] {g : (ℕ → α) → ℝ} (hg : Measurable g)
    {a b : ℝ} (hb : ∀ ω, g ω ∈ Set.Icc a b) (t : ℝ) (φ : ℕ → ℕ) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ r ∈ Finset.range k, g ((shift α)^[φ r] ω)))
      (markovChainLaw ν κ) := by
  have hmeas : Measurable fun ω ↦ ∑ r ∈ Finset.range k, g ((shift α)^[φ r] ω) :=
    Finset.measurable_sum _ fun r _ ↦ hg.comp (measurable_shift_iterate (φ r))
  refine integrable_exp_mul_of_mem_Icc (a := (k : ℝ) * a) (b := (k : ℝ) * b)
    hmeas.aemeasurable (ae_of_all _ fun ω ↦ ⟨?_, ?_⟩)
  · calc
      ((k : ℝ) * a) = ∑ _r ∈ Finset.range k, a := by simp
      _ ≤ ∑ r ∈ Finset.range k, g ((shift α)^[φ r] ω) :=
        Finset.sum_le_sum fun r _ ↦ (hb _).1
  · calc
      ∑ r ∈ Finset.range k, g ((shift α)^[φ r] ω) ≤ ∑ _r ∈ Finset.range k, b :=
        Finset.sum_le_sum fun r _ ↦ (hb _).2
      _ = (k : ℝ) * b := by simp

omit [MeasurableSpace α] in
private theorem sum_shift_eq_sum_eval (g : (ℕ → α) → ℝ) (j s k : ℕ) (ω : ℕ → α) :
    ∑ r ∈ Finset.range k, g (fun i ↦ ω (j + r * s + i)) =
      ∑ r ∈ Finset.range k, g ((shift α)^[j + r * s] ω) := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  funext i
  simp [shift_iterate_apply, add_comm]

/-- **Iterated Markov block-shift MGF bound** with offset `j` and stride `s ≥ m`.
If `g : (ℕ → α) → ℝ` is measurable, bounded in `[a, b]`, depends only on coordinates `0..m`, and
satisfies `∀ x, ∫ ω, exp (t * g ω) ∂markovChainLaw (dirac x) κ ≤ C` (`0 ≤ C`), then for every
finite initial measure `ν` and every `k : ℕ`,
`∫ ω, exp (t * ∑ r ∈ range k, g ((shift α)^[j + r * s] ω)) ∂markovChainLaw ν κ ≤
  ν.real Set.univ * C ^ k`. -/
theorem integral_exp_mul_sum_shift_le_of_le (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] {m : ℕ} (j : ℕ) {s : ℕ} (hms : m ≤ s)
    {g : (ℕ → α) → ℝ} (hg : Measurable g) {a b : ℝ} (hb : ∀ ω, g ω ∈ Set.Icc a b)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ m, ω₁ i = ω₂ i) → g ω₁ = g ω₂)
    {t C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ x : α, ∫ ω, Real.exp (t * g ω) ∂markovChainLaw (Measure.dirac x) κ ≤ C)
    (k : ℕ) :
    ∫ ω, Real.exp (t * ∑ r ∈ Finset.range k, g ((shift α)^[j + r * s] ω))
        ∂markovChainLaw ν κ ≤
      ν.real Set.univ * C ^ k := by
  set P := markovChainLaw ν κ
  let F : ℕ → (ℕ → α) → ℝ := fun n ω ↦
    Real.exp (t * ∑ r ∈ Finset.range n, g ((shift α)^[j + r * s] ω))
  have hF_nonneg : ∀ n ω, 0 ≤ F n ω := fun n ω ↦ (Real.exp_pos _).le
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    ((Finset.measurable_sum _ fun r _ ↦
      hg.comp (measurable_shift_iterate (j + r * s))).const_mul t).exp
  have hF_int : ∀ n, Integrable (F n) P := fun n ↦
    integrable_exp_mul_sum_shift ν κ hg hb t (fun r ↦ j + r * s) n
  have hG_int (d : ℕ) :
      Integrable (fun ω ↦ Real.exp (t * g ω))
        (markovChainLaw ((κ ^ d : Kernel α α) ∘ₘ ν) κ) :=
    integrable_exp_mul_of_mem_Icc hg.aemeasurable (ae_of_all _ fun ω ↦ hb ω)
  have hstep_rec (n : ℕ) : ∫ ω, F (n + 1) ω ∂P ≤ C * ∫ ω, F n ω ∂P := by
    set d := j + n * s
    have hsplit : F (n + 1) = F n * fun ω ↦ Real.exp (t * g ((shift α)^[d] ω)) := by
      funext ω
      simp [F, d, Finset.sum_range_succ, mul_add, Real.exp_add]
    have hFn_sm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ α) d] (F n) := by
      refine stronglyMeasurable_piLE_of_eqOn_le (hF_meas n) fun ω₁ ω₂ hω ↦ ?_
      dsimp only [F]
      congr 2
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrn : r + 1 ≤ n := Finset.mem_range.mp hr
      refine hdep _ _ fun i hi ↦ ?_
      simp only [shift_iterate_apply]
      refine hω (i + (j + r * s)) ?_
      have hrs : r * s + s ≤ n * s := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right s hrn
      omega
    have hshift_int : Integrable (fun ω ↦ Real.exp (t * g ((shift α)^[d] ω))) P := by
      have hlaw : P.map (shift α)^[d] = markovChainLaw ((κ ^ d : Kernel α α) ∘ₘ ν) κ :=
        markovChainLaw_map_shift_iterate ν κ d
      have hG' := hG_int d
      rw [← hlaw] at hG'
      exact (integrable_map_measure hG'.1 (measurable_shift_iterate d).aemeasurable).1 hG'
    have hcond_shift := condExp_shift_iterate_markovChainLaw ν κ d (hG_int d)
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := Filtration.piLE d) hFn_sm
      (hsplit ▸ hF_int (n + 1)) hshift_int
    have hcond_ae : P[F (n + 1) | Filtration.piLE d] =ᵐ[P] fun ω ↦
        F n ω * ∫ y, Real.exp (t * g y) ∂markovChainLaw (Measure.dirac (ω d)) κ := by
      rw [hsplit]
      filter_upwards [hpull, hcond_shift] with ω h1 h2
      rw [h1]
      exact congrArg (F n ω * ·) h2
    have hbd_ae : P[F (n + 1) | Filtration.piLE d] ≤ᵐ[P] fun ω ↦ C * F n ω := by
      filter_upwards [hcond_ae] with ω hω
      rw [hω, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hstep (ω d)) (hF_nonneg n ω)
    have hint_bd : Integrable (fun ω ↦ C * F n ω) P := (hF_int n).const_mul C
    calc
      ∫ ω, F (n + 1) ω ∂P = ∫ ω, P[F (n + 1) | Filtration.piLE d] ω ∂P :=
        (integral_condExp (Filtration.le _ d)).symm
      _ ≤ ∫ ω, C * F n ω ∂P := integral_mono_ae integrable_condExp hint_bd hbd_ae
      _ = C * ∫ ω, F n ω ∂P := integral_const_mul C _
  induction k with
  | zero =>
    have huniv : P Set.univ = ν Set.univ := by
      have hmap : P.map (fun ω ↦ ω 0) = ν := markovChainLaw_map_eval_zero ν κ
      have hev := congrArg (fun m : Measure α ↦ m Set.univ) hmap
      rwa [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ] at hev
    simp [measureReal_def, huniv]
  | succ k ih =>
    calc
      ∫ ω, F (k + 1) ω ∂P ≤ C * ∫ ω, F k ω ∂P := hstep_rec k
      _ ≤ C * (ν.real Set.univ * C ^ k) := mul_le_mul_of_nonneg_left ih hC
      _ = ν.real Set.univ * C ^ (k + 1) := by ring

/-- **Iterated Markov block-shift MGF bound** started from `x : α` with stride `m`: if
`g : (ℕ → α) → ℝ` is measurable, bounded in `[0, M]`, depends only on coordinates `0..m`, and
satisfies `∀ y, ∫ ω, exp (t * g ω) ∂markovChainLaw (dirac y) κ ≤ C` (`0 ≤ C`), then
`∫ ω, exp (t * ∑ r ∈ range k, g (fun i ↦ ω (r * m + i))) ∂markovChainLaw (dirac x) κ ≤ C ^ k`. -/
theorem integral_exp_mul_sum_block_le (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (m : ℕ)
    {g : (ℕ → α) → ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hgM : ∃ M, ∀ ω, g ω ≤ M)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ m, ω₁ i = ω₂ i) → g ω₁ = g ω₂)
    {t C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ y : α, ∫ ω, Real.exp (t * g ω) ∂markovChainLaw (Measure.dirac y) κ ≤ C)
    (k : ℕ) :
    ∫ ω, Real.exp (t * ∑ r ∈ Finset.range k, g (fun i ↦ ω (r * m + i)))
        ∂markovChainLaw (Measure.dirac x) κ ≤
      C ^ k := by
  obtain ⟨M, hM⟩ := hgM
  have hmgf := integral_exp_mul_sum_shift_le_of_le (Measure.dirac x) κ 0 (le_rfl : m ≤ m) hg
    (fun ω ↦ ⟨hg0 ω, hM ω⟩) hdep hC hstep k
  simp only [zero_add, measureReal_def, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem, Set.mem_univ, Pi.one_apply, ENNReal.toReal_one, one_mul] at hmgf
  have hsum : ∀ ω : ℕ → α, (∑ r ∈ Finset.range k, g (fun i ↦ ω (r * m + i))) =
      ∑ r ∈ Finset.range k, g ((shift α)^[r * m] ω) := fun ω ↦ by
    simpa only [zero_add] using sum_shift_eq_sum_eval g 0 m k ω
  simp_rw [hsum]
  exact hmgf

/-- **Upper-tail Markov block-sum Chernoff inequality** (offset `j` and stride `s ≥ m`): if
`0 ≤ t`, `0 ≤ C`, and `∀ y, ∫ ω, exp (t * g ω) ∂markovChainLaw (dirac y) κ ≤ C`, then
`(markovChainLaw (dirac x) κ).real {ω | a ≤ ∑ r ∈ range k, g (fun i ↦ ω (j + r * s + i))} ≤
  C ^ k * exp (-t * a)`. -/
theorem measureReal_sum_shift_ge_le (κ : Kernel α α) [IsMarkovKernel κ] (x : α) {m : ℕ}
    (j : ℕ) {s : ℕ} (hms : m ≤ s) {g : (ℕ → α) → ℝ} (hg : Measurable g) {l u : ℝ}
    (hb : ∀ ω, g ω ∈ Set.Icc l u)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ m, ω₁ i = ω₂ i) → g ω₁ = g ω₂)
    {t C a : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hstep : ∀ y : α, ∫ ω, Real.exp (t * g ω) ∂markovChainLaw (Measure.dirac y) κ ≤ C)
    (k : ℕ) :
    (markovChainLaw (Measure.dirac x) κ).real
        {ω | a ≤ ∑ r ∈ Finset.range k, g (fun i ↦ ω (j + r * s + i))} ≤
      C ^ k * Real.exp (-t * a) := by
  have hint := integrable_exp_mul_sum_shift (Measure.dirac x) κ hg hb t (fun r ↦ j + r * s) k
  have hmgf := integral_exp_mul_sum_shift_le_of_le (Measure.dirac x) κ j hms hg hb hdep hC hstep k
  simp only [measureReal_def, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem,
    Set.mem_univ, Pi.one_apply, ENNReal.toReal_one, one_mul] at hmgf
  simp_rw [sum_shift_eq_sum_eval g j s k]
  exact ProbabilityTheory.measureReal_ge_le_mul_exp_neg ht hint hmgf

/-- **Upper-tail Markov block-sum Chernoff inequality** at stride `m` and offset `0`. -/
theorem measureReal_sum_block_ge_le (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (m : ℕ)
    {g : (ℕ → α) → ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hgM : ∃ M, ∀ ω, g ω ≤ M)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ m, ω₁ i = ω₂ i) → g ω₁ = g ω₂)
    {t C a : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hstep : ∀ y : α, ∫ ω, Real.exp (t * g ω) ∂markovChainLaw (Measure.dirac y) κ ≤ C)
    (k : ℕ) :
    (markovChainLaw (Measure.dirac x) κ).real
        {ω | a ≤ ∑ r ∈ Finset.range k, g (fun i ↦ ω (r * m + i))} ≤
      C ^ k * Real.exp (-t * a) := by
  obtain ⟨M, hM⟩ := hgM
  simpa only [zero_add] using measureReal_sum_shift_ge_le κ x 0 (le_rfl : m ≤ m) hg
    (fun ω ↦ ⟨hg0 ω, hM ω⟩) hdep ht hC hstep (a := a) k

/-- **Lower-tail Markov block-sum Chernoff inequality** (offset `j` and stride `s ≥ m`,
nonnegative rate `0 ≤ t` with `-t` tilt): if `0 ≤ t`, `0 ≤ C`, and
`∀ y, ∫ ω, exp (-t * g ω) ∂markovChainLaw (dirac y) κ ≤ C`, then
`(markovChainLaw (dirac x) κ).real {ω | ∑ r ∈ range k, g (fun i ↦ ω (j + r * s + i)) ≤ a} ≤
  C ^ k * exp (t * a)`. -/
theorem measureReal_sum_shift_le_le (κ : Kernel α α) [IsMarkovKernel κ] (x : α) {m : ℕ}
    (j : ℕ) {s : ℕ} (hms : m ≤ s) {g : (ℕ → α) → ℝ} (hg : Measurable g) {l u : ℝ}
    (hb : ∀ ω, g ω ∈ Set.Icc l u)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ m, ω₁ i = ω₂ i) → g ω₁ = g ω₂)
    {t C a : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hstep : ∀ y : α, ∫ ω, Real.exp (-t * g ω) ∂markovChainLaw (Measure.dirac y) κ ≤ C)
    (k : ℕ) :
    (markovChainLaw (Measure.dirac x) κ).real
        {ω | ∑ r ∈ Finset.range k, g (fun i ↦ ω (j + r * s + i)) ≤ a} ≤
      C ^ k * Real.exp (t * a) := by
  have hint := integrable_exp_mul_sum_shift (Measure.dirac x) κ hg hb (-t) (fun r ↦ j + r * s) k
  have hmgf := integral_exp_mul_sum_shift_le_of_le (Measure.dirac x) κ j hms hg hb hdep hC hstep k
  simp only [measureReal_def, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem,
    Set.mem_univ, Pi.one_apply, ENNReal.toReal_one, one_mul] at hmgf
  simp_rw [sum_shift_eq_sum_eval g j s k]
  exact ProbabilityTheory.measureReal_le_le_mul_exp ht hint hmgf

/-- **Lower-tail Markov block-sum Chernoff inequality** at stride `m` and offset `0` (with
nonnegative rate `0 ≤ t` and `-t` tilt). -/
theorem measureReal_sum_block_le_le (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (m : ℕ)
    {g : (ℕ → α) → ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hgM : ∃ M, ∀ ω, g ω ≤ M)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ m, ω₁ i = ω₂ i) → g ω₁ = g ω₂)
    {t C a : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hstep : ∀ y : α, ∫ ω, Real.exp (-t * g ω) ∂markovChainLaw (Measure.dirac y) κ ≤ C)
    (k : ℕ) :
    (markovChainLaw (Measure.dirac x) κ).real
        {ω | ∑ r ∈ Finset.range k, g (fun i ↦ ω (r * m + i)) ≤ a} ≤
      C ^ k * Real.exp (t * a) := by
  obtain ⟨M, hM⟩ := hgM
  simpa only [zero_add] using measureReal_sum_shift_le_le κ x 0 (le_rfl : m ≤ m) hg
    (fun ω ↦ ⟨hg0 ω, hM ω⟩) hdep ht hC hstep (a := a) k

/-- **Lower-tail Markov block-sum Chernoff inequality** for nonpositive tilt `t ≤ 0` (offset `j`
and stride `s ≥ m`). -/
theorem measureReal_sum_shift_le_le_of_nonpos (κ : Kernel α α) [IsMarkovKernel κ] (x : α)
    {m : ℕ} (j : ℕ) {s : ℕ} (hms : m ≤ s) {g : (ℕ → α) → ℝ} (hg : Measurable g) {l u : ℝ}
    (hb : ∀ ω, g ω ∈ Set.Icc l u)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ m, ω₁ i = ω₂ i) → g ω₁ = g ω₂)
    {t C a : ℝ} (ht : t ≤ 0) (hC : 0 ≤ C)
    (hstep : ∀ y : α, ∫ ω, Real.exp (t * g ω) ∂markovChainLaw (Measure.dirac y) κ ≤ C)
    (k : ℕ) :
    (markovChainLaw (Measure.dirac x) κ).real
        {ω | ∑ r ∈ Finset.range k, g (fun i ↦ ω (j + r * s + i)) ≤ a} ≤
      C ^ k * Real.exp (-t * a) := by
  simpa only [neg_neg] using
    measureReal_sum_shift_le_le κ x j hms hg hb hdep (neg_nonneg.mpr ht) hC
      (by simpa only [neg_neg] using hstep) (a := a) k

/-- **Lower-tail Markov block-sum Chernoff inequality** at stride `m` and offset `0` for
nonpositive tilt `t ≤ 0`. -/
theorem measureReal_sum_block_le_le_of_nonpos (κ : Kernel α α) [IsMarkovKernel κ] (x : α)
    (m : ℕ) {g : (ℕ → α) → ℝ} (hg : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgM : ∃ M, ∀ ω, g ω ≤ M)
    (hdep : ∀ ω₁ ω₂ : ℕ → α, (∀ i ≤ m, ω₁ i = ω₂ i) → g ω₁ = g ω₂)
    {t C a : ℝ} (ht : t ≤ 0) (hC : 0 ≤ C)
    (hstep : ∀ y : α, ∫ ω, Real.exp (t * g ω) ∂markovChainLaw (Measure.dirac y) κ ≤ C)
    (k : ℕ) :
    (markovChainLaw (Measure.dirac x) κ).real
        {ω | ∑ r ∈ Finset.range k, g (fun i ↦ ω (r * m + i)) ≤ a} ≤
      C ^ k * Real.exp (-t * a) := by
  obtain ⟨M, hM⟩ := hgM
  simpa only [zero_add] using measureReal_sum_shift_le_le_of_nonpos κ x 0 (le_rfl : m ≤ m) hg
    (fun ω ↦ ⟨hg0 ω, hM ω⟩) hdep ht hC hstep (a := a) k

end MarkovBlockChernoff

section PathSymmetryHelpers

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem pow_apply_singleton_eq_of_map [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {κ₁ : Kernel α α} {κ₂ : Kernel β β} [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] {u : α → β} (hu_meas : Measurable u) (hu_inj : Function.Injective u)
    {x y : α} {n : ℕ}
    (hmap : (markovChainLaw (Measure.dirac x) κ₁).map (fun ω k ↦ u (ω k)) =
      markovChainLaw (Measure.dirac (u x)) κ₂) :
    (κ₂ ^ n) (u x) {u y} = (κ₁ ^ n) x {y} := by
  have hlaw1 : (κ₁ ^ n) x {y} = markovChainLaw (Measure.dirac x) κ₁ {ω | ω n = y} := by
    rw [markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
  have hlaw2 : (κ₂ ^ n) (u x) {u y} =
      markovChainLaw (Measure.dirac (u x)) κ₂ {ω | ω n = u y} := by
    rw [markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
  have hpi : Measurable (fun (ω : ℕ → α) (k : ℕ) ↦ u (ω k)) :=
    measurable_pi_iff.mpr fun k ↦ hu_meas.comp (measurable_pi_apply k)
  have hset : MeasurableSet {ω' : ℕ → β | ω' n = u y} :=
    (measurableSet_singleton (u y)).preimage (measurable_pi_apply n)
  rw [hlaw1, hlaw2, ← hmap, Measure.map_apply hpi hset]
  congr 1
  ext ω
  simp [hu_inj.eq_iff]

private theorem hittingAfter_le_eq_of_map [MeasurableSingletonClass β]
    {P₁ : Measure (ℕ → α)} {P₂ : Measure (ℕ → β)} {u : α → β} (hu_meas : Measurable u)
    (hu_inj : Function.Injective u) (hmap : P₁.map (fun ω n ↦ u (ω n)) = P₂)
    (x : α) (k : ℕ) (m : WithTop ℕ) :
    P₂ {ω | Function.hittingAfter ω {u x} k ≤ m} =
      P₁ {ω | Function.hittingAfter ω {x} k ≤ m} := by
  have hpi : Measurable (fun (ω : ℕ → α) (n : ℕ) ↦ u (ω n)) :=
    measurable_pi_iff.mpr fun n ↦ hu_meas.comp (measurable_pi_apply n)
  have hmeas : MeasurableSet
      {ω' : ℕ → β | Function.hittingAfter ω' {u x} k ≤ m} :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := k)
      (measurableSet_singleton (u x))).measurable' measurableSet_Iic
  rw [← hmap, Measure.map_apply hpi hmeas]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  induction m using WithTop.recTopCoe with
  | top => simp
  | coe n => simp only [Function.hittingAfter_le_iff, Set.mem_singleton_iff, hu_inj.eq_iff]

private theorem hittingAfter_ne_top_eq_of_map [MeasurableSingletonClass β]
    {P₁ : Measure (ℕ → α)} {P₂ : Measure (ℕ → β)} {u : α → β} (hu_meas : Measurable u)
    (hu_inj : Function.Injective u) (hmap : P₁.map (fun ω n ↦ u (ω n)) = P₂)
    (x : α) (k : ℕ) :
    P₂ {ω | Function.hittingAfter ω {u x} k ≠ ⊤} =
      P₁ {ω | Function.hittingAfter ω {x} k ≠ ⊤} := by
  have hpi : Measurable (fun (ω : ℕ → α) (n : ℕ) ↦ u (ω n)) :=
    measurable_pi_iff.mpr fun n ↦ hu_meas.comp (measurable_pi_apply n)
  have hmeas := measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton (u x)) k
  rw [← hmap, Measure.map_apply hpi hmeas]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, Function.hittingAfter_eq_top_iff,
    Set.mem_singleton_iff, hu_inj.eq_iff]

private theorem visitCount_eq_of_map [MeasurableSingletonClass β]
    {P₁ : Measure (ℕ → α)} {P₂ : Measure (ℕ → β)} {u : α → β} (hu_meas : Measurable u)
    (hu_inj : Function.Injective u) (hmap : P₁.map (fun ω n ↦ u (ω n)) = P₂)
    (x : α) (n c : ℕ) :
    P₂ {ω | visitCount ω (u x) n = c} = P₁ {ω | visitCount ω x n = c} := by
  have hpi : Measurable (fun (ω : ℕ → α) (j : ℕ) ↦ u (ω j)) :=
    measurable_pi_iff.mpr fun j ↦ hu_meas.comp (measurable_pi_apply j)
  have hmeas : MeasurableSet {ω' : ℕ → β | visitCount ω' (u x) n = c} :=
    (measurable_visitCount (u x) n (measurableSet_singleton (u x))) (measurableSet_singleton c)
  rw [← hmap, Measure.map_apply hpi hmeas]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  classical
  have hvc : visitCount (fun j ↦ u (ω j)) (u x) n = visitCount ω x n := by
    simp only [visitCount_eq_count, Nat.count_eq_card_filter_range]
    congr 1
    ext j
    simp [hu_inj.eq_iff]
  rw [hvc]

end PathSymmetryHelpers

end MeasureTheory.Measure

/-! ### Simple random walk on locally finite simple graphs -/

namespace SimpleGraph

section SRW

variable {α : Type*} (G : SimpleGraph α) [G.LocallyFinite]

/-- The uniform neighbor probability mass function at vertex `x` for a locally finite simple
graph `G` with no isolated vertices (`∀ v, 0 < G.degree v`). -/
def srwPMF (hdeg : ∀ v, 0 < G.degree v) (x : α) : PMF α :=
  PMF.ofFinset
    (fun y ↦ by classical exact if G.Adj x y then ((G.degree x : ℝ≥0∞))⁻¹ else 0)
    (G.neighborFinset x)
    (by
      classical
      have hpos : G.degree x ≠ 0 := (hdeg x).ne'
      calc
        ∑ y ∈ G.neighborFinset x,
            (if G.Adj x y then ((G.degree x : ℝ≥0∞))⁻¹ else 0)
          = ∑ _y ∈ G.neighborFinset x, ((G.degree x : ℝ≥0∞))⁻¹ :=
            Finset.sum_congr rfl fun y hy ↦ ite_eq_left ((G.mem_neighborFinset x y).mp hy)
        _ = (G.degree x : ℝ≥0∞) * ((G.degree x : ℝ≥0∞))⁻¹ := by
            simp [G.card_neighborFinset_eq_degree]
        _ = 1 := ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _))
    (fun y hy ↦ by
      classical
      exact ite_eq_right fun hadj ↦ hy ((G.mem_neighborFinset x y).mpr hadj))

/-- Definitional evaluation of `SimpleGraph.srwPMF` at any pair of vertices. -/
theorem srwPMF_apply (hdeg : ∀ v, 0 < G.degree v) (x y : α) :
    G.srwPMF hdeg x y =
      by classical exact if G.Adj x y then ((G.degree x : ℝ≥0∞))⁻¹ else 0 := by
  classical
  change PMF.ofFinset _ _ _ _ y = _
  simp only [PMF.ofFinset_apply]

/-- Evaluation of `SimpleGraph.srwPMF` along an edge `G.Adj x y`. -/
@[simp]
theorem srwPMF_apply_of_adj (hdeg : ∀ v, 0 < G.degree v) {x y : α} (hxy : G.Adj x y) :
    G.srwPMF hdeg x y = ((G.degree x : ℝ≥0∞))⁻¹ := by
  classical
  rw [srwPMF_apply, ite_eq_left hxy]

/-- Evaluation of `SimpleGraph.srwPMF` at a non-adjacent pair of vertices. -/
@[simp]
theorem srwPMF_apply_of_not_adj (hdeg : ∀ v, 0 < G.degree v) {x y : α} (hxy : ¬ G.Adj x y) :
    G.srwPMF hdeg x y = 0 := by
  classical
  rw [srwPMF_apply, ite_eq_right hxy]

section Kernel

variable [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

/-- The simple random walk transition kernel on a locally finite countable simple graph `G`
with positive vertex degrees. -/
def srwKernel (hdeg : ∀ v, 0 < G.degree v) : Kernel α α :=
  Kernel.ofPMF (G.srwPMF hdeg)

/-- Definitional unfolding of `SimpleGraph.srwKernel`. -/
theorem srwKernel_def (hdeg : ∀ v, 0 < G.degree v) :
    G.srwKernel hdeg = Kernel.ofPMF (G.srwPMF hdeg) := rfl

/-- `SimpleGraph.srwKernel` is a Markov kernel. -/
instance instIsMarkovKernelSrwKernel (hdeg : ∀ v, 0 < G.degree v) :
    IsMarkovKernel (G.srwKernel hdeg) := by
  rw [srwKernel_def]
  infer_instance

/-- Singleton evaluation of `SimpleGraph.srwKernel`. -/
@[simp]
theorem srwKernel_apply_singleton (hdeg : ∀ v, 0 < G.degree v) (x y : α) :
    G.srwKernel hdeg x {y} = G.srwPMF hdeg x y := by
  rw [srwKernel_def, Kernel.ofPMF_apply_singleton]

/-- Singleton transition mass along an edge of `G`. -/
theorem srwKernel_apply_singleton_of_adj (hdeg : ∀ v, 0 < G.degree v) {x y : α}
    (hxy : G.Adj x y) :
    G.srwKernel hdeg x {y} = ((G.degree x : ℝ≥0∞))⁻¹ := by
  simp [hxy]

/-- Singleton transition mass for a non-adjacent pair of vertices is `0`. -/
theorem srwKernel_apply_singleton_of_not_adj (hdeg : ∀ v, 0 < G.degree v) {x y : α}
    (hxy : ¬ G.Adj x y) :
    G.srwKernel hdeg x {y} = 0 := by
  simp [hxy]

omit [Countable α] [MeasurableSingletonClass α] in
/-- The degree measure on vertices of a locally finite graph: `π {x} = G.degree x`. -/
def degreeMeasure : Measure α :=
  Measure.count.withDensity (fun x ↦ (G.degree x : ℝ≥0∞))

omit [Countable α] [MeasurableSingletonClass α] in
/-- Definitional unfolding of `SimpleGraph.degreeMeasure`. -/
theorem degreeMeasure_def :
    G.degreeMeasure = Measure.count.withDensity (fun x ↦ (G.degree x : ℝ≥0∞)) := rfl

omit [Countable α] in
/-- Singleton evaluation of `SimpleGraph.degreeMeasure`. -/
@[simp]
theorem degreeMeasure_singleton (x : α) :
    G.degreeMeasure {x} = (G.degree x : ℝ≥0∞) := by
  rw [degreeMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton _ x, Measure.count_singleton, mul_one]

/-- **Detailed balance of simple random walk**: `G.srwKernel` is reversible with respect to
`G.degreeMeasure`. -/
theorem isReversible_srwKernel_degreeMeasure (hdeg : ∀ v, 0 < G.degree v) :
    (G.srwKernel hdeg).IsReversible G.degreeMeasure := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  by_cases hxy : G.Adj x y
  · have hdx : (G.degree x : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg x).ne'
    have hdy : (G.degree y : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg y).ne'
    rw [degreeMeasure_singleton, degreeMeasure_singleton,
      srwKernel_apply_singleton_of_adj G hdeg hxy,
      srwKernel_apply_singleton_of_adj G hdeg hxy.symm,
      ENNReal.mul_inv_cancel hdx (ENNReal.natCast_ne_top _),
      ENNReal.mul_inv_cancel hdy (ENNReal.natCast_ne_top _)]
  · have hyx : ¬ G.Adj y x := fun h ↦ hxy h.symm
    simp [hxy, hyx]

/-- **Stationarity of the degree measure** under `G.srwKernel`. -/
theorem invariant_srwKernel_degreeMeasure (hdeg : ∀ v, 0 < G.degree v) :
    (G.srwKernel hdeg).Invariant G.degreeMeasure :=
  (G.isReversible_srwKernel_degreeMeasure hdeg).invariant

/-- Every graph-reachable pair of vertices has positive transition reachability under
`G.srwKernel`. -/
theorem srwKernel_reaches_of_reachable (hdeg : ∀ v, 0 < G.degree v) {x y : α}
    (hxy : G.Reachable x y) :
    (G.srwKernel hdeg).Reaches x y := by
  obtain ⟨w⟩ := hxy
  induction w with
  | nil => exact Kernel.Reaches.refl _
  | @cons u v z hadj _ ih =>
    have hstep : 0 < G.srwKernel hdeg u {v} := by
      rw [srwKernel_apply_singleton_of_adj G hdeg hadj, ENNReal.inv_pos]
      exact ENNReal.natCast_ne_top _
    exact (Kernel.reaches_of_pos hstep).trans ih

/-- **Irreducibility of simple random walk**: if `G` is preconnected with positive degrees, then
`G.srwKernel` is irreducible with respect to `Measure.count`. -/
theorem isIrreducible_count_srwKernel_of_preconnected (hdeg : ∀ v, 0 < G.degree v)
    (hconn : G.Preconnected) :
    Kernel.IsIrreducible Measure.count (G.srwKernel hdeg) :=
  Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦
    G.srwKernel_reaches_of_reachable hdeg (hconn x y)

/-- On any nontrivial connected locally finite graph, every vertex has positive degree and the
simple random walk is irreducible with respect to `Measure.count`. -/
theorem isIrreducible_count_srwKernel [Nontrivial α] (hconn : G.Connected) :
    Kernel.IsIrreducible Measure.count
      (G.srwKernel (fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v)) :=
  G.isIrreducible_count_srwKernel_of_preconnected _ hconn.preconnected

end Kernel

section AutomorphismInvariance

variable [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
variable {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
variable {G₁ : SimpleGraph α} [G₁.LocallyFinite] {G₂ : SimpleGraph β} [G₂.LocallyFinite]

/-- A graph isomorphism maps one-step transition laws of `srwKernel` to those of the target
graph. -/
theorem srwKernel_map_iso (hdeg₁ : ∀ v, 0 < G₁.degree v) (hdeg₂ : ∀ v, 0 < G₂.degree v)
    (φ : G₁ ≃g G₂) (x : α) :
    (G₁.srwKernel hdeg₁ x).map φ = G₂.srwKernel hdeg₂ (φ x) := by
  apply Measure.ext_of_singleton
  intro y
  have hmeas : Measurable (φ : α → β) := measurable_of_countable _
  rw [Measure.map_apply hmeas (measurableSet_singleton y)]
  have hpre : (φ : α → β) ⁻¹' {y} = {φ.symm y} := by
    ext z
    simp [RelIso.eq_symm_apply]
  rw [hpre, srwKernel_apply_singleton, srwKernel_apply_singleton, srwPMF_apply, srwPMF_apply]
  have hadj : G₁.Adj x (φ.symm y) ↔ G₂.Adj (φ x) y := by
    simpa [RelIso.apply_symm_apply] using (φ.map_adj_iff (v := x) (w := φ.symm y)).symm
  have hdeg_eq : G₂.degree (φ x) = G₁.degree x := φ.degree_eq x
  classical
  by_cases h : G₁.Adj x (φ.symm y)
  · have h' : G₂.Adj (φ x) y := hadj.mp h
    simp [h, h', hdeg_eq]
  · have h' : ¬ G₂.Adj (φ x) y := fun hh ↦ h (hadj.mpr hh)
    simp [h, h']

/-- A graph isomorphism pushes forward `markovChainLaw (dirac x) (G₁.srwKernel)` to
`markovChainLaw (dirac (φ x)) (G₂.srwKernel)`. -/
theorem markovChainLaw_dirac_srwKernel_map_iso (hdeg₁ : ∀ v, 0 < G₁.degree v)
    (hdeg₂ : ∀ v, 0 < G₂.degree v) (φ : G₁ ≃g G₂) (x : α) :
    (markovChainLaw (Measure.dirac x) (G₁.srwKernel hdeg₁)).map (fun ω n ↦ φ (ω n)) =
      markovChainLaw (Measure.dirac (φ x)) (G₂.srwKernel hdeg₂) := by
  have hmeas : Measurable (φ : α → β) := measurable_of_countable _
  simpa [Measure.map_dirac' hmeas] using
    Measure.markovChainLaw_map_comp (Measure.dirac x) (G₁.srwKernel hdeg₁)
      (G₂.srwKernel hdeg₂) hmeas (srwKernel_map_iso hdeg₁ hdeg₂ φ)

/-- A graph isomorphism preserves `n`-step transition probabilities of `srwKernel`. -/
theorem srwKernel_pow_apply_singleton_iso (hdeg₁ : ∀ v, 0 < G₁.degree v)
    (hdeg₂ : ∀ v, 0 < G₂.degree v) (φ : G₁ ≃g G₂) (n : ℕ) (x y : α) :
    (G₂.srwKernel hdeg₂ ^ n) (φ x) {φ y} = (G₁.srwKernel hdeg₁ ^ n) x {y} :=
  Measure.pow_apply_singleton_eq_of_map (measurable_of_countable _) φ.injective
    (markovChainLaw_dirac_srwKernel_map_iso hdeg₁ hdeg₂ φ x)

/-- A graph isomorphism preserves `hittingAfter ≤ m` distributions for `srwKernel`. -/
theorem srwKernel_markovChainLaw_hittingAfter_le_eq_of_iso (hdeg₁ : ∀ v, 0 < G₁.degree v)
    (hdeg₂ : ∀ v, 0 < G₂.degree v) (φ : G₁ ≃g G₂) (x₀ x : α) (k : ℕ) (m : WithTop ℕ) :
    markovChainLaw (Measure.dirac (φ x₀)) (G₂.srwKernel hdeg₂)
        {ω | Function.hittingAfter ω {φ x} k ≤ m} =
      markovChainLaw (Measure.dirac x₀) (G₁.srwKernel hdeg₁)
        {ω | Function.hittingAfter ω {x} k ≤ m} :=
  Measure.hittingAfter_le_eq_of_map (measurable_of_countable _) φ.injective
    (markovChainLaw_dirac_srwKernel_map_iso hdeg₁ hdeg₂ φ x₀) x k m

/-- A graph isomorphism preserves `hittingAfter ≠ ⊤` probabilities (including return
probabilities) for `srwKernel`. -/
theorem srwKernel_markovChainLaw_hittingAfter_ne_top_eq_of_iso (hdeg₁ : ∀ v, 0 < G₁.degree v)
    (hdeg₂ : ∀ v, 0 < G₂.degree v) (φ : G₁ ≃g G₂) (x₀ x : α) (k : ℕ) :
    markovChainLaw (Measure.dirac (φ x₀)) (G₂.srwKernel hdeg₂)
        {ω | Function.hittingAfter ω {φ x} k ≠ ⊤} =
      markovChainLaw (Measure.dirac x₀) (G₁.srwKernel hdeg₁)
        {ω | Function.hittingAfter ω {x} k ≠ ⊤} :=
  Measure.hittingAfter_ne_top_eq_of_map (measurable_of_countable _) φ.injective
    (markovChainLaw_dirac_srwKernel_map_iso hdeg₁ hdeg₂ φ x₀) x k

/-- A graph isomorphism preserves `visitCount` laws for `srwKernel`. -/
theorem srwKernel_markovChainLaw_visitCount_eq_of_iso (hdeg₁ : ∀ v, 0 < G₁.degree v)
    (hdeg₂ : ∀ v, 0 < G₂.degree v) (φ : G₁ ≃g G₂) (x₀ x : α) (n c : ℕ) :
    markovChainLaw (Measure.dirac (φ x₀)) (G₂.srwKernel hdeg₂)
        {ω | visitCount ω (φ x) n = c} =
      markovChainLaw (Measure.dirac x₀) (G₁.srwKernel hdeg₁)
        {ω | visitCount ω x n = c} :=
  Measure.visitCount_eq_of_map (measurable_of_countable _) φ.injective
    (markovChainLaw_dirac_srwKernel_map_iso hdeg₁ hdeg₂ φ x₀) x n c

/-- On a vertex-transitive locally finite graph, the `n`-step return probability
`(G.srwKernel ^ n) x {x}` is independent of `x`. -/
theorem srwKernel_pow_apply_singleton_self_eq (hdeg : ∀ v, 0 < G.degree v)
    (htrans : ∀ x y : α, ∃ φ : G ≃g G, φ x = y) (n : ℕ) (x y : α) :
    (G.srwKernel hdeg ^ n) x {x} = (G.srwKernel hdeg ^ n) y {y} := by
  obtain ⟨φ, rfl⟩ := htrans x y
  exact (srwKernel_pow_apply_singleton_iso hdeg hdeg φ n x x).symm

/-- On a vertex-transitive locally finite graph, the return-time distribution
`ℙ_x (T_x⁺ ≤ m)` is independent of `x`. -/
theorem srwKernel_markovChainLaw_hittingAfter_le_eq (hdeg : ∀ v, 0 < G.degree v)
    (htrans : ∀ x y : α, ∃ φ : G ≃g G, φ x = y) (k : ℕ) (m : WithTop ℕ) (x y : α) :
    markovChainLaw (Measure.dirac x) (G.srwKernel hdeg)
        {ω | Function.hittingAfter ω {x} k ≤ m} =
      markovChainLaw (Measure.dirac y) (G.srwKernel hdeg)
        {ω | Function.hittingAfter ω {y} k ≤ m} := by
  obtain ⟨φ, rfl⟩ := htrans x y
  exact (srwKernel_markovChainLaw_hittingAfter_le_eq_of_iso hdeg hdeg φ x x k m).symm

/-- On a vertex-transitive locally finite graph, the return probability `ℙ_x (T_x⁺ < ∞)` is
independent of `x`. -/
theorem srwKernel_markovChainLaw_hittingAfter_ne_top_eq (hdeg : ∀ v, 0 < G.degree v)
    (htrans : ∀ x y : α, ∃ φ : G ≃g G, φ x = y) (k : ℕ) (x y : α) :
    markovChainLaw (Measure.dirac x) (G.srwKernel hdeg)
        {ω | Function.hittingAfter ω {x} k ≠ ⊤} =
      markovChainLaw (Measure.dirac y) (G.srwKernel hdeg)
        {ω | Function.hittingAfter ω {y} k ≠ ⊤} := by
  obtain ⟨φ, rfl⟩ := htrans x y
  exact (srwKernel_markovChainLaw_hittingAfter_ne_top_eq_of_iso hdeg hdeg φ x x k).symm

/-- On a vertex-transitive locally finite graph, the self-visit count distribution
`ℙ_x (visitCount ω x n = c)` is independent of `x`. -/
theorem srwKernel_markovChainLaw_visitCount_eq (hdeg : ∀ v, 0 < G.degree v)
    (htrans : ∀ x y : α, ∃ φ : G ≃g G, φ x = y) (n c : ℕ) (x y : α) :
    markovChainLaw (Measure.dirac x) (G.srwKernel hdeg) {ω | visitCount ω x n = c} =
      markovChainLaw (Measure.dirac y) (G.srwKernel hdeg) {ω | visitCount ω y n = c} := by
  obtain ⟨φ, rfl⟩ := htrans x y
  exact (srwKernel_markovChainLaw_visitCount_eq_of_iso hdeg hdeg φ x x n c).symm

end AutomorphismInvariance

end SRW

end SimpleGraph

/-! ### Translation invariance for group random walks -/

namespace MeasureTheory.Measure

section AdditiveWalkTranslation

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

/-- Left translation commutes with one transition step of `Measure.additiveWalk μ`. -/
theorem additiveWalk_map_add_left (μ : Measure α) [SFinite μ] (y x : α) :
    (additiveWalk μ x).map (fun z ↦ y + z) = additiveWalk μ (y + x) := by
  rw [additiveWalk_apply, additiveWalk_apply, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext b
  simp [add_assoc]

/-- Left translation by `y` sends the path law of `additiveWalk μ` started at `x` to the path
law started at `y + x`. -/
theorem markovChainLaw_dirac_additiveWalk_map_add_left (μ : Measure α) [IsProbabilityMeasure μ]
    (y x : α) :
    (markovChainLaw (Measure.dirac x) (additiveWalk μ)).map (fun ω n ↦ y + ω n) =
      markovChainLaw (Measure.dirac (y + x)) (additiveWalk μ) := by
  have hmeas : Measurable (fun z : α ↦ y + z) := measurable_const_add y
  simpa [Measure.map_dirac' hmeas] using
    markovChainLaw_map_comp (Measure.dirac x) (additiveWalk μ) (additiveWalk μ) hmeas
      (additiveWalk_map_add_left μ y)

section AddGroup

variable {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
  [AddGroup G] [MeasurableAdd₂ G]

/-- On an additive group, `n`-step return probabilities of `additiveWalk μ` are independent of
the starting state. -/
theorem additiveWalk_pow_apply_singleton_self (μ : Measure G) [IsProbabilityMeasure μ]
    (n : ℕ) (x y : G) :
    (additiveWalk μ ^ n) x {x} = (additiveWalk μ ^ n) y {y} := by
  simpa [sub_add_cancel] using
    (pow_apply_singleton_eq_of_map (measurable_const_add (y - x)) (add_right_injective (y - x))
      (markovChainLaw_dirac_additiveWalk_map_add_left μ (y - x) x) (y := x) (n := n)).symm

/-- On an additive group, `hittingAfter ≤ m` return-time distributions of `additiveWalk μ` are
spatially constant. -/
theorem additiveWalk_markovChainLaw_hittingAfter_le_eq (μ : Measure G) [IsProbabilityMeasure μ]
    (k : ℕ) (m : WithTop ℕ) (x y : G) :
    markovChainLaw (Measure.dirac x) (additiveWalk μ)
        {ω | Function.hittingAfter ω {x} k ≤ m} =
      markovChainLaw (Measure.dirac y) (additiveWalk μ)
        {ω | Function.hittingAfter ω {y} k ≤ m} := by
  simpa [sub_add_cancel] using
    (hittingAfter_le_eq_of_map (measurable_const_add (y - x)) (add_right_injective (y - x))
      (markovChainLaw_dirac_additiveWalk_map_add_left μ (y - x) x) x k m).symm

/-- On an additive group, return probabilities `ℙ_x (T_x⁺ < ∞)` of `additiveWalk μ` are
spatially constant. -/
theorem additiveWalk_markovChainLaw_hittingAfter_ne_top_eq (μ : Measure G)
    [IsProbabilityMeasure μ] (k : ℕ) (x y : G) :
    markovChainLaw (Measure.dirac x) (additiveWalk μ)
        {ω | Function.hittingAfter ω {x} k ≠ ⊤} =
      markovChainLaw (Measure.dirac y) (additiveWalk μ)
        {ω | Function.hittingAfter ω {y} k ≠ ⊤} := by
  simpa [sub_add_cancel] using
    (hittingAfter_ne_top_eq_of_map (measurable_const_add (y - x)) (add_right_injective (y - x))
      (markovChainLaw_dirac_additiveWalk_map_add_left μ (y - x) x) x k).symm

/-- On an additive group, `visitCount` laws of `additiveWalk μ` are spatially constant. -/
theorem additiveWalk_markovChainLaw_visitCount_eq (μ : Measure G) [IsProbabilityMeasure μ]
    (n c : ℕ) (x y : G) :
    markovChainLaw (Measure.dirac x) (additiveWalk μ) {ω | visitCount ω x n = c} =
      markovChainLaw (Measure.dirac y) (additiveWalk μ) {ω | visitCount ω y n = c} := by
  simpa [sub_add_cancel] using
    (visitCount_eq_of_map (measurable_const_add (y - x)) (add_right_injective (y - x))
      (markovChainLaw_dirac_additiveWalk_map_add_left μ (y - x) x) x n c).symm

end AddGroup

end AdditiveWalkTranslation

end MeasureTheory.Measure

/-! ### Non-vacuity witnesses -/

section Witnesses

namespace SimpleGraph

/-- Concrete `[Nontrivial]` witness: the simple random walk on `completeGraph Bool` (`K₂`) is
reversible with respect to `degreeMeasure`, irreducible with respect to `Measure.count`, and
vertex-transitive with spatially constant `1`-step transition mass `1`. -/
theorem exists_nontrivial_srwKernel_witness :
    ∃ (G : SimpleGraph Bool) (_ : G.LocallyFinite) (hdeg : ∀ b : Bool, 0 < G.degree b),
      (G.srwKernel hdeg).IsReversible G.degreeMeasure ∧
        Kernel.IsIrreducible Measure.count (G.srwKernel hdeg) ∧
        (∀ x y : Bool, ∃ φ : G ≃g G, φ x = y) ∧
        (G.srwKernel hdeg true {false} = 1 ∧ G.srwKernel hdeg false {true} = 1) := by
  refine ⟨completeGraph Bool, inferInstance, fun b ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact preconnected_top.degree_pos_of_nontrivial b
  · exact (completeGraph Bool).isReversible_srwKernel_degreeMeasure _
  · exact (completeGraph Bool).isIrreducible_count_srwKernel connected_top
  · intro x y
    refine ⟨Iso.completeGraph (Equiv.swap x y), ?_⟩
    change (Equiv.swap x y) x = y
    simp
  · have hdt : (completeGraph Bool).degree true = 1 := by simp [complete_graph_degree]
    have hdf : (completeGraph Bool).degree false = 1 := by simp [complete_graph_degree]
    constructor
    · rw [srwKernel_apply_singleton_of_adj _ _ (by simp), hdt]
      simp
    · rw [srwKernel_apply_singleton_of_adj _ _ (by simp), hdf]
      simp

end SimpleGraph

namespace MeasureTheory.Measure

/-- Concrete `[Nontrivial]` witness on `ℤ`: the additive walk with increment `dirac (1 : ℤ)` has
spatially constant `n`-step return probabilities and `hittingAfter` return-time laws, with
nontrivial translation equivariance. -/
theorem exists_nontrivial_additiveWalk_witness :
    ∃ (μ : Measure ℤ) (_ : IsProbabilityMeasure μ),
      (∀ (n : ℕ) (x y : ℤ), (additiveWalk μ ^ n) x {x} = (additiveWalk μ ^ n) y {y}) ∧
        (∀ (k : ℕ) (m : WithTop ℕ) (x y : ℤ),
          markovChainLaw (Measure.dirac x) (additiveWalk μ)
              {ω | Function.hittingAfter ω {x} k ≤ m} =
            markovChainLaw (Measure.dirac y) (additiveWalk μ)
              {ω | Function.hittingAfter ω {y} k ≤ m}) ∧
        (additiveWalk μ (0 : ℤ) {1} = 1) := by
  refine ⟨Measure.dirac (1 : ℤ), inferInstance, ?_, ?_, ?_⟩
  · exact additiveWalk_pow_apply_singleton_self (Measure.dirac (1 : ℤ))
  · exact additiveWalk_markovChainLaw_hittingAfter_le_eq (Measure.dirac (1 : ℤ))
  · rw [additiveWalk_apply, Measure.map_dirac' (measurable_const_add (0 : ℤ))]
    simp

end MeasureTheory.Measure

end Witnesses
