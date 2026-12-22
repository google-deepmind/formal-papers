module

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Multiplicative Chernoff Bounds for Bounded and Binomial Sums

This module develops uncentered chord-convexity moment-generating bounds on `[0, 1]` across all
real tilts `t : ℝ`, multiplicative upper- and lower-tail Chernoff inequalities for finite sums of
mutually independent `[0, 1]`-valued random variables via `ProbabilityTheory.bennettRate` and
rational/quadratic relaxations, specializations to native (`Bin(n, p)`) and real-cast
(`Bin(ℝ, n, p)`) binomial laws and Bernoulli product spaces, and strict hierarchy witnesses:

- **Unit-interval convexity & single-variable MGF bounds**:
  `exp (t * x) ≤ 1 + x * (exp t - 1) ≤ exp (x * (exp t - 1))` for all `x ∈ [0, 1]` and `t : ℝ`,
  and `mgf X μ t ≤ 1 + μ[X] * (exp t - 1) ≤ exp (μ[X] * (exp t - 1))` on any probability space.
- **Multiplicative Chernoff bounds for independent `[0, 1]` sums** (`m = ∑ i ∈ s, μ[X i]`):
  MGF majorant `mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ exp (m * (exp t - 1))` across `ℝ`, upper-tail
  bounds `exp (-m * bennettRate δ) ≤ exp (-m * δ ^ 2 / (2 + 2 * δ / 3))` (`0 ≤ δ`) and
  `exp (-m * δ ^ 2 / 3)` (`δ ∈ [0, 1]`), and lower-tail bounds `exp (-m * bennettRate (-δ))`
  (`δ ∈ [0, 1)`), `exp (-m)` at threshold `0`, and `exp (-m * δ ^ 2 / 2)` for all `0 ≤ δ`.
- **Binomial & Bernoulli product specializations**: Bernoulli singleton masses, product-space
  independence/marginals/sum/expectation on `Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)`,
  unconditional cumulative mass sum formula for `Bin(n, p)`, and MGF/Chernoff bounds for
  `Bin(n, p)`, `HasLaw X Bin(n, p) P`, and `HasLaw Y Bin(ℝ, n, p) P`.
- **Strict rate hierarchy & `Bin(2, 1/2)` witness**: strict bound `u ^ 2 / 2 < bennettRate (-u)`
  on `(0, 1)`, strict exponential hierarchies on both tails, and `[Nontrivial]` two-trial fair
  binomial witness on `Bin(2, 1/2)` and `Fin 2 → ℕ`.

## Main declarations

- `ProbabilityTheory.exp_mul_le_one_add_mul_exp_sub_one`,
  `ProbabilityTheory.exp_mul_le_exp_mul_exp_sub_one`,
  `ProbabilityTheory.mgf_le_one_add_integral_mul_exp_sub_one`,
  `ProbabilityTheory.mgf_le_exp_integral_mul_exp_sub_one`: unit-interval MGF bounds across `ℝ`.
- `ProbabilityTheory.iIndepFun.integrable_exp_mul_sum_of_ae_mem_Icc`,
  `ProbabilityTheory.iIndepFun.mgf_sum_le_exp_mul_exp_sub_one`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_one_add_mul_le_exp_bennettRate`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_one_add_mul_le_exp`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_one_add_mul_le_exp_div_three`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_one_sub_mul_le_exp_bennettRate`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_zero_le_exp_neg`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_one_sub_mul_le_exp`: multiplicative Chernoff
  inequalities for mutually independent `[0, 1]` sums.
- `ProbabilityTheory.measureReal_eq_one_of_hasLaw_bernoulliMeasure`,
  `ProbabilityTheory.measureReal_eq_zero_of_hasLaw_bernoulliMeasure`,
  `ProbabilityTheory.iIndepFun_eval_pi_bernoulliMeasure`,
  `ProbabilityTheory.hasLaw_eval_pi_bernoulliMeasure`,
  `ProbabilityTheory.hasLaw_sum_pi_bernoulliMeasure`,
  `ProbabilityTheory.integral_natCast_sum_pi_bernoulliMeasure`,
  `ProbabilityTheory.binomial_real_Iic_eq_sum`,
  `ProbabilityTheory.measureReal_le_eq_sum_of_hasLaw_binomial`: Bernoulli product-space helpers and
  binomial cumulative mass sum formulas.
- `ProbabilityTheory.mgf_id_map_cast_binomial_le_exp`,
  `ProbabilityTheory.mgf_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.integrable_exp_mul_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.mgf_le_exp_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial`: binomial MGF and
  multiplicative Chernoff bounds.
- `ProbabilityTheory.sq_div_two_lt_bennettRate_neg`,
  `ProbabilityTheory.exp_neg_mul_bennettRate_lt_exp_neg_mul_div`,
  `ProbabilityTheory.exp_neg_mul_div_lt_exp_neg_mul_div_three`,
  `ProbabilityTheory.exp_neg_mul_bennettRate_neg_lt_exp_neg_mul_sq_div_two`,
  `ProbabilityTheory.exists_nontrivial_binomial_multiplicative_chernoff_witness`: strict rate
  comparisons and symmetric two-trial binomial non-vacuity witness.
- `PaperLib.ProbabilityTheory.measureReal_abs_sum_sub_ge_le_two_mul_exp_div_three`,
  `PaperLib.ProbabilityTheory.measureReal_sum_ge_le_exp_neg_of_seven_mul_le`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_ge_le_two_mul_exp_div_three_of_hasLaw_binomial`,
  `PaperLib.ProbabilityTheory.measureReal_ge_le_exp_neg_of_seven_mul_le_of_hasLaw_binomial`,
  `PaperLib.ProbabilityTheory.measureReal_abs_sub_ge_le_two_mul_exp_sq_div_three_of_hasLaw_binomial`
  : two-sided `α ∈ [0, 3 / 2]` and `7 E X` large-deviation multiplicative Chernoff bounds for
  independent `[0, 1]` sums and binomial laws.

## References

* W. T. Gowers, O. Janzer, *Improved bounds for the Erdős-Rogers function*, arXiv:1804.11302
  (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Real Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace ProbabilityTheory

/-! ### Unit-interval convex exponential and single-variable MGF bounds -/

section UnitIntervalMGF

/-- **Pointwise unit-interval chord bound**: by convexity of `Real.exp`, for every `x ∈ [0, 1]`
and every tilt `t : ℝ` (both nonnegative and nonpositive), `exp (t * x) ≤ 1 + x * (exp t - 1)`. -/
theorem exp_mul_le_one_add_mul_exp_sub_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * x) ≤ 1 + x * (Real.exp t - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  calc
    Real.exp (t * x) = Real.exp (x * t) := by rw [mul_comm]
    _ ≤ 1 - x + x * Real.exp t := hconv
    _ = 1 + x * (Real.exp t - 1) := by ring

/-- **Pointwise unit-interval exponential majorant**: for every `x ∈ [0, 1]` and every `t : ℝ`,
`exp (t * x) ≤ exp (x * (exp t - 1))`. -/
theorem exp_mul_le_exp_mul_exp_sub_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * x) ≤ Real.exp (x * (Real.exp t - 1)) :=
  (exp_mul_le_one_add_mul_exp_sub_one hx t).trans
    (by linarith [Real.add_one_le_exp (x * (Real.exp t - 1))])

section SingleVariable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- **Single-variable linear MGF bound on `[0, 1]`**: if `X` is a.e. measurable on a probability
space `(Ω, μ)` with `X ω ∈ [0, 1]` a.e., then for all `t : ℝ` (with integrability given by
`ProbabilityTheory.integrable_exp_mul_of_mem_Icc`), `mgf X μ t ≤ 1 + μ[X] * (exp t - 1)`. -/
theorem mgf_le_one_add_integral_mul_exp_sub_one (hX : AEMeasurable X μ)
    (h01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf X μ t ≤ 1 + μ[X] * (Real.exp t - 1) := by
  have hXi : Integrable X μ := Integrable.of_mem_Icc 0 1 hX h01
  have hpt : ∀ᵐ ω ∂μ, Real.exp (t * X ω) ≤ 1 + X ω * (Real.exp t - 1) :=
    h01.mono fun _ hω ↦ exp_mul_le_one_add_mul_exp_sub_one hω t
  have hint_rhs : Integrable (fun ω ↦ 1 + X ω * (Real.exp t - 1)) μ :=
    (integrable_const 1).add (hXi.mul_const (Real.exp t - 1))
  calc
    mgf X μ t ≤ ∫ ω, (1 + X ω * (Real.exp t - 1)) ∂μ :=
      integral_mono_ae (integrable_exp_mul_of_mem_Icc hX h01) hint_rhs hpt
    _ = 1 + μ[X] * (Real.exp t - 1) := by
      rw [integral_add (integrable_const 1) (hXi.mul_const _), integral_mul_const]
      simp

/-- **Single-variable Poissonian MGF bound on `[0, 1]`**: if `X` is a.e. measurable on a
probability space `(Ω, μ)` with `X ω ∈ [0, 1]` a.e., then `mgf X μ t ≤ exp (μ[X] * (exp t - 1))`
for all `t : ℝ`. -/
theorem mgf_le_exp_integral_mul_exp_sub_one (hX : AEMeasurable X μ)
    (h01 : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf X μ t ≤ Real.exp (μ[X] * (Real.exp t - 1)) :=
  (mgf_le_one_add_integral_mul_exp_sub_one hX h01 t).trans
    (by linarith [Real.add_one_le_exp (μ[X] * (Real.exp t - 1))])

end SingleVariable

end UnitIntervalMGF

/-! ### Multiplicative Chernoff bounds for mutually independent `[0, 1]` sums -/

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

private lemma sum_integral_nonneg_of_ae_mem_Icc {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ i ∈ s, μ[X i] :=
  Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)

/-- **Exponential integrability of independent `[0, 1]` sums across `ℝ`**: if `(X i)` is mutually
independent on `(Ω, μ)` and each `X i` (`i ∈ s`) is a.e. measurable with values in `[0, 1]` a.e.,
then `ω ↦ exp (t * ∑ i ∈ s, X i ω)` is `μ`-integrable for every `t : ℝ`. -/
theorem integrable_exp_mul_sum_of_ae_mem_Icc (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  exact h_indep.integrable_exp_mul_fun_sum fun i hi ↦
    integrable_exp_mul_of_mem_Icc (hX i hi) (h01 i hi)

/-- **Poissonian MGF bound for independent `[0, 1]` sums**: if `(X i)` is mutually independent on
`(Ω, μ)` and for each `i ∈ s`, `X i` is a.e. measurable with `X i ω ∈ [0, 1]` a.e., then for all
`t : ℝ`, `mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ exp ((∑ i ∈ s, μ[X i]) * (exp t - 1))`. -/
theorem mgf_sum_le_exp_mul_exp_sub_one (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤
      Real.exp ((∑ i ∈ s, μ[X i]) * (Real.exp t - 1)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rw [h_indep.mgf_sum_of_aemeasurable hX, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _i _hi ↦ mgf_nonneg) fun i hi ↦
    mgf_le_exp_integral_mul_exp_sub_one (hX i hi) (h01 i hi) t

/-- **Upper-tail Bennett-rate multiplicative Chernoff bound**: for mutually independent `[0, 1]`
variables `(X i)_{i ∈ s}` with total expectation `m = ∑ i ∈ s, μ[X i] ≥ 0` (including `m = 0`) and
every `δ ≥ 0`, `μ.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} ≤ exp (-m * bennettRate δ)`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_bennettRate (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * bennettRate δ) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have h1d : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  calc
    μ.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ((1 + δ) * m)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf ((1 + δ) * m) ht
          (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 t)
    _ ≤ Real.exp (-t * ((1 + δ) * m)) * Real.exp (m * (Real.exp t - 1)) := by
        gcongr; exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hX h01 t
    _ = Real.exp (-m * bennettRate δ) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; rw [Real.exp_log h1d, bennettRate_def]; ring

/-- **Upper-tail rational multiplicative Chernoff bound**: for mutually independent `[0, 1]`
variables `(X i)_{i ∈ s}` and every `δ ≥ 0`,
`μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
  exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate hX h01 hδ).trans ?_
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  have hrate := mul_le_mul_of_nonneg_left (bernstein_rate_le_bennettRate hδ) hm
  have halg : m * (δ ^ 2 / (2 * (1 + δ / 3))) = m * δ ^ 2 / (2 + 2 * δ / 3) := by
    have hden1 : (2 * (1 + δ / 3) : ℝ) ≠ 0 := by positivity
    have hden2 : (2 + 2 * δ / 3 : ℝ) ≠ 0 := by positivity
    field_simp [hden1, hden2]
  rw [halg] at hrate
  refine Real.exp_le_exp.mpr ?_
  have hneg : -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  linarith

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound**: for mutually independent `[0, 1]`
variables `(X i)_{i ∈ s}` and every `δ ∈ [0, 1]`,
`μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
  exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / 3)`. -/
theorem measureReal_sum_ge_one_add_mul_le_exp_div_three (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | (1 + δ) * (∑ i ∈ s, μ[X i]) ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / 3) := by
  refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hδ0).trans ?_
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  have hdiv : m * δ ^ 2 / 3 ≤ m * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  have h2 : -(m * δ ^ 2 / 3) = -m * δ ^ 2 / 3 := by ring
  linarith

/-- **Lower-tail Bennett-rate multiplicative Chernoff bound**: for mutually independent `[0, 1]`
variables `(X i)_{i ∈ s}` and every `δ ∈ [0, 1)`,
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
  exp (-(∑ i ∈ s, μ[X i]) * bennettRate (-δ))`. -/
theorem measureReal_sum_le_one_sub_mul_le_exp_bennettRate (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * bennettRate (-δ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  set t : ℝ := Real.log (1 - δ)
  have ht : t ≤ 0 := Real.log_nonpos h1d.le (by linarith)
  calc
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m}
      ≤ Real.exp (-t * ((1 - δ) * m)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_le_le_exp_mul_mgf ((1 - δ) * m) ht
          (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 t)
    _ ≤ Real.exp (-t * ((1 - δ) * m)) * Real.exp (m * (Real.exp t - 1)) := by
        gcongr; exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hX h01 t
    _ = Real.exp (-m * bennettRate (-δ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]
        have harg : 1 + -δ = 1 - δ := (sub_eq_add_neg 1 δ).symm
        rw [Real.exp_log h1d, bennettRate_def (-δ), harg]; ring

/-- **Zero-hit lower-tail bound**: for mutually independent `[0, 1]` variables `(X i)_{i ∈ s}`,
`μ.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ exp (-(∑ i ∈ s, μ[X i]))`. -/
theorem measureReal_sum_le_zero_le_exp_neg (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ Real.exp (-(∑ i ∈ s, μ[X i])) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hstep : ∀ k : ℕ,
      μ.real {ω | ∑ i ∈ s, X i ω ≤ 0} ≤ Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := fun k ↦ by
    have hk : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
    calc
      μ.real {ω | ∑ i ∈ s, X i ω ≤ 0}
        ≤ Real.exp (-(-(k : ℝ)) * 0) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ (-(k : ℝ)) :=
          measure_le_le_exp_mul_mgf 0 hk
            (h_indep.integrable_exp_mul_sum_of_ae_mem_Icc hX h01 (-(k : ℝ)))
      _ ≤ 1 * Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := by
          rw [mul_zero, Real.exp_zero]; gcongr
          exact h_indep.mgf_sum_le_exp_mul_exp_sub_one hX h01 (-(k : ℝ))
      _ = Real.exp (m * (Real.exp (-(k : ℝ)) - 1)) := one_mul _
  have hexp0 : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlin : Filter.Tendsto (fun k : ℕ ↦ m * (Real.exp (-(k : ℝ)) - 1))
      Filter.atTop (nhds (-m)) := by
    have h := (hexp0.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul m
    rwa [show m * ((0 : ℝ) - 1) = -m by ring] at h
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp hlin)
    (Filter.Eventually.of_forall hstep)

/-- **Universal quadratic lower-tail multiplicative Chernoff bound**: for mutually independent
`[0, 1]` variables `(X i)_{i ∈ s}` and *every* `δ ≥ 0` (without restricting `δ ≤ 1`),
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
  exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / 2)`. -/
theorem measureReal_sum_le_one_sub_mul_le_exp (h_indep : iIndepFun X μ)
    {s : Finset ι} {δ : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * (∑ i ∈ s, μ[X i])} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) * δ ^ 2 / 2) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m := sum_integral_nonneg_of_ae_mem_Icc h01
  rcases lt_trichotomy δ 1 with hδ_lt | rfl | hδ_gt
  · refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate hX h01 hδ hδ_lt).trans ?_
    have hrate := mul_le_mul_of_nonneg_left (sq_div_two_le_bennettRate_neg hδ hδ_lt) hm
    refine Real.exp_le_exp.mpr ?_
    have halg : -(m * (δ ^ 2 / 2)) = -m * δ ^ 2 / 2 := by ring
    linarith
  · simp only [sub_self, zero_mul, one_pow, mul_one]
    exact (h_indep.measureReal_sum_le_zero_le_exp_neg hX h01).trans
      (Real.exp_le_exp.mpr (by linarith))
  · rcases hm.eq_or_lt with hm0 | hm_pos
    · rw [← hm0]
      simp only [mul_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
      exact measureReal_le_one
    · have hneg : (1 - δ) * m < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hδ_gt) hm_pos
      have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ ∑ i ∈ s, X i ω := by
        filter_upwards [(Filter.eventually_all_finset s).2 h01] with ω hω
        exact Finset.sum_nonneg fun i hi ↦ (hω i hi).1
      have hnull : μ {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_nn)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le

end iIndepFun

/-! ### Bernoulli product-space helpers and binomial specializations -/

section BernoulliAndBinomial

/-- A native Bernoulli random variable `X` with law `Ber((1 : ℕ), 0, p)` takes value `1` with
probability `p`. -/
theorem measureReal_eq_one_of_hasLaw_bernoulliMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℕ), 0, p) P) :
    P.real {ω | X ω = 1} = (p : ℝ) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ k = 1) (measurableSet_singleton 1)]
  change Ber((1 : ℕ), 0, p).real ({1} : Set ℕ) = (p : ℝ)
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)

/-- A native Bernoulli random variable `X` with law `Ber((1 : ℕ), 0, p)` takes value `0` with
probability `1 - p`. -/
theorem measureReal_eq_zero_of_hasLaw_bernoulliMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℕ), 0, p) P) :
    P.real {ω | X ω = 0} = 1 - (p : ℝ) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
  change Ber((1 : ℕ), 0, p).real ({0} : Set ℕ) = 1 - (p : ℝ)
  exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl

/-- On `ι → ℕ` equipped with `Measure.pi fun _ ↦ Ber((1 : ℕ), 0, p)`, the coordinate evaluations
`(i, ω) ↦ ω i` are mutually independent. -/
theorem iIndepFun_eval_pi_bernoulliMeasure (ι : Type*) [Fintype ι] (p : unitInterval) :
    iIndepFun (fun (i : ι) (ω : ι → ℕ) ↦ ω i) (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  iIndepFun_pi fun _ ↦ aemeasurable_id

/-- On `Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)`, each coordinate `ω ↦ ω i` has law
`Ber((1 : ℕ), 0, p)`. -/
theorem hasLaw_eval_pi_bernoulliMeasure {ι : Type*} [Fintype ι] (p : unitInterval) (i : ι) :
    HasLaw (fun ω : ι → ℕ ↦ ω i) Ber((1 : ℕ), 0, p)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  (measurePreserving_eval (fun _ : ι ↦ Ber((1 : ℕ), 0, p)) i).hasLaw

/-- On `Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)`, `ω ↦ ∑ i : ι, ω i` has law
`Bin(Fintype.card ι, p)`. -/
theorem hasLaw_sum_pi_bernoulliMeasure (ι : Type*) [Fintype ι] (p : unitInterval) :
    HasLaw (fun ω : ι → ℕ ↦ ∑ i : ι, ω i) Bin(Fintype.card ι, p)
      (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) :=
  TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_eval_pi_bernoulliMeasure ι p) (hasLaw_eval_pi_bernoulliMeasure p)

/-- The expectation of `((∑ i : ι, ω i : ℕ) : ℝ)` under
`Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)` equals `p * Fintype.card ι`. -/
theorem integral_natCast_sum_pi_bernoulliMeasure (ι : Type*) [Fintype ι] (p : unitInterval) :
    ∫ ω, ((∑ i : ι, ω i : ℕ) : ℝ) ∂(Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, p)) =
      (p : ℝ) * Fintype.card ι := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, Fintype.card ι, p) Bin(Fintype.card ι, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact integral_of_hasLaw_binomial (hcast.fun_comp (hasLaw_sum_pi_bernoulliMeasure ι p))

/-- **Unconditional cumulative mass sum formula for `Bin(n, p)`**: for all `n, b : ℕ` and
`p : unitInterval`, `Bin(n, p).real (Set.Iic b) =
  ∑ k ∈ Finset.range (b + 1), (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k)`. -/
theorem binomial_real_Iic_eq_sum (n b : ℕ) (p : unitInterval) :
    Bin(n, p).real (Set.Iic b) =
      ∑ k ∈ Finset.range (b + 1), (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
  have hset : (Set.Iic b : Set ℕ) = ⋃ k ∈ Finset.range (b + 1), ({k} : Set ℕ) := by ext k; simp
  have hdisj : (↑(Finset.range (b + 1)) : Set ℕ).PairwiseDisjoint (fun k : ℕ ↦ ({k} : Set ℕ)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hset, measureReal_biUnion_finset hdisj (fun k _ ↦ measurableSet_singleton k)]
  simp_rw [binomial_real_singleton]

/-- **Unconditional cumulative mass sum formula for binomial random variables**: if `X` has law
`Bin(n, p)` under `P`, then for every `b : ℕ`,
`P.real {ω | X ω ≤ b} =
  ∑ k ∈ Finset.range (b + 1), (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k)`. -/
theorem measureReal_le_eq_sum_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (b : ℕ) :
    P.real {ω | X ω ≤ b} =
      ∑ k ∈ Finset.range (b + 1), (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ k ≤ b) measurableSet_Iic, Set.Iic_def,
    binomial_real_Iic_eq_sum]

/-- **Poissonian MGF majorant for `Bin(ℝ, n, p)`**: `mgf id Bin(ℝ, n, p) t ≤
  exp ((p * n) * (exp t - 1))` for all `n : ℕ`, `p : unitInterval`, and `t : ℝ`. -/
theorem mgf_id_map_cast_binomial_le_exp (n : ℕ) (p : unitInterval) (t : ℝ) :
    mgf id Bin(ℝ, n, p) t ≤ Real.exp (((p : ℝ) * n) * (Real.exp t - 1)) := by
  rw [TauCeti.Probability.mgf_id_map_cast_binomial]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  have hbase_le : 1 - (p : ℝ) + (p : ℝ) * Real.exp t ≤
      Real.exp ((p : ℝ) * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp ((p : ℝ) * (Real.exp t - 1))]
  calc
    (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n
      ≤ Real.exp ((p : ℝ) * (Real.exp t - 1)) ^ n := pow_le_pow_left₀ (by positivity) hbase_le n
    _ = Real.exp (((p : ℝ) * n) * (Real.exp t - 1)) := by
        rw [← exp_natCast_mul]; congr 1; ring

/-- **Exact MGF of `Bin(ℝ, n, p)` variables**: if `Y` has law `Bin(ℝ, n, p)` under `P`, then
`mgf Y P t = (1 - p + p * exp t) ^ n` for all `t : ℝ`. -/
theorem mgf_of_hasLaw_map_cast_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hY : HasLaw Y Bin(ℝ, n, p) P) (t : ℝ) :
    mgf Y P t = (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ n := by
  rw [← TauCeti.Probability.mgf_id_map_cast_binomial, ← hY.map_eq]
  exact (congrFun (mgf_id_map hY.aemeasurable) t).symm

/-- **Exponential integrability of `Bin(ℝ, n, p)` variables**: if `Y` has law `Bin(ℝ, n, p)` under
`P`, then `ω ↦ exp (t * Y ω)` is `P`-integrable for all `t : ℝ`. -/
theorem integrable_exp_mul_of_hasLaw_map_cast_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hY : HasLaw Y Bin(ℝ, n, p) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
  refine Integrable.of_integral_ne_zero ?_
  change mgf Y P t ≠ 0
  rw [mgf_of_hasLaw_map_cast_binomial hY t]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hbase : 0 < 1 - (p : ℝ) + (p : ℝ) * Real.exp t := by
    rcases hp0.eq_or_lt with hp_zero | hp_pos
    · rw [← hp_zero]; norm_num
    · have hmul : 0 < (p : ℝ) * Real.exp t := mul_pos hp_pos hexp
      linarith
  exact (pow_pos hbase n).ne'

/-- **Poissonian MGF majorant for `Bin(ℝ, n, p)` variables**: if `Y` has law `Bin(ℝ, n, p)` under
`P`, then `mgf Y P t ≤ exp ((p * n) * (exp t - 1))` for all `t : ℝ`. -/
theorem mgf_le_exp_of_hasLaw_map_cast_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : Ω → ℝ} {n : ℕ} {p : unitInterval}
    (hY : HasLaw Y Bin(ℝ, n, p) P) (t : ℝ) :
    mgf Y P t ≤ Real.exp (((p : ℝ) * n) * (Real.exp t - 1)) := by
  have heq : mgf Y P t = mgf id Bin(ℝ, n, p) t := by
    rw [← hY.map_eq]; exact (congrFun (mgf_id_map hY.aemeasurable) t).symm
  exact heq ▸ mgf_id_map_cast_binomial_le_exp n p t

private noncomputable abbrev bernoulliProd (n : ℕ) (p : unitInterval) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)

private lemma iIndepFun_cast_eval_bernoulliProd (n : ℕ) (p : unitInterval) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℕ) ↦ (ω i : ℝ)) (bernoulliProd n p) := by
  simpa [Function.comp_def] using
    (iIndepFun_eval_pi_bernoulliMeasure (Fin n) p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)

private lemma aemeasurable_cast_eval_bernoulliProd (n : ℕ) (p : unitInterval) :
    ∀ i ∈ (Finset.univ : Finset (Fin n)),
      AEMeasurable (fun ω : Fin n → ℕ ↦ (ω i : ℝ)) (bernoulliProd n p) :=
  fun i _ ↦
    (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i).aemeasurable

private lemma ae_mem_Icc_cast_eval_bernoulliProd (n : ℕ) (p : unitInterval) :
    ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂(bernoulliProd n p), (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦ by
  have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [hlaw.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

private lemma sum_integral_cast_eval_bernoulliProd (n : ℕ) (p : unitInterval) :
    (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ ω, (ω i : ℝ) ∂(bernoulliProd n p)) =
      (p : ℝ) * n := by
  have hcoord : ∀ i : Fin n, ∫ ω, (ω i : ℝ) ∂(bernoulliProd n p) = (p : ℝ) := fun i ↦
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i)
  simp [hcoord, mul_comm]

private lemma measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} (hY : HasLaw Y Bin(ℝ, n, p) P)
    {q : ℝ → Prop} (hq : MeasurableSet {y : ℝ | q y}) :
    P.real {ω | q (Y ω)} =
      (bernoulliProd n p).real {ω : Fin n → ℕ | q (∑ i ∈ Finset.univ, (ω i : ℝ))} := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hsum_nat : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i : Fin n, ω i) Bin(n, p) (bernoulliProd n p) := by
    simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin n) p
  have hsum_real : HasLaw (fun ω : Fin n → ℕ ↦ ∑ i ∈ Finset.univ, (ω i : ℝ))
      Bin(ℝ, n, p) (bernoulliProd n p) := by
    simpa [Function.comp_def, Nat.cast_sum] using hcast.comp hsum_nat
  rw [hY.measureReal_eq hq, hsum_real.measureReal_eq hq]

private lemma hasLaw_natCast_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) :
    HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) P :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p)).fun_comp hX

/-- Upper-tail Bennett-rate multiplicative Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P`
(`0 ≤ δ`). -/
theorem measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hY : HasLaw Y Bin(ℝ, n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ Y ω} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate δ) := by
  rw [measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial hY measurableSet_Ici]
  have h :=
    (iIndepFun_cast_eval_bernoulliProd n p).measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (aemeasurable_cast_eval_bernoulliProd n p) (ae_mem_Icc_cast_eval_bernoulliProd n p) hδ
  rwa [sum_integral_cast_eval_bernoulliProd] at h

/-- Upper-tail rational multiplicative Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P` (`0 ≤ δ`). -/
theorem measureReal_ge_one_add_mul_le_exp_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hY : HasLaw Y Bin(ℝ, n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ Y ω} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  rw [measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial hY measurableSet_Ici]
  have h := (iIndepFun_cast_eval_bernoulliProd n p).measureReal_sum_ge_one_add_mul_le_exp
    (aemeasurable_cast_eval_bernoulliProd n p) (ae_mem_Icc_cast_eval_bernoulliProd n p) hδ
  rwa [sum_integral_cast_eval_bernoulliProd] at h

/-- Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P`
(`δ ∈ [0, 1]`). -/
theorem measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hY : HasLaw Y Bin(ℝ, n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ Y ω} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) := by
  rw [measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial hY measurableSet_Ici]
  have h := (iIndepFun_cast_eval_bernoulliProd n p).measureReal_sum_ge_one_add_mul_le_exp_div_three
    (aemeasurable_cast_eval_bernoulliProd n p) (ae_mem_Icc_cast_eval_bernoulliProd n p) hδ0 hδ1
  rwa [sum_integral_cast_eval_bernoulliProd] at h

/-- Lower-tail Bennett-rate multiplicative Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P`
(`δ ∈ [0, 1)`). -/
theorem measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hY : HasLaw Y Bin(ℝ, n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | Y ω ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate (-δ)) := by
  rw [measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial hY measurableSet_Iic]
  have h :=
    (iIndepFun_cast_eval_bernoulliProd n p).measureReal_sum_le_one_sub_mul_le_exp_bennettRate
      (aemeasurable_cast_eval_bernoulliProd n p) (ae_mem_Icc_cast_eval_bernoulliProd n p) hδ0 hδ1
  rwa [sum_integral_cast_eval_bernoulliProd] at h

/-- Universal quadratic lower-tail multiplicative Chernoff bound for `HasLaw Y Bin(ℝ, n, p) P`
(`0 ≤ δ`). -/
theorem measureReal_le_one_sub_mul_le_exp_of_hasLaw_map_cast_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hY : HasLaw Y Bin(ℝ, n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | Y ω ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 2) := by
  rw [measureReal_eq_bernoulliProd_of_hasLaw_map_cast_binomial hY measurableSet_Iic]
  have h := (iIndepFun_cast_eval_bernoulliProd n p).measureReal_sum_le_one_sub_mul_le_exp
    (aemeasurable_cast_eval_bernoulliProd n p) (ae_mem_Icc_cast_eval_bernoulliProd n p) hδ
  rwa [sum_integral_cast_eval_bernoulliProd] at h

/-- **Upper-tail Bennett-rate multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`0 ≤ δ`). -/
theorem measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate δ) :=
  measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_map_cast_binomial
    (hasLaw_natCast_of_hasLaw_binomial hX) hδ

/-- **Upper-tail rational multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`** (`0 ≤ δ`). -/
theorem measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / (2 + 2 * δ / 3)) :=
  measureReal_ge_one_add_mul_le_exp_of_hasLaw_map_cast_binomial
    (hasLaw_natCast_of_hasLaw_binomial hX) hδ

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`δ ∈ [0, 1]`). -/
theorem measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((p : ℝ) * n) ≤ (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) :=
  measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_map_cast_binomial
    (hasLaw_natCast_of_hasLaw_binomial hX) hδ0 hδ1

/-- **Lower-tail Bennett-rate multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`δ ∈ [0, 1)`). -/
theorem measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate (-δ)) :=
  measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_map_cast_binomial
    (hasLaw_natCast_of_hasLaw_binomial hX) hδ0 hδ1

/-- **Universal quadratic lower-tail multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**
(`0 ≤ δ`). -/
theorem measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {δ : ℝ} (hX : HasLaw X Bin(n, p) P) (hδ : 0 ≤ δ) :
    P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 2) :=
  measureReal_le_one_sub_mul_le_exp_of_hasLaw_map_cast_binomial
    (hasLaw_natCast_of_hasLaw_binomial hX) hδ

/-- Upper-tail Bennett-rate multiplicative Chernoff bound directly on `Bin(n, p)` (`0 ≤ δ`). -/
theorem binomial_real_ge_one_add_mul_le_exp_bennettRate (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((p : ℝ) * n) ≤ (k : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate δ) :=
  measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial HasLaw.id hδ

/-- Upper-tail rational multiplicative Chernoff bound directly on `Bin(n, p)` (`0 ≤ δ`). -/
theorem binomial_real_ge_one_add_mul_le_exp (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((p : ℝ) * n) ≤ (k : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / (2 + 2 * δ / 3)) :=
  measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial HasLaw.id hδ

/-- Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound directly on `Bin(n, p)` (`δ ∈ [0, 1]`). -/
theorem binomial_real_ge_one_add_mul_le_exp_div_three (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Bin(n, p).real {k : ℕ | (1 + δ) * ((p : ℝ) * n) ≤ (k : ℝ)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) :=
  measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial HasLaw.id hδ0 hδ1

/-- Lower-tail Bennett-rate multiplicative Chernoff bound directly on `Bin(n, p)` (`δ ∈ [0, 1)`). -/
theorem binomial_real_le_one_sub_mul_le_exp_bennettRate (n : ℕ) (p : unitInterval) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * bennettRate (-δ)) :=
  measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial HasLaw.id hδ0 hδ1

/-- Universal quadratic lower-tail multiplicative Chernoff bound directly on `Bin(n, p)`
(`0 ≤ δ`). -/
theorem binomial_real_le_one_sub_mul_le_exp (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} ≤
      Real.exp (-((p : ℝ) * n) * δ ^ 2 / 2) :=
  measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial HasLaw.id hδ

end BernoulliAndBinomial

/-! ### Strict rate hierarchy and symmetric two-trial binomial non-vacuity witness -/

section StrictHierarchyAndWitnesses

/-- **Strict lower-tail quadratic comparison for `bennettRate`**: for every `u ∈ (0, 1)`,
`u ^ 2 / 2 < bennettRate (-u)`. -/
theorem sq_div_two_lt_bennettRate_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u ^ 2 / 2 < bennettRate (-u) := by
  let G : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  have hG_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (-Real.log (1 - x) - x) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hsub1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x := by
      have h := hsub1.log h1x.ne'
      have hval : (-1 : ℝ) / (1 - x) = -1 / (1 - x) := by ring
      rwa [hval] at h
    have hprod : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
        (-Real.log (1 - x) - 1) x := by
      have hmul := hsub1.mul hlog
      have hval : -1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) =
          -Real.log (1 - x) - 1 := by field_simp [h1x.ne']; ring
      rwa [hval] at hmul
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      have hdiv := (HasDerivAt.mul (hasDerivAt_id x) (hasDerivAt_id x)).div_const 2
      have hval : (1 * id x + id x * 1) / 2 = x := by simp only [id_eq]; ring
      rw [hval] at hdiv
      exact hdiv.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply, id_eq]; ring)
    have hadd := (hprod.add (hasDerivAt_id x)).sub hsq
    have hval : -Real.log (1 - x) - 1 + 1 - x = -Real.log (1 - x) - x := by ring
    rwa [hval] at hadd
  have hG_cont : ContinuousOn G (Set.Icc 0 u) := fun x hx ↦ by
    have h1x : (1 - x : ℝ) ≠ 0 := by linarith [hx.2, hu1]
    dsimp only [G]
    exact (((continuousAt_const.sub continuousAt_id).mul
      ((continuousAt_const.sub continuousAt_id).log h1x)).add continuousAt_id).sub
      ((continuousAt_id.pow 2).div_const 2) |>.continuousWithinAt
  have hG_mono : StrictMonoOn G (Set.Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) hG_cont ?_
    rw [interior_Icc]
    intro x hx
    have hx1 : x < 1 := hx.2.trans hu1
    rw [(hG_deriv x ⟨hx.1, hx1⟩).deriv]
    linarith [Real.log_lt_sub_one_of_pos (sub_pos.mpr hx1) (by linarith [hx.1])]
  have hpos : 0 < G u := by
    have hgt := hG_mono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
    have hG_zero : G 0 = 0 := by dsimp only [G]; norm_num
    rwa [hG_zero] at hgt
  have hG_eq : G u = bennettRate (-u) - u ^ 2 / 2 := by
    dsimp only [G]; rw [bennettRate_def (-u), ← sub_eq_add_neg]; ring
  linarith

/-- For `m > 0` and `δ > 0`, `exp (-m * bennettRate δ) < exp (-m * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem exp_neg_mul_bennettRate_lt_exp_neg_mul_div {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    Real.exp (-m * bennettRate δ) < Real.exp (-m * δ ^ 2 / (2 + 2 * δ / 3)) := by
  have hrate := mul_lt_mul_of_pos_left (bernstein_rate_lt_bennettRate hδ) hm
  have halg : m * (δ ^ 2 / (2 * (1 + δ / 3))) = m * δ ^ 2 / (2 + 2 * δ / 3) := by
    have hden1 : (2 * (1 + δ / 3) : ℝ) ≠ 0 := by positivity
    have hden2 : (2 + 2 * δ / 3 : ℝ) ≠ 0 := by positivity
    field_simp [hden1, hden2]
  rw [halg] at hrate
  refine Real.exp_lt_exp.mpr ?_
  have hneg : -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  linarith

/-- For `m > 0` and `δ ∈ (0, 1]`, `exp (-m * δ ^ 2 / (2 + 2 * δ / 3)) < exp (-m * δ ^ 2 / 3)`. -/
theorem exp_neg_mul_div_lt_exp_neg_mul_div_three {m δ : ℝ} (hm : 0 < m) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    Real.exp (-m * δ ^ 2 / (2 + 2 * δ / 3)) < Real.exp (-m * δ ^ 2 / 3) := by
  have hdiv : m * δ ^ 2 / 3 < m * δ ^ 2 / (2 + 2 * δ / 3) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  refine Real.exp_lt_exp.mpr ?_
  have h1 : -(m * δ ^ 2 / (2 + 2 * δ / 3)) = -m * δ ^ 2 / (2 + 2 * δ / 3) := by ring
  have h2 : -(m * δ ^ 2 / 3) = -m * δ ^ 2 / 3 := by ring
  linarith

/-- For `m > 0` and `δ ∈ (0, 1)`, `exp (-m * bennettRate (-δ)) < exp (-m * δ ^ 2 / 2)`. -/
theorem exp_neg_mul_bennettRate_neg_lt_exp_neg_mul_sq_div_two {m δ : ℝ} (hm : 0 < m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.exp (-m * bennettRate (-δ)) < Real.exp (-m * δ ^ 2 / 2) := by
  have hrate := mul_lt_mul_of_pos_left (sq_div_two_lt_bennettRate_neg hδ0 hδ1) hm
  refine Real.exp_lt_exp.mpr ?_
  have hneg : -(m * (δ ^ 2 / 2)) = -m * δ ^ 2 / 2 := by ring
  linarith

/-- **Non-vacuity and strict hierarchy witness on `Bin(2, 1/2)`**: on `[Nontrivial ℕ]` and
`[Nontrivial (Fin 2 → ℕ)]`, the symmetric two-trial binomial law `Bin(2, 1/2)` (mean `1`) has
strictly positive upper-tail (`δ = 1`) and lower-tail (`δ = 1/2`) probabilities `1 / 4`, strictly
dominated by the strictly ordered Bennett-rate, rational, and quadratic Chernoff bounds. -/
theorem exists_nontrivial_binomial_multiplicative_chernoff_witness :
    ∃ p : unitInterval,
      Nontrivial ℕ ∧ Nontrivial (Fin 2 → ℕ) ∧
        HasLaw (fun ω : Fin 2 → ℕ ↦ ∑ i : Fin 2, ω i) Bin(2, p)
          (Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℕ), 0, p)) ∧
        (p : ℝ) * 2 = 1 ∧
        Bin(2, p).real {k : ℕ | (1 + 1) * ((p : ℝ) * 2) ≤ (k : ℝ)} = 1 / 4 ∧
        0 < Bin(2, p).real {k : ℕ | (1 + 1) * ((p : ℝ) * 2) ≤ (k : ℝ)} ∧
        Bin(2, p).real {k : ℕ | (1 + 1) * ((p : ℝ) * 2) ≤ (k : ℝ)} <
          Real.exp (-((p : ℝ) * 2) * bennettRate 1) ∧
        Real.exp (-((p : ℝ) * 2) * bennettRate 1) <
          Real.exp (-((p : ℝ) * 2) * 1 ^ 2 / (2 + 2 * 1 / 3)) ∧
        Real.exp (-((p : ℝ) * 2) * 1 ^ 2 / (2 + 2 * 1 / 3)) <
          Real.exp (-((p : ℝ) * 2) * 1 ^ 2 / 3) ∧
        Real.exp (-((p : ℝ) * 2) * 1 ^ 2 / 3) < 1 ∧
        Bin(2, p).real {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * 2)} = 1 / 4 ∧
        Bin(2, p).real {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * 2)} <
          Real.exp (-((p : ℝ) * 2) * bennettRate (-(1 / 2))) ∧
        Real.exp (-((p : ℝ) * 2) * bennettRate (-(1 / 2))) <
          Real.exp (-((p : ℝ) * 2) * (1 / 2) ^ 2 / 2) ∧
        Real.exp (-((p : ℝ) * 2) * (1 / 2) ^ 2 / 2) < 1 := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_mul : (p : ℝ) * 2 = 1 := by change (1 / 2 : ℝ) * 2 = 1; norm_num
  have hup_val : Bin(2, p).real {k : ℕ | (1 + 1) * ((p : ℝ) * 2) ≤ (k : ℝ)} = 1 / 4 := by
    rw [hp_mul]
    have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(2, p)))
    have hcongr : ({k : ℕ | (1 + 1) * (1 : ℝ) ≤ (k : ℝ)} : Set ℕ) =ᵐ[Bin(2, p)] ({2} : Set ℕ) := by
      filter_upwards [hae] with k hk
      dsimp only [id_eq] at hk
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hge ↦ ?_, fun h ↦ by subst h; norm_num⟩
      have hk2 : 2 ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (k : ℝ))
      omega
    rw [measureReal_congr hcongr, binomial_real_self]
    change (1 / 2 : ℝ) ^ 2 = 1 / 4; norm_num
  have hlow_val : Bin(2, p).real {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * 2)} = 1 / 4 := by
    rw [hp_mul]
    have hset : ({k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * (1 : ℝ)} : Set ℕ) = {0} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hle ↦ ?_, fun h ↦ by subst h; norm_num⟩
      by_contra hne
      have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      linarith
    rw [hset, binomial_real_zero]
    change (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4; norm_num
  have hup_lt_bennett : (1 / 4 : ℝ) < Real.exp (-(1 : ℝ) * bennettRate 1) := by
    have hexpr : Real.exp (-(1 : ℝ) * bennettRate 1) = Real.exp 1 / 4 := by
      rw [bennettRate_def]
      have h2 : (1 + 1 : ℝ) = 2 := by norm_num
      rw [h2]
      have halg : -(1 : ℝ) * (2 * Real.log 2 - 1) = 1 - Real.log 4 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by rw [h4, Real.log_pow]; ring
        linarith
      rw [halg, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [hexpr]; linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlow_lt_bennett : (1 / 4 : ℝ) < Real.exp (-(1 : ℝ) * bennettRate (-(1 / 2 : ℝ))) := by
    have hrate_lt : bennettRate (-(1 / 2 : ℝ)) < 1 / 2 := by
      rw [bennettRate_def]
      have hhalf : (1 + -(1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [hhalf]
      linarith [Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    have hexp_gt : Real.exp (-1 / 2 : ℝ) < Real.exp (-(1 : ℝ) * bennettRate (-(1 / 2 : ℝ))) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)] : (1 / 4 : ℝ) < Real.exp (-1 / 2)).trans
      hexp_gt
  refine ⟨p, inferInstance, inferInstance, ?_, hp_mul, hup_val, ?_, ?_, ?_, ?_, ?_,
    hlow_val, ?_, ?_, ?_⟩
  · simpa [Fintype.card_fin] using hasLaw_sum_pi_bernoulliMeasure (Fin 2) p
  · rw [hup_val]; norm_num
  · rwa [hup_val, hp_mul]
  · rw [hp_mul]; exact exp_neg_mul_bennettRate_lt_exp_neg_mul_div zero_lt_one zero_lt_one
  · rw [hp_mul]; exact exp_neg_mul_div_lt_exp_neg_mul_div_three zero_lt_one zero_lt_one le_rfl
  · rw [hp_mul]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  · rwa [hlow_val, hp_mul]
  · rw [hp_mul]
    exact exp_neg_mul_bennettRate_neg_lt_exp_neg_mul_sq_div_two zero_lt_one
      (by norm_num) (by norm_num)
  · rw [hp_mul]; exact Real.exp_lt_one_iff.mpr (by norm_num)

end StrictHierarchyAndWitnesses

end ProbabilityTheory

/-! ### Two-sided small-deviation and `7 E X` large-deviation multiplicative Chernoff bounds -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section Helpers

private lemma thirteen_lt_seven_mul_log_seven : (13 : ℝ) < 7 * Real.log 7 := by
  have hexp : (11 / 12 : ℝ) ^ 156 ≤ Real.exp (-13) := by
    have h1 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
    calc
      (11 / 12 : ℝ) ^ 156 ≤ (Real.exp (-(1 / 12 : ℝ))) ^ 156 :=
        pow_le_pow_left₀ (by norm_num) h1 156
      _ = Real.exp (-13) := by rw [← exp_natCast_mul]; ring_nf
  have hpow : (7 : ℝ)⁻¹ ^ 7 < (11 / 12 : ℝ) ^ 156 := by norm_num
  have h7exp : (7 : ℝ)⁻¹ ^ 7 = Real.exp (-7 * Real.log 7) := by
    rw [show (-7 * Real.log 7 : ℝ) = (7 : ℕ) * (-Real.log 7) by ring, exp_natCast_mul,
      Real.exp_neg, Real.exp_log (by norm_num)]
  linarith [Real.exp_lt_exp.mp (h7exp ▸ hpow.trans_le hexp)]

private lemma le_bennettRate_sub_one_of_seven_le {u : ℝ} (hu : 7 ≤ u) :
    u ≤ bennettRate (u - 1) := by
  have h13 : (13 : ℝ) < 7 * Real.log 7 := thirteen_lt_seven_mul_log_seven
  let f : ℝ → ℝ := fun y ↦ y * Real.log y - 2 * y + 1
  have hd : ∀ y ∈ Set.Ici (7 : ℝ), HasDerivAt f (Real.log y - 1) y := fun y hy ↦ by
    have hy0 : y ≠ 0 := by linarith [Set.mem_Ici.mp hy]
    have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log y + y * y⁻¹) y :=
      (hasDerivAt_id y).mul (Real.hasDerivAt_log hy0)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul 2
    have hsub := (hmul.sub hlin).add (hasDerivAt_const y 1)
    have hval : 1 * Real.log y + y * y⁻¹ - 2 + 0 = Real.log y - 1 := by
      field_simp [hy0]; ring
    rwa [hval] at hsub
  have hmono : MonotoneOn f (Set.Ici 7) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 7)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hd y (interior_subset hy)).deriv]
        have hy7 : (7 : ℝ) ≤ y := interior_subset hy
        have hlog : Real.log 7 ≤ Real.log y := Real.log_le_log (by norm_num) hy7
        linarith)
  have hf7 : 0 ≤ f 7 := by dsimp only [f]; linarith
  have hfu : 0 ≤ f u := hf7.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu)
  rw [bennettRate_def]
  have h1u : 1 + (u - 1) = u := by ring
  rw [h1u]
  dsimp only [f] at hfu
  linarith

private lemma measureReal_subset_union_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B C : Set Ω} (hABC : A ⊆ B ∪ C) :
    μ.real A ≤ μ.real B + μ.real C :=
  (measureReal_mono hABC).trans (measureReal_union_le B C)

private lemma isProbabilityMeasure_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval} (hX : HasLaw X Bin(n, p) P) :
    IsProbabilityMeasure P :=
  hX.isProbabilityMeasure

end Helpers

section TwoSidedAndLargeDeviation

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Two-sided `α ^ 2 / 3` multiplicative Chernoff bound for independent `[0, 1]` sums**:
for mutually independent `[0, 1]`-valued random variables `(X i)_{i ∈ s}` and every
`α ∈ [0, 3 / 2]`,
`μ.real {ω | α * (∑ i ∈ s, μ[X i]) ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, μ[X i]|} ≤
  2 * exp (-α ^ 2 * (∑ i ∈ s, μ[X i]) / 3)`. -/
theorem measureReal_abs_sum_sub_ge_le_two_mul_exp_div_three (h_indep : iIndepFun X μ)
    {s : Finset ι} {α : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    μ.real {ω | α * (∑ i ∈ s, μ[X i]) ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, μ[X i]|} ≤
      2 * Real.exp (-α ^ 2 * (∑ i ∈ s, μ[X i]) / 3) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hsub : {ω | α * m ≤ |(∑ i ∈ s, X i ω) - m|} ⊆
      {ω | (1 + α) * m ≤ ∑ i ∈ s, X i ω} ∪ {ω | ∑ i ∈ s, X i ω ≤ (1 - α) * m} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases abs_cases ((∑ i ∈ s, X i ω) - m) with ⟨habs, _⟩ | ⟨habs, _⟩
    · left; linarith
    · right; linarith
  have hup : μ.real {ω | (1 + α) * m ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-α ^ 2 * m / 3) := by
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 hα0).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hdiv : m * α ^ 2 / 3 ≤ m * α ^ 2 / (2 + 2 * α / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h1 : -(m * α ^ 2 / (2 + 2 * α / 3)) = -m * α ^ 2 / (2 + 2 * α / 3) := by ring
    have h2 : -(m * α ^ 2 / 3) = -α ^ 2 * m / 3 := by ring
    linarith
  have hlow : μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - α) * m} ≤ Real.exp (-α ^ 2 * m / 3) := by
    refine (h_indep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hα0).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hdiv : m * α ^ 2 / 3 ≤ m * α ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    have h1 : -(m * α ^ 2 / 2) = -m * α ^ 2 / 2 := by ring
    have h2 : -(m * α ^ 2 / 3) = -α ^ 2 * m / 3 := by ring
    linarith
  exact (measureReal_subset_union_le hsub).trans (by linarith)

/-- **Large-deviation `7 E X` multiplicative Chernoff bound for independent `[0, 1]` sums**:
for mutually independent `[0, 1]`-valued random variables `(X i)_{i ∈ s}` and every
`x ≥ 7 * ∑ i ∈ s, μ[X i]`, `μ.real {ω | x ≤ ∑ i ∈ s, X i ω} ≤ exp (-x)`. -/
theorem measureReal_sum_ge_le_exp_neg_of_seven_mul_le (h_indep : iIndepFun X μ)
    {s : Finset ι} {x : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hx : 7 * (∑ i ∈ s, μ[X i]) ≤ x) :
    μ.real {ω | x ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-x) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm : 0 ≤ m := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  rcases hm.eq_or_lt with hm0 | hm_pos
  · have hx0 : 0 ≤ x := by linarith
    rcases hx0.eq_or_lt with rfl | hx_pos
    · simp
    · have hi0 : ∀ i ∈ s, μ[X i] = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
          integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)).mp hm0.symm
      have hae0 : ∀ i ∈ s, X i =ᵐ[μ] 0 := fun i hi ↦
        (integral_eq_zero_iff_of_nonneg_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
          (Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi))).mp (hi0 i hi)
      have hsum0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
        filter_upwards [(Filter.eventually_all_finset s).2 hae0] with ω hω
        exact Finset.sum_eq_zero fun i hi ↦ hω i hi
      have hnull : μ {ω | x ≤ ∑ i ∈ s, X i ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum0)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · have hu : 7 ≤ x / m := (le_div_iff₀ hm_pos).mpr (by linarith)
    set δ : ℝ := x / m - 1
    have hδ : 0 ≤ δ := by linarith
    have hthresh : (1 + δ) * m = x := by
      dsimp only [δ]
      field_simp [hm_pos.ne']
      ring
    have hchern := h_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate hX h01 hδ
    rw [hthresh] at hchern
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    have hrate : x / m ≤ bennettRate δ := le_bennettRate_sub_one_of_seven_le hu
    have hmul : x ≤ m * bennettRate δ := by
      calc
        x = m * (x / m) := by field_simp [hm_pos.ne']
        _ ≤ m * bennettRate δ := mul_le_mul_of_nonneg_left hrate hm_pos.le
    linarith

/-- **Two-sided `α ^ 2 / 3` multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**:
for every `α ∈ [0, 3 / 2]`,
`P.real {ω | α * ((p : ℝ) * n) ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
  2 * exp (-α ^ 2 * ((p : ℝ) * n) / 3)`. -/
theorem measureReal_abs_sub_ge_le_two_mul_exp_div_three_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {α : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 3 / 2) :
    P.real {ω | α * ((p : ℝ) * n) ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-α ^ 2 * ((p : ℝ) * n) / 3) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_binomial hX
  set m : ℝ := (p : ℝ) * n
  have hm : 0 ≤ m := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  have hsub : {ω | α * m ≤ |(X ω : ℝ) - m|} ⊆
      {ω | (1 + α) * m ≤ (X ω : ℝ)} ∪ {ω | (X ω : ℝ) ≤ (1 - α) * m} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases abs_cases ((X ω : ℝ) - m) with ⟨habs, _⟩ | ⟨habs, _⟩
    · left; linarith
    · right; linarith
  have hup : P.real {ω | (1 + α) * m ≤ (X ω : ℝ)} ≤ Real.exp (-α ^ 2 * m / 3) := by
    refine (measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hX hα0).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hdiv : m * α ^ 2 / 3 ≤ m * α ^ 2 / (2 + 2 * α / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h1 : -(m * α ^ 2 / (2 + 2 * α / 3)) = -m * α ^ 2 / (2 + 2 * α / 3) := by ring
    have h2 : -(m * α ^ 2 / 3) = -α ^ 2 * m / 3 := by ring
    linarith
  have hlow : P.real {ω | (X ω : ℝ) ≤ (1 - α) * m} ≤ Real.exp (-α ^ 2 * m / 3) := by
    refine (measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hα0).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hdiv : m * α ^ 2 / 3 ≤ m * α ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    have h1 : -(m * α ^ 2 / 2) = -m * α ^ 2 / 2 := by ring
    have h2 : -(m * α ^ 2 / 3) = -α ^ 2 * m / 3 := by ring
    linarith
  exact (measureReal_subset_union_le hsub).trans (by linarith)

/-- **Additive two-sided multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**:
whenever `0 < (p : ℝ) * n` and `0 ≤ lam ≤ (3 / 2) * ((p : ℝ) * n)`,
`P.real {ω | lam ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
  2 * exp (-lam ^ 2 / (3 * ((p : ℝ) * n)))`. -/
theorem measureReal_abs_sub_ge_le_two_mul_exp_sq_div_three_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {lam : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hpn : 0 < (p : ℝ) * n) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (3 / 2) * ((p : ℝ) * n)) :
    P.real {ω | lam ≤ |(X ω : ℝ) - (p : ℝ) * n|} ≤
      2 * Real.exp (-lam ^ 2 / (3 * ((p : ℝ) * n))) := by
  set m : ℝ := (p : ℝ) * n
  set α : ℝ := lam / m
  have hα0 : 0 ≤ α := div_nonneg hlam0 hpn.le
  have hα1 : α ≤ 3 / 2 := (div_le_iff₀ hpn).mpr hlam1
  have hbound := measureReal_abs_sub_ge_le_two_mul_exp_div_three_of_hasLaw_binomial hX hα0 hα1
  have hmul : α * m = lam := div_mul_cancel₀ lam hpn.ne'
  have hexp : -α ^ 2 * m / 3 = -lam ^ 2 / (3 * m) := by
    dsimp only [α]
    field_simp [hpn.ne']
  rwa [hmul, hexp] at hbound

/-- **Large-deviation `7 E X` multiplicative Chernoff bound for `HasLaw X Bin(n, p) P`**:
for every `x ≥ 7 * ((p : ℝ) * n)`, `P.real {ω | x ≤ (X ω : ℝ)} ≤ exp (-x)`. -/
theorem measureReal_ge_le_exp_neg_of_seven_mul_le_of_hasLaw_binomial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {x : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hx : 7 * ((p : ℝ) * n) ≤ x) :
    P.real {ω | x ≤ (X ω : ℝ)} ≤ Real.exp (-x) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_binomial hX
  set m : ℝ := (p : ℝ) * n
  have hm : 0 ≤ m := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  rcases hm.eq_or_lt with hm0 | hm_pos
  · have hx0 : 0 ≤ x := by linarith
    rcases hx0.eq_or_lt with rfl | hx_pos
    · simp
    · have hp_or_n : (p : ℝ) = 0 ∨ n = 0 := by
        simpa [m, Nat.cast_eq_zero] using mul_eq_zero.mp hm0.symm
      have h1pn : (1 - (p : ℝ)) ^ n = 1 := by
        rcases hp_or_n with hp0 | rfl
        · rw [hp0]; norm_num
        · norm_num
      have hle0 : Bin(n, p).real (Set.Iic 0) = 1 := by
        rw [binomial_real_Iic_eq_sum]
        simpa using h1pn
      have hcompl : Bin(n, p).real (Set.Iic 0)ᶜ = 0 := by
        rw [measureReal_compl measurableSet_Iic, probReal_univ, hle0, sub_self]
      have hsub : ({k : ℕ | x ≤ (k : ℝ)} : Set ℕ) ⊆ (Set.Iic 0)ᶜ := by
        intro k hk
        simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_ofPred_eq] at hk ⊢
        intro hk0
        have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        linarith
      have hlaw : P.real {ω | x ≤ (X ω : ℝ)} = Bin(n, p).real {k : ℕ | x ≤ (k : ℝ)} :=
        hX.measureReal_eq (p := fun k : ℕ ↦ x ≤ (k : ℝ)) MeasurableSet.of_discrete
      have hzero : Bin(n, p).real {k : ℕ | x ≤ (k : ℝ)} = 0 :=
        le_antisymm ((measureReal_mono hsub).trans hcompl.le) measureReal_nonneg
      rw [hlaw, hzero]
      exact (Real.exp_pos _).le
  · have hu : 7 ≤ x / m := (le_div_iff₀ hm_pos).mpr (by linarith)
    set δ : ℝ := x / m - 1
    have hδ : 0 ≤ δ := by linarith
    have hthresh : (1 + δ) * m = x := by
      dsimp only [δ]
      field_simp [hm_pos.ne']
      ring
    have hchern := measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial hX hδ
    rw [hthresh] at hchern
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    have hrate : x / m ≤ bennettRate δ := le_bennettRate_sub_one_of_seven_le hu
    have hmul : x ≤ m * bennettRate δ := by
      calc
        x = m * (x / m) := by field_simp [hm_pos.ne']
        _ ≤ m * bennettRate δ := mul_le_mul_of_nonneg_left hrate hm_pos.le
    linarith

end TwoSidedAndLargeDeviation

end PaperLib.ProbabilityTheory
