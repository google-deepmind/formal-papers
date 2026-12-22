module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Shifted Inverse Moments of Poisson Distributions

This module establishes exact closed-form evaluations and quantitative asymptotic bounds for shifted
inverse moments of `ProbabilityTheory.poissonMeasure r`:

1. **Integrability**: for any `c > 0`, `k : ℕ`, `(n + c)⁻¹`, `(n + 1)⁻ᵏ`, and `(√(n + 1))⁻¹` are
   integrable with respect to `poissonMeasure r`.
2. **Exact shifted inverse first moments**: for `r > 0`,
   - `∫ n, ((n : ℝ) + 1)⁻¹ ∂poissonMeasure r = (1 - Real.exp (-r)) / r`,
   - `∫ n, ((n : ℝ) + 2)⁻¹ ∂poissonMeasure r = (r - 1 + Real.exp (-r)) / r ^ 2`.
3. **Square-root inverse moment enclosure**: for `r > 0`,
   - `Real.sqrt (1 / r - 1 / (2 * r ^ 2)) < ∫ n, (Real.sqrt ((n : ℝ) + 1))⁻¹ ∂poissonMeasure r`,
   - `∫ n, (Real.sqrt ((n : ℝ) + 1))⁻¹ ∂poissonMeasure r < (Real.sqrt r)⁻¹`.
4. **High-rate inverse power expansion (`k ≥ 1`)**: using second-order Taylor bounds on
   `x ↦ (1 + x)⁻ᵏ` on `[r / 2, ∞)` and the Poisson lower-tail Bennett/Chernoff bound on
   `[0, r / 2]`, `E[(X + 1)⁻ᵏ] ≤ r⁻ᵏ + C r⁻⁽ᵏ⁺¹⁾` for large `r`, yielding the
   `Asymptotics.IsBigO` formulation as `r → ∞`, together with a concrete `r = 1` witness.

## Main declarations

- `ProbabilityTheory.integrable_inv_add_pos_poissonMeasure`,
  `ProbabilityTheory.integrable_inv_add_one_pow_poissonMeasure`,
  `ProbabilityTheory.integrable_inv_sqrt_add_one_poissonMeasure`.
- `ProbabilityTheory.integral_inv_add_one_poissonMeasure`,
  `ProbabilityTheory.integral_inv_add_two_poissonMeasure`,
  `ProbabilityTheory.integral_inv_sqrt_add_one_poissonMeasure_lt`,
  `ProbabilityTheory.sqrt_lt_integral_inv_sqrt_add_one_poissonMeasure`.
- `ProbabilityTheory.exists_integral_inv_add_one_pow_poissonMeasure_le`,
  `ProbabilityTheory.integral_inv_add_one_pow_poissonMeasure_isBigO`.
- `ProbabilityTheory.integral_inv_add_one_poissonMeasure_one`.

## Formalization notes

None.

## References

* Jonathan Rubin, Sahil Loomba, Nick S. Jones, *Limits of message passing for node
  classification: How class-bottlenecks restrict signal-to-noise ratio*, arXiv:2508.17822 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Integrability of Shifted Inverse Functions under Poisson Laws -/

/-- For any positive shift `c > 0`, `n ↦ ((n : ℝ) + c)⁻¹` is integrable with respect to
`poissonMeasure r`. -/
theorem integrable_inv_add_pos_poissonMeasure (r : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    Integrable (fun n : ℕ ↦ ((n : ℝ) + c)⁻¹) (poissonMeasure r) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) c⁻¹ ?_
  filter_upwards with n
  have hn : 0 < (n : ℝ) + c := by positivity
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  exact inv_anti₀ hc (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- For every `k : ℕ`, `n ↦ (((n : ℝ) + 1) ^ k)⁻¹` is integrable with respect to
`poissonMeasure r`. -/
theorem integrable_inv_add_one_pow_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ k)⁻¹) (poissonMeasure r) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards with n
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact inv_le_one_of_one_le₀ h1

/-- `n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹` is integrable with respect to `poissonMeasure r`. -/
theorem integrable_inv_sqrt_add_one_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) (poissonMeasure r) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards with n
  have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ h1

/-! ### 2. Exact First Shifted Inverse Moments and Square-Root Enclosure -/

/-- Exact shifted inverse first moment `E[(X + 1)⁻¹] = (1 - exp (-r)) / r` for
`X ~ Poisson(r)` with `r > 0`. -/
theorem integral_inv_add_one_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    ∫ n : ℕ, ((n : ℝ) + 1)⁻¹ ∂poissonMeasure r =
      (1 - Real.exp (-(r : ℝ))) / (r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := hr
  have hsum := hasSum_integral_poissonMeasure
    (r := r) (f := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
    (integrable_inv_add_pos_poissonMeasure r zero_lt_one)
  have hexp : HasSum (fun n : ℕ ↦ (r : ℝ) ^ (n + 1) / ((n + 1)! : ℝ))
      (Real.exp (r : ℝ) - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).2 (NormedSpace.expSeries_div_hasSum_exp (r : ℝ))
    simpa [Real.exp_eq_exp_ℝ, Nat.factorial_zero] using h0
  have hexp_scaled :
      HasSum (fun n : ℕ ↦
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) • ((n : ℝ) + 1)⁻¹)
        ((1 - Real.exp (-(r : ℝ))) / (r : ℝ)) := by
    have hmul := hexp.mul_left (Real.exp (-(r : ℝ)) / (r : ℝ))
    have hval :
        (Real.exp (-(r : ℝ)) / (r : ℝ)) * (Real.exp (r : ℝ) - 1) =
          (1 - Real.exp (-(r : ℝ))) / (r : ℝ) := by
      have hexp_prod : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      field_simp [hrpos.ne']
      linarith [hexp_prod]
    rw [hval] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac : (n ! : ℝ) ≠ 0 := by positivity
    field_simp [hrpos.ne', hfac]
    ring
  exact hsum.unique hexp_scaled

/-- Exact shifted inverse moment `E[(X + 2)⁻¹] = (r - 1 + exp (-r)) / r ^ 2` for
`X ~ Poisson(r)` with `r > 0`. -/
theorem integral_inv_add_two_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    ∫ n : ℕ, ((n : ℝ) + 2)⁻¹ ∂poissonMeasure r =
      ((r : ℝ) - 1 + Real.exp (-(r : ℝ))) / (r : ℝ) ^ 2 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := hr
  have hsum := hasSum_integral_poissonMeasure
    (r := r) (f := fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹)
    (integrable_inv_add_pos_poissonMeasure r (by norm_num))
  have h1 : HasSum (fun n : ℕ ↦ (r : ℝ) ^ (n + 1) / ((n + 1)! : ℝ))
      (Real.exp (r : ℝ) - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).2 (NormedSpace.expSeries_div_hasSum_exp (r : ℝ))
    simpa [Real.exp_eq_exp_ℝ, Nat.factorial_zero] using h0
  have h2 : HasSum (fun n : ℕ ↦ (r : ℝ) ^ (n + 2) / ((n + 2)! : ℝ))
      (Real.exp (r : ℝ) - (1 + (r : ℝ))) := by
    have h0 := (hasSum_nat_add_iff' 2).2 (NormedSpace.expSeries_div_hasSum_exp (r : ℝ))
    simpa [Real.exp_eq_exp_ℝ, Finset.sum_range_succ, Nat.factorial_zero,
      Nat.factorial_one] using h0
  have h1s := h1.mul_left (Real.exp (-(r : ℝ)) / (r : ℝ))
  have h2s := h2.mul_left (Real.exp (-(r : ℝ)) / (r : ℝ) ^ 2)
  have hdiff := h1s.sub h2s
  have hval :
      (Real.exp (-(r : ℝ)) / (r : ℝ)) * (Real.exp (r : ℝ) - 1) -
        (Real.exp (-(r : ℝ)) / (r : ℝ) ^ 2) * (Real.exp (r : ℝ) - (1 + (r : ℝ))) =
          ((r : ℝ) - 1 + Real.exp (-(r : ℝ))) / (r : ℝ) ^ 2 := by
    have hexp_prod : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hrpos.ne']
    nlinarith [hexp_prod]
  rw [hval] at hdiff
  refine hsum.unique (hdiff.congr_fun fun n ↦ ?_)
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (n ! : ℝ) ≠ 0 := by positivity
  field_simp [hrpos.ne', hfac]
  ring

/-- Upper bound `E[(√(X + 1))⁻¹] < (√r)⁻¹` for `X ~ Poisson(r)` with `r > 0`. -/
theorem integral_inv_sqrt_add_one_poissonMeasure_lt {r : ℝ≥0} (hr : 0 < r) :
    ∫ n : ℕ, (Real.sqrt ((n : ℝ) + 1))⁻¹ ∂poissonMeasure r < (Real.sqrt (r : ℝ))⁻¹ := by
  have hrpos : (0 : ℝ) < (r : ℝ) := hr
  let g : ℕ → ℝ := fun n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹
  have hg_int : Integrable g (poissonMeasure r) :=
    integrable_inv_sqrt_add_one_poissonMeasure r
  have hg_sq_int : Integrable (fun n : ℕ ↦ g n ^ 2) (poissonMeasure r) := by
    have hfun : (fun n : ℕ ↦ g n ^ 2) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
      funext n
      simp only [g, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    rw [hfun]
    exact integrable_inv_add_pos_poissonMeasure r zero_lt_one
  have hcs :
      (∫ n : ℕ, g n ∂poissonMeasure r) ^ 2 ≤ ∫ n : ℕ, g n ^ 2 ∂poissonMeasure r := by
    have hvar_nonneg :
        0 ≤ ∫ n : ℕ, (g n - ∫ m : ℕ, g m ∂poissonMeasure r) ^ 2 ∂poissonMeasure r :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsub_eq :
        ∫ n : ℕ, (g n - ∫ m : ℕ, g m ∂poissonMeasure r) ^ 2 ∂poissonMeasure r =
          (∫ n : ℕ, g n ^ 2 ∂poissonMeasure r) - (∫ n : ℕ, g n ∂poissonMeasure r) ^ 2 := by
      let c := ∫ m : ℕ, g m ∂poissonMeasure r
      have hexp :
          (fun n : ℕ ↦ (g n - c) ^ 2) =
            fun n : ℕ ↦ (g n ^ 2 - (2 * c) * g n) + c ^ 2 := by
        funext n; ring
      have hint1 : Integrable (fun n : ℕ ↦ g n ^ 2 - (2 * c) * g n) (poissonMeasure r) :=
        Integrable.sub (f := fun n ↦ g n ^ 2) (g := fun n ↦ (2 * c) * g n)
          hg_sq_int (hg_int.const_mul (2 * c))
      rw [hexp, integral_add (f := fun n ↦ g n ^ 2 - (2 * c) * g n) (g := fun _ ↦ c ^ 2)
        hint1 (integrable_const _)]
      have hint2 :
          ∫ n : ℕ, (g n ^ 2 - (2 * c) * g n) ∂poissonMeasure r =
            (∫ n : ℕ, g n ^ 2 ∂poissonMeasure r) -
              ∫ n : ℕ, (2 * c) * g n ∂poissonMeasure r :=
        integral_sub (f := fun n ↦ g n ^ 2) (g := fun n ↦ (2 * c) * g n)
          hg_sq_int (hg_int.const_mul (2 * c))
      rw [hint2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change (∫ n : ℕ, g n ^ 2 ∂poissonMeasure r) - 2 * c * c + c ^ 2 =
        (∫ n : ℕ, g n ^ 2 ∂poissonMeasure r) - c ^ 2
      ring
    linarith
  have hsq_eq : ∫ n : ℕ, g n ^ 2 ∂poissonMeasure r = (1 - Real.exp (-(r : ℝ))) / (r : ℝ) := by
    have hfun : (fun n : ℕ ↦ g n ^ 2) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
      funext n
      simp only [g, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    rw [hfun, integral_inv_add_one_poissonMeasure hr]
  have hlt : (1 - Real.exp (-(r : ℝ))) / (r : ℝ) < (r : ℝ)⁻¹ := by
    rw [← one_div, div_lt_div_iff_of_pos_right hrpos]
    linarith [Real.exp_pos (-(r : ℝ))]
  have hsq_lt : (∫ n : ℕ, g n ∂poissonMeasure r) ^ 2 < (r : ℝ)⁻¹ :=
    hcs.trans_lt (hsq_eq ▸ hlt)
  have h_inv_sq : ((Real.sqrt (r : ℝ))⁻¹) ^ 2 = (r : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hrpos.le]
  rw [← h_inv_sq] at hsq_lt
  exact lt_of_pow_lt_pow_left₀ 2 (inv_nonneg.mpr (Real.sqrt_nonneg _)) hsq_lt

/-- Lower bound `√(1 / r - 1 / (2 r ^ 2)) < E[(√(X + 1))⁻¹]` for `X ~ Poisson(r)` with `r > 0`. -/
theorem sqrt_lt_integral_inv_sqrt_add_one_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    Real.sqrt (1 / (r : ℝ) - 1 / (2 * (r : ℝ) ^ 2)) <
      ∫ n : ℕ, (Real.sqrt ((n : ℝ) + 1))⁻¹ ∂poissonMeasure r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := hr
  let g : ℕ → ℝ := fun n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹
  have hg_int : Integrable g (poissonMeasure r) :=
    integrable_inv_sqrt_add_one_poissonMeasure r
  let μp := (poissonMeasure r).prod (poissonMeasure r)
  have hprod_int : Integrable (fun p : ℕ × ℕ ↦ g p.1 * g p.2) μp :=
    hg_int.mul_prod hg_int
  have hlow_int : Integrable (fun p : ℕ × ℕ ↦ 2 * ((p.1 : ℝ) + p.2 + 2)⁻¹) μp := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with p
    have h2 : (2 : ℝ) ≤ (p.1 : ℝ) + p.2 + 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv : ((p.1 : ℝ) + p.2 + 2)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    linarith
  have hamgm : ∀ p : ℕ × ℕ, 2 * ((p.1 : ℝ) + p.2 + 2)⁻¹ ≤ g p.1 * g p.2 := by
    intro p
    have ha : 0 < Real.sqrt ((p.1 : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < Real.sqrt ((p.2 : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq_nonneg : 0 ≤ (Real.sqrt ((p.1 : ℝ) + 1) - Real.sqrt ((p.2 : ℝ) + 1)) ^ 2 :=
      sq_nonneg _
    have hamgm_denom :
        2 * (Real.sqrt ((p.1 : ℝ) + 1) * Real.sqrt ((p.2 : ℝ) + 1)) ≤
          (p.1 : ℝ) + p.2 + 2 := by
      have ha2 : (Real.sqrt ((p.1 : ℝ) + 1)) ^ 2 = (p.1 : ℝ) + 1 :=
        Real.sq_sqrt (by positivity)
      have hb2 : (Real.sqrt ((p.2 : ℝ) + 1)) ^ 2 = (p.2 : ℝ) + 1 :=
        Real.sq_sqrt (by positivity)
      nlinarith [hsq_nonneg, ha2, hb2]
    calc
      2 * ((p.1 : ℝ) + p.2 + 2)⁻¹
          ≤ 2 * (2 * (Real.sqrt ((p.1 : ℝ) + 1) * Real.sqrt ((p.2 : ℝ) + 1)))⁻¹ := by
            gcongr
      _ = g p.1 * g p.2 := by
            simp only [g]
            field_simp [ha.ne', hb.ne']
  have hprod_eq :
      (∫ n : ℕ, g n ∂poissonMeasure r) ^ 2 = ∫ p : ℕ × ℕ, g p.1 * g p.2 ∂μp := by
    rw [sq, integral_prod_mul (f := g) (g := g) (μ := poissonMeasure r) (ν := poissonMeasure r)]
  have hconv_eq :
      ∫ p : ℕ × ℕ, 2 * ((p.1 : ℝ) + p.2 + 2)⁻¹ ∂μp =
        2 * ∫ k : ℕ, ((k : ℝ) + 2)⁻¹ ∂poissonMeasure (r + r) := by
    have hmap : ∫ k : ℕ, ((k : ℝ) + 2)⁻¹ ∂poissonMeasure (r + r) =
        ∫ p : ℕ × ℕ, ((p.1 : ℝ) + p.2 + 2)⁻¹ ∂μp := by
      have hsub : μp.map (fun p : ℕ × ℕ ↦ p.1 + p.2) = poissonMeasure (r + r) := by
        simpa [Measure.conv, μp] using poissonMeasure_conv_poissonMeasure r r
      rw [← hsub, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      push_cast
      ring
    rw [hmap, ← integral_const_mul]
  have h2r : (0 : ℝ≥0) < r + r := add_pos hr hr
  have hval := integral_inv_add_two_poissonMeasure h2r
  have hle :
      2 * ∫ k : ℕ, ((k : ℝ) + 2)⁻¹ ∂poissonMeasure (r + r) ≤
        (∫ n : ℕ, g n ∂poissonMeasure r) ^ 2 := by
    rw [hprod_eq, ← hconv_eq]
    exact integral_mono hlow_int hprod_int hamgm
  have hstrict :
      1 / (r : ℝ) - 1 / (2 * (r : ℝ) ^ 2) <
        2 * ∫ k : ℕ, ((k : ℝ) + 2)⁻¹ ∂poissonMeasure (r + r) := by
    rw [hval]
    have hexp : 0 < Real.exp (-((r + r : ℝ≥0) : ℝ)) := Real.exp_pos _
    have hcast : ((r + r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hcast] at hexp ⊢
    have hlhs :
        1 / (r : ℝ) - 1 / (2 * (r : ℝ) ^ 2) = (2 * (r : ℝ) - 1) / (2 * (r : ℝ) ^ 2) := by
      field_simp [hrpos.ne']
    have hrhs :
        2 * ((2 * (r : ℝ) - 1 + Real.exp (-(2 * (r : ℝ)))) / (2 * (r : ℝ)) ^ 2) =
          (2 * (r : ℝ) - 1 + Real.exp (-(2 * (r : ℝ)))) / (2 * (r : ℝ) ^ 2) := by
      field_simp [hrpos.ne']
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hlt_sq : 1 / (r : ℝ) - 1 / (2 * (r : ℝ) ^ 2) < (∫ n : ℕ, g n ∂poissonMeasure r) ^ 2 :=
    hstrict.trans_le hle
  have hpos_int : 0 < ∫ n : ℕ, g n ∂poissonMeasure r := by
    have h0 : 0 < (poissonMeasure r).real {0} * g 0 := by
      have hpm : 0 < (poissonMeasure r).real {0} :=
        poissonMeasure_real_singleton_pos 0 hr
      have hg0 : g 0 = 1 := by simp [g]
      rw [hg0, mul_one]
      exact hpm
    have hsum0 := hasSum_integral_poissonMeasure (r := r) (f := g) hg_int
    have hle_sum :
        (poissonMeasure r).real {0} * g 0 ≤
          ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) • g n := by
      have hterm0 :
          (poissonMeasure r).real {0} * g 0 =
            (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / ((0 : ℕ)! : ℝ)) • g 0 := by
        rw [poissonMeasure_real_singleton]
        simp [smul_eq_mul]
      rw [hterm0]
      exact hsum0.summable.le_tsum 0 fun n _ ↦ by
        rw [smul_eq_mul]
        exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact h0.trans_le (hle_sum.trans_eq hsum0.tsum_eq)
  exact (Real.sqrt_lt' hpos_int).mpr hlt_sq

/-! ### 3. High-Rate Asymptotic Upper Bound for Inverse Powers `(X + 1)⁻ᵏ` -/

private lemma inv_add_one_pow_taylor_bound (k : ℕ) {lam x : ℝ}
    (hlam : 0 < lam) (hx : lam / 2 ≤ x) :
    ((1 + x) ^ k)⁻¹ - ((1 + lam) ^ k)⁻¹ +
        (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ * (x - lam) ≤
      ((k : ℝ) * ((k : ℝ) + 1) / 2) * ((1 + lam / 2) ^ (k + 2))⁻¹ * (x - lam) ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ((1 + t) ^ k)⁻¹
  have hf_cont : ContDiffOn ℝ 2 f (Set.Ici (lam / 2)) := by
    have h1 : ContDiffOn ℝ 2 (fun t : ℝ ↦ (1 + t) ^ k) (Set.Ici (lam / 2)) :=
      ((contDiff_const.add contDiff_id).pow k).contDiffOn
    exact h1.inv fun t ht ↦ pow_ne_zero _ (by linarith [Set.mem_Ici.mp ht])
  rcases eq_or_ne x lam with rfl | hne
  · simp only [sub_self, mul_zero, add_zero, zero_pow (by positivity : 2 ≠ 0), le_refl]
  · have hsub_uIcc : Set.uIcc lam x ⊆ Set.Ici (lam / 2) := by
      intro t ht
      rw [Set.uIcc_comm] at ht
      have hmin : lam / 2 ≤ min x lam := le_min hx (by linarith)
      exact Set.mem_Ici.mpr (hmin.trans ht.1)
    have hcont_uIcc : ContDiffOn ℝ 2 f (Set.uIcc lam x) := hf_cont.mono hsub_uIcc
    have hf1_eq : ∀ t : ℝ, -1 < t →
        HasDerivAt f (-(k : ℝ) * ((1 + t) ^ (k + 1))⁻¹) t := by
      intro t ht
      have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ k) ((k : ℝ) * (1 + t) ^ (k - 1)) t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).fun_pow k
      have hpos : (1 + t) ^ k ≠ 0 := pow_ne_zero _ (by linarith)
      convert hpow.inv hpos using 1
      rcases k with _ | m
      · simp
      · have ht1 : 1 + t ≠ 0 := by linarith
        simp [pow_succ]
        field_simp [ht1]
        ring
    have hf2_eq : ∀ t : ℝ, -1 < t →
        HasDerivAt (fun s : ℝ ↦ -(k : ℝ) * ((1 + s) ^ (k + 1))⁻¹)
          ((k : ℝ) * ((k : ℝ) + 1) * ((1 + t) ^ (k + 2))⁻¹) t := by
      intro t ht
      have hpow :
          HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (1 + t) ^ k) t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).fun_pow (k + 1)
      have hpos : (1 + t) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by linarith)
      convert (hpow.inv hpos).const_mul (-(k : ℝ)) using 1
      have ht1 : 1 + t ≠ 0 := by linarith
      push_cast
      field_simp [ht1]
      ring
    have huniq_uIcc : UniqueDiffOn ℝ (Set.uIcc lam x) :=
      uniqueDiffOn_Icc (min_lt_max.mpr hne.symm)
    have hlam_mem : lam ∈ Set.uIcc lam x := Set.left_mem_uIcc
    have hf_cont_1 : ContDiffOn ℝ 1 f (Set.uIcc lam x) := hcont_uIcc.of_le (by norm_num)
    have hdiff_id1 :
        DifferentiableOn ℝ (iteratedDerivWithin 1 f (Set.uIcc lam x)) (Set.uIoo lam x) := by
      have hderiv_on : Set.EqOn (iteratedDerivWithin 1 f (Set.uIcc lam x))
          (fun t ↦ -(k : ℝ) * ((1 + t) ^ (k + 1))⁻¹) (Set.uIcc lam x) := by
        intro t ht
        have ht_ge : -1 < t := by linarith [Set.mem_Ici.mp (hsub_uIcc ht)]
        rw [iteratedDerivWithin_one,
          (hf1_eq t ht_ge).hasDerivWithinAt.derivWithin (huniq_uIcc t ht)]
      refine (DifferentiableOn.congr (f := fun t ↦ -(k : ℝ) * ((1 + t) ^ (k + 1))⁻¹)
        ?_ (fun t ht ↦ hderiv_on (Set.uIoo_subset_uIcc_self ht)))
      intro t ht
      have ht_ge : -1 < t := by
        linarith [Set.mem_Ici.mp (hsub_uIcc (Set.uIoo_subset_uIcc_self ht))]
      exact (hf2_eq t ht_ge).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange (f := f)
      (n := 1) hne.symm hf_cont_1 hdiff_id1
    have hf1_lam :
        iteratedDerivWithin 1 f (Set.uIcc lam x) lam =
          -(k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ := by
      rw [iteratedDerivWithin_one,
        (hf1_eq lam (by linarith)).hasDerivWithinAt.derivWithin (huniq_uIcc lam hlam_mem)]
    have htaylor_eval :
        taylorWithinEval f 1 (Set.uIcc lam x) lam x =
          ((1 + lam) ^ k)⁻¹ - (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ * (x - lam) := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.cast_zero, zero_add,
        Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul, pow_one, smul_eq_mul, hf1_lam]
      dsimp [f]
      ring
    have hc_pos_half : lam / 2 ≤ c :=
      Set.mem_Ici.mp (hsub_uIcc (Set.uIoo_subset_uIcc_self hc_mem))
    have hc_deriv2 :
        iteratedDerivWithin 2 f (Set.uIcc lam x) c =
          (k : ℝ) * ((k : ℝ) + 1) * ((1 + c) ^ (k + 2))⁻¹ := by
      have hc_uIcc : c ∈ Set.uIcc lam x := Set.uIoo_subset_uIcc_self hc_mem
      have hd1_eq : Set.EqOn (iteratedDerivWithin 1 f (Set.uIcc lam x))
          (fun t ↦ -(k : ℝ) * ((1 + t) ^ (k + 1))⁻¹) (Set.uIcc lam x) := by
        intro t ht
        have ht_ge : -1 < t := by linarith [Set.mem_Ici.mp (hsub_uIcc ht)]
        rw [iteratedDerivWithin_one,
          (hf1_eq t ht_ge).hasDerivWithinAt.derivWithin (huniq_uIcc t ht)]
      have hderiv_within :
          HasDerivWithinAt (iteratedDerivWithin 1 f (Set.uIcc lam x))
            ((k : ℝ) * ((k : ℝ) + 1) * ((1 + c) ^ (k + 2))⁻¹) (Set.uIcc lam x) c :=
        (hf2_eq c (by linarith)).hasDerivWithinAt.congr hd1_eq (hd1_eq hc_uIcc)
      rw [iteratedDerivWithin_succ, hderiv_within.derivWithin (huniq_uIcc c hc_uIcc)]
    have hpow_le : ((1 + c) ^ (k + 2))⁻¹ ≤ ((1 + lam / 2) ^ (k + 2))⁻¹ := by
      gcongr
    have hrem_eq :
        ((1 + x) ^ k)⁻¹ - ((1 + lam) ^ k)⁻¹ +
            (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ * (x - lam) =
          iteratedDerivWithin 2 f (Set.uIcc lam x) c * (x - lam) ^ 2 / 2 := by
      have hc_eq' : f x - taylorWithinEval f 1 (Set.uIcc lam x) lam x =
          iteratedDerivWithin 2 f (Set.uIcc lam x) c * (x - lam) ^ 2 / 2 := by
        simpa [Nat.factorial_two] using hc_eq
      rw [htaylor_eval] at hc_eq'
      dsimp [f] at hc_eq'
      linarith
    rw [hrem_eq, hc_deriv2]
    have hk0 : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
    have hsq0 : 0 ≤ (x - lam) ^ 2 := sq_nonneg _
    calc
      (k : ℝ) * ((k : ℝ) + 1) * ((1 + c) ^ (k + 2))⁻¹ * (x - lam) ^ 2 / 2
          ≤ (k : ℝ) * ((k : ℝ) + 1) * ((1 + lam / 2) ^ (k + 2))⁻¹ * (x - lam) ^ 2 / 2 := by
            gcongr
      _ = ((k : ℝ) * ((k : ℝ) + 1) / 2) * ((1 + lam / 2) ^ (k + 2))⁻¹ * (x - lam) ^ 2 := by
            ring

private lemma inv_add_one_pow_sub_taylor_le (k : ℕ) {lam x : ℝ}
    (hlam : 0 < lam) (hx : 0 ≤ x) :
    ((1 + x) ^ k)⁻¹ - ((1 + lam) ^ k)⁻¹ +
        (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ * (x - lam) ≤
      if lam / 2 ≤ x then
        ((k : ℝ) * ((k : ℝ) + 1) / 2) * ((1 + lam / 2) ^ (k + 2))⁻¹ * (x - lam) ^ 2
      else
        1 + (k : ℝ) := by
  split_ifs with hhalf
  · exact inv_add_one_pow_taylor_bound k hlam hhalf
  · have hnot : x < lam / 2 := lt_of_not_ge hhalf
    have h1x : ((1 + x) ^ k)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h1lam : 0 ≤ ((1 + lam) ^ k)⁻¹ := by positivity
    have hterm :
        (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ * (x - lam) ≤ (k : ℝ) := by
      have hneg : x - lam ≤ 0 := by linarith
      have hk0 : 0 ≤ (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ := by positivity
      exact (mul_nonpos_of_nonneg_of_nonpos hk0 hneg).trans (Nat.cast_nonneg k)
    linarith

private lemma bennettRate_neg_half_pos : 0 < bennettRate (-(1 / 2 : ℝ)) := by
  refine (bennettRate_nonneg_of_gt_neg_one (by norm_num)).lt_of_ne' ?_
  rw [bennettRate_def]
  have h1 : (1 : ℝ) + -(1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, Real.log_inv]
  have hlt : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2
  linarith

/-- Explicit quantitative upper bound for shifted inverse power moments of `poissonMeasure r` at
large rate: for `k ≥ 1`, `E[(X + 1)⁻ᵏ] ≤ r⁻ᵏ + C r⁻⁽ᵏ⁺¹⁾` for all `r ≥ Λ`. -/
theorem exists_integral_inv_add_one_pow_poissonMeasure_le (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > 0, ∃ Λ > 0, ∀ r : ℝ≥0, Λ ≤ (r : ℝ) →
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure r ≤
        (r : ℝ)⁻¹ ^ k + C * (r : ℝ)⁻¹ ^ (k + 1) := by
  have hbr_pos : 0 < bennettRate (-(1 / 2 : ℝ)) := bennettRate_neg_half_pos
  have hexp_isBigO :
      (fun lam : ℝ ↦ Real.exp (-bennettRate (-(1 / 2 : ℝ)) * lam)) =o[atTop]
        fun lam : ℝ ↦ lam⁻¹ ^ (k + 1) := by
    have h0 := isLittleO_exp_neg_mul_rpow_atTop hbr_pos (-((k + 1 : ℕ) : ℝ))
    refine h0.congr (fun _ ↦ rfl) fun lam ↦ ?_
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow]
  let C : ℝ := (k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1) + 1
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ lam : ℝ in atTop,
      (1 + (k : ℝ)) * Real.exp (-bennettRate (-(1 / 2 : ℝ)) * lam) ≤ lam⁻¹ ^ (k + 1) := by
    have h1 := ((hexp_isBigO.const_mul_left (1 + (k : ℝ))).bound zero_lt_one).and
      (eventually_gt_atTop (0 : ℝ))
    refine h1.mono fun lam ⟨hb, hpos⟩ ↦ ?_
    have hnorm1 :
        ‖(1 + (k : ℝ)) * Real.exp (-bennettRate (-(1 / 2 : ℝ)) * lam)‖ =
          (1 + (k : ℝ)) * Real.exp (-bennettRate (-(1 / 2 : ℝ)) * lam) :=
      Real.norm_of_nonneg (by positivity)
    have hnorm2 : ‖lam⁻¹ ^ (k + 1)‖ = lam⁻¹ ^ (k + 1) :=
      Real.norm_of_nonneg (by positivity)
    rw [hnorm1, hnorm2, one_mul] at hb
    exact hb
  obtain ⟨Λ₀, hΛ₀⟩ := eventually_atTop.1 hev
  refine ⟨C, hC, max Λ₀ 1, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := by
    have : (1 : ℝ) ≤ (r : ℝ) := (le_max_right _ _).trans hr
    exact NNReal.coe_pos.mp (by linarith)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := (le_max_right _ _).trans hr
  have hrΛ₀ : Λ₀ ≤ (r : ℝ) := (le_max_left _ _).trans hr
  let lam : ℝ := (r : ℝ)
  let c₁ : ℝ := ((k : ℝ) * ((k : ℝ) + 1) / 2) * ((1 + lam / 2) ^ (k + 2))⁻¹
  let g₁ : ℕ → ℝ := fun n ↦ ((1 + (n : ℝ)) ^ k)⁻¹
  let g₂ : ℕ → ℝ := fun n ↦
    (((1 + lam) ^ k)⁻¹ - (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ * ((n : ℝ) - lam)) +
      (c₁ * ((n : ℝ) - lam) ^ 2 +
        Set.indicator {n : ℕ | (n : ℝ) < lam / 2} (fun _ ↦ 1 + (k : ℝ)) n)
  have hg₁_int : Integrable g₁ (poissonMeasure r) := by
    convert integrable_inv_add_one_pow_poissonMeasure r k using 2 with n
    ring
  have hnat_memLp : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure r) := by
    have hmap := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
    exact (memLp_map_measure_iff (μ := poissonMeasure r) (f := (Nat.cast : ℕ → ℝ))
      (g := id) hmap.aestronglyMeasurable (by fun_prop)).1 hmap
  have hsub_int : Integrable (fun n : ℕ ↦ (n : ℝ) - lam) (poissonMeasure r) :=
    hnat_memLp.integrable one_le_two |>.sub (integrable_const lam)
  have hsq_int : Integrable (fun n : ℕ ↦ ((n : ℝ) - lam) ^ 2) (poissonMeasure r) := by
    have hmem := hnat_memLp.sub (memLp_const lam)
    simpa [Pi.pow_apply] using hmem.integrable_sq
  have hmset : MeasurableSet {n : ℕ | (n : ℝ) < lam / 2} :=
    MeasurableSpace.measurableSet_top
  have hind_int :
      Integrable (Set.indicator {n : ℕ | (n : ℝ) < lam / 2} (fun _ : ℕ ↦ 1 + (k : ℝ)))
        (poissonMeasure r) :=
    (integrable_const _).indicator hmset
  have hg₂_int : Integrable g₂ (poissonMeasure r) :=
    ((integrable_const _).sub (hsub_int.const_mul _)).add
      ((hsq_int.const_mul c₁).add hind_int)
  have hpt : ∀ n : ℕ, g₁ n ≤ g₂ n := by
    intro n
    have h0 := inv_add_one_pow_sub_taylor_le k hr_pos (Nat.cast_nonneg n)
    change ((1 + (n : ℝ)) ^ k)⁻¹ - ((1 + lam) ^ k)⁻¹ +
        (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ * ((n : ℝ) - lam) ≤
      if lam / 2 ≤ (n : ℝ) then c₁ * ((n : ℝ) - lam) ^ 2 else 1 + (k : ℝ) at h0
    dsimp [g₁, g₂]
    by_cases h : lam / 2 ≤ (n : ℝ)
    · simp only [h, ↓reduceIte] at h0
      have hind0 : 0 ≤ Set.indicator {m : ℕ | (m : ℝ) < lam / 2}
          (fun _ ↦ 1 + (k : ℝ)) n := Set.indicator_nonneg (fun _ _ ↦ by positivity) n
      linarith
    · simp only [h, ↓reduceIte] at h0
      have hlt : (n : ℝ) < lam / 2 := lt_of_not_ge h
      rw [Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ℝ) < lam / 2} from hlt)]
      have hsq0 : 0 ≤ c₁ * ((n : ℝ) - lam) ^ 2 := by positivity
      linarith
  have hint_le : ∫ n : ℕ, g₁ n ∂poissonMeasure r ≤ ∫ n : ℕ, g₂ n ∂poissonMeasure r :=
    integral_mono hg₁_int hg₂_int hpt
  have hmean_sub : ∫ n : ℕ, ((n : ℝ) - lam) ∂poissonMeasure r = 0 := by
    rw [integral_sub (hnat_memLp.integrable one_le_two) (integrable_const lam),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      TauCeti.Probability.integral_natCast_poissonMeasure, sub_self]
  have hvar_sub : ∫ n : ℕ, ((n : ℝ) - lam) ^ 2 ∂poissonMeasure r = lam := by
    have hvar := TauCeti.Probability.variance_natCast_poissonMeasure r
    rw [variance_eq_integral hnat_memLp.aemeasurable,
      TauCeti.Probability.integral_natCast_poissonMeasure] at hvar
    simpa [Pi.pow_apply] using hvar
  have htail_prob :
      (poissonMeasure r).real {n : ℕ | (n : ℝ) < lam / 2} ≤
        Real.exp (-bennettRate (-(1 / 2 : ℝ)) * lam) := by
    have hsub_set : {n : ℕ | (n : ℝ) < lam / 2} ⊆ {n : ℕ | (n : ℝ) - lam ≤ -(lam / 2)} := by
      intro n hn
      change (n : ℝ) < lam / 2 at hn
      change (n : ℝ) - lam ≤ -(lam / 2)
      linarith
    have hmono := measureReal_mono hsub_set (μ := poissonMeasure r)
    have hben := poissonMeasure_real_sub_le_neg_le_exp_bennettRate hr_pos
      (t := lam / 2) (by positivity) (by linarith [hr_pos])
    refine hmono.trans (hben.trans_eq ?_)
    have hdiv : -(lam / 2) / lam = -(1 / 2 : ℝ) := by
      have hne : lam ≠ 0 := by positivity
      field_simp [hne]
    rw [hdiv]
    dsimp [lam]
    congr 1
    ring
  have hg₂_eq :
      ∫ n : ℕ, g₂ n ∂poissonMeasure r =
        ((1 + lam) ^ k)⁻¹ + c₁ * lam +
          (1 + (k : ℝ)) * (poissonMeasure r).real {n : ℕ | (n : ℝ) < lam / 2} := by
    let p₁ : ℕ → ℝ := fun _ ↦ ((1 + lam) ^ k)⁻¹
    let p₂ : ℕ → ℝ := fun n ↦ (k : ℝ) * ((1 + lam) ^ (k + 1))⁻¹ * ((n : ℝ) - lam)
    let p₃ : ℕ → ℝ := fun n ↦ c₁ * ((n : ℝ) - lam) ^ 2
    let p₄ : ℕ → ℝ := Set.indicator {n : ℕ | (n : ℝ) < lam / 2} (fun _ : ℕ ↦ 1 + (k : ℝ))
    have h1 : Integrable p₁ (poissonMeasure r) := integrable_const _
    have h2 : Integrable p₂ (poissonMeasure r) := hsub_int.const_mul _
    have h3 : Integrable p₃ (poissonMeasure r) := hsq_int.const_mul c₁
    have h12 : Integrable (fun n ↦ p₁ n - p₂ n) (poissonMeasure r) := h1.sub h2
    have h34 : Integrable (fun n ↦ p₃ n + p₄ n) (poissonMeasure r) := h3.add hind_int
    change ∫ n : ℕ, (p₁ n - p₂ n) + (p₃ n + p₄ n) ∂poissonMeasure r = _
    rw [integral_add (f := fun n ↦ p₁ n - p₂ n) (g := fun n ↦ p₃ n + p₄ n) h12 h34,
      integral_sub h1 h2, integral_add h3 hind_int]
    have hp1 : ∫ n : ℕ, p₁ n ∂poissonMeasure r = ((1 + lam) ^ k)⁻¹ := by
      simp [p₁, integral_const, probReal_univ]
    have hp2 : ∫ n : ℕ, p₂ n ∂poissonMeasure r = 0 := by
      simp [p₂, integral_const_mul, hmean_sub]
    have hp3 : ∫ n : ℕ, p₃ n ∂poissonMeasure r = c₁ * lam := by
      simp [p₃, integral_const_mul, hvar_sub]
    have hp4 : ∫ n : ℕ, p₄ n ∂poissonMeasure r =
        (1 + (k : ℝ)) * (poissonMeasure r).real {n : ℕ | (n : ℝ) < lam / 2} := by
      simp [p₄, integral_indicator hmset, smul_eq_mul, mul_comm]
    rw [hp1, hp2, hp3, hp4]
    ring
  have hc₁_lam :
      c₁ * lam ≤ ((k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) * lam⁻¹ ^ (k + 1) := by
    have hlow : lam / 2 ≤ 1 + lam / 2 := by linarith
    have hpow_le : (lam / 2) ^ (k + 2) ≤ (1 + lam / 2) ^ (k + 2) :=
      pow_le_pow_left₀ (by positivity) hlow (k + 2)
    have hinv_le : ((1 + lam / 2) ^ (k + 2))⁻¹ ≤ ((lam / 2) ^ (k + 2))⁻¹ :=
      inv_anti₀ (by positivity) hpow_le
    calc
      c₁ * lam
          ≤ ((k : ℝ) * ((k : ℝ) + 1) / 2) * ((lam / 2) ^ (k + 2))⁻¹ * lam := by
            dsimp [c₁]
            gcongr
      _ = ((k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) * lam⁻¹ ^ (k + 1) := by
            have hlam_ne : lam ≠ 0 := by positivity
            rw [div_pow, inv_div, inv_pow]
            have h2pow : (2 : ℝ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
            have hlampow : lam ^ (k + 2) = lam * lam ^ (k + 1) := by ring
            rw [h2pow, hlampow]
            field_simp [hlam_ne]
  have hf_lam : ((1 + lam) ^ k)⁻¹ ≤ lam⁻¹ ^ k := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) k)
  have htail_term :
      (1 + (k : ℝ)) * (poissonMeasure r).real {n : ℕ | (n : ℝ) < lam / 2} ≤
        lam⁻¹ ^ (k + 1) :=
    (mul_le_mul_of_nonneg_left htail_prob (by positivity)).trans (hΛ₀ r hrΛ₀)
  have hg₁_eq :
      ∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure r = ∫ n : ℕ, g₁ n ∂poissonMeasure r := by
    refine integral_congr_ae (ae_of_all _ fun n ↦ ?_)
    simp [g₁, add_comm]
  rw [hg₁_eq]
  refine hint_le.trans ?_
  rw [hg₂_eq]
  calc
    ((1 + lam) ^ k)⁻¹ + c₁ * lam +
        (1 + (k : ℝ)) * (poissonMeasure r).real {n : ℕ | (n : ℝ) < lam / 2}
        ≤ lam⁻¹ ^ k +
            ((k : ℝ) * ((k : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) * lam⁻¹ ^ (k + 1) +
            lam⁻¹ ^ (k + 1) := by gcongr
    _ = (r : ℝ)⁻¹ ^ k + C * (r : ℝ)⁻¹ ^ (k + 1) := by
          dsimp [C, lam]
          ring

/-- Asymptotic `O(λ^{-(k+1)})` excess bound for `E[(X + 1)⁻ᵏ]` over `λ⁻ᵏ` as `λ → ∞` for
any `k ≥ 1`. -/
theorem integral_inv_add_one_pow_poissonMeasure_isBigO (k : ℕ) (hk : 1 ≤ k) :
    (fun lam : ℝ ↦
        max 0 ((∫ n : ℕ, (((n : ℝ) + 1) ^ k)⁻¹ ∂poissonMeasure lam.toNNReal) - lam⁻¹ ^ k)) =O[atTop]
      fun lam : ℝ ↦ lam⁻¹ ^ (k + 1) := by
  obtain ⟨C, hC, Λ, hΛ, hbound⟩ := exists_integral_inv_add_one_pow_poissonMeasure_le k hk
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max Λ 1)] with lam hlam
  have hlam1 : 1 ≤ lam := (le_max_right _ _).trans hlam
  have hlam0 : 0 ≤ lam := by linarith
  have hcoe : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal lam hlam0
  have hle := hbound lam.toNNReal (by rw [hcoe]; exact (le_max_left _ _).trans hlam)
  rw [hcoe] at hle
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg (by positivity)]
  refine max_le (by positivity) ?_
  linarith

/-- Concrete non-vacuity witness at rate `r = 1`: `E[(X + 1)⁻¹] = 1 - exp (-1)`. -/
theorem integral_inv_add_one_poissonMeasure_one :
    ∫ n : ℕ, ((n : ℝ) + 1)⁻¹ ∂poissonMeasure 1 = 1 - Real.exp (-1) := by
  simpa using integral_inv_add_one_poissonMeasure (r := 1) zero_lt_one

end ProbabilityTheory
