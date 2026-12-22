module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial

/-!
# Odd Binomial Expansion and Half-Integer Hypergeometric Reductions

This module formalizes the classical odd-binomial to Gauss hypergeometric reduction
(Magnus–Oberhettinger–Soni, 1966, p. 39) together with its Legendre Gamma-duplication
specialization for three-dimensional radial Poisson identities:

1. **Algebraic odd-binomial reduction over characteristic-zero fields**:
   `Ring.choose (1 - 2 * a) (2 * k + 1) =`
   `(1 - 2 * a) * ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) k`,
   termwise odd pairing `Ring.choose_sub_one_sub_two_mul_neg_pow_odd`, and finite partial-sum
   pairing `Ring.sum_range_two_mul_choose_one_sub_two_mul_sub_neg`.
2. **Complex and real unit-ball identities**: on `‖z‖ < 1` over `ℂ`
   (`Complex.sub_cpow_odd_binomial`) and on `|x| < 1` over `ℝ` (`Real.sub_rpow_odd_binomial`),
   `(1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a) =`
   `2 * z * (1 - 2 * a) * ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (z ^ 2)`,
   together with the guarded inverted forms `Complex.ordinaryHypergeometric_half_add_three_halves`
   and `Real.ordinaryHypergeometric_half_add_three_halves` when `a ≠ 1 / 2` and `z ≠ 0`.
3. **Legendre Gamma ratio specialization and radial Poisson identity**: for `-(1 / 2) < ϑ`,
   `Real.Gamma (3 / 2 + ϑ) * Real.Gamma (1 + ϑ) / (Real.Gamma (3 / 2) * Real.Gamma (1 + 2 * ϑ))`
   `= (2 : ℝ) ^ (-2 * ϑ) * (1 + 2 * ϑ)`,
   and its combination with `Real.sub_rpow_odd_binomial` at `a = -ϑ` in both division-free
   (`Real.mul_gamma_ratio_mul_ordinaryHypergeometric_three_halves`) and `x ≠ 0`-guarded
   (`Real.gamma_ratio_mul_ordinaryHypergeometric_three_halves`) forms.

## Main declarations

* `Ring.choose_two_mul_add_one_one_sub_two_mul`,
  `Ring.choose_sub_one_sub_two_mul_neg_pow_odd`,
  `Ring.sum_range_two_mul_choose_one_sub_two_mul_sub_neg`.
* `Complex.sub_cpow_odd_binomial`, `Complex.ordinaryHypergeometric_half_add_three_halves`.
* `Real.sub_rpow_odd_binomial`, `Real.ordinaryHypergeometric_half_add_three_halves`.
* `Real.gamma_three_halves_add_mul_gamma_one_add`,
  `Real.mul_gamma_ratio_mul_ordinaryHypergeometric_three_halves`,
  `Real.gamma_ratio_mul_ordinaryHypergeometric_three_halves`.

## References

* W. Magnus, F. Oberhettinger, and R. P. Soni, *Formulas and Theorems for the Special
  Functions of Mathematical Physics*, 3rd ed., Springer-Verlag, Berlin/Heidelberg, 1966, p. 39.
* Congwen Liu, Heng Xu, *Lipschitz continuity of the solutions to the Dirichlet problems for the
  invariant Laplacians*, arXiv:2304.07760 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Nat

/-! ### 1. Algebraic Odd Binomial Coefficients and Pairing -/

namespace Ring

private lemma choose_succ_right_field {K : Type*} [Field K] [CharZero K] (r : K) (n : ℕ) :
    ((n + 1 : ℕ) : K) * Ring.choose r (n + 1) = Ring.choose r n * (r - n) := by
  simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] using Ring.choose_smul_choose r (Nat.le_add_right n 1)

private lemma three_halves_add_nat_ne_zero {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (3 / 2 : K) + k ≠ 0 := by
  intro h
  have h2 : ((2 * k + 3 : ℕ) : K) = 0 := by
    push_cast
    linear_combination 2 * h
  exact absurd h2 (Nat.cast_ne_zero.mpr (by omega))

private lemma ordinaryHypergeometricCoefficient_succ {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hc : ∀ j : ℕ, c + j ≠ 0) (k : ℕ) :
    ((k : K) + 1) * (c + k) * ordinaryHypergeometricCoefficient a b c (k + 1) =
      (a + k) * (b + k) * ordinaryHypergeometricCoefficient a b c k := by
  have hpc : (ascPochhammer K k).eval c ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩
    exact hc j (by linear_combination hj)
  have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hk1, hfac, hc k, hpc]

/-- Over any field `K` of characteristic zero, the odd generalized binomial coefficient
`Ring.choose (1 - 2 * a) (2 * k + 1)` reduces to
`(1 - 2 * a) * ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) k`. -/
theorem choose_two_mul_add_one_one_sub_two_mul {K : Type*} [Field K] [CharZero K]
    (a : K) (k : ℕ) :
    Ring.choose (1 - 2 * a) (2 * k + 1) =
      (1 - 2 * a) * ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) k := by
  induction k with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ k ih =>
    have h1 := choose_succ_right_field (1 - 2 * a) (2 * k + 1)
    have h2 := choose_succ_right_field (1 - 2 * a) (2 * k + 2)
    have hstep : ((2 * k + 2 : ℕ) : K) * ((2 * k + 3 : ℕ) : K) *
        Ring.choose (1 - 2 * a) (2 * (k + 1) + 1) =
        Ring.choose (1 - 2 * a) (2 * k + 1) *
          ((1 - 2 * a - ((2 * k + 1 : ℕ) : K)) * (1 - 2 * a - ((2 * k + 2 : ℕ) : K))) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      linear_combination ((2 * k + 2 : ℕ) : K) * h2 +
        (1 - 2 * a - ((2 * k + 2 : ℕ) : K)) * h1
    have hnum : (1 - 2 * a - ((2 * k + 1 : ℕ) : K)) * (1 - 2 * a - ((2 * k + 2 : ℕ) : K)) =
        4 * (a + k) * (a + 1 / 2 + k) := by
      push_cast
      ring
    have hden : ((2 * k + 2 : ℕ) : K) * ((2 * k + 3 : ℕ) : K) =
        4 * ((k : K) + 1) * ((3 / 2 : K) + k) := by
      push_cast
      ring
    have hne : (4 : K) * ((k : K) + 1) * ((3 / 2 : K) + k) ≠ 0 := by
      rw [← hden]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hcoeff := ordinaryHypergeometricCoefficient_succ a (a + 1 / 2) (3 / 2)
      three_halves_add_nat_ne_zero k
    rw [hden, hnum, ih] at hstep
    apply mul_left_cancel₀ hne
    calc (4 * ((k : K) + 1) * ((3 / 2 : K) + k)) *
          Ring.choose (1 - 2 * a) (2 * (k + 1) + 1)
        = (1 - 2 * a) * ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) k *
            (4 * (a + k) * (a + 1 / 2 + k)) := hstep
      _ = 4 * (1 - 2 * a) *
            ((a + k) * (a + 1 / 2 + k) *
              ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) k) := by ring
      _ = 4 * (1 - 2 * a) *
            (((k : K) + 1) * ((3 / 2 : K) + k) *
              ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) (k + 1)) := by rw [hcoeff]
      _ = (4 * ((k : K) + 1) * ((3 / 2 : K) + k)) *
            ((1 - 2 * a) * ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) (k + 1)) := by
          ring

/-- Odd-index term pairing for the antisymmetric binomial expansion `(1 + z) ^ (1 - 2 * a) -
(1 - z) ^ (1 - 2 * a)` over a field of characteristic zero. -/
theorem choose_sub_one_sub_two_mul_neg_pow_odd {K : Type*} [Field K] [CharZero K]
    (a z : K) (k : ℕ) :
    Ring.choose (1 - 2 * a) (2 * k + 1) * z ^ (2 * k + 1) -
        Ring.choose (1 - 2 * a) (2 * k + 1) * (-z) ^ (2 * k + 1) =
      2 * z * (1 - 2 * a) *
        (ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) k * (z ^ 2) ^ k) := by
  have hodd : (-z) ^ (2 * k + 1) = -(z ^ (2 * k + 1)) := by
    rw [pow_succ, (even_two.mul_right k).neg_pow]; ring
  rw [hodd, choose_two_mul_add_one_one_sub_two_mul, pow_succ', ← pow_mul]
  ring

/-- Finite partial-sum pairing of the first `2 * N` terms of the antisymmetric binomial series:
even-index terms cancel identically and odd-index terms assemble into the `N`-term truncated
`₂F₁(a, a + 1 / 2; 3 / 2; z ^ 2)` sum. -/
theorem sum_range_two_mul_choose_one_sub_two_mul_sub_neg {K : Type*} [Field K] [CharZero K]
    (a z : K) (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N),
        (Ring.choose (1 - 2 * a) n * z ^ n - Ring.choose (1 - 2 * a) n * (-z) ^ n) =
      2 * z * (1 - 2 * a) *
        ∑ k ∈ Finset.range N,
          ordinaryHypergeometricCoefficient a (a + 1 / 2) (3 / 2) k * (z ^ 2) ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      (even_two.mul_right N).neg_pow, sub_self, add_zero,
      choose_sub_one_sub_two_mul_neg_pow_odd, mul_add]

end Ring

/-! ### 2. Complex and Real Odd Binomial Hypergeometric Identities -/

section RCLikeBridge

private lemma sub_odd_binomial_of_hasSum {𝕂 : Type*} [RCLike 𝕂] (a : 𝕂) {z s₁ s₂ : 𝕂}
    (hz : ‖z‖ < 1)
    (h₁ : HasSum (fun n : ℕ ↦ Ring.choose (1 - 2 * a) n * z ^ n) s₁)
    (h₂ : HasSum (fun n : ℕ ↦ Ring.choose (1 - 2 * a) n * (-z) ^ n) s₂) :
    s₁ - s₂ =
      2 * z * (1 - 2 * a) * ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (z ^ 2) := by
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hhg := (hasSum_ordinaryHypergeometric a (a + 1 / 2) (3 / 2) hz2).mul_left
    (2 * z * (1 - 2 * a))
  have heven : HasSum
      (fun k : ℕ ↦ Ring.choose (1 - 2 * a) (2 * k) * z ^ (2 * k) -
        Ring.choose (1 - 2 * a) (2 * k) * (-z) ^ (2 * k)) 0 :=
    hasSum_zero.congr_fun fun k ↦ by
      rw [(even_two.mul_right k).neg_pow, sub_self]
  have hodd : HasSum
      (fun k : ℕ ↦ Ring.choose (1 - 2 * a) (2 * k + 1) * z ^ (2 * k + 1) -
        Ring.choose (1 - 2 * a) (2 * k + 1) * (-z) ^ (2 * k + 1))
      (2 * z * (1 - 2 * a) * ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (z ^ 2)) :=
    hhg.congr_fun fun k ↦ by
      rw [Ring.choose_sub_one_sub_two_mul_neg_pow_odd a z k, mul_assoc]
  simpa only [zero_add] using (h₁.sub h₂).unique (heven.even_add_odd hodd)

end RCLikeBridge

namespace Complex

/-- **Odd binomial / Gauss hypergeometric reduction over `ℂ`**: for every `a : ℂ` and `z : ℂ`
with `‖z‖ < 1`,
`(1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a) =`
`2 * z * (1 - 2 * a) * ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (z ^ 2)`. -/
theorem sub_cpow_odd_binomial (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a) =
      2 * z * (1 - 2 * a) * ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (z ^ 2) := by
  have hz_ball : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr hz
  have hnz_ball : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hz
  have h₁ := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := 1 - 2 * a)).hasSum hz_ball
  have h₂ := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := 1 - 2 * a)).hasSum hnz_ball
  rw [zero_add] at h₁ h₂
  rw [← sub_eq_add_neg] at h₂
  refine sub_odd_binomial_of_hasSum a hz ?_ ?_
  · simpa only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul] using h₁
  · simpa only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul] using h₂

/-- Guarded inverted form over `ℂ`: when `a ≠ 1 / 2`, `z ≠ 0`, and `‖z‖ < 1`,
`ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (z ^ 2) =`
`((1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a)) / (2 * z * (1 - 2 * a))`. -/
theorem ordinaryHypergeometric_half_add_three_halves {a z : ℂ} (ha : a ≠ 1 / 2) (hz0 : z ≠ 0)
    (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (z ^ 2) =
      ((1 + z) ^ (1 - 2 * a) - (1 - z) ^ (1 - 2 * a)) / (2 * z * (1 - 2 * a)) := by
  have h12a : 1 - 2 * a ≠ 0 := by
    intro h
    apply ha
    linear_combination -h / 2
  have hden : 2 * z * (1 - 2 * a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hz0) h12a
  exact (eq_div_iff hden).mpr (by
    rw [mul_comm, ← sub_cpow_odd_binomial a hz])

end Complex

namespace Real

/-- **Odd binomial / Gauss hypergeometric reduction over `ℝ`**: for every `a : ℝ` and `x : ℝ`
with `|x| < 1`,
`(1 + x) ^ (1 - 2 * a) - (1 - x) ^ (1 - 2 * a) =`
`2 * x * (1 - 2 * a) * ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (x ^ 2)`. -/
theorem sub_rpow_odd_binomial (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    (1 + x) ^ (1 - 2 * a) - (1 - x) ^ (1 - 2 * a) =
      2 * x * (1 - 2 * a) * ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (x ^ 2) := by
  have hx_ball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hx
  have hnx_ball : -x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hx
  have h₁ := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 - 2 * a)).hasSum hx_ball
  have h₂ := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := 1 - 2 * a)).hasSum hnx_ball
  rw [zero_add] at h₁ h₂
  rw [← sub_eq_add_neg] at h₂
  refine sub_odd_binomial_of_hasSum a (by simpa [Real.norm_eq_abs] using hx) ?_ ?_
  · simpa only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul] using h₁
  · simpa only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul] using h₂

/-- Guarded inverted form over `ℝ`: when `a ≠ 1 / 2`, `x ≠ 0`, and `|x| < 1`,
`ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (x ^ 2) =`
`((1 + x) ^ (1 - 2 * a) - (1 - x) ^ (1 - 2 * a)) / (2 * x * (1 - 2 * a))`. -/
theorem ordinaryHypergeometric_half_add_three_halves {a x : ℝ} (ha : a ≠ 1 / 2) (hx0 : x ≠ 0)
    (hx : |x| < 1) :
    ordinaryHypergeometric a (a + 1 / 2) (3 / 2) (x ^ 2) =
      ((1 + x) ^ (1 - 2 * a) - (1 - x) ^ (1 - 2 * a)) / (2 * x * (1 - 2 * a)) := by
  have h12a : 1 - 2 * a ≠ 0 := by
    intro h
    apply ha
    linear_combination -h / 2
  have hden : 2 * x * (1 - 2 * a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hx0) h12a
  exact (eq_div_iff hden).mpr (by
    rw [mul_comm, ← sub_rpow_odd_binomial a hx])

/-! ### 3. Legendre Gamma Ratio Specialization and Radial Poisson Identity -/

/-- **Legendre Gamma ratio specialization**: for `-(1 / 2) < ϑ`,
`Γ(3 / 2 + ϑ) * Γ(1 + ϑ) / (Γ(3 / 2) * Γ(1 + 2 * ϑ)) = 2 ^ (-2 * ϑ) * (1 + 2 * ϑ)`. -/
theorem gamma_three_halves_add_mul_gamma_one_add {ϑ : ℝ} (hϑ : -(1 / 2) < ϑ) :
    Real.Gamma (3 / 2 + ϑ) * Real.Gamma (1 + ϑ) /
        (Real.Gamma (3 / 2) * Real.Gamma (1 + 2 * ϑ)) =
      (2 : ℝ) ^ (-2 * ϑ) * (1 + 2 * ϑ) := by
  have hpos : 0 < 1 + 2 * ϑ := by linarith
  have hdup := Real.Gamma_two_mul_eq (1 + ϑ)
  rw [show 2 * (1 + ϑ) = (1 + 2 * ϑ) + 1 by ring,
    show 1 + ϑ + 1 / 2 = 3 / 2 + ϑ by ring,
    show (1 + 2 * ϑ) + 1 - 1 = 1 + 2 * ϑ by ring,
    Real.Gamma_add_one hpos.ne'] at hdup
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG32_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG12_pos : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG_pos : 0 < Real.Gamma (1 + 2 * ϑ) := Real.Gamma_pos_of_pos hpos
  have hpow : (2 : ℝ) ^ (1 + 2 * ϑ) * (2 : ℝ) ^ (-2 * ϑ) = 2 := by
    rw [← Real.rpow_add two_pos, show (1 + 2 * ϑ) + (-2 * ϑ) = 1 by ring, Real.rpow_one]
  rw [div_eq_iff (mul_ne_zero hG32_pos.ne' hG_pos.ne')]
  have hmul := congrArg (· * Real.Gamma (1 / 2)) hdup
  rw [mul_assoc ((2 : ℝ) ^ (1 + 2 * ϑ)), div_mul_cancel₀ _ hG12_pos.ne'] at hmul
  have hstep : Real.Gamma (3 / 2 + ϑ) * Real.Gamma (1 + ϑ) * (2 : ℝ) ^ (1 + 2 * ϑ) =
      (1 + 2 * ϑ) * Real.Gamma (1 + 2 * ϑ) * (2 * Real.Gamma (3 / 2)) := by
    rw [hG32]
    linear_combination -hmul
  have hmul2 := congrArg (· * (2 : ℝ) ^ (-2 * ϑ)) hstep
  rw [mul_assoc, hpow] at hmul2
  linear_combination hmul2 / 2

/-- **Division-free Gamma-weighted odd hypergeometric identity**: for `-(1 / 2) < ϑ` and `|x| < 1`,
`x * ((Γ(3 / 2 + ϑ) * Γ(1 + ϑ) / (Γ(3 / 2) * Γ(1 + 2 * ϑ))) * ₂F₁(-ϑ, 1 / 2 - ϑ; 3 / 2; x ^ 2)) =`
`2 ^ (-1 - 2 * ϑ) * ((1 + x) ^ (1 + 2 * ϑ) - (1 - x) ^ (1 + 2 * ϑ))`. -/
theorem mul_gamma_ratio_mul_ordinaryHypergeometric_three_halves {ϑ x : ℝ}
    (hϑ : -(1 / 2) < ϑ) (hx : |x| < 1) :
    x * ((Real.Gamma (3 / 2 + ϑ) * Real.Gamma (1 + ϑ) /
        (Real.Gamma (3 / 2) * Real.Gamma (1 + 2 * ϑ))) *
        ordinaryHypergeometric (-ϑ) (1 / 2 - ϑ) (3 / 2) (x ^ 2)) =
      (2 : ℝ) ^ (-1 - 2 * ϑ) * ((1 + x) ^ (1 + 2 * ϑ) - (1 - x) ^ (1 + 2 * ϑ)) := by
  have hsub := sub_rpow_odd_binomial (-ϑ) hx
  rw [show 1 - 2 * (-ϑ) = 1 + 2 * ϑ by ring,
    show -ϑ + 1 / 2 = 1 / 2 - ϑ by ring] at hsub
  have hpow : (2 : ℝ) ^ (-1 - 2 * ϑ) * 2 = (2 : ℝ) ^ (-2 * ϑ) := by
    rw [show (-1 - 2 * ϑ : ℝ) = -2 * ϑ + (-1) by ring, Real.rpow_add two_pos,
      Real.rpow_neg_one]
    ring
  rw [gamma_three_halves_add_mul_gamma_one_add hϑ, hsub]
  calc x * ((2 : ℝ) ^ (-2 * ϑ) * (1 + 2 * ϑ) *
          ordinaryHypergeometric (-ϑ) (1 / 2 - ϑ) (3 / 2) (x ^ 2))
      = ((2 : ℝ) ^ (-2 * ϑ)) * (x * (1 + 2 * ϑ) *
          ordinaryHypergeometric (-ϑ) (1 / 2 - ϑ) (3 / 2) (x ^ 2)) := by ring
    _ = ((2 : ℝ) ^ (-1 - 2 * ϑ) * 2) * (x * (1 + 2 * ϑ) *
          ordinaryHypergeometric (-ϑ) (1 / 2 - ϑ) (3 / 2) (x ^ 2)) := by rw [hpow]
    _ = (2 : ℝ) ^ (-1 - 2 * ϑ) * (2 * x * (1 + 2 * ϑ) *
          ordinaryHypergeometric (-ϑ) (1 / 2 - ϑ) (3 / 2) (x ^ 2)) := by ring

/-- **Guarded Gamma-weighted odd hypergeometric identity**: for `-(1 / 2) < ϑ`, `x ≠ 0`, and
`|x| < 1`,
`(Γ(3 / 2 + ϑ) * Γ(1 + ϑ) / (Γ(3 / 2) * Γ(1 + 2 * ϑ))) * ₂F₁(-ϑ, 1 / 2 - ϑ; 3 / 2; x ^ 2) =`
`2 ^ (-1 - 2 * ϑ) * (((1 + x) ^ (1 + 2 * ϑ) - (1 - x) ^ (1 + 2 * ϑ)) / x)`. -/
theorem gamma_ratio_mul_ordinaryHypergeometric_three_halves {ϑ x : ℝ}
    (hϑ : -(1 / 2) < ϑ) (hx0 : x ≠ 0) (hx : |x| < 1) :
    (Real.Gamma (3 / 2 + ϑ) * Real.Gamma (1 + ϑ) /
        (Real.Gamma (3 / 2) * Real.Gamma (1 + 2 * ϑ))) *
        ordinaryHypergeometric (-ϑ) (1 / 2 - ϑ) (3 / 2) (x ^ 2) =
      (2 : ℝ) ^ (-1 - 2 * ϑ) * (((1 + x) ^ (1 + 2 * ϑ) - (1 - x) ^ (1 + 2 * ϑ)) / x) := by
  apply mul_left_cancel₀ hx0
  rw [mul_gamma_ratio_mul_ordinaryHypergeometric_three_halves hϑ hx]
  field_simp [hx0]

end Real
