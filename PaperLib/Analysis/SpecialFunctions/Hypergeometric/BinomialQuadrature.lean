module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hypergeometric Antiderivatives and Quadrature of Binomial Powers

This module develops closed-form Gauss hypergeometric antiderivatives and definite interval
integrals for real binomial powers of the form `(1 - c * z ^ 2) ^ α` and `(A - λ * z ^ 2) ^ α`:

1. **Pochhammer ratio identity**: `(1 / 2)_k / (3 / 2)_k = 1 / (2 * k + 1)`
   (`Real.ascPochhammer_half_div_three_halves`) and the explicit series coefficient formula
   `Real.ordinaryHypergeometricCoefficient_half_three_halves`.
2. **Euler-operator identity and antiderivative**: on `|w| < 1`,
   `₂F₁(1 / 2, -α; 3 / 2; w) + 2 * w * (d/dw) ₂F₁(1 / 2, -α; 3 / 2; w) = (1 - w) ^ α`
   (`Real.ordinaryHypergeometric_add_two_mul_deriv_eq_one_sub_rpow`), yielding the chain-rule
   antiderivative `HasDerivAt` and definite integral of `(1 - c * z ^ 2) ^ α` and
   `(A - λ * z ^ 2) ^ α` in terms of `z * ₂F₁(1 / 2, -α; 3 / 2; c * z ^ 2)`.
3. **Power series and elementary specializations**: explicit odd power series for
   `z * ₂F₁(1 / 2, -α; 3 / 2; c * z ^ 2)`
   (`Real.hasSum_mul_ordinaryHypergeometric_half_three_halves`), leading coefficient formulas at
   `k = 0, 1, 2`, and the exact polynomial reductions at `α = 0` and `α = 1`.

## Main declarations

* `Real.ascPochhammer_half_div_three_halves`,
  `Real.ordinaryHypergeometricCoefficient_half_three_halves`,
  `Real.ordinaryHypergeometricCoefficient_half_three_halves_zero`,
  `Real.ordinaryHypergeometricCoefficient_half_three_halves_one`,
  `Real.ordinaryHypergeometricCoefficient_half_three_halves_two`.
* `Real.ordinaryHypergeometric_add_two_mul_deriv_eq_one_sub_rpow`,
  `Real.hasDerivAt_mul_ordinaryHypergeometric_half_three_halves`,
  `Real.integral_one_sub_mul_sq_rpow`,
  `Real.hasDerivAt_rpow_mul_ordinaryHypergeometric_sub_sq`,
  `Real.integral_sub_mul_sq_rpow`.
* `Real.hasSum_mul_ordinaryHypergeometric_half_three_halves`,
  `Real.ordinaryHypergeometric_half_zero_three_halves`,
  `Real.ordinaryHypergeometric_half_neg_one_three_halves`,
  `Real.hasDerivAt_ordinaryHypergeometric_half_neg_one`.

## References

* Manjit Singh, Radhika, *Exact self similar solutions for nonlinear coupled heat elastic wave
  systems with temperature dependent material properties*, arXiv:2607.02534 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped Nat

namespace Real

/-! ### 1. Pochhammer Ratio and Coefficient Formulas -/
section PochhammerRatio

/-- For every `k : ℕ`, the Pochhammer ratio `(1 / 2)_k / (3 / 2)_k` equals `1 / (2 * k + 1)`. -/
theorem ascPochhammer_half_div_three_halves (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2) / (ascPochhammer ℝ k).eval (3 / 2) =
      1 / (2 * (k : ℝ) + 1) := by
  have hne_c : (ascPochhammer ℝ k).eval (3 / 2) ≠ 0 :=
    (ascPochhammer_pos k (3 / 2) (by norm_num)).ne'
  have hne_den : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hsucc := ascPochhammer_eval_succ k (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℝ) + (k : ℝ) = (2 * (k : ℝ) + 1) / 2 by ring] at hsucc
  rw [div_eq_div_iff hne_c hne_den]
  linear_combination -2 * hsucc

/-- Closed form of the `n`-th hypergeometric coefficient of `₂F₁(1 / 2, -α; 3 / 2; ·)`:
`((1 / 2)_n * (-α)_n) / ((3 / 2)_n * n!) = (-α)_n / ((2 * n + 1) * n!)`. -/
theorem ordinaryHypergeometricCoefficient_half_three_halves (α : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-α) (3 / 2) n =
      (ascPochhammer ℝ n).eval (-α) / ((2 * (n : ℝ) + 1) * (n ! : ℝ)) := by
  have hratio := ascPochhammer_half_div_three_halves n
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hden_ne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  rw [ordinaryHypergeometricCoefficient]
  calc (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 / 2) * (ascPochhammer ℝ n).eval (-α) *
        ((ascPochhammer ℝ n).eval (3 / 2))⁻¹
      = ((ascPochhammer ℝ n).eval (1 / 2) / (ascPochhammer ℝ n).eval (3 / 2)) *
          ((ascPochhammer ℝ n).eval (-α) / (n ! : ℝ)) := by ring
    _ = (1 / (2 * (n : ℝ) + 1)) * ((ascPochhammer ℝ n).eval (-α) / (n ! : ℝ)) := by rw [hratio]
    _ = (ascPochhammer ℝ n).eval (-α) / ((2 * (n : ℝ) + 1) * (n ! : ℝ)) := by
        field_simp [hden_ne, hn_ne]

/-- At `n = 0`, the coefficient of `₂F₁(1 / 2, -α; 3 / 2; ·)` is `1`. -/
theorem ordinaryHypergeometricCoefficient_half_three_halves_zero (α : ℝ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-α) (3 / 2) 0 = 1 := by
  rw [ordinaryHypergeometricCoefficient_half_three_halves]
  simp

/-- At `n = 1`, the coefficient of `₂F₁(1 / 2, -α; 3 / 2; ·)` is `-α / 3`. -/
theorem ordinaryHypergeometricCoefficient_half_three_halves_one (α : ℝ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-α) (3 / 2) 1 = -α / 3 := by
  rw [ordinaryHypergeometricCoefficient_half_three_halves, ascPochhammer_one, eval_X]
  norm_num

/-- At `n = 2`, the coefficient of `₂F₁(1 / 2, -α; 3 / 2; ·)` is `(-α) * (-α + 1) / 10`. -/
theorem ordinaryHypergeometricCoefficient_half_three_halves_two (α : ℝ) :
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-α) (3 / 2) 2 = (-α) * (-α + 1) / 10 := by
  rw [ordinaryHypergeometricCoefficient_half_three_halves, ascPochhammer_succ_eval,
    ascPochhammer_one, eval_X]
  norm_num

end PochhammerRatio

/-! ### 2. Internal Series Helpers -/
section SeriesHelpers

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma neg_one_pow_mul_ringChoose (a : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose a n = (ascPochhammer ℝ n).eval (-a) / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose a n * (n ! : ℝ) = (ascPochhammer ℝ n).eval (-a) :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose a (n + 1) = Ring.choose a n * (a - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose a (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (-a + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow (α : ℝ) {w : ℝ} (hw : |w| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval (-α) / (n ! : ℝ) * w ^ n) ((1 - w) ^ α) := by
  have hw_ball : -w ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hw
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hw_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, mul_comm (Ring.choose α n),
    neg_one_pow_mul_ringChoose]

private lemma three_halves_add_nat_ne_zero (n : ℕ) : (3 / 2 : ℝ) + (n : ℝ) ≠ 0 := by positivity

private lemma hasSum_mul_deriv_half_three_halves (α : ℝ) {w : ℝ} (hw : |w| < 1) :
    HasSum
      (fun n : ℕ ↦ (n : ℝ) * ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (-α) (3 / 2) n * w ^ n)
      (w * deriv (ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2)) w) := by
  have hc : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := three_halves_add_nat_ne_zero
  have hc0 : (3 / 2 : ℝ) ≠ 0 := by norm_num
  have hw_norm : ‖w‖ < 1 := by simpa [Real.norm_eq_abs] using hw
  rw [deriv_ordinaryHypergeometric (1 / 2 : ℝ) (-α) hc hw_norm]
  have hbase :=
    ((hasSum_ordinaryHypergeometric ((1 / 2 : ℝ) + 1) (-α + 1) ((3 / 2 : ℝ) + 1)
      hw_norm).mul_left ((1 / 2 : ℝ) * (-α) / (3 / 2 : ℝ))).mul_left w
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  refine hbase.congr_fun fun m ↦ ?_
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left_real,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [mul_inv, mul_inv]
  field_simp [hc0, hm1]

end SeriesHelpers

/-! ### 3. Euler-Operator Identity, Antiderivatives, and Definite Integrals -/
section Quadrature

/-- Key Euler-operator identity on `|w| < 1`: for every `α : ℝ`,
`₂F₁(1 / 2, -α; 3 / 2; w) + 2 * w * (d/dw) ₂F₁(1 / 2, -α; 3 / 2; w) = (1 - w) ^ α`. -/
theorem ordinaryHypergeometric_add_two_mul_deriv_eq_one_sub_rpow {α w : ℝ} (hw : |w| < 1) :
    ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) w +
      2 * w * deriv (ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2)) w = (1 - w) ^ α := by
  have hw_norm : ‖w‖ < 1 := by simpa [Real.norm_eq_abs] using hw
  have h0 := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) hw_norm
  have h1 := (hasSum_mul_deriv_half_three_halves α hw).mul_left 2
  have hcomb := h0.add h1
  rw [← mul_assoc] at hcomb
  refine hcomb.unique ((hasSum_one_sub_rpow α hw).congr_fun fun n ↦ ?_)
  have hcoef := ordinaryHypergeometricCoefficient_half_three_halves α n
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hcoef]
  field_simp [hden, hn]
  ring

/-- Antiderivative of `(1 - c * z ^ 2) ^ α` on `|c * z ^ 2| < 1`:
`z ↦ z * ₂F₁(1 / 2, -α; 3 / 2; c * z ^ 2)` has derivative `(1 - c * z ^ 2) ^ α`. -/
theorem hasDerivAt_mul_ordinaryHypergeometric_half_three_halves (α c : ℝ) {z : ℝ}
    (hz : |c * z ^ 2| < 1) :
    HasDerivAt
      (fun t : ℝ ↦ t * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (c * t ^ 2))
      ((1 - c * z ^ 2) ^ α) z := by
  have hw_norm : ‖c * z ^ 2‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hc : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := three_halves_add_nat_ne_zero
  have hF : HasDerivAt (ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2))
      (deriv (ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2)) (c * z ^ 2)) (c * z ^ 2) :=
    (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (-α) hc hw_norm).differentiableAt.hasDerivAt
  have harg : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * z) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul c
    refine hp.congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hcomp := hF.comp z harg
  refine ((hasDerivAt_id z).mul hcomp).congr_deriv ?_
  have hkey := ordinaryHypergeometric_add_two_mul_deriv_eq_one_sub_rpow (α := α) hz
  calc 1 * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (c * z ^ 2) +
        z * (deriv (ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2)) (c * z ^ 2) * (2 * c * z))
      = ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (c * z ^ 2) +
          2 * (c * z ^ 2) *
            deriv (ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2)) (c * z ^ 2) := by
          ring
    _ = (1 - c * z ^ 2) ^ α := hkey

/-- Definite interval integral of `(1 - c * t ^ 2) ^ α` over `[a, b]` when `|c * t ^ 2| < 1`
throughout `Set.uIcc a b`. -/
theorem integral_one_sub_mul_sq_rpow (α c : ℝ) {a b : ℝ}
    (h_ball : ∀ t ∈ Set.uIcc a b, |c * t ^ 2| < 1) :
    ∫ t in a..b, (1 - c * t ^ 2) ^ α =
      b * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (c * b ^ 2) -
        a * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (c * a ^ 2) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt
        (fun s : ℝ ↦ s * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (c * s ^ 2))
        ((1 - c * t ^ 2) ^ α) t :=
    fun t ht ↦ hasDerivAt_mul_ordinaryHypergeometric_half_three_halves α c (h_ball t ht)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - c * t ^ 2) ^ α) (Set.uIcc a b) := by
    refine ContinuousOn.rpow_const ?_ fun t ht ↦ Or.inl ?_
    · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))
    · have ht1 : |c * t ^ 2| < 1 := h_ball t ht
      linarith [(abs_lt.mp ht1).2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Scaled antiderivative for `(A - lam * z ^ 2) ^ α` when `0 < A` and `|lam * z ^ 2 / A| < 1`:
`z ↦ A ^ α * z * ₂F₁(1 / 2, -α; 3 / 2; lam * z ^ 2 / A)` has derivative
`(A - lam * z ^ 2) ^ α`. -/
theorem hasDerivAt_rpow_mul_ordinaryHypergeometric_sub_sq {A α lam z : ℝ} (hA : 0 < A)
    (hz : |lam * z ^ 2 / A| < 1) :
    HasDerivAt
      (fun t : ℝ ↦
        A ^ α * t * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (lam * t ^ 2 / A))
      ((A - lam * z ^ 2) ^ α) z := by
  have hbase := hasDerivAt_mul_ordinaryHypergeometric_half_three_halves α (lam / A)
    (by simpa only [div_mul_eq_mul_div] using hz)
  have hscaled := hbase.const_mul (A ^ α)
  have hfn :
      (fun t : ℝ ↦
        A ^ α * (t * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (lam / A * t ^ 2))) =
      fun t : ℝ ↦
        A ^ α * t * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (lam * t ^ 2 / A) := by
    ext t
    rw [div_mul_eq_mul_div, mul_assoc]
  rw [hfn] at hscaled
  refine hscaled.congr_deriv ?_
  have h1pos : 0 < 1 - lam * z ^ 2 / A := by
    have hlt := (abs_lt.mp hz).2
    linarith
  have hdiv : lam / A * z ^ 2 = lam * z ^ 2 / A := by ring
  rw [hdiv, ← Real.mul_rpow hA.le h1pos.le]
  congr 1
  field_simp [hA.ne']

/-- Definite interval integral of `(A - lam * t ^ 2) ^ α` over `[a, b]` when `0 < A` and
`|lam * t ^ 2 / A| < 1` throughout `Set.uIcc a b`. -/
theorem integral_sub_mul_sq_rpow {A : ℝ} (α lam : ℝ) (hA : 0 < A) {a b : ℝ}
    (h_ball : ∀ t ∈ Set.uIcc a b, |lam * t ^ 2 / A| < 1) :
    ∫ t in a..b, (A - lam * t ^ 2) ^ α =
      A ^ α * (b * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (lam * b ^ 2 / A) -
        a * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (lam * a ^ 2 / A)) := by
  have hmul : ∀ t ∈ Set.uIcc a b, |lam / A * t ^ 2| < 1 := fun t ht ↦ by
    simpa only [div_mul_eq_mul_div] using h_ball t ht
  have hint :
      ∫ t in a..b, (A - lam * t ^ 2) ^ α =
        ∫ t in a..b, A ^ α * (1 - (lam / A) * t ^ 2) ^ α := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have h1pos : 0 < 1 - lam * t ^ 2 / A := by
      have hlt := (abs_lt.mp (h_ball t ht)).2
      linarith
    have hdiv : lam / A * t ^ 2 = lam * t ^ 2 / A := by ring
    rw [hdiv, ← Real.mul_rpow hA.le h1pos.le]
    congr 1
    field_simp [hA.ne']
  rw [hint, intervalIntegral.integral_const_mul, integral_one_sub_mul_sq_rpow α (lam / A) hmul]
  simp only [div_mul_eq_mul_div]

end Quadrature

/-! ### 4. Odd Power Series and Elementary Specializations -/
section SpecialCases

/-- Odd power-series expansion of the hypergeometric antiderivative on `|c * z ^ 2| < 1`:
`∑' n, (-α)_n / ((2 * n + 1) * n!) * c ^ n * z ^ (2 * n + 1)` equals
`z * ₂F₁(1 / 2, -α; 3 / 2; c * z ^ 2)`.
-/
theorem hasSum_mul_ordinaryHypergeometric_half_three_halves (α c : ℝ) {z : ℝ}
    (hz : |c * z ^ 2| < 1) :
    HasSum
      (fun n : ℕ ↦
        (ascPochhammer ℝ n).eval (-α) /
          ((2 * (n : ℝ) + 1) * (n ! : ℝ)) * c ^ n * z ^ (2 * n + 1))
      (z * ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) (c * z ^ 2)) := by
  have hw_norm : ‖c * z ^ 2‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hbase := (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (-α) (3 / 2) hw_norm).mul_left z
  refine hbase.congr_fun fun n ↦ ?_
  rw [ordinaryHypergeometricCoefficient_half_three_halves, mul_pow, pow_succ', ← pow_mul]
  ring

/-- Constant specialization `α = 0`: `₂F₁(1 / 2, 0; 3 / 2; w) = 1` for all `w : ℝ`. -/
theorem ordinaryHypergeometric_half_zero_three_halves (w : ℝ) :
    ordinaryHypergeometric (1 / 2 : ℝ) 0 (3 / 2) w = 1 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := Finset.range 1)]
  · simp
  · intro n hn
    have hn1 : 1 ≤ n := by rw [Finset.mem_range, not_lt] at hn; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn1)
    have hzero : (ascPochhammer ℝ (m + 1)).eval (0 : ℝ) = 0 := by
      rw [eval_ascPochhammer_succ_left_real, zero_mul]
    simp [hzero]

/-- Linear-in-`w` (quadratic binomial) specialization `α = 1`:
`₂F₁(1 / 2, -1; 3 / 2; w) = 1 - w / 3` for all `w : ℝ`. -/
theorem ordinaryHypergeometric_half_neg_one_three_halves (w : ℝ) :
    ordinaryHypergeometric (1 / 2 : ℝ) (-1) (3 / 2) w = 1 - w / 3 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, ascPochhammer_zero, eval_one, mul_one, pow_zero,
      smul_eq_mul, Nat.factorial_one, ascPochhammer_one, eval_X, pow_one]
    norm_num; ring
  · intro n hn
    have hn2 : 2 ≤ n := by rw [Finset.mem_range, not_lt] at hn; omega
    have hzero : (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 := by
      rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num]
      exact ascPochhammer_eval_neg_natCast_of_lt (k := 1) (by omega)
    simp [hzero]

/-- Global antiderivative at `α = 1` (valid for all `c z : ℝ` without radius cap):
`t ↦ t * ₂F₁(1 / 2, -1; 3 / 2; c * t ^ 2)` has derivative `1 - c * z ^ 2`. -/
theorem hasDerivAt_ordinaryHypergeometric_half_neg_one (c z : ℝ) :
    HasDerivAt (fun t : ℝ ↦
      t * ordinaryHypergeometric (1 / 2 : ℝ) (-1) (3 / 2) (c * t ^ 2)) (1 - c * z ^ 2) z := by
  simp_rw [ordinaryHypergeometric_half_neg_one_three_halves]
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 - c * t ^ 2 / 3) (-(2 * c * z / 3)) z := by
    have hp := ((hasDerivAt_pow 2 z).const_mul c).div_const 3
    refine ((hasDerivAt_const z (1 : ℝ)).sub hp).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  refine ((hasDerivAt_id z).mul hinner).congr_deriv ?_
  simp only [id_eq]; ring

end SpecialCases

end Real
