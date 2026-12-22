module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weber Parabolic Cylinder Functions and Affine Quadratic-Potential ODE Solver

This module develops Weber's parabolic cylinder functions in the complex plane on top of
Kummer's confluent hypergeometric function `Complex.kummerM`:

1. **Even and odd canonical Weber solutions** (`Complex.parabolicCylinderEven`,
   `Complex.parabolicCylinderOdd`): Kummer-series definitions, origin evaluations, parity,
   entireness on `ℂ`, first derivatives, and unconditional verification of Weber's differential
   equation `y'' + (ν + 1 / 2 - z ^ 2 / 4) * y = 0`.
2. **Standard Weber parabolic cylinder function** (`Complex.parabolicCylinderD`): standard
   Gamma-weighted linear combination of even and odd Weber solutions, origin value and slope,
   entireness, base-case witnesses at orders `ν = 0` and `ν = 1`, and Weber's differential
   equation for both `z ↦ D_ν(z)` and its companion `z ↦ D_{-ν-1}(i z)`.
3. **Exact Wronskian and linear independence**: constancy of the Wronskian on `ℂ`, exact
   evaluation `W(D_ν, D_{-ν-1}(i ·))(z) = exp (-i π (ν + 1) / 2) ≠ 0`, and `ℂ`-linear
   independence of the companion pair over both `ℂ → ℂ` and `ℝ → ℂ`.
4. **Affine-scaled quadratic potential solver**: general reduction of
   `Y'' + (C₁ + C₂ (z - a) + C₃ (z - a)²) Y = 0` (`C₃ ≠ 0`, `ω⁴ = -4 C₃`) to Weber's equation
   with `γ = ω (C₂ - 2 a C₃) / (2 C₃)` and `ν = -1 / 2 + (C₁ - C₂² / (4 C₃)) / ω²`, linear
   independence over `ℂ` and `ℝ`, and explicit principal-branch formulas for `ω` and `ν`.

## Main declarations

* `Complex.parabolicCylinderEven`, `Complex.parabolicCylinderEven_def`,
  `Complex.parabolicCylinderEven_apply`, `Complex.parabolicCylinderEven_zero`,
  `Complex.parabolicCylinderEven_neg`, `Complex.analyticOnNhd_parabolicCylinderEven`,
  `Complex.hasDerivAt_parabolicCylinderEven`, `Complex.parabolicCylinderEven_ode`.
* `Complex.parabolicCylinderOdd`, `Complex.parabolicCylinderOdd_def`,
  `Complex.parabolicCylinderOdd_apply`, `Complex.parabolicCylinderOdd_zero`,
  `Complex.parabolicCylinderOdd_neg`, `Complex.analyticOnNhd_parabolicCylinderOdd`,
  `Complex.hasDerivAt_parabolicCylinderOdd`, `Complex.parabolicCylinderOdd_ode`.
* `Complex.parabolicCylinderD`, `Complex.parabolicCylinderD_def`,
  `Complex.parabolicCylinderD_apply`, `Complex.parabolicCylinderD_zero`,
  `Complex.deriv_parabolicCylinderD_zero`, `Complex.analyticOnNhd_parabolicCylinderD`,
  `Complex.differentiable_parabolicCylinderD`, `Complex.differentiableAt_parabolicCylinderD`,
  `Complex.hasDerivAt_parabolicCylinderD_deriv`, `Complex.parabolicCylinderD_zero_order`,
  `Complex.parabolicCylinderD_one_order`, `Complex.parabolicCylinderD_ode`,
  `Complex.parabolicCylinderD_companion_ode`.
* `Complex.wronskian_parabolicCylinderD_companion`,
  `Complex.wronskian_parabolicCylinderD_companion_ne_zero`,
  `Complex.linearIndependent_parabolicCylinderD_companion`,
  `Complex.linearIndependent_parabolicCylinderD_companion_real`.
* `Complex.parabolicCylinderD_affine_ode`, `Complex.parabolicCylinderD_companion_affine_ode`,
  `Complex.parabolicCylinderD_affine_linearComb_ode`,
  `Complex.parabolicCylinderD_affine_linearComb_real_ode`,
  `Complex.linearIndependent_parabolicCylinderD_affine`,
  `Complex.linearIndependent_parabolicCylinderD_affine_real`,
  `Complex.omega_pow_four_principal`, `Complex.omega_principal_ne_zero`,
  `Complex.nu_principal_eq`.

## References

* R. Darlla, Ö. Yeşiltaş, J. Furtado, *Massless fermions in black string spacetime*,
  arXiv:2403.17604 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Polynomial
open scoped Nat

namespace Complex

/-! ### 1. Even and Odd Weber Solutions -/

/-- Even canonical Weber solution
`y_e(ν, z) = exp (-(z ^ 2 / 4)) * ₁F₁(-ν / 2; 1 / 2; z ^ 2 / 2)`. -/
def parabolicCylinderEven (ν z : ℂ) : ℂ :=
  exp (-(z ^ 2 / 4)) * kummerM (-ν / 2) (1 / 2) (z ^ 2 / 2)

/-- Odd canonical Weber solution
`y_o(ν, z) = z * exp (-(z ^ 2 / 4)) * ₁F₁((1 - ν) / 2; 3 / 2; z ^ 2 / 2)`. -/
def parabolicCylinderOdd (ν z : ℂ) : ℂ :=
  z * exp (-(z ^ 2 / 4)) * kummerM ((1 - ν) / 2) (3 / 2) (z ^ 2 / 2)

/-- Function-level defining formula for `Complex.parabolicCylinderEven`. -/
theorem parabolicCylinderEven_def (ν : ℂ) :
    parabolicCylinderEven ν =
      fun z ↦ exp (-(z ^ 2 / 4)) * kummerM (-ν / 2) (1 / 2) (z ^ 2 / 2) :=
  by rfl

/-- Pointwise defining formula for `Complex.parabolicCylinderEven`. -/
theorem parabolicCylinderEven_apply (ν z : ℂ) :
    parabolicCylinderEven ν z =
      exp (-(z ^ 2 / 4)) * kummerM (-ν / 2) (1 / 2) (z ^ 2 / 2) :=
  by rfl

/-- Function-level defining formula for `Complex.parabolicCylinderOdd`. -/
theorem parabolicCylinderOdd_def (ν : ℂ) :
    parabolicCylinderOdd ν =
      fun z ↦ z * exp (-(z ^ 2 / 4)) * kummerM ((1 - ν) / 2) (3 / 2) (z ^ 2 / 2) :=
  by rfl

/-- Pointwise defining formula for `Complex.parabolicCylinderOdd`. -/
theorem parabolicCylinderOdd_apply (ν z : ℂ) :
    parabolicCylinderOdd ν z =
      z * exp (-(z ^ 2 / 4)) * kummerM ((1 - ν) / 2) (3 / 2) (z ^ 2 / 2) :=
  by rfl

/-- Origin value `Complex.parabolicCylinderEven ν 0 = 1`. -/
@[simp, grind =]
theorem parabolicCylinderEven_zero (ν : ℂ) : parabolicCylinderEven ν 0 = 1 := by
  simp [parabolicCylinderEven_apply]

/-- Origin value `Complex.parabolicCylinderOdd ν 0 = 0`. -/
@[simp, grind =]
theorem parabolicCylinderOdd_zero (ν : ℂ) : parabolicCylinderOdd ν 0 = 0 := by
  simp [parabolicCylinderOdd_apply]

/-- Even parity `Complex.parabolicCylinderEven ν (-z) = Complex.parabolicCylinderEven ν z`. -/
theorem parabolicCylinderEven_neg (ν z : ℂ) :
    parabolicCylinderEven ν (-z) = parabolicCylinderEven ν z := by
  simp [parabolicCylinderEven_apply]

/-- Odd parity `Complex.parabolicCylinderOdd ν (-z) = -Complex.parabolicCylinderOdd ν z`. -/
theorem parabolicCylinderOdd_neg (ν z : ℂ) :
    parabolicCylinderOdd ν (-z) = -parabolicCylinderOdd ν z := by
  simp [parabolicCylinderOdd_apply]

private lemma half_add_nat_ne_zero (k : ℕ) (hk : 0 < k) (n : ℕ) :
    ((k : ℂ) / 2) + n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, div_ofNat_re, natCast_re, zero_re] at hre
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma one_half_add_nat_ne_zero (n : ℕ) : (1 / 2 : ℂ) + n ≠ 0 := by
  simpa using half_add_nat_ne_zero 1 Nat.one_pos n

private lemma three_halves_add_nat_ne_zero (n : ℕ) : (3 / 2 : ℂ) + n ≠ 0 := by
  simpa using half_add_nat_ne_zero 3 (by decide) n

/-- `Complex.parabolicCylinderEven ν` is entire on `ℂ`. -/
theorem analyticOnNhd_parabolicCylinderEven (ν : ℂ) :
    AnalyticOnNhd ℂ (parabolicCylinderEven ν) Set.univ := by
  rw [parabolicCylinderEven_def]
  intro z _
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ exp (-(w ^ 2 / 4))) z :=
    (((analyticAt_id.pow 2).div analyticAt_const (by norm_num)).neg).cexp
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ kummerM (-ν / 2) (1 / 2) (w ^ 2 / 2)) z :=
    (analyticOnNhd_kummerM (-ν / 2) one_half_add_nat_ne_zero _ (Set.mem_univ _)).comp
      ((analyticAt_id.pow 2).div analyticAt_const two_ne_zero)
  exact h1.mul h2

/-- `Complex.parabolicCylinderOdd ν` is entire on `ℂ`. -/
theorem analyticOnNhd_parabolicCylinderOdd (ν : ℂ) :
    AnalyticOnNhd ℂ (parabolicCylinderOdd ν) Set.univ := by
  rw [parabolicCylinderOdd_def]
  intro z _
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ exp (-(w ^ 2 / 4))) z :=
    (((analyticAt_id.pow 2).div analyticAt_const (by norm_num)).neg).cexp
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ kummerM ((1 - ν) / 2) (3 / 2) (w ^ 2 / 2)) z :=
    (analyticOnNhd_kummerM ((1 - ν) / 2) three_halves_add_nat_ne_zero _ (Set.mem_univ _)).comp
      ((analyticAt_id.pow 2).div analyticAt_const two_ne_zero)
  exact (analyticAt_id.mul h1).mul h2

/-- `Complex.parabolicCylinderEven ν` is differentiable on `ℂ`. -/
theorem differentiable_parabolicCylinderEven (ν : ℂ) :
    Differentiable ℂ (parabolicCylinderEven ν) :=
  fun z ↦ (analyticOnNhd_parabolicCylinderEven ν z (Set.mem_univ z)).differentiableAt

/-- `Complex.parabolicCylinderOdd ν` is differentiable on `ℂ`. -/
theorem differentiable_parabolicCylinderOdd (ν : ℂ) :
    Differentiable ℂ (parabolicCylinderOdd ν) :=
  fun z ↦ (analyticOnNhd_parabolicCylinderOdd ν z (Set.mem_univ z)).differentiableAt

private lemma hasDerivAt_exp_neg_sq_div_four (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ exp (-(w ^ 2 / 4))) (-(z / 2) * exp (-(z ^ 2 / 4))) z := by
  have hp : HasDerivAt (fun w : ℂ ↦ -(w ^ 2 / 4)) (-(z / 2)) z := by
    have hsq := ((hasDerivAt_pow 2 z).div_const (4 : ℂ)).neg
    refine hsq.congr_deriv ?_
    ring
  simpa [mul_comm] using hp.cexp

private lemma hasDerivAt_kummerM_half_sq (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ kummerM a b (w ^ 2 / 2))
      (z * deriv (kummerM a b) (z ^ 2 / 2)) z := by
  have hd_k :=
    (analyticOnNhd_kummerM a hb (z ^ 2 / 2) (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hd_sq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
    refine ((hasDerivAt_pow 2 z).div_const (2 : ℂ)).congr_deriv ?_
    ring
  simpa [Function.comp_def, mul_comm] using hd_k.comp z hd_sq

private lemma eval_ascPochhammer_succ_left_c (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_ne_zero_c {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval b ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkb⟩
  exact hb k (by linear_combination hkb)

private lemma kummerM_contiguous_sub_one (a : ℂ) {b : ℂ} (hb1 : ∀ n : ℕ, (b - 1) + n ≠ 0)
    (w : ℂ) :
    (b - 1) * kummerM a (b - 1) w =
      (b - 1) * kummerM a b w + w * (a / b * kummerM (a + 1) (b + 1) w) := by
  have hb : ∀ n : ℕ, b + n ≠ 0 := fun n ↦ by
    simpa [sub_add_cancel, add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb1 (n + 1)
  have hb_add : ∀ n : ℕ, (b + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  have hb0 : b ≠ 0 := by simpa using hb 0
  let c : ℕ → ℂ := fun n ↦
    (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval b * (n ! : ℂ))
  have hc0 : HasSum (fun n : ℕ ↦ (b - 1) * (c n * w ^ n)) ((b - 1) * kummerM a b w) :=
    (hasSum_kummerM a hb w).mul_left (b - 1)
  have hc1_shift : HasSum (fun m : ℕ ↦ (m + 1 : ℂ) * c (m + 1) * w ^ (m + 1))
      (w * (a / b * kummerM (a + 1) (b + 1) w)) := by
    refine (((hasSum_kummerM (a + 1) hb_add w).mul_left (a / b)).mul_left w).congr_fun
      fun m ↦ ?_
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by norm_cast
    dsimp only [c]
    rw [eval_ascPochhammer_succ_left_c m a, eval_ascPochhammer_succ_left_c m b,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp [hb0, hm1]
  have hc1 : HasSum (fun n : ℕ ↦ (n : ℂ) * c n * w ^ n)
      (w * (a / b * kummerM (a + 1) (b + 1) w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero,
      Nat.cast_succ]
    exact hc1_shift
  have hsum := hc0.add hc1
  have hterm : ∀ n : ℕ,
      (b - 1) * (c n * w ^ n) + (n : ℂ) * c n * w ^ n =
        (b - 1) * ((ascPochhammer ℂ n).eval a /
          ((ascPochhammer ℂ n).eval (b - 1) * (n ! : ℂ)) * w ^ n) := by
    intro n
    have hpoch : (b - 1) * (ascPochhammer ℂ n).eval b =
        (ascPochhammer ℂ n).eval (b - 1) * (b - 1 + n) := by
      calc (b - 1) * (ascPochhammer ℂ n).eval b
          = (b - 1) * (ascPochhammer ℂ n).eval ((b - 1) + 1) := by rw [sub_add_cancel]
        _ = (ascPochhammer ℂ (n + 1)).eval (b - 1) :=
            (eval_ascPochhammer_succ_left_c n (b - 1)).symm
        _ = (ascPochhammer ℂ n).eval (b - 1) * (b - 1 + n) := ascPochhammer_succ_eval _ _
    have hn1 : (ascPochhammer ℂ n).eval (b - 1) ≠ 0 := ascPochhammer_eval_ne_zero_c hb1 n
    have hn2 : (ascPochhammer ℂ n).eval b ≠ 0 := ascPochhammer_eval_ne_zero_c hb n
    have hdiv : (b - 1 + n) / (ascPochhammer ℂ n).eval b =
        (b - 1) / (ascPochhammer ℂ n).eval (b - 1) := by
      field_simp [hn1, hn2]
      linear_combination -hpoch
    dsimp only [c]
    calc (b - 1) * ((ascPochhammer ℂ n).eval a /
            ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) * w ^ n) +
          (n : ℂ) * ((ascPochhammer ℂ n).eval a /
            ((ascPochhammer ℂ n).eval b * (n ! : ℂ))) * w ^ n
        = ((b - 1 + n) / (ascPochhammer ℂ n).eval b) *
            ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) := by ring
      _ = (b - 1) * ((ascPochhammer ℂ n).eval a /
            ((ascPochhammer ℂ n).eval (b - 1) * (n ! : ℂ)) * w ^ n) := by rw [hdiv]; ring
  exact ((hasSum_kummerM a hb1 w).mul_left (b - 1)).unique
    (hsum.congr_fun fun n ↦ (hterm n).symm)

/-- First derivative of `Complex.parabolicCylinderEven ν`. -/
theorem hasDerivAt_parabolicCylinderEven (ν z : ℂ) :
    HasDerivAt (parabolicCylinderEven ν)
      (-(z / 2) * parabolicCylinderEven ν z - ν * parabolicCylinderOdd (ν - 1) z) z := by
  have hd_e := hasDerivAt_exp_neg_sq_div_four z
  have hd_k := hasDerivAt_kummerM_half_sq (-ν / 2) one_half_add_nat_ne_zero z
  have hd : HasDerivAt (fun w ↦ exp (-(w ^ 2 / 4)) * kummerM (-ν / 2) (1 / 2) (w ^ 2 / 2))
      (-(z / 2) * parabolicCylinderEven ν z - ν * parabolicCylinderOdd (ν - 1) z) z := by
    refine (hd_e.mul hd_k).congr_deriv ?_
    rw [deriv_kummerM (-ν / 2) one_half_add_nat_ne_zero (z ^ 2 / 2),
      parabolicCylinderEven_apply, parabolicCylinderOdd_apply]
    have h1 : (1 - (ν - 1)) / 2 = -ν / 2 + 1 := by ring
    have h2 : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
    rw [h1, h2]
    ring
  simpa only [← parabolicCylinderEven_def] using hd

/-- Derivative formula for `Complex.parabolicCylinderEven ν`. -/
theorem deriv_parabolicCylinderEven (ν z : ℂ) :
    deriv (parabolicCylinderEven ν) z =
      -(z / 2) * parabolicCylinderEven ν z - ν * parabolicCylinderOdd (ν - 1) z :=
  (hasDerivAt_parabolicCylinderEven ν z).deriv

/-- Origin derivative `deriv (Complex.parabolicCylinderEven ν) 0 = 0`. -/
@[simp]
theorem deriv_parabolicCylinderEven_zero (ν : ℂ) :
    deriv (parabolicCylinderEven ν) 0 = 0 := by
  simp [deriv_parabolicCylinderEven]

/-- First derivative of `Complex.parabolicCylinderOdd ν`. -/
theorem hasDerivAt_parabolicCylinderOdd (ν z : ℂ) :
    HasDerivAt (parabolicCylinderOdd ν)
      (-(z / 2) * parabolicCylinderOdd ν z + parabolicCylinderEven (ν - 1) z) z := by
  have heq : parabolicCylinderOdd ν =
      (fun w ↦ exp (-(w ^ 2 / 4))) *
        ((fun w : ℂ ↦ w) * fun w ↦ kummerM ((1 - ν) / 2) (3 / 2) (w ^ 2 / 2)) := by
    ext w
    simp [parabolicCylinderOdd_apply]
    ring
  have hd_e := hasDerivAt_exp_neg_sq_div_four z
  have hd_k := hasDerivAt_kummerM_half_sq ((1 - ν) / 2) three_halves_add_nat_ne_zero z
  have hd_zk := (hasDerivAt_id' z).mul hd_k
  have hd : HasDerivAt
      ((fun w ↦ exp (-(w ^ 2 / 4))) *
        ((fun w : ℂ ↦ w) * fun w ↦ kummerM ((1 - ν) / 2) (3 / 2) (w ^ 2 / 2)))
      (-(z / 2) * parabolicCylinderOdd ν z + parabolicCylinderEven (ν - 1) z) z := by
    refine (hd_e.mul hd_zk).congr_deriv ?_
    simp only [Pi.mul_apply, one_mul]
    rw [deriv_kummerM ((1 - ν) / 2) three_halves_add_nat_ne_zero (z ^ 2 / 2)]
    have hcontig := kummerM_contiguous_sub_one ((1 - ν) / 2) (b := 3 / 2)
      (fun n ↦ by
        have := one_half_add_nat_ne_zero n
        rwa [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num]) (z ^ 2 / 2)
    have h32 : (3 / 2 : ℂ) - 1 = 1 / 2 := by norm_num
    have hcontig' : kummerM ((1 - ν) / 2) (1 / 2) (z ^ 2 / 2) =
        kummerM ((1 - ν) / 2) (3 / 2) (z ^ 2 / 2) +
          z ^ 2 * (((1 - ν) / 2) / (3 / 2) *
            kummerM (((1 - ν) / 2) + 1) (3 / 2 + 1) (z ^ 2 / 2)) := by
      have hmul := congrArg (fun x ↦ 2 * x) hcontig
      rw [h32] at hmul
      linear_combination hmul
    rw [parabolicCylinderOdd_apply, parabolicCylinderEven_apply,
      show -(ν - 1) / 2 = (1 - ν) / 2 by ring, hcontig']
    ring
  simpa only [← heq] using hd

/-- Derivative formula for `Complex.parabolicCylinderOdd ν`. -/
theorem deriv_parabolicCylinderOdd (ν z : ℂ) :
    deriv (parabolicCylinderOdd ν) z =
      -(z / 2) * parabolicCylinderOdd ν z + parabolicCylinderEven (ν - 1) z :=
  (hasDerivAt_parabolicCylinderOdd ν z).deriv

/-- Origin derivative `deriv (Complex.parabolicCylinderOdd ν) 0 = 1`. -/
@[simp]
theorem deriv_parabolicCylinderOdd_zero (ν : ℂ) :
    deriv (parabolicCylinderOdd ν) 0 = 1 := by
  simp [deriv_parabolicCylinderOdd]

private lemma exp_neg_sq_div_four_mul_ode {u : ℂ → ℂ} (hu : Differentiable ℂ u)
    (hu' : Differentiable ℂ (deriv u)) (ν z : ℂ)
    (hode : deriv (deriv u) z - z * deriv u z = -ν * u z) :
    deriv (deriv (fun w ↦ exp (-(w ^ 2 / 4)) * u w)) z +
      (ν + 1 / 2 - z ^ 2 / 4) * (exp (-(z ^ 2 / 4)) * u z) = 0 := by
  have hd1 : ∀ w : ℂ, HasDerivAt (fun t ↦ exp (-(t ^ 2 / 4)) * u t)
      (exp (-(w ^ 2 / 4)) * (deriv u w - (w / 2) * u w)) w := fun w ↦ by
    refine ((hasDerivAt_exp_neg_sq_div_four w).mul (hu w).hasDerivAt).congr_deriv ?_
    ring
  have hderiv_eq : deriv (fun t ↦ exp (-(t ^ 2 / 4)) * u t) =
      fun w ↦ exp (-(w ^ 2 / 4)) * (deriv u w - (w / 2) * u w) :=
    funext fun w ↦ (hd1 w).deriv
  have hd_inner : HasDerivAt (fun w ↦ deriv u w - (w / 2) * u w)
      (deriv (deriv u) z - ((1 / 2 : ℂ) * u z + (z / 2) * deriv u z)) z := by
    have hhalf : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id' z).div_const (2 : ℂ)
    exact (hu' z).hasDerivAt.sub (hhalf.mul (hu z).hasDerivAt)
  have hd2 : HasDerivAt (deriv (fun t ↦ exp (-(t ^ 2 / 4)) * u t))
      (exp (-(z ^ 2 / 4)) *
        (deriv (deriv u) z - z * deriv u z + (z ^ 2 / 4 - 1 / 2) * u z)) z := by
    rw [hderiv_eq]
    refine ((hasDerivAt_exp_neg_sq_div_four z).mul hd_inner).congr_deriv ?_
    ring
  rw [hd2.deriv]
  linear_combination exp (-(z ^ 2 / 4)) * hode

private lemma kummerM_half_sq_second_deriv (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    let h : ℂ → ℂ := fun w ↦ kummerM a b (w ^ 2 / 2)
    Differentiable ℂ h ∧ Differentiable ℂ (deriv h) ∧
      ∀ z : ℂ, deriv (deriv h) z =
        (1 - 2 * b + z ^ 2) * deriv (kummerM a b) (z ^ 2 / 2) + 2 * a * h z := by
  intro h
  have hb_add : ∀ n : ℕ, (b + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  have hh_diff : Differentiable ℂ h := fun z ↦
    (hasDerivAt_kummerM_half_sq a hb z).differentiableAt
  have hdg_diff : Differentiable ℂ (deriv (kummerM a b)) := fun w ↦ by
    have hfun : deriv (kummerM a b) = fun u ↦ a / b * kummerM (a + 1) (b + 1) u :=
      funext (deriv_kummerM a hb)
    rw [hfun]
    exact ((analyticOnNhd_kummerM (a + 1) hb_add w (Set.mem_univ _)).differentiableAt).const_mul _
  have hdh_eq : deriv h =
      (fun w : ℂ ↦ w) * (deriv (kummerM a b) ∘ fun w : ℂ ↦ w ^ 2 / 2) :=
    funext fun w ↦ (hasDerivAt_kummerM_half_sq a hb w).deriv
  have hdh_at : ∀ z : ℂ, HasDerivAt (deriv h)
      (deriv (kummerM a b) (z ^ 2 / 2) +
        z ^ 2 * deriv (deriv (kummerM a b)) (z ^ 2 / 2)) z := fun z ↦ by
    rw [hdh_eq]
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
      refine ((hasDerivAt_pow 2 z).div_const (2 : ℂ)).congr_deriv ?_
      ring
    have hcomp := (hdg_diff (z ^ 2 / 2)).hasDerivAt.comp z hsq
    refine ((hasDerivAt_id' z).mul hcomp).congr_deriv ?_
    simp only [Function.comp_def, one_mul]
    ring
  refine ⟨hh_diff, fun z ↦ (hdh_at z).differentiableAt, fun z ↦ ?_⟩
  rw [(hdh_at z).deriv]
  have hode := kummerM_ode a hb (z ^ 2 / 2)
  dsimp only [h]
  linear_combination 2 * hode

/-- **Weber's ODE** for `Complex.parabolicCylinderEven ν`:
`y''(z) + (ν + 1 / 2 - z ^ 2 / 4) * y(z) = 0` for all `ν, z : ℂ`. -/
theorem parabolicCylinderEven_ode (ν z : ℂ) :
    deriv (deriv (parabolicCylinderEven ν)) z +
      (ν + 1 / 2 - z ^ 2 / 4) * parabolicCylinderEven ν z = 0 := by
  obtain ⟨hh, hh', h2⟩ := kummerM_half_sq_second_deriv (-ν / 2) one_half_add_nat_ne_zero
  rw [parabolicCylinderEven_def]
  refine exp_neg_sq_div_four_mul_ode hh hh' ν z ?_
  have hd1 : deriv (fun w ↦ kummerM (-ν / 2) (1 / 2) (w ^ 2 / 2)) z =
      z * deriv (kummerM (-ν / 2) (1 / 2)) (z ^ 2 / 2) :=
    (hasDerivAt_kummerM_half_sq (-ν / 2) one_half_add_nat_ne_zero z).deriv
  rw [h2 z, hd1]
  ring

/-- **Weber's ODE** for `Complex.parabolicCylinderOdd ν`:
`y''(z) + (ν + 1 / 2 - z ^ 2 / 4) * y(z) = 0` for all `ν, z : ℂ`. -/
theorem parabolicCylinderOdd_ode (ν z : ℂ) :
    deriv (deriv (parabolicCylinderOdd ν)) z +
      (ν + 1 / 2 - z ^ 2 / 4) * parabolicCylinderOdd ν z = 0 := by
  let h : ℂ → ℂ := fun w ↦ kummerM ((1 - ν) / 2) (3 / 2) (w ^ 2 / 2)
  obtain ⟨hh, _, _⟩ := kummerM_half_sq_second_deriv ((1 - ν) / 2) three_halves_add_nat_ne_zero
  let u : ℂ → ℂ := (fun w : ℂ ↦ w) * h
  have hu : Differentiable ℂ u := differentiable_id.mul hh
  have hd_h : ∀ w : ℂ,
      HasDerivAt h (w * deriv (kummerM ((1 - ν) / 2) (3 / 2)) (w ^ 2 / 2)) w :=
    hasDerivAt_kummerM_half_sq ((1 - ν) / 2) three_halves_add_nat_ne_zero
  have hdu_at : ∀ w : ℂ,
      HasDerivAt u (h w + w * (w * deriv (kummerM ((1 - ν) / 2) (3 / 2)) (w ^ 2 / 2))) w :=
    fun w ↦ by
      refine ((hasDerivAt_id' w).mul (hd_h w)).congr_deriv ?_
      simp only [one_mul]
  have hdu_eq : deriv u =
      fun w ↦ h w + w * (w * deriv (kummerM ((1 - ν) / 2) (3 / 2)) (w ^ 2 / 2)) :=
    funext fun w ↦ (hdu_at w).deriv
  have hdg_diff : Differentiable ℂ (deriv (kummerM ((1 - ν) / 2) (3 / 2))) := fun w ↦ by
    have hb_add : ∀ n : ℕ, (3 / 2 + 1 : ℂ) + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using
        three_halves_add_nat_ne_zero (n + 1)
    have hfun : deriv (kummerM ((1 - ν) / 2) (3 / 2)) =
        fun t ↦ ((1 - ν) / 2) / (3 / 2) * kummerM ((1 - ν) / 2 + 1) (3 / 2 + 1) t :=
      funext (deriv_kummerM ((1 - ν) / 2) three_halves_add_nat_ne_zero)
    rw [hfun]
    exact ((analyticOnNhd_kummerM _ hb_add w (Set.mem_univ _)).differentiableAt).const_mul _
  have hdu2_at : ∀ w : ℂ, HasDerivAt (deriv u)
      (w * deriv (kummerM ((1 - ν) / 2) (3 / 2)) (w ^ 2 / 2) +
        (2 * w * deriv (kummerM ((1 - ν) / 2) (3 / 2)) (w ^ 2 / 2) +
          w ^ 3 * deriv (deriv (kummerM ((1 - ν) / 2) (3 / 2))) (w ^ 2 / 2))) w := by
    intro w
    rw [hdu_eq]
    have hsq : HasDerivAt (fun t : ℂ ↦ t ^ 2 / 2) w w := by
      refine ((hasDerivAt_pow 2 w).div_const (2 : ℂ)).congr_deriv ?_
      ring
    have hcomp : HasDerivAt (fun t : ℂ ↦ deriv (kummerM ((1 - ν) / 2) (3 / 2)) (t ^ 2 / 2))
        (w * deriv (deriv (kummerM ((1 - ν) / 2) (3 / 2))) (w ^ 2 / 2)) w := by
      have hc := (hdg_diff (w ^ 2 / 2)).hasDerivAt.comp w hsq
      exact hc.congr_deriv (mul_comm _ _)
    have hsq' : HasDerivAt (fun t : ℂ ↦ t ^ 2) (2 * w) w := by
      simpa using hasDerivAt_pow 2 w
    have hm : HasDerivAt
        (fun t : ℂ ↦ t * (t * deriv (kummerM ((1 - ν) / 2) (3 / 2)) (t ^ 2 / 2)))
        (2 * w * deriv (kummerM ((1 - ν) / 2) (3 / 2)) (w ^ 2 / 2) +
          w ^ 2 * (w * deriv (deriv (kummerM ((1 - ν) / 2) (3 / 2))) (w ^ 2 / 2))) w := by
      have heq1 :
          (fun t : ℂ ↦ t * (t * deriv (kummerM ((1 - ν) / 2) (3 / 2)) (t ^ 2 / 2))) =
            (fun t : ℂ ↦ t ^ 2) *
              (fun t : ℂ ↦ deriv (kummerM ((1 - ν) / 2) (3 / 2)) (t ^ 2 / 2)) := by
        ext t; simp [sq, mul_assoc]
      rw [heq1]
      exact hsq'.mul hcomp
    refine ((hd_h w).add hm).congr_deriv ?_
    ring
  have hdu' : Differentiable ℂ (deriv u) := fun w ↦ (hdu2_at w).differentiableAt
  have heq : parabolicCylinderOdd ν = fun w ↦ exp (-(w ^ 2 / 4)) * u w := by
    ext w
    rw [parabolicCylinderOdd_apply]
    dsimp only [u, h]
    simp only [Pi.mul_apply]
    ring
  rw [heq]
  refine exp_neg_sq_div_four_mul_ode hu hdu' ν z ?_
  rw [(hdu2_at z).deriv, hdu_eq]
  have hode_k := kummerM_ode ((1 - ν) / 2) three_halves_add_nat_ne_zero (z ^ 2 / 2)
  dsimp only [u, h]
  simp only [Pi.mul_apply]
  linear_combination 2 * z * hode_k

/-! ### 2. Standard Weber Parabolic Cylinder Function `D_ν(z)` -/

/-- Standard Weber parabolic cylinder function
`D_ν(z) = 2 ^ (ν / 2) * (√π / Γ((1 - ν) / 2) * y_e(ν, z) - √(2 π) / Γ(-ν / 2) * y_o(ν, z))`. -/
def parabolicCylinderD (ν z : ℂ) : ℂ :=
  (2 : ℂ) ^ (ν / 2) *
    ((Real.sqrt Real.pi : ℂ) / Gamma ((1 - ν) / 2) * parabolicCylinderEven ν z -
      (Real.sqrt (2 * Real.pi) : ℂ) / Gamma (-ν / 2) * parabolicCylinderOdd ν z)

/-- Function-level defining formula for `Complex.parabolicCylinderD`. -/
theorem parabolicCylinderD_def (ν : ℂ) :
    parabolicCylinderD ν = fun z ↦
      (2 : ℂ) ^ (ν / 2) *
        ((Real.sqrt Real.pi : ℂ) / Gamma ((1 - ν) / 2) * parabolicCylinderEven ν z -
          (Real.sqrt (2 * Real.pi) : ℂ) / Gamma (-ν / 2) * parabolicCylinderOdd ν z) :=
  by rfl

/-- Pointwise defining formula for `Complex.parabolicCylinderD`. -/
theorem parabolicCylinderD_apply (ν z : ℂ) :
    parabolicCylinderD ν z =
      (2 : ℂ) ^ (ν / 2) *
        ((Real.sqrt Real.pi : ℂ) / Gamma ((1 - ν) / 2) * parabolicCylinderEven ν z -
          (Real.sqrt (2 * Real.pi) : ℂ) / Gamma (-ν / 2) * parabolicCylinderOdd ν z) :=
  by rfl

/-- Origin evaluation `Complex.parabolicCylinderD ν 0`. -/
theorem parabolicCylinderD_zero (ν : ℂ) :
    parabolicCylinderD ν 0 =
      (2 : ℂ) ^ (ν / 2) * (Real.sqrt Real.pi : ℂ) / Gamma ((1 - ν) / 2) := by
  simp [parabolicCylinderD_apply]
  ring

/-- `Complex.parabolicCylinderD ν` is entire on `ℂ`. -/
theorem analyticOnNhd_parabolicCylinderD (ν : ℂ) :
    AnalyticOnNhd ℂ (parabolicCylinderD ν) Set.univ := by
  rw [parabolicCylinderD_def]
  exact analyticOnNhd_const.mul
    ((analyticOnNhd_const.mul (analyticOnNhd_parabolicCylinderEven ν)).sub
      (analyticOnNhd_const.mul (analyticOnNhd_parabolicCylinderOdd ν)))

/-- `Complex.parabolicCylinderD ν` is differentiable on `ℂ`. -/
theorem differentiable_parabolicCylinderD (ν : ℂ) :
    Differentiable ℂ (parabolicCylinderD ν) :=
  fun z ↦ (analyticOnNhd_parabolicCylinderD ν z (Set.mem_univ z)).differentiableAt

/-- `Complex.parabolicCylinderD ν` is differentiable at every `z : ℂ`. -/
theorem differentiableAt_parabolicCylinderD (ν z : ℂ) :
    DifferentiableAt ℂ (parabolicCylinderD ν) z :=
  differentiable_parabolicCylinderD ν z

/-- `deriv (Complex.parabolicCylinderD ν)` is differentiable at every `z : ℂ`, yielding
`HasDerivAt` for the derivative. -/
theorem hasDerivAt_parabolicCylinderD_deriv (ν z : ℂ) :
    HasDerivAt (deriv (parabolicCylinderD ν))
      (deriv (deriv (parabolicCylinderD ν)) z) z :=
  ((analyticOnNhd_parabolicCylinderD ν).deriv z (Set.mem_univ z)).differentiableAt.hasDerivAt

/-- Origin slope `deriv (Complex.parabolicCylinderD ν) 0`. -/
theorem deriv_parabolicCylinderD_zero (ν : ℂ) :
    deriv (parabolicCylinderD ν) 0 =
      -((2 : ℂ) ^ (ν / 2) * (Real.sqrt (2 * Real.pi) : ℂ) / Gamma (-ν / 2)) := by
  have hd : HasDerivAt (parabolicCylinderD ν)
      ((2 : ℂ) ^ (ν / 2) *
        ((Real.sqrt Real.pi : ℂ) / Gamma ((1 - ν) / 2) * deriv (parabolicCylinderEven ν) 0 -
          (Real.sqrt (2 * Real.pi) : ℂ) / Gamma (-ν / 2) *
            deriv (parabolicCylinderOdd ν) 0)) 0 := by
    rw [parabolicCylinderD_def]
    exact (((differentiable_parabolicCylinderEven ν 0).hasDerivAt.const_mul _).sub
      ((differentiable_parabolicCylinderOdd ν 0).hasDerivAt.const_mul _)).const_mul _
  rw [hd.deriv, deriv_parabolicCylinderEven_zero, deriv_parabolicCylinderOdd_zero]
  ring

private lemma ofReal_sqrt_eq_cpow_half {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx (1 / 2 : ℝ)]
  norm_num

private lemma Gamma_one_half_eq_ofReal_sqrt_pi :
    Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, ofReal_sqrt_eq_cpow_half Real.pi_pos.le]

private lemma Gamma_neg_one_half_eq_complex :
    Gamma (-1 / 2 : ℂ) = -2 * (Real.sqrt Real.pi : ℂ) := by
  have h := Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, Gamma_one_half_eq_ofReal_sqrt_pi] at h
  linear_combination 2 * h

/-- Order-zero witness `Complex.parabolicCylinderD 0 z = exp (-(z ^ 2 / 4))`. -/
theorem parabolicCylinderD_zero_order (z : ℂ) :
    parabolicCylinderD 0 z = exp (-(z ^ 2 / 4)) := by
  rw [parabolicCylinderD_apply, parabolicCylinderEven_apply]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  simp only [zero_div, cpow_zero, one_mul, sub_zero, neg_zero, Gamma_zero, div_zero, zero_mul,
    Gamma_one_half_eq_ofReal_sqrt_pi, kummerM_zero_left, mul_one]
  rw [div_self hpi, one_mul]

/-- Order-one witness `Complex.parabolicCylinderD 1 z = z * exp (-(z ^ 2 / 4))`. -/
theorem parabolicCylinderD_one_order (z : ℂ) :
    parabolicCylinderD 1 z = z * exp (-(z ^ 2 / 4)) := by
  rw [parabolicCylinderD_apply, parabolicCylinderOdd_apply]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have h11 : (1 - (1 : ℂ)) / 2 = 0 := by norm_num
  have h2sq : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) :=
    (ofReal_sqrt_eq_cpow_half zero_le_two).symm
  have h2pi : (Real.sqrt (2 * Real.pi) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_mul zero_le_two, ofReal_mul]
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  rw [h11, Gamma_zero, div_zero, zero_mul, zero_sub, Gamma_neg_one_half_eq_complex, h2sq, h2pi]
  simp only [kummerM_zero_left, mul_one]
  calc (Real.sqrt 2 : ℂ) *
        (-((Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) / (-2 * (Real.sqrt Real.pi : ℂ)) *
          (z * exp (-(z ^ 2 / 4)))))
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 * (z * exp (-(z ^ 2 / 4))) := by
        field_simp [hpi]
    _ = z * exp (-(z ^ 2 / 4)) := by
        rw [hsq2]
        ring

private lemma linearComb_ode_of_ode {f g : ℂ → ℂ} {P : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf' : Differentiable ℂ (deriv f))
    (hg : Differentiable ℂ g) (hg' : Differentiable ℂ (deriv g))
    (hode_f : ∀ z, deriv (deriv f) z + P z * f z = 0)
    (hode_g : ∀ z, deriv (deriv g) z + P z * g z = 0)
    (c₁ c₂ z : ℂ) :
    deriv (deriv (fun w ↦ c₁ * f w + c₂ * g w)) z +
      P z * (c₁ * f z + c₂ * g z) = 0 := by
  have hd1 : deriv (fun w ↦ c₁ * f w + c₂ * g w) =
      fun w ↦ c₁ * deriv f w + c₂ * deriv g w := by
    ext w
    exact (((hf w).hasDerivAt.const_mul c₁).add ((hg w).hasDerivAt.const_mul c₂)).deriv
  have hd2 : deriv (deriv (fun w ↦ c₁ * f w + c₂ * g w)) z =
      c₁ * deriv (deriv f) z + c₂ * deriv (deriv g) z := by
    rw [hd1]
    exact (((hf' z).hasDerivAt.const_mul c₁).add ((hg' z).hasDerivAt.const_mul c₂)).deriv
  rw [hd2]
  linear_combination c₁ * hode_f z + c₂ * hode_g z

/-- **Weber's ODE** for `Complex.parabolicCylinderD ν`:
`y''(z) + (ν + 1 / 2 - z ^ 2 / 4) * y(z) = 0` for all `ν, z : ℂ`. -/
theorem parabolicCylinderD_ode (ν z : ℂ) :
    deriv (deriv (parabolicCylinderD ν)) z +
      (ν + 1 / 2 - z ^ 2 / 4) * parabolicCylinderD ν z = 0 := by
  have heq : parabolicCylinderD ν = fun w ↦
      ((2 : ℂ) ^ (ν / 2) * ((Real.sqrt Real.pi : ℂ) / Gamma ((1 - ν) / 2))) *
          parabolicCylinderEven ν w +
        (-((2 : ℂ) ^ (ν / 2) * ((Real.sqrt (2 * Real.pi) : ℂ) / Gamma (-ν / 2)))) *
          parabolicCylinderOdd ν w := by
    ext w
    rw [parabolicCylinderD_apply]
    ring
  rw [heq]
  exact linearComb_ode_of_ode
    (differentiable_parabolicCylinderEven ν)
    (fun w ↦ ((analyticOnNhd_parabolicCylinderEven ν).deriv w (Set.mem_univ w)).differentiableAt)
    (differentiable_parabolicCylinderOdd ν)
    (fun w ↦ ((analyticOnNhd_parabolicCylinderOdd ν).deriv w (Set.mem_univ w)).differentiableAt)
    (parabolicCylinderEven_ode ν) (parabolicCylinderOdd_ode ν) _ _ z

private lemma hasDerivAt_I_mul_parabolicCylinderD (ν w : ℂ) :
    HasDerivAt (fun t : ℂ ↦ parabolicCylinderD ν (I * t))
      (I * deriv (parabolicCylinderD ν) (I * w)) w := by
  have haff : HasDerivAt (fun t : ℂ ↦ I * t) I w := by
    simpa [mul_one] using (hasDerivAt_id' w).const_mul I
  have hcomp : HasDerivAt (parabolicCylinderD ν ∘ fun t : ℂ ↦ I * t)
      (deriv (parabolicCylinderD ν) (I * w) * I) w :=
    (differentiableAt_parabolicCylinderD ν (I * w)).hasDerivAt.comp w haff
  exact hcomp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_I_mul_deriv_parabolicCylinderD (ν w : ℂ) :
    HasDerivAt (fun t : ℂ ↦ deriv (parabolicCylinderD ν) (I * t))
      (I * deriv (deriv (parabolicCylinderD ν)) (I * w)) w := by
  have haff : HasDerivAt (fun t : ℂ ↦ I * t) I w := by
    simpa [mul_one] using (hasDerivAt_id' w).const_mul I
  have hcomp : HasDerivAt (deriv (parabolicCylinderD ν) ∘ fun t : ℂ ↦ I * t)
      (deriv (deriv (parabolicCylinderD ν)) (I * w) * I) w :=
    (hasDerivAt_parabolicCylinderD_deriv ν (I * w)).comp w haff
  exact hcomp.congr_deriv (mul_comm _ _)

/-- **Companion Weber ODE** for `z ↦ Complex.parabolicCylinderD (-ν - 1) (I * z)`:
`y''(z) + (ν + 1 / 2 - z ^ 2 / 4) * y(z) = 0` for all `ν, z : ℂ`. -/
theorem parabolicCylinderD_companion_ode (ν z : ℂ) :
    deriv (deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * w))) z +
      (ν + 1 / 2 - z ^ 2 / 4) * parabolicCylinderD (-ν - 1) (I * z) = 0 := by
  have hd1 : deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * w)) =
      fun w ↦ I * deriv (parabolicCylinderD (-ν - 1)) (I * w) :=
    funext fun w ↦ (hasDerivAt_I_mul_parabolicCylinderD (-ν - 1) w).deriv
  have hd2 : deriv (deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * w))) z =
      -deriv (deriv (parabolicCylinderD (-ν - 1))) (I * z) := by
    rw [hd1]
    have hcomp := (hasDerivAt_I_mul_deriv_parabolicCylinderD (-ν - 1) z).const_mul I
    calc deriv (fun w ↦ I * deriv (parabolicCylinderD (-ν - 1)) (I * w)) z
        = I * (I * deriv (deriv (parabolicCylinderD (-ν - 1))) (I * z)) := hcomp.deriv
      _ = -deriv (deriv (parabolicCylinderD (-ν - 1))) (I * z) := by
          rw [← mul_assoc, I_mul_I]; ring
  rw [hd2]
  have hode := parabolicCylinderD_ode (-ν - 1) (I * z)
  have hpot : (-ν - 1) + 1 / 2 - (I * z) ^ 2 / 4 = -(ν + 1 / 2 - z ^ 2 / 4) := by
    rw [mul_pow, I_sq]; ring
  rw [hpot] at hode
  linear_combination -hode

/-! ### 3. Exact Wronskian and Linear Independence -/

private lemma wronskian_const_of_ode {f g : ℂ → ℂ} {P : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf' : Differentiable ℂ (deriv f))
    (hg : Differentiable ℂ g) (hg' : Differentiable ℂ (deriv g))
    (hode_f : ∀ z, deriv (deriv f) z + P z * f z = 0)
    (hode_g : ∀ z, deriv (deriv g) z + P z * g z = 0)
    (z : ℂ) :
    f z * deriv g z - deriv f z * g z = f 0 * deriv g 0 - deriv f 0 * g 0 := by
  let W : ℂ → ℂ := fun w ↦ f w * deriv g w - deriv f w * g w
  have hW : ∀ w : ℂ, HasDerivAt W 0 w := fun w ↦ by
    have hd := ((hf w).hasDerivAt.mul (hg' w).hasDerivAt).sub
      ((hf' w).hasDerivAt.mul (hg w).hasDerivAt)
    refine hd.congr_deriv ?_
    linear_combination f w * hode_g w - g w * hode_f w
  exact is_const_of_deriv_eq_zero (fun w ↦ (hW w).differentiableAt)
    (fun w ↦ (hW w).deriv) z 0

private lemma sin_pi_mul_half_sub_half (ν : ℂ) :
    -I * sin (Real.pi * ((1 - ν) / 2)) + sin (Real.pi * (-ν / 2)) =
      exp (-I * Real.pi * (ν + 1) / 2) := by
  have h1 : Real.pi * ((1 - ν) / 2) = Real.pi / 2 - Real.pi * ν / 2 := by ring
  have h2 : Real.pi * (-ν / 2) = -(Real.pi * ν / 2) := by ring
  have h3 : -I * Real.pi * (ν + 1) / 2 = (-(Real.pi * ν / 2 + Real.pi / 2)) * I := by ring
  rw [h1, sin_pi_div_two_sub, h2, sin_neg, h3, exp_mul_I, cos_neg, sin_neg,
    cos_add_pi_div_two, sin_add_pi_div_two]
  ring

/-- **Exact Wronskian** of `(parabolicCylinderD ν, fun w ↦ parabolicCylinderD (-ν - 1) (I * w))`
on `ℂ`: equal everywhere to `exp (-I * Real.pi * (ν + 1) / 2)`. -/
theorem wronskian_parabolicCylinderD_companion (ν z : ℂ) :
    parabolicCylinderD ν z * deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * w)) z -
      deriv (parabolicCylinderD ν) z * parabolicCylinderD (-ν - 1) (I * z) =
      exp (-I * Real.pi * (ν + 1) / 2) := by
  let f : ℂ → ℂ := parabolicCylinderD ν
  let g : ℂ → ℂ := fun w ↦ parabolicCylinderD (-ν - 1) (I * w)
  have hf : Differentiable ℂ f := differentiable_parabolicCylinderD ν
  have hf' : Differentiable ℂ (deriv f) := fun w ↦
    (hasDerivAt_parabolicCylinderD_deriv ν w).differentiableAt
  have hg : Differentiable ℂ g := fun w ↦
    (hasDerivAt_I_mul_parabolicCylinderD (-ν - 1) w).differentiableAt
  have hdg_eq : deriv g = fun w ↦ I * deriv (parabolicCylinderD (-ν - 1)) (I * w) :=
    funext fun w ↦ (hasDerivAt_I_mul_parabolicCylinderD (-ν - 1) w).deriv
  have hg' : Differentiable ℂ (deriv g) := by
    rw [hdg_eq]
    intro w
    exact ((hasDerivAt_I_mul_deriv_parabolicCylinderD (-ν - 1) w).const_mul I).differentiableAt
  have hconst := wronskian_const_of_ode hf hf' hg hg'
    (parabolicCylinderD_ode ν) (parabolicCylinderD_companion_ode ν) z
  rw [hconst]
  dsimp only [f, g]
  rw [hdg_eq]
  simp only [mul_zero]
  rw [parabolicCylinderD_zero, deriv_parabolicCylinderD_zero,
    parabolicCylinderD_zero, deriv_parabolicCylinderD_zero]
  have h2pow : (2 : ℂ) ^ (ν / 2) * (2 : ℂ) ^ ((-ν - 1) / 2) = (Real.sqrt 2 : ℂ)⁻¹ := by
    have hsqrt : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) :=
      (ofReal_sqrt_eq_cpow_half zero_le_two).symm
    rw [← cpow_add (ν / 2) ((-ν - 1) / 2) two_ne_zero,
      show ν / 2 + (-ν - 1) / 2 = -(1 / 2 : ℂ) by ring,
      cpow_neg, hsqrt]
  have hpi_mul : (Real.sqrt Real.pi : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
      (Real.sqrt 2 : ℂ) * (Real.pi : ℂ) := by
    calc (Real.sqrt Real.pi : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)
        = (((Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt 2 : ℝ) : ℂ) := by
          rw [Real.sqrt_mul zero_le_two]
          push_cast
          ring
      _ = (Real.sqrt 2 : ℂ) * (Real.pi : ℂ) := by
          rw [Real.mul_self_sqrt Real.pi_pos.le, ofReal_mul]
          ring
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hpref : (2 : ℂ) ^ (ν / 2) * (2 : ℂ) ^ ((-ν - 1) / 2) *
      ((Real.sqrt Real.pi : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) = (Real.pi : ℂ) := by
    rw [h2pow, hpi_mul]
    field_simp [hsqrt2]
  have hG1 : (Real.pi : ℂ) * (Gamma ((1 - ν) / 2) * Gamma (-(-ν - 1) / 2))⁻¹ =
      sin (Real.pi * ((1 - ν) / 2)) := by
    have heq : -(-ν - 1) / 2 = 1 - (1 - ν) / 2 := by ring
    have hinv := congrArg Inv.inv (Complex.Gamma_mul_Gamma_one_sub ((1 - ν) / 2))
    rw [inv_div] at hinv
    rw [heq, hinv, mul_div_cancel₀ _ (ofReal_ne_zero.mpr Real.pi_ne_zero)]
  have hG2 : (Real.pi : ℂ) * (Gamma (-ν / 2) * Gamma ((1 - (-ν - 1)) / 2))⁻¹ =
      sin (Real.pi * (-ν / 2)) := by
    have heq : (1 - (-ν - 1)) / 2 = 1 - (-ν / 2) := by ring
    have hinv := congrArg Inv.inv (Complex.Gamma_mul_Gamma_one_sub (-ν / 2))
    rw [inv_div] at hinv
    rw [heq, hinv, mul_div_cancel₀ _ (ofReal_ne_zero.mpr Real.pi_ne_zero)]
  calc ((2 : ℂ) ^ (ν / 2) * (Real.sqrt Real.pi : ℂ) / Gamma ((1 - ν) / 2)) *
          (I * -((2 : ℂ) ^ ((-ν - 1) / 2) * (Real.sqrt (2 * Real.pi) : ℂ) /
            Gamma (-(-ν - 1) / 2))) -
        (-((2 : ℂ) ^ (ν / 2) * (Real.sqrt (2 * Real.pi) : ℂ) / Gamma (-ν / 2))) *
          ((2 : ℂ) ^ ((-ν - 1) / 2) * (Real.sqrt Real.pi : ℂ) /
            Gamma ((1 - (-ν - 1)) / 2))
      = -I * (((2 : ℂ) ^ (ν / 2) * (2 : ℂ) ^ ((-ν - 1) / 2) *
            ((Real.sqrt Real.pi : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
          (Gamma ((1 - ν) / 2) * Gamma (-(-ν - 1) / 2))⁻¹) +
        (((2 : ℂ) ^ (ν / 2) * (2 : ℂ) ^ ((-ν - 1) / 2) *
            ((Real.sqrt Real.pi : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ))) *
          (Gamma (-ν / 2) * Gamma ((1 - (-ν - 1)) / 2))⁻¹) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
    _ = -I * sin (Real.pi * ((1 - ν) / 2)) + sin (Real.pi * (-ν / 2)) := by
          rw [hpref, hG1, hG2]
    _ = exp (-I * Real.pi * (ν + 1) / 2) := sin_pi_mul_half_sub_half ν

/-- **Nonvanishing of the companion parabolic cylinder Wronskian** on `ℂ`. -/
theorem wronskian_parabolicCylinderD_companion_ne_zero (ν z : ℂ) :
    parabolicCylinderD ν z * deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * w)) z -
      deriv (parabolicCylinderD ν) z * parabolicCylinderD (-ν - 1) (I * z) ≠ 0 := by
  rw [wronskian_parabolicCylinderD_companion]
  exact Complex.exp_ne_zero _

private lemma linearIndependent_pair_of_wronskian_ne_zero {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : DifferentiableAt ℂ f z₀) (hg : DifferentiableAt ℂ g z₀)
    (hW : f z₀ * deriv g z₀ - deriv f z₀ * g z₀ ≠ 0) :
    LinearIndependent ℂ ![f, g] := by
  rw [Fintype.linearIndependent_iff]
  intro α hα i
  have hzero : ∀ z : ℂ, α 0 * f z + α 1 * g z = 0 := fun z ↦ by
    have hz := congrFun hα z
    simpa only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] using hz
  have hval : α 0 * f z₀ + α 1 * g z₀ = 0 := hzero z₀
  have hd : α 0 * deriv f z₀ + α 1 * deriv g z₀ = 0 := by
    have hsum : HasDerivAt (fun z ↦ α 0 * f z + α 1 * g z)
        (α 0 * deriv f z₀ + α 1 * deriv g z₀) z₀ :=
      (hf.hasDerivAt.const_mul (α 0)).add (hg.hasDerivAt.const_mul (α 1))
    have hfn : (fun z ↦ α 0 * f z + α 1 * g z) = 0 := funext hzero
    rw [← hsum.deriv, hfn, Pi.zero_def, deriv_const]
  have h0 : α 0 = 0 := by
    have hmul : α 0 * (f z₀ * deriv g z₀ - deriv f z₀ * g z₀) = 0 := by
      linear_combination deriv g z₀ * hval - g z₀ * hd
    exact (mul_eq_zero.mp hmul).resolve_right hW
  have h1 : α 1 = 0 := by
    have hmul : α 1 * (f z₀ * deriv g z₀ - deriv f z₀ * g z₀) = 0 := by
      linear_combination f z₀ * hd - deriv f z₀ * hval
    exact (mul_eq_zero.mp hmul).resolve_right hW
  fin_cases i <;> assumption

private lemma linearIndependent_real_pair_of_wronskian_ne_zero (f g : ℂ → ℂ) (r₀ : ℝ)
    (hf : DifferentiableAt ℂ f (r₀ : ℂ)) (hg : DifferentiableAt ℂ g (r₀ : ℂ))
    (hW : f (r₀ : ℂ) * deriv g (r₀ : ℂ) - deriv f (r₀ : ℂ) * g (r₀ : ℂ) ≠ 0) :
    LinearIndependent ℂ ![fun r : ℝ ↦ f (r : ℂ), fun r : ℝ ↦ g (r : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro α hα i
  have hzero : ∀ r : ℝ, α 0 * f (r : ℂ) + α 1 * g (r : ℂ) = 0 := fun r ↦ by
    have hr := congrFun hα r
    simpa only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] using hr
  have hval : α 0 * f (r₀ : ℂ) + α 1 * g (r₀ : ℂ) = 0 := hzero r₀
  have hd : α 0 * deriv f (r₀ : ℂ) + α 1 * deriv g (r₀ : ℂ) = 0 := by
    have hfR : HasDerivAt (fun r : ℝ ↦ f (r : ℂ)) (deriv f (r₀ : ℂ)) r₀ :=
      hf.hasDerivAt.comp_ofReal
    have hgR : HasDerivAt (fun r : ℝ ↦ g (r : ℂ)) (deriv g (r₀ : ℂ)) r₀ :=
      hg.hasDerivAt.comp_ofReal
    have hsum : HasDerivAt (fun r : ℝ ↦ α 0 * f (r : ℂ) + α 1 * g (r : ℂ))
        (α 0 * deriv f (r₀ : ℂ) + α 1 * deriv g (r₀ : ℂ)) r₀ :=
      (hfR.const_mul (α 0)).add (hgR.const_mul (α 1))
    have hfn : (fun r : ℝ ↦ α 0 * f (r : ℂ) + α 1 * g (r : ℂ)) = 0 := funext hzero
    rw [← hsum.deriv, hfn, Pi.zero_def, deriv_const]
  have h0 : α 0 = 0 := by
    have hmul : α 0 * (f (r₀ : ℂ) * deriv g (r₀ : ℂ) - deriv f (r₀ : ℂ) * g (r₀ : ℂ)) = 0 := by
      linear_combination deriv g (r₀ : ℂ) * hval - g (r₀ : ℂ) * hd
    exact (mul_eq_zero.mp hmul).resolve_right hW
  have h1 : α 1 = 0 := by
    have hmul : α 1 * (f (r₀ : ℂ) * deriv g (r₀ : ℂ) - deriv f (r₀ : ℂ) * g (r₀ : ℂ)) = 0 := by
      linear_combination f (r₀ : ℂ) * hd - deriv f (r₀ : ℂ) * hval
    exact (mul_eq_zero.mp hmul).resolve_right hW
  fin_cases i <;> assumption

/-- **`ℂ`-linear independence** of `parabolicCylinderD ν` and
`fun z ↦ parabolicCylinderD (-ν - 1) (I * z)` on `ℂ`. -/
theorem linearIndependent_parabolicCylinderD_companion (ν : ℂ) :
    LinearIndependent ℂ
      ![(parabolicCylinderD ν : ℂ → ℂ), fun z ↦ parabolicCylinderD (-ν - 1) (I * z)] :=
  linearIndependent_pair_of_wronskian_ne_zero
    (differentiableAt_parabolicCylinderD ν 0)
    (hasDerivAt_I_mul_parabolicCylinderD (-ν - 1) 0).differentiableAt
    (wronskian_parabolicCylinderD_companion_ne_zero ν 0)

/-- **`ℂ`-linear independence** of `fun r : ℝ ↦ parabolicCylinderD ν (r : ℂ)` and
`fun r : ℝ ↦ parabolicCylinderD (-ν - 1) (I * (r : ℂ))` on `ℝ`. -/
theorem linearIndependent_parabolicCylinderD_companion_real (ν : ℂ) :
    LinearIndependent ℂ
      ![fun r : ℝ ↦ parabolicCylinderD ν (r : ℂ),
        fun r : ℝ ↦ parabolicCylinderD (-ν - 1) (I * (r : ℂ))] :=
  linearIndependent_real_pair_of_wronskian_ne_zero
    (parabolicCylinderD ν) (fun w : ℂ ↦ parabolicCylinderD (-ν - 1) (I * w)) 0
    (differentiableAt_parabolicCylinderD ν ((0 : ℝ) : ℂ))
    (hasDerivAt_I_mul_parabolicCylinderD (-ν - 1) ((0 : ℝ) : ℂ)).differentiableAt
    (wronskian_parabolicCylinderD_companion_ne_zero ν ((0 : ℝ) : ℂ))

/-! ### 4. Affine-Scaled Quadratic Potential Solver -/

private lemma hasDerivAt_affine (γ ω w : ℂ) :
    HasDerivAt (fun t : ℂ ↦ γ + ω * t) ω w :=
  (((hasDerivAt_id' w).const_mul ω).const_add γ).congr_deriv (mul_one ω)

private lemma hasDerivAt_parabolicCylinderD_affine (ν γ ω w : ℂ) :
    HasDerivAt (fun t : ℂ ↦ parabolicCylinderD ν (γ + ω * t))
      (ω * deriv (parabolicCylinderD ν) (γ + ω * w)) w := by
  have hcomp : HasDerivAt (parabolicCylinderD ν ∘ fun t : ℂ ↦ γ + ω * t)
      (deriv (parabolicCylinderD ν) (γ + ω * w) * ω) w :=
    (differentiableAt_parabolicCylinderD ν (γ + ω * w)).hasDerivAt.comp w
      (hasDerivAt_affine γ ω w)
  exact hcomp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_parabolicCylinderD_affine (ν γ ω w : ℂ) :
    HasDerivAt (fun t : ℂ ↦ deriv (parabolicCylinderD ν) (γ + ω * t))
      (ω * deriv (deriv (parabolicCylinderD ν)) (γ + ω * w)) w := by
  have hcomp : HasDerivAt (deriv (parabolicCylinderD ν) ∘ fun t : ℂ ↦ γ + ω * t)
      (deriv (deriv (parabolicCylinderD ν)) (γ + ω * w) * ω) w :=
    (hasDerivAt_parabolicCylinderD_deriv ν (γ + ω * w)).comp w (hasDerivAt_affine γ ω w)
  exact hcomp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_parabolicCylinderD_companion_affine (ν γ ω w : ℂ) :
    HasDerivAt (fun t : ℂ ↦ parabolicCylinderD (-ν - 1) (I * (γ + ω * t)))
      ((I * ω) * deriv (parabolicCylinderD (-ν - 1)) (I * (γ + ω * w))) w := by
  have hiaff : HasDerivAt (fun t : ℂ ↦ I * (γ + ω * t)) (I * ω) w :=
    (hasDerivAt_affine γ ω w).const_mul I
  have hcomp : HasDerivAt (parabolicCylinderD (-ν - 1) ∘ fun t : ℂ ↦ I * (γ + ω * t))
      (deriv (parabolicCylinderD (-ν - 1)) (I * (γ + ω * w)) * (I * ω)) w :=
    (differentiableAt_parabolicCylinderD (-ν - 1) (I * (γ + ω * w))).hasDerivAt.comp w hiaff
  exact hcomp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_parabolicCylinderD_companion_affine (ν γ ω w : ℂ) :
    HasDerivAt (fun t : ℂ ↦ deriv (parabolicCylinderD (-ν - 1)) (I * (γ + ω * t)))
      ((I * ω) * deriv (deriv (parabolicCylinderD (-ν - 1))) (I * (γ + ω * w))) w := by
  have hiaff : HasDerivAt (fun t : ℂ ↦ I * (γ + ω * t)) (I * ω) w :=
    (hasDerivAt_affine γ ω w).const_mul I
  have hcomp : HasDerivAt (deriv (parabolicCylinderD (-ν - 1)) ∘ fun t : ℂ ↦ I * (γ + ω * t))
      (deriv (deriv (parabolicCylinderD (-ν - 1))) (I * (γ + ω * w)) * (I * ω)) w :=
    (hasDerivAt_parabolicCylinderD_deriv (-ν - 1) (I * (γ + ω * w))).comp w hiaff
  exact hcomp.congr_deriv (mul_comm _ _)

private lemma quadratic_potential_affine_id {C₁ C₂ C₃ a ω : ℂ} (hC₃ : C₃ ≠ 0)
    (hω : ω ^ 4 = -4 * C₃) (z : ℂ) :
    let γ := ω * (C₂ - 2 * a * C₃) / (2 * C₃)
    let ν := -1 / 2 + (C₁ - C₂ ^ 2 / (4 * C₃)) / ω ^ 2
    ω ^ 2 * (ν + 1 / 2 - (γ + ω * z) ^ 2 / 4) =
      C₁ + C₂ * (z - a) + C₃ * (z - a) ^ 2 := by
  intro γ ν
  have hω4 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hω
    rcases mul_eq_zero.mp hω.symm with h4 | hC0
    · norm_num at h4
    · exact hC₃ hC0
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω4
  calc ω ^ 2 * (ν + 1 / 2 - (γ + ω * z) ^ 2 / 4)
      = C₁ - C₂ ^ 2 / (4 * C₃) -
          ω ^ 4 * ((C₂ - 2 * a * C₃) / (2 * C₃) + z) ^ 2 / 4 := by
        dsimp only [γ, ν]
        field_simp [hω2]
        ring
    _ = C₁ - C₂ ^ 2 / (4 * C₃) -
          (-4 * C₃) * ((C₂ - 2 * a * C₃) / (2 * C₃) + z) ^ 2 / 4 := by rw [hω]
    _ = C₁ + C₂ * (z - a) + C₃ * (z - a) ^ 2 := by
        field_simp [hC₃]
        ring

private lemma affine_ode_of_weber_ode {u : ℂ → ℂ} {C₁ C₂ C₃ a ω : ℂ} (hC₃ : C₃ ≠ 0)
    (hω : ω ^ 4 = -4 * C₃) (hu : Differentiable ℂ u) (hu' : Differentiable ℂ (deriv u))
    (hode : ∀ w : ℂ, deriv (deriv u) w +
      ((-1 / 2 + (C₁ - C₂ ^ 2 / (4 * C₃)) / ω ^ 2) + 1 / 2 - w ^ 2 / 4) * u w = 0)
    (z : ℂ) :
    let γ := ω * (C₂ - 2 * a * C₃) / (2 * C₃)
    deriv (deriv (fun w ↦ u (γ + ω * w))) z +
      (C₁ + C₂ * (z - a) + C₃ * (z - a) ^ 2) * u (γ + ω * z) = 0 := by
  intro γ
  have hd1 : deriv (fun w ↦ u (γ + ω * w)) = fun w ↦ ω * deriv u (γ + ω * w) := by
    ext w
    have hcomp : HasDerivAt (u ∘ fun t : ℂ ↦ γ + ω * t)
        (deriv u (γ + ω * w) * ω) w :=
      (hu (γ + ω * w)).hasDerivAt.comp w (hasDerivAt_affine γ ω w)
    exact (hcomp.congr_deriv (mul_comm _ _)).deriv
  have hd2 : deriv (deriv (fun w ↦ u (γ + ω * w))) z =
      ω ^ 2 * deriv (deriv u) (γ + ω * z) := by
    rw [hd1]
    have hcomp : HasDerivAt (deriv u ∘ fun t : ℂ ↦ γ + ω * t)
        (deriv (deriv u) (γ + ω * z) * ω) z :=
      (hu' (γ + ω * z)).hasDerivAt.comp z (hasDerivAt_affine γ ω z)
    calc deriv (fun w ↦ ω * deriv u (γ + ω * w)) z
        = ω * (deriv (deriv u) (γ + ω * z) * ω) := (hcomp.const_mul ω).deriv
      _ = ω ^ 2 * deriv (deriv u) (γ + ω * z) := by ring
  rw [hd2, ← quadratic_potential_affine_id hC₃ hω z]
  linear_combination ω ^ 2 * hode (γ + ω * z)

/-- **Affine quadratic-potential ODE** for the first Weber solution `D_ν(γ + ω z)`:
`Y''(z) + (C₁ + C₂ (z - a) + C₃ (z - a)²) Y(z) = 0`. -/
theorem parabolicCylinderD_affine_ode {C₁ C₂ C₃ a ω : ℂ} (hC₃ : C₃ ≠ 0)
    (hω : ω ^ 4 = -4 * C₃) (z : ℂ) :
    let γ := ω * (C₂ - 2 * a * C₃) / (2 * C₃)
    let ν := -1 / 2 + (C₁ - C₂ ^ 2 / (4 * C₃)) / ω ^ 2
    deriv (deriv (fun w ↦ parabolicCylinderD ν (γ + ω * w))) z +
      (C₁ + C₂ * (z - a) + C₃ * (z - a) ^ 2) * parabolicCylinderD ν (γ + ω * z) = 0 := by
  intro γ ν
  exact affine_ode_of_weber_ode hC₃ hω
    (differentiable_parabolicCylinderD ν)
    (fun w ↦ (hasDerivAt_parabolicCylinderD_deriv ν w).differentiableAt)
    (parabolicCylinderD_ode ν) z

/-- **Affine quadratic-potential ODE** for the companion Weber solution `D_{-ν-1}(i (γ + ω z))`:
`Y''(z) + (C₁ + C₂ (z - a) + C₃ (z - a)²) Y(z) = 0`. -/
theorem parabolicCylinderD_companion_affine_ode {C₁ C₂ C₃ a ω : ℂ} (hC₃ : C₃ ≠ 0)
    (hω : ω ^ 4 = -4 * C₃) (z : ℂ) :
    let γ := ω * (C₂ - 2 * a * C₃) / (2 * C₃)
    let ν := -1 / 2 + (C₁ - C₂ ^ 2 / (4 * C₃)) / ω ^ 2
    deriv (deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * (γ + ω * w)))) z +
      (C₁ + C₂ * (z - a) + C₃ * (z - a) ^ 2) *
        parabolicCylinderD (-ν - 1) (I * (γ + ω * z)) = 0 := by
  intro γ ν
  let u : ℂ → ℂ := fun t ↦ parabolicCylinderD (-ν - 1) (I * t)
  have hu : Differentiable ℂ u := fun w ↦
    (hasDerivAt_I_mul_parabolicCylinderD (-ν - 1) w).differentiableAt
  have hdu_eq : deriv u = fun w ↦ I * deriv (parabolicCylinderD (-ν - 1)) (I * w) :=
    funext fun w ↦ (hasDerivAt_I_mul_parabolicCylinderD (-ν - 1) w).deriv
  have hu' : Differentiable ℂ (deriv u) := by
    rw [hdu_eq]
    intro w
    exact ((hasDerivAt_I_mul_deriv_parabolicCylinderD (-ν - 1) w).const_mul I).differentiableAt
  exact affine_ode_of_weber_ode hC₃ hω hu hu' (parabolicCylinderD_companion_ode ν) z

/-- **General linear-combination ODE** on `ℂ` for the affine parabolic cylinder basis. -/
theorem parabolicCylinderD_affine_linearComb_ode {C₁ C₂ C₃ a ω : ℂ} (hC₃ : C₃ ≠ 0)
    (hω : ω ^ 4 = -4 * C₃) (c₁ c₂ z : ℂ) :
    let γ := ω * (C₂ - 2 * a * C₃) / (2 * C₃)
    let ν := -1 / 2 + (C₁ - C₂ ^ 2 / (4 * C₃)) / ω ^ 2
    deriv (deriv (fun w ↦
        c₁ * parabolicCylinderD ν (γ + ω * w) +
          c₂ * parabolicCylinderD (-ν - 1) (I * (γ + ω * w)))) z +
      (C₁ + C₂ * (z - a) + C₃ * (z - a) ^ 2) *
        (c₁ * parabolicCylinderD ν (γ + ω * z) +
          c₂ * parabolicCylinderD (-ν - 1) (I * (γ + ω * z))) = 0 := by
  intro γ ν
  let f₁ : ℂ → ℂ := fun w ↦ parabolicCylinderD ν (γ + ω * w)
  let f₂ : ℂ → ℂ := fun w ↦ parabolicCylinderD (-ν - 1) (I * (γ + ω * w))
  have hf₁ : Differentiable ℂ f₁ := fun w ↦
    (hasDerivAt_parabolicCylinderD_affine ν γ ω w).differentiableAt
  have hdf₁_eq : deriv f₁ = fun w ↦ ω * deriv (parabolicCylinderD ν) (γ + ω * w) :=
    funext fun w ↦ (hasDerivAt_parabolicCylinderD_affine ν γ ω w).deriv
  have hf₁' : Differentiable ℂ (deriv f₁) := by
    rw [hdf₁_eq]
    intro w
    exact ((hasDerivAt_deriv_parabolicCylinderD_affine ν γ ω w).const_mul ω).differentiableAt
  have hf₂ : Differentiable ℂ f₂ := fun w ↦
    (hasDerivAt_parabolicCylinderD_companion_affine ν γ ω w).differentiableAt
  have hdf₂_eq : deriv f₂ =
      fun w ↦ (I * ω) * deriv (parabolicCylinderD (-ν - 1)) (I * (γ + ω * w)) :=
    funext fun w ↦ (hasDerivAt_parabolicCylinderD_companion_affine ν γ ω w).deriv
  have hf₂' : Differentiable ℂ (deriv f₂) := by
    rw [hdf₂_eq]
    intro w
    exact ((hasDerivAt_deriv_parabolicCylinderD_companion_affine ν γ ω w).const_mul
      (I * ω)).differentiableAt
  exact linearComb_ode_of_ode hf₁ hf₁' hf₂ hf₂'
    (parabolicCylinderD_affine_ode hC₃ hω)
    (parabolicCylinderD_companion_affine_ode hC₃ hω) c₁ c₂ z

/-- **General linear-combination ODE** on `ℝ → ℂ` for the affine parabolic cylinder basis. -/
theorem parabolicCylinderD_affine_linearComb_real_ode {C₁ C₂ C₃ a ω : ℂ} (hC₃ : C₃ ≠ 0)
    (hω : ω ^ 4 = -4 * C₃) (c₁ c₂ : ℂ) (r : ℝ) :
    let γ := ω * (C₂ - 2 * a * C₃) / (2 * C₃)
    let ν := -1 / 2 + (C₁ - C₂ ^ 2 / (4 * C₃)) / ω ^ 2
    deriv (deriv (fun t : ℝ ↦
        c₁ * parabolicCylinderD ν (γ + ω * (t : ℂ)) +
          c₂ * parabolicCylinderD (-ν - 1) (I * (γ + ω * (t : ℂ))))) r +
      (C₁ + C₂ * ((r : ℂ) - a) + C₃ * ((r : ℂ) - a) ^ 2) *
        (c₁ * parabolicCylinderD ν (γ + ω * (r : ℂ)) +
          c₂ * parabolicCylinderD (-ν - 1) (I * (γ + ω * (r : ℂ)))) = 0 := by
  intro γ ν
  let F : ℂ → ℂ := fun w ↦
    c₁ * parabolicCylinderD ν (γ + ω * w) +
      c₂ * parabolicCylinderD (-ν - 1) (I * (γ + ω * w))
  have hF_at : ∀ w : ℂ, HasDerivAt F
      (c₁ * (ω * deriv (parabolicCylinderD ν) (γ + ω * w)) +
        c₂ * ((I * ω) * deriv (parabolicCylinderD (-ν - 1)) (I * (γ + ω * w)))) w := fun w ↦
    ((hasDerivAt_parabolicCylinderD_affine ν γ ω w).const_mul c₁).add
      ((hasDerivAt_parabolicCylinderD_companion_affine ν γ ω w).const_mul c₂)
  have hdF_eq : deriv F = fun w ↦
      c₁ * (ω * deriv (parabolicCylinderD ν) (γ + ω * w)) +
        c₂ * ((I * ω) * deriv (parabolicCylinderD (-ν - 1)) (I * (γ + ω * w))) :=
    funext fun w ↦ (hF_at w).deriv
  have hdF : Differentiable ℂ (deriv F) := by
    rw [hdF_eq]
    intro w
    have h1 := ((hasDerivAt_deriv_parabolicCylinderD_affine ν γ ω w).const_mul ω).const_mul c₁
    have h2 := ((hasDerivAt_deriv_parabolicCylinderD_companion_affine ν γ ω w).const_mul
      (I * ω)).const_mul c₂
    exact (h1.add h2).differentiableAt
  have hd1R : deriv (fun t : ℝ ↦ F (t : ℂ)) = fun t : ℝ ↦ deriv F (t : ℂ) := by
    ext t
    have h := (hF_at (t : ℂ)).comp_ofReal
    rw [h.deriv, (hF_at (t : ℂ)).deriv]
  have hd2R : deriv (deriv (fun t : ℝ ↦ F (t : ℂ))) r = deriv (deriv F) (r : ℂ) := by
    rw [hd1R]
    exact (hdF (r : ℂ)).hasDerivAt.comp_ofReal.deriv
  rw [hd2R]
  exact parabolicCylinderD_affine_linearComb_ode hC₃ hω c₁ c₂ (r : ℂ)

private lemma wronskian_parabolicCylinderD_affine_ne_zero (ν γ : ℂ) {ω : ℂ} (hω : ω ≠ 0) :
    let f : ℂ → ℂ := fun z ↦ parabolicCylinderD ν (γ + ω * z)
    let g : ℂ → ℂ := fun z ↦ parabolicCylinderD (-ν - 1) (I * (γ + ω * z))
    f 0 * deriv g 0 - deriv f 0 * g 0 ≠ 0 := by
  intro f g
  have hdf : deriv f 0 = ω * deriv (parabolicCylinderD ν) γ := by
    have h := (hasDerivAt_parabolicCylinderD_affine ν γ ω 0).deriv
    simpa [f] using h
  have hdg : deriv g 0 = ω * deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * w)) γ := by
    have hg1 : deriv g 0 = (I * ω) * deriv (parabolicCylinderD (-ν - 1)) (I * γ) := by
      have h := (hasDerivAt_parabolicCylinderD_companion_affine ν γ ω 0).deriv
      simpa [g] using h
    have hg2 : deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * w)) γ =
        I * deriv (parabolicCylinderD (-ν - 1)) (I * γ) :=
      (hasDerivAt_I_mul_parabolicCylinderD (-ν - 1) γ).deriv
    rw [hg1, hg2]
    ring
  have heq : f 0 * deriv g 0 - deriv f 0 * g 0 =
      ω * (parabolicCylinderD ν γ * deriv (fun w ↦ parabolicCylinderD (-ν - 1) (I * w)) γ -
        deriv (parabolicCylinderD ν) γ * parabolicCylinderD (-ν - 1) (I * γ)) := by
    dsimp only [f, g]
    rw [hdf, hdg, mul_zero, add_zero]
    ring
  rw [heq]
  exact mul_ne_zero hω (wronskian_parabolicCylinderD_companion_ne_zero ν γ)

/-- **`ℂ`-linear independence** on `ℂ` of the affine-scaled Weber pair when `ω ≠ 0`. -/
theorem linearIndependent_parabolicCylinderD_affine (ν γ : ℂ) {ω : ℂ} (hω : ω ≠ 0) :
    LinearIndependent ℂ
      ![fun z : ℂ ↦ parabolicCylinderD ν (γ + ω * z),
        fun z : ℂ ↦ parabolicCylinderD (-ν - 1) (I * (γ + ω * z))] :=
  linearIndependent_pair_of_wronskian_ne_zero
    (hasDerivAt_parabolicCylinderD_affine ν γ ω 0).differentiableAt
    (hasDerivAt_parabolicCylinderD_companion_affine ν γ ω 0).differentiableAt
    (wronskian_parabolicCylinderD_affine_ne_zero ν γ hω)

/-- **`ℂ`-linear independence** on `ℝ → ℂ` of the affine-scaled Weber pair when `ω ≠ 0`. -/
theorem linearIndependent_parabolicCylinderD_affine_real (ν γ : ℂ) {ω : ℂ} (hω : ω ≠ 0) :
    LinearIndependent ℂ
      ![fun r : ℝ ↦ parabolicCylinderD ν (γ + ω * (r : ℂ)),
        fun r : ℝ ↦ parabolicCylinderD (-ν - 1) (I * (γ + ω * (r : ℂ)))] :=
  linearIndependent_real_pair_of_wronskian_ne_zero
    (fun z : ℂ ↦ parabolicCylinderD ν (γ + ω * z))
    (fun z : ℂ ↦ parabolicCylinderD (-ν - 1) (I * (γ + ω * z))) 0
    (hasDerivAt_parabolicCylinderD_affine ν γ ω ((0 : ℝ) : ℂ)).differentiableAt
    (hasDerivAt_parabolicCylinderD_companion_affine ν γ ω ((0 : ℝ) : ℂ)).differentiableAt
    (wronskian_parabolicCylinderD_affine_ne_zero ν γ hω)

/-- Principal-branch quartic identity
`(exp (I * π / 4) * 2 ^ (1 / 2) * C₃ ^ (1 / 4)) ^ 4 = -4 * C₃` for all `C₃ : ℂ`. -/
theorem omega_pow_four_principal (C₃ : ℂ) :
    (exp (I * Real.pi / 4) * (2 : ℂ) ^ (1 / 2 : ℂ) * C₃ ^ (1 / 4 : ℂ)) ^ 4 = -4 * C₃ := by
  have hexp : (exp (I * Real.pi / 4)) ^ 4 = -1 := by
    rw [← exp_natCast_mul,
      show ((4 : ℕ) : ℂ) * (I * Real.pi / 4) = Real.pi * I by norm_num; ring,
      Complex.exp_pi_mul_I]
  have h2 : ((2 : ℂ) ^ (1 / 2 : ℂ)) ^ 4 = 4 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← exp_natCast_mul,
      show ((4 : ℕ) : ℂ) * (log 2 * (1 / 2 : ℂ)) = ((2 : ℕ) : ℂ) * log 2 by norm_num; ring,
      exp_natCast_mul, Complex.exp_log two_ne_zero]
    norm_num
  have hC : (C₃ ^ (1 / 4 : ℂ)) ^ 4 = C₃ := by
    by_cases h0 : C₃ = 0
    · simp [h0]
    · rw [Complex.cpow_def_of_ne_zero h0, ← exp_natCast_mul,
        show ((4 : ℕ) : ℂ) * (log C₃ * (1 / 4 : ℂ)) = log C₃ by norm_num; ring,
        Complex.exp_log h0]
  rw [mul_pow, mul_pow, hexp, h2, hC]
  ring

/-- Nonvanishing of the principal-branch quartic root
`exp (I * π / 4) * 2 ^ (1 / 2) * C₃ ^ (1 / 4)` when `C₃ ≠ 0`. -/
theorem omega_principal_ne_zero {C₃ : ℂ} (hC₃ : C₃ ≠ 0) :
    exp (I * Real.pi / 4) * (2 : ℂ) ^ (1 / 2 : ℂ) * C₃ ^ (1 / 4 : ℂ) ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (exp_ne_zero _) (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
    (cpow_ne_zero_iff.mpr (Or.inl hC₃))

/-- Explicit principal-branch evaluation of the Weber index `ν` for `C₃ ≠ 0` and
`ω = exp (I * π / 4) * 2 ^ (1 / 2) * C₃ ^ (1 / 4)`:
`-1 / 2 + (C₁ - C₂ ^ 2 / (4 * C₃)) / ω ^ 2 =`
`(I * C₂ ^ 2 - 4 * I * C₁ * C₃ - 4 * C₃ ^ (3 / 2)) / (8 * C₃ ^ (3 / 2))`. -/
theorem nu_principal_eq (C₁ C₂ : ℂ) {C₃ : ℂ} (hC₃ : C₃ ≠ 0) :
    -1 / 2 + (C₁ - C₂ ^ 2 / (4 * C₃)) /
        (exp (I * Real.pi / 4) * (2 : ℂ) ^ (1 / 2 : ℂ) * C₃ ^ (1 / 4 : ℂ)) ^ 2 =
      (I * C₂ ^ 2 - 4 * I * C₁ * C₃ - 4 * C₃ ^ (3 / 2 : ℂ)) / (8 * C₃ ^ (3 / 2 : ℂ)) := by
  have hexp2 : (exp (I * Real.pi / 4)) ^ 2 = I := by
    rw [← exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (I * Real.pi / 4) = Real.pi / 2 * I by norm_num; ring,
      Complex.exp_pi_div_two_mul_I]
  have h22 : ((2 : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = 2 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (log 2 * (1 / 2 : ℂ)) = log 2 by norm_num; ring,
      Complex.exp_log two_ne_zero]
  have hC2 : (C₃ ^ (1 / 4 : ℂ)) ^ 2 = C₃ ^ (1 / 2 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hC₃, ← exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (log C₃ * (1 / 4 : ℂ)) = log C₃ * (1 / 2 : ℂ) by norm_num; ring,
      ← Complex.cpow_def_of_ne_zero hC₃]
  have hω2 : (exp (I * Real.pi / 4) * (2 : ℂ) ^ (1 / 2 : ℂ) * C₃ ^ (1 / 4 : ℂ)) ^ 2 =
      2 * I * C₃ ^ (1 / 2 : ℂ) := by
    rw [mul_pow, mul_pow, hexp2, h22, hC2]
    ring
  have hC32 : C₃ ^ (1 / 2 : ℂ) * C₃ = C₃ ^ (3 / 2 : ℂ) := by
    nth_rw 2 [← Complex.cpow_one C₃]
    rw [← Complex.cpow_add (1 / 2 : ℂ) 1 hC₃, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]
  have hhalf_ne : C₃ ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hC₃)
  rw [hω2, ← hC32]
  field_simp [hC₃, hhalf_ne]
  linear_combination -8 * (C₂ ^ 2 - 4 * C₁ * C₃) * I_mul_I

end Complex

end
