module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Imaginary-Axis Asymptotics and Contiguous Relations for Kummer's Function

This module develops the complex-parameter Euler Beta integral representation, contiguous shift
identities, and large-argument asymptotic expansion along the positive imaginary axis for Kummer's
confluent hypergeometric function `Complex.kummerM a b z` under standard Lean axioms:

1. **Complex-parameter Euler integral**: `kummerM_eq_euler_integral_of_re_pos` extends Euler's
   integral formula on `[0, 1]` to all complex parameters `a, b : ℂ` satisfying `0 < a.re` and
   `0 < (b - a).re` (via `TauCeti`'s `regularizedHGFun_singleton_eq_integral`).
2. **Contiguous parameter-shift relations**: `kummerM_sub_shift_upper`,
   `mul_kummerM_eq_add_shift`, and `kummerM_eq_shift_both`, together with explicit specializations
   `kummerM_one_one` and `kummerM_two_one`.
3. **Imaginary-axis asymptotic expansion**: truncated formal asymptotic sums
   `kummerAsymptoticSumPos` and `kummerAsymptoticSumNegUpper`, their low-order evaluations, and the
   general `N`-term remainder bound `isBigO_kummerM_mul_I_sub_asymptoticSum` for all `a, b : ℂ`
   with `∀ n : ℕ, b + n ≠ 0`, proved via rectangular Cauchy contour deformation on `{t | 0 < t.im}`
   and contiguous parameter lifting.
4. **Boundedness dichotomy for `b = 1` on `[0, ∞)`**: `isBounded_kummerM_one_mul_I_Ici`,
   `tendsto_norm_kummerM_one_mul_I_atTop`, `tendsto_norm_kummerM_one_mul_I_atTop_of_re_neg`, and
   `isBounded_kummerM_one_mul_I_Ici_iff`.

## References

* Martin Pijnenburg, Giulia Cusin, Cyril Pitrou, Jean-Philippe Uzan, *Rutherford scattering of
  quantum and classical fields*, arXiv:2211.14113 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat Real Topology

/-! ### Section 1: Complex-Parameter Euler Integral Representation -/

private lemma eval_ascPochhammer_succ_left' {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma b_add_nat_ne_zero_of_re_pos {b : ℂ} (hb : 0 < b.re) (n : ℕ) : b + n ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma hb_add_one {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) : b + 1 + n ≠ 0 := by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)

private lemma ae_uIoc_zero_one_mem_Ioo :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ 1} = 0 by simp)] with t ht1 ht
  exact ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩

private lemma one_add_rpow_le_two_pow_mul {v m : ℝ} {K : ℕ} (hv : 0 ≤ v) (hmK : m ≤ K) :
    (1 + v) ^ m ≤ (2 : ℝ) ^ K * (1 + v ^ K) := by
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hmK).trans ?_
  rw [Real.rpow_natCast]
  rcases le_or_gt v 1 with hv1 | hv1
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) K).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hv K]))
  · exact (pow_le_pow_left₀ (by positivity) (by linarith) K).trans
      ((mul_pow 2 v K).le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

/-- **Euler's integral representation** for `Complex.kummerM a b z` for complex parameters
`a, b : ℂ` satisfying `0 < a.re` and `0 < (b - a).re`. -/
theorem kummerM_eq_euler_integral_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hba : 0 < (b - a).re)
    (z : ℂ) :
    kummerM a b z = (Gamma b / (Gamma a * Gamma (b - a))) *
      ∫ t in (0 : ℝ)..1, exp (z * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) := by
  have hab : a.re < b.re := by linarith [show (b - a).re = b.re - a.re by simp]
  have hb_pos : 0 < b.re := ha.trans hab
  rw [kummerM_eq_Gamma_mul_regularizedHGFun a (b_add_nat_ne_zero_of_re_pos hb_pos) z,
    regularizedHGFun_singleton_eq_integral ha hab z,
    show (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) * exp (z * (t : ℂ))) =
        fun t : ℝ ↦ exp (z * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) from
      funext fun _ ↦ by ring]
  ring

/-! ### Section 2: Contiguous Shift Relations and Special Values -/

private lemma ascPochhammer_eval_ne_zero_of_forall {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval b ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkb⟩; exact hb k (by linear_combination hkb)

/-- Contiguous upper-parameter difference relation
`kummerM (a + 1) b z - kummerM a b z = (z / b) * kummerM (a + 1) (b + 1) z`. -/
theorem kummerM_sub_shift_upper (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    kummerM (a + 1) b z - kummerM a b z = (z / b) * kummerM (a + 1) (b + 1) z := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := hb_add_one hb
  have hdiff := (hasSum_kummerM (a + 1) hb z).sub (hasSum_kummerM a hb z)
  rw [← hasSum_nat_add_iff' 1] at hdiff
  simp only [Finset.range_one, Finset.sum_singleton, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero, sub_self, sub_zero] at hdiff
  refine hdiff.unique (((hasSum_kummerM (a + 1) hb1 z).mul_left (z / b)).congr_fun fun m ↦ ?_)
  have hbm := ascPochhammer_eval_ne_zero_of_forall hb1 m
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by norm_cast
  have hm_fact : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [ascPochhammer_succ_eval m (a + 1), eval_ascPochhammer_succ_left' m a,
    eval_ascPochhammer_succ_left' m b, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hb0, hbm, hm1, hm_fact]; ring

/-- Contiguous three-term linear relation
`b * kummerM a b z = (b - a) * kummerM a (b + 1) z + a * kummerM (a + 1) (b + 1) z`. -/
theorem mul_kummerM_eq_add_shift (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    b * kummerM a b z = (b - a) * kummerM a (b + 1) z + a * kummerM (a + 1) (b + 1) z := by
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := hb_add_one hb
  refine ((hasSum_kummerM a hb z).mul_left b).unique
    ((((hasSum_kummerM a hb1 z).mul_left (b - a)).add
      ((hasSum_kummerM (a + 1) hb1 z).mul_left a)).congr_fun fun n ↦ ?_)
  have hbn := ascPochhammer_eval_ne_zero_of_forall hb n
  have hbn1 := ascPochhammer_eval_ne_zero_of_forall hb1 n
  have hn_fact : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have ha_eq : a * (ascPochhammer ℂ n).eval (a + 1) = (ascPochhammer ℂ n).eval a * (a + n) := by
    rw [← eval_ascPochhammer_succ_left' n a, ascPochhammer_succ_eval]
  have hb_eq : b * (ascPochhammer ℂ n).eval (b + 1) = (ascPochhammer ℂ n).eval b * (b + n) := by
    rw [← eval_ascPochhammer_succ_left' n b, ascPochhammer_succ_eval]
  field_simp [hbn, hbn1, hn_fact]
  linear_combination -(ascPochhammer ℂ n).eval b * z ^ n * ha_eq +
    (ascPochhammer ℂ n).eval a * z ^ n * hb_eq

/-- Diagonal contiguous two-step shift relation preserving `b - a`:
`kummerM a b z = ((b - z) / b) * kummerM (a + 1) (b + 1) z +
  ((a + 1) * z / (b * (b + 1))) * kummerM (a + 2) (b + 2) z`. -/
theorem kummerM_eq_shift_both (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℂ) :
    kummerM a b z = ((b - z) / b) * kummerM (a + 1) (b + 1) z +
      ((a + 1) * z / (b * (b + 1))) * kummerM (a + 2) (b + 2) z := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hb1_ne : b + 1 ≠ 0 := by simpa using hb 1
  have h1 := kummerM_sub_shift_upper a hb z
  have h2 := mul_kummerM_eq_add_shift (a + 1) hb z
  have h3 := kummerM_sub_shift_upper (a + 1) (hb_add_one hb) z
  rw [show a + 1 + 1 = a + 2 by ring] at h2
  rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at h3
  field_simp [hb0, hb1_ne] at h1 h2 h3 ⊢
  linear_combination -(b + 1) * h1 + (b + 1) * h2 + (a + 1) * h3

/-- Explicit evaluation `Complex.kummerM 1 1 z = Complex.exp z`. -/
@[simp, grind =]
theorem kummerM_one_one (z : ℂ) : kummerM 1 1 z = exp z :=
  kummerM_self (b_add_nat_ne_zero_of_re_pos (by simp)) z

/-- Explicit evaluation `Complex.kummerM 2 1 z = (1 + z) * Complex.exp z`. -/
theorem kummerM_two_one (z : ℂ) : kummerM 2 1 z = (1 + z) * exp z := by
  have h := kummerM_sub_shift_upper 1 (b := 1) (b_add_nat_ne_zero_of_re_pos (by simp)) z
  rw [show (1 : ℂ) + 1 = 2 by norm_num, kummerM_one_one,
    kummerM_self (b := 2) (b_add_nat_ne_zero_of_re_pos (by norm_num)) z, div_one] at h
  linear_combination h

/-! ### Section 3: Imaginary-Axis Powers and Asymptotic Partial Sums -/

/-- Phase decomposition `(I * x) ^ w = x ^ w * exp (I * (π / 2) * w)` for real `0 < x`. -/
theorem I_mul_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (I * (x : ℂ)) ^ w = (x : ℂ) ^ w * exp (I * (π / 2) * w) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hx0), cpow_def_of_ne_zero hx0, ← exp_add]
  congr 1
  rw [Complex.log, show ‖I * (x : ℂ)‖ = x by simp [abs_of_pos hx],
    show arg (I * (x : ℂ)) = π / 2 by rw [arg_mul_ofReal I hx, arg_I], ← ofReal_log hx.le]
  push_cast; ring

/-- Pure-imaginary exponent identity
`(I * x) ^ (-I * γ) = exp (π * γ / 2) * exp (-I * γ * Real.log x)` for real `0 < x`. -/
theorem I_mul_ofReal_cpow_neg_I_mul {x : ℝ} (hx : 0 < x) (γ : ℂ) :
    (I * (x : ℂ)) ^ (-I * γ) = exp (π * γ / 2) * exp (-I * γ * Real.log x) := by
  rw [I_mul_ofReal_cpow hx (-I * γ), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le,
    show I * ((π : ℂ) / 2) * (-I * γ) = (π : ℂ) * γ / 2 by
      calc I * ((π : ℂ) / 2) * (-I * γ) = -(I * I) * ((π : ℂ) * γ / 2) := by ring
        _ = (π : ℂ) * γ / 2 := by rw [I_mul_I]; ring,
    mul_comm (exp _)]
  congr 2; ring

/-- Truncated exponential (`e^z z^{a - b}`) asymptotic partial sum for `Complex.kummerM a b z`. -/
noncomputable def kummerAsymptoticSumPos (a b : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  Gamma b * (Gamma a)⁻¹ * exp z * z ^ (a - b) *
    ∑ k ∈ Finset.range N,
      (ascPochhammer ℂ k).eval (b - a) * (ascPochhammer ℂ k).eval (1 - a) / ((k ! : ℂ) * z ^ k)

/-- Defining formula for `Complex.kummerAsymptoticSumPos`. -/
theorem kummerAsymptoticSumPos_def (a b : ℂ) (N : ℕ) (z : ℂ) :
    kummerAsymptoticSumPos a b N z =
      Gamma b * (Gamma a)⁻¹ * exp z * z ^ (a - b) *
        ∑ k ∈ Finset.range N,
          (ascPochhammer ℂ k).eval (b - a) * (ascPochhammer ℂ k).eval (1 - a) /
            ((k ! : ℂ) * z ^ k) := by rfl

/-- Truncated algebraic (`e^{i π a} z^{-a}`) upper-half-plane asymptotic partial sum for
`Complex.kummerM a b z`. -/
noncomputable def kummerAsymptoticSumNegUpper (a b : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  Gamma b * (Gamma (b - a))⁻¹ * exp (I * π * a) * z ^ (-a) *
    ∑ k ∈ Finset.range N,
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1) / ((k ! : ℂ) * (-z) ^ k)

/-- Defining formula for `Complex.kummerAsymptoticSumNegUpper`. -/
theorem kummerAsymptoticSumNegUpper_def (a b : ℂ) (N : ℕ) (z : ℂ) :
    kummerAsymptoticSumNegUpper a b N z =
      Gamma b * (Gamma (b - a))⁻¹ * exp (I * π * a) * z ^ (-a) *
        ∑ k ∈ Finset.range N,
          (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1) /
            ((k ! : ℂ) * (-z) ^ k) := by rfl

/-- Zero-term specialization `kummerAsymptoticSumPos a b 0 z = 0`. -/
@[simp, grind =]
theorem kummerAsymptoticSumPos_zero (a b z : ℂ) : kummerAsymptoticSumPos a b 0 z = 0 := by
  simp [kummerAsymptoticSumPos_def]

/-- Zero-term specialization `kummerAsymptoticSumNegUpper a b 0 z = 0`. -/
@[simp, grind =]
theorem kummerAsymptoticSumNegUpper_zero (a b z : ℂ) :
    kummerAsymptoticSumNegUpper a b 0 z = 0 := by simp [kummerAsymptoticSumNegUpper_def]

/-- Leading (`N = 1`) evaluation of `Complex.kummerAsymptoticSumPos`. -/
theorem kummerAsymptoticSumPos_one (a b z : ℂ) :
    kummerAsymptoticSumPos a b 1 z = Gamma b * (Gamma a)⁻¹ * exp z * z ^ (a - b) := by
  simp [kummerAsymptoticSumPos_def]

/-- Leading (`N = 1`) evaluation of `Complex.kummerAsymptoticSumNegUpper`. -/
theorem kummerAsymptoticSumNegUpper_one (a b z : ℂ) :
    kummerAsymptoticSumNegUpper a b 1 z =
      Gamma b * (Gamma (b - a))⁻¹ * exp (I * π * a) * z ^ (-a) := by
  simp [kummerAsymptoticSumNegUpper_def]

/-- Two-term (`N = 2`) evaluation of `Complex.kummerAsymptoticSumPos`. -/
theorem kummerAsymptoticSumPos_two (a b z : ℂ) :
    kummerAsymptoticSumPos a b 2 z =
      Gamma b * (Gamma a)⁻¹ * exp z * z ^ (a - b) * (1 + (b - a) * (1 - a) / z) := by
  rw [kummerAsymptoticSumPos_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Two-term (`N = 2`) evaluation of `Complex.kummerAsymptoticSumNegUpper`. -/
theorem kummerAsymptoticSumNegUpper_two (a b z : ℂ) :
    kummerAsymptoticSumNegUpper a b 2 z =
      Gamma b * (Gamma (b - a))⁻¹ * exp (I * π * a) * z ^ (-a) *
        (1 - a * (a - b + 1) / z) := by
  rw [kummerAsymptoticSumNegUpper_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [div_neg, sub_eq_add_neg]

/-! ### Section 4: Contour Deformation and General `N`-Term Asymptotic Expansion -/

private lemma norm_cpow_le_exp_mul_rpow {w : ℂ} (hw : w ≠ 0) (α : ℂ) :
    ‖w ^ α‖ ≤ Real.exp (π * |α.im|) * ‖w‖ ^ α.re := by
  rw [norm_cpow_of_ne_zero hw, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg w) _)
  exact (neg_le_abs _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (abs_arg_le_pi w) (abs_nonneg _)))

private noncomputable def binomialTaylorRem (c α : ℂ) (N : ℕ) (v : ℝ) : ℂ :=
  (1 - c * (v : ℂ)) ^ α -
    ∑ k ∈ Finset.range N, (ascPochhammer ℂ k).eval (-α) / (k ! : ℂ) * (c * (v : ℂ)) ^ k

private lemma hasDerivAt_binomialTaylorRem {c : ℂ} (hc_re : c.re = 0) (α : ℂ) (N : ℕ) (t : ℝ) :
    HasDerivAt (binomialTaylorRem c α (N + 1)) (-α * c * binomialTaylorRem c (α - 1) N t) t := by
  have hmain : HasDerivAt (fun v : ℝ ↦ (1 - c * (v : ℂ)) ^ α)
      (α * (1 - c * (t : ℂ)) ^ (α - 1) * (-c)) t :=
    ((((hasDerivAt_id (t : ℂ)).const_mul c).const_sub (1 : ℂ)).congr_deriv (by simp)
      |>.cpow_const (Or.inl (by simp [hc_re]))).comp_ofReal
  have hd : ∀ k ∈ Finset.range (N + 1), HasDerivAt
      (fun v : ℝ ↦ (ascPochhammer ℂ k).eval (-α) / (k ! : ℂ) * (c * (v : ℂ)) ^ k)
      ((ascPochhammer ℂ k).eval (-α) / (k ! : ℂ) * ((k : ℂ) * (c * (t : ℂ)) ^ (k - 1) * c)) t :=
    fun k _ ↦ (((((hasDerivAt_id (t : ℂ)).const_mul c).pow k).const_mul _).comp_ofReal).congr_deriv
      (by simp)
  have hpoly : HasDerivAt (fun v : ℝ ↦ ∑ k ∈ Finset.range (N + 1),
        (ascPochhammer ℂ k).eval (-α) / (k ! : ℂ) * (c * (v : ℂ)) ^ k)
      (-α * c * ∑ k ∈ Finset.range N,
        (ascPochhammer ℂ k).eval (-(α - 1)) / (k ! : ℂ) * (c * (t : ℂ)) ^ k) t := by
    refine (HasDerivAt.fun_sum hd).congr_deriv ?_
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, mul_zero, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by norm_cast
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [Nat.add_sub_cancel, eval_ascPochhammer_succ_left' k (-α), show -α + 1 = -(α - 1) by ring,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [hk1, hkf]
  exact (hmain.sub hpoly).congr_deriv (by unfold binomialTaylorRem; ring)

private lemma exists_norm_binomialTaylorRem_le {c : ℂ} (hc_re : c.re = 0) (hc_norm : ‖c‖ = 1)
    (α : ℂ) (N : ℕ) :
    ∃ C ≥ 0, ∀ v : ℝ, 0 ≤ v →
      ‖binomialTaylorRem c α N v‖ ≤ C * v ^ N * (1 + v) ^ max (0 : ℝ) (α.re - N) := by
  induction N generalizing α with
  | zero =>
    refine ⟨Real.exp (π * |α.im|), (Real.exp_pos _).le, fun v hv ↦ ?_⟩
    have hw_gt : 1 ≤ ‖(1 : ℂ) - c * (v : ℂ)‖ :=
      le_trans (by simp [hc_re]) (re_le_norm ((1 : ℂ) - c * (v : ℂ)))
    have hw_le : ‖(1 : ℂ) - c * (v : ℂ)‖ ≤ 1 + v :=
      (norm_sub_le _ _).trans (by simp [hc_norm, abs_of_nonneg hv])
    have hrpow : ‖(1 : ℂ) - c * (v : ℂ)‖ ^ α.re ≤ (1 + v) ^ max (0 : ℝ) α.re := by
      rcases le_or_gt α.re 0 with hle | hgt
      · rw [max_eq_left hle, Real.rpow_zero]; exact Real.rpow_le_one_of_one_le_of_nonpos hw_gt hle
      · rw [max_eq_right hgt.le]; exact Real.rpow_le_rpow (by positivity) hw_le hgt.le
    simpa [binomialTaylorRem] using
      (norm_cpow_le_exp_mul_rpow (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw_gt)) α).trans
        (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)
  | succ N ih =>
    obtain ⟨C, hC0, hC⟩ := ih (α - 1)
    refine ⟨‖α‖ * C, by positivity, fun v hv ↦ ?_⟩
    let m : ℝ := max 0 (α.re - (N + 1 : ℕ))
    have hm_eq : max (0 : ℝ) ((α - 1).re - N) = m := by
      dsimp only [m]; push_cast; congr 1; simp; ring
    have h0 : binomialTaylorRem c α (N + 1) 0 = 0 := by
      rw [binomialTaylorRem, Finset.sum_range_succ']; simp
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (0 : ℝ) v)
      (C := ‖α‖ * C * v ^ N * (1 + v) ^ m)
      (fun t _ ↦ (hasDerivAt_binomialTaylorRem hc_re α N t).differentiableAt)
      (fun t ht ↦ by
        rw [(hasDerivAt_binomialTaylorRem hc_re α N t).deriv, norm_mul, norm_mul, norm_neg,
          hc_norm, mul_one]
        have ht_bd := hC t ht.1; rw [hm_eq] at ht_bd
        refine (mul_le_mul_of_nonneg_left ht_bd (norm_nonneg _)).trans ?_
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 N) (by positivity))
          (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (le_max_left _ _))
          (Real.rpow_nonneg (by linarith [ht.1]) _) (by positivity))
      (convex_Icc 0 v) ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hv] at hmv
    exact hmv.trans_eq (by dsimp [m]; rw [pow_succ]; ring)

private lemma integrableOn_exp_neg_mul_cpow {q : ℂ} (hq : 0 < q.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ ↦ exp (-(x : ℂ) * v) * (v : ℂ) ^ (q - 1)) (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq hx).mono'
    (ContinuousOn.aestronglyMeasurable (fun v (hv : 0 < v) ↦
      ((by fun_prop : ContinuousAt (fun v : ℝ ↦ exp (-(x : ℂ) * v)) v).mul
        (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp [hv])))).continuousWithinAt) measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  rw [norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos hv]; simp [mul_comm]

private lemma integral_Ioi_exp_neg_mul_cpow {q : ℂ} (hq : 0 < q.re) {x : ℝ} (hx : 0 < x) :
    ∫ v in Set.Ioi (0 : ℝ), exp (-(x : ℂ) * v) * (v : ℂ) ^ (q - 1) =
      Gamma q * (x : ℂ) ^ (-q) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul, mul_comm],
    integral_cpow_mul_exp_neg_mul_Ioi hq hx, mul_comm]
  congr 1
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (one_div_ne_zero hx0), cpow_def_of_ne_zero hx0, one_div, ← ofReal_inv,
    ← ofReal_log (inv_nonneg.mpr hx.le), ← ofReal_log hx.le, Real.log_inv]
  push_cast; ring_nf

private lemma exists_norm_laplaceBinomial_sub_sum_le {c q : ℂ} (hc_re : c.re = 0)
    (hc_norm : ‖c‖ = 1) (hq : 0 < q.re) (α : ℂ) (N : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 0 < x →
      IntegrableOn (fun v : ℝ ↦ exp (-(x : ℂ) * v) * (v : ℂ) ^ (q - 1) * (1 - c * v) ^ α)
        (Set.Ioi 0) ∧
      (1 ≤ x →
        ‖(∫ v in Set.Ioi (0 : ℝ),
            exp (-(x : ℂ) * v) * (v : ℂ) ^ (q - 1) * (1 - c * v) ^ α) -
          Gamma q * (x : ℂ) ^ (-q) * ∑ k ∈ Finset.range N,
            (ascPochhammer ℂ k).eval q * (ascPochhammer ℂ k).eval (-α) /
              (k ! : ℂ) * (c / (x : ℂ)) ^ k‖ ≤ C * x ^ (-q.re - N)) := by
  obtain ⟨C₀, hC₀, hrem⟩ := exists_norm_binomialTaylorRem_le hc_re hc_norm α N
  let K : ℕ := Nat.ceil (max (0 : ℝ) (α.re - N))
  have hqN : 0 < q.re + N := by positivity
  have hqNK : 0 < q.re + N + K := by positivity
  refine ⟨C₀ * (2 : ℝ) ^ K * (Real.Gamma (q.re + N) + Real.Gamma (q.re + N + K)),
    by positivity, fun x hx ↦ ?_⟩
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  let f : ℝ → ℂ := fun v ↦ exp (-(x : ℂ) * v) * (v : ℂ) ^ (q - 1) * (1 - c * v) ^ α
  let P : ℕ → ℝ → ℂ := fun k v ↦
    ((ascPochhammer ℂ k).eval (-α) / (k ! : ℂ) * c ^ k) *
      (exp (-(x : ℂ) * v) * (v : ℂ) ^ (q + k - 1))
  let R : ℝ → ℂ := fun v ↦ exp (-(x : ℂ) * v) * (v : ℂ) ^ (q - 1) * binomialTaylorRem c α N v
  have hP_int : ∀ k, IntegrableOn (P k) (Set.Ioi 0) := fun k ↦
    (integrableOn_exp_neg_mul_cpow (by simp only [add_re, natCast_re]; positivity) hx).const_mul _
  have hdom_int := ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hqN hx).add
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hqNK hx)).const_mul (C₀ * (2 : ℝ) ^ K)
  have hR_bound : ∀ v ∈ Set.Ioi (0 : ℝ), ‖R v‖ ≤ C₀ * (2 : ℝ) ^ K *
      (v ^ (q.re + N - 1) * Real.exp (-(x * v)) +
        v ^ (q.re + N + K - 1) * Real.exp (-(x * v))) := fun v (hv : 0 < v) ↦ by
    have hvN : v ^ (q.re - 1) * v ^ N = v ^ (q.re + N - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hv]; congr 1; ring
    have hvNK : v ^ (q.re + N - 1) * v ^ K = v ^ (q.re + N + K - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hv]; congr 1; ring
    dsimp only [R]
    rw [norm_mul, norm_mul, norm_exp, norm_cpow_eq_rpow_re_of_pos hv,
      show (-(x : ℂ) * v).re = -(x * v) by simp, show (q - 1).re = q.re - 1 by simp]
    calc Real.exp (-(x * v)) * v ^ (q.re - 1) * ‖binomialTaylorRem c α N v‖
        ≤ Real.exp (-(x * v)) * v ^ (q.re - 1) *
            (C₀ * v ^ N * ((2 : ℝ) ^ K * (1 + v ^ K))) := by
          gcongr; exact (hrem v hv.le).trans
            (mul_le_mul_of_nonneg_left (one_add_rpow_le_two_pow_mul hv.le (Nat.le_ceil _))
              (by positivity))
      _ = C₀ * (2 : ℝ) ^ K *
            ((v ^ (q.re - 1) * v ^ N) * (1 + v ^ K) * Real.exp (-(x * v))) := by ring
      _ = _ := by rw [hvN, mul_add, mul_one, hvNK]; ring
  have hR_int : IntegrableOn R (Set.Ioi 0) :=
    hdom_int.mono' (ContinuousOn.aestronglyMeasurable (fun v (hv : 0 < v) ↦
      (((by fun_prop : ContinuousAt (fun v : ℝ ↦ exp (-(x : ℂ) * v)) v).mul
        (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simp [hv])))).mul
        ((ContinuousAt.cpow (by fun_prop : ContinuousAt (fun v : ℝ ↦ (1 : ℂ) - c * v) v)
          continuousAt_const (Or.inl (by simp [hc_re]))).sub (by fun_prop))).continuousWithinAt)
      measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using hR_bound v hv)
  have hf_eq : ∀ v ∈ Set.Ioi (0 : ℝ), f v = R v + ∑ k ∈ Finset.range N, P k v :=
      fun v (hv : 0 < v) ↦ by
    dsimp only [f, R, binomialTaylorRem, P]
    rw [mul_sub, sub_add_eq_add_sub, add_comm _ (∑ k ∈ Finset.range N, _), Finset.mul_sum]
    suffices ∑ k ∈ Finset.range N, exp (-(x : ℂ) * v) * (v : ℂ) ^ (q - 1) *
          ((ascPochhammer ℂ k).eval (-α) / (k ! : ℂ) * (c * v) ^ k) =
        ∑ k ∈ Finset.range N, (ascPochhammer ℂ k).eval (-α) / (k ! : ℂ) * c ^ k *
          (exp (-(x : ℂ) * v) * (v : ℂ) ^ (q + k - 1)) by rw [this]; ring
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvpow : (v : ℂ) ^ (q - 1) * (v : ℂ) ^ k = (v : ℂ) ^ (q + k - 1) := by
      rw [← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr hv.ne')]; congr 1; ring
    rw [mul_pow, ← hvpow]; ring
  have hP_sum : ∀ n : ℕ, IntegrableOn (fun v ↦ ∑ k ∈ Finset.range n, P k v) (Set.Ioi 0) ∧
      (∫ v in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range n, P k v) =
        ∑ k ∈ Finset.range n, ∫ v in Set.Ioi (0 : ℝ), P k v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ⟨ih.1.add (hP_int n), by rw [integral_add ih.1 (hP_int n), ih.2]⟩
  refine ⟨(hR_int.add (hP_sum N).1).congr_fun (fun v hv ↦ (hf_eq v hv).symm) measurableSet_Ioi,
    fun hx1 ↦ ?_⟩
  have hsum_eval : (∑ k ∈ Finset.range N, ∫ v in Set.Ioi (0 : ℝ), P k v) =
      Gamma q * (x : ℂ) ^ (-q) * ∑ k ∈ Finset.range N,
        (ascPochhammer ℂ k).eval q * (ascPochhammer ℂ k).eval (-α) / (k ! : ℂ) *
          (c / (x : ℂ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hGq := Gamma_ne_zero_of_re_pos hq
    have hGqk : Gamma (q + k) = (ascPochhammer ℂ k).eval q * Gamma q :=
      (div_eq_iff hGq).mp (Gamma_add_nat_div_Gamma_eq (n := k) q
        fun m hm ↦ b_add_nat_ne_zero_of_re_pos hq m (by linear_combination hm))
    have hxpow : (x : ℂ) ^ (-(q + k)) = (x : ℂ) ^ (-q) / (x : ℂ) ^ k := by
      rw [show -(q + (k : ℂ)) = -q - k by ring, cpow_sub _ _ hx0, cpow_natCast]
    dsimp only [P]
    rw [integral_const_mul, integral_Ioi_exp_neg_mul_cpow
      (by simp only [add_re, natCast_re]; positivity) hx, hGqk, hxpow, div_pow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hf_eq, integral_add hR_int (hP_sum N).1,
    (hP_sum N).2, hsum_eval, add_sub_cancel_right]
  have hI : ∀ {s : ℝ}, 0 < s → ∫ v in Set.Ioi (0 : ℝ), v ^ (s - 1) * Real.exp (-(x * v)) =
      Real.Gamma s * x ^ (-s) := fun hs ↦ by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hx, one_div, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le, mul_comm]
  calc ‖∫ v in Set.Ioi (0 : ℝ), R v‖
      ≤ ∫ v in Set.Ioi (0 : ℝ), ‖R v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in Set.Ioi (0 : ℝ), C₀ * (2 : ℝ) ^ K *
          (v ^ (q.re + N - 1) * Real.exp (-(x * v)) +
            v ^ (q.re + N + K - 1) * Real.exp (-(x * v))) :=
        setIntegral_mono_on hR_int.norm hdom_int measurableSet_Ioi hR_bound
    _ = C₀ * (2 : ℝ) ^ K * (Real.Gamma (q.re + N) * x ^ (-(q.re + N)) +
          Real.Gamma (q.re + N + K) * x ^ (-(q.re + N + K))) := by
        rw [integral_const_mul, integral_add
          (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hqN hx)
          (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hqNK hx), hI hqN, hI hqNK]
    _ ≤ C₀ * (2 : ℝ) ^ K * (Real.Gamma (q.re + N) * x ^ (-(q.re + N)) +
          Real.Gamma (q.re + N + K) * x ^ (-(q.re + N))) := by
        have := Real.Gamma_pos_of_pos hqNK
        have := Real.rpow_le_rpow_of_exponent_le hx1
          (by linarith [Nat.cast_nonneg (α := ℝ) K] : -(q.re + N + K) ≤ -(q.re + N))
        gcongr
    _ = _ := by rw [show -(q.re + (N : ℝ)) = -q.re - N by ring]; ring

private lemma neg_I_mul_ofReal_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (-I * (x : ℂ)) ^ w = (x : ℂ) ^ w * exp (-I * (π / 2) * w) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hx0), cpow_def_of_ne_zero hx0,
    ← exp_add]
  congr 1
  rw [Complex.log, show ‖-I * (x : ℂ)‖ = x by simp [abs_of_pos hx],
    show arg (-I * (x : ℂ)) = -(π / 2) by rw [arg_mul_ofReal (-I) hx, arg_neg_I],
    ← ofReal_log hx.le]
  push_cast; ring

private lemma tendsto_intervalIntegral_Ioi_seq {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ v in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), g v)
      atTop (𝓝 (∫ v in Set.Ioi (0 : ℝ), g v)) := by
  let s : ℕ → Set ℝ := fun n ↦ Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)
  have heq : ∀ n : ℕ, (∫ v in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), g v) =
      ∫ v in Set.Ioi (0 : ℝ), (s n).indicator g v := fun n ↦ by
    have hle : (((n : ℝ) + 2)⁻¹) ≤ (n : ℝ) + 2 :=
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsub : s n ⊆ Set.Ioi 0 := fun v hv ↦ lt_trans (inv_pos.mpr (by positivity)) hv.1
    rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
    symm
    rw [← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
      Set.inter_eq_right.mpr hsub]
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun v ↦ ‖g v‖)
    (fun n ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc) hg.norm
    (fun _ ↦ Eventually.of_forall fun v ↦ norm_indicator_le_norm_self g v) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (Nat.ceil (max v⁻¹ v))] with n hn
  have hn_gt : max v⁻¹ v < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
  exact (Set.indicator_of_mem (show v ∈ s n from
    ⟨(inv_lt_comm₀ (by positivity) hv).mpr (by linarith [le_max_left v⁻¹ v]),
      by linarith [le_max_right v⁻¹ v]⟩) g).symm

private lemma euler_integral_mul_I_eq_rays {a b : ℂ} (ha : 0 < a.re) (hba : 0 < (b - a).re)
    {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..1, exp (I * (x : ℂ) * t) * (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - a - 1) =
      exp (I * (π / 2) * a) *
        (∫ v in Set.Ioi (0 : ℝ),
          exp (-(x : ℂ) * v) * (v : ℂ) ^ (a - 1) * (1 - I * v) ^ (b - a - 1)) +
      exp (I * (x : ℂ)) * exp (-I * (π / 2) * (b - a)) *
        (∫ v in Set.Ioi (0 : ℝ),
          exp (-(x : ℂ) * v) * (v : ℂ) ^ (b - a - 1) * (1 - (-I) * v) ^ (a - 1)) := by
  let f : ℂ → ℂ := fun w ↦ exp (I * (x : ℂ) * w) * w ^ (a - 1) * (1 - w) ^ (b - a - 1)
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have hεR : ∀ n, ε n ≤ R n := fun n ↦
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hf_diff : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w := fun w hw ↦
    (((differentiableAt_id.const_mul (I * x)).cexp).mul
      (differentiableAt_id.cpow_const (Or.inr hw.ne'))).mul
      (((differentiableAt_const 1).sub differentiableAt_id).cpow_const (Or.inr (by simp; linarith)))
  have hrect : ∀ n : ℕ, (∫ u in (0 : ℝ)..1, f (u + ε n * I)) =
      (∫ u in (0 : ℝ)..1, f (u + R n * I)) +
        I * (∫ v in ε n..R n, f (v * I)) - I * (∫ v in ε n..R n, f (1 + v * I)) := fun n ↦ by
    have hcauchy := integral_boundary_rect_eq_zero_of_differentiableOn f (ε n * I) (1 + R n * I)
      fun w hw ↦ by
        simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, add_im,
          one_im, zero_add, Set.uIcc_of_le (hεR n)] at hw
        exact (hf_diff w
          (lt_of_lt_of_le (inv_pos.mpr (by positivity)) hw.2.1)).differentiableWithinAt
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, mul_im,
      add_zero, add_re, one_re, add_im, one_im, zero_add, ofReal_zero, ofReal_one, smul_eq_mul]
      at hcauchy
    linear_combination hcauchy
  have hexp_im : ∀ (u y : ℝ), ‖exp (I * (x : ℂ) * ((u : ℂ) + y * I))‖ = Real.exp (-(x * y)) := by
    intro u y
    rw [norm_exp]; congr 1
    have h : I * (x : ℂ) * ((u : ℂ) + y * I) = -(x * y : ℝ) + I * (x * u : ℝ) := by
      push_cast; calc I * (x : ℂ) * (u + y * I) = (I * I) * (x * y) + I * (x * u) := by ring
        _ = _ := by rw [I_mul_I]; ring
    rw [h]; simp
  let g0 : ℝ → ℂ := fun v ↦ exp (-(x : ℂ) * v) * (v : ℂ) ^ (a - 1) * (1 - I * v) ^ (b - a - 1)
  let g1 : ℝ → ℂ := fun v ↦ exp (-(x : ℂ) * v) * (v : ℂ) ^ (b - a - 1) * (1 - (-I) * v) ^ (a - 1)
  have htop : Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..1, f (u + R n * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M : ℝ := max 0 (a.re - 1) + max 0 ((b - a).re - 1)
    let P : ℕ := Nat.ceil M
    let K_c : ℝ := Real.exp (π * |(a - 1).im|) * Real.exp (π * |(b - a - 1).im|) * (2 : ℝ) ^ P
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      have hR_top : Tendsto (fun n : ℕ ↦ x * R n) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hx
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp hR_top).const_mul
        (K_c * x⁻¹ ^ P))
    have hRn1 : 1 ≤ R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hRpos : 0 < R n := lt_of_lt_of_le zero_lt_one hRn1
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖f (u + R n * I)‖ ≤ K_c * x⁻¹ ^ P * ((x * R n) ^ P * Real.exp (-(x * R n))) :=
        fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hbd : ∀ {w : ℂ} (α : ℂ), 1 ≤ ‖w‖ → ‖w‖ ≤ 2 * R n →
          ‖w ^ α‖ ≤ Real.exp (π * |α.im|) * (2 * R n) ^ max (0 : ℝ) α.re := fun α h1 h2 ↦
        (norm_cpow_le_exp_mul_rpow (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1)) α).trans
          (mul_le_mul_of_nonneg_left (by
            rcases le_or_gt α.re 0 with hp | hp
            · rw [max_eq_left hp, Real.rpow_zero]; exact Real.rpow_le_one_of_one_le_of_nonpos h1 hp
            · rw [max_eq_right hp.le]; exact Real.rpow_le_rpow (by positivity) h2 hp.le)
            (Real.exp_pos _).le)
      have hw1_ge : 1 ≤ ‖(u : ℂ) + R n * I‖ :=
        hRn1.trans (by simpa [abs_of_pos hRpos] using abs_im_le_norm ((u : ℂ) + R n * I))
      have hw1_le : ‖(u : ℂ) + R n * I‖ ≤ 2 * R n :=
        (norm_add_le _ _).trans (by simp [abs_of_pos hu.1, abs_of_pos hRpos]; linarith [hu.2])
      have hw2_ge : 1 ≤ ‖(1 : ℂ) - ((u : ℂ) + R n * I)‖ :=
        hRn1.trans (by
          have him : ((1 : ℂ) - ((u : ℂ) + R n * I)).im = -R n := by simp
          simpa [him, abs_neg, abs_of_pos hRpos] using
            abs_im_le_norm ((1 : ℂ) - ((u : ℂ) + R n * I)))
      have hw2_le : ‖(1 : ℂ) - ((u : ℂ) + R n * I)‖ ≤ 2 * R n := by
        rw [show (1 : ℂ) - ((u : ℂ) + R n * I) = ((1 - u : ℝ) : ℂ) - R n * I by push_cast; ring]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
        simp [abs_of_pos hRpos]; linarith [hu.1]
      have hMP : (2 * R n) ^ M ≤ (2 : ℝ) ^ P * R n ^ P := by
        rw [← mul_pow, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil M)
      have hx_cancel : x⁻¹ ^ P * (x * R n) ^ P = R n ^ P := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hx.ne', one_pow, one_mul]
      have hb1 := hbd (a - 1) hw1_ge hw1_le; have hb2 := hbd (b - a - 1) hw2_ge hw2_le
      rw [sub_re, one_re] at hb1 hb2
      dsimp only [f]; rw [norm_mul, norm_mul, hexp_im, mul_assoc]
      calc Real.exp (-(x * R n)) * (‖((u : ℂ) + R n * I) ^ (a - 1)‖ *
              ‖(1 - ((u : ℂ) + R n * I)) ^ (b - a - 1)‖)
          ≤ Real.exp (-(x * R n)) * (Real.exp (π * |(a - 1).im|) *
              Real.exp (π * |(b - a - 1).im|) * ((2 : ℝ) ^ P * R n ^ P)) := by
            refine mul_le_mul_of_nonneg_left ((mul_le_mul hb1 hb2 (norm_nonneg _)
              (by positivity)).trans ?_) (Real.exp_pos _).le
            calc _ = Real.exp (π * |(a - 1).im|) * Real.exp (π * |(b - a - 1).im|) *
                      ((2 * R n) ^ max 0 (a.re - 1) * (2 * R n) ^ max 0 ((b - a).re - 1)) := by ring
              _ = Real.exp (π * |(a - 1).im|) * Real.exp (π * |(b - a - 1).im|) *
                    (2 * R n) ^ M := by rw [← Real.rpow_add (by positivity)]
              _ ≤ _ := mul_le_mul_of_nonneg_left hMP (by positivity)
        _ = _ := by dsimp only [K_c]; linear_combination -K_c * Real.exp (-(x * R n)) * hx_cancel
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hbot : Tendsto (fun n : ℕ ↦ ∫ u in (0 : ℝ)..1, f (u + ε n * I)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, f u)) := by
    let C_b : ℝ := Real.exp (π * |(a - 1).im|) * Real.exp (π * |(b - a - 1).im|)
    let B_b : ℝ → ℝ := fun u ↦ C_b * ((u ^ (a.re - 1) + (2 : ℝ) ^ (a.re - 1)) *
      ((1 - u) ^ ((b - a).re - 1) + (2 : ℝ) ^ ((b - a).re - 1)))
    have hB_int : IntervalIntegrable B_b volume 0 1 := by
      have hi1 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hba (u := 0) (v := 1)
      have hi2 := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha zero_lt_one (u := 0)
        (v := 1)).mul_const ((2 : ℝ) ^ ((b - a).re - 1))
      have hi3 := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow zero_lt_one hba (u := 0)
        (v := 1)).const_mul ((2 : ℝ) ^ (a.re - 1))
      have hi4 : IntervalIntegrable
          (fun _ : ℝ ↦ (2 : ℝ) ^ (a.re - 1) * (2 : ℝ) ^ ((b - a).re - 1)) volume 0 1 :=
        intervalIntegrable_const
      refine (((hi1.add hi2).add (hi3.add hi4)).const_mul C_b).congr fun u _ ↦ ?_
      dsimp only [B_b]; simp only [sub_self, Real.rpow_zero, one_mul, mul_one]; ring
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence B_b
      (Eventually.of_forall fun n ↦ ContinuousOn.aestronglyMeasurable (fun u _ ↦
        (ContinuousAt.comp (g := f) (f := fun u : ℝ ↦ (u : ℂ) + ε n * I)
          (hf_diff _ (by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add, ε]; exact inv_pos.mpr (by positivity))).continuousAt
          (by fun_prop)).continuousWithinAt) measurableSet_uIoc)
      (Eventually.of_forall fun n ↦ ?_) hB_int ?_
    · filter_upwards [ae_uIoc_zero_one_mem_Ioo] with u hu hmem
      obtain ⟨hu0, hu1⟩ := hu hmem
      have hε0 : 0 < ε n := inv_pos.mpr (by positivity)
      have hε1 : ε n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hbd : ∀ {w : ℂ} {s : ℝ} (α : ℂ), 0 < s → s ≤ ‖w‖ → ‖w‖ ≤ 2 →
          ‖w ^ α‖ ≤ Real.exp (π * |α.im|) * (s ^ α.re + (2 : ℝ) ^ α.re) := fun {w s} α hs hlo hhi ↦
        (norm_cpow_le_exp_mul_rpow (norm_pos_iff.mp (lt_of_lt_of_le hs hlo)) α).trans
          (mul_le_mul_of_nonneg_left (by
            rcases le_or_gt α.re 0 with hp | hp
            · exact (Real.rpow_le_rpow_of_nonpos hs hlo hp).trans
                (le_add_of_nonneg_right (by positivity))
            · exact (Real.rpow_le_rpow (hs.le.trans hlo) hhi hp.le).trans
                (le_add_of_nonneg_left (by positivity))) (Real.exp_pos _).le)
      have hb1 := hbd (a - 1) hu0
        (by simpa [abs_of_pos hu0] using abs_re_le_norm ((u : ℂ) + ε n * I))
        ((norm_add_le _ _).trans (by simp [abs_of_pos hu0, abs_of_pos hε0]; linarith))
      have hb2 := hbd (b - a - 1) (sub_pos.mpr hu1)
        (by have hre : ((1 : ℂ) - ((u : ℂ) + ε n * I)).re = 1 - u := by simp
            simpa [hre, abs_of_pos (sub_pos.mpr hu1)] using
              abs_re_le_norm ((1 : ℂ) - ((u : ℂ) + ε n * I)))
        (by rw [show (1 : ℂ) - ((u : ℂ) + ε n * I) = ((1 - u : ℝ) : ℂ) - ε n * I by push_cast; ring]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu1.le)]
            simp [abs_of_pos hε0]; linarith)
      rw [sub_re, one_re] at hb1 hb2
      dsimp only [f, B_b, C_b]; rw [norm_mul, norm_mul, hexp_im]
      exact (mul_le_mul (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith)) hb1 (norm_nonneg _)
        zero_le_one) hb2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · filter_upwards [ae_uIoc_zero_one_mem_Ioo] with u hu hmem
      obtain ⟨hu0, hu1⟩ := hu hmem
      have hcont : ContinuousAt f (u : ℂ) :=
        ((by fun_prop : ContinuousAt (fun w : ℂ ↦ exp (I * x * w)) u).mul
          (ContinuousAt.cpow continuousAt_id continuousAt_const (Or.inl (by simp [hu0])))).mul
          (ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by simp [sub_pos.mpr hu1])))
      exact hcont.tendsto.comp (by
        have h0 : Tendsto ε atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add ((continuous_ofReal.tendsto 0 |>.comp h0).mul
          tendsto_const_nhds))
  have hg0_int : IntegrableOn g0 (Set.Ioi 0) :=
    (exists_norm_laplaceBinomial_sub_sum_le I_re norm_I ha (b - a - 1) 0).choose_spec.2 x hx |>.1
  have hg1_int : IntegrableOn g1 (Set.Ioi 0) :=
    (exists_norm_laplaceBinomial_sub_sum_le (c := -I) (by simp) (by simp) hba (a - 1) 0
      |>.choose_spec.2 x hx).1
  have hray0 : Tendsto (fun n : ℕ ↦ I * ∫ v in ε n..R n, f (v * I)) atTop
      (𝓝 (exp (I * (π / 2) * a) * ∫ v in Set.Ioi (0 : ℝ), g0 v)) := by
    refine ((tendsto_intervalIntegral_Ioi_seq hg0_int).const_mul _).congr fun n ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (hεR n)]
    refine Eventually.of_forall fun v hv ↦ Eq.symm ?_
    have hv0 : 0 < v := lt_trans (inv_pos.mpr (by positivity)) hv.1
    have hexp_a : I * (x : ℂ) * ((v : ℂ) * I) = -(x : ℂ) * v := by
      calc I * (x : ℂ) * ((v : ℂ) * I) = (I * I) * ((x : ℂ) * v) := by ring
        _ = _ := by rw [I_mul_I]; ring
    have hI_e : I * exp (I * (π / 2) * (a - 1)) = exp (I * (π / 2) * a) := by
      nth_rw 1 [← exp_pi_div_two_mul_I]; rw [← exp_add]; congr 1; ring
    dsimp only [f, g0]; rw [hexp_a, mul_comm (v : ℂ) I, I_mul_ofReal_cpow hv0 (a - 1)]
    linear_combination exp (-(x : ℂ) * v) * (v : ℂ) ^ (a - 1) * (1 - I * v) ^ (b - a - 1) * hI_e
  have hray1 : Tendsto (fun n : ℕ ↦ -(I * ∫ v in ε n..R n, f (1 + v * I))) atTop
      (𝓝 (exp (I * (x : ℂ)) * exp (-I * (π / 2) * (b - a)) * ∫ v in Set.Ioi (0 : ℝ), g1 v)) := by
    refine ((tendsto_intervalIntegral_Ioi_seq hg1_int).const_mul _).congr fun n ↦ ?_
    rw [← neg_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (hεR n)]
    refine Eventually.of_forall fun v hv ↦ Eq.symm ?_
    have hv0 : 0 < v := lt_trans (inv_pos.mpr (by positivity)) hv.1
    have hexp_a : exp (I * (x : ℂ) * (1 + (v : ℂ) * I)) =
        exp (I * (x : ℂ)) * exp (-(x : ℂ) * v) := by
      rw [← exp_add]; congr 1
      calc I * (x : ℂ) * (1 + (v : ℂ) * I) = I * x + (I * I) * (x * v) := by ring
        _ = _ := by rw [I_mul_I]; ring
    have hnI_e : -I * exp (-I * (π / 2) * (b - a - 1)) = exp (-I * (π / 2) * (b - a)) := by
      have hnI : -I = exp (-(π / 2 * I)) := by rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
      nth_rw 1 [hnI]; rw [← exp_add]; congr 1; ring
    dsimp only [f, g1]
    rw [hexp_a, show (1 : ℂ) - (1 + (v : ℂ) * I) = -I * v by ring,
      neg_I_mul_ofReal_cpow hv0 (b - a - 1), show (1 : ℂ) + (v : ℂ) * I = 1 - (-I) * v by ring]
    linear_combination (exp (I * (x : ℂ)) * exp (-(x : ℂ) * v) *
      (v : ℂ) ^ (b - a - 1) * (1 - (-I) * v) ^ (a - 1)) * hnI_e
  have hrhs_lim : Tendsto (fun n : ℕ ↦ (∫ u in (0 : ℝ)..1, f (u + R n * I)) +
        I * (∫ v in ε n..R n, f (v * I)) - I * (∫ v in ε n..R n, f (1 + v * I))) atTop
      (𝓝 (exp (I * (π / 2) * a) * (∫ v in Set.Ioi (0 : ℝ), g0 v) +
        exp (I * (x : ℂ)) * exp (-I * (π / 2) * (b - a)) * (∫ v in Set.Ioi (0 : ℝ), g1 v))) := by
    simpa [sub_eq_add_neg, zero_add] using (htop.add hray0).add hray1
  exact tendsto_nhds_unique hbot (hrhs_lim.congr fun n ↦ (hrect n).symm)

private lemma isBigO_kummerM_mul_I_sub_asymptoticSum_of_re_pos {a b : ℂ} (ha : 0 < a.re)
    (hba : 0 < (b - a).re) (N : ℕ) :
    (fun x : ℝ ↦ kummerM a b (I * (x : ℂ)) - (kummerAsymptoticSumPos a b N (I * (x : ℂ)) +
        kummerAsymptoticSumNegUpper a b N (I * (x : ℂ))))
      =O[atTop] fun x : ℝ ↦ x ^ (max (a.re - b.re) (-a.re) - (N : ℝ)) := by
  obtain ⟨C0, _, hL0⟩ := exists_norm_laplaceBinomial_sub_sum_le I_re norm_I ha (b - a - 1) N
  obtain ⟨C1, _, hL1⟩ := exists_norm_laplaceBinomial_sub_sum_le (c := -I)
    (by simp) (by simp) hba (a - 1) N
  let pref : ℂ := Gamma b / (Gamma a * Gamma (b - a))
  refine Asymptotics.IsBigO.of_bound
    (‖pref‖ * (‖exp (I * (π / 2) * a)‖ * C0 + ‖exp (-I * (π / 2) * (b - a))‖ * C1)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hGa := Gamma_ne_zero_of_re_pos ha
  have hGba := Gamma_ne_zero_of_re_pos hba
  let J0 : ℂ := ∫ v in Set.Ioi (0 : ℝ),
    exp (-(x : ℂ) * v) * (v : ℂ) ^ (a - 1) * (1 - I * v) ^ (b - a - 1)
  let J1 : ℂ := ∫ v in Set.Ioi (0 : ℝ),
    exp (-(x : ℂ) * v) * (v : ℂ) ^ (b - a - 1) * (1 - (-I) * v) ^ (a - 1)
  let S0 : ℂ := Gamma a * (x : ℂ) ^ (-a) * ∑ k ∈ Finset.range N,
    (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (-(b - a - 1)) / (k ! : ℂ) * (I / x) ^ k
  let S1 : ℂ := Gamma (b - a) * (x : ℂ) ^ (-(b - a)) * ∑ k ∈ Finset.range N,
    (ascPochhammer ℂ k).eval (b - a) * (ascPochhammer ℂ k).eval (-(a - 1)) /
      (k ! : ℂ) * (-I / x) ^ k
  have hS_neg : pref * (exp (I * (π / 2) * a) * S0) =
      kummerAsymptoticSumNegUpper a b N (I * (x : ℂ)) := by
    have hph : exp (I * π * a) * (I * (x : ℂ)) ^ (-a) = exp (I * (π / 2) * a) * (x : ℂ) ^ (-a) := by
      rw [I_mul_ofReal_cpow hx (-a), ← mul_assoc, mul_comm (exp (I * π * a)) ((x : ℂ) ^ (-a)),
        mul_assoc, ← exp_add, mul_comm]; congr 2; ring
    rw [kummerAsymptoticSumNegUpper_def, mul_assoc (Gamma b * (Gamma (b - a))⁻¹),
      mul_assoc (Gamma b), hph]
    dsimp only [pref, S0]
    rw [Finset.sum_congr rfl fun k _ ↦ show (ascPochhammer ℂ k).eval a *
          (ascPochhammer ℂ k).eval (-(b - a - 1)) / (k ! : ℂ) * (I / (x : ℂ)) ^ k =
        (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1) /
          ((k ! : ℂ) * (-(I * (x : ℂ))) ^ k) by
      have hpow : (I / (x : ℂ)) ^ k = ((-(I * (x : ℂ))) ^ k)⁻¹ := by
        rw [← inv_pow]; congr 1
        exact (inv_eq_of_mul_eq_one_right (by
          calc -(I * (x : ℂ)) * (I / x) = -(I * I) * (x / x) := by ring
            _ = 1 := by rw [I_mul_I, div_self hx0]; ring)).symm
      rw [show -(b - a - 1) = a - b + 1 by ring, hpow]; ring]
    field_simp [hGa, hGba]
  have hS_pos : pref * (exp (I * (x : ℂ)) * exp (-I * (π / 2) * (b - a)) * S1) =
      kummerAsymptoticSumPos a b N (I * (x : ℂ)) := by
    have hph : (I * (x : ℂ)) ^ (a - b) = exp (-I * (π / 2) * (b - a)) * (x : ℂ) ^ (-(b - a)) := by
      rw [I_mul_ofReal_cpow hx (a - b), show -(b - a) = a - b by ring, mul_comm]; congr 2; ring
    rw [kummerAsymptoticSumPos_def, hph]; dsimp only [pref, S1]
    rw [Finset.sum_congr rfl fun k _ ↦ show (ascPochhammer ℂ k).eval (b - a) *
          (ascPochhammer ℂ k).eval (-(a - 1)) / (k ! : ℂ) * (-I / (x : ℂ)) ^ k =
        (ascPochhammer ℂ k).eval (b - a) * (ascPochhammer ℂ k).eval (1 - a) /
          ((k ! : ℂ) * (I * (x : ℂ)) ^ k) by
      have hpow : (-I / (x : ℂ)) ^ k = ((I * (x : ℂ)) ^ k)⁻¹ := by
        rw [← inv_pow]; congr 1
        exact (inv_eq_of_mul_eq_one_right (by
          calc I * (x : ℂ) * (-I / x) = -(I * I) * (x / x) := by ring
            _ = 1 := by rw [I_mul_I, div_self hx0]; ring)).symm
      rw [show -(a - 1) = 1 - a by ring, hpow]; ring]
    field_simp [hGa, hGba]
  have hdecomp : kummerM a b (I * (x : ℂ)) - (kummerAsymptoticSumPos a b N (I * (x : ℂ)) +
      kummerAsymptoticSumNegUpper a b N (I * (x : ℂ))) =
      pref * (exp (I * (π / 2) * a) * (J0 - S0) +
        exp (I * (x : ℂ)) * exp (-I * (π / 2) * (b - a)) * (J1 - S1)) := by
    rw [kummerM_eq_euler_integral_of_re_pos ha hba (I * (x : ℂ)),
      euler_integral_mul_I_eq_rays ha hba hx, ← hS_pos, ← hS_neg]
    dsimp only [pref, J0, J1]; ring
  rw [hdecomp, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
  have hexp1 : ‖exp (I * (x : ℂ))‖ = 1 := by rw [norm_exp]; simp
  have hb0 := (hL0 x hx).2 hx1
  have hb1 := (hL1 x hx).2 hx1
  have hr0 : x ^ (-a.re - N) ≤ x ^ (max (a.re - b.re) (-a.re) - N) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [le_max_right (a.re - b.re) (-a.re)])
  have hr1 : x ^ (-(b - a).re - N) ≤ x ^ (max (a.re - b.re) (-a.re) - N) := by
    rw [show -(b - a).re = a.re - b.re by simp]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [le_max_left (a.re - b.re) (-a.re)])
  have hmain_le : ‖exp (I * (π / 2) * a) * (J0 - S0) +
      exp (I * (x : ℂ)) * exp (-I * (π / 2) * (b - a)) * (J1 - S1)‖ ≤
      (‖exp (I * (π / 2) * a)‖ * C0 + ‖exp (-I * (π / 2) * (b - a))‖ * C1) *
        x ^ (max (a.re - b.re) (-a.re) - N) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hexp1, one_mul]
    calc ‖exp (I * (π / 2) * a)‖ * ‖J0 - S0‖ + ‖exp (-I * (π / 2) * (b - a))‖ * ‖J1 - S1‖
        ≤ ‖exp (I * (π / 2) * a)‖ * (C0 * x ^ (max (a.re - b.re) (-a.re) - N)) +
          ‖exp (-I * (π / 2) * (b - a))‖ * (C1 * x ^ (max (a.re - b.re) (-a.re) - N)) := by
          gcongr
          · exact hb0.trans (by gcongr)
          · exact hb1.trans (by gcongr)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hmain_le (norm_nonneg pref)).trans_eq (by ring)

/-! ### Contiguous Shift Lifting and General `N`-Term Asymptotic Theorem -/

private noncomputable def asympTermPos (a b : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  Gamma b * (Gamma a)⁻¹ * exp z * z ^ (a - b) *
    ((ascPochhammer ℂ k).eval (b - a) * (ascPochhammer ℂ k).eval (1 - a) / ((k ! : ℂ) * z ^ k))

private noncomputable def asympTermNeg (a b : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  Gamma b * (Gamma (b - a))⁻¹ * exp (I * π * a) * z ^ (-a) *
    ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1) / ((k ! : ℂ) * (-z) ^ k))

private lemma kummerAsymptoticSumPos_succ (a b : ℂ) (N : ℕ) (z : ℂ) :
    kummerAsymptoticSumPos a b (N + 1) z = kummerAsymptoticSumPos a b N z + asympTermPos a b N z :=
  by rw [kummerAsymptoticSumPos_def, kummerAsymptoticSumPos_def, Finset.sum_range_succ, mul_add]
     rfl

private lemma kummerAsymptoticSumNegUpper_succ (a b : ℂ) (N : ℕ) (z : ℂ) :
    kummerAsymptoticSumNegUpper a b (N + 1) z =
      kummerAsymptoticSumNegUpper a b N z + asympTermNeg a b N z := by
  rw [kummerAsymptoticSumNegUpper_def, kummerAsymptoticSumNegUpper_def, Finset.sum_range_succ,
    mul_add]; rfl

private lemma rpow_isBigO_rpow_atTop {p q : ℝ} (hpq : p ≤ q) :
    (fun x : ℝ ↦ x ^ p) =O[atTop] fun x : ℝ ↦ x ^ q := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_rpow_of_exponent_le hx1 hpq

private lemma isBigO_asympTermPos (a b : ℂ) (k : ℕ) {q : ℝ} (hq : a.re - b.re - k ≤ q) :
    (fun x : ℝ ↦ asympTermPos a b k (I * (x : ℂ))) =O[atTop] fun x : ℝ ↦ x ^ q := by
  refine (Asymptotics.IsBigO.of_bound (‖Gamma b * (Gamma a)⁻¹‖ * ‖exp (I * (π / 2) * (a - b))‖ *
    (‖(ascPochhammer ℂ k).eval (b - a) * (ascPochhammer ℂ k).eval (1 - a)‖ / (k ! : ℝ))) ?_).trans
    (rpow_isBigO_rpow_atTop hq)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hxsplit : x ^ (a.re - b.re) = x ^ (a.re - b.re - k) * x ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; ring
  dsimp only [asympTermPos]
  rw [I_mul_ofReal_cpow hx (a - b), norm_mul, norm_mul, norm_div, norm_mul ((x : ℂ) ^ (a - b)),
    norm_cpow_eq_rpow_re_of_pos hx, sub_re, norm_mul (Gamma b * (Gamma a)⁻¹),
    norm_exp (I * (x : ℂ)), show (I * (x : ℂ)).re = 0 by simp, Real.exp_zero, mul_one,
    norm_mul (k ! : ℂ), Complex.norm_natCast, norm_pow, norm_mul I, norm_I, one_mul, norm_real,
    Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), hxsplit]
  exact le_of_eq (by field_simp [hx.ne', hkf])

private lemma isBigO_asympTermNeg (a b : ℂ) (k : ℕ) {q : ℝ} (hq : -a.re - k ≤ q) :
    (fun x : ℝ ↦ asympTermNeg a b k (I * (x : ℂ))) =O[atTop] fun x : ℝ ↦ x ^ q := by
  refine (Asymptotics.IsBigO.of_bound
    (‖Gamma b * (Gamma (b - a))⁻¹ * exp (I * π * a)‖ * ‖exp (I * (π / 2) * (-a))‖ *
      (‖(ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (a - b + 1)‖ / (k ! : ℝ))) ?_).trans
    (rpow_isBigO_rpow_atTop hq)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hxsplit : x ^ (-a.re) = x ^ (-a.re - k) * x ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; congr 1; ring
  dsimp only [asympTermNeg]
  rw [I_mul_ofReal_cpow hx (-a), norm_mul, norm_mul, norm_div, norm_mul ((x : ℂ) ^ (-a)),
    norm_cpow_eq_rpow_re_of_pos hx, neg_re, norm_mul (k ! : ℂ), Complex.norm_natCast,
    norm_pow, norm_neg, norm_mul I, norm_I, one_mul, norm_real, Real.norm_of_nonneg hx.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), hxsplit]
  exact le_of_eq (by field_simp [hx.ne', hkf])

private lemma isBigO_linear_mul_rpow (c d : ℂ) {p q : ℝ} (hpq : 1 + p ≤ q)
    {g : ℝ → ℂ} (hg : g =O[atTop] fun x : ℝ ↦ x ^ p) :
    (fun x : ℝ ↦ (c + d * (I * (x : ℂ))) * g x) =O[atTop] fun x : ℝ ↦ x ^ q := by
  have hlin : (fun x : ℝ ↦ c + d * (I * (x : ℂ))) =O[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (‖c‖ + ‖d‖) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    rw [Real.rpow_one, Real.norm_of_nonneg hx0]
    exact (norm_add_le _ _).trans (by simp [abs_of_nonneg hx0]; nlinarith [norm_nonneg c])
  refine ((hlin.mul hg).trans (Asymptotics.IsBigO.of_bound 1 ?_)).trans (rpow_isBigO_rpow_atTop hpq)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [one_mul, ← Real.rpow_add hx]

private lemma kummerAsymptoticSumPos_shift_r1 (a : ℂ) {b z : ℂ} (hb0 : b ≠ 0) (hz : z ≠ 0)
    (N : ℕ) :
    kummerAsymptoticSumPos a b N z + (z / b) * kummerAsymptoticSumPos (a + 1) (b + 1) (N + 1) z =
      kummerAsymptoticSumPos (a + 1) b (N + 1) z := by
  have hz_pow : z ^ (a + 1 - b) = z * z ^ (a - b) := by
    rw [show a + 1 - b = 1 + (a - b) by ring, cpow_add _ _ hz, cpow_one]
  rw [kummerAsymptoticSumPos_def, kummerAsymptoticSumPos_def, kummerAsymptoticSumPos_def,
    Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N]
  simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, div_one, Gamma_add_one b hb0, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a,
    hz_pow, show b + 1 - (a + 1) = b - a by ring, show a + 1 - (b + 1) = a - b by ring,
    show (1 : ℂ) - (a + 1) = -a by ring]
  rw [← mul_assoc (z / b), mul_add, mul_add, ← add_assoc, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (by field_simp [hb0])
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by norm_cast
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
  rw [eval_ascPochhammer_succ_left' k (-a), show -a + 1 = 1 - a by ring,
    ascPochhammer_succ_eval k (b - a), eval_ascPochhammer_succ_left' k (b - (a + 1)),
    show b - (a + 1) + 1 = b - a by ring, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hb0, hz, hk1, hkf, hzk]; ring

private lemma kummerAsymptoticSumNegUpper_shift_r1 (a : ℂ) {b z : ℂ} (hb0 : b ≠ 0) (hz : z ≠ 0)
    (N : ℕ) :
    kummerAsymptoticSumNegUpper a b (N + 1) z +
        (z / b) * kummerAsymptoticSumNegUpper (a + 1) (b + 1) (N + 1) z =
      kummerAsymptoticSumNegUpper (a + 1) b N z := by
  have hGba_inv : (Gamma (b - (a + 1)))⁻¹ = (b - a - 1) * (Gamma (b - a))⁻¹ := by
    rw [← sub_sub]
    simpa [sub_add_cancel] using one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b - a - 1)
  have hexp_a1 : exp (I * π * (a + 1)) = -exp (I * π * a) := by
    rw [show I * (π : ℂ) * (a + 1) = I * π * a + π * I by ring, exp_add, exp_pi_mul_I]; ring
  have hz_a1 : z ^ (-(a + 1)) = z ^ (-a) / z := by
    rw [show -(a + 1) = -a - 1 by ring, cpow_sub _ _ hz, cpow_one]
  rw [kummerAsymptoticSumNegUpper_def, kummerAsymptoticSumNegUpper_def,
    kummerAsymptoticSumNegUpper_def, Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N]
  simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, div_one, Gamma_add_one b hb0, hGba_inv, hexp_a1, hz_a1,
    show b + 1 - (a + 1) = b - a by ring, show a + 1 - (b + 1) + 1 = a - b + 1 by ring,
    show a + 1 - b + 1 = a - b + 2 by ring]
  rw [← mul_assoc (z / b), mul_add, mul_add, add_add_add_comm, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (add_eq_left.mpr (by field_simp [hb0, hz]; ring)).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by norm_cast
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  have hnzk : (-z) ^ k ≠ 0 := pow_ne_zero k hnz
  rw [eval_ascPochhammer_succ_left' k a, ascPochhammer_succ_eval k (a + 1),
    eval_ascPochhammer_succ_left' k (a - b + 1), show a - b + 1 + 1 = a - b + 2 by ring,
    Nat.factorial_succ, pow_succ (-z) k, Nat.cast_mul, Nat.cast_succ]
  field_simp [hb0, hz, hk1, hkf, hnz, hnzk]; ring

private lemma kummerAsymptoticSumPos_shift_r2 (a : ℂ) {b z : ℂ} (hb0 : b ≠ 0) (hz : z ≠ 0)
    (N : ℕ) :
    (b - a) * kummerAsymptoticSumPos a (b + 1) N z +
        a * kummerAsymptoticSumPos (a + 1) (b + 1) (N + 1) z =
      b * kummerAsymptoticSumPos a b (N + 1) z := by
  have hz_pow : z ^ (a - (b + 1)) = z ^ (a - b) / z := by
    rw [show a - (b + 1) = (a - b) - 1 by ring, cpow_sub _ _ hz, cpow_one]
  rw [kummerAsymptoticSumPos_def, kummerAsymptoticSumPos_def, kummerAsymptoticSumPos_def,
    Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N]
  simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, div_one, Gamma_add_one b hb0, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a,
    hz_pow, show b + 1 - (a + 1) = b - a by ring, show a + 1 - (b + 1) = a - b by ring,
    show (1 : ℂ) - (a + 1) = -a by ring]
  rw [← mul_assoc (b - a), ← mul_assoc a, ← mul_assoc b, mul_add, mul_add, ← add_assoc,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (by ring)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by norm_cast
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
  rw [eval_ascPochhammer_succ_left' k (b - a), show b - a + 1 = b + 1 - a by ring,
    eval_ascPochhammer_succ_left' k (-a), show -a + 1 = 1 - a by ring,
    ascPochhammer_succ_eval k (1 - a), Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hz, hk1, hkf, hzk]; ring

private lemma kummerAsymptoticSumNegUpper_shift_r2 (a : ℂ) {b z : ℂ} (hb0 : b ≠ 0) (hz : z ≠ 0)
    (N : ℕ) :
    (b - a) * kummerAsymptoticSumNegUpper a (b + 1) (N + 1) z +
        a * kummerAsymptoticSumNegUpper (a + 1) (b + 1) N z =
      b * kummerAsymptoticSumNegUpper a b (N + 1) z := by
  have hexp_a1 : exp (I * π * (a + 1)) = -exp (I * π * a) := by
    rw [show I * (π : ℂ) * (a + 1) = I * π * a + π * I by ring, exp_add, exp_pi_mul_I]; ring
  have hz_a1 : z ^ (-(a + 1)) = z ^ (-a) / z := by
    rw [show -(a + 1) = -a - 1 by ring, cpow_sub _ _ hz, cpow_one]
  rw [kummerAsymptoticSumNegUpper_def, kummerAsymptoticSumNegUpper_def,
    kummerAsymptoticSumNegUpper_def, Finset.sum_range_succ' _ N, Finset.sum_range_succ' _ N]
  simp only [ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, pow_zero,
    mul_one, div_one, Gamma_add_one b hb0, show b + 1 - a = b - a + 1 by ring,
    show b + 1 - (a + 1) = b - a by ring, show a - (b + 1) + 1 = a - b by ring,
    show a + 1 - (b + 1) + 1 = a - b + 1 by ring,
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b - a), hexp_a1, hz_a1]
  rw [← mul_assoc (b - a), ← mul_assoc a, ← mul_assoc b, mul_add, mul_add,
    add_right_comm (((b - a) * _) * _), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (by ring)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by norm_cast
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
  have hnzk : (-z) ^ k ≠ 0 := pow_ne_zero k hnz
  rw [eval_ascPochhammer_succ_left' k a, eval_ascPochhammer_succ_left' k (a - b),
    ascPochhammer_succ_eval k (a - b + 1), Nat.factorial_succ, pow_succ (-z) k, Nat.cast_mul,
    Nat.cast_succ]
  field_simp [hz, hk1, hkf, hnz, hnzk]; ring

private lemma isBigO_kummerM_mul_I_sub_asymptoticSum_of_sub_re_pos (a : ℂ) {b : ℂ}
    (hb : ∀ n : ℕ, b + n ≠ 0) (hba : 0 < (b - a).re) (N : ℕ) :
    (fun x : ℝ ↦ kummerM a b (I * (x : ℂ)) - (kummerAsymptoticSumPos a b N (I * (x : ℂ)) +
        kummerAsymptoticSumNegUpper a b N (I * (x : ℂ))))
      =O[atTop] fun x : ℝ ↦ x ^ (max (a.re - b.re) (-a.re) - (N : ℝ)) := by
  suffices hstrong : ∀ m : ℕ, ∀ a b : ℂ, (∀ n : ℕ, b + n ≠ 0) → 0 < (b - a).re →
      0 < a.re + m → ∀ N : ℕ,
        (fun x : ℝ ↦ kummerM a b (I * (x : ℂ)) - (kummerAsymptoticSumPos a b N (I * (x : ℂ)) +
            kummerAsymptoticSumNegUpper a b N (I * (x : ℂ))))
          =O[atTop] fun x : ℝ ↦ x ^ (max (a.re - b.re) (-a.re) - (N : ℝ)) from
    hstrong (Nat.ceil (max 0 (1 - a.re))) a b hb hba
      (by linarith [le_max_right (0 : ℝ) (1 - a.re), Nat.le_ceil (max 0 (1 - a.re))]) N
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hb hba ham N
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact isBigO_kummerM_mul_I_sub_asymptoticSum_of_re_pos (by simpa using ham) hba N
    · have hb0 : b ≠ 0 := by simpa using hb 0
      have hb1_ne : b + 1 ≠ 0 := by simpa using hb 1
      have hb1 := hb_add_one hb
      have hb2 : ∀ n : ℕ, b + 2 + n ≠ 0 := fun n ↦ by
        simpa [show (b + 1) + 1 = b + 2 by ring] using hb_add_one hb1 n
      have hba1 : 0 < ((b + 1) - (a + 1)).re := by simpa [sub_add_sub_cancel'] using hba
      have hba2 : 0 < ((b + 2) - (a + 2)).re := by simpa [sub_add_sub_cancel'] using hba
      have ih1 := ih (m - 1) (by omega) (a + 1) (b + 1) hb1 hba1
        (by simp [Nat.cast_sub hm_pos]; linarith) (N + 1)
      have ih2 : (fun x : ℝ ↦ kummerM (a + 2) (b + 2) (I * (x : ℂ)) -
            (kummerAsymptoticSumPos (a + 2) (b + 2) (N + 1) (I * (x : ℂ)) +
              kummerAsymptoticSumNegUpper (a + 2) (b + 2) (N + 1) (I * (x : ℂ))))
          =O[atTop] fun x : ℝ ↦
            x ^ (max ((a + 2).re - (b + 2).re) (-(a + 2).re) - ((N + 1 : ℕ) : ℝ)) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
        · exact isBigO_kummerM_mul_I_sub_asymptoticSum_of_re_pos
            (by subst hm1; simp at ham ⊢; linarith) hba2 (N + 1)
        · exact ih (m - 2) (by omega) (a + 2) (b + 2) hb2 hba2
            (by simp [Nat.cast_sub (by omega : 2 ≤ m)]; linarith) (N + 1)
      let μ : ℝ := max (a.re - b.re) (-a.re) - N
      have hrem1 := isBigO_linear_mul_rpow 1 (-b⁻¹) (q := μ) (by
        push_cast; rw [show 1 + (max ((a + 1).re - (b + 1).re) (-(a + 1).re) - ((N : ℝ) + 1)) =
          max ((a + 1).re - (b + 1).re) (-(a + 1).re) - N by ring, sub_le_iff_le_add]
        exact max_le (by dsimp [μ]; simp)
          (by dsimp [μ]; simp; linarith [le_max_right (a.re - b.re) (-a.re)])) ih1
      have hrem2 := isBigO_linear_mul_rpow 0 ((a + 1) / (b * (b + 1))) (q := μ) (by
        push_cast; rw [show 1 + (max ((a + 2).re - (b + 2).re) (-(a + 2).re) - ((N : ℝ) + 1)) =
          max ((a + 2).re - (b + 2).re) (-(a + 2).re) - N by ring, sub_le_iff_le_add]
        exact max_le (by dsimp [μ]; simp)
          (by dsimp [μ]; simp; linarith [le_max_right (a.re - b.re) (-a.re)])) ih2
      have ht1 := isBigO_asympTermPos (a + 1) (b + 1) N (q := μ) (by
        dsimp [μ]; linarith [le_max_left (a.re - b.re) (-a.re), show (a + 1).re = a.re + 1 by simp,
          show (b + 1).re = b.re + 1 by simp])
      have ht2 := isBigO_asympTermNeg a b N (q := μ)
        (by dsimp [μ]; linarith [le_max_right (a.re - b.re) (-a.re)])
      have ht3 := isBigO_asympTermNeg a b (N + 1) (q := μ)
        (by dsimp [μ]; push_cast; linarith [le_max_right (a.re - b.re) (-a.re)])
      have ht4 := isBigO_linear_mul_rpow 0 b⁻¹ (q := μ)
        (by dsimp [μ]; push_cast; simp; linarith [le_max_right (a.re - b.re) (-a.re)])
        (isBigO_asympTermNeg (a + 1) (b + 1) (N + 1) le_rfl)
      refine ((((hrem1.add hrem2).add ht1).add ht2).add (ht3.add ht4)).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      let z := I * (x : ℂ)
      have hz : z ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')
      have hm_eq := kummerM_eq_shift_both a hb z
      have hp_r1a := kummerAsymptoticSumPos_shift_r1 a hb0 hz N
      have hp_r2 := kummerAsymptoticSumPos_shift_r2 (a + 1) hb0 hz N
      have hp_r1b := kummerAsymptoticSumPos_shift_r1 (a + 1) hb1_ne hz N
      have hp_succ := kummerAsymptoticSumPos_succ (a + 1) (b + 1) N z
      have hn_r1a := kummerAsymptoticSumNegUpper_shift_r1 a hb0 hz (N + 1)
      have hn_r2 := kummerAsymptoticSumNegUpper_shift_r2 (a + 1) hb0 hz N
      have hn_r1b := kummerAsymptoticSumNegUpper_shift_r1 (a + 1) hb1_ne hz N
      have hn_s1 := kummerAsymptoticSumNegUpper_succ a b N z
      have hn_s2 := kummerAsymptoticSumNegUpper_succ a b (N + 1) z
      have hn_s3 := kummerAsymptoticSumNegUpper_succ (a + 1) (b + 1) (N + 1) z
      rw [show a + 1 + 1 = a + 2 by ring] at hp_r2 hn_r2
      rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring] at hp_r1b hn_r1b
      change _ = _
      dsimp only [z] at *
      field_simp [hb0, hb1_ne] at hm_eq hp_r1a hp_r2 hp_r1b hn_r1a hn_r2 hn_r1b ⊢
      linear_combination -hm_eq + (b + 1) * hp_r1a - (b + 1) * hp_r2 - (a + 1) * hp_r1b -
        b * (b + 1) * hp_succ + (b + 1) * hn_r1a - (b + 1) * hn_r2 - (a + 1) * hn_r1b -
        b * (b + 1) * hn_s1 - b * (b + 1) * hn_s2 - (b + 1) * (I * (x : ℂ)) * hn_s3

/-- **General `N`-term imaginary-axis asymptotic expansion** of `Complex.kummerM a b (I * x)` as
`x → +∞`: for all `a, b : ℂ` with `∀ n : ℕ, b + n ≠ 0` and every truncation order `N : ℕ`,
`kummerM a b (I * x) - (kummerAsymptoticSumPos a b N (I * x) +
  kummerAsymptoticSumNegUpper a b N (I * x)) = O(x ^ (max (a.re - b.re) (-a.re) - N))`. -/
theorem isBigO_kummerM_mul_I_sub_asymptoticSum (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (N : ℕ) :
    (fun x : ℝ ↦ kummerM a b (I * (x : ℂ)) -
        (kummerAsymptoticSumPos a b N (I * (x : ℂ)) +
          kummerAsymptoticSumNegUpper a b N (I * (x : ℂ))))
      =O[atTop] fun x : ℝ ↦ x ^ (max (a.re - b.re) (-a.re) - (N : ℝ)) := by
  suffices hlift : ∀ m : ℕ, ∀ a b : ℂ, (∀ n : ℕ, b + n ≠ 0) → 0 < (b - a).re + m → ∀ N : ℕ,
      (fun x : ℝ ↦ kummerM a b (I * (x : ℂ)) - (kummerAsymptoticSumPos a b N (I * (x : ℂ)) +
          kummerAsymptoticSumNegUpper a b N (I * (x : ℂ))))
        =O[atTop] fun x : ℝ ↦ x ^ (max (a.re - b.re) (-a.re) - (N : ℝ)) from
    hlift (Nat.ceil (max 0 (1 - (b - a).re))) a b hb
      (by linarith [le_max_right (0 : ℝ) (1 - (b - a).re),
        Nat.le_ceil (max 0 (1 - (b - a).re))]) N
  intro m
  induction m with
  | zero =>
    exact fun a b hb hba N ↦
      isBigO_kummerM_mul_I_sub_asymptoticSum_of_sub_re_pos a hb (by simpa using hba) N
  | succ m ih =>
    intro a b hb hbam N
    have hb0 : b ≠ 0 := by simpa using hb 0
    have ih1 := ih (a - 1) b hb (by push_cast at hbam ⊢; simp at hbam ⊢; linarith) (N + 1)
    have ih2 := ih a (b + 1) (hb_add_one hb)
      (by push_cast at hbam ⊢; simp at hbam ⊢; linarith) (N + 1)
    let μ : ℝ := max (a.re - b.re) (-a.re) - N
    have hrem1 := ih1.trans (rpow_isBigO_rpow_atTop (q := μ) (by
      push_cast; rw [sub_le_iff_le_add]
      exact max_le (by dsimp [μ]; simp; linarith [le_max_left (a.re - b.re) (-a.re)])
        (by dsimp [μ]; simp; linarith [le_max_right (a.re - b.re) (-a.re)])))
    have hrem2 := isBigO_linear_mul_rpow 0 b⁻¹ (q := μ) (by
      push_cast; rw [show 1 + (max (a.re - (b + 1).re) (-a.re) - ((N : ℝ) + 1)) =
        max (a.re - (b + 1).re) (-a.re) - N by ring, sub_le_iff_le_add]
      exact max_le (by dsimp [μ]; simp; linarith [le_max_left (a.re - b.re) (-a.re)])
        (by dsimp [μ]; linarith [le_max_right (a.re - b.re) (-a.re)])) ih2
    have ht1 := isBigO_asympTermPos (a - 1) b N (q := μ)
      (by dsimp [μ]; simp; linarith [le_max_left (a.re - b.re) (-a.re)])
    have ht2 := isBigO_asympTermPos a b N (q := μ)
      (by dsimp [μ]; linarith [le_max_left (a.re - b.re) (-a.re)])
    refine (((hrem1.add hrem2).add ht1).add ht2).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hz : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')
    have hm := kummerM_sub_shift_upper (a - 1) hb (I * (x : ℂ))
    have hp := kummerAsymptoticSumPos_shift_r1 (a - 1) hb0 hz N
    have hn := kummerAsymptoticSumNegUpper_shift_r1 (a - 1) hb0 hz N
    rw [sub_add_cancel] at hm hp hn
    have hps1 := kummerAsymptoticSumPos_succ (a - 1) b N (I * (x : ℂ))
    have hps2 := kummerAsymptoticSumPos_succ a b N (I * (x : ℂ))
    field_simp [hb0] at hm hp hn ⊢
    linear_combination -hm - hp - hn - b * hps1 - b * hps2

/-! ### Section 5: Boundedness Dichotomy on `[0, ∞)` for `b = 1` -/

private lemma tendsto_norm_atTop_of_isBigO_rpow_sub {f : ℝ → ℂ} (S : ℝ → ℂ) {c₀ p : ℝ}
    (hc₀ : 0 < c₀) (hp : 0 < p) (hS : ∀ x : ℝ, 0 < x → ‖S x‖ = c₀ * x ^ p)
    (herr : (fun x ↦ f x - S x) =O[atTop] fun x ↦ x ^ (p - 1)) :
    Tendsto (fun x ↦ ‖f x‖) atTop atTop := by
  obtain ⟨C, hC⟩ := herr.bound
  refine tendsto_atTop_mono' atTop ?_
    (Filter.Tendsto.const_mul_atTop (half_pos hc₀) (tendsto_rpow_atTop hp))
  filter_upwards [eventually_ge_atTop (max 1 (2 * max 0 C / c₀ + 1)), hC] with x hxM hxC
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hxM)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hxC
  have hsplit : x ^ (p - 1) = x⁻¹ * x ^ p := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 1; ring
  have hCx : C * x⁻¹ ≤ c₀ / 2 := by
    have hx_gt : 2 * max 0 C / c₀ < x :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hxM)
    have h2 : max 0 C * x⁻¹ ≤ c₀ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx]; linarith [(div_lt_iff₀ hc₀).mp hx_gt]
    exact (mul_le_mul_of_nonneg_right (le_max_right 0 C) (inv_nonneg.mpr hx.le)).trans h2
  have herr_small : ‖f x - S x‖ ≤ (c₀ / 2) * x ^ p :=
    hxC.trans ((by rw [hsplit]; ring : C * x ^ (p - 1) = (C * x⁻¹) * x ^ p).trans_le
      (mul_le_mul_of_nonneg_right hCx (Real.rpow_nonneg hx.le _)))
  have htri := norm_sub_le (f x) (f x - S x)
  rw [sub_sub_cancel, hS x hx] at htri
  linarith

/-- When `0 ≤ a.re` and `a.re ≤ 1`, `x ↦ kummerM a 1 (I * x)` is bounded on `[0, ∞)`. -/
theorem isBounded_kummerM_one_mul_I_Ici {a : ℂ} (ha0 : 0 ≤ a.re) (ha1 : a.re ≤ 1) :
    Bornology.IsBounded ((fun x : ℝ ↦ kummerM a 1 (I * (x : ℂ))) '' Set.Ici 0) := by
  have hb1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := b_add_nat_ne_zero_of_re_pos (by simp)
  have hrem := (isBigO_kummerM_mul_I_sub_asymptoticSum a hb1 1).trans
    (rpow_isBigO_rpow_atTop (q := 0) (by
      have hmax : max (a.re - (1 : ℂ).re) (-a.re) ≤ 1 := max_le (by simp; linarith) (by linarith)
      simp only [Nat.cast_one]; linarith))
  have hs_pos : (fun x : ℝ ↦ kummerAsymptoticSumPos a 1 1 (I * (x : ℂ))) =O[atTop]
      fun x : ℝ ↦ x ^ (0 : ℝ) := by
    simpa [kummerAsymptoticSumPos_one, asympTermPos] using
      isBigO_asympTermPos a 1 0 (q := 0) (by simp; linarith)
  have hs_neg : (fun x : ℝ ↦ kummerAsymptoticSumNegUpper a 1 1 (I * (x : ℂ))) =O[atTop]
      fun x : ℝ ↦ x ^ (0 : ℝ) := by
    simpa [kummerAsymptoticSumNegUpper_one, asympTermNeg] using
      isBigO_asympTermNeg a 1 0 (q := 0) (by simp; linarith)
  have htot : (fun x : ℝ ↦ kummerM a 1 (I * (x : ℂ))) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
    ((hrem.add (hs_pos.add hs_neg)).congr' (Eventually.of_forall fun _ ↦ by ring)
      (Eventually.of_forall fun x ↦ Real.rpow_zero x))
  obtain ⟨C, hC⟩ := htot.bound
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hC
  let R : ℝ := max 0 R₀
  have hcont : Continuous (fun x : ℝ ↦ kummerM a 1 (I * (x : ℂ))) :=
    (analyticOnNhd_kummerM a hb1).continuousOn.comp_continuous (by fun_prop) fun _ ↦ Set.mem_univ _
  have htail : Bornology.IsBounded ((fun x : ℝ ↦ kummerM a 1 (I * (x : ℂ))) '' Set.Ici R) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨C, fun _ ⟨x, hxR, hxeq⟩ ↦ ?_⟩
    subst hxeq; simpa [Metric.mem_closedBall, dist_zero_right] using
      hR₀ x (le_trans (le_max_right 0 R₀) hxR)
  have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 R ∪ Set.Ici R := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    exact ⟨fun hx ↦ (le_total x R).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim And.left (le_trans (le_max_left 0 R₀))⟩
  rw [hunion, Set.image_union]
  exact (isCompact_Icc.image hcont).isBounded.union htail

/-- When `1 < a.re`, `‖kummerM a 1 (I * x)‖ → +∞` as `x → +∞`. -/
theorem tendsto_norm_kummerM_one_mul_I_atTop {a : ℂ} (ha1 : 1 < a.re) :
    Tendsto (fun x : ℝ ↦ ‖kummerM a 1 (I * (x : ℂ))‖) atTop atTop := by
  have hb1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := b_add_nat_ne_zero_of_re_pos (by simp)
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos (zero_lt_one.trans ha1)
  have hrem := isBigO_kummerM_mul_I_sub_asymptoticSum a hb1 1
  have hs_neg := isBigO_asympTermNeg a 1 0 (q := (a.re - 1) - 1) (by linarith)
  refine tendsto_norm_atTop_of_isBigO_rpow_sub (fun x ↦ kummerAsymptoticSumPos a 1 1 (I * (x : ℂ)))
    (c₀ := ‖(Gamma a)⁻¹ * exp (I * (π / 2) * (a - 1))‖) (p := a.re - 1)
    (norm_pos_iff.mpr (mul_ne_zero (inv_ne_zero hGa) (exp_ne_zero _))) (sub_pos.mpr ha1)
    (fun x hx ↦ ?_) ?_
  · rw [kummerAsymptoticSumPos_one, Gamma_one, one_mul, I_mul_ofReal_cpow hx (a - 1)]
    calc ‖(Gamma a)⁻¹ * exp (I * (x : ℂ)) * ((x : ℂ) ^ (a - 1) * exp (I * (π / 2) * (a - 1)))‖
        = ‖(Gamma a)⁻¹ * exp (I * (π / 2) * (a - 1))‖ * ‖exp (I * (x : ℂ))‖ *
            ‖(x : ℂ) ^ (a - 1)‖ := by rw [← norm_mul, ← norm_mul]; congr 1; ring
      _ = _ := by
          rw [norm_exp (I * (x : ℂ)), show (I * (x : ℂ)).re = 0 by simp, Real.exp_zero, mul_one,
            norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
  · have hmax : max (a.re - (1 : ℂ).re) (-a.re) - (1 : ℕ) = (a.re - 1) - 1 := by
      simp only [one_re, Nat.cast_one]; rw [max_eq_left (by linarith)]
    rw [hmax] at hrem
    refine (hrem.add hs_neg).congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
    simp only [kummerAsymptoticSumNegUpper_one, asympTermNeg, ascPochhammer_zero,
      Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one]; ring

/-- When `a.re < 0`, `‖kummerM a 1 (I * x)‖ → +∞` as `x → +∞`. -/
theorem tendsto_norm_kummerM_one_mul_I_atTop_of_re_neg {a : ℂ} (ha0 : a.re < 0) :
    Tendsto (fun x : ℝ ↦ ‖kummerM a 1 (I * (x : ℂ))‖) atTop atTop := by
  have hb1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := b_add_nat_ne_zero_of_re_pos (by simp)
  have hG1a : Gamma (1 - a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hrem := isBigO_kummerM_mul_I_sub_asymptoticSum a hb1 1
  have hs_pos := isBigO_asympTermPos a 1 0 (q := -a.re - 1) (by simp; linarith)
  refine tendsto_norm_atTop_of_isBigO_rpow_sub
    (fun x ↦ kummerAsymptoticSumNegUpper a 1 1 (I * (x : ℂ)))
    (c₀ := ‖(Gamma (1 - a))⁻¹ * exp (I * π * a) * exp (I * (π / 2) * (-a))‖) (p := -a.re)
    (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hG1a) (exp_ne_zero _))
      (exp_ne_zero _))) (neg_pos.mpr ha0) (fun x hx ↦ ?_) ?_
  · rw [kummerAsymptoticSumNegUpper_one, Gamma_one, one_mul, I_mul_ofReal_cpow hx (-a)]
    calc ‖(Gamma (1 - a))⁻¹ * exp (I * π * a) * ((x : ℂ) ^ (-a) * exp (I * (π / 2) * (-a)))‖
        = ‖(Gamma (1 - a))⁻¹ * exp (I * π * a) * exp (I * (π / 2) * (-a))‖ *
            ‖(x : ℂ) ^ (-a)‖ := by rw [← norm_mul]; congr 1; ring
      _ = _ := by rw [norm_cpow_eq_rpow_re_of_pos hx, neg_re]
  · have hmax : max (a.re - (1 : ℂ).re) (-a.re) - (1 : ℕ) = -a.re - 1 := by
      simp only [one_re, Nat.cast_one]; rw [max_eq_right (by linarith)]
    rw [hmax] at hrem
    refine (hrem.add hs_pos).congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
    simp only [kummerAsymptoticSumPos_one, asympTermPos, ascPochhammer_zero,
      Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one]; ring

/-- Complete characterization of boundedness of `x ↦ kummerM a 1 (I * x)` on `[0, ∞)`:
the image of `Set.Ici 0` is bounded if and only if `0 ≤ a.re ≤ 1`. -/
theorem isBounded_kummerM_one_mul_I_Ici_iff (a : ℂ) :
    Bornology.IsBounded ((fun x : ℝ ↦ kummerM a 1 (I * (x : ℂ))) '' Set.Ici 0) ↔
      0 ≤ a.re ∧ a.re ≤ 1 := by
  refine ⟨fun hbd ↦ ?_, fun ⟨ha0, ha1⟩ ↦ isBounded_kummerM_one_mul_I_Ici ha0 ha1⟩
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbd
  have hle_B : ∀ x : ℝ, 0 ≤ x → ‖kummerM a 1 (I * (x : ℂ))‖ ≤ B := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · by_contra ha0
    obtain ⟨x, hx0, hxgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((tendsto_norm_kummerM_one_mul_I_atTop_of_re_neg (lt_of_not_ge ha0)).eventually
        (eventually_gt_atTop B))).exists
    linarith [hle_B x hx0]
  · by_contra ha1
    obtain ⟨x, hx0, hxgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((tendsto_norm_kummerM_one_mul_I_atTop (lt_of_not_ge ha1)).eventually
        (eventually_gt_atTop B))).exists
    linarith [hle_B x hx0]

end Complex
