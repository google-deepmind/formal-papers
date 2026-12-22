module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.Series
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.RingTheory.Binomial
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Symmetric Half-Integer Gauss Hypergeometric Functions `${}_2F_1(1/2 - m, 1/2 + m; 1; z)`

This module develops the coefficient combinatorics, boundary convergence sharpness, Gevrey-1
factorial series asymptotics, global slit-plane analytic continuation, differential equation,
and sectorial ray growth bounds for the symmetric half-integer family
`${}_2F_1(1/2 - m, 1/2 + m; 1; z)` (`m : ℤ`) under standard Lean axioms. The logarithmic
branch-point expansion at `z = 1` lives in
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.SymmetricGaussLog`.

## Main declarations

* `Hypergeometric.binom_neg_half_mul_binom_eq_coeff`: generalized binomial product identity
  `Ring.choose (-1 / 2) k * Ring.choose (m + k - 1 / 2) (2 * k) * 4 ^ k =
  ordinaryHypergeometricCoefficient (1 / 2 - m) (1 / 2 + m) 1 k`.
* `Hypergeometric.hasSum_binom_mul_binom_eq_ordinaryHypergeometric`: power-series evaluation on
  `‖z‖ < 4` as `ordinaryHypergeometric (1 / 2 - m) (1 / 2 + m) 1 (z / 4)`.
* `Hypergeometric.not_summable_binom_mul_binom_four`,
  `Hypergeometric.not_summable_binom_mul_binom_of_four_le_norm`,
  `Hypergeometric.not_summable_factorial_mul_binom_mul_binom`, and
  `Hypergeometric.isGevreySeries_one_factorial_mul_binom_mul_binom`: convergence sharpness and
  Gevrey-1 growth.
* `Hypergeometric.symmGaussSlit`, `Hypergeometric.analyticOnNhd_symmGaussSlit`,
  `Hypergeometric.symmGaussSlit_eq_ordinaryHypergeometric`, `Hypergeometric.symmGaussSlit_ode`,
  and `Hypergeometric.exists_norm_symmGaussSlit_ray_le`: global slit-plane analytic continuation,
  Gauss ODE, and polynomial ray bounds.

## References

* Guido Carlet, Francisco Hernández Iglesias, *Infinite-dimensional Dubrovin-Frobenius manifolds
  and the Stokes phenomenon*, arXiv:2203.13142 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

namespace Hypergeometric

/-! ### 1. Generalized Binomial Product Identity, Radius `4`, and Gevrey-1 Factorial Series -/

private lemma descPochhammer_smeval_eq_prod {K : Type*} [Field K] [CharZero K] (a : K) :
    ∀ n : ℕ, (descPochhammer ℤ n).smeval a = ∏ j ∈ range n, (a - (j : K))
  | 0 => by simp
  | n + 1 => by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, descPochhammer_smeval_eq_prod a n,
      prod_range_succ]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma ascPochhammer_eval_eq_prod {K : Type*} [CommRing K] (a : K) :
    ∀ n : ℕ, (ascPochhammer K n).eval a = ∏ j ∈ range n, (a + (j : K))
  | 0 => by simp
  | n + 1 => by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ascPochhammer_eval_eq_prod a n,
      prod_range_succ]; simp

private lemma prod_symm_half_eq {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    (∏ j ∈ range (2 * k), (a + (k : K) - 1 / 2 - (j : K))) =
      (-1 : K) ^ k * (ascPochhammer K k).eval (1 / 2 - a) *
        (ascPochhammer K k).eval (1 / 2 + a) := by
  rw [two_mul, prod_range_add, ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod]
  have h1 : (∏ j ∈ range k, (a + (k : K) - 1 / 2 - (j : K))) =
      ∏ i ∈ range k, (1 / 2 + a + (i : K)) := by
    rw [← prod_range_reflect]; refine prod_congr rfl fun i hi ↦ ?_
    have hik : i + 1 ≤ k := mem_range.mp hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have h2 : (∏ j ∈ range k, (a + (k : K) - 1 / 2 - ((k + j : ℕ) : K))) =
      (-1 : K) ^ k * ∏ i ∈ range k, (1 / 2 - a + (i : K)) := by
    rw [show (-1 : K) ^ k = ∏ _ ∈ range k, (-1 : K) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ by push_cast; ring
  rw [h1, h2]; ring

private lemma two_mul_factorial_eq {K : Type*} [Field K] [CharZero K] :
    ∀ k : ℕ, ((2 * k)! : K) = (k ! : K) * (4 : K) ^ k * (ascPochhammer K k).eval (1 / 2)
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ k, ascPochhammer_succ_right, Polynomial.eval_mul]
    push_cast; rw [two_mul_factorial_eq (K := K) k, pow_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]; ring

private lemma ringChoose_neg_half {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    Ring.choose (-1 / 2 : K) k =
      (-1 : K) ^ k * (ascPochhammer K k).eval (1 / 2) / (k ! : K) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_eq_prod, ascPochhammer_eval_eq_prod,
    show (∏ j ∈ range k, ((-1 / 2 : K) - (j : K))) =
      (-1 : K) ^ k * ∏ j ∈ range k, ((1 / 2 : K) + (j : K)) by
      rw [show (-1 : K) ^ k = ∏ _ ∈ range k, (-1 : K) by simp, ← prod_mul_distrib]
      exact prod_congr rfl fun _ _ ↦ by ring]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]

private lemma ascPochhammer_eval_one_eq_factorial {K : Type*} [CommRing K] :
    ∀ k : ℕ, (ascPochhammer K k).eval (1 : K) = (k ! : K)
  | 0 => by simp
  | k + 1 => by
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ascPochhammer_eval_one_eq_factorial k,
      Nat.factorial_succ]; simp [add_comm]; ring

/-- Over any characteristic-zero field `K`, the generalized binomial product
`Ring.choose (-1 / 2) k * Ring.choose (a + k - 1 / 2) (2 * k) * 4 ^ k` equals
`ordinaryHypergeometricCoefficient (1 / 2 - a) (1 / 2 + a) 1 k`. -/
theorem binom_neg_half_mul_binom_eq_coeff_of_charZero {K : Type*} [Field K] [CharZero K]
    (a : K) (k : ℕ) :
    Ring.choose (-1 / 2 : K) k * Ring.choose (a + (k : K) - 1 / 2) (2 * k) * (4 : K) ^ k =
      ordinaryHypergeometricCoefficient (1 / 2 - a) (1 / 2 + a) (1 : K) k := by
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hp_ne : (ascPochhammer K k).eval (1 / 2 : K) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod]; refine prod_ne_zero_iff.mpr fun j _ hj ↦ ?_
    have h2 : (2 : K) * (1 / 2 + (j : K)) = ((2 * j + 1 : ℕ) : K) := by
      push_cast; field_simp [two_ne_zero (α := K)]; ring
    rw [hj, mul_zero] at h2; exact Nat.cast_ne_zero.mpr (by omega) h2.symm
  rw [ringChoose_neg_half, Ring.choose_eq_smul, smul_eq_mul, descPochhammer_smeval_eq_prod,
    prod_symm_half_eq, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one_eq_factorial,
    two_mul_factorial_eq (K := K) k]
  set P : K := (ascPochhammer K k).eval (1 / 2 - a)
  set Q : K := (ascPochhammer K k).eval (1 / 2 + a)
  have hsq : ((-1 : K) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  field_simp [hk_ne, hp_ne]; rw [hsq, one_mul]

/-- Generalized binomial product identity for the `k`-th coefficient of
`${}_2F_1(1/2 - m, 1/2 + m; 1; z)` over `ℂ`. -/
theorem binom_neg_half_mul_binom_eq_coeff (m : ℤ) (k : ℕ) :
    Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) *
        (4 : ℂ) ^ k =
      ordinaryHypergeometricCoefficient (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) k :=
  binom_neg_half_mul_binom_eq_coeff_of_charZero (m : ℂ) k

/-- For `‖z‖ < 4`, the generalized binomial power series sums to
`ordinaryHypergeometric (1 / 2 - m) (1 / 2 + m) 1 (z / 4)`. -/
theorem hasSum_binom_mul_binom_eq_ordinaryHypergeometric (m : ℤ) {z : ℂ} (hz : ‖z‖ < 4) :
    HasSum
      (fun k : ℕ ↦
        Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * z ^ k)
      (ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) (z / 4)) := by
  have hz4 : ‖z / 4‖ < 1 := by rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
  refine (hasSum_ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ)
    hz4).congr_fun fun k ↦ ?_
  rw [← binom_neg_half_mul_binom_eq_coeff m k, div_pow]
  field_simp [pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0)]

/-- Summability of the generalized binomial series on the open disk `‖z‖ < 4`. -/
theorem summable_binom_mul_binom (m : ℤ) {z : ℂ} (hz : ‖z‖ < 4) :
    Summable fun k : ℕ ↦
      Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * z ^ k :=
  (hasSum_binom_mul_binom_eq_ordinaryHypergeometric m hz).summable

/-- `tsum` evaluation of the generalized binomial series on `‖z‖ < 4`. -/
theorem tsum_binom_mul_binom_eq_ordinaryHypergeometric (m : ℤ) {z : ℂ} (hz : ‖z‖ < 4) :
    (∑' k : ℕ,
        Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * z ^ k) =
      ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) (z / 4) :=
  (hasSum_binom_mul_binom_eq_ordinaryHypergeometric m hz).tsum_eq

private noncomputable def symmRealCoeff (m : ℤ) (k : ℕ) : ℝ :=
  ordinaryHypergeometricCoefficient (1 / 2 - (m : ℝ)) (1 / 2 + (m : ℝ)) (1 : ℝ) k

private lemma ofReal_symmRealCoeff (m : ℤ) (k : ℕ) :
    (symmRealCoeff m k : ℂ) =
      ordinaryHypergeometricCoefficient (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) k := by
  simp only [symmRealCoeff, ordinaryHypergeometricCoefficient, ascPochhammer_eval_eq_prod]
  push_cast; rfl

private lemma symmRealCoeff_succ (m : ℤ) (k : ℕ) :
    symmRealCoeff m (k + 1) =
      (((k : ℝ) + 1 / 2) ^ 2 - (m : ℝ) ^ 2) / ((k : ℝ) + 1) ^ 2 * symmRealCoeff m k := by
  simp only [symmRealCoeff, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_one_eq_factorial, ascPochhammer_succ_right, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : ((k : ℝ) + 1) ≠ 0)]; ring

private lemma symmRealCoeff_ne_zero (m : ℤ) (k : ℕ) : symmRealCoeff m k ≠ 0 := by
  rw [symmRealCoeff, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one_eq_factorial,
    ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hodd : ∀ s : ℤ, ∀ j : ℕ, 1 / 2 + (s : ℝ) + (j : ℝ) ≠ 0 := fun s j h ↦ by
    have : (1 : ℤ) + 2 * s + 2 * (j : ℤ) = 0 := by
      exact_mod_cast (by linarith : (1 : ℝ) + 2 * (s : ℝ) + 2 * (j : ℝ) = 0)
    omega
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hk_ne)
    (prod_ne_zero_iff.mpr fun j _ ↦ by simpa [sub_eq_add_neg] using hodd (-m) j))
    (prod_ne_zero_iff.mpr fun j _ ↦ hodd m j)) (inv_ne_zero hk_ne)

private lemma exists_symmRealCoeff_bounds (m : ℤ) :
    ∃ δ > 0, ∃ C > 0,
      (∀ k ≥ m.natAbs ^ 2 + 2, δ / ((k : ℝ) + 1) ≤ |symmRealCoeff m k|) ∧
      (∀ k : ℕ, |symmRealCoeff m k| ≤ C) := by
  let M : ℕ := m.natAbs; let k₀ : ℕ := M ^ 2 + 2
  have hm_sq : (m : ℝ) ^ 2 = (M : ℝ) ^ 2 := by exact_mod_cast (Int.natAbs_sq m).symm
  have hmono : ∀ n : ℕ,
      |symmRealCoeff m k₀| ≤ ((k₀ + n : ℕ) - (M : ℝ) ^ 2 - 1) * |symmRealCoeff m (k₀ + n)| := by
    intro n; induction n with
    | zero => simp [k₀]; norm_num
    | succ n ih =>
      have hkM : (M : ℝ) ≤ ((k₀ + n : ℕ) : ℝ) := Nat.cast_le.mpr (by
        have := Nat.le_self_pow (by norm_num : 2 ≠ 0) M; dsimp only [k₀]; omega)
      have hnum : 0 ≤ (((k₀ + n : ℕ) : ℝ) + 1 / 2) ^ 2 - (M : ℝ) ^ 2 := by nlinarith
      have hden : (0 : ℝ) < (((k₀ + n : ℕ) : ℝ) + 1) ^ 2 := by positivity
      refine ih.trans ?_
      rw [show k₀ + (n + 1) = (k₀ + n) + 1 by omega, symmRealCoeff_succ, hm_sq, abs_mul,
        abs_div, abs_of_nonneg hnum, abs_of_pos hden,
        show ((k₀ + n + 1 : ℕ) : ℝ) = ((k₀ + n : ℕ) : ℝ) + 1 by push_cast; ring, ← mul_assoc,
        mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden]
      have : (((k₀ + n : ℕ) : ℝ) - (M : ℝ) ^ 2 - 1) * (((k₀ + n : ℕ) : ℝ) + 1) ^ 2 ≤
          (((k₀ + n : ℕ) : ℝ) + 1 - (M : ℝ) ^ 2 - 1) *
            ((((k₀ + n : ℕ) : ℝ) + 1 / 2) ^ 2 - (M : ℝ) ^ 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (k₀ + n), sq_nonneg ((M : ℝ) ^ 2), sq_nonneg (M : ℝ)]
      nlinarith [abs_nonneg (symmRealCoeff m (k₀ + n))]
  have hdec : ∀ n : ℕ, |symmRealCoeff m (M + n)| ≤ |symmRealCoeff m M| := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hkM : (M : ℝ) ≤ ((M + n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right M n)
      have hnum : 0 ≤ (((M + n : ℕ) : ℝ) + 1 / 2) ^ 2 - (M : ℝ) ^ 2 := by nlinarith
      have hden : (0 : ℝ) < (((M + n : ℕ) : ℝ) + 1) ^ 2 := by positivity
      refine LE.le.trans ?_ ih
      rw [show M + (n + 1) = (M + n) + 1 by omega, symmRealCoeff_succ, hm_sq, abs_mul, abs_div,
        abs_of_nonneg hnum, abs_of_pos hden]
      exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hden).mpr (by nlinarith))
  let C : ℝ := 1 + ∑ j ∈ range (M + 1), |symmRealCoeff m j|
  refine ⟨|symmRealCoeff m k₀|, abs_pos.mpr (symmRealCoeff_ne_zero m k₀), C,
    by linarith [sum_nonneg (s := range (M + 1)) fun j _ ↦ abs_nonneg (symmRealCoeff m j)],
    fun k hk ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [div_le_iff₀ (by positivity), mul_comm]
    exact (hmono n).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (M : ℝ)]) (abs_nonneg _))
  · by_cases hk : k ≤ M
    · linarith [single_le_sum (f := fun j ↦ |symmRealCoeff m j|) (fun _ _ ↦ abs_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hk))]
    · push Not at hk; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk.le
      linarith [hdec n, single_le_sum (f := fun j ↦ |symmRealCoeff m j|) (fun _ _ ↦ abs_nonneg _)
        (mem_range.mpr (Nat.lt_succ_self M))]

private lemma binom_mul_binom_eq_symmRealCoeff_div (m : ℤ) (k : ℕ) :
    Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) =
      (symmRealCoeff m k : ℂ) / (4 : ℂ) ^ k := by
  rw [ofReal_symmRealCoeff, ← binom_neg_half_mul_binom_eq_coeff m k,
    mul_div_cancel_right₀ _ (pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0))]

/-- Whenever `4 ≤ ‖z‖`, the generalized binomial series for parameter `m : ℤ` diverges. -/
theorem not_summable_binom_mul_binom_of_four_le_norm (m : ℤ) {z : ℂ} (hz : 4 ≤ ‖z‖) :
    ¬ Summable fun k : ℕ ↦
      Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * z ^ k := by
  intro hsum; obtain ⟨δ, hδ, _, _, hlow, _⟩ := exists_symmRealCoeff_bounds m
  let k₀ : ℕ := m.natAbs ^ 2 + 2
  have hharm : Summable fun n : ℕ ↦ δ * (((n + (k₀ + 1) : ℕ) : ℝ))⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_nat_add_iff k₀).mpr hsum.norm)
    rw [binom_mul_binom_eq_symmRealCoeff_div, div_mul_eq_mul_div, mul_div_assoc, ← div_pow,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_div,
      show ‖(4 : ℂ)‖ = 4 by norm_num,
      show δ * (((n + (k₀ + 1) : ℕ) : ℝ))⁻¹ = δ / (((n + k₀ : ℕ) : ℝ) + 1) by push_cast; ring]
    exact (hlow (n + k₀) (Nat.le_add_left k₀ n)).trans
      (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith)))
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (k₀ + 1)).mp
    ((hharm.mul_left δ⁻¹).congr fun n ↦ inv_mul_cancel_left₀ hδ.ne' _))

/-- Boundary sharpness at `z = 4`: the generalized binomial series is not summable at `z = 4`. -/
theorem not_summable_binom_mul_binom_four (m : ℤ) :
    ¬ Summable fun k : ℕ ↦
      Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) *
        (4 : ℂ) ^ k :=
  not_summable_binom_mul_binom_of_four_le_norm m (by norm_num)

/-- Exterior sharpness: for `4 < ‖z‖`, the generalized binomial series is not summable. -/
theorem not_summable_binom_mul_binom_of_four_lt_norm (m : ℤ) {z : ℂ} (hz : 4 < ‖z‖) :
    ¬ Summable fun k : ℕ ↦
      Ring.choose (-1 / 2 : ℂ) k * Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * z ^ k :=
  not_summable_binom_mul_binom_of_four_le_norm m hz.le

/-- Zero radius of convergence of the factorial-weighted formal series: for every nonzero `w : ℂ`,
the series `∑ k! * Ring.choose (-1 / 2) k * Ring.choose (m + k - 1 / 2) (2 * k) * w ^ k` diverges.
-/
theorem not_summable_factorial_mul_binom_mul_binom (m : ℤ) {w : ℂ} (hw : w ≠ 0) :
    ¬ Summable fun k : ℕ ↦
      (k.factorial : ℂ) * Ring.choose (-1 / 2 : ℂ) k *
        Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) * w ^ k := by
  intro hsum; obtain ⟨δ, hδ, _, _, hlow, _⟩ := exists_symmRealCoeff_bounds m
  have hr_pos : 0 < ‖w‖ / 4 := div_pos (norm_pos_iff.mpr hw) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (‖w‖ / 4))
  let K : ℕ := max (m.natAbs ^ 2 + 2) (max N 2)
  have hNK : N ≤ K := by dsimp only [K]; omega
  have hK_r : 1 ≤ ((K : ℝ) / 2) * (‖w‖ / 4) := by
    have h1 := mul_le_mul_of_nonneg_right (hN.le.trans (Nat.cast_le.mpr hNK)) hr_pos.le
    rw [div_mul_cancel₀ 2 hr_pos.ne'] at h1; linarith
  let u : ℕ → ℝ := fun k ↦ δ * ((k ! : ℝ) / ((k : ℝ) + 1)) * (‖w‖ / 4) ^ k
  have hu_pos : 0 < u K := by
    have : (0 : ℝ) < K ! := Nat.cast_pos.mpr K.factorial_pos; positivity
  have hu_mono : ∀ n : ℕ, u K ≤ u (n + K) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_; let j : ℕ := n + K
      change u j ≤ u (n + 1 + K); rw [show n + 1 + K = j + 1 by omega]; dsimp only [u]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      have hj2 : (2 : ℝ) ≤ (j : ℝ) := Nat.ofNat_le_cast.mpr (by dsimp only [j, K]; omega)
      have hKj : (K : ℝ) / 2 ≤ ((j : ℝ) + 1) ^ 2 / ((j : ℝ) + 2) :=
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left K n)) (by norm_num)).trans
          ((le_div_iff₀ (by positivity)).mpr (by nlinarith))
      rw [show δ * ((((j : ℝ) + 1) * (j ! : ℝ)) / ((j : ℝ) + 1 + 1)) *
            ((‖w‖ / 4) ^ j * (‖w‖ / 4)) =
          (δ * ((j ! : ℝ) / ((j : ℝ) + 1)) * (‖w‖ / 4) ^ j) *
            ((((j : ℝ) + 1) ^ 2 / ((j : ℝ) + 2)) * (‖w‖ / 4)) by
        field_simp [(by positivity : ((j : ℝ) + 1) ≠ 0), (by positivity : ((j : ℝ) + 2) ≠ 0)]
        ring]
      exact le_mul_of_one_le_right (by positivity)
        (hK_r.trans (mul_le_mul_of_nonneg_right hKj hr_pos.le))
  have hle_norm : ∀ n : ℕ, u K ≤
      ‖(Nat.factorial (n + K) : ℂ) * Ring.choose (-1 / 2 : ℂ) (n + K) *
        Ring.choose ((m : ℂ) + ((n + K : ℕ) : ℂ) - 1 / 2) (2 * (n + K)) * w ^ (n + K)‖ := by
    intro n; refine (hu_mono n).trans ?_
    rw [mul_assoc ((Nat.factorial (n + K) : ℂ)), binom_mul_binom_eq_symmRealCoeff_div,
      show ((n + K)! : ℂ) * ((symmRealCoeff m (n + K) : ℂ) / (4 : ℂ) ^ (n + K)) * w ^ (n + K) =
        ((n + K)! : ℂ) * (symmRealCoeff m (n + K) : ℂ) * (w / 4) ^ (n + K) by rw [div_pow]; ring,
      norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have := hlow (n + K) (by dsimp only [K]; omega)
    have : (0 : ℝ) ≤ (n + K)! := Nat.cast_nonneg _
    exact (by dsimp only [u]; ring : u (n + K) =
      ((n + K)! : ℝ) * (δ / (((n + K : ℕ) : ℝ) + 1)) * (‖w‖ / 4) ^ (n + K)).le.trans (by gcongr)
  linarith [ge_of_tendsto (hsum.norm.tendsto_atTop_zero.comp (tendsto_add_atTop_nat K))
    (Filter.Eventually.of_forall hle_norm)]

/-- The factorial-weighted generalized binomial coefficients form a Gevrey series of order `1`. -/
theorem isGevreySeries_one_factorial_mul_binom_mul_binom (m : ℤ) :
    Asymptotics.IsGevreySeries 1 fun k : ℕ ↦
      (k.factorial : ℂ) * Ring.choose (-1 / 2 : ℂ) k *
        Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) := by
  rw [Asymptotics.isGevreySeries_iff]
  obtain ⟨_, _, C, hC, _, hup⟩ := exists_symmRealCoeff_bounds m
  refine ⟨C, hC, 1 / 4, by positivity, fun k ↦ ?_⟩
  rw [mul_assoc, binom_mul_binom_eq_symmRealCoeff_div, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num, Real.rpow_one]
  have := hup k; have : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
  exact (by gcongr : (k.factorial : ℝ) * (|symmRealCoeff m k| / 4 ^ k) ≤
    (k.factorial : ℝ) * (C / 4 ^ k)).trans_eq (by rw [one_div, inv_pow]; ring)

/-- Sharpness of Gevrey order `1`: the factorial-weighted generalized binomial coefficients are
not Gevrey of order `0`. -/
theorem not_isGevreySeries_zero_factorial_mul_binom_mul_binom (m : ℤ) :
    ¬ Asymptotics.IsGevreySeries 0 fun k : ℕ ↦
      (k.factorial : ℂ) * Ring.choose (-1 / 2 : ℂ) k *
        Ring.choose ((m : ℂ) + (k : ℂ) - 1 / 2) (2 * k) := by
  intro h0; obtain ⟨C, _, A, hA, hbound⟩ := Asymptotics.isGevreySeries_iff.mp h0
  apply not_summable_factorial_mul_binom_mul_binom m
    (w := ((2 * A)⁻¹ : ℝ)) (Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity)))
  rw [← summable_norm_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_geometric_two.mul_left C)
  have hb := hbound k; rw [Real.rpow_zero, mul_one] at hb
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * A))]
  exact (by gcongr : _ ≤ (C * A ^ k) * ((2 * A)⁻¹) ^ k).trans_eq
    (by rw [mul_assoc, ← mul_pow]; congr 2; field_simp [hA.ne'])

/-! ### 2. Analytic Continuation `symmGaussSlit` Across `ℂ \ [1, ∞)` -/

/-- Euler Beta integral continuation of `${}_2F_1(1/2, 1/2; 1; z)` to `ℂ \ [1, ∞)`. -/
noncomputable def symmGaussZero (z : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) *
    ∫ t in Set.Ioo (0 : ℝ) 1,
      (t : ℂ) ^ (-1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
        (1 - (t : ℂ) * z) ^ (-1 / 2 : ℂ)

/-- Unapplied unfolding equation for `symmGaussZero`. -/
theorem symmGaussZero_def :
    symmGaussZero = fun z : ℂ ↦
      (1 / (Real.pi : ℂ)) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (-1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
            (1 - (t : ℂ) * z) ^ (-1 / 2 : ℂ) := rfl

/-- Pointwise evaluation formula for `symmGaussZero`. -/
theorem symmGaussZero_apply (z : ℂ) :
    symmGaussZero z =
      (1 / (Real.pi : ℂ)) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (-1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
            (1 - (t : ℂ) * z) ^ (-1 / 2 : ℂ) := rfl

private lemma norm_cpow_ofReal_of_ne_zero {u : ℂ} (hu : u ≠ 0) (r : ℝ) :
    ‖u ^ (r : ℂ)‖ = ‖u‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hu, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hu)]

private lemma natCast_add_three_halves_ne_zero (M : ℕ) : ((M : ℂ) + 3 / 2) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; rw [Complex.add_re, Complex.natCast_re, Complex.zero_re,
    show (3 / 2 : ℂ).re = 3 / 2 by norm_num] at hre; linarith [Nat.cast_nonneg (α := ℝ) M]

private lemma one_add_natCast_ne_zero (k : ℕ) : (1 : ℂ) + (k : ℂ) ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.re h0; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma symmGaussZero_eq_ordinaryHypergeometric {z : ℂ} (hz : ‖z‖ < 1) :
    symmGaussZero z = ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) z := by
  rw [Complex.ordinaryHypergeometric_eq_gamma_mul_betaIntegral hz (by norm_num) (by norm_num),
    symmGaussZero_apply]
  congr 1
  · rw [Complex.Gamma_one, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
      show Complex.Gamma (1 / 2 : ℂ) = (Real.Gamma (1 / 2) : ℂ) by
        simpa using Complex.Gamma_ofReal (1 / 2), ← Complex.ofReal_mul, Real.Gamma_one_half_eq,
      Real.mul_self_sqrt Real.pi_nonneg]
  · refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
    rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num, show (1 : ℂ) - 1 / 2 - 1 = -1 / 2 by norm_num,
      show -(1 / 2 : ℂ) = -1 / 2 by norm_num]

private lemma exists_ball_slit_and_norm_ge {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    ∃ δ > 0, ∀ z ∈ Metric.ball z₀ δ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      1 - (t : ℂ) * z ∈ Complex.slitPlane ∧ δ ≤ ‖1 - (t : ℂ) * z‖ := by
  rw [Complex.mem_slitPlane_iff] at hz₀
  have hre_eq : ∀ (t : ℝ) (z : ℂ), (1 - (t : ℂ) * z).re =
      (1 - t) + t * (1 - z₀).re + t * (z₀ - z).re := fun _ _ ↦ by simp; ring
  have hpert : ∀ {δ t : ℝ} {z : ℂ}, 0 ≤ t → t ≤ 1 → ‖z - z₀‖ < δ →
      |t * (z₀ - z).re| ≤ δ ∧ |t * (z₀ - z).im| ≤ δ := fun {δ t z} ht0 ht1 hz ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg ht0]
    have hre1 : |(z₀ - z).re| ≤ ‖z - z₀‖ := by
      simpa [norm_sub_rev] using Complex.abs_re_le_norm (z₀ - z)
    have him1 : |(z₀ - z).im| ≤ ‖z - z₀‖ := by
      simpa [norm_sub_rev] using Complex.abs_im_le_norm (z₀ - z)
    exact ⟨by nlinarith [abs_nonneg (z₀ - z).re], by nlinarith [abs_nonneg (z₀ - z).im]⟩
  rcases hz₀ with hre | him
  · let δ : ℝ := min 1 (1 - z₀).re / 2
    have hδ : 0 < δ := half_pos (lt_min zero_lt_one hre)
    refine ⟨δ, hδ, fun z hz t ⟨ht0, ht1⟩ ↦ ?_⟩; rw [Metric.mem_ball, dist_eq_norm] at hz
    have hp := (hpert ht0 ht1 hz).1
    have hre_ge : δ ≤ (1 - (t : ℂ) * z).re := by
      rw [hre_eq]; dsimp only [δ] at hp ⊢
      nlinarith [min_le_left 1 (1 - z₀).re, min_le_right 1 (1 - z₀).re,
        neg_abs_le (t * (z₀ - z).re)]
    exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (hδ.trans_le hre_ge)),
      hre_ge.trans (Complex.re_le_norm _)⟩
  · let η : ℝ := |(1 - z₀).im|; let t₁ : ℝ := 1 / (2 * (1 + |(1 - z₀).re|))
    let δ : ℝ := min (1 / 4) (t₁ * η / 2)
    have hη : 0 < η := abs_pos.mpr him; have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ, fun z hz t ⟨ht0, ht1⟩ ↦ ?_⟩; rw [Metric.mem_ball, dist_eq_norm] at hz
    by_cases htt : t ≤ t₁
    · have h1 : t * (1 + |(1 - z₀).re|) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right htt (by positivity)).trans
          (le_of_eq (by dsimp only [t₁]; field_simp [(by positivity : 1 + |(1 - z₀).re| ≠ 0)]))
      have hre_ge : δ ≤ (1 - (t : ℂ) * z).re := by
        rw [hre_eq]; nlinarith [neg_abs_le (1 - z₀).re, neg_abs_le (t * (z₀ - z).re),
          (hpert ht0 ht1 hz).1, min_le_left (1 / 4) (t₁ * η / 2)]
      exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (hδ.trans_le hre_ge)),
        hre_ge.trans (Complex.re_le_norm _)⟩
    · push Not at htt
      have him_eq : (1 - (t : ℂ) * z).im = t * (1 - z₀).im + t * (z₀ - z).im := by simp; ring
      have hbase : t₁ * η ≤ |t * (1 - z₀).im| := by
        rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_right htt.le hη.le
      have htri := abs_sub_abs_le_abs_sub (t * (1 - z₀).im) (-(t * (z₀ - z).im))
      rw [abs_neg, sub_neg_eq_add, ← him_eq] at htri
      have him_ge : δ ≤ |(1 - (t : ℂ) * z).im| := by
        linarith [(hpert ht0 ht1 hz).2, min_le_right (1 / 4) (t₁ * η / 2)]
      exact ⟨Complex.mem_slitPlane_iff.mpr
          (Or.inr fun h0 ↦ by rw [h0, abs_zero] at him_ge; linarith),
        him_ge.trans (Complex.abs_im_le_norm _)⟩

private lemma integrableOn_betaHalfWeight :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ))
      (Set.Ioo (0 : ℝ) 1) volume :=
  (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
    ⟨by norm_num, by norm_num⟩ : IntegrableOn (fun t : ℝ ↦
      t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) (Set.Ioo 0 1) volume).congr_fun
    (fun _ _ ↦ by norm_num) measurableSet_Ioo

private lemma norm_eulerIntegrand_le {z : ℂ} {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hnorm : δ ≤ ‖1 - (t : ℂ) * z‖) (p q : ℝ)
    (hp : -1 / 2 ≤ p) (hq : q ≤ 0) :
    ‖(t : ℂ) ^ (p : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * (1 - (t : ℂ) * z) ^ (q : ℂ)‖ ≤
      δ ^ q * (t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ)) := by
  have hu_ne : 1 - (t : ℂ) * z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [norm_mul, norm_mul, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
    norm_cpow_ofReal_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne'),
    norm_cpow_ofReal_of_ne_zero (Complex.ofReal_ne_zero.mpr h1t.ne'),
    norm_cpow_ofReal_of_ne_zero hu_ne, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1, abs_of_pos h1t]
  have := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hp
  have := Real.rpow_le_rpow_of_nonpos hδ hnorm hq
  have := Real.rpow_nonneg h1t.le (-1 / 2 : ℝ); have := Real.rpow_nonneg ht.1.le (-1 / 2 : ℝ)
  have := Real.rpow_nonneg (norm_nonneg (1 - (t : ℂ) * z)) q
  exact (by gcongr : t ^ p * (1 - t) ^ (-1 / 2 : ℝ) * ‖1 - (t : ℂ) * z‖ ^ q ≤
    t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ) * δ ^ q).trans_eq (by ring)

private lemma hasDerivAt_symmGaussZero {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    HasDerivAt symmGaussZero
      ((1 / (2 * (Real.pi : ℂ))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
            (1 - (t : ℂ) * z₀) ^ (-3 / 2 : ℂ)) z₀ := by
  obtain ⟨δ, hδ, hsep⟩ := exists_ball_slit_and_norm_ge hz₀
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let F : ℂ → ℝ → ℂ := fun z t ↦
    (t : ℂ) ^ (-1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * (1 - (t : ℂ) * z) ^ (-1 / 2 : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (1 / 2 : ℂ) * (t : ℂ) ^ (1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
      (1 - (t : ℂ) * z) ^ (-3 / 2 : ℂ)
  have h_ae : ∀ᵐ t ∂μ, t ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hmeas_gen : ∀ (p q z : ℂ), z ∈ Metric.ball z₀ δ →
      AEStronglyMeasurable (fun t : ℝ ↦
        (t : ℂ) ^ p * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * (1 - (t : ℂ) * z) ^ q) μ :=
    fun p q z hz ↦ ContinuousOn.aestronglyMeasurable (continuousOn_of_forall_continuousAt
      fun t ht ↦ ((ContinuousAt.cpow (by fun_prop) continuousAt_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht.1)))).mul
        (ContinuousAt.cpow (by fun_prop) continuousAt_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using sub_pos.mpr ht.2))))).mul
        (ContinuousAt.cpow (by fun_prop) continuousAt_const (hsep z hz t ⟨ht.1.le, ht.2.le⟩).1))
      measurableSet_Ioo
  have hF_int : Integrable (F z₀) μ :=
    (integrableOn_betaHalfWeight.const_mul (δ ^ (-1 / 2 : ℝ))).mono'
      (hmeas_gen (-1 / 2) (-1 / 2) z₀ (Metric.mem_ball_self hδ)) (by
        filter_upwards [h_ae] with t ht
        simpa [F] using norm_eulerIntegrand_le hδ ht
          (hsep z₀ (Metric.mem_ball_self hδ) t ⟨ht.1.le, ht.2.le⟩).2 (-1 / 2) (-1 / 2)
          le_rfl (by norm_num))
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ δ,
      ‖F' z t‖ ≤ (1 / 2 * δ ^ (-3 / 2 : ℝ)) * (t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ)) := by
    filter_upwards [h_ae] with t ht z hz
    have hle := norm_eulerIntegrand_le hδ ht (hsep z hz t ⟨ht.1.le, ht.2.le⟩).2
      (1 / 2) (-3 / 2) (by norm_num) (by norm_num)
    rw [show F' z t = (1 / 2 : ℂ) * ((t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
        ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * (1 - (t : ℂ) * z) ^ ((-3 / 2 : ℝ) : ℂ)) by
      dsimp only [F']; push_cast; ring, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · t) (F' z t) z := by
    filter_upwards [h_ae] with t ht z hz
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (1 : ℂ)
    refine ((hlin.cpow_const (c := (-1 / 2 : ℂ)) (hsep z hz t ⟨ht.1.le, ht.2.le⟩).1).const_mul
      ((t : ℂ) ^ (-1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ))).congr_deriv ?_
    have hpow : (t : ℂ) ^ (-1 / 2 : ℂ) * (t : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
      rw [show (t : ℂ) ^ (-1 / 2 : ℂ) * (t : ℂ) = (t : ℂ) ^ (-1 / 2 : ℂ) * (t : ℂ) ^ (1 : ℂ) by
          rw [Complex.cpow_one],
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne')]
      congr 1; norm_num
    dsimp only [F']; rw [show (-1 / 2 : ℂ) - 1 = -3 / 2 by norm_num]
    linear_combination ((1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
      (1 - (t : ℂ) * z) ^ (-3 / 2 : ℂ)) * hpow
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) (hmeas_gen (-1 / 2) (-1 / 2))) hF_int
    (((hmeas_gen (1 / 2) (-3 / 2) z₀ (Metric.mem_ball_self hδ)).const_mul (1 / 2 : ℂ)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [F']; ring))
    h_bound (integrableOn_betaHalfWeight.const_mul (1 / 2 * δ ^ (-3 / 2 : ℝ))) h_diff).2
  refine (hint.const_mul (1 / (Real.pi : ℂ))).congr_deriv ?_
  change (1 / (Real.pi : ℂ)) * ∫ t in Set.Ioo (0 : ℝ) 1, F' z₀ t = _
  dsimp only [F']; simp_rw [mul_assoc (1 / 2 : ℂ), integral_const_mul (1 / 2 : ℂ)]; ring

private lemma isOpen_one_sub_slitPlane : IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

private lemma analyticOnNhd_symmGaussZero :
    AnalyticOnNhd ℂ symmGaussZero {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (hasDerivAt_symmGaussZero hz).differentiableAt.differentiableWithinAt)
    isOpen_one_sub_slitPlane

/-- Nonnegative-index analytic continuation of `${}_2F_1(1/2 - M, 1/2 + M; 1; z)` on
`ℂ \ [1, ∞)` defined from `symmGaussZero` via the contiguous derivative step (`M = 1`) and
the three-term Legendre recurrence (`M + 2`). -/
noncomputable def symmGaussNat : ℕ → ℂ → ℂ
  | 0, z => symmGaussZero z
  | 1, z => (1 - 2 * z) * symmGaussZero z + 4 * z * (1 - z) * deriv symmGaussZero z
  | M + 2, z =>
      (2 * ((M : ℂ) + 1) * (1 - 2 * z) * symmGaussNat (M + 1) z -
        ((M : ℂ) + 1 / 2) * symmGaussNat M z) / ((M : ℂ) + 3 / 2)

/-- Base case `M = 0` of `symmGaussNat`. -/
@[simp] theorem symmGaussNat_zero (z : ℂ) : symmGaussNat 0 z = symmGaussZero z := rfl

/-- First step `M = 1` of `symmGaussNat`. -/
theorem symmGaussNat_one (z : ℂ) :
    symmGaussNat 1 z = (1 - 2 * z) * symmGaussZero z + 4 * z * (1 - z) * deriv symmGaussZero z :=
  rfl

/-- Three-term Legendre recurrence step for `symmGaussNat`. -/
theorem symmGaussNat_add_two (M : ℕ) (z : ℂ) :
    symmGaussNat (M + 2) z =
      (2 * ((M : ℂ) + 1) * (1 - 2 * z) * symmGaussNat (M + 1) z -
        ((M : ℂ) + 1 / 2) * symmGaussNat M z) / ((M : ℂ) + 3 / 2) := rfl

/-- Canonical analytic continuation of `${}_2F_1(1/2 - m, 1/2 + m; 1; z)` (`m : ℤ`) to
`{z : ℂ | 1 - z ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`), symmetric under `m ↦ -m`. -/
noncomputable def symmGaussSlit (m : ℤ) (z : ℂ) : ℂ :=
  symmGaussNat m.natAbs z

/-- Unapplied unfolding equation for `symmGaussSlit`. -/
theorem symmGaussSlit_def : symmGaussSlit = fun (m : ℤ) (z : ℂ) ↦ symmGaussNat m.natAbs z := rfl

/-- Pointwise evaluation formula for `symmGaussSlit`. -/
theorem symmGaussSlit_apply (m : ℤ) (z : ℂ) : symmGaussSlit m z = symmGaussNat m.natAbs z := rfl

/-- Parameter-reflection symmetry `symmGaussSlit (-m) z = symmGaussSlit m z`. -/
@[simp, grind =]
theorem symmGaussSlit_neg (m : ℤ) (z : ℂ) : symmGaussSlit (-m) z = symmGaussSlit m z := by
  simp [symmGaussSlit]

/-- Evaluation at parameter `m = 0`: `symmGaussSlit 0 z = symmGaussZero z`. -/
@[simp] theorem symmGaussSlit_zero_left (z : ℂ) : symmGaussSlit 0 z = symmGaussZero z := rfl

/-- Three-term Legendre contiguous recurrence for `symmGaussSlit` at integer index `M ≥ 1`. -/
theorem symmGaussSlit_recurrence {M : ℕ} (hM : 1 ≤ M) (z : ℂ) :
    ((M : ℂ) + 1 / 2) * symmGaussSlit ((M + 1 : ℕ) : ℤ) z -
      2 * (M : ℂ) * (1 - 2 * z) * symmGaussSlit (M : ℤ) z +
        ((M : ℂ) - 1 / 2) * symmGaussSlit ((M - 1 : ℕ) : ℤ) z = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simp only [symmGaussSlit_apply, Int.natAbs_natCast, Nat.add_sub_cancel]
  rw [show k + 1 + 1 = k + 2 by omega, symmGaussNat_add_two,
    show ((k + 1 : ℕ) : ℂ) + 1 / 2 = (k : ℂ) + 3 / 2 by push_cast; ring,
    mul_div_cancel₀ _ (natCast_add_three_halves_ne_zero k)]; push_cast; ring

private lemma analyticOnNhd_symmGaussNat :
    ∀ M : ℕ, AnalyticOnNhd ℂ (symmGaussNat M) {z : ℂ | 1 - z ∈ Complex.slitPlane}
  | 0 => analyticOnNhd_symmGaussZero
  | 1 =>
    let h0 := analyticOnNhd_symmGaussZero
    let hd := (h0.differentiableOn.deriv isOpen_one_sub_slitPlane).analyticOnNhd
      isOpen_one_sub_slitPlane
    (((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul h0).add
      (((analyticOnNhd_const.mul analyticOnNhd_id).mul
        (analyticOnNhd_const.sub analyticOnNhd_id)).mul hd))
  | M + 2 => by
    simpa [symmGaussNat, div_eq_mul_inv] using
      (((analyticOnNhd_const.mul (analyticOnNhd_const.sub
        (analyticOnNhd_const.mul analyticOnNhd_id))).mul (analyticOnNhd_symmGaussNat (M + 1))).sub
          (analyticOnNhd_const.mul (analyticOnNhd_symmGaussNat M))).mul analyticOnNhd_const

/-- `symmGaussSlit m` is complex analytic on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_symmGaussSlit (m : ℤ) :
    AnalyticOnNhd ℂ (symmGaussSlit m) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  analyticOnNhd_symmGaussNat m.natAbs

/-- `symmGaussSlit m` is complex differentiable on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem differentiableOn_symmGaussSlit (m : ℤ) :
    DifferentiableOn ℂ (symmGaussSlit m) {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  (analyticOnNhd_symmGaussSlit m).differentiableOn

private lemma hasSum_shift_mul {f : ℕ → ℂ} {s z : ℂ} (h : HasSum (fun k ↦ f k * z ^ k) s) :
    HasSum (fun k ↦ (if k = 0 then 0 else f (k - 1)) * z ^ k) (z * s) := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one]; simp only [↓reduceIte, zero_mul, sub_zero]
  exact (h.mul_left z).congr_fun fun k ↦ by
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]; ring

private noncomputable def symmHalfProd (a : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ range (2 * n), (a + (n : ℂ) - 1 / 2 - (j : ℂ))

private lemma coeff_eq_symmHalfProd (a : ℂ) (n : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2 - a) (1 / 2 + a) (1 : ℂ) n =
      (-1 : ℂ) ^ n * symmHalfProd a n / ((n ! : ℂ) ^ 2) := by
  rw [symmHalfProd, prod_symm_half_eq, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_one_eq_factorial]
  set P := (ascPochhammer ℂ n).eval (1 / 2 - a); set Q := (ascPochhammer ℂ n).eval (1 / 2 + a)
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]; rw [hsq, mul_one]

private lemma symmHalfProd_shift (a : ℂ) (k : ℕ) :
    symmHalfProd (a - 1) (k + 1) =
      (a - (k : ℂ) - 3 / 2) * (a - (k : ℂ) - 1 / 2) * symmHalfProd a k ∧
    symmHalfProd a (k + 1) =
      (a - (k : ℂ) - 1 / 2) * (a + (k : ℂ) + 1 / 2) * symmHalfProd a k ∧
    symmHalfProd (a + 1) (k + 1) =
      (a + (k : ℂ) + 1 / 2) * (a + (k : ℂ) + 3 / 2) * symmHalfProd a k := by
  simp only [symmHalfProd]; refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * (k + 1) = 2 * k + 2 by omega, prod_range_succ, prod_range_succ,
      show ∏ j ∈ range (2 * k), (a - 1 + ((k + 1 : ℕ) : ℂ) - 1 / 2 - (j : ℂ)) =
        ∏ j ∈ range (2 * k), (a + (k : ℂ) - 1 / 2 - (j : ℂ)) from
        prod_congr rfl fun _ _ ↦ by push_cast; ring]; push_cast; ring
  · rw [show 2 * (k + 1) = 1 + (2 * k + 1) by omega, prod_range_add, prod_range_one,
      prod_range_succ, show ∏ j ∈ range (2 * k), (a + ((k + 1 : ℕ) : ℂ) - 1 / 2 -
        ((1 + j : ℕ) : ℂ)) = ∏ j ∈ range (2 * k), (a + (k : ℂ) - 1 / 2 - (j : ℂ)) from
        prod_congr rfl fun _ _ ↦ by push_cast; ring]; push_cast; ring
  · rw [show 2 * (k + 1) = 2 + 2 * k by omega, prod_range_add, show range 2 = {0, 1} by decide,
      prod_pair (by decide), show ∏ j ∈ range (2 * k), (a + 1 + ((k + 1 : ℕ) : ℂ) - 1 / 2 -
        ((2 + j : ℕ) : ℂ)) = ∏ j ∈ range (2 * k), (a + (k : ℂ) - 1 / 2 - (j : ℂ)) from
        prod_congr rfl fun _ _ ↦ by push_cast; ring]; push_cast; ring

private lemma ordinaryHypergeometric_symm_one_eq {z : ℂ} (hz : ‖z‖ < 1) :
    ordinaryHypergeometric (1 / 2 - (1 : ℂ)) (1 / 2 + (1 : ℂ)) (1 : ℂ) z =
      (1 - 2 * z) * ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) z +
        4 * z * (1 - z) *
          deriv (ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)) z := by
  let c0 : ℕ → ℂ := ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)
  let F0 : ℂ → ℂ := ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ)
  have hg0 : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun k : ℕ ↦ c0 k * w ^ k) (F0 w) :=
    fun _ hw ↦ hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) hw
  have hs0 := hg0 z hz; have hd1 := Complex.hasSum_iteratedDeriv_powerSeries zero_lt_one 1 hg0 hz
  rw [iteratedDeriv_one] at hd1
  have hs_zd : HasSum (fun k : ℕ ↦ (if k = 0 then (0 : ℂ) else (k : ℂ) * c0 k) * z ^ k)
      (z * deriv F0 z) :=
    (hasSum_shift_mul hd1).congr_fun fun k ↦ by rcases k with _ | k <;> simp
  have hrhs := (hs0.sub ((hasSum_shift_mul hs0).mul_left 2)).add
    ((hs_zd.sub (hasSum_shift_mul hs_zd)).mul_left 4)
  change _ = (1 - 2 * z) * F0 z + 4 * z * (1 - z) * deriv F0 z
  rw [show (1 - 2 * z) * F0 z + 4 * z * (1 - z) * deriv F0 z =
    (F0 z - 2 * (z * F0 z)) + 4 * (z * deriv F0 z - z * (z * deriv F0 z)) by ring]
  refine (hasSum_ordinaryHypergeometric (1 / 2 - (1 : ℂ)) (1 / 2 + (1 : ℂ)) (1 : ℂ) hz).unique
    (hrhs.congr_fun fun n ↦ ?_)
  rcases n with _ | k
  · simp [c0, ordinaryHypergeometricCoefficient]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsh := symmHalfProd_shift 0 k
    have hc0 : ∀ j, c0 j = (-1 : ℂ) ^ j * symmHalfProd 0 j / ((j ! : ℂ) ^ 2) := fun j ↦ by
      simpa [c0] using coeff_eq_symmHalfProd 0 j
    rw [show (if k = 0 then (0 : ℂ) else (k : ℂ) * c0 k) = (k : ℂ) * c0 k by
        split_ifs with h <;> simp [h],
      coeff_eq_symmHalfProd 1 (k + 1), hc0 k, hc0 (k + 1),
      show symmHalfProd 1 (k + 1) = ((k : ℂ) + 1 / 2) * ((k : ℂ) + 3 / 2) * symmHalfProd 0 k by
        simpa using hsh.2.2,
      show symmHalfProd 0 (k + 1) = -(((k : ℂ) + 1 / 2) ^ 2) * symmHalfProd 0 k by
        rw [hsh.2.1]; ring,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (-1 : ℂ)]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      show ((k : ℂ) + 1) ≠ 0 by simpa [add_comm] using one_add_natCast_ne_zero k]; ring

private lemma ordinaryHypergeometric_symm_recurrence (M : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ((M : ℂ) + 3 / 2) *
        ordinaryHypergeometric (1 / 2 - ((M + 2 : ℕ) : ℂ)) (1 / 2 + ((M + 2 : ℕ) : ℂ)) (1 : ℂ) z =
      2 * ((M : ℂ) + 1) * (1 - 2 * z) *
          ordinaryHypergeometric (1 / 2 - ((M + 1 : ℕ) : ℂ))
            (1 / 2 + ((M + 1 : ℕ) : ℂ)) (1 : ℂ) z -
        ((M : ℂ) + 1 / 2) *
          ordinaryHypergeometric (1 / 2 - (M : ℂ)) (1 / 2 + (M : ℂ)) (1 : ℂ) z := by
  have hsM := hasSum_ordinaryHypergeometric (1 / 2 - (M : ℂ)) (1 / 2 + (M : ℂ)) (1 : ℂ) hz
  have hsM1 := hasSum_ordinaryHypergeometric (1 / 2 - ((M + 1 : ℕ) : ℂ))
    (1 / 2 + ((M + 1 : ℕ) : ℂ)) (1 : ℂ) hz
  have hsM2 := hasSum_ordinaryHypergeometric (1 / 2 - ((M + 2 : ℕ) : ℂ))
    (1 / 2 + ((M + 2 : ℕ) : ℂ)) (1 : ℂ) hz
  have hrhs := ((hsM1.sub ((hasSum_shift_mul hsM1).mul_left 2)).mul_left
    (2 * ((M : ℂ) + 1))).sub (hsM.mul_left ((M : ℂ) + 1 / 2))
  let G1 := ordinaryHypergeometric (1 / 2 - ((M + 1 : ℕ) : ℂ))
    (1 / 2 + ((M + 1 : ℕ) : ℂ)) (1 : ℂ) z
  let G0 := ordinaryHypergeometric (1 / 2 - (M : ℂ)) (1 / 2 + (M : ℂ)) (1 : ℂ) z
  change _ = 2 * ((M : ℂ) + 1) * (1 - 2 * z) * G1 - ((M : ℂ) + 1 / 2) * G0
  rw [show 2 * ((M : ℂ) + 1) * (1 - 2 * z) * G1 - ((M : ℂ) + 1 / 2) * G0 =
      2 * ((M : ℂ) + 1) * (G1 - 2 * (z * G1)) - ((M : ℂ) + 1 / 2) * G0 by ring]
  refine (hsM2.mul_left ((M : ℂ) + 3 / 2)).unique (hrhs.congr_fun fun n ↦ ?_)
  rcases n with _ | k
  · simp only [↓reduceIte, pow_zero, mul_one, ordinaryHypergeometricCoefficient,
      Nat.factorial_zero, Nat.cast_one, inv_one, ascPochhammer_zero, Polynomial.eval_one]; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let a : ℂ := ((M + 1 : ℕ) : ℂ)
    obtain ⟨hsh_sub, hsh_same, hsh_add⟩ := symmHalfProd_shift a k
    rw [show (M : ℂ) = a - 1 by simp [a], show ((M + 2 : ℕ) : ℂ) = a + 1 by simp [a]; ring]
    change ((a - 1) + 3 / 2) * (ordinaryHypergeometricCoefficient (1 / 2 - (a + 1))
        (1 / 2 + (a + 1)) 1 (k + 1) * z ^ (k + 1)) = _
    rw [coeff_eq_symmHalfProd (a - 1) (k + 1), coeff_eq_symmHalfProd a k,
      coeff_eq_symmHalfProd a (k + 1), coeff_eq_symmHalfProd (a + 1) (k + 1), hsh_sub, hsh_same,
      hsh_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (-1 : ℂ)]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      show ((k : ℂ) + 1) ≠ 0 by simpa [add_comm] using one_add_natCast_ne_zero k]; ring

private lemma symmGaussNat_eq_ordinaryHypergeometric :
    ∀ (M : ℕ) {z : ℂ}, ‖z‖ < 1 →
      symmGaussNat M z =
        ordinaryHypergeometric (1 / 2 - (M : ℂ)) (1 / 2 + (M : ℂ)) (1 : ℂ) z
  | 0, _, hz => by simpa using symmGaussZero_eq_ordinaryHypergeometric hz
  | 1, z, hz => by
    have hball : symmGaussZero =ᶠ[𝓝 z]
        ordinaryHypergeometric (1 / 2 : ℂ) (1 / 2 : ℂ) (1 : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hz :
        z ∈ Metric.ball 0 1)] with w hw
      exact symmGaussZero_eq_ordinaryHypergeometric (by simpa [Metric.mem_ball] using hw)
    rw [symmGaussNat_one, symmGaussZero_eq_ordinaryHypergeometric hz, hball.deriv_eq,
      Nat.cast_one, ordinaryHypergeometric_symm_one_eq hz]
  | M + 2, z, hz => by
    rw [symmGaussNat_add_two, symmGaussNat_eq_ordinaryHypergeometric M hz,
      symmGaussNat_eq_ordinaryHypergeometric (M + 1) hz,
      ← ordinaryHypergeometric_symm_recurrence M hz,
      mul_div_cancel_left₀ _ (natCast_add_three_halves_ne_zero M)]

private lemma ordinaryHypergeometric_symm_natAbs (m : ℤ) (z : ℂ) :
    ordinaryHypergeometric (1 / 2 - (m.natAbs : ℂ)) (1 / 2 + (m.natAbs : ℂ)) (1 : ℂ) z =
      ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) z := by
  rcases Int.natAbs_eq m with hm | hm
  · conv_rhs => rw [hm]
    simp
  · conv_rhs => rw [hm]
    rw [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add,
      show 1 / 2 + -(m.natAbs : ℂ) = 1 / 2 - (m.natAbs : ℂ) by ring]
    exact ordinaryHypergeometric_symm _ _ _ _

/-- On the open unit disk `‖z‖ < 1`, `symmGaussSlit m z` agrees with
`ordinaryHypergeometric (1 / 2 - m) (1 / 2 + m) 1 z`. -/
theorem symmGaussSlit_eq_ordinaryHypergeometric (m : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    symmGaussSlit m z =
      ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) z := by
  rw [symmGaussSlit_apply, symmGaussNat_eq_ordinaryHypergeometric m.natAbs hz,
    ordinaryHypergeometric_symm_natAbs]

/-- Normalization at the origin `z = 0`: `symmGaussSlit m 0 = 1`. -/
@[simp, grind =]
theorem symmGaussSlit_zero_right (m : ℤ) : symmGaussSlit m 0 = 1 := by
  rw [symmGaussSlit_eq_ordinaryHypergeometric m (by norm_num), ordinaryHypergeometric_zero]

/-! ### 3. Global Hypergeometric ODE and Sectorial / Ray Polynomial Growth -/

private lemma starConvex_one_sub_slitPlane :
    StarConvex ℝ (0 : ℂ) {z : ℂ | 1 - z ∈ Complex.slitPlane} := by
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add, Set.mem_ofPred_eq] at hz ⊢
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  rw [show 1 - b • z = (a : ℂ) + (b : ℂ) * (1 - z) by
    rw [Complex.real_smul]; linear_combination -habC]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · left; simp [show a = 1 by linarith]
  · rcases hz with hre | him
    · left; rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
    · right; rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]; exact mul_ne_zero hb_pos.ne' him

/-- `symmGaussSlit m` satisfies the Gauss hypergeometric differential equation globally on
`{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem symmGaussSlit_ode (m : ℤ) {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    z * (1 - z) * deriv (deriv (symmGaussSlit m)) z +
      (1 - 2 * z) * deriv (symmGaussSlit m) z -
        (1 / 4 - (m : ℂ) ^ 2) * symmGaussSlit m z = 0 := by
  let U : Set ℂ := {w : ℂ | 1 - w ∈ Complex.slitPlane}
  let g : ℂ → ℂ := fun w ↦
    w * (1 - w) * deriv (deriv (symmGaussSlit m)) w +
      (1 - 2 * w) * deriv (symmGaussSlit m) w - (1 / 4 - (m : ℂ) ^ 2) * symmGaussSlit m w
  have hf := analyticOnNhd_symmGaussSlit m
  have hd1 := (hf.differentiableOn.deriv isOpen_one_sub_slitPlane).analyticOnNhd
    isOpen_one_sub_slitPlane
  have hd2 := (hd1.differentiableOn.deriv isOpen_one_sub_slitPlane).analyticOnNhd
    isOpen_one_sub_slitPlane
  have hg_an : AnalyticOnNhd ℂ g U :=
    (((analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul hd2).add
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul hd1)).sub
      (analyticOnNhd_const.mul hf)
  have h0U : (0 : ℂ) ∈ U := by simp [U, Complex.mem_slitPlane_iff]
  have hev : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 zero_lt_one
    have hfeq : symmGaussSlit m =ᶠ[𝓝 (0 : ℂ)]
        ordinaryHypergeometric (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ)) (1 : ℂ) := by
      filter_upwards [hball] with w hw
      exact symmGaussSlit_eq_ordinaryHypergeometric m (by simpa using hw)
    filter_upwards [hball, hfeq, hfeq.deriv, hfeq.deriv.deriv] with w hw h0 h1 h2
    dsimp only [g, Pi.zero_apply]; rw [h0, h1, h2]
    linear_combination ordinaryHypergeometric_ode (1 / 2 - (m : ℂ)) (1 / 2 + (m : ℂ))
      (c := (1 : ℂ)) one_add_natCast_ne_zero (by simpa using hw)
  exact hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (starConvex_one_sub_slitPlane.isPathConnected h0U).isConnected.isPreconnected
    h0U (hev.filter_mono nhdsWithin_le_nhds).frequently hz

/-- Characterization of closed rays `t ↦ t * u` (`t ≥ 0`) avoiding the branch cut `[1, ∞)`. -/
theorem forall_one_sub_mul_mem_slitPlane_iff (u : ℂ) :
    (∀ t : ℝ, 0 ≤ t → 1 - (t : ℂ) * u ∈ Complex.slitPlane) ↔ u.re ≤ 0 ∨ u.im ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hu t ht ↦ ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨hre_pos, him_eq⟩ := hnot
    have hslit := h (u.re)⁻¹ (inv_nonneg.mpr hre_pos.le)
    rw [show 1 - (((u.re)⁻¹ : ℝ) : ℂ) * u = 0 from
      Complex.ext (by simp [him_eq, inv_mul_cancel₀ hre_pos.ne']) (by simp [him_eq])] at hslit
    exact Complex.slitPlane_ne_zero hslit rfl
  · rw [Complex.mem_slitPlane_iff]; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · left; simp
    · rcases hu with hre | him
      · left; simp; nlinarith
      · right; rw [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero ht_pos.ne' him)

private lemma exists_ray_slit_dist_pos {u : ℂ} (hu : u.re ≤ 0 ∨ u.im ≠ 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → δ ≤ ‖1 - (r : ℂ) * u‖ := by
  rcases hu with hre | him
  · exact ⟨1, zero_lt_one, fun r hr ↦
      (by simp; nlinarith : (1 : ℝ) ≤ (1 - (r : ℂ) * u).re).trans (Complex.re_le_norm _)⟩
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ him (by simp [h0])
    refine ⟨|u.im| / ‖u‖, div_pos (abs_pos.mpr him) hnorm_pos, fun r _ ↦ ?_⟩
    have hsq : (|u.im| / ‖u‖) ^ 2 ≤ ‖1 - (r : ℂ) * u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow, sq_abs, div_le_iff₀ (by positivity),
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
        add_zero, zero_sub]
      nlinarith [sq_nonneg (r * (u.re * u.re + u.im * u.im) - u.re)]
    nlinarith [norm_nonneg (1 - (r : ℂ) * u)]

private lemma exists_norm_symmGaussNat_ray_le {u : ℂ} (hu : u.re ≤ 0 ∨ u.im ≠ 0) :
    ∀ M : ℕ, ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖symmGaussNat M ((t : ℂ) * u)‖ ≤ C * (1 + t) ^ (M + 1) := by
  obtain ⟨δ, hδ, hdist⟩ := exists_ray_slit_dist_pos hu
  let I₀ : ℝ := ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (-1 / 2 : ℝ) * (1 - s) ^ (-1 / 2 : ℝ)
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioo fun s hs ↦
    mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  let B₀ : ℝ := 1 + (1 / Real.pi) * δ ^ (-1 / 2 : ℝ) * I₀
  let B₁ : ℝ := 1 + (1 / (2 * Real.pi)) * δ ^ (-3 / 2 : ℝ) * I₀
  have hB₀_pos : 0 < B₀ := by have := Real.rpow_nonneg hδ.le (-1 / 2 : ℝ); positivity
  have hB₁_pos : 0 < B₁ := by have := Real.rpow_nonneg hδ.le (-3 / 2 : ℝ); positivity
  have hint_ray : ∀ (p q : ℝ) (_ : -1 / 2 ≤ p) (_ : q ≤ 0) (t : ℝ), 0 ≤ t →
      ‖∫ s in Set.Ioo (0 : ℝ) 1, (s : ℂ) ^ (p : ℂ) * ((1 - s : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
          (1 - (s : ℂ) * ((t : ℂ) * u)) ^ (q : ℂ)‖ ≤ δ ^ q * I₀ := fun p q hp hq t ht ↦
    (norm_integral_le_of_norm_le (integrableOn_betaHalfWeight.const_mul (δ ^ q)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact norm_eulerIntegrand_le hδ hs
        (by simpa [mul_assoc, Complex.ofReal_mul] using hdist (s * t) (mul_nonneg hs.1.le ht))
        p q hp hq)).trans_eq (integral_const_mul _ _)
  have hzero_bd : ∀ t : ℝ, 0 ≤ t → ‖symmGaussZero ((t : ℂ) * u)‖ ≤ B₀ := fun t ht ↦ by
    rw [symmGaussZero_apply, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, ← one_div]
    have h1 := hint_ray (-1 / 2) (-1 / 2) le_rfl (by norm_num) t ht
    rw [show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by norm_num] at h1; dsimp only [B₀]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
  have hderiv_bd : ∀ t : ℝ, 0 ≤ t → ‖deriv symmGaussZero ((t : ℂ) * u)‖ ≤ B₁ := fun t ht ↦ by
    rw [(hasDerivAt_symmGaussZero ((forall_one_sub_mul_mem_slitPlane_iff u).mpr hu t ht)).deriv,
      norm_mul, one_div, norm_inv, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← one_div]
    have h1 := hint_ray (1 / 2) (-3 / 2) (by norm_num) (by norm_num) t ht
    rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num,
      show ((-3 / 2 : ℝ) : ℂ) = -3 / 2 by norm_num] at h1; dsimp only [B₁]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  have h12_bd : ∀ t : ℝ, 0 ≤ t →
      ‖1 - 2 * ((t : ℂ) * u)‖ ≤ (1 + 2 * ‖u‖) * (1 + t) := fun t ht ↦ by
    have h := norm_sub_le (1 : ℂ) (2 * ((t : ℂ) * u))
    rw [norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht] at h; nlinarith [norm_nonneg u]
  let Q (M : ℕ) : Prop :=
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ‖symmGaussNat M ((t : ℂ) * u)‖ ≤ C * (1 + t) ^ (M + 1)
  have hind : ∀ M : ℕ, Q M ∧ Q (M + 1) := by
    intro M; induction M with
    | zero =>
      refine ⟨⟨B₀, hB₀_pos, fun t ht ↦ by
          rw [symmGaussNat_zero, pow_one]; nlinarith [hzero_bd t ht]⟩,
        ⟨(1 + 2 * ‖u‖) * B₀ + 4 * (1 + ‖u‖) ^ 2 * B₁, by positivity, fun t ht ↦ ?_⟩⟩
      rw [symmGaussNat_one]
      have hzn : ‖(t : ℂ) * u‖ = t * ‖u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
      have h1z : ‖1 - (t : ℂ) * u‖ ≤ (1 + ‖u‖) * (1 + t) := by
        have h := norm_sub_le (1 : ℂ) ((t : ℂ) * u); rw [norm_one, hzn] at h
        nlinarith [norm_nonneg u]
      have hzle : ‖(t : ℂ) * u‖ ≤ (1 + ‖u‖) * (1 + t) := by rw [hzn]; nlinarith [norm_nonneg u]
      have hsq : 1 + t ≤ (1 + t) ^ 2 := by nlinarith
      have := h12_bd t ht; have := hzero_bd t ht; have := hderiv_bd t ht
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      calc _ ≤ (1 + 2 * ‖u‖) * (1 + t) * B₀ +
              4 * ((1 + ‖u‖) * (1 + t)) * ((1 + ‖u‖) * (1 + t)) * B₁ := by gcongr
        _ = ((1 + 2 * ‖u‖) * B₀) * (1 + t) + 4 * (1 + ‖u‖) ^ 2 * B₁ * (1 + t) ^ 2 := by ring
        _ ≤ ((1 + 2 * ‖u‖) * B₀) * (1 + t) ^ 2 + 4 * (1 + ‖u‖) ^ 2 * B₁ * (1 + t) ^ 2 := by gcongr
        _ = _ := by ring
    | succ M ih =>
      obtain ⟨⟨CM, hCM_pos, hCM⟩, ⟨CM1, hCM1_pos, hCM1⟩⟩ := ih
      refine ⟨⟨CM1, hCM1_pos, hCM1⟩,
        ⟨(2 * ((M : ℝ) + 1) * (1 + 2 * ‖u‖) * CM1 + ((M : ℝ) + 1 / 2) * CM) / ((M : ℝ) + 3 / 2),
          by positivity, fun t ht ↦ ?_⟩⟩
      have hnormR : ∀ x : ℝ, 0 < x → ‖(x : ℂ)‖ = x := fun x hx ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      rw [symmGaussNat_add_two, norm_div,
        show ((M : ℂ) + 3 / 2) = (((M : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
        hnormR _ (by positivity), div_le_iff₀ (by positivity)]
      have ht_pow : (1 + t) ^ (M + 1) ≤ (1 + t) ^ (M + 3) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have := h12_bd t ht; have := hCM1 t ht; have := hCM t ht
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul (a := ((M : ℂ) + 1 / 2)),
        show 2 * ((M : ℂ) + 1) = ((2 * ((M : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
        show ((M : ℂ) + 1 / 2) = (((M : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        hnormR _ (by positivity), hnormR _ (by positivity)]
      calc _ ≤ 2 * ((M : ℝ) + 1) * ((1 + 2 * ‖u‖) * (1 + t)) * (CM1 * (1 + t) ^ (M + 2)) +
              ((M : ℝ) + 1 / 2) * (CM * (1 + t) ^ (M + 1)) := by gcongr
        _ ≤ 2 * ((M : ℝ) + 1) * ((1 + 2 * ‖u‖) * (1 + t)) * (CM1 * (1 + t) ^ (M + 2)) +
              ((M : ℝ) + 1 / 2) * (CM * (1 + t) ^ (M + 3)) := by gcongr
        _ = _ := by
            rw [show M + 1 + 1 + 1 = M + 3 by omega,
              show (1 + t) ^ (M + 3) = (1 + t) ^ (M + 2) * (1 + t) by
                rw [show M + 3 = (M + 2) + 1 by omega, pow_succ],
              mul_right_comm _ ((1 + t) ^ (M + 2) * (1 + t)) ((M : ℝ) + 3 / 2),
              div_mul_cancel₀ _ (by positivity)]
            ring
  exact fun M ↦ (hind M).1

/-- Polynomial growth of `symmGaussSlit m` along any closed ray `t ↦ t * u` (`t ≥ 0`) with
`u.re ≤ 0 ∨ u.im ≠ 0` (avoiding `[1, ∞)`). -/
theorem exists_norm_symmGaussSlit_ray_le (m : ℤ) {u : ℂ} (hu : u.re ≤ 0 ∨ u.im ≠ 0) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖symmGaussSlit m ((t : ℂ) * u)‖ ≤ C * (1 + t) ^ (m.natAbs + 1) :=
  exists_norm_symmGaussNat_ray_le hu m.natAbs

/-- Polynomial growth of `symmGaussSlit m` along any closed ray `t ↦ t * u` (`t ≥ 0`) lying
inside `{z : ℂ | 1 - z ∈ Complex.slitPlane}`. -/
theorem exists_norm_symmGaussSlit_ray_le_of_mem_slitPlane (m : ℤ) {u : ℂ}
    (hu : ∀ t : ℝ, 0 ≤ t → 1 - (t : ℂ) * u ∈ Complex.slitPlane) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖symmGaussSlit m ((t : ℂ) * u)‖ ≤ C * (1 + t) ^ (m.natAbs + 1) :=
  exists_norm_symmGaussSlit_ray_le m ((forall_one_sub_mul_mem_slitPlane_iff u).mp hu)

/-! ### 4. Concrete Witnesses -/

/-- Concrete witness for the generalized binomial coefficient identity at `m = 1, k = 1`:
`Ring.choose (-1/2) 1 * Ring.choose (3/2) 2 * 4 = -3/4`. -/
theorem binom_neg_half_mul_binom_witness :
    Ring.choose (-1 / 2 : ℂ) 1 * Ring.choose ((1 : ℂ) + (1 : ℂ) - 1 / 2) 2 * (4 : ℂ) ^ 1 =
      -(3 / 4 : ℂ) := by
  have h := binom_neg_half_mul_binom_eq_coeff 1 1
  simp only [Int.cast_one, Nat.cast_one, mul_one, ordinaryHypergeometricCoefficient,
    Nat.factorial_one, ascPochhammer_one, Polynomial.eval_X] at h
  rw [h]; norm_num

/-- Concrete witness for the slit-plane analytic continuation at `m = 1`, `z = -1`:
`1 - (-1) ∈ Complex.slitPlane` and `symmGaussSlit 1` satisfies the Gauss ODE at `-1`. -/
theorem symmGaussSlit_ode_witness :
    1 - (-1 : ℂ) ∈ Complex.slitPlane ∧
      (-1 : ℂ) * (1 - (-1 : ℂ)) * deriv (deriv (symmGaussSlit 1)) (-1) +
        (1 - 2 * (-1 : ℂ)) * deriv (symmGaussSlit 1) (-1) -
          (1 / 4 - (1 : ℂ) ^ 2) * symmGaussSlit 1 (-1) = 0 := by
  have hslit : 1 - (-1 : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  exact ⟨hslit, by simpa using symmGaussSlit_ode 1 hslit⟩

end Hypergeometric
