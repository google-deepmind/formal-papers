module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Meixner–Pollaczek Polynomials

This module defines the classical Meixner–Pollaczek polynomials
`Polynomial.meixnerPollaczek lam phi n` in `ℂ[X]` via their pole-free binomial–Pochhammer
expansion valid for all complex parameters `lam phi : ℂ`:
$$P_n^{(\lambda)}(X; \phi) = \frac{e^{i n \phi}}{n!} \sum_{k=0}^n \binom{n}{k} (-1)^k
  (2\lambda + k)_{n - k} (\lambda + i X)_k (1 - e^{-2 i \phi})^k,$$
establishes their low-degree formulas, exact degree and leading coefficient when `sin phi ≠ 0`,
reflection symmetries, real-valuedness for real arguments and parameters, the terminating and
ordinary hypergeometric `${}_2F_1$` representations whenever `(2 * lam)_n ≠ 0`, the Koekoek–
Lesky–Swarttouw three-term recurrence (with sequence uniqueness) via the formal power-series
generating function, and closed-form evaluations at `± i * lam`.

## Main declarations

* `Polynomial.meixnerPollaczek`, `Polynomial.meixnerPollaczek_def`,
  `Polynomial.meixnerPollaczek_zero`, `Polynomial.meixnerPollaczek_one`,
  `Polynomial.meixnerPollaczek_two`, `Polynomial.eval_meixnerPollaczek`.
* `Polynomial.degree_meixnerPollaczek_le`, `Polynomial.natDegree_meixnerPollaczek_le`,
  `Polynomial.coeff_meixnerPollaczek_self`, `Polynomial.degree_meixnerPollaczek`,
  `Polynomial.natDegree_meixnerPollaczek`, `Polynomial.leadingCoeff_meixnerPollaczek`.
* `Polynomial.meixnerPollaczek_comp_neg_X`, `Polynomial.meixnerPollaczek_comp_neg_X_pi_sub`,
  `Polynomial.conj_eval_meixnerPollaczek`, `Polynomial.im_eval_meixnerPollaczek_eq_zero`.
* `Polynomial.eval_meixnerPollaczek_eq_terminatingGeneralized`,
  `Polynomial.eval_meixnerPollaczek_eq_ordinaryHypergeometric`.
* `Polynomial.meixnerPollaczek_add_two`, `Polynomial.meixnerPollaczek_succ_of_one_le`,
  `Polynomial.eval_meixnerPollaczek_add_two`, `Polynomial.eval_meixnerPollaczek_recurrence`,
  `Polynomial.eq_mul_eval_meixnerPollaczek_of_recurrence`,
  `Polynomial.eval_meixnerPollaczek_I_mul_self`,
  `Polynomial.eval_meixnerPollaczek_neg_I_mul_self`.

## References

* Gabriel López Garza, *Applications of Laguerre transform to solve Schr\"{o}dinger-type
  equations and Differential Equations of order four*, arXiv:2308.02428 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Private Pochhammer, Trigonometric, and Polynomial Helpers -/

private lemma ascPochhammer_eval_neg_natCast_eq {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_add_split {R : Type*} [CommSemiring R] (w : R) {k n : ℕ}
    (hk : k ≤ n) :
    (ascPochhammer R k).eval w * (ascPochhammer R (n - k)).eval (w + (k : R)) =
      (ascPochhammer R n).eval w := by
  have h := congrArg (eval w) (ascPochhammer_mul R k (n - k))
  rw [Nat.add_sub_of_le hk, eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h
  exact h

private lemma natDegree_C_add_C_I_mul_X (lam : ℂ) :
    (C lam + C Complex.I * X).natDegree = 1 := by
  rw [add_comm, natDegree_add_C, natDegree_C_mul_X Complex.I Complex.I_ne_zero]

private lemma leadingCoeff_C_add_C_I_mul_X (lam : ℂ) :
    (C lam + C Complex.I * X).leadingCoeff = Complex.I := by
  rw [leadingCoeff, natDegree_C_add_C_I_mul_X, coeff_add, coeff_C,
    ite_eq_right Nat.one_ne_zero, zero_add, coeff_C_mul, coeff_X_one, mul_one]

private lemma natDegree_ascPochhammer_comp_I_mul_X (lam : ℂ) (k : ℕ) :
    ((ascPochhammer ℂ k).comp (C lam + C Complex.I * X)).natDegree = k := by
  rw [natDegree_comp, ascPochhammer_natDegree, natDegree_C_add_C_I_mul_X, mul_one]

private lemma leadingCoeff_ascPochhammer_comp_I_mul_X (lam : ℂ) (k : ℕ) :
    ((ascPochhammer ℂ k).comp (C lam + C Complex.I * X)).leadingCoeff = Complex.I ^ k := by
  have hdeg : (C lam + C Complex.I * X).natDegree ≠ 0 := by
    rw [natDegree_C_add_C_I_mul_X]; exact Nat.one_ne_zero
  rw [leadingCoeff_comp hdeg, (monic_ascPochhammer ℂ k).leadingCoeff, one_mul,
    leadingCoeff_C_add_C_I_mul_X, ascPochhammer_natDegree]

private lemma degree_ascPochhammer_comp_I_mul_X (lam : ℂ) (k : ℕ) :
    ((ascPochhammer ℂ k).comp (C lam + C Complex.I * X)).degree = k := by
  have hne : (ascPochhammer ℂ k).comp (C lam + C Complex.I * X) ≠ 0 := by
    intro h0
    have hlc := leadingCoeff_ascPochhammer_comp_I_mul_X lam k
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero k Complex.I_ne_zero hlc.symm
  rw [degree_eq_natDegree hne, natDegree_ascPochhammer_comp_I_mul_X]

private lemma exp_I_add_exp_neg_I (phi : ℂ) :
    Complex.exp (Complex.I * phi) + Complex.exp (-Complex.I * phi) = 2 * Complex.cos phi := by
  have hcos := Complex.two_cos phi
  rw [show Complex.I * phi = phi * Complex.I by ring,
    show -Complex.I * phi = -phi * Complex.I by ring]
  exact hcos.symm

private lemma exp_I_sub_exp_neg_I (phi : ℂ) :
    Complex.exp (Complex.I * phi) - Complex.exp (-Complex.I * phi) =
      2 * Complex.I * Complex.sin phi := by
  rw [show Complex.I * phi = phi * Complex.I by ring,
    show -Complex.I * phi = -phi * Complex.I by ring]
  calc Complex.exp (phi * Complex.I) - Complex.exp (-phi * Complex.I)
      = (Complex.exp (-phi * Complex.I) - Complex.exp (phi * Complex.I)) *
          (Complex.I * Complex.I) := by
        rw [Complex.I_mul_I]; ring
    _ = ((Complex.exp (-phi * Complex.I) - Complex.exp (phi * Complex.I)) * Complex.I) *
          Complex.I := by ring
    _ = 2 * Complex.sin phi * Complex.I := by rw [← Complex.two_sin]
    _ = 2 * Complex.I * Complex.sin phi := by ring

private lemma exp_I_mul_one_sub_exp_neg_two_mul_I (phi : ℂ) :
    Complex.exp (Complex.I * phi) * (1 - Complex.exp (-2 * Complex.I * phi)) =
      2 * Complex.I * Complex.sin phi := by
  have h1 : Complex.exp (Complex.I * phi) * (1 - Complex.exp (-2 * Complex.I * phi)) =
      Complex.exp (Complex.I * phi) - Complex.exp (-Complex.I * phi) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  rw [h1, exp_I_sub_exp_neg_I]

/-! ### Section 1: Definition, Low Degrees, and Evaluations -/

/-- The `n`-th Meixner–Pollaczek polynomial $P_n^{(\lambda)}(X; \phi) \in \mathbb{C}[X]$ defined
in pole-free polynomial form for all complex parameters `lam phi : ℂ`. -/
@[expose] noncomputable def meixnerPollaczek (lam phi : ℂ) (n : ℕ) : ℂ[X] :=
  C (Complex.exp (Complex.I * (n : ℂ) * phi) / (n ! : ℂ)) *
    ∑ k ∈ range (n + 1),
      C ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - k)).eval (2 * lam + (k : ℂ)) *
          (1 - Complex.exp (-2 * Complex.I * phi)) ^ k) *
        (ascPochhammer ℂ k).comp (C lam + C Complex.I * X)

/-- Definitional expansion of `Polynomial.meixnerPollaczek`. -/
theorem meixnerPollaczek_def (lam phi : ℂ) (n : ℕ) :
    meixnerPollaczek lam phi n =
      C (Complex.exp (Complex.I * (n : ℂ) * phi) / (n ! : ℂ)) *
        ∑ k ∈ range (n + 1),
          C ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
              (ascPochhammer ℂ (n - k)).eval (2 * lam + (k : ℂ)) *
              (1 - Complex.exp (-2 * Complex.I * phi)) ^ k) *
            (ascPochhammer ℂ k).comp (C lam + C Complex.I * X) :=
  rfl

/-- The degree-`0` Meixner–Pollaczek polynomial is `1`. -/
@[simp, grind =]
theorem meixnerPollaczek_zero (lam phi : ℂ) : meixnerPollaczek lam phi 0 = 1 := by
  rw [meixnerPollaczek_def, range_one, sum_singleton]
  simp

/-- The degree-`1` Meixner–Pollaczek polynomial is `2 * lam * cos phi + 2 * sin phi * X`. -/
theorem meixnerPollaczek_one (lam phi : ℂ) :
    meixnerPollaczek lam phi 1 =
      C (2 * lam * Complex.cos phi) + C (2 * Complex.sin phi) * X := by
  apply Polynomial.funext
  intro z
  rw [meixnerPollaczek_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.cast_zero, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, Nat.factorial_one, div_one, ascPochhammer_zero,
    ascPochhammer_one, eval_one, eval_X, one_comp, X_comp, add_zero, mul_one, one_mul,
    eval_add, eval_mul, eval_C]
  have hcos : Complex.exp (Complex.I * phi) * (2 - (1 - Complex.exp (-2 * Complex.I * phi))) =
      2 * Complex.cos phi := by
    have hmul : Complex.exp (Complex.I * phi) * (1 + Complex.exp (-2 * Complex.I * phi)) =
        Complex.exp (Complex.I * phi) + Complex.exp (-Complex.I * phi) := by
      rw [mul_add, mul_one, ← Complex.exp_add]
      congr 2; ring
    calc Complex.exp (Complex.I * phi) * (2 - (1 - Complex.exp (-2 * Complex.I * phi)))
        = Complex.exp (Complex.I * phi) * (1 + Complex.exp (-2 * Complex.I * phi)) := by ring
      _ = Complex.exp (Complex.I * phi) + Complex.exp (-Complex.I * phi) := hmul
      _ = 2 * Complex.cos phi := exp_I_add_exp_neg_I phi
  have hsin := exp_I_mul_one_sub_exp_neg_two_mul_I phi
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination lam * hcos - z * Complex.I * hsin - (2 * z * Complex.sin phi) * hI2

/-- Pointwise evaluation formula for `meixnerPollaczek lam phi n`. -/
theorem eval_meixnerPollaczek (lam phi z : ℂ) (n : ℕ) :
    (meixnerPollaczek lam phi n).eval z =
      (Complex.exp (Complex.I * (n : ℂ) * phi) / (n ! : ℂ)) *
        ∑ k ∈ range (n + 1),
          (n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ (n - k)).eval (2 * lam + (k : ℂ)) *
            (1 - Complex.exp (-2 * Complex.I * phi)) ^ k *
            (ascPochhammer ℂ k).eval (lam + Complex.I * z) := by
  rw [meixnerPollaczek_def, eval_mul, eval_C]
  congr 1
  rw [← coe_evalRingHom, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C, eval_C, eval_X]

/-! ### Section 2: Degree Bounds and Leading Coefficient -/

/-- The degree of `meixnerPollaczek lam phi n` is at most `n`. -/
theorem degree_meixnerPollaczek_le (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczek lam phi n).degree ≤ n := by
  rw [meixnerPollaczek_def]
  have hsum :
      (∑ k ∈ range (n + 1),
        C ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ (n - k)).eval (2 * lam + (k : ℂ)) *
            (1 - Complex.exp (-2 * Complex.I * phi)) ^ k) *
          (ascPochhammer ℂ k).comp (C lam + C Complex.I * X)).degree ≤ (n : WithBot ℕ) := by
    refine (degree_sum_le (range (n + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    refine (degree_mul_le _ _).trans ?_
    rw [degree_ascPochhammer_comp_I_mul_X]
    exact (add_le_add degree_C_le le_rfl).trans (by simpa using WithBot.coe_le_coe.mpr hkn)
  exact (degree_mul_le _ _).trans ((add_le_add degree_C_le hsum).trans (by simp))

/-- The `natDegree` of `meixnerPollaczek lam phi n` is at most `n`. -/
theorem natDegree_meixnerPollaczek_le (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczek lam phi n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_meixnerPollaczek_le lam phi n)

/-- The `X ^ n`-coefficient of `meixnerPollaczek lam phi n` is `(2 * sin phi) ^ n / n!`. -/
theorem coeff_meixnerPollaczek_self (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczek lam phi n).coeff n = (2 * Complex.sin phi) ^ n / (n ! : ℂ) := by
  rw [meixnerPollaczek_def, coeff_C_mul, finsetSum_coeff, sum_eq_single n]
  · simp only [coeff_C_mul, Nat.choose_self, Nat.cast_one, Nat.sub_self, ascPochhammer_zero,
      eval_one, mul_one, one_mul]
    have hcoeff : ((ascPochhammer ℂ n).comp (C lam + C Complex.I * X)).coeff n =
        Complex.I ^ n := by
      have hlc := leadingCoeff_ascPochhammer_comp_I_mul_X lam n
      rw [leadingCoeff, natDegree_ascPochhammer_comp_I_mul_X] at hlc
      exact hlc
    rw [hcoeff]
    have hexp_pow : Complex.exp (Complex.I * (n : ℂ) * phi) =
        (Complex.exp (Complex.I * phi)) ^ n := by
      rw [← Complex.exp_natCast_mul]
      congr 1; ring
    have hprod : (-Complex.I * (Complex.exp (Complex.I * phi) *
        (1 - Complex.exp (-2 * Complex.I * phi)))) ^ n = (2 * Complex.sin phi) ^ n := by
      rw [exp_I_mul_one_sub_exp_neg_two_mul_I]
      congr 1
      calc -Complex.I * (2 * Complex.I * Complex.sin phi)
          = -2 * (Complex.I * Complex.I) * Complex.sin phi := by ring
        _ = 2 * Complex.sin phi := by rw [Complex.I_mul_I]; ring
    rw [div_mul_eq_mul_div, hexp_pow]
    congr 1
    rw [← hprod, ← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    ring
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkn
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (by rwa [natDegree_ascPochhammer_comp_I_mul_X]), mul_zero]
  · simp

/-- When `Complex.sin phi ≠ 0`, `meixnerPollaczek lam phi n` has exact degree `n`. -/
theorem degree_meixnerPollaczek (lam : ℂ) {phi : ℂ} (hphi : Complex.sin phi ≠ 0) (n : ℕ) :
    (meixnerPollaczek lam phi n).degree = n := by
  refine le_antisymm (degree_meixnerPollaczek_le lam phi n) (le_degree_of_ne_zero ?_)
  rw [coeff_meixnerPollaczek_self]
  exact div_ne_zero (pow_ne_zero n (mul_ne_zero two_ne_zero hphi))
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- When `Complex.sin phi ≠ 0`, `meixnerPollaczek lam phi n` has exact `natDegree` equal to `n`. -/
theorem natDegree_meixnerPollaczek (lam : ℂ) {phi : ℂ} (hphi : Complex.sin phi ≠ 0) (n : ℕ) :
    (meixnerPollaczek lam phi n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_meixnerPollaczek lam hphi n)

/-- When `Complex.sin phi ≠ 0`, the leading coefficient of `meixnerPollaczek lam phi n` is
`(2 * sin phi) ^ n / n!`. -/
theorem leadingCoeff_meixnerPollaczek (lam : ℂ) {phi : ℂ} (hphi : Complex.sin phi ≠ 0) (n : ℕ) :
    (meixnerPollaczek lam phi n).leadingCoeff = (2 * Complex.sin phi) ^ n / (n ! : ℂ) := by
  rw [leadingCoeff, natDegree_meixnerPollaczek lam hphi n, coeff_meixnerPollaczek_self]

/-! ### Section 3: Hypergeometric `₂F₁` Representations -/

/-- Terminating generalized hypergeometric `${}_2F_1$` representation of `meixnerPollaczek`
whenever `(2 * lam)_n ≠ 0`. -/
theorem eval_meixnerPollaczek_eq_terminatingGeneralized (lam phi z : ℂ) (n : ℕ)
    (hlam : (ascPochhammer ℂ n).eval (2 * lam) ≠ 0) :
    (meixnerPollaczek lam phi n).eval z =
      ((ascPochhammer ℂ n).eval (2 * lam) / (n ! : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * phi) *
        Hypergeometric.terminatingGeneralized n ![-(n : ℂ), lam + Complex.I * z] ![2 * lam]
          (1 - Complex.exp (-2 * Complex.I * phi)) := by
  rw [eval_meixnerPollaczek, Hypergeometric.terminatingGeneralized_def, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit := ascPochhammer_eval_add_split (2 * lam) hkn
  have hck : (ascPochhammer ℂ k).eval (2 * lam) ≠ 0 :=
    left_ne_zero_of_mul (hsplit.symm ▸ hlam)
  have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ascPochhammer_eval_neg_natCast_eq, ← hsplit]
  field_simp [hck, hkf, hnf]

/-- Full `ordinaryHypergeometric` (`₂F₁`) representation of `meixnerPollaczek`: whenever
`2 * lam + k ≠ 0` for all `k < n`,
`P_n^{(λ)}(z; φ) = ((2λ)_n / n!) * exp(i n φ) * ₂F₁(-n, λ + i z; 2λ; 1 - exp(-2 i φ))`. -/
theorem eval_meixnerPollaczek_eq_ordinaryHypergeometric (lam phi z : ℂ) (n : ℕ)
    (hlam : ∀ k < n, 2 * lam + (k : ℂ) ≠ 0) :
    (meixnerPollaczek lam phi n).eval z =
      ((ascPochhammer ℂ n).eval (2 * lam) / (n ! : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * phi) *
        ordinaryHypergeometric (-(n : ℂ)) (lam + Complex.I * z) (2 * lam)
          (1 - Complex.exp (-2 * Complex.I * phi)) := by
  have hlam_ne : (ascPochhammer ℂ n).eval (2 * lam) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, h0⟩
    exact hlam k hk (by linear_combination h0)
  rw [eval_meixnerPollaczek_eq_terminatingGeneralized lam phi z n hlam_ne,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
  congr 1
  rw [Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ordinaryHypergeometricCoefficient]
  ring

/-! ### Section 4: Generating Power Series, Symmetries, and Three-Term Recurrence -/

section GeneratingSeries

open PowerSeries

private noncomputable def mpFactor (u a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ (ascPochhammer ℂ k).eval a / (k ! : ℂ) * u ^ k

private lemma coeff_mpFactor (u a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (mpFactor u a) = (ascPochhammer ℂ k).eval a / (k ! : ℂ) * u ^ k :=
  PowerSeries.coeff_mk k _

private lemma mpFactor_deriv_eq (u a : ℂ) :
    (1 - PowerSeries.C u * PowerSeries.X) * (d⁄dX (mpFactor u a)) =
      PowerSeries.C (a * u) * mpFactor u a := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, mul_assoc (PowerSeries.C u),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one, ascPochhammer_one, eval_X,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, coeff_mpFactor,
      ascPochhammer_zero, eval_one, Nat.factorial_zero, div_one, pow_zero,
      Nat.cast_succ, Nat.factorial_one, pow_one]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_mpFactor, coeff_mpFactor,
      ascPochhammer_succ_eval (m + 1) a, Nat.factorial_succ (m + 1), pow_succ u (m + 1)]
    push_cast
    have hm2 : ((m : ℂ) + 1 + 1) ≠ 0 := by
      have : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
      exact_mod_cast this.ne'
    have hfac_ne : ((m + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    field_simp [hm2, hfac_ne]
    ring

private lemma prod_mpFactor_deriv_eq (u v a b : ℂ) :
    let G := mpFactor u a * mpFactor v b
    (1 - PowerSeries.C (u + v) * PowerSeries.X + PowerSeries.C (u * v) * PowerSeries.X ^ 2) *
        (d⁄dX G) =
      (PowerSeries.C (a * u + b * v) - PowerSeries.C ((a + b) * (u * v)) * PowerSeries.X) * G := by
  intro G
  have hA := mpFactor_deriv_eq u a
  have hB := mpFactor_deriv_eq v b
  have hprod :
      (1 - PowerSeries.C u * PowerSeries.X) * (1 - PowerSeries.C v * PowerSeries.X) =
        1 - PowerSeries.C (u + v) * PowerSeries.X + PowerSeries.C (u * v) * PowerSeries.X ^ 2 := by
    simp only [map_add, map_mul]
    ring
  have hleib : d⁄dX G =
      mpFactor u a * d⁄dX (mpFactor v b) + mpFactor v b * d⁄dX (mpFactor u a) := by
    dsimp [G]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [← hprod, hleib]
  calc (1 - PowerSeries.C u * PowerSeries.X) * (1 - PowerSeries.C v * PowerSeries.X) *
        (mpFactor u a * d⁄dX (mpFactor v b) + mpFactor v b * d⁄dX (mpFactor u a))
      = (1 - PowerSeries.C u * PowerSeries.X) * mpFactor u a *
          ((1 - PowerSeries.C v * PowerSeries.X) * d⁄dX (mpFactor v b)) +
        (1 - PowerSeries.C v * PowerSeries.X) * mpFactor v b *
          ((1 - PowerSeries.C u * PowerSeries.X) * d⁄dX (mpFactor u a)) := by ring
    _ = (1 - PowerSeries.C u * PowerSeries.X) * mpFactor u a *
          (PowerSeries.C (b * v) * mpFactor v b) +
        (1 - PowerSeries.C v * PowerSeries.X) * mpFactor v b *
          (PowerSeries.C (a * u) * mpFactor u a) := by rw [hA, hB]
    _ = ((1 - PowerSeries.C u * PowerSeries.X) * PowerSeries.C (b * v) +
          (1 - PowerSeries.C v * PowerSeries.X) * PowerSeries.C (a * u)) * G := by
        dsimp [G]; ring
    _ = (PowerSeries.C (a * u + b * v) -
          PowerSeries.C ((a + b) * (u * v)) * PowerSeries.X) * G := by
        simp only [map_add, map_mul]
        ring

private lemma coeff_prod_mpFactor_eq_meixnerPollaczek (lam phi z : ℂ) (n : ℕ) :
    PowerSeries.coeff n
        (mpFactor (Complex.exp (Complex.I * phi)) (lam - Complex.I * z) *
          mpFactor (Complex.exp (-Complex.I * phi)) (lam + Complex.I * z)) =
      (meixnerPollaczek lam phi n).eval z := by
  set u := Complex.exp (Complex.I * phi)
  set v := Complex.exp (-Complex.I * phi)
  set a := lam - Complex.I * z
  set b := lam + Complex.I * z
  set w := 1 - Complex.exp (-2 * Complex.I * phi)
  have hvu : v = u * (1 - w) := by
    dsimp only [u, v, w]
    rw [sub_sub_cancel, ← Complex.exp_add]
    congr 1; ring
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hswap_idx :
      ∑ k ∈ range (n + 1),
        PowerSeries.coeff k (mpFactor u a) * PowerSeries.coeff (n - k) (mpFactor v b) =
      ∑ j ∈ range (n + 1),
        PowerSeries.coeff (n - j) (mpFactor u a) * PowerSeries.coeff j (mpFactor v b) := by
    rw [← sum_range_reflect (fun k ↦ PowerSeries.coeff k (mpFactor u a) *
      PowerSeries.coeff (n - k) (mpFactor v b)) (n + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn]
  have hstep1 :
      ∑ j ∈ range (n + 1),
        PowerSeries.coeff (n - j) (mpFactor u a) * PowerSeries.coeff j (mpFactor v b) =
      (u ^ n / (n ! : ℂ)) * ∑ j ∈ range (n + 1),
        (n.choose j : ℂ) * (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b *
          (1 - w) ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hbin : (n.choose j : ℂ) * (j ! : ℂ) * ((n - j)! : ℂ) = (n ! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hjf : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hnjf : ((n - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
    have hpow : u ^ (n - j) * u ^ j = u ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    rw [coeff_mpFactor, coeff_mpFactor, hvu, mul_pow]
    field_simp [hnf, hjf, hnjf]
    linear_combination (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b *
      (1 - w) ^ j * (u ^ n * hbin.symm) +
      (n ! : ℂ) * (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b *
      (1 - w) ^ j * hpow
  have hstep2 :
      ∑ j ∈ range (n + 1),
        (n.choose j : ℂ) * (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b *
          (1 - w) ^ j =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        (n.choose j : ℂ) * (j.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b * w ^ k := by
    refine sum_congr rfl fun j _ ↦ ?_
    have hbin : (1 - w) ^ j = ∑ k ∈ range (j + 1), (j.choose k : ℂ) * (-w) ^ k := by
      rw [sub_eq_add_neg, add_comm, add_pow (-w) (1 : ℂ) j]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hbin, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hswap :
      ∑ j ∈ range (n + 1), ∑ k ∈ range (j + 1),
        (n.choose j : ℂ) * (j.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b * w ^ k =
      ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1),
        (n.choose j : ℂ) * (j.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b * w ^ k := by
    let F : ℕ → ℕ → ℂ := fun k j ↦
      (n.choose j : ℂ) * (j.choose k : ℂ) * (-1 : ℂ) ^ k *
        (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b * w ^ k
    simpa only [range_eq_Ico, F] using (sum_Ico_Ico_comm 0 (n + 1) F).symm
  have hstep3 :
      ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1),
        (n.choose j : ℂ) * (j.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - j)).eval a * (ascPochhammer ℂ j).eval b * w ^ k =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ (n - k)).eval (2 * lam + (k : ℂ)) * w ^ k *
          (ascPochhammer ℂ k).eval b := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [sum_Ico_eq_sum_range, show n + 1 - k = (n - k) + 1 by omega]
    have hcv := ascPochhammer_eval_add_eq_sum a (b + (k : ℂ)) (n - k)
    rw [show a + (b + (k : ℂ)) = 2 * lam + (k : ℂ) by dsimp [a, b]; ring] at hcv
    calc ∑ m ∈ range (n - k + 1),
          (n.choose (k + m) : ℂ) * ((k + m).choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ (n - (k + m))).eval a * (ascPochhammer ℂ (k + m)).eval b * w ^ k
        = (n.choose k : ℂ) * (-1 : ℂ) ^ k * w ^ k * (ascPochhammer ℂ k).eval b *
            ∑ m ∈ range (n - k + 1),
              ((n - k).choose m : ℂ) * (ascPochhammer ℂ (n - k - m)).eval a *
                (ascPochhammer ℂ m).eval (b + (k : ℂ)) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          have hcomb : (n.choose (k + m) : ℂ) * ((k + m).choose k : ℂ) =
              (n.choose k : ℂ) * ((n - k).choose m : ℂ) := by
            have hnat := Nat.choose_mul (n := n) (k := k + m) (s := k) (Nat.le_add_right k m)
            rw [Nat.add_sub_cancel_left] at hnat
            exact_mod_cast hnat
          have hsplit : (ascPochhammer ℂ (k + m)).eval b =
              (ascPochhammer ℂ k).eval b * (ascPochhammer ℂ m).eval (b + (k : ℂ)) := by
            have hs := ascPochhammer_eval_add_split b (show k ≤ k + m by omega)
            rw [Nat.add_sub_cancel_left] at hs
            exact hs.symm
          rw [show n - (k + m) = n - k - m by omega, hsplit]
          linear_combination ((-1 : ℂ) ^ k * (ascPochhammer ℂ (n - k - m)).eval a *
            (ascPochhammer ℂ k).eval b * (ascPochhammer ℂ m).eval (b + (k : ℂ)) * w ^ k) * hcomb
      _ = (n.choose k : ℂ) * (-1 : ℂ) ^ k * w ^ k * (ascPochhammer ℂ k).eval b *
            ∑ m ∈ range (n - k + 1),
              ((n - k).choose m : ℂ) * (ascPochhammer ℂ m).eval a *
                (ascPochhammer ℂ (n - k - m)).eval (b + (k : ℂ)) := by
          congr 1
          rw [← sum_range_reflect (fun m ↦ ((n - k).choose m : ℂ) * (ascPochhammer ℂ m).eval a *
            (ascPochhammer ℂ (n - k - m)).eval (b + (k : ℂ))) (n - k + 1)]
          refine sum_congr rfl fun m hm ↦ ?_
          have hmnk : m ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hm)
          rw [show n - k + 1 - 1 - m = n - k - m by omega,
            Nat.choose_symm hmnk, Nat.sub_sub_self hmnk]
      _ = (n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ (n - k)).eval (2 * lam + (k : ℂ)) * w ^ k *
            (ascPochhammer ℂ k).eval b := by
          rw [← hcv]; ring
  rw [hswap_idx, hstep1, hstep2, hswap, hstep3, eval_meixnerPollaczek]
  have hun : u ^ n = Complex.exp (Complex.I * (n : ℂ) * phi) := by
    dsimp only [u]
    rw [← Complex.exp_natCast_mul]
    congr 1; ring
  rw [hun]

/-- Reflection symmetry: `P_n^{(λ)}(-X; φ) = P_n^{(λ)}(X; -φ)`. -/
theorem meixnerPollaczek_comp_neg_X (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczek lam phi n).comp (-X) = meixnerPollaczek lam (-phi) n := by
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_comp, eval_neg, eval_X, ← coeff_prod_mpFactor_eq_meixnerPollaczek,
    ← coeff_prod_mpFactor_eq_meixnerPollaczek]
  congr 1
  rw [mul_comm]
  have h1 : Complex.exp (-Complex.I * phi) = Complex.exp (Complex.I * -phi) := by
    congr 1; ring
  have h2 : Complex.exp (Complex.I * phi) = Complex.exp (-Complex.I * -phi) := by
    congr 1; ring
  have h3 : lam + Complex.I * -z = lam - Complex.I * z := by ring
  have h4 : lam - Complex.I * -z = lam + Complex.I * z := by ring
  rw [h1, h2, h3, h4]

/-- Parity-reflection symmetry: `P_n^{(λ)}(-X; π - φ) = (-1) ^ n * P_n^{(λ)}(X; φ)`. -/
theorem meixnerPollaczek_comp_neg_X_pi_sub (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczek lam (Real.pi - phi) n).comp (-X) =
      C ((-1 : ℂ) ^ n) * meixnerPollaczek lam phi n := by
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C,
    ← coeff_prod_mpFactor_eq_meixnerPollaczek, ← coeff_prod_mpFactor_eq_meixnerPollaczek]
  have h1 : Complex.exp (Complex.I * ((Real.pi : ℂ) - phi)) =
      -Complex.exp (-Complex.I * phi) := by
    rw [mul_sub, Complex.exp_sub,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I, show Complex.I * phi = -(-Complex.I * phi) by ring,
      Complex.exp_neg, div_inv_eq_mul, neg_one_mul]
  have h2 : Complex.exp (-Complex.I * ((Real.pi : ℂ) - phi)) =
      -Complex.exp (Complex.I * phi) := by
    rw [mul_sub, Complex.exp_sub,
      show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
      show -(1 : ℂ) / Complex.exp (-Complex.I * phi) = -(Complex.exp (-Complex.I * phi))⁻¹ by ring,
      ← Complex.exp_neg, show -(-Complex.I * phi) = Complex.I * phi by ring]
  have hneg_mp : ∀ u a : ℂ, ∀ k : ℕ,
      PowerSeries.coeff k (mpFactor (-u) a) =
        (-1 : ℂ) ^ k * PowerSeries.coeff k (mpFactor u a) := by
    intro u a k
    rw [coeff_mpFactor, coeff_mpFactor, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [h1, h2, mul_comm (mpFactor (-Complex.exp (-Complex.I * phi)) _),
    PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [hneg_mp, hneg_mp, show lam + Complex.I * -z = lam - Complex.I * z by ring,
    show lam - Complex.I * -z = lam + Complex.I * z by ring]
  have hp : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (n - j) = (-1 : ℂ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hjn]
  linear_combination
    (PowerSeries.coeff j (mpFactor (Complex.exp (Complex.I * phi)) (lam - Complex.I * z)) *
      PowerSeries.coeff (n - j)
        (mpFactor (Complex.exp (-Complex.I * phi)) (lam + Complex.I * z))) * hp

/-- Complex conjugation identity for `meixnerPollaczek`: for real parameters `lam phi x : ℝ`,
evaluating `meixnerPollaczek (lam : ℂ) (phi : ℂ) n` at `(x : ℂ)` is fixed by complex conjugation. -/
theorem conj_eval_meixnerPollaczek (lam phi x : ℝ) (n : ℕ) :
    starRingEnd ℂ ((meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)) =
      (meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ) := by
  rw [← coeff_prod_mpFactor_eq_meixnerPollaczek]
  conv_lhs =>
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hconj_poch : ∀ (w : ℂ) (k : ℕ),
      starRingEnd ℂ ((ascPochhammer ℂ k).eval w) = (ascPochhammer ℂ k).eval (starRingEnd ℂ w) := by
    intro w k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, map_mul, map_add, map_natCast, ih]
  have hconj_u : starRingEnd ℂ (Complex.exp (Complex.I * (phi : ℂ))) =
      Complex.exp (-Complex.I * (phi : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [mul_comm]
  have hconj_v : starRingEnd ℂ (Complex.exp (-Complex.I * (phi : ℂ))) =
      Complex.exp (Complex.I * (phi : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [mul_comm]
  have hconj_a : starRingEnd ℂ ((lam : ℂ) - Complex.I * (x : ℂ)) =
      (lam : ℂ) + Complex.I * (x : ℂ) := by
    simp [sub_eq_add_neg]
  have hconj_b : starRingEnd ℂ ((lam : ℂ) + Complex.I * (x : ℂ)) =
      (lam : ℂ) - Complex.I * (x : ℂ) := by
    simp [sub_eq_add_neg]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, coeff_mpFactor, coeff_mpFactor, coeff_mpFactor, coeff_mpFactor]
  simp only [map_mul, map_div₀, map_pow, map_natCast, hconj_poch, hconj_u, hconj_v,
    hconj_a, hconj_b]

/-- For real parameters `lam phi x : ℝ`, `(meixnerPollaczek lam phi n).eval x` is real. -/
theorem im_eval_meixnerPollaczek_eq_zero (lam phi x : ℝ) (n : ℕ) :
    ((meixnerPollaczek (lam : ℂ) (phi : ℂ) n).eval (x : ℂ)).im = 0 := by
  have h := congrArg Complex.im (conj_eval_meixnerPollaczek lam phi x n)
  simp only [Complex.conj_im] at h
  linarith

/-- **Three-term recurrence for Meixner–Pollaczek polynomials** in `ℂ[X]`:
`(n + 2) * P_{n+2}^{(λ)}(X; φ) - 2 * (sin φ * X + (n + 1 + λ) * cos φ) * P_{n+1}^{(λ)}(X; φ)
  + (n + 2λ) * P_n^{(λ)}(X; φ) = 0`. -/
theorem meixnerPollaczek_add_two (lam phi : ℂ) (n : ℕ) :
    C ((n : ℂ) + 2) * meixnerPollaczek lam phi (n + 2) -
      C 2 * (C (Complex.sin phi) * X + C (((n : ℂ) + 1 + lam) * Complex.cos phi)) *
        meixnerPollaczek lam phi (n + 1) +
      C ((n : ℂ) + 2 * lam) * meixnerPollaczek lam phi n = 0 := by
  refine Polynomial.funext fun z ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero]
  set u := Complex.exp (Complex.I * phi)
  set v := Complex.exp (-Complex.I * phi)
  set a := lam - Complex.I * z
  set b := lam + Complex.I * z
  set G := mpFactor u a * mpFactor v b
  have huv : u * v = 1 := by
    dsimp only [u, v]
    rw [← Complex.exp_add, show Complex.I * phi + -Complex.I * phi = 0 by ring, Complex.exp_zero]
  have huv_add : u + v = 2 * Complex.cos phi := exp_I_add_exp_neg_I phi
  have hab_add : a + b = 2 * lam := by dsimp [a, b]; ring
  have hau_bv : a * u + b * v = 2 * (z * Complex.sin phi + lam * Complex.cos phi) := by
    have h1 : a * u + b * v = lam * (u + v) - Complex.I * z * (u - v) := by
      dsimp [a, b]; ring
    rw [h1, huv_add, show u - v = 2 * Complex.I * Complex.sin phi from exp_I_sub_exp_neg_I phi]
    linear_combination -2 * z * Complex.sin phi * Complex.I_mul_I
  have hG := congrArg (PowerSeries.coeff (n + 1)) (prod_mpFactor_deriv_eq u v a b)
  rw [huv, huv_add, hab_add, hau_bv, mul_one, map_one, one_mul] at hG
  have hG_lhs :
      PowerSeries.coeff (n + 1)
          ((1 - PowerSeries.C (2 * Complex.cos phi) * PowerSeries.X + PowerSeries.X ^ 2) *
            d⁄dX G) =
        ((n : ℂ) + 2) * PowerSeries.coeff (n + 2) G -
          2 * Complex.cos phi * ((n : ℂ) + 1) * PowerSeries.coeff (n + 1) G +
          (n : ℂ) * PowerSeries.coeff n G := by
    rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_derivative,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative,
      show PowerSeries.X ^ 2 * d⁄dX G = PowerSeries.X * (PowerSeries.X * d⁄dX G) by ring,
      PowerSeries.coeff_succ_X_mul]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, PowerSeries.coeff_zero_X_mul]
      ring
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
  have hG_rhs :
      PowerSeries.coeff (n + 1)
          ((PowerSeries.C (2 * (z * Complex.sin phi + lam * Complex.cos phi)) -
            PowerSeries.C (2 * lam) * PowerSeries.X) * G) =
        2 * (z * Complex.sin phi + lam * Complex.cos phi) * PowerSeries.coeff (n + 1) G -
          2 * lam * PowerSeries.coeff n G := by
    rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, mul_assoc (PowerSeries.C (2 * lam)),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  rw [hG_lhs, hG_rhs, coeff_prod_mpFactor_eq_meixnerPollaczek,
    coeff_prod_mpFactor_eq_meixnerPollaczek, coeff_prod_mpFactor_eq_meixnerPollaczek] at hG
  linear_combination hG

/-- Three-term recurrence for `1 ≤ n`:
`(n + 1) * P_{n+1}^{(λ)}(X; φ) - 2 * (sin φ * X + (n + λ) * cos φ) * P_n^{(λ)}(X; φ)
  + (n + 2λ - 1) * P_{n-1}^{(λ)}(X; φ) = 0`. -/
theorem meixnerPollaczek_succ_of_one_le (lam phi : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    C ((n : ℂ) + 1) * meixnerPollaczek lam phi (n + 1) -
      C 2 * (C (Complex.sin phi) * X + C (((n : ℂ) + lam) * Complex.cos phi)) *
        meixnerPollaczek lam phi n +
      C ((n : ℂ) + 2 * lam - 1) * meixnerPollaczek lam phi (n - 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := meixnerPollaczek_add_two lam phi m
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
  convert h using 4 <;> ring_nf

/-- Pointwise evaluation of the three-term recurrence `meixnerPollaczek_add_two` at `z : ℂ`. -/
theorem eval_meixnerPollaczek_add_two (lam phi z : ℂ) (n : ℕ) :
    ((n : ℂ) + 2) * (meixnerPollaczek lam phi (n + 2)).eval z -
      2 * (z * Complex.sin phi + ((n : ℂ) + 1 + lam) * Complex.cos phi) *
        (meixnerPollaczek lam phi (n + 1)).eval z +
      ((n : ℂ) + 2 * lam) * (meixnerPollaczek lam phi n).eval z = 0 := by
  have h := congrArg (eval z) (meixnerPollaczek_add_two lam phi n)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h
  linear_combination h

/-- Pointwise three-term recurrence for all `n : ℕ` (with the `(n = 0)` boundary term vanishing):
`(n + 1) * P_{n+1}^{(λ)}(z; φ) - 2 * (z * sin φ + (n + λ) * cos φ) * P_n^{(λ)}(z; φ)
  + (if n = 0 then 0 else (n + 2λ - 1) * P_{n-1}^{(λ)}(z; φ)) = 0`. -/
theorem eval_meixnerPollaczek_recurrence (lam phi z : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (meixnerPollaczek lam phi (n + 1)).eval z -
      2 * (z * Complex.sin phi + ((n : ℂ) + lam) * Complex.cos phi) *
        (meixnerPollaczek lam phi n).eval z +
      (if n = 0 then 0
       else ((n : ℂ) + 2 * lam - 1) * (meixnerPollaczek lam phi (n - 1)).eval z) = 0 := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, ↓reduceIte, add_zero, meixnerPollaczek_zero,
      meixnerPollaczek_one, eval_add, eval_mul, eval_C, eval_X, eval_one, mul_one]
    ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := congrArg (eval z) (meixnerPollaczek_succ_of_one_le lam phi (n := m + 1) (by omega))
    simp only [Nat.add_sub_cancel, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h
    linear_combination h

/-- Explicit formula for the degree-`2` Meixner–Pollaczek polynomial:
`P_2^{(λ)}(X; φ) = C (2 * λ * (λ + 1) * cos² φ - λ) + C (2 * (2λ + 1) * sin φ * cos φ) * X
  + C (2 * sin² φ) * X²`. -/
theorem meixnerPollaczek_two (lam phi : ℂ) :
    meixnerPollaczek lam phi 2 =
      C (2 * lam * (lam + 1) * Complex.cos phi ^ 2 - lam) +
        C (2 * (2 * lam + 1) * Complex.sin phi * Complex.cos phi) * X +
        C (2 * Complex.sin phi ^ 2) * X ^ 2 := by
  have h := meixnerPollaczek_add_two lam phi 0
  simp only [Nat.cast_zero, zero_add, meixnerPollaczek_zero, meixnerPollaczek_one, mul_one] at h
  refine Polynomial.funext fun z ↦ ?_
  have hz := congrArg (eval z) h
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_zero] at hz ⊢
  linear_combination (1 / 2 : ℂ) * hz

end GeneratingSeries

/-- Uniqueness for the three-term Meixner–Pollaczek recurrence: any sequence `c : ℕ → ℂ`
satisfying
`(n + 1) * c (n + 1) - 2 * (z * sin φ + (n + λ) * cos φ) * c n
  + (if n = 0 then 0 else (n + 2λ - 1) * c (n - 1)) = 0`
for all `n : ℕ` equals `n ↦ c 0 * (meixnerPollaczek lam phi n).eval z`. -/
theorem eq_mul_eval_meixnerPollaczek_of_recurrence (lam phi z : ℂ) (c : ℕ → ℂ)
    (hrec : ∀ n : ℕ,
      ((n : ℂ) + 1) * c (n + 1) -
        2 * (z * Complex.sin phi + ((n : ℂ) + lam) * Complex.cos phi) * c n +
        (if n = 0 then 0 else ((n : ℂ) + 2 * lam - 1) * c (n - 1)) = 0)
    (n : ℕ) :
    c n = c 0 * (meixnerPollaczek lam phi n).eval z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [meixnerPollaczek_zero, eval_one, mul_one]
    | succ k =>
      have hk_ne : ((k : ℂ) + 1) ≠ 0 := by
        have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      have h1 := hrec k
      have h2 := eval_meixnerPollaczek_recurrence lam phi z k
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_add, one_mul, ↓reduceIte, add_zero] at h1 h2 ⊢
        rw [meixnerPollaczek_zero, eval_one, mul_one] at h2
        linear_combination h1 - c 0 * h2
      | succ m =>
        have ih_k := ih (m + 1) (Nat.lt_succ_self (m + 1))
        have ih_m := ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)))
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        rw [ih_k, ih_m] at h1
        have hmul : (((m + 1 : ℕ) : ℂ) + 1) * c (m + 1 + 1) =
            (((m + 1 : ℕ) : ℂ) + 1) *
              (c 0 * (meixnerPollaczek lam phi (m + 1 + 1)).eval z) := by
          linear_combination h1 - c 0 * h2
        exact mul_left_cancel₀ hk_ne hmul

/-- Closed-form evaluation of `meixnerPollaczek lam phi n` at `z = Complex.I * lam`:
`P_n^{(λ)}(i λ; φ) = exp(i n φ) * (2λ)_n / n!`. -/
theorem eval_meixnerPollaczek_I_mul_self (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczek lam phi n).eval (Complex.I * lam) =
      Complex.exp (Complex.I * (n : ℂ) * phi) *
        ((ascPochhammer ℂ n).eval (2 * lam) / (n ! : ℂ)) := by
  rw [eval_meixnerPollaczek]
  have harg : lam + Complex.I * (Complex.I * lam) = 0 := by
    linear_combination lam * Complex.I_mul_I
  rw [harg, sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, Nat.cast_zero,
      add_zero, mul_one, one_mul, ascPochhammer_zero, eval_one]
    ring
  · intro k _ hk0
    have hzero : (ascPochhammer ℂ k).eval (0 : ℂ) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]
      exact ⟨0, Nat.pos_of_ne_zero hk0, by simp⟩
    rw [hzero, mul_zero]
  · intro h0
    exact False.elim (h0 (mem_range.mpr (Nat.succ_pos n)))

/-- Closed-form evaluation of `meixnerPollaczek lam phi n` at `z = -Complex.I * lam`:
`P_n^{(λ)}(-i λ; φ) = exp(-i n φ) * (2λ)_n / n!`. -/
theorem eval_meixnerPollaczek_neg_I_mul_self (lam phi : ℂ) (n : ℕ) :
    (meixnerPollaczek lam phi n).eval (-Complex.I * lam) =
      Complex.exp (-Complex.I * (n : ℂ) * phi) *
        ((ascPochhammer ℂ n).eval (2 * lam) / (n ! : ℂ)) := by
  have h := congrArg (eval (Complex.I * lam)) (meixnerPollaczek_comp_neg_X lam phi n)
  rw [eval_comp, eval_neg, eval_X, ← neg_mul, eval_meixnerPollaczek_I_mul_self] at h
  rw [show Complex.I * (n : ℂ) * -phi = -Complex.I * (n : ℂ) * phi by ring] at h
  exact h

/-! ### Section 5: Non-Vacuity Witnesses -/

/-- Concrete degree-`1` non-vacuity witness at `lam = 1`, `phi = π / 2`:
`P_1^{(1)}(X; π / 2) = 2 * X` has `natDegree = 1` and agrees with its `₂F₁` formula. -/
example :
    meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1 = C 2 * X ∧
      (meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1).natDegree = 1 ∧
      (meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1).eval 1 =
        ((ascPochhammer ℂ 1).eval 2 / (1 ! : ℂ)) *
          Complex.exp (Complex.I * 1 * ((Real.pi : ℂ) / 2)) *
          ordinaryHypergeometric (-1 : ℂ) (1 + Complex.I) 2
            (1 - Complex.exp (-2 * Complex.I * ((Real.pi : ℂ) / 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [meixnerPollaczek_one, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  · refine natDegree_meixnerPollaczek 1 ?_ 1
    rw [Complex.sin_pi_div_two]
    exact one_ne_zero
  · simpa using eval_meixnerPollaczek_eq_ordinaryHypergeometric 1 ((Real.pi : ℂ) / 2) 1 1
      (fun k hk ↦ by
        obtain rfl : k = 0 := by omega
        norm_num)

/-- Concrete degree-`2` non-vacuity witness at `lam = 1`, `phi = π / 2`:
`P_2^{(1)}(X; π / 2) = 2 * X ^ 2 - 1` has `natDegree = 2` and real evaluations on `ℝ`. -/
example :
    meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 2 = C 2 * X ^ 2 - 1 ∧
      (meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 2).natDegree = 2 ∧
      ((meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 2).eval (3 : ℂ)).im = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [meixnerPollaczek_two, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    norm_num
    ring
  · refine natDegree_meixnerPollaczek 1 ?_ 2
    rw [Complex.sin_pi_div_two]
    exact one_ne_zero
  · simpa using im_eval_meixnerPollaczek_eq_zero 1 (Real.pi / 2) 3 2

end Polynomial

end
