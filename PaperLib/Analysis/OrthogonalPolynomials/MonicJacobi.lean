module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Monic Jacobi Polynomials

Defines the monic Jacobi polynomials `Polynomial.monicJacobiPoly K α β n` in `K[X]` over any
characteristic-zero field `K` by normalizing `Polynomial.jacobiPoly K α β n`, and develops their
algebraic API, three-term recurrence, first and second structure relations, negative-integer
factorizations, complex-parameter orthogonality and squared norms on `(-1, 1)`, and zero
simplicity, localization, and Vieta root sum under standard Lean axioms.

## Main declarations

* Algebraic API: `Polynomial.monicJacobiPoly`, degree/monicity, base change, reflection, endpoint
  values, ODE, derivative shift, and subleading coefficient.
* Recurrence and structure relations: `Polynomial.monicJacobiRecBeta`/`Gamma`,
  `Polynomial.monicJacobiStructBetaHat`/`GammaHat`/`BetaTilde`/`GammaTilde`, three-term recurrence,
  and first and second structure relations.
* Negative-integer factorizations: `Polynomial.jacobiPoly_neg_nat_left`,
  `Polynomial.monicJacobiPoly_neg_nat_left`, `Polynomial.monicJacobiPoly_neg_nat_right`.
* Complex orthogonality and norms: `Polynomial.jacobiComplexWeight`, Beta moments, Sturm–Liouville
  orthogonality, and squared norms for `-1 < α.re`, `-1 < β.re`.
* Zeros and witnesses: simplicity over `ℂ`, real `(-1, 1)` and shifted `[-1, 1]` localization,
  Vieta root sum, and concrete low-degree witnesses.

* Following G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS
  Colloquium Publications 23 (1975), Ch. IV, and NIST Digital Library of Mathematical Functions
  (DLMF), Ch. 18.

## References

* Roberto S. Costas-Santos, *On Polar Jacobi Polynomials*, arXiv:2409.04502 (2024) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Helpers

private lemma ring_choose_succ_mul_eq_sub {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    ((n : K) + 1) * Ring.choose a (n + 1) = (a - (n : K)) * Ring.choose a n := by
  have h := Ring.choose_smul_choose a (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, show n.succ - n = 1 by omega,
    Ring.choose_one_right] at h
  push_cast at h; linear_combination h

private lemma ring_choose_succ_mul_eq_top {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    ((n : K) + 1) * Ring.choose a (n + 1) = a * Ring.choose (a - 1) n := by
  have h := Ring.choose_smul_choose a (Nat.succ_pos n)
  rw [Nat.choose_one_right, nsmul_eq_mul, show n.succ - 1 = n by omega,
    show Nat.succ 0 = 1 by rfl, Ring.choose_one_right, Nat.cast_one] at h
  push_cast at h; exact h

private lemma ring_choose_step_two {K : Type*} [Field K] [CharZero K] (a : K) (n : ℕ) :
    ((n : K) + 1) * (a + 1 - (n : K)) * Ring.choose (a + 2) (n + 1) =
      (a + 2) * (a + 1) * Ring.choose a n := by
  have h1 := ring_choose_succ_mul_eq_top (a + 2) n
  have h2 := ring_choose_succ_mul_eq_sub (a + 1) n
  have h3 := ring_choose_succ_mul_eq_top (a + 1) n
  rw [show a + 2 - 1 = a + 1 by ring] at h1; rw [show a + 1 - 1 = a by ring] at h3
  linear_combination (a + 1 - (n : K)) * h1 - (a + 2) * h2 + (a + 2) * h3

private lemma ring_choose_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (a : K) (n : ℕ) : f (Ring.choose a n) = Ring.choose (f a) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hK := congrArg f (ring_choose_succ_mul_eq_sub a n)
    simp only [map_mul, map_add, map_sub, map_natCast, map_one, ih] at hK
    exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)
      (hK.trans (ring_choose_succ_mul_eq_sub (f a) n).symm)

private lemma reg_of_interval {K : Type*} [Field K] {α β : K} {n a b : ℕ}
    (ha : a ≤ n + 1) (hb : 2 * n ≤ b) (h : ∀ m, a ≤ m → m ≤ b → α + β + (m : K) ≠ 0) :
    ∀ k < n, (k : K) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
  convert h (k + n + 1) (by omega) (by omega) using 1; push_cast; ring

private lemma jacobi_c_ratio_succ {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ) :
    2 * ((n : K) + 1) * (α + β + (n : K) + 1) *
        (Ring.choose (α + β + 2 * ((n + 1 : ℕ) : K)) (n + 1) / (2 : K) ^ (n + 1)) =
      (α + β + 2 * (n : K) + 2) * (α + β + 2 * (n : K) + 1) *
        (Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n) := by
  have h := ring_choose_step_two (α + β + 2 * (n : K)) n
  rw [show α + β + 2 * (n : K) + 1 - (n : K) = α + β + (n : K) + 1 by ring] at h
  rw [pow_succ (2 : K) n]; field_simp [pow_ne_zero n two_ne_zero]
  rw [show α + β + 2 * ((n + 1 : ℕ) : K) = α + β + 2 * (n : K) + 2 by push_cast; ring]
  linear_combination h

private lemma jacobi_c_lower_shift {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ) :
    2 * ((n : K) + 1) *
        (Ring.choose ((α - 1) + (β - 1) + 2 * ((n + 1 : ℕ) : K)) (n + 1) / (2 : K) ^ (n + 1)) =
      (α + β + (n : K)) * (Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n) := by
  have h := ring_choose_succ_mul_eq_sub (α + β + 2 * (n : K)) n
  rw [show (α - 1) + (β - 1) + 2 * ((n + 1 : ℕ) : K) = α + β + 2 * (n : K) by push_cast; ring,
    pow_succ (2 : K) n]
  field_simp [pow_ne_zero n two_ne_zero]
  rw [show α + β + 2 * (n : K) - (n : K) = α + β + (n : K) by ring] at h; linear_combination h

private lemma coeff_X_sub_one_pow_self {K : Type*} [Field K] (m : ℕ) :
    ((X - 1 : K[X]) ^ m).coeff m = 1 := by
  have h := ((monic_X_sub_C (1 : K)).pow m).coeff_natDegree
  rwa [(monic_X_sub_C (1 : K)).natDegree_pow, natDegree_X_sub_C, mul_one, map_one] at h

private lemma coeff_X_sub_one_pow_sub_one {K : Type*} [Field K] (m : ℕ) :
    ((X - 1 : K[X]) ^ (m + 1)).coeff m = -((m : K) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X, ih, coeff_X_sub_one_pow_self]
    push_cast; ring

private lemma jacobi_iterated_ode {K : Type*} [Field K] [CharZero K] (a b c : K) {P : K[X]}
    (hode : (1 - X ^ 2) * P.derivative.derivative + (C b - C a * X) * P.derivative +
      C c * P = 0) :
    ∀ k : ℕ, ∃ d : K, (1 - X ^ 2) * (derivative^[k + 2] P) +
      (C b - C (a + 2 * (k : K)) * X) * (derivative^[k + 1] P) + C d * (derivative^[k] P) = 0 := by
  intro k; induction k with
  | zero => exact ⟨c, by simpa [Function.iterate_succ_apply'] using hode⟩
  | succ k ih =>
    rcases ih with ⟨d, hd⟩; refine ⟨d - (a + 2 * (k : K)), ?_⟩
    have hder := congrArg Polynomial.derivative hd
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_one, derivative_pow,
      derivative_X, derivative_C, zero_sub, zero_mul, mul_one, Nat.cast_ofNat,
      derivative_zero] at hder
    have hstep (j : ℕ) : (derivative^[j] P).derivative = derivative^[j + 1] P :=
      (Function.iterate_succ_apply' derivative j P).symm
    rw [hstep k, hstep (k + 1), hstep (k + 2)] at hder
    rw [show C (a + 2 * ((k + 1 : ℕ) : K)) = C (a + 2 * (k : K)) + C (2 : K) by
        rw [← map_add]; congr 1; push_cast; ring, map_sub]
    linear_combination hder

private lemma C_mul_C_mul {K : Type*} [CommRing K] {a b c : K} (P : K[X]) (h : a * b = c) :
    C a * (C b * P) = C c * P := by rw [← mul_assoc, ← map_mul, h]

end Helpers

section Definition

/-- The monic Jacobi polynomial $\widehat{P}_n^{(\alpha, \beta)}(X) \in K[X]$ over a
characteristic-zero field `K`, defined by normalizing `Polynomial.jacobiPoly K α β n`. -/
noncomputable def monicJacobiPoly (K : Type*) [Field K] [CharZero K]
    (α β : K) (n : ℕ) : K[X] :=
  C ((2 : K) ^ n / Ring.choose (α + β + 2 * (n : K)) n) * jacobiPoly K α β n

variable {K : Type*} [Field K] [CharZero K]

/-- Definitional formula for `Polynomial.monicJacobiPoly`. -/
theorem monicJacobiPoly_def (α β : K) (n : ℕ) :
    monicJacobiPoly K α β n =
      C ((2 : K) ^ n / Ring.choose (α + β + 2 * (n : K)) n) * jacobiPoly K α β n := (rfl)

@[simp] theorem monicJacobiPoly_zero (α β : K) :
    monicJacobiPoly K α β 0 = 1 := by simp [monicJacobiPoly_def]

/-- Degree-one monic Jacobi polynomial `X + (α - β) / (α + β + 2)` when `α + β + 2 ≠ 0`. -/
theorem monicJacobiPoly_one (α β : K) (h : α + β + 2 ≠ 0) :
    monicJacobiPoly K α β 1 = X + C ((α - β) / (α + β + 2)) := by
  rw [monicJacobiPoly_def, jacobiPoly_one]
  simp only [pow_one, Nat.cast_one, mul_one, Ring.choose_one_right]
  rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul,
    show (2 : K) / (α + β + 2) * ((α + β + 2) / 2) = 1 by field_simp [h],
    show (2 : K) / (α + β + 2) * ((α - β) / 2) = (α - β) / (α + β + 2) by field_simp [h],
    map_one, one_mul]

/-- The normalizing binomial coefficient `Ring.choose (α + β + 2 * n) n` is nonzero under
the Jacobi regularity condition `∀ k < n, k + n + α + β + 1 ≠ 0`. -/
theorem ring_choose_jacobi_ne_zero_of_reg (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    Ring.choose (α + β + 2 * (n : K)) n ≠ 0 := by
  have hcoeff := coeff_jacobiPoly_self_ne_zero (K := K) α β n hreg
  rw [coeff_jacobiPoly_self] at hcoeff; exact fun h ↦ hcoeff (by simp [h])

private lemma jacobiPoly_eq_C_mul_monic (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    jacobiPoly K α β n =
      C (Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n) * monicJacobiPoly K α β n := by
  have hch := ring_choose_jacobi_ne_zero_of_reg α β n hreg
  rw [monicJacobiPoly_def, ← mul_assoc, ← map_mul,
    show Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n *
      ((2 : K) ^ n / Ring.choose (α + β + 2 * (n : K)) n) = 1 by
      field_simp [hch, pow_ne_zero n two_ne_zero], map_one, one_mul]

/-- The `n`-th coefficient of `monicJacobiPoly K α β n` equals `1` under regularity. -/
theorem coeff_monicJacobiPoly_self (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) : (monicJacobiPoly K α β n).coeff n = 1 := by
  rw [monicJacobiPoly_def, coeff_C_mul, coeff_jacobiPoly_self]
  field_simp [ring_choose_jacobi_ne_zero_of_reg α β n hreg, pow_ne_zero n two_ne_zero]

/-- Exact degree of `monicJacobiPoly K α β n` under regularity. -/
theorem natDegree_monicJacobiPoly (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) : (monicJacobiPoly K α β n).natDegree = n := by
  rw [monicJacobiPoly_def, natDegree_C_mul (div_ne_zero (pow_ne_zero n two_ne_zero)
    (ring_choose_jacobi_ne_zero_of_reg α β n hreg)), natDegree_jacobiPoly (K := K) α β n hreg]

/-- `monicJacobiPoly K α β n` is monic under regularity. -/
theorem monicJacobiPoly_monic (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) : (monicJacobiPoly K α β n).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicJacobiPoly α β n hreg]
  exact coeff_monicJacobiPoly_self α β n hreg

/-- `monicJacobiPoly K α β n` is nonzero under regularity. -/
theorem monicJacobiPoly_ne_zero (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) : monicJacobiPoly K α β n ≠ 0 :=
  (monicJacobiPoly_monic α β n hreg).ne_zero

/-- Exact `WithBot ℕ`-valued degree of `monicJacobiPoly K α β n` under regularity. -/
theorem degree_monicJacobiPoly (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (monicJacobiPoly K α β n).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (monicJacobiPoly_ne_zero α β n hreg),
    natDegree_monicJacobiPoly α β n hreg]

/-- Base-change functoriality of `monicJacobiPoly` along any ring homomorphism `K →+* L`. -/
theorem monicJacobiPoly_map {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (α β : K) (n : ℕ) : (monicJacobiPoly K α β n).map f = monicJacobiPoly L (f α) (f β) n := by
  rw [monicJacobiPoly_def, monicJacobiPoly_def, Polynomial.map_mul, map_C, map_jacobiPoly,
    map_div₀, map_pow, map_ofNat, ring_choose_map]
  simp only [map_add, map_mul, map_ofNat, map_natCast]

/-- Reflection symmetry
`\widehat{P}_n^{(\alpha, \beta)}(-X) = (-1)^n \widehat{P}_n^{(\beta, \alpha)}(X)`. -/
theorem monicJacobiPoly_comp_neg_X (α β : K) (n : ℕ) :
    (monicJacobiPoly K α β n).comp (-X) = C ((-1 : K) ^ n) * monicJacobiPoly K β α n := by
  rw [monicJacobiPoly_def, monicJacobiPoly_def, mul_comp, C_comp, jacobiPoly_comp_neg_X,
    add_comm β α]; ring

/-- Pointwise reflection symmetry
`\widehat{P}_n^{(\alpha, \beta)}(-x) = (-1)^n \widehat{P}_n^{(\beta, \alpha)}(x)`. -/
theorem monicJacobiPoly_eval_neg (α β : K) (n : ℕ) (x : K) :
    (monicJacobiPoly K α β n).eval (-x) = (-1 : K) ^ n * (monicJacobiPoly K β α n).eval x := by
  simpa [eval_comp, eval_mul, eval_C, eval_neg, eval_X] using
    congrArg (eval x) (monicJacobiPoly_comp_neg_X α β n)

/-- Value of `monicJacobiPoly K α β n` at `X = 1`. -/
theorem eval_one_monicJacobiPoly (α β : K) (n : ℕ) :
    (monicJacobiPoly K α β n).eval 1 =
      (2 : K) ^ n * Ring.choose (α + n) n / Ring.choose (α + β + 2 * (n : K)) n := by
  rw [monicJacobiPoly_def, eval_mul, eval_C, eval_one_jacobiPoly, div_mul_eq_mul_div]

/-- Value of `monicJacobiPoly K α β n` at `X = -1`. -/
theorem eval_neg_one_monicJacobiPoly (α β : K) (n : ℕ) :
    (monicJacobiPoly K α β n).eval (-1) =
      (-1 : K) ^ n * (2 : K) ^ n * Ring.choose (β + n) n /
        Ring.choose (α + β + 2 * (n : K)) n := by
  rw [monicJacobiPoly_def, eval_mul, eval_C, eval_neg_one_jacobiPoly]; ring

/-- The monic Jacobi polynomial satisfies the Jacobi ODE unconditionally over `K`. -/
theorem monicJacobiPoly_ode (α β : K) (n : ℕ) :
    (1 - X ^ 2) * (monicJacobiPoly K α β n).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (monicJacobiPoly K α β n).derivative =
      -C ((n : K) * (α + β + n + 1)) * monicJacobiPoly K α β n := by
  have hmul := congrArg (C ((2 : K) ^ n / Ring.choose (α + β + 2 * (n : K)) n) * ·)
    (jacobiPoly_ode K α β n)
  simp only [monicJacobiPoly_def, derivative_C_mul, mul_zero] at hmul ⊢
  rw [show (n : K) * (α + β + (n : K) + 1) = (n : K) * ((n : K) + α + β + 1) by ring]
  linear_combination hmul

/-- Forward derivative shift:
`(\widehat{P}_{n + 1}^{(\alpha, \beta)})' = (n + 1) \widehat{P}_n^{(\alpha + 1, \beta + 1)}`. -/
theorem derivative_monicJacobiPoly_succ (α β : K) (n : ℕ)
    (hreg : ∀ k < n + 1, (k : K) + (n + 1 : ℕ) + α + β + 1 ≠ 0) :
    (monicJacobiPoly K α β (n + 1)).derivative =
      C ((n : K) + 1) * monicJacobiPoly K (α + 1) (β + 1) n := by
  have hch1 := ring_choose_jacobi_ne_zero_of_reg α β (n + 1) hreg
  have harg : α + β + 2 * ((n + 1 : ℕ) : K) = (α + 1) + (β + 1) + 2 * (n : K) := by
    push_cast; ring
  have hrel := ring_choose_succ_mul_eq_sub (α + β + 2 * ((n + 1 : ℕ) : K)) n
  rw [show α + β + 2 * ((n + 1 : ℕ) : K) - (n : K) = (n : K) + α + β + 2 by push_cast; ring] at hrel
  have hch0 : Ring.choose (α + β + 2 * ((n + 1 : ℕ) : K)) n ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hrel
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n : ((n : K) + 1) ≠ 0) hch1 hrel
  rw [monicJacobiPoly_def, monicJacobiPoly_def, derivative_C_mul, derivative_jacobiPoly_succ,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2; rw [← harg, pow_succ (2 : K) n]; field_simp [hch1, hch0]; linear_combination -hrel

/-- Subleading coefficient
`[X^{n - 1}] \widehat{P}_n^{(\alpha, \beta)} = n(\alpha - \beta) / (\alpha + \beta + 2n)`
for `n ≥ 1` under the regularity condition. -/
theorem coeff_monicJacobiPoly_sub_one (α β : K) {n : ℕ} (hn : 1 ≤ n)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (monicJacobiPoly K α β n).coeff (n - 1) = (n : K) * (α - β) / (α + β + 2 * (n : K)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  set N : K := α + β + 2 * ((m + 1 : ℕ) : K)
  have hch : Ring.choose N (m + 1) ≠ 0 := ring_choose_jacobi_ne_zero_of_reg α β (m + 1) hreg
  have hden : N ≠ 0 := by
    convert hreg m (Nat.lt_succ_self m) using 1; dsimp only [N]; push_cast; ring
  have h2 : ((2 : K) ^ (m + 1)) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
  have hcoeff_j : (jacobiPoly K α β (m + 1)).coeff m =
      (-((m : K) + 1) * Ring.choose N (m + 1) +
        2 * (α + ((m : K) + 1)) * Ring.choose (N - 1) m) / (2 : K) ^ (m + 1) := by
    rw [jacobiPoly_eq_sum_sub_one, sum_range_succ, sum_range_succ, coeff_add, coeff_add]
    have hlow : (∑ j ∈ range m, C (Ring.choose (α + ((m + 1 : ℕ) : K)) (m + 1 - j) *
        Ring.choose (((m + 1 : ℕ) : K) + α + β + (j : K)) j) *
        (C (2 : K)⁻¹ * (X - 1)) ^ j).coeff m = 0 := by
      refine coeff_eq_zero_of_degree_lt ((degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j hj ↦ ?_))
      have hlin : (C (2 : K)⁻¹ * (X - 1)).degree ≤ 1 :=
        (degree_mul_le _ _).trans ((add_le_add degree_C_le
          (by simpa using degree_X_sub_C_le (1 : K))).trans (by simp))
      have hdeg1 : ((C (2 : K)⁻¹ * (X - 1)) ^ j).degree ≤ (j : WithBot ℕ) := by
        simpa using (degree_pow_le _ j).trans (nsmul_le_nsmul_right hlin j)
      exact ((degree_mul_le _ _).trans ((add_le_add degree_C_le hdeg1).trans
        (le_of_eq (zero_add _)))).trans_lt (WithBot.coe_lt_coe.mpr (mem_range.mp hj))
    rw [hlow, zero_add, coeff_C_mul, coeff_C_mul, mul_pow, mul_pow, ← map_pow, ← map_pow,
      coeff_C_mul, coeff_C_mul, coeff_X_sub_one_pow_sub_one, coeff_X_sub_one_pow_self]
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, Ring.choose_one_right,
      Ring.choose_zero_right, one_mul, mul_one, inv_pow]
    rw [show ((m + 1 : ℕ) : K) + α + β + (m : K) = N - 1 by dsimp only [N]; push_cast; ring,
      show ((m + 1 : ℕ) : K) + α + β + ((m + 1 : ℕ) : K) = N by dsimp only [N]; push_cast; ring,
      pow_succ (2 : K) m]
    field_simp [pow_ne_zero m two_ne_zero]; push_cast; ring
  have htop := ring_choose_succ_mul_eq_top N m
  rw [monicJacobiPoly_def, coeff_C_mul, hcoeff_j]
  change (2 : K) ^ (m + 1) / Ring.choose N (m + 1) * _ = ((m + 1 : ℕ) : K) * (α - β) / N
  rw [Nat.cast_succ]; field_simp [hch, h2, hden]
  have hN : N = α + β + 2 * ((m : K) + 1) := by dsimp only [N]; push_cast; ring
  have hm1 : ((m + 1 : ℕ) : K) = (m : K) + 1 := Nat.cast_succ m
  linear_combination -2 * (α + (m : K) + 1) * htop + ((m : K) + 1) * Ring.choose N (m + 1) * hN -
    4 * ((m : K) + 1) * Ring.choose N (m + 1) * hm1

end Definition

section RecurrenceCoeffs

variable {K : Type*} [Field K]

/-- Three-term recurrence shift coefficient `\beta_n(\alpha, \beta)`. -/
def monicJacobiRecBeta (α β : K) (n : ℕ) : K :=
  (β ^ 2 - α ^ 2) / ((α + β + 2 * (n : K)) * (α + β + 2 * (n : K) + 2))

/-- Definitional formula for `Polynomial.monicJacobiRecBeta`. -/
theorem monicJacobiRecBeta_def (α β : K) (n : ℕ) : monicJacobiRecBeta α β n =
    (β ^ 2 - α ^ 2) / ((α + β + 2 * (n : K)) * (α + β + 2 * (n : K) + 2)) := (rfl)

/-- Three-term recurrence sub-diagonal coefficient `\gamma_n(\alpha, \beta)`. -/
def monicJacobiRecGamma (α β : K) (n : ℕ) : K :=
  4 * (n : K) * (α + n) * (β + n) * (α + β + n) /
    ((α + β + 2 * (n : K) - 1) * (α + β + 2 * (n : K)) ^ 2 * (α + β + 2 * (n : K) + 1))

/-- Definitional formula for `Polynomial.monicJacobiRecGamma`. -/
theorem monicJacobiRecGamma_def (α β : K) (n : ℕ) : monicJacobiRecGamma α β n =
    4 * (n : K) * (α + n) * (β + n) * (α + β + n) /
      ((α + β + 2 * (n : K) - 1) * (α + β + 2 * (n : K)) ^ 2 * (α + β + 2 * (n : K) + 1)) := (rfl)

@[simp] theorem monicJacobiRecGamma_zero (α β : K) :
    monicJacobiRecGamma α β 0 = 0 := by simp [monicJacobiRecGamma_def]

/-- First structure relation diagonal coefficient `\hat{\beta}_n(\alpha, \beta)`. -/
def monicJacobiStructBetaHat (α β : K) (n : ℕ) : K :=
  2 * (n : K) * (α - β) * (α + β + n + 1) / ((α + β + 2 * (n : K)) * (α + β + 2 * (n : K) + 2))

/-- Definitional formula for `Polynomial.monicJacobiStructBetaHat`. -/
theorem monicJacobiStructBetaHat_def (α β : K) (n : ℕ) : monicJacobiStructBetaHat α β n =
    2 * (n : K) * (α - β) * (α + β + n + 1) /
      ((α + β + 2 * (n : K)) * (α + β + 2 * (n : K) + 2)) := (rfl)

@[simp] theorem monicJacobiStructBetaHat_zero (α β : K) :
    monicJacobiStructBetaHat α β 0 = 0 := by simp [monicJacobiStructBetaHat_def]

/-- First structure relation sub-diagonal coefficient `\hat{\gamma}_n(\alpha, \beta)`. -/
def monicJacobiStructGammaHat (α β : K) (n : ℕ) : K :=
  4 * (n : K) * (α + n) * (β + n) * (α + β + n) * (α + β + n + 1) /
    ((α + β + 2 * (n : K) - 1) * (α + β + 2 * (n : K)) ^ 2 * (α + β + 2 * (n : K) + 1))

/-- Definitional formula for `Polynomial.monicJacobiStructGammaHat`. -/
theorem monicJacobiStructGammaHat_def (α β : K) (n : ℕ) : monicJacobiStructGammaHat α β n =
    4 * (n : K) * (α + n) * (β + n) * (α + β + n) * (α + β + n + 1) /
      ((α + β + 2 * (n : K) - 1) * (α + β + 2 * (n : K)) ^ 2 * (α + β + 2 * (n : K) + 1)) := (rfl)

@[simp] theorem monicJacobiStructGammaHat_zero (α β : K) :
    monicJacobiStructGammaHat α β 0 = 0 := by simp [monicJacobiStructGammaHat_def]

/-- Second structure relation diagonal coefficient `\tilde{\beta}_n(\alpha, \beta)`. -/
def monicJacobiStructBetaTilde (α β : K) (n : ℕ) : K :=
  (2 * (n : K) + 2) * (α - β) / ((α + β + 2 * (n : K)) * (α + β + 2 * (n : K) + 2))

/-- Definitional formula for `Polynomial.monicJacobiStructBetaTilde`. -/
theorem monicJacobiStructBetaTilde_def (α β : K) (n : ℕ) : monicJacobiStructBetaTilde α β n =
    (2 * (n : K) + 2) * (α - β) / ((α + β + 2 * (n : K)) * (α + β + 2 * (n : K) + 2)) := (rfl)

/-- Second structure relation sub-diagonal coefficient `\tilde{\gamma}_n(\alpha, \beta)`. -/
def monicJacobiStructGammaTilde (α β : K) (n : ℕ) : K :=
  -(4 * (n : K) * ((n : K) + 1) * (α + n) * (β + n)) /
    ((α + β + 2 * (n : K) - 1) * (α + β + 2 * (n : K)) ^ 2 * (α + β + 2 * (n : K) + 1))

/-- Definitional formula for `Polynomial.monicJacobiStructGammaTilde`. -/
theorem monicJacobiStructGammaTilde_def (α β : K) (n : ℕ) : monicJacobiStructGammaTilde α β n =
    -(4 * (n : K) * ((n : K) + 1) * (α + n) * (β + n)) /
      ((α + β + 2 * (n : K) - 1) * (α + β + 2 * (n : K)) ^ 2 * (α + β + 2 * (n : K) + 1)) := (rfl)

@[simp] theorem monicJacobiStructGammaTilde_zero (α β : K) :
    monicJacobiStructGammaTilde α β 0 = 0 := by simp [monicJacobiStructGammaTilde_def]

end RecurrenceCoeffs

section RecurrenceAndStructure

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma denom_four_ne_zero {α β s : K} {m : ℕ}
    (hs : s = α + β + 2 * ((m + 1 : ℕ) : K))
    (hreg : ∀ j, m + 1 ≤ j → j ≤ 2 * m + 4 → α + β + (j : K) ≠ 0) :
    s - 1 ≠ 0 ∧ s ≠ 0 ∧ s + 1 ≠ 0 ∧ s + 2 ≠ 0 := by
  subst hs
  exact ⟨by convert hreg (2 * m + 1) (by omega) (by omega) using 1; push_cast; ring,
    by convert hreg (2 * m + 2) (by omega) (by omega) using 1; push_cast; ring,
    by convert hreg (2 * m + 3) (by omega) (by omega) using 1; push_cast; ring,
    by convert hreg (2 * m + 4) (by omega) (by omega) using 1; push_cast; ring⟩

/-- Degree-two monic Jacobi recurrence with the removable `α + β + 1` factor cancelled, valid
whenever `α + β + 2`, `α + β + 3`, and `α + β + 4` are nonzero (including `α + β + 1 = 0`). -/
theorem monicJacobiPoly_two (α β : K)
    (hd2 : α + β + 2 ≠ 0) (hd3 : α + β + 3 ≠ 0) (hd4 : α + β + 4 ≠ 0) :
    monicJacobiPoly K α β 2 =
      (X - C (monicJacobiRecBeta α β 1)) * monicJacobiPoly K α β 1 -
        C (4 * (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3))) := by
  have hcl := jacobiPoly_three_term_cleared K α β 0
  have hreg1 : ∀ k : ℕ, k < 1 → (k : K) + (1 : ℕ) + α + β + 1 ≠ 0 := fun k hk ↦ by
    obtain rfl : k = 0 := by omega
    convert hd2 using 1; push_cast; ring
  have hreg2 : ∀ k : ℕ, k < 2 → (k : K) + (2 : ℕ) + α + β + 1 ≠ 0 := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · convert hd3 using 1; push_cast; ring
    · convert hd4 using 1; push_cast; ring
  rw [jacobiPoly_eq_C_mul_monic α β 2 hreg2, jacobiPoly_eq_C_mul_monic α β 1 hreg1,
    jacobiPoly_zero] at hcl
  have hch2 : Ring.choose (α + β + 2 * ((2 : ℕ) : K)) 2 = (α + β + 4) * (α + β + 3) / 2 := by
    have h2 := ring_choose_succ_mul_eq_top (α + β + 4) 1
    simp only [Nat.cast_one, Ring.choose_one_right] at h2
    rw [show α + β + 2 * ((2 : ℕ) : K) = α + β + 4 by push_cast; ring]
    field_simp; linear_combination h2
  rw [show Ring.choose (α + β + 2 * ((1 : ℕ) : K)) 1 = α + β + 2 by simp, hch2] at hcl
  simp only [Nat.cast_zero, mul_zero, zero_add, mul_one] at hcl
  set D : K := (α + β + 2) ^ 2 * (α + β + 3) * (α + β + 4) / 2
  have hDne : D ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd2) hd3) hd4) two_ne_zero
  have hB : (α + β + 3) * (α ^ 2 - β ^ 2) * ((α + β + 2) / (2 : K) ^ 1) =
      -(D * monicJacobiRecBeta α β 1) := by
    rw [monicJacobiRecBeta_def]; dsimp only [D]
    rw [show α + β + 2 * ((1 : ℕ) : K) = α + β + 2 by push_cast; ring,
      show α + β + 2 + 2 = α + β + 4 by ring]; field_simp [hd2, hd4]; ring
  have hG : 2 * (1 + α) * (1 + β) * (α + β + 4) =
      D * (4 * (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3))) := by
    dsimp only [D]; field_simp [hd2, hd3]; ring
  rw [C_mul_C_mul _ (show 2 * 2 * (α + β + 2) * (α + β + 2) *
      ((α + β + 4) * (α + β + 3) / 2 / (2 : K) ^ 2) = D by dsimp only [D]; ring),
    show C (α + β + 3) * (C ((α + β + 2) * (α + β + 4)) * X + C (α ^ 2 - β ^ 2)) *
        (C ((α + β + 2) / (2 : K) ^ 1) * monicJacobiPoly K α β 1) =
      C ((α + β + 3) * ((α + β + 2) * (α + β + 4)) * ((α + β + 2) / (2 : K) ^ 1)) *
        (X * monicJacobiPoly K α β 1) +
      C ((α + β + 3) * (α ^ 2 - β ^ 2) * ((α + β + 2) / (2 : K) ^ 1)) *
        monicJacobiPoly K α β 1 by simp only [map_mul]; ring,
    show (α + β + 3) * ((α + β + 2) * (α + β + 4)) * ((α + β + 2) / (2 : K) ^ 1) = D by
      dsimp only [D]; ring, hB, hG, map_neg, map_mul C D, map_mul C D] at hcl
  apply mul_left_cancel₀ (C_ne_zero.mpr hDne); linear_combination hcl

/-- Three-term recurrence for monic Jacobi polynomials at degree `n + 2`:
`\widehat{P}_{n + 2} = (X - \beta_{n + 1}) \widehat{P}_{n + 1} - \gamma_{n + 1} \widehat{P}_n`. -/
theorem monicJacobiPoly_three_term_succ (α β : K) (n : ℕ)
    (hreg : ∀ m, n + 1 ≤ m → m ≤ 2 * n + 4 → α + β + (m : K) ≠ 0) :
    monicJacobiPoly K α β (n + 2) =
      (X - C (monicJacobiRecBeta α β (n + 1))) * monicJacobiPoly K α β (n + 1) -
        C (monicJacobiRecGamma α β (n + 1)) * monicJacobiPoly K α β n := by
  set s : K := α + β + 2 * ((n + 1 : ℕ) : K)
  obtain ⟨hsm1, hs0, hs1, hs2⟩ := denom_four_ne_zero (s := s) rfl hreg
  have hreg0 := reg_of_interval (n := n) (by omega) (by omega) hreg
  have hreg1 := reg_of_interval (n := n + 1) (by omega) (by omega) hreg
  have hreg2 := reg_of_interval (n := n + 2) (by omega) (by omega) hreg
  set c0 : K := Ring.choose (α + β + 2 * (n : K)) n / (2 : K) ^ n
  set c1 : K := Ring.choose (α + β + 2 * ((n + 1 : ℕ) : K)) (n + 1) / (2 : K) ^ (n + 1)
  set c2 : K := Ring.choose (α + β + 2 * ((n + 2 : ℕ) : K)) (n + 2) / (2 : K) ^ (n + 2)
  have hc1_ne : c1 ≠ 0 := div_ne_zero (ring_choose_jacobi_ne_zero_of_reg α β (n + 1) hreg1)
    (pow_ne_zero (n + 1) two_ne_zero)
  have hrat2 : 2 * ((n : K) + 2) * ((n : K) + α + β + 2) * c2 = (s + 1) * (s + 2) * c1 := by
    have h := jacobi_c_ratio_succ α β (n + 1)
    convert h using 2 <;> (try dsimp only [s, c1, c2]) <;> push_cast <;> ring
  have hrat0 : 2 * ((n : K) + 1) * ((n : K) + α + β + 1) * c1 = (s - 1) * s * c0 := by
    have h := jacobi_c_ratio_succ α β n
    convert h using 2 <;> (try dsimp only [s, c0, c1]) <;> push_cast <;> ring
  set S : K := s * (s + 1) * (s + 2) * c1
  have hcl := jacobiPoly_three_term_cleared K α β n
  rw [jacobiPoly_eq_C_mul_monic α β (n + 2) hreg2, jacobiPoly_eq_C_mul_monic α β (n + 1) hreg1,
    jacobiPoly_eq_C_mul_monic α β n hreg0] at hcl
  have hA : 2 * ((n : K) + 2) * ((n : K) + α + β + 2) * (2 * (n : K) + α + β + 2) * c2 = S := by
    rw [show 2 * (n : K) + α + β + 2 = s by dsimp only [s]; push_cast; ring]
    dsimp only [S]; linear_combination s * hrat2
  have hB : (2 * (n : K) + α + β + 3) * (α ^ 2 - β ^ 2) * c1 =
      -(S * monicJacobiRecBeta α β (n + 1)) := by
    rw [monicJacobiRecBeta_def]; dsimp only [S]
    change _ = -(s * (s + 1) * (s + 2) * c1 * ((β ^ 2 - α ^ 2) / (s * (s + 2))))
    field_simp [hs0, hs2]; dsimp only [s]; push_cast; ring
  have hG : 2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) * (2 * (n : K) + α + β + 4) * c0 =
      S * monicJacobiRecGamma α β (n + 1) := by
    rw [monicJacobiRecGamma_def]; dsimp only [S]
    change _ = s * (s + 1) * (s + 2) * c1 *
      (4 * ((n + 1 : ℕ) : K) * (α + ((n + 1 : ℕ) : K)) * (β + ((n + 1 : ℕ) : K)) *
        (α + β + ((n + 1 : ℕ) : K)) / ((s - 1) * s ^ 2 * (s + 1)))
    rw [show 2 * (n : K) + α + β + 4 = s + 2 by dsimp only [s]; push_cast; ring, Nat.cast_succ]
    field_simp [hsm1, hs0, hs1]
    rw [show 2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) * s * c0 * (s - 1) =
        2 * ((n : K) + 1 + α) * ((n : K) + 1 + β) * ((s - 1) * s * c0) by ring, ← hrat0]; ring
  rw [C_mul_C_mul _ hA, C_mul_C_mul _ hG,
    show C (2 * (n : K) + α + β + 3) *
        (C ((2 * (n : K) + α + β + 2) * (2 * (n : K) + α + β + 4)) * X + C (α ^ 2 - β ^ 2)) *
        (C c1 * monicJacobiPoly K α β (n + 1)) =
      C ((2 * (n : K) + α + β + 3) * ((2 * (n : K) + α + β + 2) * (2 * (n : K) + α + β + 4)) * c1) *
        (X * monicJacobiPoly K α β (n + 1)) +
      C ((2 * (n : K) + α + β + 3) * (α ^ 2 - β ^ 2) * c1) * monicJacobiPoly K α β (n + 1) by
      simp only [map_mul]; ring,
    show (2 * (n : K) + α + β + 3) * ((2 * (n : K) + α + β + 2) * (2 * (n : K) + α + β + 4)) * c1 =
      S by dsimp only [S, s]; push_cast; ring, hB, map_neg, map_mul C S, map_mul C S] at hcl
  apply mul_left_cancel₀
    (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hs2) hc1_ne))
  linear_combination hcl

/-- Three-term recurrence for monic Jacobi polynomials valid for all `n : ℕ` (including `n = 0`). -/
theorem monicJacobiPoly_three_term (α β : K) (n : ℕ)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n + 2 → α + β + (m : K) ≠ 0) :
    monicJacobiPoly K α β (n + 1) =
      (X - C (monicJacobiRecBeta α β n)) * monicJacobiPoly K α β n -
        C (monicJacobiRecGamma α β n) * monicJacobiPoly K α β (n - 1) := by
  cases n with
  | zero =>
    have h0 : α + β ≠ 0 := by simpa using hreg 0 le_rfl (by omega)
    have h2 : α + β + 2 ≠ 0 := by simpa using hreg 2 (by omega) (by omega)
    rw [monicJacobiPoly_one α β h2, monicJacobiPoly_zero, monicJacobiRecGamma_zero,
      monicJacobiRecBeta_def]
    simp only [Nat.cast_zero, mul_zero, add_zero, map_zero, sub_zero, mul_one]
    rw [sub_eq_add_neg (X : K[X]), ← map_neg]; congr 2; field_simp [h0, h2]; ring
  | succ m => exact monicJacobiPoly_three_term_succ α β m (fun k h1 h2 ↦ hreg k h1 (by omega))

/-- Auxiliary differential-shift identity connecting `(\widehat{P}_n^{(\alpha, \beta)})'` to
`\widehat{P}_{n + 1}^{(\alpha - 1, \beta - 1)}`. -/
theorem monicJacobiPoly_deriv_shift_lower (α β : K) (n : ℕ)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n → α + β + (m : K) ≠ 0) :
    (1 - X ^ 2) * (monicJacobiPoly K α β n).derivative +
      (C (β - α) - C (α + β) * X) * monicJacobiPoly K α β n =
      -C (α + β + (n : K)) * monicJacobiPoly K (α - 1) (β - 1) (n + 1) := by
  have hreg' : ∀ k < n + 1, (k : K) + (n + 1 : ℕ) + (α - 1) + (β - 1) + 1 ≠ 0 := fun k hk ↦ by
    convert hreg (k + n) (by omega) (by omega) using 1; push_cast; ring
  have hder := derivative_monicJacobiPoly_succ (α - 1) (β - 1) n hreg'
  simp only [sub_add_cancel] at hder
  have hode := monicJacobiPoly_ode (α - 1) (β - 1) (n + 1)
  rw [hder, derivative_C_mul] at hode
  apply mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n : ((n : K) + 1) ≠ 0))
  rw [show (β - 1) - (α - 1) = β - α by ring, show (α - 1) + (β - 1) + 2 = α + β by ring,
    show ((n + 1 : ℕ) : K) * ((α - 1) + (β - 1) + ((n + 1 : ℕ) : K) + 1) =
      ((n : K) + 1) * (α + β + (n : K)) by push_cast; ring, map_mul] at hode
  linear_combination hode

/-- Second structure relation for monic Jacobi polynomials:
`\widehat{P}_{n + 1}^{(\alpha - 1, \beta - 1)} = \widehat{P}_{n + 1} +
  \tilde{\beta}_n \widehat{P}_n + \tilde{\gamma}_n \widehat{P}_{n - 1}`. -/
theorem monicJacobiPoly_second_structure (α β : K) (n : ℕ)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n + 2 → α + β + (m : K) ≠ 0) :
    monicJacobiPoly K (α - 1) (β - 1) (n + 1) =
      monicJacobiPoly K α β (n + 1) +
        C (monicJacobiStructBetaTilde α β n) * monicJacobiPoly K α β n +
        C (monicJacobiStructGammaTilde α β n) * monicJacobiPoly K α β (n - 1) := by
  cases n with
  | zero =>
    have h0 : α + β ≠ 0 := by simpa using hreg 0 le_rfl (by omega)
    have h2 : α + β + 2 ≠ 0 := by simpa using hreg 2 (by omega) (by omega)
    have h0' : (α - 1) + (β - 1) + 2 ≠ 0 := by convert h0 using 1; ring
    rw [monicJacobiPoly_one (α - 1) (β - 1) h0', monicJacobiPoly_one α β h2,
      monicJacobiPoly_zero, monicJacobiStructGammaTilde_zero, monicJacobiStructBetaTilde_def]
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, map_zero, mul_one, add_assoc, ← map_add]
    congr 2; rw [show α - 1 + (β - 1 + 2) = α + β by ring, show α + (β + 2) = α + β + 2 by ring]
    field_simp [h0, h2]; ring
  | succ m =>
    set s : K := α + β + 2 * ((m + 1 : ℕ) : K)
    obtain ⟨hsm1, hs0, hs1, hs2⟩ :=
      denom_four_ne_zero (s := s) rfl (fun j h1 h2 ↦ hreg j h1 (by omega))
    have hreg0 := reg_of_interval (n := m) (by omega) (by omega) hreg
    have hreg1 := reg_of_interval (n := m + 1) (by omega) (by omega) hreg
    have hreg2 := reg_of_interval (n := m + 2) (by omega) (by omega) hreg
    have hreg_lo : ∀ k < m + 2, (k : K) + (m + 2 : ℕ) + (α - 1) + (β - 1) + 1 ≠ 0 := fun k hk ↦ by
      convert hreg (k + m + 1) (by omega) (by omega) using 1; push_cast; ring
    set c0 : K := Ring.choose (α + β + 2 * (m : K)) m / (2 : K) ^ m
    set c1 : K := Ring.choose (α + β + 2 * ((m + 1 : ℕ) : K)) (m + 1) / (2 : K) ^ (m + 1)
    set c2 : K := Ring.choose (α + β + 2 * ((m + 2 : ℕ) : K)) (m + 2) / (2 : K) ^ (m + 2)
    set clo : K :=
      Ring.choose ((α - 1) + (β - 1) + 2 * ((m + 2 : ℕ) : K)) (m + 2) / (2 : K) ^ (m + 2)
    have hclo_ne : clo ≠ 0 := div_ne_zero
      (ring_choose_jacobi_ne_zero_of_reg (α - 1) (β - 1) (m + 2) hreg_lo)
      (pow_ne_zero (m + 2) two_ne_zero)
    have hrat_lo1 : 2 * ((m : K) + 2) * clo = (α + β + (m : K) + 1) * c1 := by
      have h := jacobi_c_lower_shift α β (m + 1); convert h using 2 <;> push_cast <;> ring
    have hrat_21 : 2 * ((m : K) + 2) * (α + β + (m : K) + 2) * c2 = (s + 1) * (s + 2) * c1 := by
      have h := jacobi_c_ratio_succ α β (m + 1)
      convert h using 2 <;> (try dsimp only [s, c1, c2]) <;> push_cast <;> ring
    have h2m : 2 * ((m : K) + 2) ≠ 0 := mul_ne_zero two_ne_zero (by
      rw [show (m : K) + 2 = ((m + 2 : ℕ) : K) by push_cast; ring]
      exact_mod_cast Nat.succ_ne_zero (m + 1))
    have hrat_lo2 :
        (α + β + (m : K) + 1) * (α + β + (m : K) + 2) * c2 = (s + 1) * (s + 2) * clo :=
      mul_left_cancel₀ h2m
        (by linear_combination (α + β + (m : K) + 1) * hrat_21 - (s + 1) * (s + 2) * hrat_lo1)
    have hrat_01 : 2 * ((m : K) + 1) * (α + β + (m : K) + 1) * c1 = (s - 1) * s * c0 := by
      have h := jacobi_c_ratio_succ α β m
      convert h using 2; dsimp only [s, c0, c1]; push_cast; ring
    have hrat_lo0 : 4 * ((m : K) + 1) * ((m : K) + 2) * clo = (s - 1) * s * c0 := by
      linear_combination 2 * ((m : K) + 1) * hrat_lo1 + hrat_01
    have hA' : C (s + 1) * jacobiPoly K (α - 1) (β - 1) (m + 2) =
        C (α + β + (m : K) + 1) * jacobiPoly K α (β - 1) (m + 2) -
          C (β + (m : K) + 1) * jacobiPoly K α (β - 1) (m + 1) := by
      convert jacobiPoly_param_shift_alpha_cleared K α (β - 1) (m + 1) using 2 <;>
        (congr 1; try dsimp only [s]) <;> push_cast <;> ring_nf
    have hB1' : C (s + 2) * jacobiPoly K α (β - 1) (m + 2) =
        C (α + β + (m : K) + 2) * jacobiPoly K α β (m + 2) +
          C (α + (m : K) + 2) * jacobiPoly K α β (m + 1) := by
      convert jacobiPoly_param_shift_beta_cleared K α β (m + 1) using 2 <;>
        (congr 1; try dsimp only [s]) <;> push_cast <;> ring_nf
    have hB0' : C s * jacobiPoly K α (β - 1) (m + 1) =
        C (α + β + (m : K) + 1) * jacobiPoly K α β (m + 1) +
          C (α + (m : K) + 1) * jacobiPoly K α β m := by
      convert jacobiPoly_param_shift_beta_cleared K α β m using 2 <;>
        (congr 1; try dsimp only [s]) <;> push_cast <;> ring_nf
    have hcomb : C (s * (s + 1) * (s + 2)) * jacobiPoly K (α - 1) (β - 1) (m + 2) =
        C (s * (α + β + (m : K) + 1) * (α + β + (m : K) + 2)) * jacobiPoly K α β (m + 2) +
        C ((s * (α + (m : K) + 2) - (s + 2) * (β + (m : K) + 1)) * (α + β + (m : K) + 1)) *
          jacobiPoly K α β (m + 1) -
        C ((s + 2) * (β + (m : K) + 1) * (α + (m : K) + 1)) * jacobiPoly K α β m := by
      simp only [map_mul, map_sub]
      linear_combination C s * C (s + 2) * hA' +
        C s * C (α + β + (m : K) + 1) * hB1' - C (s + 2) * C (β + (m : K) + 1) * hB0'
    rw [jacobiPoly_eq_C_mul_monic (α - 1) (β - 1) (m + 2) hreg_lo,
      jacobiPoly_eq_C_mul_monic α β (m + 2) hreg2, jacobiPoly_eq_C_mul_monic α β (m + 1) hreg1,
      jacobiPoly_eq_C_mul_monic α β m hreg0] at hcomb
    set S : K := s * (s + 1) * (s + 2) * clo
    have hCB : (s * (α + (m : K) + 2) - (s + 2) * (β + (m : K) + 1)) *
        (α + β + (m : K) + 1) * c1 = S * monicJacobiStructBetaTilde α β (m + 1) := by
      rw [monicJacobiStructBetaTilde_def]; dsimp only [S]
      change _ = s * (s + 1) * (s + 2) * clo * ((2 * ((m + 1 : ℕ) : K) + 2) * (α - β) /
        (s * (s + 2)))
      field_simp [hs0, hs2]
      rw [show s * (α + (m : K) + 2) - (s + 2) * (β + (m : K) + 1) = (s + 1) * (α - β) by
        dsimp only [s]; push_cast; ring, Nat.cast_succ]
      linear_combination -(s + 1) * (α - β) * hrat_lo1
    have hCG : (s + 2) * (β + (m : K) + 1) * (α + (m : K) + 1) * c0 =
        -(S * monicJacobiStructGammaTilde α β (m + 1)) := by
      rw [monicJacobiStructGammaTilde_def]; dsimp only [S]
      change _ = -(s * (s + 1) * (s + 2) * clo *
        (-(4 * ((m + 1 : ℕ) : K) * (((m + 1 : ℕ) : K) + 1) * (α + ((m + 1 : ℕ) : K)) *
          (β + ((m + 1 : ℕ) : K))) / ((s - 1) * s ^ 2 * (s + 1))))
      field_simp [hsm1, hs0, hs1]; rw [Nat.cast_succ]
      rw [show s * (β + (m : K) + 1) * (α + (m : K) + 1) * c0 * (s - 1) =
          (β + (m : K) + 1) * (α + (m : K) + 1) * ((s - 1) * s * c0) by ring, ← hrat_lo0]; ring
    rw [C_mul_C_mul _ (rfl : s * (s + 1) * (s + 2) * clo = S),
      C_mul_C_mul _ (show s * (α + β + (m : K) + 1) * (α + β + (m : K) + 2) * c2 = S by
        dsimp only [S]; linear_combination s * hrat_lo2),
      C_mul_C_mul _ hCB, C_mul_C_mul _ hCG, map_neg, map_mul C S, map_mul C S] at hcomb
    apply mul_left_cancel₀
      (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hs2) hclo_ne))
    simp only [Nat.add_sub_cancel]; linear_combination hcomb

/-- First structure relation for monic Jacobi polynomials:
`(1 - X^2) (\widehat{P}_n)' = -n \widehat{P}_{n + 1} +
  \hat{\beta}_n \widehat{P}_n + \hat{\gamma}_n \widehat{P}_{n - 1}`. -/
theorem monicJacobiPoly_first_structure (α β : K) (n : ℕ)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n + 2 → α + β + (m : K) ≠ 0) :
    (1 - X ^ 2) * (monicJacobiPoly K α β n).derivative =
      -C (n : K) * monicJacobiPoly K α β (n + 1) +
        C (monicJacobiStructBetaHat α β n) * monicJacobiPoly K α β n +
        C (monicJacobiStructGammaHat α β n) * monicJacobiPoly K α β (n - 1) := by
  cases n with
  | zero =>
    simp [monicJacobiPoly_zero, monicJacobiStructBetaHat_zero, monicJacobiStructGammaHat_zero]
  | succ m =>
    set n : ℕ := m + 1; set s : K := α + β + 2 * (n : K)
    obtain ⟨hsm1, hs0, hs1, hs2⟩ :=
      denom_four_ne_zero (s := s) rfl (fun j h1 h2 ↦ hreg j h1 (by omega))
    have haux := monicJacobiPoly_deriv_shift_lower α β n (fun k h1 h2 ↦ hreg k h1 (by omega))
    have hsec := monicJacobiPoly_second_structure α β n hreg
    have hrec := monicJacobiPoly_three_term α β n hreg
    have hB : C (α + β) * C (monicJacobiRecBeta α β n) -
        C (α + β + (n : K)) * C (monicJacobiStructBetaTilde α β n) - C (β - α) =
        C (monicJacobiStructBetaHat α β n) := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_sub]; congr 1
      rw [monicJacobiRecBeta_def, monicJacobiStructBetaTilde_def, monicJacobiStructBetaHat_def]
      change (α + β) * ((β ^ 2 - α ^ 2) / (s * (s + 2))) -
        (α + β + (n : K)) * ((2 * (n : K) + 2) * (α - β) / (s * (s + 2))) - (β - α) =
        2 * (n : K) * (α - β) * (α + β + (n : K) + 1) / (s * (s + 2))
      field_simp [hs0, hs2]; dsimp only [s]; ring
    have hG : C (α + β) * C (monicJacobiRecGamma α β n) -
        C (α + β + (n : K)) * C (monicJacobiStructGammaTilde α β n) =
        C (monicJacobiStructGammaHat α β n) := by
      rw [← map_mul, ← map_mul, ← map_sub]; congr 1
      rw [monicJacobiRecGamma_def, monicJacobiStructGammaTilde_def, monicJacobiStructGammaHat_def]
      change (α + β) * (4 * (n : K) * (α + n) * (β + n) * (α + β + n) / ((s - 1) * s ^ 2 * (s + 1)))
        - (α + β + (n : K)) * (-(4 * (n : K) * ((n : K) + 1) * (α + n) * (β + n)) /
          ((s - 1) * s ^ 2 * (s + 1))) = 4 * (n : K) * (α + n) * (β + n) * (α + β + n) *
          (α + β + n + 1) / ((s - 1) * s ^ 2 * (s + 1))
      field_simp [hsm1, hs0, hs1]; ring
    have hC : C (α + β) - C (α + β + (n : K)) = -C (n : K) := by
      rw [← map_sub, ← map_neg]; congr 1; ring
    linear_combination haux - C (α + β + (n : K)) * hsec - C (α + β) * hrec +
      hC * monicJacobiPoly K α β (n + 1) + hB * monicJacobiPoly K α β n +
      hG * monicJacobiPoly K α β (n - 1)

end RecurrenceAndStructure

section NegativeIntegerFactorization

variable {K : Type*} [Field K] [CharZero K]

/-- Negative-integer left-parameter factorization for classical Jacobi polynomials: for `k ≤ n`,
`P_n^{(-k, \beta)}(X) =
  (\binom{n + \beta}{k} / \binom{n}{k}) ((X - 1)/2)^k P_{n - k}^{(k, \beta)}(X)`. -/
theorem jacobiPoly_neg_nat_left (β : K) {k n : ℕ} (hkn : k ≤ n) :
    jacobiPoly K (-(k : K)) β n =
      C (Ring.choose ((n : K) + β) k / (n.choose k : K)) *
        (C (2 : K)⁻¹ * (X - 1)) ^ k * jacobiPoly K (k : K) β (n - k) := by
  rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, mul_sum,
    show n + 1 = k + (n - k + 1) by omega, sum_range_add]
  have hlow : ∑ j ∈ range k, C (Ring.choose (-(k : K) + (n : K)) (n - j) *
      Ring.choose ((n : K) + -(k : K) + β + (j : K)) j) * (C (2 : K)⁻¹ * (X - 1)) ^ j = 0 := by
    refine sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := mem_range.mp hj
    rw [show -(k : K) + (n : K) = ((n - k : ℕ) : K) by rw [Nat.cast_sub hkn]; ring,
      Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [hlow, zero_add]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrle : r ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [pow_add]
  have hscalar :
      Ring.choose (-(k : K) + (n : K)) (n - (k + r)) *
          Ring.choose ((n : K) + -(k : K) + β + ((k + r : ℕ) : K)) (k + r) =
        Ring.choose ((n : K) + β) k / (n.choose k : K) *
          (Ring.choose ((k : K) + ((n - k : ℕ) : K)) (n - k - r) *
            Ring.choose (((n - k : ℕ) : K) + (k : K) + β + (r : K)) r) := by
    rw [show -(k : K) + (n : K) = ((n - k : ℕ) : K) by rw [Nat.cast_sub hkn]; ring,
      show (k : K) + ((n - k : ℕ) : K) = (n : K) by rw [Nat.cast_sub hkn]; ring,
      show (n : K) + -(k : K) + β + ((k + r : ℕ) : K) = (n : K) + β + (r : K) by push_cast; ring,
      show ((n - k : ℕ) : K) + (k : K) + β + (r : K) = (n : K) + β + (r : K) by
        rw [Nat.cast_sub hkn]; ring,
      show n - (k + r) = n - k - r by omega, Ring.choose_natCast, Ring.choose_natCast]
    have hch_rel := Ring.choose_smul_choose ((n : K) + β + (r : K)) (Nat.le_add_left r k)
    rw [nsmul_eq_mul, show k + r - r = k by omega,
      show (n : K) + β + (r : K) - (r : K) = (n : K) + β by ring] at hch_rel
    have hnat_id : (n.choose k) * ((n - k).choose (n - k - r)) =
        ((k + r).choose r) * (n.choose (n - k - r)) := by
      have hA := Nat.choose_mul (n := n) (k := k + r) (s := k) (Nat.le_add_right k r)
      rw [Nat.add_sub_cancel_left,
        show (k + r).choose k = (k + r).choose r by
          simpa [Nat.add_sub_cancel] using Nat.choose_symm (Nat.le_add_left r k)] at hA
      rw [Nat.choose_symm hrle, show n.choose (n - k - r) = n.choose (k + r) by
          rw [← Nat.choose_symm (by omega : k + r ≤ n), show n - (k + r) = n - k - r by omega],
        mul_comm ((k + r).choose r)]
      exact hA.symm
    have hnk_ne : (n.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    have hkr_ne : ((k + r).choose r : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left r k)).ne'
    have hnat_K : (n.choose k : K) * ((n - k).choose (n - k - r) : K) =
        ((k + r).choose r : K) * (n.choose (n - k - r) : K) := by exact_mod_cast hnat_id
    field_simp [hnk_ne]; apply mul_left_cancel₀ hkr_ne
    rw [show ((k + r).choose r : K) * (((n - k).choose (n - k - r) : K) *
          Ring.choose ((n : K) + β + (r : K)) (k + r) * (n.choose k : K)) =
        ((n.choose k : K) * ((n - k).choose (n - k - r) : K)) *
          (((k + r).choose r : K) * Ring.choose ((n : K) + β + (r : K)) (k + r)) by ring,
      hnat_K, hch_rel]; ring
  rw [hscalar, map_mul]; ring

/-- Negative-integer left-parameter factorization for monic Jacobi polynomials: for `k ≤ n`
under regularity,
`\widehat{P}_n^{(-k, \beta)}(X) = (X - 1)^k \widehat{P}_{n - k}^{(k, \beta)}(X)`. -/
theorem monicJacobiPoly_neg_nat_left (β : K) {k n : ℕ} (hkn : k ≤ n)
    (hreg : ∀ j < n, (j : K) + n + (-(k : K)) + β + 1 ≠ 0) :
    monicJacobiPoly K (-(k : K)) β n =
      (X - 1) ^ k * monicJacobiPoly K (k : K) β (n - k) := by
  set N : K := -(k : K) + β + 2 * (n : K)
  have hch_n : Ring.choose N n ≠ 0 := ring_choose_jacobi_ne_zero_of_reg (-(k : K)) β n hreg
  have hch_id := Ring.choose_smul_choose N (Nat.sub_le n k)
  rw [nsmul_eq_mul, Nat.choose_symm hkn, Nat.sub_sub_self hkn,
    show N - ((n - k : ℕ) : K) = (n : K) + β by dsimp only [N]; rw [Nat.cast_sub hkn]; ring]
    at hch_id
  have harg1 : N = (k : K) + β + 2 * ((n - k : ℕ) : K) := by
    dsimp only [N]; rw [Nat.cast_sub hkn]; ring
  have hnk_ne : (n.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hch_nk : Ring.choose N (n - k) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hch_id; exact mul_ne_zero hnk_ne hch_n hch_id
  rw [monicJacobiPoly_def, monicJacobiPoly_def, jacobiPoly_neg_nat_left β hkn, mul_pow,
    ← map_pow, ← harg1]
  have hsc : (2 : K) ^ n / Ring.choose N n * (Ring.choose ((n : K) + β) k / (n.choose k : K)) *
      ((2 : K)⁻¹) ^ k = (2 : K) ^ (n - k) / Ring.choose N (n - k) := by
    rw [show (2 : K) ^ n = (2 : K) ^ k * (2 : K) ^ (n - k) by
        rw [← pow_add, Nat.add_sub_of_le hkn], inv_pow]
    field_simp [hch_n, hnk_ne, hch_nk, pow_ne_zero k two_ne_zero]; linear_combination -hch_id
  change C ((2 : K) ^ n / Ring.choose N n) * _ = _
  rw [show C ((2 : K) ^ n / Ring.choose N n) *
        (C (Ring.choose ((n : K) + β) k / (n.choose k : K)) *
          (C ((2 : K)⁻¹ ^ k) * (X - 1) ^ k) * jacobiPoly K (k : K) β (n - k)) =
      C ((2 : K) ^ n / Ring.choose N n *
        (Ring.choose ((n : K) + β) k / (n.choose k : K)) * ((2 : K)⁻¹) ^ k) *
        ((X - 1) ^ k * jacobiPoly K (k : K) β (n - k)) by simp only [map_mul]; ring, hsc]; ring

/-- Negative-integer right-parameter factorization for monic Jacobi polynomials: for `k ≤ n`
under regularity,
`\widehat{P}_n^{(\alpha, -k)}(X) = (X + 1)^k \widehat{P}_{n - k}^{(\alpha, k)}(X)`. -/
theorem monicJacobiPoly_neg_nat_right (α : K) {k n : ℕ} (hkn : k ≤ n)
    (hreg : ∀ j < n, (j : K) + n + α + (-(k : K)) + 1 ≠ 0) :
    monicJacobiPoly K α (-(k : K)) n =
      (X + 1) ^ k * monicJacobiPoly K α (k : K) (n - k) := by
  have hreg' : ∀ j < n, (j : K) + n + (-(k : K)) + α + 1 ≠ 0 := fun j hj ↦ by
    convert hreg j hj using 1; ring
  have hleft := congrArg (·.comp (-X)) (monicJacobiPoly_neg_nat_left α hkn hreg')
  rw [monicJacobiPoly_comp_neg_X, mul_comp, pow_comp, sub_comp, X_comp, one_comp,
    monicJacobiPoly_comp_neg_X,
    show ((-X : K[X]) - 1) ^ k = C ((-1 : K) ^ k) * (X + 1) ^ k by
      rw [show (-X : K[X]) - 1 = C (-1 : K) * (X + 1) by simp; ring, mul_pow, ← map_pow]] at hleft
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero n (by norm_num : (-1 : K) ≠ 0)))
  rw [hleft, show (-1 : K) ^ n = (-1 : K) ^ k * (-1 : K) ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le hkn], map_mul]; ring

end NegativeIntegerFactorization

section ComplexOrthogonality

open MeasureTheory

/-- The complex-parameter Jacobi weight `(1 - x) ^ α * (1 + x) ^ β` on `ℝ`. -/
def jacobiComplexWeight (α β : ℂ) (x : ℝ) : ℂ :=
  ((1 - x : ℝ) : ℂ) ^ α * ((1 + x : ℝ) : ℂ) ^ β

/-- Definitional formula for `Polynomial.jacobiComplexWeight`. -/
theorem jacobiComplexWeight_def (α β : ℂ) (x : ℝ) :
    jacobiComplexWeight α β x = ((1 - x : ℝ) : ℂ) ^ α * ((1 + x : ℝ) : ℂ) ^ β := (rfl)

private lemma continuousOn_one_sub_cpow_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ContinuousOn (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ s) (Set.Icc (-1) 1) := fun x hx ↦
  ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp; linarith [hx.2])) hs).comp
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousAt
  ).continuousWithinAt

private lemma continuousOn_one_add_cpow_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ContinuousOn (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ s) (Set.Icc (-1) 1) := fun x hx ↦
  ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp; linarith [hx.1])) hs).comp
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt
  ).continuousWithinAt

private lemma hasDerivAt_one_sub_cpow {s : ℂ} {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (s + 1)) (-(s + 1) * ((1 - x : ℝ) : ℂ) ^ s) x := by
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  refine ((((hasDerivAt_id (x : ℂ)).const_sub 1).cpow_const (c := s + 1)
    (Or.inl (by simp [sub_pos.mpr hx]))).comp_ofReal).congr_deriv ?_
  simp only [id_eq, add_sub_cancel_right]; ring

private lemma hasDerivAt_one_add_cpow {s : ℂ} {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (s + 1)) ((s + 1) * ((1 + x : ℝ) : ℂ) ^ s) x := by
  simp only [Complex.ofReal_add, Complex.ofReal_one]
  refine ((((hasDerivAt_id (x : ℂ)).const_add 1).cpow_const (c := s + 1)
    (Or.inl (by simp; linarith))).comp_ofReal).congr_deriv ?_
  simp only [id_eq, add_sub_cancel_right]; ring

private lemma reg_of_complex_re_gt_neg_one {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (n : ℕ) : ∀ k < n, (k : ℂ) + n + α + β + 1 ≠ 0 := fun k hk h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have : (1 : ℝ) ≤ (k : ℝ) + (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + n)
  linarith

/-- Interval integrability on `[-1, 1]` of `jacobiComplexWeight α β x * f x` for any function
`f : ℝ → ℂ` continuous on `[-1, 1]` when `-1 < α.re` and `-1 < β.re`. -/
theorem intervalIntegrable_jacobiComplexWeight_mul {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    IntervalIntegrable (fun x ↦ jacobiComplexWeight α β x * f x) volume (-1) 1 := by
  have hcont_ioo : ContinuousOn (fun x : ℝ ↦ jacobiComplexWeight α β x * f x) (Set.Ioo (-1) 1) := by
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (hf.mono Set.Ioo_subset_Icc_self)
    · exact fun x hx ↦ by simpa using ((((hasDerivAt_id (x : ℂ)).const_sub 1).cpow_const (c := α)
        (Or.inl (by simp [sub_pos.mpr hx.2]))).comp_ofReal).continuousAt.continuousWithinAt
    · exact fun x hx ↦ by simpa using ((((hasDerivAt_id (x : ℂ)).const_add 1).cpow_const (c := β)
        (Or.inl (by simp; linarith [hx.1]))).comp_ofReal).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun x ↦ jacobiComplexWeight α β x * f x)
      (volume.restrict (Set.uIoc (-1 : ℝ) 1)) := by
    have hIoo_ae : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.uIoc (-1 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact MeasureTheory.Ioo_ae_eq_Ioc
    rw [← Measure.restrict_congr_set hIoo_ae]
    exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
  refine (intervalIntegrable_jacobiWeight_mul hα hβ hf.norm).mono_fun' hmeas ?_
  have hIoo_ae : ∀ᵐ x ∂(volume.restrict (Set.uIoc (-1 : ℝ) 1)), x ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)] with x hx1 hx
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  filter_upwards [hIoo_ae] with x hx
  rw [jacobiComplexWeight_def, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2),
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])]

/-- Interval integrability on `[-1, 1]` of `P.eval (x : ℂ) * jacobiComplexWeight α β x` for any
complex polynomial `P : ℂ[X]` when `-1 < α.re` and `-1 < β.re`. -/
theorem intervalIntegrable_jacobiComplexWeight_mul_poly {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (P : ℂ[X]) :
    IntervalIntegrable (fun x : ℝ ↦ P.eval (x : ℂ) * jacobiComplexWeight α β x) volume (-1) 1 := by
  simpa [mul_comm] using intervalIntegrable_jacobiComplexWeight_mul hα hβ
    (P.continuous.comp Complex.continuous_ofReal).continuousOn

private lemma intervalIntegrable_poly_mul_poly {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (P Q : ℂ[X]) : IntervalIntegrable
      (fun x : ℝ ↦ P.eval (x : ℂ) * Q.eval (x : ℂ) * jacobiComplexWeight α β x) volume (-1) 1 := by
  simpa [eval_mul] using intervalIntegrable_jacobiComplexWeight_mul_poly hα hβ (P * Q)

private lemma integral_jacobiComplexWeight {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) :
    ∫ x in (-1 : ℝ)..1, jacobiComplexWeight α β x =
      (2 : ℂ) ^ (α + β + 1) * Complex.Gamma (α + 1) * Complex.Gamma (β + 1) /
        Complex.Gamma (α + β + 2) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ α * (((2 : ℝ) - t : ℝ) : ℂ) ^ β) (1 : ℝ) (a := (-1 : ℝ)) (b := 1)
  rw [sub_self, show (1 : ℝ) - (-1) = 2 by norm_num] at hsub
  have heq : (∫ x in (-1 : ℝ)..1, jacobiComplexWeight α β x) =
      ∫ t in (0 : ℝ)..2, (t : ℂ) ^ ((α + 1) - 1) * (((2 : ℝ) : ℂ) - (t : ℂ)) ^ ((β + 1) - 1) := by
    rw [intervalIntegral.integral_congr (g := fun x ↦
        ((1 - x : ℝ) : ℂ) ^ α * (((2 : ℝ) - (1 - x) : ℝ) : ℂ) ^ β)
        (fun x _ ↦ by rw [jacobiComplexWeight_def]; congr 3; ring), hsub]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [add_sub_cancel_right]; push_cast; rfl
  rw [heq, Complex.betaIntegral_scaled (α + 1) (β + 1) (by norm_num : (0 : ℝ) < 2),
    Complex.betaIntegral_eq_Gamma_mul_div (α + 1) (β + 1) (by simp; linarith) (by simp; linarith),
    show (α + 1) + (β + 1) - 1 = α + β + 1 by ring,
    show (α + 1) + (β + 1) = α + β + 2 by ring, show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num]; ring

/-- Complex-parameter Jacobi Beta moment formula on `[-1, 1]`. -/
theorem integral_jacobiComplexWeight_mul_one_sub_pow_mul_one_add_pow {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (j k : ℕ) :
    ∫ x in (-1 : ℝ)..1, jacobiComplexWeight α β x * ((1 - (x : ℂ)) ^ j * (1 + (x : ℂ)) ^ k) =
      (2 : ℂ) ^ (α + β + (j : ℂ) + (k : ℂ) + 1) * Complex.Gamma (α + (j : ℂ) + 1) *
        Complex.Gamma (β + (k : ℂ) + 1) / Complex.Gamma (α + β + (j : ℂ) + (k : ℂ) + 2) := by
  have hαj : -1 < (α + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hβk : -1 < (β + (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcongr :
      ∫ x in (-1 : ℝ)..1, jacobiComplexWeight α β x * ((1 - (x : ℂ)) ^ j * (1 + (x : ℂ)) ^ k) =
        ∫ x in (-1 : ℝ)..1, jacobiComplexWeight (α + j) (β + k) x := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ (1 : ℝ) ∧ x ≠ (-1 : ℝ) :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    filter_upwards [hae] with x ⟨hx1, hxm1⟩ _
    have h1x : ((1 - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hx1)
    have hx1' : ((1 + x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 1 + x ≠ 0 by intro h; exact hxm1 (by linarith))
    rw [jacobiComplexWeight_def, jacobiComplexWeight_def, Complex.cpow_add _ _ h1x,
      Complex.cpow_add _ _ hx1', Complex.cpow_natCast, Complex.cpow_natCast]; push_cast; ring
  rw [hcongr, integral_jacobiComplexWeight hαj hβk,
    show α + (j : ℂ) + (β + (k : ℂ)) + 1 = α + β + (j : ℂ) + (k : ℂ) + 1 by ring,
    show α + (j : ℂ) + (β + (k : ℂ)) + 2 = α + β + (j : ℂ) + (k : ℂ) + 2 by ring]

/-- **Complex-parameter Sturm–Liouville orthogonality** of monic Jacobi polynomials on `(-1, 1)`
for all `α β : ℂ` with `-1 < α.re` and `-1 < β.re`. -/
theorem integral_monicJacobiPoly_mul_eq_zero {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (-1 : ℝ)..1, (monicJacobiPoly ℂ α β m).eval (x : ℂ) *
      (monicJacobiPoly ℂ α β n).eval (x : ℂ) * jacobiComplexWeight α β x = 0 := by
  let P := monicJacobiPoly ℂ α β m; let Q := monicJacobiPoly ℂ α β n
  let F : ℝ → ℂ := fun x ↦ ((1 - x : ℝ) : ℂ) ^ (α + 1) * ((1 + x : ℝ) : ℂ) ^ (β + 1) *
    (P.derivative.eval (x : ℂ) * Q.eval (x : ℂ) - P.eval (x : ℂ) * Q.derivative.eval (x : ℂ))
  have hα1 : 0 < (α + 1).re := by simp; linarith
  have hβ1 : 0 < (β + 1).re := by simp; linarith
  have hcont : ContinuousOn F (Set.Icc (-1) 1) :=
    ((continuousOn_one_sub_cpow_of_re_pos hα1).mul (continuousOn_one_add_cpow_of_re_pos hβ1)).mul
      (((P.derivative.continuous.comp Complex.continuous_ofReal).mul
        (Q.continuous.comp Complex.continuous_ofReal)).sub
        ((P.continuous.comp Complex.continuous_ofReal).mul
          (Q.derivative.continuous.comp Complex.continuous_ofReal))).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F
      (((n : ℂ) * (α + β + n + 1) - (m : ℂ) * (α + β + m + 1)) *
        (P.eval (x : ℂ) * Q.eval (x : ℂ) * jacobiComplexWeight α β x)) x := fun x hx ↦ by
    have h1x : ((1 - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hx.2).ne'
    have hx1 : ((1 + x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (0 : ℝ) < 1 + x by linarith [hx.1]).ne'
    have hdW : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (t : ℂ) * Q.eval (t : ℂ) -
        P.eval (t : ℂ) * Q.derivative.eval (t : ℂ)) (P.derivative.derivative.eval (x : ℂ) *
        Q.eval (x : ℂ) - P.eval (x : ℂ) * Q.derivative.derivative.eval (x : ℂ)) x :=
      ((((P.derivative.hasDerivAt (x : ℂ)).comp_ofReal).mul
        ((Q.hasDerivAt (x : ℂ)).comp_ofReal)).sub (((P.hasDerivAt (x : ℂ)).comp_ofReal).mul
        ((Q.derivative.hasDerivAt (x : ℂ)).comp_ofReal))).congr_deriv (by ring)
    refine (((hasDerivAt_one_sub_cpow hx.2).mul (hasDerivAt_one_add_cpow hx.1)).mul hdW).congr_deriv
      ?_
    have hr1 : ((1 - x : ℝ) : ℂ) ^ (α + 1) = (1 - (x : ℂ)) * ((1 - x : ℝ) : ℂ) ^ α := by
      rw [Complex.cpow_add _ _ h1x, Complex.cpow_one, mul_comm]; push_cast; rfl
    have hr2 : ((1 + x : ℝ) : ℂ) ^ (β + 1) = (1 + (x : ℂ)) * ((1 + x : ℝ) : ℂ) ^ β := by
      rw [Complex.cpow_add _ _ hx1, Complex.cpow_one, mul_comm]; push_cast; rfl
    have hev (k : ℕ) : (1 - (x : ℂ) ^ 2) *
          (monicJacobiPoly ℂ α β k).derivative.derivative.eval (x : ℂ) +
        ((β - α) - (α + β + 2) * (x : ℂ)) * (monicJacobiPoly ℂ α β k).derivative.eval (x : ℂ) =
        -((k : ℂ) * (α + β + (k : ℂ) + 1)) * (monicJacobiPoly ℂ α β k).eval (x : ℂ) := by
      simpa [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_neg,
        eval_ofNat] using congrArg (eval (x : ℂ)) (monicJacobiPoly_ode α β k)
    dsimp only [Pi.mul_apply, jacobiComplexWeight]; rw [hr1, hr2]
    linear_combination ((1 - x : ℝ) : ℂ) ^ α * ((1 + x : ℝ) : ℂ) ^ β *
      (Q.eval (x : ℂ) * hev m - P.eval (x : ℂ) * hev n)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv
    ((intervalIntegrable_poly_mul_poly hα hβ P Q).const_mul _)
  have hF1 : F 1 = 0 := by
    have hne : α + 1 ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hα1; linarith
    simp [F, Complex.zero_cpow hne]
  have hFm1 : F (-1) = 0 := by
    have hne : β + 1 ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hβ1; linarith
    simp [F, Complex.zero_cpow hne]
  rw [hF1, hFm1, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have heig : (n : ℂ) * (α + β + n + 1) - (m : ℂ) * (α + β + m + 1) ≠ 0 := by
    rw [show (n : ℂ) * (α + β + n + 1) - (m : ℂ) * (α + β + m + 1) =
      ((n : ℂ) - m) * (n + m + α + β + 1) by ring]
    refine mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hmn.symm)) fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    have : (1 : ℝ) ≤ (n : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + m)
    linarith
  exact (mul_eq_zero.mp hftc).resolve_left heig

/-- Orthogonality of `monicJacobiPoly ℂ α β n` against every complex polynomial of degree `< n`
for `-1 < α.re` and `-1 < β.re`. -/
theorem integral_poly_mul_monicJacobiPoly_eq_zero {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (n : ℕ) {Q : ℂ[X]} (hQ : Q.degree < n) :
    ∫ x in (-1 : ℝ)..1, Q.eval (x : ℂ) * (monicJacobiPoly ℂ α β n).eval (x : ℂ) *
      jacobiComplexWeight α β x = 0 := by
  let P := monicJacobiPoly ℂ α β; let w := jacobiComplexWeight α β
  change ∫ x in (-1 : ℝ)..1, Q.eval (x : ℂ) * (P n).eval (x : ℂ) * w x = 0
  induction hd : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hdn : d < n := by rw [← hd]; rw [degree_eq_natDegree hQ0] at hQ; exact_mod_cast hQ
      have hreg_d := reg_of_complex_re_gt_neg_one hα hβ d
      set c : ℂ := Q.leadingCoeff; set R : ℂ[X] := Q - C c * P d
      have hR_deg : R.degree < (d : WithBot ℕ) := by
        have hQd : Q.degree = (d : WithBot ℕ) := by rw [degree_eq_natDegree hQ0, hd]
        rw [← hQd]
        refine degree_sub_lt_left (by rw [hQd, degree_C_mul (leadingCoeff_ne_zero.mpr hQ0),
          degree_monicJacobiPoly α β d hreg_d]) hQ0 ?_
        rw [leadingCoeff_mul, leadingCoeff_C, (monicJacobiPoly_monic α β d hreg_d).leadingCoeff,
          mul_one]
      have hR_int : ∫ x in (-1 : ℝ)..1, R.eval (x : ℂ) * (P n).eval (x : ℂ) * w x = 0 := by
        by_cases hR0 : R = 0
        · simp [hR0]
        · exact ih R.natDegree (by rw [degree_eq_natDegree hR0] at hR_deg; exact_mod_cast hR_deg)
            (hR_deg.trans (by exact_mod_cast hdn)) rfl
      have hsplit : (fun x : ℝ ↦ Q.eval (x : ℂ) * (P n).eval (x : ℂ) * w x) =
          (fun x : ℝ ↦ R.eval (x : ℂ) * (P n).eval (x : ℂ) * w x +
            c * ((P d).eval (x : ℂ) * (P n).eval (x : ℂ) * w x)) := by
        ext x; rw [show Q = R + C c * P d by dsimp only [R]; ring]
        simp only [eval_add, eval_mul, eval_C]; ring
      rw [hsplit, intervalIntegral.integral_add (intervalIntegrable_poly_mul_poly hα hβ R (P n))
          ((intervalIntegrable_poly_mul_poly hα hβ (P d) (P n)).const_mul c),
        intervalIntegral.integral_const_mul, hR_int,
        integral_monicJacobiPoly_mul_eq_zero hα hβ (ne_of_lt hdn), mul_zero, add_zero]

/-- Degree-zero complex-parameter squared norm of `monicJacobiPoly ℂ α β 0`. -/
theorem integral_monicJacobiPoly_zero_sq {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re) :
    ∫ x in (-1 : ℝ)..1,
      ((monicJacobiPoly ℂ α β 0).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x =
      (2 : ℂ) ^ (α + β + 1) * Complex.Gamma (α + 1) * Complex.Gamma (β + 1) /
        Complex.Gamma (α + β + 2) := by
  simpa [monicJacobiPoly_zero] using integral_jacobiComplexWeight hα hβ

private lemma integral_monicJacobiPoly_succ_sq_of_three_term {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) {k : ℕ} {b g : ℂ}
    (hrec : X * monicJacobiPoly ℂ α β (k + 1) =
      monicJacobiPoly ℂ α β (k + 2) + C b * monicJacobiPoly ℂ α β (k + 1) +
        C g * monicJacobiPoly ℂ α β k) :
    ∫ x in (-1 : ℝ)..1,
        ((monicJacobiPoly ℂ α β (k + 1)).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x =
      g * ∫ x in (-1 : ℝ)..1,
        ((monicJacobiPoly ℂ α β k).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x := by
  let P := monicJacobiPoly ℂ α β
  let w := jacobiComplexWeight α β
  have hreg_k := reg_of_complex_re_gt_neg_one hα hβ k
  have hreg_k1 := reg_of_complex_re_gt_neg_one hα hβ (k + 1)
  set Q : ℂ[X] := P (k + 1) - X * P k
  have hQ_deg : Q.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    have hm1 := monicJacobiPoly_monic α β (k + 1) hreg_k1
    have hd1 := degree_monicJacobiPoly α β (k + 1) hreg_k1
    rw [← hd1]
    refine degree_sub_lt_left (by
      rw [hd1, degree_mul, degree_X, degree_monicJacobiPoly α β k hreg_k]; norm_cast; omega)
      hm1.ne_zero ?_
    rw [hm1.leadingCoeff, leadingCoeff_mul, leadingCoeff_X, one_mul,
      (monicJacobiPoly_monic α β k hreg_k).leadingCoeff]
  have hdiff : (fun x : ℝ ↦ ((P (k + 1)).eval (x : ℂ)) ^ 2 * w x) =
      (fun x : ℝ ↦ Q.eval (x : ℂ) * (P (k + 1)).eval (x : ℂ) * w x +
        (X * P (k + 1)).eval (x : ℂ) * (P k).eval (x : ℂ) * w x) := by
    ext x; simp only [Q, eval_sub, eval_mul, eval_X]; ring
  change ∫ x in (-1 : ℝ)..1, ((P (k + 1)).eval (x : ℂ)) ^ 2 * w x =
    g * ∫ x in (-1 : ℝ)..1, ((P k).eval (x : ℂ)) ^ 2 * w x
  rw [hdiff, intervalIntegral.integral_add (intervalIntegrable_poly_mul_poly hα hβ Q (P (k + 1)))
      (intervalIntegrable_poly_mul_poly hα hβ (X * P (k + 1)) (P k)),
    integral_poly_mul_monicJacobiPoly_eq_zero hα hβ (k + 1) hQ_deg, zero_add, hrec]
  have hfn : (fun x : ℝ ↦ (P (k + 2) + C b * P (k + 1) + C g * P k).eval (x : ℂ) *
        (P k).eval (x : ℂ) * w x) =
      (fun x : ℝ ↦ ((P (k + 2)).eval (x : ℂ) * (P k).eval (x : ℂ) * w x +
        b * ((P (k + 1)).eval (x : ℂ) * (P k).eval (x : ℂ) * w x)) +
        g * (((P k).eval (x : ℂ)) ^ 2 * w x)) := by
    ext x; simp only [eval_add, eval_mul, eval_C]; ring
  have hi2 := intervalIntegrable_poly_mul_poly hα hβ (P (k + 2)) (P k)
  have hi1 := (intervalIntegrable_poly_mul_poly hα hβ (P (k + 1)) (P k)).const_mul b
  have hi0 : IntervalIntegrable (fun x : ℝ ↦ g * (((P k).eval (x : ℂ)) ^ 2 * w x))
      volume (-1) 1 := by
    simpa [sq] using (intervalIntegrable_poly_mul_poly hα hβ (P k) (P k)).const_mul g
  rw [hfn, intervalIntegral.integral_add (hi2.add hi1) hi0, intervalIntegral.integral_add hi2 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_monicJacobiPoly_mul_eq_zero hα hβ (by omega : k + 2 ≠ k),
    integral_monicJacobiPoly_mul_eq_zero hα hβ (by omega : k + 1 ≠ k),
    mul_zero, add_zero, zero_add]

/-- Complex-parameter squared norm of `monicJacobiPoly ℂ α β n` on `(-1, 1)` for all
`α β : ℂ` with `-1 < α.re`, `-1 < β.re`, and `n ≠ 0 ∨ α + β + 1 ≠ 0`. -/
theorem integral_monicJacobiPoly_sq {α β : ℂ} (hα : -1 < α.re) (hβ : -1 < β.re)
    (n : ℕ) (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    ∫ x in (-1 : ℝ)..1,
      ((monicJacobiPoly ℂ α β n).eval (x : ℂ)) ^ 2 * jacobiComplexWeight α β x =
      (2 : ℂ) ^ (2 * (n : ℂ) + α + β + 1) * (n ! : ℂ) *
        Complex.Gamma (α + (n : ℂ) + 1) * Complex.Gamma (β + (n : ℂ) + 1) *
        Complex.Gamma (α + β + (n : ℂ) + 1) /
        (Complex.Gamma (α + β + 2 * (n : ℂ) + 1) * Complex.Gamma (α + β + 2 * (n : ℂ) + 2)) := by
  have hpos : ∀ z : ℂ, 0 < z.re → z ≠ 0 ∧ Complex.Gamma z ≠ 0 := fun z hz ↦
    ⟨fun h0 ↦ by simp [h0] at hz, Complex.Gamma_ne_zero fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]⟩
  have hre : ∀ j : ℕ, 2 ≤ j → 0 < (α + β + (j : ℂ)).re := fun j hj ↦ by
    simp; have : (2 : ℝ) ≤ (j : ℝ) := (by exact_mod_cast hj); linarith
  induction n with
  | zero =>
    have h1 : α + β + 1 ≠ 0 := hn.resolve_left (not_not.mpr rfl)
    rw [integral_monicJacobiPoly_zero_sq hα hβ]
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one]
    have hG1 : Complex.Gamma (α + β + 1) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
      cases m with
      | zero => exact h1 (by simpa using hm)
      | succ m =>
        have hre0 := congrArg Complex.re hm; simp at hre0; linarith [Nat.cast_nonneg (α := ℝ) m]
    field_simp [hG1]
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨hd2, hG2ne⟩ := hpos (α + β + 2) (by simpa using hre 2 le_rfl)
      have hd3 : α + β + 3 ≠ 0 := (hpos (α + β + 3) (by simpa using hre 3 (by omega))).1
      have hd4 : α + β + 4 ≠ 0 := (hpos (α + β + 4) (by simpa using hre 4 (by omega))).1
      have hX1 : X * monicJacobiPoly ℂ α β 1 =
          monicJacobiPoly ℂ α β 2 + C (monicJacobiRecBeta α β 1) * monicJacobiPoly ℂ α β 1 +
            C (4 * (α + 1) * (β + 1) / ((α + β + 2) ^ 2 * (α + β + 3))) *
              monicJacobiPoly ℂ α β 0 := by
        rw [monicJacobiPoly_zero, mul_one]
        linear_combination -(monicJacobiPoly_two α β hd2 hd3 hd4)
      rw [integral_monicJacobiPoly_succ_sq_of_three_term hα hβ hX1,
        integral_monicJacobiPoly_zero_sq hα hβ,
        show (2 : ℂ) ^ (2 * ((0 + 1 : ℕ) : ℂ) + α + β + 1) = 4 * (2 : ℂ) ^ (α + β + 1) by
          rw [show 2 * ((0 + 1 : ℕ) : ℂ) + α + β + 1 = (2 : ℂ) + (α + β + 1) by push_cast; ring,
            Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]; norm_num,
        show ((0 + 1 : ℕ) : ℂ) = 1 by norm_num, show (0 + 1 : ℕ)! = 1 by rfl, Nat.cast_one, mul_one,
        Complex.Gamma_add_one (α + 1) (hpos (α + 1) (by simp; linarith)).1,
        Complex.Gamma_add_one (β + 1) (hpos (β + 1) (by simp; linarith)).1,
        show α + β + 1 + 1 = α + β + 2 by ring, show α + β + 2 * (1 : ℂ) + 1 = (α + β + 2) + 1 by
          ring, show α + β + 2 * (1 : ℂ) + 2 = (α + β + 3) + 1 by ring,
        Complex.Gamma_add_one (α + β + 3) hd3, show α + β + 3 = (α + β + 2) + 1 by ring,
        Complex.Gamma_add_one (α + β + 2) hd2]; field_simp [hd2, hd3, hG2ne]
    | succ m =>
      have hXk1 : X * monicJacobiPoly ℂ α β (m + 1 + 1) =
          monicJacobiPoly ℂ α β (m + 1 + 2) +
            C (monicJacobiRecBeta α β (m + 1 + 1)) * monicJacobiPoly ℂ α β (m + 1 + 1) +
            C (monicJacobiRecGamma α β (m + 1 + 1)) * monicJacobiPoly ℂ α β (m + 1) := by
        have hrec := monicJacobiPoly_three_term α β (m + 1 + 1)
          (fun j hj _ ↦ (hpos _ (hre j (by omega))).1)
        simp only [Nat.add_sub_cancel] at hrec; linear_combination -hrec
      rw [integral_monicJacobiPoly_succ_sq_of_three_term hα hβ hXk1,
        ih (Or.inl (Nat.succ_ne_zero m))]
      generalize m + 1 = k, (by omega : 1 ≤ m + 1) = hk1
      have hlin (a b : ℕ) (hab : 2 ≤ a * k + b) : (α + β + (a : ℂ) * (k : ℂ) + (b : ℂ)) ≠ 0 ∧
          Complex.Gamma (α + β + (a : ℂ) * (k : ℂ) + (b : ℂ)) ≠ 0 := by
        convert hpos _ (hre (a * k + b) hab) using 2 <;> push_cast <;> ring_nf
      have hαk := (hpos (α + (k : ℂ) + 1) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])).1
      have hβk := (hpos (β + (k : ℂ) + 1) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])).1
      have hαβk : α + β + (k : ℂ) + 1 ≠ 0 := by simpa using (hlin 1 1 (by omega)).1
      obtain ⟨hd1, hGd1⟩ : (α + β + 2 * (k : ℂ) + 1) ≠ 0 ∧
          Complex.Gamma (α + β + 2 * (k : ℂ) + 1) ≠ 0 := by simpa using hlin 2 1 (by omega)
      obtain ⟨hd2, hGd2⟩ : (α + β + 2 * (k : ℂ) + 2) ≠ 0 ∧
          Complex.Gamma (α + β + 2 * (k : ℂ) + 2) ≠ 0 := by simpa using hlin 2 2 (by omega)
      have hd3 : α + β + 2 * (k : ℂ) + 3 ≠ 0 := by simpa using (hlin 2 3 (by omega)).1
      have hpow : (2 : ℂ) ^ (2 * ((k + 1 : ℕ) : ℂ) + α + β + 1) =
          4 * (2 : ℂ) ^ (2 * (k : ℂ) + α + β + 1) := by
        rw [show 2 * ((k + 1 : ℕ) : ℂ) + α + β + 1 = (2 : ℂ) + (2 * (k : ℂ) + α + β + 1) by
            push_cast; ring, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]; norm_num
      rw [monicJacobiRecGamma_def, hpow, Nat.factorial_succ k, Nat.cast_mul,
        show α + ((k + 1 : ℕ) : ℂ) + 1 = (α + (k : ℂ) + 1) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hαk,
        show β + ((k + 1 : ℕ) : ℂ) + 1 = (β + (k : ℂ) + 1) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hβk,
        show α + β + ((k + 1 : ℕ) : ℂ) + 1 = (α + β + (k : ℂ) + 1) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hαβk,
        show α + β + 2 * ((k + 1 : ℕ) : ℂ) + 1 = (α + β + 2 * (k : ℂ) + 2) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hd2,
        show α + β + 2 * ((k + 1 : ℕ) : ℂ) + 2 = (α + β + 2 * (k : ℂ) + 3) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hd3, show α + β + 2 * (k : ℂ) + 3 = (α + β + 2 * (k : ℂ) + 2) + 1
          by ring, Complex.Gamma_add_one _ hd2,
        show α + β + 2 * (k : ℂ) + 2 = (α + β + 2 * (k : ℂ) + 1) + 1 by ring,
        Complex.Gamma_add_one _ hd1,
        show α + β + 2 * ((k + 1 : ℕ) : ℂ) - 1 = α + β + 2 * (k : ℂ) + 1 by push_cast; ring,
        show α + β + 2 * ((k + 1 : ℕ) : ℂ) = α + β + 2 * (k : ℂ) + 2 by push_cast; ring]
      push_cast; field_simp [hd1, hd2, hd3, hGd1, hGd2]; ring

end ComplexOrthogonality

section Zeros

private lemma ring_choose_complex_ne_zero_of_re_gt_neg_one {γ : ℂ} (hγ : -1 < γ.re) (n : ℕ) :
    Ring.choose (γ + (n : ℂ)) n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ring_choose_succ_mul_eq_top (γ + ((n + 1 : ℕ) : ℂ)) n
    rw [show γ + ((n + 1 : ℕ) : ℂ) - 1 = γ + (n : ℂ) by push_cast; ring] at h
    have htop : γ + ((n + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
    intro h0; rw [h0, mul_zero] at h; exact mul_ne_zero htop ih h.symm

/-- Every root of `monicJacobiPoly ℂ α β n` has multiplicity at most `1` whenever
`-1 < α.re` and `-1 < β.re`. -/
theorem rootMultiplicity_monicJacobiPoly_le_one {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (n : ℕ) (ω : ℂ) :
    (monicJacobiPoly ℂ α β n).rootMultiplicity ω ≤ 1 := by
  set P := monicJacobiPoly ℂ α β n
  have hreg := reg_of_complex_re_gt_neg_one hα hβ n
  rw [rootMultiplicity_le_iff (monicJacobiPoly_ne_zero α β n hreg) ω 1]
  rintro ⟨Q, hQ⟩
  have hroot : P.eval ω = 0 := by
    simpa [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using congrArg (eval ω) hQ
  have hroot' : P.derivative.eval ω = 0 := by
    have hder := congrArg (fun f ↦ f.derivative.eval ω) hQ
    simpa [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C] using hder
  have hch := ring_choose_jacobi_ne_zero_of_reg α β n hreg
  have h1ne : P.eval 1 ≠ 0 := by
    rw [eval_one_monicJacobiPoly]; exact div_ne_zero (mul_ne_zero (pow_ne_zero n two_ne_zero)
      (ring_choose_complex_ne_zero_of_re_gt_neg_one hα n)) hch
  have hm1ne : P.eval (-1) ≠ 0 := by
    rw [eval_neg_one_monicJacobiPoly]; exact div_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero n (by norm_num)) (pow_ne_zero n two_ne_zero))
      (ring_choose_complex_ne_zero_of_re_gt_neg_one hβ n)) hch
  have hsq : 1 - ω ^ 2 ≠ 0 := by
    rw [show 1 - ω ^ 2 = (1 - ω) * (1 + ω) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (fun h ↦ h1ne (h ▸ hroot)))
      (fun h ↦ hm1ne (by rw [show (-1 : ℂ) = ω by linear_combination -h]; exact hroot))
  have hiter := jacobi_iterated_ode (α + β + 2) (β - α) ((n : ℂ) * (α + β + (n : ℂ) + 1))
    (show (1 - X ^ 2) * P.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * P.derivative +
      C ((n : ℂ) * (α + β + (n : ℂ) + 1)) * P = 0 by linear_combination monicJacobiPoly_ode α β n)
  have hall : ∀ k : ℕ, (derivative^[k] P).eval ω = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simpa using hroot
      | 1 => simpa using hroot'
      | k + 2 =>
        rcases hiter k with ⟨d, hd⟩; have hev := congrArg (eval ω) hd
        simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_one, eval_X, eval_C, eval_zero,
          ih k (by omega), ih (k + 1) (by omega), mul_zero, add_zero] at hev
        exact (mul_eq_zero.mp hev).resolve_left hsq
  have hiter_eq : ∀ (k : ℕ) (f : ℂ[X]), f.natDegree ≤ k →
      derivative^[k] f = C ((k ! : ℂ) * f.coeff k) := fun k ↦ by
    induction k with
    | zero => exact fun f hf ↦ by simpa using eq_C_of_natDegree_le_zero hf
    | succ k ihk =>
      intro f hf
      rw [Function.iterate_succ_apply,
        ihk f.derivative ((natDegree_derivative_le f).trans (Nat.sub_le_of_le_add hf)),
        coeff_derivative, Nat.factorial_succ, Nat.cast_mul]; congr 1; push_cast; ring
  have htop : (derivative^[n] P).eval ω = (n ! : ℂ) := by
    rw [hiter_eq n P (natDegree_monicJacobiPoly α β n hreg).le,
      coeff_monicJacobiPoly_self α β n hreg, mul_one, eval_C]
  exact Nat.cast_ne_zero.mpr n.factorial_ne_zero (htop.symm.trans (hall n))

/-- Every complex-parameter monic Jacobi polynomial `monicJacobiPoly ℂ α β n` is separable
whenever `-1 < α.re` and `-1 < β.re`. -/
theorem separable_monicJacobiPoly_complex {α β : ℂ}
    (hα : -1 < α.re) (hβ : -1 < β.re) (n : ℕ) : (monicJacobiPoly ℂ α β n).Separable :=
  (Polynomial.nodup_roots_iff_of_splits
    (monicJacobiPoly_ne_zero α β n (reg_of_complex_re_gt_neg_one hα hβ n))
    (IsAlgClosed.splits _)).mp (Multiset.nodup_iff_count_le_one.mpr fun ω ↦ by
      rw [count_roots]; exact rootMultiplicity_monicJacobiPoly_le_one hα hβ n ω)

/-- Every real root of `monicJacobiPoly ℝ α β n` lies in `(-1, 1)` when `-1 < α` and `-1 < β`. -/
theorem mem_Ioo_of_isRoot_monicJacobiPoly_real {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {r : ℝ}
    (hr : (monicJacobiPoly ℝ α β n).IsRoot r) : r ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hreg : ∀ k < n, (k : ℝ) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
    have : (1 : ℝ) ≤ (k : ℝ) + (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + n)
    linarith
  have hsc : (2 : ℝ) ^ n / Ring.choose (α + β + 2 * (n : ℝ)) n ≠ 0 :=
    div_ne_zero (pow_ne_zero n two_ne_zero) (ring_choose_jacobi_ne_zero_of_reg α β n hreg)
  rw [IsRoot, monicJacobiPoly_def, eval_mul, eval_C] at hr
  exact mem_Ioo_of_mem_roots_jacobiPoly hα hβ
    ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β n)).mpr
      ((mul_eq_zero.mp hr).resolve_left hsc))

/-- For real `-1 < α` and `-1 < β`, every complex root of `monicJacobiPoly ℂ α β n` is real
and lies in `(-1, 1)`. -/
theorem isRoot_monicJacobiPoly_complex_ofReal_mem_Ioo {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {z : ℂ}
    (hz : (monicJacobiPoly ℂ (α : ℂ) (β : ℂ) n).IsRoot z) :
    ∃ r ∈ Set.Ioo (-1 : ℝ) 1, z = (r : ℂ) := by
  have hreg_R : ∀ k < n, (k : ℝ) + n + α + β + 1 ≠ 0 := fun k hk ↦ by
    have : (1 : ℝ) ≤ (k : ℝ) + (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + n)
    linarith
  have hreg_C := reg_of_complex_re_gt_neg_one (by simpa using hα : -1 < (α : ℂ).re)
    (by simpa using hβ : -1 < (β : ℂ).re) n
  have hsplits : (monicJacobiPoly ℝ α β n).Splits := by
    rw [monicJacobiPoly_def]; exact Splits.mul (Splits.C _) (splits_jacobiPoly hα hβ n)
  have hz_mem : z ∈ ((monicJacobiPoly ℝ α β n).map Complex.ofRealHom).roots := by
    rw [show (monicJacobiPoly ℝ α β n).map Complex.ofRealHom = monicJacobiPoly ℂ (α : ℂ) (β : ℂ) n
      by simpa using monicJacobiPoly_map Complex.ofRealHom α β n]
    exact (mem_roots (monicJacobiPoly_ne_zero (α : ℂ) (β : ℂ) n hreg_C)).mpr hz
  rw [hsplits.roots_map Complex.ofRealHom] at hz_mem
  rcases Multiset.mem_map.mp hz_mem with ⟨r, hr, rfl⟩
  exact ⟨r, mem_Ioo_of_isRoot_monicJacobiPoly_real (n := n) hα hβ
    ((mem_roots (monicJacobiPoly_ne_zero α β n hreg_R)).mp hr), rfl⟩

/-- For real `0 ≤ α` and `0 ≤ β` with `n ≠ 0 ∨ α + β ≠ 0`, every complex root of
`monicJacobiPoly ℂ ((α - 1 : ℝ) : ℂ) ((β - 1 : ℝ) : ℂ) (n + 1)` is real and lies in `[-1, 1]`. -/
theorem isRoot_monicJacobiPoly_shifted_mem_Icc {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {n : ℕ} (hn : n ≠ 0 ∨ α + β ≠ 0) {z : ℂ}
    (hz : (monicJacobiPoly ℂ ((α - 1 : ℝ) : ℂ) ((β - 1 : ℝ) : ℂ) (n + 1)).IsRoot z) :
    ∃ r ∈ Set.Icc (-1 : ℝ) 1, z = (r : ℂ) := by
  have hIoo {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {m : ℕ}
      (hw : (monicJacobiPoly ℂ (a : ℂ) (b : ℂ) m).IsRoot z) :
      ∃ r ∈ Set.Icc (-1 : ℝ) 1, z = (r : ℂ) :=
    let ⟨r, hr, hzr⟩ := isRoot_monicJacobiPoly_complex_ofReal_mem_Ioo ha hb hw
    ⟨r, Set.Ioo_subset_Icc_self hr, hzr⟩
  have hreg_shift : ∀ j < n + 1,
      (j : ℂ) + ((n + 1 : ℕ) : ℂ) + ((α - 1 : ℝ) : ℂ) + ((β - 1 : ℝ) : ℂ) + 1 ≠ 0 := by
    intro j _ h0; have hre := congrArg Complex.re h0; simp at hre
    rcases hn with hn0 | hαβ
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith [Nat.cast_nonneg (α := ℝ) j]
    · have : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) hαβ.symm
      linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n]
  rcases hα.eq_or_lt with rfl | hαpos
  · have hfac1 := monicJacobiPoly_neg_nat_left ((β - 1 : ℝ) : ℂ) (k := 1) (n := n + 1)
      (by omega) (by simpa using hreg_shift)
    simp only [Nat.cast_one, pow_one, Nat.add_sub_cancel] at hfac1
    rw [show ((0 - 1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num, hfac1, IsRoot, eval_mul, eval_sub,
      eval_X, eval_one] at hz
    rcases mul_eq_zero.mp hz with hz1 | hz2
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, sub_eq_zero.mp hz1⟩
    · rcases hβ.eq_or_lt with rfl | hβpos
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (hn.resolve_right (by norm_num))
        have hreg_R : ∀ j < n, (j : ℂ) + (n : ℂ) + (1 : ℂ) + (-(1 : ℕ) : ℂ) + 1 ≠ 0 := by
          intro j _ h0; have hre := congrArg Complex.re h0; simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n]
        have hfac2 := monicJacobiPoly_neg_nat_right (1 : ℂ) (k := 1) (n := n) hn1 hreg_R
        simp only [Nat.cast_one, pow_one] at hfac2
        rw [show ((0 - 1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num, hfac2, eval_mul, eval_add,
          eval_X, eval_one] at hz2
        rcases mul_eq_zero.mp hz2 with hzm1 | hz3
        · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by push_cast; linear_combination hzm1⟩
        · exact hIoo (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1) (by simpa using hz3)
      · exact hIoo (by norm_num : (-1 : ℝ) < 1) (by linarith : (-1 : ℝ) < β - 1)
          (by simpa using hz2)
  · rcases hβ.eq_or_lt with rfl | hβpos
    · have hfac := monicJacobiPoly_neg_nat_right ((α - 1 : ℝ) : ℂ) (k := 1) (n := n + 1)
        (by omega) (by simpa using hreg_shift)
      simp only [Nat.cast_one, pow_one, Nat.add_sub_cancel] at hfac
      rw [show ((0 - 1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num, hfac, IsRoot, eval_mul, eval_add,
        eval_X, eval_one] at hz
      rcases mul_eq_zero.mp hz with hzm1 | hz2
      · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by push_cast; linear_combination hzm1⟩
      · exact hIoo (by linarith : (-1 : ℝ) < α - 1) (by norm_num : (-1 : ℝ) < 1)
          (by simpa using hz2)
    · exact hIoo (by linarith : (-1 : ℝ) < α - 1) (by linarith : (-1 : ℝ) < β - 1) hz

/-- Exact Vieta root-sum formula for complex monic Jacobi polynomials under regularity:
`\sum \mathrm{roots}(\widehat{P}_n^{(\alpha, \beta)}) =
  n(\beta - \alpha) / (\alpha + \beta + 2n)`. -/
theorem roots_sum_monicJacobiPoly (α β : ℂ) (n : ℕ)
    (hreg : ∀ k < n, (k : ℂ) + n + α + β + 1 ≠ 0) :
    (monicJacobiPoly ℂ α β n).roots.sum = (n : ℂ) * (β - α) / (α + β + 2 * (n : ℂ)) := by
  cases n with
  | zero => simp [monicJacobiPoly_zero]
  | succ m =>
    have hdeg := natDegree_monicJacobiPoly α β (m + 1) hreg
    have hprod := (IsAlgClosed.splits (monicJacobiPoly ℂ α β (m + 1))).eq_prod_roots
    rw [(monicJacobiPoly_monic α β (m + 1) hreg).leadingCoeff, map_one, one_mul] at hprod
    have hvieta : ∀ s : Multiset ℂ, (s.map fun r ↦ X - C r).prod.Monic ∧
        (s.map fun r ↦ X - C r).prod.nextCoeff = -s.sum := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp [nextCoeff]
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        exact ⟨(monic_X_sub_C a).mul ih.1,
          by rw [(monic_X_sub_C a).nextCoeff_mul ih.1, nextCoeff_X_sub_C, ih.2]; ring⟩
    have hnext : (monicJacobiPoly ℂ α β (m + 1)).nextCoeff =
        -(monicJacobiPoly ℂ α β (m + 1)).roots.sum := by conv_lhs => rw [hprod]; exact (hvieta _).2
    have hsub := coeff_monicJacobiPoly_sub_one α β (Nat.succ_pos m) hreg
    simp only [Nat.succ_sub_one] at hsub
    rw [nextCoeff_of_natDegree_pos (by omega), hdeg, Nat.add_sub_cancel, hsub] at hnext
    linear_combination hnext

end Zeros

section Witnesses

/-- Concrete degree-one and degree-two monic Legendre (`α = β = 0`) witnesses. -/
theorem monicJacobiPoly_legendre_one_two :
    monicJacobiPoly ℚ 0 0 1 = X ∧ monicJacobiPoly ℚ 0 0 2 = X ^ 2 - C (1 / 3 : ℚ) := by
  have h1 : monicJacobiPoly ℚ 0 0 1 = X := by rw [monicJacobiPoly_one 0 0 (by norm_num)]; simp
  exact ⟨h1, by
    rw [monicJacobiPoly_two 0 0 (by norm_num) (by norm_num) (by norm_num), h1,
      monicJacobiRecBeta_def]; norm_num; ring⟩

/-- Concrete asymmetric (`α = 0, β = 1`) monic Jacobi witnesses at degrees `1` and `2`. -/
theorem monicJacobiPoly_asymmetric_one_two :
    monicJacobiPoly ℚ 0 1 1 = X - C (1 / 3 : ℚ) ∧
      monicJacobiPoly ℚ 0 1 2 = X ^ 2 - C (2 / 5 : ℚ) * X - C (1 / 5 : ℚ) := by
  have h1 : monicJacobiPoly ℚ 0 1 1 = X - C (1 / 3 : ℚ) := by
    rw [monicJacobiPoly_one 0 1 (by norm_num),
      show ((0 : ℚ) - 1) / (0 + 1 + 2) = -(1 / 3 : ℚ) by norm_num, map_neg, sub_eq_add_neg]
  refine ⟨h1, ?_⟩
  rw [monicJacobiPoly_two 0 1 (by norm_num) (by norm_num) (by norm_num), h1, monicJacobiRecBeta_def]
  norm_num; rw [show (X - C (1 / 15 : ℚ)) * (X - C (1 / 3 : ℚ)) - C (2 / 9 : ℚ) =
      X ^ 2 - (C (1 / 15 : ℚ) + C (1 / 3 : ℚ)) * X +
        (C (1 / 15 : ℚ) * C (1 / 3 : ℚ) - C (2 / 9 : ℚ)) by ring,
    ← map_add, ← map_mul, ← map_sub]; norm_num; ring

/-- Sharpness witness for `isRoot_monicJacobiPoly_shifted_mem_Icc`: when `α = β = 0` and
`n = 0`, the normalizing denominator vanishes and `monicJacobiPoly ℂ (-1) (-1) 1 = 0`. -/
theorem monicJacobiPoly_shifted_degenerate_zero :
    monicJacobiPoly ℂ ((-1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) 1 = 0 := by
  rw [monicJacobiPoly_def, show Ring.choose (((-1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) +
      2 * ((1 : ℕ) : ℂ)) 1 = 0 by rw [Ring.choose_one_right]; push_cast; ring,
    div_zero, map_zero, zero_mul]

end Witnesses

end Polynomial

end
