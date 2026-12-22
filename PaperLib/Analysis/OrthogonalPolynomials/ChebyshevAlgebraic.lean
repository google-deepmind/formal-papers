module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Algebra.Polynomial.Parity
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Algebraic Generating Functions, Binet Formulas, Parity, and Resultants of Chebyshev Polynomials

Algebraic and formal power-series infrastructure for Chebyshev polynomials (`T`, `U`, `C`) and even
reciprocal homogenization `Polynomial.evenRecipLift`:

1. Formal generating functions in `(R[X])⟦t⟧` and `K⟦t⟧`.
2. Division-free Binet formulas, square-root identities over `ℂ` and `ℝ`, and `x⁻¹` forms.
3. Odd-index doubling, characteristic-free parity (`IsEven`/`IsOdd`), divisibility by `2`, and
   explicit binomial power-basis sums for `C ℚ k` and `C ℤ k`.
4. Even reciprocal homogenization `Polynomial.evenRecipLift`, its evaluation identity, exact
   integer degrees for `T ℤ n` and `U ℤ n`, and odd-index divisibility by `2`.
5. Fibonacci/Lucas evaluations at `I / 2`, exact consecutive integer resultants
   `Res(U_n, U_{n + 1})` and `Res(T_n, T_{n + 1})`, and concrete sharpness witnesses.

## Main declarations

* Generating functions: `Polynomial.Chebyshev.powerSeries_U_mul`,
  `Polynomial.Chebyshev.powerSeries_U_eval_mul`,
  `Polynomial.Chebyshev.ringInverse_one_sub_two_mul_X_add_X_sq`,
  `Polynomial.Chebyshev.inv_one_sub_two_mul_X_add_X_sq`, `Polynomial.Chebyshev.powerSeries_T_mul`,
  `Polynomial.Chebyshev.powerSeries_T_eval_eq_mul_inv`.
* Binet & square-root forms: `Polynomial.Chebyshev.two_mul_eval_T_eq_lucasV`,
  `Polynomial.Chebyshev.eval_U_sub_one_eq_lucasU`,
  `Polynomial.Chebyshev.two_mul_eval_T_of_mul_eq_one`,
  `Polynomial.Chebyshev.sub_mul_eval_U_of_mul_eq_one`,
  `Polynomial.Chebyshev.two_mul_eval_T_of_sq_eq`, `Polynomial.Chebyshev.two_mul_eval_U_of_sq_eq`,
  `Polynomial.Chebyshev.eval_T_of_sq_eq`, `Polynomial.Chebyshev.eval_U_of_sq_eq`,
  `Polynomial.Chebyshev.eval_T_complex_eq_sqrt`, `Polynomial.Chebyshev.eval_U_complex_eq_sqrt`,
  `Polynomial.Chebyshev.eval_T_real_eq_sqrt`, `Polynomial.Chebyshev.eval_U_real_eq_sqrt`,
  `Polynomial.Chebyshev.eval_T_eq_pow_mul_sqrt`, `Polynomial.Chebyshev.eval_U_eq_pow_mul_sqrt`.
* Doubling, parity, & sums: `Polynomial.Chebyshev.two_mul_T_mul_U`,
  `Polynomial.Chebyshev.U_two_mul_add_one`, `Polynomial.Chebyshev.two_dvd_U_of_odd`,
  `Polynomial.Chebyshev.T_nat_isEven_of_even`, `Polynomial.Chebyshev.T_nat_isOdd_of_odd`,
  `Polynomial.Chebyshev.U_nat_isEven_of_even`, `Polynomial.Chebyshev.U_nat_isOdd_of_odd`,
  `Polynomial.Chebyshev.two_mul_T_comp_half_mul_X_eq_C`,
  `Polynomial.Chebyshev.chebyshevC_eq_sum_binomial`,
  `Polynomial.Chebyshev.nat_mul_chebyshevC_eq_sum`, `Polynomial.Chebyshev.chebyshevC_int_eq_sum`.
* Even reciprocal lift: `Polynomial.evenRecipLift`, `Polynomial.evenRecipLift_def`,
  `Polynomial.evenRecipLift_isEven`, `Polynomial.evenRecipLift_map`,
  `Polynomial.natDegree_evenRecipLift_le`, `Polynomial.coeff_two_mul_div_two_evenRecipLift`,
  `Polynomial.pow_mul_eval_inv_eq_eval_evenRecipLift`,
  `Polynomial.Chebyshev.natDegree_evenRecipLift_T_int`,
  `Polynomial.Chebyshev.natDegree_evenRecipLift_U_int`,
  `Polynomial.Chebyshev.two_dvd_evenRecipLift_U_of_odd`.
* Fibonacci/Lucas, resultants, & witnesses: `Polynomial.Chebyshev.fib_succ_eq_eval_U_I_div_two`,
  `Polynomial.Chebyshev.lucasV_eq_eval_T_I_div_two`, `Polynomial.Chebyshev.resultant_U_succ`,
  `Polynomial.Chebyshev.resultant_T_succ`, `Polynomial.Chebyshev.chebyshevC_zero_ne_sum_binomial`,
  `Polynomial.Chebyshev.eval_T_real_sqrt_sharpness_at_zero`.

## References

* Karl Dilcher, Seon-Hong Kim, Kenneth B. Stolarsky, *Properties of two Chebyshev-like
  polynomial sequences*, arXiv:2607.16940 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial
namespace Polynomial.Chebyshev
open Polynomial

/-! ### Section 1: Formal Generating Functions in `PowerSeries` -/
section GeneratingFunctions

private lemma powerSeries_rec_mul_coeff {R : Type*} [CommRing R] (f : ℕ → R[X])
    (hrec : ∀ k : ℕ, f (k + 2) = 2 * X * f (k + 1) - f k) (n : ℕ) :
    PowerSeries.coeff n
        ((1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.mk f) =
      match n with | 0 => f 0 | 1 => f 1 - 2 * X * f 0 | _ + 2 => 0 := by
  set F : PowerSeries (R[X]) := PowerSeries.mk f
  have hdist : (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) * F =
      F - PowerSeries.C (2 * X) * (PowerSeries.X * F) + PowerSeries.X ^ 2 * F := by ring
  rw [hdist, map_add, map_sub]
  rcases n with _ | _ | k
  · simp [F, pow_two, mul_assoc]
  · simp [F, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
  · have hx2 : PowerSeries.coeff (k + 2) (PowerSeries.X ^ 2 * F) = f k := by
      rw [PowerSeries.coeff_X_pow_mul]; simp [F]
    have hx1 : PowerSeries.coeff (k + 2) (PowerSeries.C (2 * X) * (PowerSeries.X * F)) =
        2 * X * f (k + 1) := by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]; simp [F]
    rw [PowerSeries.coeff_mk, hx1, hx2, hrec k]; ring

/-- Formal power-series generating function identity for `U_n` in `(R[X])⟦t⟧`. -/
theorem powerSeries_U_mul (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ U R n) = 1 := by
  ext n
  have hrec : ∀ k : ℕ, U R (k + 2 : ℕ) = 2 * X * U R (k + 1 : ℕ) - U R (k : ℕ) := fun k ↦ by
    have h := U_add_two R (k : ℤ); norm_cast at h ⊢
  rw [powerSeries_rec_mul_coeff _ hrec n]
  rcases n with _ | _ | k <;> simp [PowerSeries.coeff_one]

/-- Evaluated generating function identity `(1 - 2xt + t²) ∑ U_n(x) tⁿ = 1` in `R⟦t⟧`. -/
theorem powerSeries_U_eval_mul {R : Type*} [CommRing R] (x : R) :
    (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ (U R n).eval x) = 1 := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom x)) (powerSeries_U_mul R)
  have hmk : PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.mk fun n : ℕ ↦ U R n) =
      PowerSeries.mk fun n : ℕ ↦ (U R n).eval x := by ext n; simp
  simpa [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hmk] using h

/-- `Ring.inverse` generating function identity for `U_n` in `(R[X])⟦t⟧`. -/
theorem ringInverse_one_sub_two_mul_X_add_X_sq (R : Type*) [CommRing R] :
    Ring.inverse (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) =
      PowerSeries.mk (fun n : ℕ ↦ U R n) := by
  have hmul := powerSeries_U_mul R
  exact Ring.inverse_unit ⟨1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2,
    PowerSeries.mk (fun n : ℕ ↦ U R n), hmul, by rw [mul_comm]; exact hmul⟩

/-- Field power-series inverse `(1 - 2xt + t²)⁻¹ = ∑ U_n(x) tⁿ` in `K⟦t⟧`. -/
theorem inv_one_sub_two_mul_X_add_X_sq {K : Type*} [Field K] (x : K) :
    (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2)⁻¹ =
      PowerSeries.mk (fun n : ℕ ↦ (U K n).eval x) := by
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) ≠ 0 := by simp [pow_two]
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc, mul_comm]; exact powerSeries_U_eval_mul x

/-- Formal power-series generating function identity for `T_n` in `(R[X])⟦t⟧`. -/
theorem powerSeries_T_mul (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (2 * X) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ T R n) = 1 - PowerSeries.C X * PowerSeries.X := by
  ext n
  have hrec : ∀ k : ℕ, T R (k + 2 : ℕ) = 2 * X * T R (k + 1 : ℕ) - T R (k : ℕ) := fun k ↦ by
    have h := T_add_two R (k : ℤ); norm_cast at h ⊢
  rw [powerSeries_rec_mul_coeff _ hrec n]
  rcases n with _ | _ | k
  · simp
  · simp [mul_comm (PowerSeries.C X)]; ring
  · rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), zero_sub,
      mul_comm (PowerSeries.C X), PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
      ite_eq_right (by omega), neg_zero]

/-- Field generating function `∑ T_n(x) tⁿ = (1 - xt)(1 - 2xt + t²)⁻¹` in `K⟦t⟧`. -/
theorem powerSeries_T_eval_eq_mul_inv {K : Type*} [Field K] (x : K) :
    PowerSeries.mk (fun n : ℕ ↦ (T K n).eval x) =
      (1 - PowerSeries.C x * PowerSeries.X) *
        (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2)⁻¹ := by
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom x)) (powerSeries_T_mul K)
  have hmk : PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.mk fun n : ℕ ↦ T K n) =
      PowerSeries.mk fun n : ℕ ↦ (T K n).eval x := by ext n; simp
  have heval : (1 - PowerSeries.C (2 * x) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n : ℕ ↦ (T K n).eval x) = 1 - PowerSeries.C x * PowerSeries.X := by
    simpa [map_mul, map_add, map_sub, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      hmk] using hmap
  rw [inv_one_sub_two_mul_X_add_X_sq x]
  have hmul := congrArg (PowerSeries.mk (fun n : ℕ ↦ (U K n).eval x) * ·) heval
  rw [← mul_assoc, mul_comm (PowerSeries.mk (fun n : ℕ ↦ (U K n).eval x)),
    powerSeries_U_eval_mul x, one_mul] at hmul
  rw [hmul, mul_comm]

end GeneratingFunctions

/-! ### Section 2: Binet Formulas and Square-Root Identities -/
section BinetAndSqrt

/-- Bridge between `T_n` and `LinearRecurrence.lucasV`. -/
theorem two_mul_eval_T_eq_lucasV {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    2 * (T R n).eval x = LinearRecurrence.lucasV (2 * x) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp | one => simp
  | more k ih0 ih1 =>
    have hrec : T R (k + 2 : ℕ) = 2 * X * T R (k + 1 : ℕ) - T R (k : ℕ) := by
      have h := T_add_two R (k : ℤ); norm_cast at h ⊢
    rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
      LinearRecurrence.lucasV_add_two, ← ih0, ← ih1]; ring

/-- Bridge between `U_{n - 1}` and `LinearRecurrence.lucasU`. -/
theorem eval_U_sub_one_eq_lucasU {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (U R ((n : ℤ) - 1)).eval x = LinearRecurrence.lucasU (2 * x) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp | one => simp
  | more k ih0 ih1 =>
    have hrec : U R (((k + 2 : ℕ) : ℤ) - 1) =
        2 * X * U R (((k + 1 : ℕ) : ℤ) - 1) - U R ((k : ℤ) - 1) := by
      have h := U_add_two R ((k : ℤ) - 1)
      rw [show (k : ℤ) - 1 + 2 = ((k + 2 : ℕ) : ℤ) - 1 by omega,
        show (k : ℤ) - 1 + 1 = ((k + 1 : ℕ) : ℤ) - 1 by omega] at h; exact h
    rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
      LinearRecurrence.lucasU_add_two, ih0, ih1, one_mul]

/-- **Division-free Binet formula for `T_n`**: if `α + β = 2 * x` and `α * β = 1` in `R`, then
`2 * (T R n).eval x = α ^ n + β ^ n`. -/
theorem two_mul_eval_T_of_mul_eq_one {R : Type*} [CommRing R] {α β x : R}
    (hsum : α + β = 2 * x) (hmul : α * β = 1) (n : ℕ) :
    2 * (T R n).eval x = α ^ n + β ^ n := by
  rw [two_mul_eval_T_eq_lucasV, ← hsum, ← hmul]; exact LinearRecurrence.lucasV_eq_add_pow α β n

/-- **Division-free Binet formula for `U_{n - 1}`**: if `α + β = 2 * x` and `α * β = 1` in `R`,
then `(α - β) * (U R ((n : ℤ) - 1)).eval x = α ^ n - β ^ n`. -/
theorem sub_mul_eval_U_of_mul_eq_one {R : Type*} [CommRing R] {α β x : R}
    (hsum : α + β = 2 * x) (hmul : α * β = 1) (n : ℕ) :
    (α - β) * (U R ((n : ℤ) - 1)).eval x = α ^ n - β ^ n := by
  rw [eval_U_sub_one_eq_lucasU, ← hsum, ← hmul]
  exact LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β n

/-- Division-free square-root Binet formula for `T_n` when `s ^ 2 = x ^ 2 - 1`. -/
theorem two_mul_eval_T_of_sq_eq {R : Type*} [CommRing R] {x s : R}
    (hs : s ^ 2 = x ^ 2 - 1) (n : ℕ) :
    2 * (T R n).eval x = (x + s) ^ n + (x - s) ^ n :=
  two_mul_eval_T_of_mul_eq_one (by ring) (by calc (x + s) * (x - s) = x ^ 2 - s ^ 2 := by ring
    _ = 1 := by rw [hs]; ring) n

/-- Division-free square-root Binet formula for `U_n` when `s ^ 2 = x ^ 2 - 1`. -/
theorem two_mul_eval_U_of_sq_eq {R : Type*} [CommRing R] {x s : R}
    (hs : s ^ 2 = x ^ 2 - 1) (n : ℕ) :
    2 * s * (U R n).eval x = (x + s) ^ (n + 1) - (x - s) ^ (n + 1) := by
  have hmul : (x + s) * (x - s) = 1 := by
    calc (x + s) * (x - s) = x ^ 2 - s ^ 2 := by ring
      _ = 1 := by rw [hs]; ring
  have h := sub_mul_eval_U_of_mul_eq_one (by ring : (x + s) + (x - s) = 2 * x) hmul (n + 1)
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega] at h
  simpa [show (x + s) - (x - s) = 2 * s by ring] using h

/-- Field square-root Binet formula for `T_n` when `2 ≠ 0` and `s ^ 2 = x ^ 2 - 1`. -/
theorem eval_T_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {x s : K}
    (hs : s ^ 2 = x ^ 2 - 1) (n : ℕ) : (T K n).eval x = ((x + s) ^ n + (x - s) ^ n) / 2 := by
  rw [eq_div_iff (NeZero.ne (2 : K)), mul_comm]; exact two_mul_eval_T_of_sq_eq hs n

/-- Field square-root Binet formula for `U_n` when `2 ≠ 0`, `s ≠ 0`, and `s ^ 2 = x ^ 2 - 1`. -/
theorem eval_U_of_sq_eq {K : Type*} [Field K] [NeZero (2 : K)] {x s : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = x ^ 2 - 1) (n : ℕ) :
    (U K n).eval x = ((x + s) ^ (n + 1) - (x - s) ^ (n + 1)) / (2 * s) := by
  rw [eq_div_iff (mul_ne_zero (NeZero.ne (2 : K)) hs0), mul_comm]
  exact two_mul_eval_U_of_sq_eq hs n

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt]; exact Complex.cpow_ofNat_inv_pow z 2

/-- Complex square-root Binet formula for `T_n`, valid for all `x : ℂ` and `n : ℕ`. -/
theorem eval_T_complex_eq_sqrt (x : ℂ) (n : ℕ) :
    (T ℂ n).eval x =
      ((x + Complex.sqrt (x ^ 2 - 1)) ^ n + (x - Complex.sqrt (x ^ 2 - 1)) ^ n) / 2 :=
  eval_T_of_sq_eq (complex_sqrt_sq (x ^ 2 - 1)) n

/-- Cleared complex square-root Binet formula for `U_n`, valid for all `x : ℂ` and `n : ℕ`. -/
theorem two_mul_sqrt_mul_eval_U_complex_eq (x : ℂ) (n : ℕ) :
    2 * Complex.sqrt (x ^ 2 - 1) * (U ℂ n).eval x =
      (x + Complex.sqrt (x ^ 2 - 1)) ^ (n + 1) - (x - Complex.sqrt (x ^ 2 - 1)) ^ (n + 1) :=
  two_mul_eval_U_of_sq_eq (complex_sqrt_sq (x ^ 2 - 1)) n

/-- Complex square-root Binet formula for `U_n` away from `x = ±1` (`x ^ 2 ≠ 1`). -/
theorem eval_U_complex_eq_sqrt {x : ℂ} (hx : x ^ 2 ≠ 1) (n : ℕ) :
    (U ℂ n).eval x =
      ((x + Complex.sqrt (x ^ 2 - 1)) ^ (n + 1) - (x - Complex.sqrt (x ^ 2 - 1)) ^ (n + 1)) /
        (2 * Complex.sqrt (x ^ 2 - 1)) := by
  have hs0 : Complex.sqrt (x ^ 2 - 1) ≠ 0 := fun h0 ↦ by
    have hsq := congrArg (· ^ 2) h0
    rw [complex_sqrt_sq, zero_pow two_ne_zero, sub_eq_zero] at hsq; exact hx hsq
  exact eval_U_of_sq_eq hs0 (complex_sqrt_sq (x ^ 2 - 1)) n

/-- Real square-root Binet formula for `T_n` when `1 ≤ |x|`. -/
theorem eval_T_real_eq_sqrt {x : ℝ} (hx : 1 ≤ |x|) (n : ℕ) :
    (T ℝ n).eval x = ((x + Real.sqrt (x ^ 2 - 1)) ^ n + (x - Real.sqrt (x ^ 2 - 1)) ^ n) / 2 := by
  have hx2 : 0 ≤ x ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ |x| ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at h1; linarith
  exact eval_T_of_sq_eq (Real.sq_sqrt hx2) n

/-- Real square-root Binet formula for `U_n` when `1 < |x|`. -/
theorem eval_U_real_eq_sqrt {x : ℝ} (hx : 1 < |x|) (n : ℕ) :
    (U ℝ n).eval x =
      ((x + Real.sqrt (x ^ 2 - 1)) ^ (n + 1) - (x - Real.sqrt (x ^ 2 - 1)) ^ (n + 1)) /
        (2 * Real.sqrt (x ^ 2 - 1)) := by
  have hx2 : 0 < x ^ 2 - 1 := by
    have h1 : (1 : ℝ) < |x| ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at h1; linarith
  exact eval_U_of_sq_eq (Real.sqrt_pos.mpr hx2).ne' (Real.sq_sqrt hx2.le) n

private lemma mul_sq_eq_sq_sub_one {K : Type*} [Field K] {x s : K}
    (hx : x ≠ 0) (hs : s ^ 2 = 1 - x⁻¹ ^ 2) : (x * s) ^ 2 = x ^ 2 - 1 := by
  rw [mul_pow, hs, mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hx, one_pow]

/-- Reciprocal `x⁻¹` Binet formula for `T_n` over a field `K` with `2 ≠ 0`. -/
theorem eval_T_eq_pow_mul_sqrt {K : Type*} [Field K] [NeZero (2 : K)] {x s : K}
    (hx : x ≠ 0) (hs : s ^ 2 = 1 - x⁻¹ ^ 2) (n : ℕ) :
    (T K n).eval x = x ^ n * (((1 + s) ^ n + (1 - s) ^ n) / 2) := by
  rw [eval_T_of_sq_eq (mul_sq_eq_sq_sub_one hx hs) n,
    show x + x * s = x * (1 + s) by ring, show x - x * s = x * (1 - s) by ring,
    mul_pow, mul_pow, ← mul_add, mul_div_assoc]

/-- Reciprocal `x⁻¹` Binet formula for `U_n` over a field `K` with `2 ≠ 0`. -/
theorem eval_U_eq_pow_mul_sqrt {K : Type*} [Field K] [NeZero (2 : K)] {x s : K}
    (hx : x ≠ 0) (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - x⁻¹ ^ 2) (n : ℕ) :
    (U K n).eval x = x ^ n * (((1 + s) ^ (n + 1) - (1 - s) ^ (n + 1)) / (2 * s)) := by
  rw [eval_U_of_sq_eq (mul_ne_zero hx hs0) (mul_sq_eq_sq_sub_one hx hs) n,
    show x + x * s = x * (1 + s) by ring, show x - x * s = x * (1 - s) by ring,
    mul_pow, mul_pow, ← mul_sub, pow_succ', mul_assoc x,
    show 2 * (x * s) = x * (2 * s) by ring, mul_div_mul_left _ _ hx, mul_div_assoc]

/-- Complex `x⁻¹` square-root Binet formula for `T_n` when `x ≠ 0`. -/
theorem eval_T_complex_eq_pow_mul_sqrt {x : ℂ} (hx : x ≠ 0) (n : ℕ) :
    (T ℂ n).eval x =
      x ^ n * (((1 + Complex.sqrt (1 - x⁻¹ ^ 2)) ^ n +
        (1 - Complex.sqrt (1 - x⁻¹ ^ 2)) ^ n) / 2) :=
  eval_T_eq_pow_mul_sqrt hx (complex_sqrt_sq (1 - x⁻¹ ^ 2)) n

/-- Complex `x⁻¹` square-root Binet formula for `U_n` when `x ≠ 0` and `x ^ 2 ≠ 1`. -/
theorem eval_U_complex_eq_pow_mul_sqrt {x : ℂ} (hx : x ≠ 0) (hx1 : x ^ 2 ≠ 1) (n : ℕ) :
    (U ℂ n).eval x =
      x ^ n * (((1 + Complex.sqrt (1 - x⁻¹ ^ 2)) ^ (n + 1) -
        (1 - Complex.sqrt (1 - x⁻¹ ^ 2)) ^ (n + 1)) / (2 * Complex.sqrt (1 - x⁻¹ ^ 2))) := by
  have hs0 : Complex.sqrt (1 - x⁻¹ ^ 2) ≠ 0 := fun h0 ↦ by
    have hsq := congrArg (· ^ 2) h0
    rw [complex_sqrt_sq, zero_pow two_ne_zero, sub_eq_zero] at hsq
    have hmul := congrArg (x ^ 2 * ·) hsq
    rw [mul_one, ← mul_pow, mul_inv_cancel₀ hx, one_pow] at hmul; exact hx1 hmul
  exact eval_U_eq_pow_mul_sqrt hx hs0 (complex_sqrt_sq (1 - x⁻¹ ^ 2)) n

/-- Real `x⁻¹` square-root Binet formula for `T_n` when `1 ≤ |x|`. -/
theorem eval_T_real_eq_pow_mul_sqrt {x : ℝ} (hx : 1 ≤ |x|) (n : ℕ) :
    (T ℝ n).eval x =
      x ^ n * (((1 + Real.sqrt (1 - x⁻¹ ^ 2)) ^ n + (1 - Real.sqrt (1 - x⁻¹ ^ 2)) ^ n) / 2) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; norm_num at hx
  have hnonneg : 0 ≤ 1 - x⁻¹ ^ 2 := by
    have hinv : |x⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hx
    have hsq : x⁻¹ ^ 2 ≤ 1 := by rw [← sq_abs x⁻¹]; nlinarith [abs_nonneg x⁻¹]
    linarith
  exact eval_T_eq_pow_mul_sqrt hx0 (Real.sq_sqrt hnonneg) n

/-- Real `x⁻¹` square-root Binet formula for `U_n` when `1 < |x|`. -/
theorem eval_U_real_eq_pow_mul_sqrt {x : ℝ} (hx : 1 < |x|) (n : ℕ) :
    (U ℝ n).eval x =
      x ^ n * (((1 + Real.sqrt (1 - x⁻¹ ^ 2)) ^ (n + 1) -
        (1 - Real.sqrt (1 - x⁻¹ ^ 2)) ^ (n + 1)) / (2 * Real.sqrt (1 - x⁻¹ ^ 2))) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; norm_num at hx
  have hpos : 0 < 1 - x⁻¹ ^ 2 := by
    have hinv : |x⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hx
    have hsq : x⁻¹ ^ 2 < 1 := by rw [← sq_abs x⁻¹]; nlinarith [abs_nonneg x⁻¹]
    linarith
  exact eval_U_eq_pow_mul_sqrt hx0 (Real.sqrt_pos.mpr hpos).ne' (Real.sq_sqrt hpos.le) n
end BinetAndSqrt
/-! ### Section 3: Doubling, Parity, Divisibility by `2`, and Explicit Power-Basis Sum -/
section DoublingParityAndSums
/-- Product-to-sum identity `2 * T_m * U_n = U_{n + m} + U_{n - m}` over any commutative ring. -/
theorem two_mul_T_mul_U (R : Type*) [CommRing R] (m n : ℤ) :
    2 * T R m * U R n = U R (n + m) + U R (n - m) := by
  have h := congrArg (fun p : R[X] ↦ p.comp (2 * X)) (C_mul_S R m n)
  simpa only [mul_comp, add_comp, C_comp_two_mul_X, S_comp_two_mul_X] using h

/-- Odd-index doubling formula `U_{2 * n + 1} = 2 * T_{n + 1} * U_n` over any commutative ring. -/
theorem U_two_mul_add_one (R : Type*) [CommRing R] (n : ℤ) :
    U R (2 * n + 1) = 2 * T R (n + 1) * U R n := by
  have h := two_mul_T_mul_U R (n + 1) n
  rw [show n + (n + 1) = 2 * n + 1 by ring, show n - (n + 1) = -1 by ring,
    U_neg_one, add_zero] at h
  exact h.symm

/-- Over any commutative ring `R`, `(2 : R[X]) ∣ U R n` for every odd integer `n : ℤ`. -/
theorem two_dvd_U_int_of_odd {R : Type*} [CommRing R] {n : ℤ} (hn : Odd n) :
    (2 : R[X]) ∣ U R n := by
  obtain ⟨k, rfl⟩ := hn; rw [U_two_mul_add_one, mul_assoc]; exact dvd_mul_right _ _

/-- Over any commutative ring `R`, `(2 : R[X])` divides `U R n` for every odd natural `n : ℕ`. -/
theorem two_dvd_U_of_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) : (2 : R[X]) ∣ U R n := by
  obtain ⟨k, rfl⟩ := hn; exact two_dvd_U_int_of_odd ⟨(k : ℤ), by push_cast; ring⟩

private lemma T_nat_parity (R : Type*) [CommRing R] (n : ℕ) :
    (Even n → (T R n).IsEven) ∧ (Odd n → (T R n).IsOdd) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨fun _ ↦ by rw [Nat.cast_zero, T_zero]; exact isEven_one,
      fun h ↦ absurd h (by decide)⟩
  | one => exact ⟨fun h ↦ absurd h (by decide),
      fun _ ↦ by rw [Nat.cast_one, T_one]; exact isOdd_X⟩
  | more k ih0 ih1 =>
    have hrec : T R (k + 2 : ℕ) = 2 * X * T R (k + 1 : ℕ) - T R (k : ℕ) := by
      have h := T_add_two R (k : ℤ); norm_cast at h ⊢
    refine ⟨fun hk2 ↦ ?_, fun hk2 ↦ ?_⟩
    · have hk : Even k := (Nat.even_add.mp hk2).mpr even_two
      rw [hrec, mul_assoc, ← C_ofNat]
      exact ((isEven_C (2 : R)).mul (ih1.2 hk.add_one).X_mul).sub (ih0.1 hk)
    · have hk : Odd k := (Nat.odd_add.mp hk2).mpr even_two
      rw [hrec, mul_assoc, ← C_ofNat]
      exact ((isEven_C (2 : R)).mul_isOdd (ih1.1 hk.add_one).X_mul).sub (ih0.2 hk)

/-- Over any commutative ring `R`, `T R n` is even when `Even n`. -/
theorem T_nat_isEven_of_even {R : Type*} [CommRing R] {n : ℕ} (hn : Even n) : (T R n).IsEven :=
  (T_nat_parity R n).1 hn

/-- Over any commutative ring `R`, `T R n` is odd when `Odd n`. -/
theorem T_nat_isOdd_of_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) : (T R n).IsOdd :=
  (T_nat_parity R n).2 hn

private lemma U_nat_parity (R : Type*) [CommRing R] (n : ℕ) :
    (Even n → (U R n).IsEven) ∧ (Odd n → (U R n).IsOdd) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨fun _ ↦ by rw [Nat.cast_zero, U_zero]; exact isEven_one,
      fun h ↦ absurd h (by decide)⟩
  | one => exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by
      rw [Nat.cast_one, U_one, ← C_ofNat]; exact (isEven_C (2 : R)).mul_isOdd isOdd_X⟩
  | more k ih0 ih1 =>
    have hrec : U R (k + 2 : ℕ) = 2 * X * U R (k + 1 : ℕ) - U R (k : ℕ) := by
      have h := U_add_two R (k : ℤ); norm_cast at h ⊢
    refine ⟨fun hk2 ↦ ?_, fun hk2 ↦ ?_⟩
    · have hk : Even k := (Nat.even_add.mp hk2).mpr even_two
      rw [hrec, mul_assoc, ← C_ofNat]
      exact ((isEven_C (2 : R)).mul (ih1.2 hk.add_one).X_mul).sub (ih0.1 hk)
    · have hk : Odd k := (Nat.odd_add.mp hk2).mpr even_two
      rw [hrec, mul_assoc, ← C_ofNat]
      exact ((isEven_C (2 : R)).mul_isOdd (ih1.1 hk.add_one).X_mul).sub (ih0.2 hk)

/-- Over any commutative ring `R`, `U R n` is even when `Even n`. -/
theorem U_nat_isEven_of_even {R : Type*} [CommRing R] {n : ℕ} (hn : Even n) : (U R n).IsEven :=
  (U_nat_parity R n).1 hn

/-- Over any commutative ring `R`, `U R n` is odd when `Odd n`. -/
theorem U_nat_isOdd_of_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) : (U R n).IsOdd :=
  (U_nat_parity R n).2 hn

/-- Bridge between `T ℚ k` and `C ℚ k`: `2 * (T ℚ k).comp (Polynomial.C (1 / 2) * X) = C ℚ k`. -/
theorem two_mul_T_comp_half_mul_X_eq_C (k : ℤ) :
    2 * (T ℚ k).comp (Polynomial.C (1 / 2 : ℚ) * X) = C ℚ k := by
  have h := C_eq_two_mul_T_comp_half_mul_X (R := ℚ) k
  simpa [invOf_eq_inv, one_div] using h.symm

private lemma real_chebyshevPowerCoeff_scaled {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k / 2) :
    2 * chebyshevPowerCoeff k j * (1 / 2 : ℝ) ^ (k - 2 * j) =
      (k : ℝ) * ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ) * ((k - j).choose j : ℝ)) := by
  rw [chebyshevPowerCoeff_def]
  have hkj : 1 ≤ k - j := by omega
  have hj_le : j ≤ k - j := by omega
  have hfac_kj : ((k - j).factorial : ℝ) = ((k - j : ℕ) : ℝ) * ((k - j - 1).factorial : ℝ) := by
    have hnat : (k - j).factorial = (k - j) * (k - j - 1).factorial := by
      cases h : k - j with | zero => omega | succ m => simp [Nat.factorial_succ]
    exact_mod_cast hnat
  have hchoose : ((k - j).choose j : ℝ) * ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) =
      ((k - j).factorial : ℝ) := by
    have hnat : (k - j).choose j * (j.factorial * (k - 2 * j).factorial) = (k - j).factorial := by
      rw [← mul_assoc]
      simpa [show k - j - j = k - 2 * j by omega] using Nat.choose_mul_factorial_mul_factorial hj_le
    exact_mod_cast hnat
  have hkj_ne : ((k - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hjfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2j_ne : ((k - 2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow2 : (2 : ℝ) ^ (k - 2 * j) * (1 / 2 : ℝ) ^ (k - 2 * j) = 1 := by rw [← mul_pow]; norm_num
  have hratio : ((k - j - 1).factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) =
      ((k - j).choose j : ℝ) / ((k - j : ℕ) : ℝ) := by
    rw [div_eq_div_iff (mul_ne_zero hjfac_ne hk2j_ne) hkj_ne, mul_comm _ ((k - j : ℕ) : ℝ),
      ← hfac_kj, hchoose]
  calc 2 * ((k : ℝ) / 2 * (-1 : ℝ) ^ j * (((k - j - 1).factorial : ℝ) /
        ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) * (2 : ℝ) ^ (k - 2 * j)) *
        (1 / 2 : ℝ) ^ (k - 2 * j)
      = (k : ℝ) * (-1 : ℝ) ^ j * (((k - j - 1).factorial : ℝ) /
          ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) *
          ((2 : ℝ) ^ (k - 2 * j) * (1 / 2 : ℝ) ^ (k - 2 * j)) := by ring
    _ = (k : ℝ) * (-1 : ℝ) ^ j * (((k - j).choose j : ℝ) / ((k - j : ℕ) : ℝ)) * 1 := by
        rw [hratio, hpow2]
    _ = (k : ℝ) * ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ) * ((k - j).choose j : ℝ)) := by ring

/-- Explicit binomial power-basis expansion of `C ℚ k` for `1 ≤ k`. -/
theorem chebyshevC_eq_sum_binomial {k : ℕ} (hk : 1 ≤ k) :
    C ℚ k = (k : ℚ[X]) * ∑ j ∈ Finset.range (k / 2 + 1),
      Polynomial.C ((-1 : ℚ) ^ j / ((k - j : ℕ) : ℚ) * ((k - j).choose j : ℚ)) *
        X ^ (k - 2 * j) := by
  refine Polynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective ?_
  have hreal : C ℝ k = (k : ℝ[X]) * ∑ j ∈ Finset.range (k / 2 + 1),
      Polynomial.C ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ) * ((k - j).choose j : ℝ)) *
        X ^ (k - 2 * j) := by
    have hC := C_eq_two_mul_T_comp_half_mul_X (R := ℝ) (k : ℤ)
    rw [show ⅟(2 : ℝ) = (1 / 2 : ℝ) by norm_num, T_eq_sum_chebyshevPowerCoeff hk] at hC
    rw [hC, sum_comp, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    rw [show (2 : ℝ[X]) * (Polynomial.C (chebyshevPowerCoeff k j) *
        (Polynomial.C ((1 / 2 : ℝ) ^ (k - 2 * j)) * X ^ (k - 2 * j))) =
        Polynomial.C (2 * chebyshevPowerCoeff k j * (1 / 2 : ℝ) ^ (k - 2 * j)) *
          X ^ (k - 2 * j) by simp [C_ofNat]; ring]
    rw [real_chebyshevPowerCoeff_scaled hk hj_le, Polynomial.C_mul, Polynomial.C_eq_natCast,
      mul_assoc]
  simpa [Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow] using hreal

/-- Integer cleared-denominator form of `chebyshevC_eq_sum_binomial` over `ℤ`: for `1 ≤ k` and
any `n : ℕ` divisible by `k - j` for all `j ≤ k / 2`, multiplying `C ℤ k` by `n` yields an
explicit binomial polynomial sum in `ℤ[X]`. -/
theorem nat_mul_chebyshevC_eq_sum {k n : ℕ} (hk : 1 ≤ k)
    (hdiv : ∀ j ∈ Finset.range (k / 2 + 1), k - j ∣ n) :
    (n : ℤ[X]) * C ℤ k = (k : ℤ[X]) * ∑ j ∈ Finset.range (k / 2 + 1),
      Polynomial.C ((-1 : ℤ) ^ j * ((n / (k - j) * (k - j).choose j : ℕ) : ℤ)) *
        X ^ (k - 2 * j) := by
  refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  have hq := congrArg ((n : ℚ[X]) * ·) (chebyshevC_eq_sum_binomial hk)
  rw [← mul_assoc, mul_comm (n : ℚ[X]) (k : ℚ[X]), mul_assoc, Finset.mul_sum] at hq
  have hsum : ∑ j ∈ Finset.range (k / 2 + 1),
      (n : ℚ[X]) * (Polynomial.C ((-1 : ℚ) ^ j / ((k - j : ℕ) : ℚ) *
        ((k - j).choose j : ℚ)) * X ^ (k - 2 * j)) =
      ∑ j ∈ Finset.range (k / 2 + 1), Polynomial.C ((-1 : ℚ) ^ j *
        ((n / (k - j) * (k - j).choose j : ℕ) : ℚ)) * X ^ (k - 2 * j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj_ne : ((k - j : ℕ) : ℚ) ≠ 0 := by
      have hj_le : j ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Nat.cast_ne_zero.mpr (by omega)
    have hdiv_cast : ((n / (k - j) : ℕ) : ℚ) = (n : ℚ) / ((k - j : ℕ) : ℚ) := by
      rw [eq_div_iff hkj_ne]; exact_mod_cast Nat.div_mul_cancel (hdiv j hj)
    have hcoeff : (n : ℚ) * ((-1 : ℚ) ^ j / ((k - j : ℕ) : ℚ) * ((k - j).choose j : ℚ)) =
        (-1 : ℚ) ^ j * ((n / (k - j) * (k - j).choose j : ℕ) : ℚ) := by
      rw [Nat.cast_mul, hdiv_cast]; ring
    rw [← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul, hcoeff]
  rw [hsum] at hq
  have hmapL : ((n : ℤ[X]) * C ℤ k).map (Int.castRingHom ℚ) = (n : ℚ[X]) * C ℚ k := by
    rw [Polynomial.map_mul, Polynomial.map_natCast, map_C]
  have hmapR : ((k : ℤ[X]) * ∑ j ∈ Finset.range (k / 2 + 1), Polynomial.C ((-1 : ℤ) ^ j *
      ((n / (k - j) * (k - j).choose j : ℕ) : ℤ)) * X ^ (k - 2 * j)).map (Int.castRingHom ℚ) =
      (k : ℚ[X]) * ∑ j ∈ Finset.range (k / 2 + 1), Polynomial.C ((-1 : ℚ) ^ j *
        ((n / (k - j) * (k - j).choose j : ℕ) : ℚ)) * X ^ (k - 2 * j) := by
    rw [Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eq_intCast,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  exact hmapL.trans (hq.trans hmapR.symm)

private lemma coeff_chebyshevC_int_mul_sub {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k / 2) :
    (k - j) * ((k - j).choose j + (k - j - 1).choose (j - 1)) = k * (k - j).choose j := by
  have h1 : (k - j) * (k - j - 1).choose (j - 1) = j * (k - j).choose j := by
    have habs := Nat.add_one_mul_choose_eq (k - j - 1) (j - 1)
    rw [show k - j - 1 + 1 = k - j by omega, show j - 1 + 1 = j by omega] at habs; linarith
  calc (k - j) * ((k - j).choose j + (k - j - 1).choose (j - 1))
      = (k - j) * (k - j).choose j + j * (k - j).choose j := by rw [mul_add, h1]
    _ = ((k - j) + j) * (k - j).choose j := by ring
    _ = k * (k - j).choose j := by rw [Nat.sub_add_cancel (by omega)]

/-- Direct integer binomial power-basis expansion of `C ℤ k` for `1 ≤ k`. -/
theorem chebyshevC_int_eq_sum {k : ℕ} (hk : 1 ≤ k) :
    C ℤ k = X ^ k + ∑ j ∈ Finset.Icc 1 (k / 2), Polynomial.C ((-1 : ℤ) ^ j *
      (((k - j).choose j + (k - j - 1).choose (j - 1) : ℕ) : ℤ)) * X ^ (k - 2 * j) := by
  refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  have hsplit : Finset.range (k / 2 + 1) = insert 0 (Finset.Icc 1 (k / 2)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hq := chebyshevC_eq_sum_binomial hk
  rw [hsplit, Finset.sum_insert (by simp), mul_add] at hq
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : (k : ℚ[X]) * (Polynomial.C ((-1 : ℚ) ^ 0 / ((k - 0 : ℕ) : ℚ) *
      ((k - 0).choose 0 : ℚ)) * X ^ (k - 2 * 0)) = X ^ k := by
    simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero,
      ← Polynomial.C_eq_natCast, ← mul_assoc, one_div]
    rw [← Polynomial.C_mul, mul_inv_cancel₀ hk_ne, C_1, one_mul]
  have htail : (k : ℚ[X]) * ∑ j ∈ Finset.Icc 1 (k / 2),
      Polynomial.C ((-1 : ℚ) ^ j / ((k - j : ℕ) : ℚ) * ((k - j).choose j : ℚ)) *
        X ^ (k - 2 * j) =
      ∑ j ∈ Finset.Icc 1 (k / 2), Polynomial.C ((-1 : ℚ) ^ j *
        (((k - j).choose j + (k - j - 1).choose (j - 1) : ℕ) : ℚ)) * X ^ (k - 2 * j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    have hkj_ne : ((k - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hid : ((k - j : ℕ) : ℚ) * (((k - j).choose j + (k - j - 1).choose (j - 1) : ℕ) : ℚ) =
        (k : ℚ) * ((k - j).choose j : ℚ) := by
      exact_mod_cast coeff_chebyshevC_int_mul_sub hk hj1 hjk
    have hcoeff : (k : ℚ) * ((-1 : ℚ) ^ j / ((k - j : ℕ) : ℚ) * ((k - j).choose j : ℚ)) =
        (-1 : ℚ) ^ j * (((k - j).choose j + (k - j - 1).choose (j - 1) : ℕ) : ℚ) := by
      rw [show (k : ℚ) * ((-1 : ℚ) ^ j / ((k - j : ℕ) : ℚ) * ((k - j).choose j : ℚ)) =
          (-1 : ℚ) ^ j * ((k : ℚ) * ((k - j).choose j : ℚ) / ((k - j : ℕ) : ℚ)) by ring,
        ← hid, mul_div_cancel_left₀ _ hkj_ne]
    rw [← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul, hcoeff]
  rw [h0, htail] at hq
  simpa [Polynomial.map_C, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X] using hq

end DoublingParityAndSums
end Polynomial.Chebyshev
/-! ### Section 4: Even Reciprocal Homogenization `evenRecipLift` -/
namespace Polynomial
section EvenRecipLift

variable {R : Type*} [Ring R]

/-- Even reciprocal homogenization of `P : R[X]` at formal degree `m : ℕ`:
`evenRecipLift m P = ∑ k ∈ Finset.range (m / 2 + 1), C (P.coeff (m - 2 * k)) * (1 - X ^ 2) ^ k`. -/
noncomputable def evenRecipLift (m : ℕ) (P : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (m / 2 + 1), Polynomial.C (P.coeff (m - 2 * k)) * (1 - X ^ 2) ^ k

/-- Definitional expansion of `Polynomial.evenRecipLift`. -/
theorem evenRecipLift_def (m : ℕ) (P : R[X]) :
    evenRecipLift m P =
      ∑ k ∈ Finset.range (m / 2 + 1), Polynomial.C (P.coeff (m - 2 * k)) * (1 - X ^ 2) ^ k := rfl

@[simp, grind =] theorem evenRecipLift_zero_left (P : R[X]) :
    evenRecipLift 0 P = C (P.coeff 0) := by simp [evenRecipLift_def]

@[simp, grind =] theorem evenRecipLift_zero_right (m : ℕ) :
    evenRecipLift m (0 : R[X]) = 0 := by simp [evenRecipLift_def]

@[simp] theorem evenRecipLift_add (m : ℕ) (P Q : R[X]) :
    evenRecipLift m (P + Q) = evenRecipLift m P + evenRecipLift m Q := by
  simp [evenRecipLift_def, add_mul, Finset.sum_add_distrib]

@[simp] theorem evenRecipLift_neg (m : ℕ) (P : R[X]) :
    evenRecipLift m (-P) = -evenRecipLift m P := by simp [evenRecipLift_def, Finset.sum_neg_distrib]

@[simp] theorem evenRecipLift_sub (m : ℕ) (P Q : R[X]) :
    evenRecipLift m (P - Q) = evenRecipLift m P - evenRecipLift m Q := by
  simp [evenRecipLift_def, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem evenRecipLift_smul (m : ℕ) (r : R) (P : R[X]) :
    evenRecipLift m (r • P) = r • evenRecipLift m P := by
  simp [evenRecipLift_def, smul_eq_C_mul, Finset.mul_sum, mul_assoc]

/-- Over any ring `R` (including characteristic `2`), `evenRecipLift m P` is even. -/
theorem evenRecipLift_isEven (m : ℕ) (P : R[X]) : (evenRecipLift m P).IsEven := by
  rw [evenRecipLift_def]; refine IsEven.sum _ fun k _ ↦ ?_
  exact (isEven_C (P.coeff (m - 2 * k))).mul
    ((isEven_one.sub (isEven_X_pow_of_even even_two)).pow k)

/-- `Polynomial.evenRecipLift` commutes with ring homomorphisms `f : R →+* S`. -/
theorem evenRecipLift_map {S : Type*} [Ring S] (f : R →+* S) (m : ℕ) (P : R[X]) :
    (evenRecipLift m P).map f = evenRecipLift m (P.map f) := by
  rw [evenRecipLift_def, evenRecipLift_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [coeff_map]

private lemma natDegree_one_sub_X_sq_pow_le (k : ℕ) : ((1 - X ^ 2 : R[X]) ^ k).natDegree ≤ 2 * k :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left k
    ((natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_X_pow_le 2))) |>.trans_eq
      (mul_comm k 2))

private lemma coeff_two_mul_one_sub_X_sq_pow (k : ℕ) :
    ((1 - X ^ 2 : R[X]) ^ k).coeff (2 * k) = (-1 : R) ^ k := by
  have hlead : (1 - X ^ 2 : R[X]) = -X ^ 2 + 1 := by rw [sub_eq_add_neg, add_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    nontriviality R; rw [pow_succ]; nth_rw 2 [hlead]
    rw [mul_add, mul_one, mul_neg, coeff_add, coeff_neg]
    have hlt : ((1 - X ^ 2 : R[X]) ^ k).coeff (2 * (k + 1)) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_one_sub_X_sq_pow_le k).trans_lt (by omega))
    have hmul : (((1 - X ^ 2 : R[X]) ^ k) * X ^ 2).coeff (2 * (k + 1)) =
        ((1 - X ^ 2 : R[X]) ^ k).coeff (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, coeff_mul_X_pow]
    rw [hlt, add_zero, hmul, ih, pow_succ, neg_eq_neg_one_mul]
    exact (Commute.neg_one_left ((-1 : R) ^ k)).eq

/-- Degree bound `(evenRecipLift m P).natDegree ≤ if Even m then m else m - 1`. -/
theorem natDegree_evenRecipLift_le (m : ℕ) (P : R[X]) :
    (evenRecipLift m P).natDegree ≤ if Even m then m else m - 1 := by
  have hle : (evenRecipLift m P).natDegree ≤ 2 * (m / 2) := by
    rw [evenRecipLift_def]; refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (natDegree_C_mul_le _ _).trans ((natDegree_one_sub_X_sq_pow_le k).trans (by omega))
  refine hle.trans_eq ?_; split_ifs with hm
  · exact Nat.mul_div_cancel' hm.two_dvd
  · obtain ⟨q, rfl⟩ := Nat.not_even_iff_odd.mp hm; omega

/-- Top-candidate coefficient of `Polynomial.evenRecipLift m P` at degree `2 * (m / 2)`. -/
theorem coeff_two_mul_div_two_evenRecipLift (m : ℕ) (P : R[X]) :
    (evenRecipLift m P).coeff (2 * (m / 2)) = (-1 : R) ^ (m / 2) * P.coeff (m - 2 * (m / 2)) := by
  rw [evenRecipLift_def, finsetSum_coeff, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range (m / 2),
      (C (P.coeff (m - 2 * k)) * (1 - X ^ 2) ^ k).coeff (2 * (m / 2)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < m / 2 := Finset.mem_range.mp hk
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_C_mul_le _ _).trans_lt ((natDegree_one_sub_X_sq_pow_le k).trans_lt (by omega)))
  rw [hlow, zero_add, coeff_C_mul, coeff_two_mul_one_sub_X_sq_pow]
  exact ((Commute.neg_one_left (P.coeff (m - 2 * (m / 2)))).pow_left (m / 2)).eq.symm
end EvenRecipLift
section EvenRecipLiftEval

/-- Ring-level evaluation identity for `Polynomial.evenRecipLift`. -/
theorem pow_mul_eval_eq_eval_evenRecipLift {R : Type*} [CommRing R] {m : ℕ} {P : R[X]}
    (he : Even m → P.IsEven) (ho : Odd m → P.IsOdd) (hdeg : P.natDegree ≤ m)
    {s u z : R} (hsu : s * u = 1) (hs : s ^ 2 = 1 - z ^ 2) :
    s ^ m * P.eval u = (evenRecipLift m P).eval z := by
  have hsum : s ^ m * P.eval u = ∑ i ∈ Finset.range (m + 1), P.coeff i * s ^ (m - i) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc s ^ m * (P.coeff i * u ^ i)
        = P.coeff i * (s ^ (m - i + i) * u ^ i) := by rw [Nat.sub_add_cancel hi_le]; ring
      _ = P.coeff i * (s ^ (m - i) * (s * u) ^ i) := by rw [pow_add, mul_pow]; ring
      _ = P.coeff i * s ^ (m - i) := by rw [hsu, one_pow, mul_one]
  rw [hsum, evenRecipLift_def, eval_finsetSum]
  have hvanish : ∀ i ∈ Finset.range (m + 1),
      i ∉ Finset.image (fun k ↦ m - 2 * k) (Finset.range (m / 2 + 1)) →
      P.coeff i * s ^ (m - i) = 0 := by
    intro i hi hnot; have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpar_neq : m % 2 ≠ i % 2 := fun hmod ↦ hnot
      (Finset.mem_image.mpr ⟨(m - i) / 2, Finset.mem_range.mpr (by omega), by omega⟩)
    rcases Nat.even_or_odd m with hm | hm
    · rw [he hm i (Nat.odd_iff.mpr (by have := Nat.even_iff.mp hm; omega)), zero_mul]
    · rw [ho hm i (Nat.even_iff.mpr (by have := Nat.odd_iff.mp hm; omega)), zero_mul]
  rw [← Finset.sum_subset (fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)) hvanish]
  rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 : k₁ ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have h2 : k₂ ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂); omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
  rw [show m - (m - 2 * k) = 2 * k by omega, pow_mul, hs]

/-- Field evaluation identity for `Polynomial.evenRecipLift`. -/
theorem pow_mul_eval_inv_eq_eval_evenRecipLift {K : Type*} [Field K] {m : ℕ} {P : K[X]}
    (he : Even m → P.IsEven) (ho : Odd m → P.IsOdd) (hdeg : P.natDegree ≤ m)
    {s z : K} (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - z ^ 2) :
    s ^ m * P.eval (1 / s) = (evenRecipLift m P).eval z :=
  pow_mul_eval_eq_eval_evenRecipLift he ho hdeg (mul_one_div_cancel hs0) hs

end EvenRecipLiftEval
end Polynomial

namespace Polynomial.Chebyshev
open Polynomial
section ChebyshevEvenRecip

/-- Homogenized evaluation identity for `T K n`. -/
theorem pow_mul_eval_inv_T_eq_eval_evenRecipLift {K : Type*} [Field K] (n : ℕ) {s z : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - z ^ 2) :
    s ^ n * (T K n).eval (1 / s) = (evenRecipLift n (T K n)).eval z :=
  pow_mul_eval_inv_eq_eval_evenRecipLift T_nat_isEven_of_even T_nat_isOdd_of_odd
    (natDegree_le_of_degree_le (degree_T_le n)) hs0 hs

/-- Homogenized evaluation identity for `U K n`. -/
theorem pow_mul_eval_inv_U_eq_eval_evenRecipLift {K : Type*} [Field K] (n : ℕ) {s z : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - z ^ 2) :
    s ^ n * (U K n).eval (1 / s) = (evenRecipLift n (U K n)).eval z :=
  pow_mul_eval_inv_eq_eval_evenRecipLift U_nat_isEven_of_even U_nat_isOdd_of_odd
    (by
      have h2X : (2 * X : K[X]).natDegree ≤ 1 := by
        rw [mul_comm, ← C_ofNat]; exact (natDegree_mul_C_le _ _).trans natDegree_X_le
      induction n using Nat.twoStepInduction with
      | zero => simp
      | one => simpa using h2X
      | more k ih0 ih1 =>
        have hrec : U K (k + 2 : ℕ) = 2 * X * U K (k + 1 : ℕ) - U K (k : ℕ) := by
          have h := U_add_two K (k : ℤ); norm_cast at h ⊢
        rw [hrec]
        exact (natDegree_sub_le _ _).trans (max_le
          (natDegree_mul_le.trans ((add_le_add h2X ih1).trans (by omega))) (ih0.trans (by omega))))
    hs0 hs

private lemma coeff_one_T_odd_int (q : ℕ) :
    (T ℤ (2 * q + 1 : ℕ)).coeff 1 = (-1 : ℤ) ^ q * (2 * q + 1 : ℤ) := by
  have hcd : (derivative (T ℤ (2 * q + 1 : ℕ))).coeff 0 = (T ℤ (2 * q + 1 : ℕ)).coeff 1 := by
    simpa using (T ℤ (2 * q + 1 : ℕ)).coeff_derivative 0
  rw [coeff_zero_eq_eval_zero, T_derivative_eq_U] at hcd
  have hsub : ((2 * q + 1 : ℕ) : ℤ) - 1 = 2 * (q : ℤ) := by omega
  rw [← hcd, eval_mul, eval_intCast, hsub, U_eval_two_mul_zero, Int.coe_negOnePow_natCast]
  push_cast; ring

private lemma coeff_one_U_odd_int (q : ℕ) :
    (U ℤ (2 * q + 1 : ℕ)).coeff 1 = (-1 : ℤ) ^ q * (2 * q + 2 : ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hrec : U ℤ (2 * (q + 1) + 1 : ℕ) =
        2 * X * U ℤ (2 * q + 2 : ℕ) - U ℤ (2 * q + 1 : ℕ) := by
      have h := U_add_two ℤ ((2 * q + 1 : ℕ) : ℤ)
      rw [show ((2 * q + 1 : ℕ) : ℤ) + 2 = ((2 * (q + 1) + 1 : ℕ) : ℤ) by omega,
        show ((2 * q + 1 : ℕ) : ℤ) + 1 = ((2 * q + 2 : ℕ) : ℤ) by omega] at h; exact h
    have h0 : (U ℤ (2 * q + 2 : ℕ)).coeff 0 = (-1 : ℤ) ^ (q + 1) := by
      rw [coeff_zero_eq_eval_zero, show ((2 * q + 2 : ℕ) : ℤ) = 2 * ((q + 1 : ℕ) : ℤ) by omega,
        U_eval_two_mul_zero, Int.coe_negOnePow_natCast]; rfl
    rw [hrec, coeff_sub, mul_assoc, coeff_ofNat_mul, coeff_X_mul, h0, ih, pow_succ]
    push_cast; ring

private lemma natDegree_evenRecipLift_int_of_coeffs (n : ℕ) (P : ℤ[X])
    (h0 : ∀ q, n = q + q → P.coeff 0 = (-1 : ℤ) ^ q)
    (h1 : ∀ q, n = 2 * q + 1 → P.coeff 1 ≠ 0) :
    (evenRecipLift n P).natDegree = if Even n then n else n - 1 := by
  refine le_antisymm (natDegree_evenRecipLift_le n P) ?_
  have htop : (evenRecipLift n P).coeff (2 * (n / 2)) ≠ 0 := by
    rw [coeff_two_mul_div_two_evenRecipLift]
    rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [show n - 2 * (n / 2) = 0 by omega, show n / 2 = q by omega, h0 q hq,
        ← mul_pow, neg_one_mul, neg_neg, one_pow]
      exact one_ne_zero
    · rw [show n - 2 * (n / 2) = 1 by omega]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (h1 q hq)
  have hle_deg := le_natDegree_of_ne_zero htop
  split_ifs with hn
  · rwa [Nat.mul_div_cancel' hn.two_dvd] at hle_deg
  · obtain ⟨q, rfl⟩ := Nat.not_even_iff_odd.mp hn
    rwa [show 2 * ((2 * q + 1) / 2) = 2 * q + 1 - 1 by omega] at hle_deg

/-- Exact natural degree of `evenRecipLift n (T ℤ n)`: `n` for even `n`, `n - 1` for odd `n`. -/
theorem natDegree_evenRecipLift_T_int (n : ℕ) :
    (evenRecipLift n (T ℤ n)).natDegree = if Even n then n else n - 1 :=
  natDegree_evenRecipLift_int_of_coeffs n (T ℤ n)
    (fun q hq ↦ by rw [hq, coeff_zero_eq_eval_zero, show ((q + q : ℕ) : ℤ) = 2 * (q : ℤ) by omega,
      T_eval_two_mul_zero, Int.coe_negOnePow_natCast]; rfl)
    (fun q hq ↦ by rw [hq, coeff_one_T_odd_int]
                   exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega))

/-- Exact natural degree of `evenRecipLift n (U ℤ n)`: `n` for even `n`, `n - 1` for odd `n`. -/
theorem natDegree_evenRecipLift_U_int (n : ℕ) :
    (evenRecipLift n (U ℤ n)).natDegree = if Even n then n else n - 1 :=
  natDegree_evenRecipLift_int_of_coeffs n (U ℤ n)
    (fun q hq ↦ by rw [hq, coeff_zero_eq_eval_zero, show ((q + q : ℕ) : ℤ) = 2 * (q : ℤ) by omega,
      U_eval_two_mul_zero, Int.coe_negOnePow_natCast]; rfl)
    (fun q hq ↦ by rw [hq, coeff_one_U_odd_int]
                   exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega))

/-- Over any commutative ring `R`, `(2 : R[X])` divides `evenRecipLift n (U R n)` when `Odd n`. -/
theorem two_dvd_evenRecipLift_U_of_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n) :
    (2 : R[X]) ∣ evenRecipLift n (U R n) := by
  obtain ⟨Q, hQ⟩ := two_dvd_U_of_odd (R := R) hn
  refine ⟨evenRecipLift n Q, ?_⟩
  rw [hQ, show (2 : R[X]) * Q = (2 : R) • Q by rw [smul_eq_C_mul, C_ofNat], evenRecipLift_smul,
    smul_eq_C_mul, C_ofNat]

end ChebyshevEvenRecip
/-! ### Section 5: Fibonacci/Lucas Identities, Consecutive Resultants, and Witnesses -/
section FibLucasAndResultants

/-- Fibonacci–Chebyshev identity: `(Nat.fib (n + 1) : ℂ) = (-I) ^ n * (U ℂ n).eval (I / 2)`. -/
theorem fib_succ_eq_eval_U_I_div_two (n : ℕ) :
    (Nat.fib (n + 1) : ℂ) = (-Complex.I) ^ n * (U ℂ n).eval (Complex.I / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.reduceAdd, Nat.fib_two, Nat.cast_one, pow_one, U_one, eval_mul,
      eval_ofNat, eval_X]
    rw [show 2 * (Complex.I / 2) = Complex.I by ring, neg_mul, Complex.I_mul_I, neg_neg]
  | more k ih0 ih1 =>
    have hrec : U ℂ (k + 2 : ℕ) = 2 * X * U ℂ (k + 1 : ℕ) - U ℂ (k : ℕ) := by
      have h := U_add_two ℂ (k : ℤ); norm_cast at h ⊢
    have hk1 : (k + 1 + 1 : ℕ) = k + 2 := by omega
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two, Nat.cast_add, ih0,
      ← hk1, ih1, hk1, hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    have h1 : (-Complex.I) ^ (k + 2) * (2 * (Complex.I / 2)) = (-Complex.I) ^ (k + 1) := by
      rw [pow_succ, mul_assoc, show 2 * (Complex.I / 2) = Complex.I by ring, neg_mul,
        Complex.I_mul_I, neg_neg, mul_one]
    have h2 : (-Complex.I) ^ (k + 2) = -((-Complex.I) ^ k) := by
      rw [pow_add, neg_sq, Complex.I_sq]; ring
    rw [mul_sub, ← mul_assoc _ (2 * (Complex.I / 2)), h1, h2]; ring

/-- Lucas–Chebyshev identity: `(LinearRecurrence.lucasV (1 : ℤ) (-1) n : ℂ) =
2 * (-I) ^ n * (T ℂ n).eval (I / 2)`. -/
theorem lucasV_eq_eval_T_I_div_two (n : ℕ) :
    (LinearRecurrence.lucasV (1 : ℤ) (-1) n : ℂ) =
      2 * (-Complex.I) ^ n * (T ℂ n).eval (Complex.I / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [LinearRecurrence.lucasV_one, Int.cast_one, pow_one, Nat.cast_one, T_one, eval_X]
    calc (1 : ℂ) = -(Complex.I * Complex.I) := by rw [Complex.I_mul_I, neg_neg]
      _ = 2 * (-Complex.I) * (Complex.I / 2) := by ring
  | more k ih0 ih1 =>
    have hrec : T ℂ (k + 2 : ℕ) = 2 * X * T ℂ (k + 1 : ℕ) - T ℂ (k : ℕ) := by
      have h := T_add_two ℂ (k : ℤ); norm_cast at h ⊢
    rw [LinearRecurrence.lucasV_add_two, ih0, ih1, hrec, eval_sub, eval_mul, eval_mul,
      eval_ofNat, eval_X, Int.cast_one, one_mul, neg_one_mul, sub_neg_eq_add]
    have h1 : 2 * (-Complex.I) ^ (k + 2) * (2 * (Complex.I / 2)) = 2 * (-Complex.I) ^ (k + 1) := by
      rw [pow_succ]
      calc 2 * ((-Complex.I) ^ (k + 1) * -Complex.I) * (2 * (Complex.I / 2))
          = 2 * (-Complex.I) ^ (k + 1) * -(Complex.I * Complex.I) := by ring
        _ = 2 * (-Complex.I) ^ (k + 1) := by rw [Complex.I_mul_I, neg_neg, mul_one]
    have h2 : (-Complex.I) ^ (k + 2) = -((-Complex.I) ^ k) := by
      rw [pow_add, neg_sq, Complex.I_sq]; ring
    rw [mul_sub, ← mul_assoc _ (2 * (Complex.I / 2)), h1, h2]; ring

private lemma resultant_chebyshev_step (P : ℕ → ℤ[X])
    (hrec : ∀ k, P (k + 2) = 2 * X * P (k + 1) - P k)
    (hdeg : ∀ k, (P k).natDegree = k) (n : ℕ) :
    (P (n + 1)).resultant (P (n + 2)) =
      (-1 : ℤ) ^ (n + 1) * (P (n + 1)).leadingCoeff ^ 2 * (P n).resultant (P (n + 1)) := by
  have hm : (P (n + 1)).natDegree = n + 1 := hdeg (n + 1)
  have hk : (P (n + 2)).natDegree = n + 2 := hdeg (n + 2)
  have hn : (P n).natDegree = n := hdeg n
  have h2X_deg : (2 * X : ℤ[X]).natDegree + (n + 1) ≤ n + 2 := by
    have h : (2 * X : ℤ[X]).natDegree ≤ 1 := by
      rw [mul_comm, ← C_ofNat]; exact (natDegree_mul_C_le _ _).trans natDegree_X_le
    omega
  have hrew : P (n + 2) = -P n + P (n + 1) * (2 * X) := by rw [hrec n]; ring
  have hsign_even : (-1 : ℤ) ^ ((n + 1) * n) = 1 := by
    simpa [Int.coe_negOnePow_natCast] using (Nat.even_mul_pred_self (n + 1)).neg_one_pow
  have h1 : (P (n + 1)).resultant (P (n + 2)) =
      (P (n + 1)).resultant (P (n + 2)) (n + 1) (n + 2) := by rw [Polynomial.resultant, hm, hk]; rfl
  have h2 : (P n).resultant (P (n + 1)) = (P n).resultant (P (n + 1)) n (n + 1) := by
    rw [Polynomial.resultant, hn, hm]; rfl
  rw [h1, h2, hrew, resultant_add_mul_right _ _ _ _ _ h2X_deg hm.le,
    show -P n = Polynomial.C (-1 : ℤ) * P n by simp, resultant_C_mul_right,
    resultant_add_right_deg _ _ _ _ _ hn.le, resultant_comm, ← mul_assoc, ← mul_assoc,
    show (P (n + 1)).coeff (n + 1) = (P (n + 1)).leadingCoeff by rw [leadingCoeff, hm],
    mul_comm ((-1 : ℤ) ^ (n + 1)), mul_assoc, hsign_even, one_mul]

private lemma neg_one_pow_tri_succ (n : ℕ) :
    (-1 : ℤ) ^ ((n + 1) * (n + 2) / 2) = (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n * (n + 1) / 2) := by
  have hdiv : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
    have heven := Nat.even_mul_succ_self n
    have hmul : 2 * (n * (n + 1) / 2 + (n + 1)) = (n + 1) * (n + 2) := by
      rw [mul_add, Nat.mul_div_cancel' heven.two_dvd]; ring
    omega
  rw [hdiv, pow_add, mul_comm]

/-- Exact consecutive resultant of `U_n` and `U_{n + 1}` over `ℤ`. -/
theorem resultant_U_succ (n : ℕ) :
    (U ℤ n).resultant (U ℤ (n + 1)) =
      (-1 : ℤ) ^ (n * (n + 1) / 2) * (2 : ℤ) ^ (n * (n + 1)) := by
  have hrec : ∀ k : ℕ, U ℤ (k + 2 : ℕ) = 2 * X * U ℤ (k + 1 : ℕ) - U ℤ (k : ℕ) := fun k ↦ by
    have h := U_add_two ℤ (k : ℤ); norm_cast at h ⊢
  have hdeg : ∀ k : ℕ, (U ℤ (k : ℕ)).natDegree = k := fun k ↦ natDegree_U_natCast ℤ k
  induction n with
  | zero =>
    have hres : (U ℤ 0).resultant (U ℤ 1) = (U ℤ 0).resultant (U ℤ 1) 0 1 := by
      rw [Polynomial.resultant, show (U ℤ 0).natDegree = 0 from hdeg 0,
        show (U ℤ 1).natDegree = 1 from hdeg 1]; rfl
    simp only [Nat.cast_zero, zero_add, Nat.zero_div, pow_zero, mul_one]
    change (U ℤ 0).resultant (U ℤ 1) = 1
    rw [hres, show U ℤ 0 = 1 from U_zero ℤ, resultant_one_left]; simp
  | succ n ih =>
    have hstep := resultant_chebyshev_step (fun k ↦ U ℤ k) hrec hdeg n
    change (U ℤ (n + 1 : ℕ)).resultant (U ℤ (n + 2 : ℕ)) = _
    rw [hstep]
    change (-1 : ℤ) ^ (n + 1) * (U ℤ (n + 1 : ℕ)).leadingCoeff ^ 2 *
        (U ℤ (n : ℕ)).resultant (U ℤ (n + 1 : ℕ)) = _
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega] at ih
    rw [ih, leadingCoeff_U_natCast, neg_one_pow_tri_succ]
    have hexp : 2 * (n + 1) + n * (n + 1) = (n + 1) * (n + 1 + 1) := by ring
    rw [← pow_mul, mul_comm (n + 1) 2, ← hexp, pow_add]; ring

/-- Exact consecutive resultant of `T_n` and `T_{n + 1}` over `ℤ`. -/
theorem resultant_T_succ (n : ℕ) :
    (T ℤ n).resultant (T ℤ (n + 1)) =
      (-1 : ℤ) ^ (n * (n + 1) / 2) * (2 : ℤ) ^ ((n - 1) * n) := by
  have hrec : ∀ k : ℕ, T ℤ (k + 2 : ℕ) = 2 * X * T ℤ (k + 1 : ℕ) - T ℤ (k : ℕ) := fun k ↦ by
    have h := T_add_two ℤ (k : ℤ); norm_cast at h ⊢
  have hdeg : ∀ k : ℕ, (T ℤ (k : ℕ)).natDegree = k := fun k ↦ by
    rw [natDegree_T, Int.natAbs_natCast]
  induction n with
  | zero =>
    have hres : (T ℤ 0).resultant (T ℤ 1) = (T ℤ 0).resultant (T ℤ 1) 0 1 := by
      rw [Polynomial.resultant, show (T ℤ 0).natDegree = 0 from hdeg 0,
        show (T ℤ 1).natDegree = 1 from hdeg 1]; rfl
    simp only [Nat.cast_zero, zero_add, Nat.zero_div, pow_zero, mul_zero, mul_one]
    change (T ℤ 0).resultant (T ℤ 1) = 1
    rw [hres, show T ℤ 0 = 1 from T_zero ℤ, resultant_one_left]; simp
  | succ n ih =>
    have hstep := resultant_chebyshev_step (fun k ↦ T ℤ k) hrec hdeg n
    change (T ℤ (n + 1 : ℕ)).resultant (T ℤ (n + 2 : ℕ)) = _
    rw [hstep]
    change (-1 : ℤ) ^ (n + 1) * (T ℤ (n + 1 : ℕ)).leadingCoeff ^ 2 *
        (T ℤ (n : ℕ)).resultant (T ℤ (n + 1 : ℕ)) = _
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega] at ih
    rw [ih, leadingCoeff_T, Int.natAbs_natCast, Nat.add_sub_cancel, neg_one_pow_tri_succ]
    have hexp : 2 * n + (n - 1) * n = n * (n + 1) := by
      cases n with | zero => simp | succ m => rw [show m + 1 - 1 = m by omega]; ring
    rw [← pow_mul, mul_comm n 2, ← hexp, pow_add]; ring
end FibLucasAndResultants
/-! ### Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- Base-case witness at `n = 0`: `evenRecipLift 0 (T ℤ 0)` and `evenRecipLift 0 (U ℤ 0)` have
degree `0`, and `(U ℤ 0).resultant (U ℤ 1) = 1 = (T ℤ 0).resultant (T ℤ 1)`. -/
theorem chebyshev_zero_degree_resultant_witness :
    (evenRecipLift 0 (T ℤ 0)).natDegree = 0 ∧ (evenRecipLift 0 (U ℤ 0)).natDegree = 0 ∧
      (U ℤ 0).resultant (U ℤ 1) = 1 ∧ (T ℤ 0).resultant (T ℤ 1) = 1 := by
  have h1 := natDegree_evenRecipLift_T_int 0; have h2 := natDegree_evenRecipLift_U_int 0
  have h3 := resultant_U_succ 0; have h4 := resultant_T_succ 0
  simp only [Even.zero, ↓reduceIte, mul_zero, Nat.zero_div, pow_zero, mul_one, zero_add,
    Nat.cast_zero] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Nontrivial consecutive resultant witness at `n = 2`: `Res(U_2, U_3) = -64`,
`Res(T_2, T_3) = -4`. -/
theorem chebyshev_resultant_two_witness :
    (U ℤ 2).resultant (U ℤ 3) = -64 ∧ (T ℤ 2).resultant (T ℤ 3) = -4 :=
  ⟨by simpa using (resultant_U_succ 2).trans (by norm_num),
    by simpa using (resultant_T_succ 2).trans (by norm_num)⟩

/-- Sharpness witness for `eval_U_complex_eq_sqrt` and `eval_U_real_eq_sqrt`: at `x = ±1`,
`Complex.sqrt (x ^ 2 - 1) = 0` and `Real.sqrt (x ^ 2 - 1) = 0`, whereas `U_n(±1) ≠ 0`. -/
theorem eval_U_sqrt_binet_sharpness_at_pm_one (n : ℕ) :
    (U ℂ n).eval 1 ≠ ((1 + Complex.sqrt ((1 : ℂ) ^ 2 - 1)) ^ (n + 1) -
        (1 - Complex.sqrt ((1 : ℂ) ^ 2 - 1)) ^ (n + 1)) /
          (2 * Complex.sqrt ((1 : ℂ) ^ 2 - 1)) ∧
      (U ℂ n).eval (-1) ≠ ((-1 + Complex.sqrt ((-1 : ℂ) ^ 2 - 1)) ^ (n + 1) -
        (-1 - Complex.sqrt ((-1 : ℂ) ^ 2 - 1)) ^ (n + 1)) /
          (2 * Complex.sqrt ((-1 : ℂ) ^ 2 - 1)) ∧
      (U ℝ n).eval 1 ≠ ((1 + Real.sqrt ((1 : ℝ) ^ 2 - 1)) ^ (n + 1) -
        (1 - Real.sqrt ((1 : ℝ) ^ 2 - 1)) ^ (n + 1)) /
          (2 * Real.sqrt ((1 : ℝ) ^ 2 - 1)) ∧
      (U ℝ n).eval (-1) ≠ ((-1 + Real.sqrt ((-1 : ℝ) ^ 2 - 1)) ^ (n + 1) -
        (-1 - Real.sqrt ((-1 : ℝ) ^ 2 - 1)) ^ (n + 1)) /
          (2 * Real.sqrt ((-1 : ℝ) ^ 2 - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [U_eval_one]; norm_cast
  · rw [U_eval_neg_one]
    simp only [Int.coe_negOnePow, Int.natAbs_natCast, Int.cast_natCast, even_two, Even.neg_pow,
      one_pow, sub_self, Complex.sqrt_zero, add_zero, sub_zero, mul_zero, div_zero, ne_eq,
      mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
    exact Nat.cast_add_one_ne_zero n
  · simp only [U_eval_one, Int.cast_natCast, one_pow, sub_self, Real.sqrt_zero, add_zero,
      sub_zero, mul_zero, div_zero, ne_eq]
    exact Nat.cast_add_one_ne_zero n
  · rw [U_eval_neg_one]
    simp only [Int.coe_negOnePow, Int.natAbs_natCast, Int.cast_natCast, even_two, Even.neg_pow,
      one_pow, sub_self, Real.sqrt_zero, add_zero, sub_zero, mul_zero, div_zero, ne_eq,
      mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
    exact Nat.cast_add_one_ne_zero n

/-- Sharpness witness for `eval_T_real_eq_sqrt`: at `x = 0`, `n = 2`, the RHS is `0 ≠ -1`. -/
theorem eval_T_real_sqrt_sharpness_at_zero :
    (T ℝ 2).eval 0 ≠
      ((0 + Real.sqrt ((0 : ℝ) ^ 2 - 1)) ^ 2 + (0 - Real.sqrt ((0 : ℝ) ^ 2 - 1)) ^ 2) / 2 := by
  rw [T_two, Real.sqrt_eq_zero_of_nonpos (by norm_num)]; norm_num

/-- Sharpness witness for `chebyshevC_eq_sum_binomial`: at `k = 0`, the RHS vanishes while
`C ℚ 0 = 2`. -/
theorem chebyshevC_zero_ne_sum_binomial :
    C ℚ 0 ≠ (0 : ℚ[X]) * ∑ j ∈ Finset.range (0 / 2 + 1),
      Polynomial.C ((-1 : ℚ) ^ j / ((0 - j : ℕ) : ℚ) * ((0 - j).choose j : ℚ)) *
        X ^ (0 - 2 * j) := by simp

/-- Sharpness witness for `two_dvd_evenRecipLift_U_of_odd`: `¬ 2 ∣ evenRecipLift 2 (U ℤ 2)`. -/
theorem not_two_dvd_evenRecipLift_U_two : ¬ (2 : ℤ[X]) ∣ evenRecipLift 2 (U ℤ 2) := by
  rintro ⟨Q, hQ⟩
  have hc2 := congrArg (fun p : ℤ[X] ↦ p.coeff 2) hQ
  have hcoeff : (evenRecipLift 2 (U ℤ 2)).coeff 2 = 1 := by
    have h := coeff_two_mul_div_two_evenRecipLift 2 (U ℤ 2)
    simp only [Nat.div_self zero_lt_two, Nat.reduceMul, Nat.sub_self, pow_one, neg_one_mul] at h
    rw [h, coeff_zero_eq_eval_zero, show (2 : ℤ) = 2 * 1 by rfl, U_eval_two_mul_zero]; norm_num
  rw [hcoeff, coeff_ofNat_mul] at hc2; omega
end Witnesses
end Polynomial.Chebyshev
