module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Chebyshev Polynomials of the Third and Fourth Kinds and Weighted Extremality

Defines the Chebyshev polynomials of the third kind `Polynomial.Chebyshev.V` and fourth kind
`Polynomial.Chebyshev.W` over arbitrary commutative rings `R`, together with the monic Chebyshev
polynomials of all four kinds (`monicChebyshevT`, `monicChebyshevU`, `monicChebyshevV`,
`monicChebyshevW`) over fields `K`. Develops their algebraic recurrences, reflection symmetries,
degrees and leading coefficients, trigonometric representations on `ℝ`, Jacobi polynomial bridges
and second-order differential equations over characteristic-zero fields, and exact weighted uniform
bounds and `(n + 1)`-point alternating extrema on `[-1, 1]` for the four Jacobi weight corners
`(ρ_α, ρ_β) ∈ {0, 1/2}²`.

## Main declarations

* Definitions and algebraic identities for third- and fourth-kind Chebyshev polynomials:
  `Polynomial.Chebyshev.V`, `Polynomial.Chebyshev.V_def`, `Polynomial.Chebyshev.W`,
  `Polynomial.Chebyshev.W_def`, `Polynomial.Chebyshev.V_zero`, `Polynomial.Chebyshev.V_one`,
  `Polynomial.Chebyshev.V_two`, `Polynomial.Chebyshev.W_zero`, `Polynomial.Chebyshev.W_one`,
  `Polynomial.Chebyshev.W_two`, `Polynomial.Chebyshev.V_eq_U_sub`,
  `Polynomial.Chebyshev.W_eq_U_add`, `Polynomial.Chebyshev.V_add_two`,
  `Polynomial.Chebyshev.W_add_two`, `Polynomial.Chebyshev.V_add_W`,
  `Polynomial.Chebyshev.W_sub_V`, `Polynomial.Chebyshev.map_V`, `Polynomial.Chebyshev.map_W`,
  `Polynomial.Chebyshev.V_comp_neg_X`, `Polynomial.Chebyshev.W_comp_neg_X`,
  `Polynomial.Chebyshev.V_eval_neg`, `Polynomial.Chebyshev.W_eval_neg`,
  `Polynomial.Chebyshev.V_eval_one`, `Polynomial.Chebyshev.V_eval_neg_one`,
  `Polynomial.Chebyshev.W_eval_one`, `Polynomial.Chebyshev.W_eval_neg_one`,
  `Polynomial.Chebyshev.degree_V`, `Polynomial.Chebyshev.natDegree_V`,
  `Polynomial.Chebyshev.leadingCoeff_V`, `Polynomial.Chebyshev.V_ne_zero`,
  `Polynomial.Chebyshev.degree_W`, `Polynomial.Chebyshev.natDegree_W`,
  `Polynomial.Chebyshev.leadingCoeff_W`, `Polynomial.Chebyshev.W_ne_zero`,
  `Polynomial.Chebyshev.S_sq_sub_one`, `Polynomial.Chebyshev.U_sq_sub_one`,
  `Polynomial.Chebyshev.U_sq_sub_one_nat`, `Polynomial.Chebyshev.V_sq_sub_one`,
  `Polynomial.Chebyshev.V_sq_sub_one_succ`, `Polynomial.Chebyshev.W_sq_sub_one`,
  `Polynomial.Chebyshev.W_sq_sub_one_succ`.
* Monic Chebyshev polynomials of all four kinds:
  `Polynomial.Chebyshev.monicChebyshevT`, `Polynomial.Chebyshev.monicChebyshevT_def`,
  `Polynomial.Chebyshev.monicChebyshevU`, `Polynomial.Chebyshev.monicChebyshevU_def`,
  `Polynomial.Chebyshev.monicChebyshevV`, `Polynomial.Chebyshev.monicChebyshevV_def`,
  `Polynomial.Chebyshev.monicChebyshevW`, `Polynomial.Chebyshev.monicChebyshevW_def`,
  `Polynomial.Chebyshev.monic_monicChebyshevT`, `Polynomial.Chebyshev.monic_monicChebyshevU`,
  `Polynomial.Chebyshev.monic_monicChebyshevV`, `Polynomial.Chebyshev.monic_monicChebyshevW`,
  `Polynomial.Chebyshev.natDegree_monicChebyshevT`,
  `Polynomial.Chebyshev.natDegree_monicChebyshevU`,
  `Polynomial.Chebyshev.natDegree_monicChebyshevV`,
  `Polynomial.Chebyshev.natDegree_monicChebyshevW`.
* Real trigonometric identities and endpoint sharpness:
  `Polynomial.Chebyshev.V_real_cos`, `Polynomial.Chebyshev.W_real_cos`,
  `Polynomial.Chebyshev.U_real_cos_eq_div_int`,
  `Polynomial.Chebyshev.V_real_cos_eq_div`, `Polynomial.Chebyshev.W_real_cos_eq_div`,
  `Polynomial.Chebyshev.U_eval_one_ne_sin_div`,
  `Polynomial.Chebyshev.V_eval_neg_one_ne_cos_div`, `Polynomial.Chebyshev.W_eval_one_ne_sin_div`,
  `Polynomial.Chebyshev.sqrt_one_add_cos_eq`, `Polynomial.Chebyshev.sqrt_one_sub_cos_eq`,
  `Polynomial.Chebyshev.sqrt_one_sub_cos_sq_eq`.
* Jacobi bridges and ODEs over characteristic-zero fields:
  `Polynomial.Chebyshev.C_choose_mul_V_eq_jacobiPoly`,
  `Polynomial.Chebyshev.V_eq_C_mul_jacobiPoly`,
  `Polynomial.Chebyshev.C_choose_mul_W_eq_jacobiPoly`,
  `Polynomial.Chebyshev.W_eq_C_mul_jacobiPoly`,
  `Polynomial.Chebyshev.W_eq_C_choose_add_half_mul_jacobiPoly`,
  `Polynomial.Chebyshev.V_ode`, `Polynomial.Chebyshev.W_ode`.
* Exact `[-1, 1]` weighted uniform bounds and `(n + 1)`-point alternating extrema:
  `Polynomial.Chebyshev.abs_eval_monicChebyshevT_le`,
  `Polynomial.Chebyshev.abs_eval_monicChebyshevT_le_rpow`,
  `Polynomial.Chebyshev.abs_sqrt_one_sub_sq_mul_eval_monicChebyshevU_le`,
  `Polynomial.Chebyshev.abs_sqrt_one_add_mul_eval_monicChebyshevV_le`,
  `Polynomial.Chebyshev.abs_sqrt_one_sub_mul_eval_monicChebyshevW_le`,
  `Polynomial.Chebyshev.exists_equioscillation_monicChebyshevT`,
  `Polynomial.Chebyshev.exists_equioscillation_monicChebyshevU`,
  `Polynomial.Chebyshev.exists_equioscillation_monicChebyshevV`,
  `Polynomial.Chebyshev.exists_equioscillation_monicChebyshevW`.
* Low-degree integer and boundary sharpness witnesses:
  `Polynomial.Chebyshev.V_int_zero`, `Polynomial.Chebyshev.V_int_one`,
  `Polynomial.Chebyshev.V_int_two`, `Polynomial.Chebyshev.W_int_zero`,
  `Polynomial.Chebyshev.W_int_one`, `Polynomial.Chebyshev.W_int_two`,
  `Polynomial.Chebyshev.V_int_zero_sq_sub_one`,
  `Polynomial.Chebyshev.W_int_zero_sq_sub_one`,
  `Polynomial.Chebyshev.V_int_one_sq_sub_one`,
  `Polynomial.Chebyshev.W_int_one_sq_sub_one`,
  `Polynomial.Chebyshev.abs_eval_monicChebyshevT_zero_ne_two`.

## References

* D. A. Wolfram, *Factoring Variants of Chebyshev Polynomials with Minimal Polynomials of
  $\cos(\frac{2\pi}{d})$*, arXiv:2106.14585 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Polynomial

namespace Polynomial.Chebyshev

/-! ### Section 1: Chebyshev Polynomials of the Third and Fourth Kinds -/

section ThirdAndFourthKinds

variable (R : Type*) [CommRing R]

/-- The `n`-th Chebyshev polynomial of the third kind `V_n(X) ∈ R[X]`, defined via
`V_n(X) = U_n(X) - U_{n - 1}(X)` (with `U_{-1} = 0`). -/
def V (n : ℕ) : R[X] :=
  U R (n : ℤ) - U R ((n : ℤ) - 1)

/-- Definitional unfolding of `Polynomial.Chebyshev.V`. -/
theorem V_def (n : ℕ) : V R n = U R (n : ℤ) - U R ((n : ℤ) - 1) := by rfl

/-- The `n`-th Chebyshev polynomial of the fourth kind `W_n(X) ∈ R[X]`, defined via
`W_n(X) = U_n(X) + U_{n - 1}(X)` (with `U_{-1} = 0`). -/
def W (n : ℕ) : R[X] :=
  U R (n : ℤ) + U R ((n : ℤ) - 1)

/-- Definitional unfolding of `Polynomial.Chebyshev.W`. -/
theorem W_def (n : ℕ) : W R n = U R (n : ℤ) + U R ((n : ℤ) - 1) := by rfl

@[simp, grind =]
theorem V_zero : V R 0 = 1 := by
  simp [V_def]

@[simp, grind =]
theorem V_one : V R 1 = 2 * X - 1 := by
  simp [V_def]

/-- Explicit form of `V R 2 = 4 * X ^ 2 - 2 * X - 1`. -/
theorem V_two : V R 2 = 4 * X ^ 2 - 2 * X - 1 := by
  rw [V_def]
  have h1 : ((2 : ℕ) : ℤ) - 1 = 1 := by norm_num
  rw [h1, show ((2 : ℕ) : ℤ) = 2 by rfl, U_two, U_one]
  ring

@[simp, grind =]
theorem W_zero : W R 0 = 1 := by
  simp [W_def]

@[simp, grind =]
theorem W_one : W R 1 = 2 * X + 1 := by
  simp [W_def]

/-- Explicit form of `W R 2 = 4 * X ^ 2 + 2 * X - 1`. -/
theorem W_two : W R 2 = 4 * X ^ 2 + 2 * X - 1 := by
  rw [W_def]
  have h1 : ((2 : ℕ) : ℤ) - 1 = 1 := by norm_num
  rw [h1, show ((2 : ℕ) : ℤ) = 2 by rfl, U_two, U_one]
  ring

/-- Expression of `V_{n + 1}` as a difference of consecutive Chebyshev polynomials of the second
kind: `V_{n + 1} = U_{n + 1} - U_n`. -/
theorem V_eq_U_sub (n : ℕ) : V R (n + 1) = U R ((n + 1 : ℕ) : ℤ) - U R (n : ℤ) := by
  rw [V_def]
  congr 2
  push_cast
  ring

/-- Expression of `W_{n + 1}` as a sum of consecutive Chebyshev polynomials of the second kind:
`W_{n + 1} = U_{n + 1} + U_n`. -/
theorem W_eq_U_add (n : ℕ) : W R (n + 1) = U R ((n + 1 : ℕ) : ℤ) + U R (n : ℤ) := by
  rw [W_def]
  congr 2
  push_cast
  ring

/-- Three-term recurrence for Chebyshev polynomials of the third kind:
`V_{n + 2} = 2 * X * V_{n + 1} - V_n`. -/
theorem V_add_two (n : ℕ) : V R (n + 2) = 2 * X * V R (n + 1) - V R n := by
  simp only [V_def]
  have h1 := U_add_two R (n : ℤ)
  have h2 := U_add_two R ((n : ℤ) - 1)
  have hcast2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [hcast2, hcast1]
  have hs1 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
  have hs2 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
  have hs3 : (n : ℤ) - 1 + 2 = (n : ℤ) + 1 := by ring
  have hs4 : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
  rw [hs1, hs2]
  rw [hs3, hs4] at h2
  linear_combination h1 - h2

/-- Three-term recurrence for Chebyshev polynomials of the fourth kind:
`W_{n + 2} = 2 * X * W_{n + 1} - W_n`. -/
theorem W_add_two (n : ℕ) : W R (n + 2) = 2 * X * W R (n + 1) - W R n := by
  simp only [W_def]
  have h1 := U_add_two R (n : ℤ)
  have h2 := U_add_two R ((n : ℤ) - 1)
  have hcast2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [hcast2, hcast1]
  have hs1 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
  have hs2 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
  have hs3 : (n : ℤ) - 1 + 2 = (n : ℤ) + 1 := by ring
  have hs4 : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
  rw [hs1, hs2]
  rw [hs3, hs4] at h2
  linear_combination h1 + h2

/-- Sum identity: `V_n + W_n = 2 * U_n`. -/
theorem V_add_W (n : ℕ) : V R n + W R n = 2 * U R (n : ℤ) := by
  rw [V_def, W_def]
  ring

/-- Difference identity: `W_{n + 1} - V_{n + 1} = 2 * U_n`. -/
theorem W_sub_V (n : ℕ) : W R (n + 1) - V R (n + 1) = 2 * U R (n : ℤ) := by
  rw [W_eq_U_add, V_eq_U_sub]
  ring

@[simp]
theorem map_V {R' : Type*} [CommRing R'] (f : R →+* R') (n : ℕ) :
    Polynomial.map f (V R n) = V R' n := by
  simp [V_def]

@[simp]
theorem map_W {R' : Type*} [CommRing R'] (f : R →+* R') (n : ℕ) :
    Polynomial.map f (W R n) = W R' n := by
  simp [W_def]

@[simp]
theorem aeval_V {R' : Type*} [CommRing R'] [Algebra R R'] (x : R') (n : ℕ) :
    Polynomial.aeval x (V R n) = (V R' n).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_V]

@[simp]
theorem aeval_W {R' : Type*} [CommRing R'] [Algebra R R'] (x : R') (n : ℕ) :
    Polynomial.aeval x (W R n) = (W R' n).eval x := by
  rw [aeval_def, eval₂_eq_eval_map, map_W]

@[simp]
theorem algebraMap_eval_V {R' : Type*} [CommRing R'] [Algebra R R'] (x : R) (n : ℕ) :
    algebraMap R R' ((V R n).eval x) = (V R' n).eval (algebraMap R R' x) := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_V]

@[simp]
theorem algebraMap_eval_W {R' : Type*} [CommRing R'] [Algebra R R'] (x : R) (n : ℕ) :
    algebraMap R R' ((W R n).eval x) = (W R' n).eval (algebraMap R R' x) := by
  rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_W]

private lemma U_comp_neg_X_nat (n : ℕ) :
    (U R (n : ℤ)).comp (-X) = Polynomial.C ((-1 : R) ^ n) * U R (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hrec : U R ((k + 2 : ℕ) : ℤ) =
        2 * X * U R ((k + 1 : ℕ) : ℤ) - U R (k : ℤ) := by
      have h := U_add_two R (k : ℤ)
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
      exact h
    rw [hrec, sub_comp, mul_comp, mul_comp, ofNat_comp, X_comp, ih1, ih0]
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring

/-- Reflection symmetry `V_n(-X) = (-1)^n * W_n(X)`. -/
theorem V_comp_neg_X (n : ℕ) :
    (V R n).comp (-X) = Polynomial.C ((-1 : R) ^ n) * W R n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [V_eq_U_sub, W_eq_U_add, sub_comp, U_comp_neg_X_nat, U_comp_neg_X_nat]
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring

/-- Reflection symmetry `W_n(-X) = (-1)^n * V_n(X)`. -/
theorem W_comp_neg_X (n : ℕ) :
    (W R n).comp (-X) = Polynomial.C ((-1 : R) ^ n) * V R n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [W_eq_U_add, V_eq_U_sub, add_comp, U_comp_neg_X_nat, U_comp_neg_X_nat]
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring

/-- Pointwise reflection symmetry `V_n(-x) = (-1)^n * W_n(x)`. -/
theorem V_eval_neg (n : ℕ) (x : R) :
    (V R n).eval (-x) = (-1 : R) ^ n * (W R n).eval x := by
  have h := congrArg (Polynomial.eval x) (V_comp_neg_X R n)
  simpa [eval_comp] using h

/-- Pointwise reflection symmetry `W_n(-x) = (-1)^n * V_n(x)`. -/
theorem W_eval_neg (n : ℕ) (x : R) :
    (W R n).eval (-x) = (-1 : R) ^ n * (V R n).eval x := by
  have h := congrArg (Polynomial.eval x) (W_comp_neg_X R n)
  simpa [eval_comp] using h

@[simp, grind =]
theorem V_eval_one (n : ℕ) : (V R n).eval 1 = 1 := by
  rw [V_def, eval_sub, U_eval_one, U_eval_one]
  push_cast
  ring

/-- Evaluation of `V R n` at `-1`: `(V R n).eval (-1) = (-1) ^ n * (2 * n + 1)`. -/
theorem V_eval_neg_one (n : ℕ) :
    (V R n).eval (-1) = (-1 : R) ^ n * (2 * (n : R) + 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [V_eq_U_sub, eval_sub, U_eval_neg_one, U_eval_neg_one]
    simp only [Int.cast_negOnePow_natCast, pow_succ]
    push_cast
    ring

@[simp, grind =]
theorem W_eval_one (n : ℕ) : (W R n).eval 1 = 2 * (n : R) + 1 := by
  rw [W_def, eval_add, U_eval_one, U_eval_one]
  push_cast
  ring

/-- Evaluation of `W R n` at `-1`: `(W R n).eval (-1) = (-1) ^ n`. -/
theorem W_eval_neg_one (n : ℕ) : (W R n).eval (-1) = (-1 : R) ^ n := by
  have h := W_eval_neg R n 1
  simpa [V_eval_one] using h

@[simp]
theorem degree_V [IsDomain R] [NeZero (2 : R)] (n : ℕ) : (V R n).degree = n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [V_eq_U_sub, degree_sub_eq_left_of_degree_lt]
    · exact degree_U_natCast R (k + 1)
    · rw [degree_U_natCast R k, degree_U_natCast R (k + 1)]
      exact_mod_cast Nat.lt_succ_self k

@[simp]
theorem natDegree_V [IsDomain R] [NeZero (2 : R)] (n : ℕ) : (V R n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_V R n)

@[simp]
theorem leadingCoeff_V [IsDomain R] [NeZero (2 : R)] (n : ℕ) :
    (V R n).leadingCoeff = 2 ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [V_eq_U_sub, leadingCoeff_sub_of_degree_lt]
    · exact leadingCoeff_U_natCast R (k + 1)
    · rw [degree_U_natCast R k, degree_U_natCast R (k + 1)]
      exact_mod_cast Nat.lt_succ_self k

/-- `V R n` is nonzero over any integral domain with `2 ≠ 0`. -/
theorem V_ne_zero [IsDomain R] [NeZero (2 : R)] (n : ℕ) : V R n ≠ 0 :=
  (V R n).degree_ne_bot.mp (by simp [degree_V R n])

@[simp]
theorem degree_W [IsDomain R] [NeZero (2 : R)] (n : ℕ) : (W R n).degree = n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [W_eq_U_add, degree_add_eq_left_of_degree_lt]
    · exact degree_U_natCast R (k + 1)
    · rw [degree_U_natCast R k, degree_U_natCast R (k + 1)]
      exact_mod_cast Nat.lt_succ_self k

@[simp]
theorem natDegree_W [IsDomain R] [NeZero (2 : R)] (n : ℕ) : (W R n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_W R n)

@[simp]
theorem leadingCoeff_W [IsDomain R] [NeZero (2 : R)] (n : ℕ) :
    (W R n).leadingCoeff = 2 ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [W_eq_U_add, leadingCoeff_add_of_degree_lt']
    · exact leadingCoeff_U_natCast R (k + 1)
    · rw [degree_U_natCast R k, degree_U_natCast R (k + 1)]
      exact_mod_cast Nat.lt_succ_self k

/-- `W R n` is nonzero over any integral domain with `2 ≠ 0`. -/
theorem W_ne_zero [IsDomain R] [NeZero (2 : R)] (n : ℕ) : W R n ≠ 0 :=
  (W R n).degree_ne_bot.mp (by simp [degree_W R n])

/-- Algebraic Turán identity for rescaled second-kind Chebyshev polynomials over any commutative
ring `R`: `S_n(X) ^ 2 - 1 = S_{n - 1}(X) * S_{n + 1}(X)`. -/
theorem S_sq_sub_one (n : ℤ) : S R n ^ 2 - 1 = S R (n - 1) * S R (n + 1) := by
  have h1 := S_sq_add_S_sq R (n - 1)
  rw [sub_add_cancel] at h1
  have h2 := S_add_one R n
  linear_combination h1 - S R (n - 1) * h2

/-- Algebraic Turán identity for second-kind Chebyshev polynomials over any commutative ring `R`:
`U_n(X) ^ 2 - 1 = U_{n - 1}(X) * U_{n + 1}(X)`. -/
theorem U_sq_sub_one (n : ℤ) : U R n ^ 2 - 1 = U R (n - 1) * U R (n + 1) := by
  have h := congrArg (fun p : R[X] ↦ p.comp (2 * X)) (S_sq_sub_one R n)
  simpa only [sub_comp, pow_comp, one_comp, mul_comp, S_comp_two_mul_X] using h

/-- Natural-index algebraic Turán identity for second-kind Chebyshev polynomials over any
commutative ring `R`: `U_n(X) ^ 2 - 1 = U_{n - 1}(X) * U_{n + 1}(X)` (with `U_{-1} = 0`). -/
theorem U_sq_sub_one_nat (n : ℕ) :
    U R (n : ℤ) ^ 2 - 1 = U R ((n : ℤ) - 1) * U R ((n + 1 : ℕ) : ℤ) := by
  simpa [Nat.cast_add, Nat.cast_one] using U_sq_sub_one R (n : ℤ)

/-- Algebraic Turán identity for third-kind Chebyshev polynomials over any commutative ring `R`
(valid for all `n : ℕ`, including `n = 0` via `U_{-1} = 0`):
`V_n(X) ^ 2 - 1 = 2 * (X - 1) * U_{n - 1}(X) * U_n(X)`. -/
theorem V_sq_sub_one (n : ℕ) :
    V R n ^ 2 - 1 = 2 * (X - 1) * U R ((n : ℤ) - 1) * U R (n : ℤ) := by
  rw [V_def]
  have hrec := U_add_two R ((n : ℤ) - 1)
  have hturan := U_sq_sub_one R (n : ℤ)
  have hs1 : (n : ℤ) - 1 + 2 = (n : ℤ) + 1 := by ring
  have hs2 : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
  rw [hs1, hs2] at hrec
  linear_combination hturan + U R ((n : ℤ) - 1) * hrec

/-- Successor-indexed algebraic Turán identity for third-kind Chebyshev polynomials:
`V_{n + 1}(X) ^ 2 - 1 = 2 * (X - 1) * U_n(X) * U_{n + 1}(X)`. -/
theorem V_sq_sub_one_succ (n : ℕ) :
    V R (n + 1) ^ 2 - 1 = 2 * (X - 1) * U R (n : ℤ) * U R ((n + 1 : ℕ) : ℤ) := by
  have h := V_sq_sub_one R (n + 1)
  rwa [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring] at h

/-- Algebraic Turán identity for fourth-kind Chebyshev polynomials over any commutative ring `R`
(valid for all `n : ℕ`, including `n = 0` via `U_{-1} = 0`):
`W_n(X) ^ 2 - 1 = 2 * (X + 1) * U_{n - 1}(X) * U_n(X)`. -/
theorem W_sq_sub_one (n : ℕ) :
    W R n ^ 2 - 1 = 2 * (X + 1) * U R ((n : ℤ) - 1) * U R (n : ℤ) := by
  rw [W_def]
  have hrec := U_add_two R ((n : ℤ) - 1)
  have hturan := U_sq_sub_one R (n : ℤ)
  have hs1 : (n : ℤ) - 1 + 2 = (n : ℤ) + 1 := by ring
  have hs2 : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
  rw [hs1, hs2] at hrec
  linear_combination hturan + U R ((n : ℤ) - 1) * hrec

/-- Successor-indexed algebraic Turán identity for fourth-kind Chebyshev polynomials:
`W_{n + 1}(X) ^ 2 - 1 = 2 * (X + 1) * U_n(X) * U_{n + 1}(X)`. -/
theorem W_sq_sub_one_succ (n : ℕ) :
    W R (n + 1) ^ 2 - 1 = 2 * (X + 1) * U R (n : ℤ) * U R ((n + 1 : ℕ) : ℤ) := by
  have h := W_sq_sub_one R (n + 1)
  rwa [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring] at h

end ThirdAndFourthKinds

/-! ### Section 2: Monic Chebyshev Polynomials of All Four Kinds -/

section MonicChebyshev

variable (K : Type*) [Field K]

/-- Monic Chebyshev polynomial of the first kind: `2^{-(n - 1)} * T_n(X)`
(with `monicChebyshevT K 0 = 1`). -/
def monicChebyshevT (n : ℕ) : K[X] :=
  Polynomial.C ((2 : K) ^ (n - 1))⁻¹ * T K (n : ℤ)

/-- Definitional unfolding of `monicChebyshevT`. -/
theorem monicChebyshevT_def (n : ℕ) :
    monicChebyshevT K n = Polynomial.C ((2 : K) ^ (n - 1))⁻¹ * T K (n : ℤ) := by rfl

/-- Monic Chebyshev polynomial of the second kind: `2^{-n} * U_n(X)`. -/
def monicChebyshevU (n : ℕ) : K[X] :=
  Polynomial.C ((2 : K) ^ n)⁻¹ * U K (n : ℤ)

/-- Definitional unfolding of `monicChebyshevU`. -/
theorem monicChebyshevU_def (n : ℕ) :
    monicChebyshevU K n = Polynomial.C ((2 : K) ^ n)⁻¹ * U K (n : ℤ) := by rfl

/-- Monic Chebyshev polynomial of the third kind: `2^{-n} * V_n(X)`. -/
def monicChebyshevV (n : ℕ) : K[X] :=
  Polynomial.C ((2 : K) ^ n)⁻¹ * V K n

/-- Definitional unfolding of `monicChebyshevV`. -/
theorem monicChebyshevV_def (n : ℕ) :
    monicChebyshevV K n = Polynomial.C ((2 : K) ^ n)⁻¹ * V K n := by rfl

/-- Monic Chebyshev polynomial of the fourth kind: `2^{-n} * W_n(X)`. -/
def monicChebyshevW (n : ℕ) : K[X] :=
  Polynomial.C ((2 : K) ^ n)⁻¹ * W K n

/-- Definitional unfolding of `monicChebyshevW`. -/
theorem monicChebyshevW_def (n : ℕ) :
    monicChebyshevW K n = Polynomial.C ((2 : K) ^ n)⁻¹ * W K n := by rfl

@[simp, grind =]
theorem monicChebyshevT_zero : monicChebyshevT K 0 = 1 := by
  simp [monicChebyshevT_def]

@[simp, grind =]
theorem monicChebyshevT_one : monicChebyshevT K 1 = X := by
  simp [monicChebyshevT_def]

@[simp, grind =]
theorem monicChebyshevU_zero : monicChebyshevU K 0 = 1 := by
  simp [monicChebyshevU_def]

@[simp, grind =]
theorem monicChebyshevU_one [NeZero (2 : K)] : monicChebyshevU K 1 = X := by
  rw [monicChebyshevU_def, pow_one, Nat.cast_one, U_one, ← mul_assoc, ← Polynomial.C_ofNat,
    ← map_mul, inv_mul_cancel₀ (NeZero.ne (2 : K)), map_one, one_mul]

@[simp, grind =]
theorem monicChebyshevV_zero : monicChebyshevV K 0 = 1 := by
  simp [monicChebyshevV_def]

@[simp, grind =]
theorem monicChebyshevV_one [NeZero (2 : K)] :
    monicChebyshevV K 1 = X - Polynomial.C (2 : K)⁻¹ := by
  rw [monicChebyshevV_def, pow_one, V_one, mul_sub, ← mul_assoc, ← Polynomial.C_ofNat, ← map_mul,
    inv_mul_cancel₀ (NeZero.ne (2 : K)), map_one, one_mul, mul_one]

@[simp, grind =]
theorem monicChebyshevW_zero : monicChebyshevW K 0 = 1 := by
  simp [monicChebyshevW_def]

@[simp, grind =]
theorem monicChebyshevW_one [NeZero (2 : K)] :
    monicChebyshevW K 1 = X + Polynomial.C (2 : K)⁻¹ := by
  rw [monicChebyshevW_def, pow_one, W_one, mul_add, ← mul_assoc, ← Polynomial.C_ofNat, ← map_mul,
    inv_mul_cancel₀ (NeZero.ne (2 : K)), map_one, one_mul, mul_one]

/-- Rescaling identity `2 ^ (n - 1) * monicChebyshevT K n = T K n`. -/
theorem C_two_pow_mul_monicChebyshevT [NeZero (2 : K)] (n : ℕ) :
    Polynomial.C ((2 : K) ^ (n - 1)) * monicChebyshevT K n = T K (n : ℤ) := by
  rw [monicChebyshevT_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (pow_ne_zero _ (NeZero.ne (2 : K))), map_one, one_mul]

/-- Rescaling identity `2 ^ n * monicChebyshevU K n = U K n`. -/
theorem C_two_pow_mul_monicChebyshevU [NeZero (2 : K)] (n : ℕ) :
    Polynomial.C ((2 : K) ^ n) * monicChebyshevU K n = U K (n : ℤ) := by
  rw [monicChebyshevU_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (pow_ne_zero _ (NeZero.ne (2 : K))), map_one, one_mul]

/-- Rescaling identity `2 ^ n * monicChebyshevV K n = V K n`. -/
theorem C_two_pow_mul_monicChebyshevV [NeZero (2 : K)] (n : ℕ) :
    Polynomial.C ((2 : K) ^ n) * monicChebyshevV K n = V K n := by
  rw [monicChebyshevV_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (pow_ne_zero _ (NeZero.ne (2 : K))), map_one, one_mul]

/-- Rescaling identity `2 ^ n * monicChebyshevW K n = W K n`. -/
theorem C_two_pow_mul_monicChebyshevW [NeZero (2 : K)] (n : ℕ) :
    Polynomial.C ((2 : K) ^ n) * monicChebyshevW K n = W K n := by
  rw [monicChebyshevW_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (pow_ne_zero _ (NeZero.ne (2 : K))), map_one, one_mul]

/-- `monicChebyshevT K n` is monic over any field with `2 ≠ 0`. -/
theorem monic_monicChebyshevT [NeZero (2 : K)] (n : ℕ) : (monicChebyshevT K n).Monic := by
  rw [Monic, monicChebyshevT_def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_T,
    Int.natAbs_natCast, inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne (2 : K)))]

@[simp]
theorem natDegree_monicChebyshevT [NeZero (2 : K)] (n : ℕ) :
    (monicChebyshevT K n).natDegree = n := by
  rw [monicChebyshevT_def,
    natDegree_C_mul (inv_ne_zero (pow_ne_zero _ (NeZero.ne (2 : K)))), natDegree_T,
    Int.natAbs_natCast]

/-- `monicChebyshevU K n` is monic over any field with `2 ≠ 0`. -/
theorem monic_monicChebyshevU [NeZero (2 : K)] (n : ℕ) : (monicChebyshevU K n).Monic := by
  rw [Monic, monicChebyshevU_def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_U_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne (2 : K)))]

@[simp]
theorem natDegree_monicChebyshevU [NeZero (2 : K)] (n : ℕ) :
    (monicChebyshevU K n).natDegree = n := by
  rw [monicChebyshevU_def,
    natDegree_C_mul (inv_ne_zero (pow_ne_zero _ (NeZero.ne (2 : K)))), natDegree_U_natCast]

/-- `monicChebyshevV K n` is monic over any field with `2 ≠ 0`. -/
theorem monic_monicChebyshevV [NeZero (2 : K)] (n : ℕ) : (monicChebyshevV K n).Monic := by
  rw [Monic, monicChebyshevV_def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_V,
    inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne (2 : K)))]

@[simp]
theorem natDegree_monicChebyshevV [NeZero (2 : K)] (n : ℕ) :
    (monicChebyshevV K n).natDegree = n := by
  rw [monicChebyshevV_def,
    natDegree_C_mul (inv_ne_zero (pow_ne_zero _ (NeZero.ne (2 : K)))), natDegree_V]

/-- `monicChebyshevW K n` is monic over any field with `2 ≠ 0`. -/
theorem monic_monicChebyshevW [NeZero (2 : K)] (n : ℕ) : (monicChebyshevW K n).Monic := by
  rw [Monic, monicChebyshevW_def, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_W,
    inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne (2 : K)))]

@[simp]
theorem natDegree_monicChebyshevW [NeZero (2 : K)] (n : ℕ) :
    (monicChebyshevW K n).natDegree = n := by
  rw [monicChebyshevW_def,
    natDegree_C_mul (inv_ne_zero (pow_ne_zero _ (NeZero.ne (2 : K)))), natDegree_W]

/-- Reflection symmetry `(monicChebyshevV K n).comp (-X) = (-1) ^ n * monicChebyshevW K n`. -/
theorem monicChebyshevV_comp_neg_X (n : ℕ) :
    (monicChebyshevV K n).comp (-X) = Polynomial.C ((-1 : K) ^ n) * monicChebyshevW K n := by
  rw [monicChebyshevV_def, monicChebyshevW_def, mul_comp, C_comp, V_comp_neg_X]
  ring

/-- Reflection symmetry `(monicChebyshevW K n).comp (-X) = (-1) ^ n * monicChebyshevV K n`. -/
theorem monicChebyshevW_comp_neg_X (n : ℕ) :
    (monicChebyshevW K n).comp (-X) = Polynomial.C ((-1 : K) ^ n) * monicChebyshevV K n := by
  rw [monicChebyshevW_def, monicChebyshevV_def, mul_comp, C_comp, W_comp_neg_X]
  ring

end MonicChebyshev

/-! ### Section 3: Real Trigonometric Representations and Half-Angle Weights -/

section RealTrigonometric

/-- Trigonometric identity for Chebyshev polynomials of the third kind on `ℝ`:
`cos(θ / 2) * V_n(cos θ) = cos((n + 1/2) * θ)`. -/
theorem V_real_cos (θ : ℝ) (n : ℕ) :
    Real.cos (θ / 2) * (V ℝ n).eval (Real.cos θ) = Real.cos (((n : ℝ) + 1 / 2) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [div_eq_mul_inv, mul_comm]
  | one =>
    rw [V_one, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
    have hsum := Real.cos_add_cos (((1 : ℝ) + 1 / 2) * θ) (θ / 2)
    have h1 : (((1 : ℝ) + 1 / 2) * θ + θ / 2) / 2 = θ := by ring
    have h2 : (((1 : ℝ) + 1 / 2) * θ - θ / 2) / 2 = θ / 2 := by ring
    rw [h1, h2] at hsum
    linarith
  | more k ih0 ih1 =>
    rw [V_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    have hsum := Real.cos_add_cos ((((k + 2 : ℕ) : ℝ) + 1 / 2) * θ) (((k : ℝ) + 1 / 2) * θ)
    have h1 : ((((k + 2 : ℕ) : ℝ) + 1 / 2) * θ + ((k : ℝ) + 1 / 2) * θ) / 2 =
        (((k + 1 : ℕ) : ℝ) + 1 / 2) * θ := by push_cast; ring
    have h2 : ((((k + 2 : ℕ) : ℝ) + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * θ) / 2 = θ := by
      push_cast; ring
    rw [h1, h2] at hsum
    calc Real.cos (θ / 2) *
          (2 * Real.cos θ * (V ℝ (k + 1)).eval (Real.cos θ) - (V ℝ k).eval (Real.cos θ))
        = 2 * Real.cos θ * (Real.cos (θ / 2) * (V ℝ (k + 1)).eval (Real.cos θ)) -
            Real.cos (θ / 2) * (V ℝ k).eval (Real.cos θ) := by ring
      _ = 2 * Real.cos θ * Real.cos ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) -
            Real.cos (((k : ℝ) + 1 / 2) * θ) := by rw [ih1, ih0]
      _ = Real.cos ((((k + 2 : ℕ) : ℝ) + 1 / 2) * θ) := by linarith

/-- Trigonometric identity for Chebyshev polynomials of the fourth kind on `ℝ`:
`sin(θ / 2) * W_n(cos θ) = sin((n + 1/2) * θ)`. -/
theorem W_real_cos (θ : ℝ) (n : ℕ) :
    Real.sin (θ / 2) * (W ℝ n).eval (Real.cos θ) = Real.sin (((n : ℝ) + 1 / 2) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [div_eq_mul_inv, mul_comm]
  | one =>
    rw [W_one, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    have hdiff := Real.sin_sub_sin (((1 : ℝ) + 1 / 2) * θ) (θ / 2)
    have h1 : (((1 : ℝ) + 1 / 2) * θ - θ / 2) / 2 = θ / 2 := by ring
    have h2 : (((1 : ℝ) + 1 / 2) * θ + θ / 2) / 2 = θ := by ring
    rw [h1, h2] at hdiff
    linarith
  | more k ih0 ih1 =>
    rw [W_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    have hsum := Real.sin_add_sin ((((k + 2 : ℕ) : ℝ) + 1 / 2) * θ) (((k : ℝ) + 1 / 2) * θ)
    have h1 : ((((k + 2 : ℕ) : ℝ) + 1 / 2) * θ + ((k : ℝ) + 1 / 2) * θ) / 2 =
        (((k + 1 : ℕ) : ℝ) + 1 / 2) * θ := by push_cast; ring
    have h2 : ((((k + 2 : ℕ) : ℝ) + 1 / 2) * θ - ((k : ℝ) + 1 / 2) * θ) / 2 = θ := by
      push_cast; ring
    rw [h1, h2] at hsum
    calc Real.sin (θ / 2) *
          (2 * Real.cos θ * (W ℝ (k + 1)).eval (Real.cos θ) - (W ℝ k).eval (Real.cos θ))
        = 2 * Real.cos θ * (Real.sin (θ / 2) * (W ℝ (k + 1)).eval (Real.cos θ)) -
            Real.sin (θ / 2) * (W ℝ k).eval (Real.cos θ) := by ring
      _ = 2 * Real.cos θ * Real.sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) -
            Real.sin (((k : ℝ) + 1 / 2) * θ) := by rw [ih1, ih0]
      _ = Real.sin ((((k + 2 : ℕ) : ℝ) + 1 / 2) * θ) := by linarith

/-- Integer-indexed quotient trigonometric formula for `U_n`:
`U_n(cos θ) = sin((n + 1) * θ) / sin θ` whenever `sin θ ≠ 0`. -/
theorem U_real_cos_eq_div_int {θ : ℝ} (hsin : Real.sin θ ≠ 0) (n : ℤ) :
    (U ℝ n).eval (Real.cos θ) = Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ :=
  eq_div_of_mul_eq hsin (U_real_cos θ n)

/-- Quotient trigonometric formula for `V_n`:
`V_n(cos θ) = cos((n + 1/2) * θ) / cos(θ / 2)` whenever `cos(θ / 2) ≠ 0`. -/
theorem V_real_cos_eq_div {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) (n : ℕ) :
    (V ℝ n).eval (Real.cos θ) = Real.cos (((n : ℝ) + 1 / 2) * θ) / Real.cos (θ / 2) :=
  eq_div_of_mul_eq hcos (by rw [mul_comm, V_real_cos])

/-- Quotient trigonometric formula for `W_n`:
`W_n(cos θ) = sin((n + 1/2) * θ) / sin(θ / 2)` whenever `sin(θ / 2) ≠ 0`. -/
theorem W_real_cos_eq_div {θ : ℝ} (hsin : Real.sin (θ / 2) ≠ 0) (n : ℕ) :
    (W ℝ n).eval (Real.cos θ) = Real.sin (((n : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2) :=
  eq_div_of_mul_eq hsin (by rw [mul_comm, W_real_cos])

/-- Endpoint sharpness witness for `U_real_cos_eq_div_int`: at `θ = 0` (`cos 0 = 1`),
the literal quotient vanishes (`0 / 0 = 0`) whereas `U_n(1) = n + 1 ≠ 0` for all `n : ℕ`. -/
theorem U_eval_one_ne_sin_div (n : ℕ) :
    (U ℝ (n : ℤ)).eval 1 ≠ Real.sin (((n : ℝ) + 1) * 0) / Real.sin 0 := by
  rw [U_eval_one, mul_zero, Real.sin_zero, div_zero]
  push_cast
  positivity

/-- Endpoint sharpness witness for `V_real_cos_eq_div`: at `θ = π` (`cos θ = -1`),
the literal quotient vanishes (`0 / 0 = 0`) whereas `V_n(-1) = (-1)^n * (2n + 1) ≠ 0`. -/
theorem V_eval_neg_one_ne_cos_div (n : ℕ) :
    (V ℝ n).eval (-1) ≠ Real.cos (((n : ℝ) + 1 / 2) * Real.pi) / Real.cos (Real.pi / 2) := by
  rw [V_eval_neg_one, Real.cos_pi_div_two, div_zero]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (by positivity)

/-- Endpoint sharpness witness for `W_real_cos_eq_div`: at `θ = 0` (`cos θ = 1`),
the literal quotient vanishes (`0 / 0 = 0`) whereas `W_n(1) = 2n + 1 ≠ 0`. -/
theorem W_eval_one_ne_sin_div (n : ℕ) :
    (W ℝ n).eval 1 ≠ Real.sin (((n : ℝ) + 1 / 2) * 0) / Real.sin (0 / 2) := by
  rw [W_eval_one, zero_div, Real.sin_zero, div_zero]
  positivity

/-- Half-angle weight identity on `[0, π]`: `√(1 + cos θ) = √2 * cos(θ / 2)`. -/
theorem sqrt_one_add_cos_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Real.sqrt (1 + Real.cos θ) = Real.sqrt 2 * Real.cos (θ / 2) := by
  have hcos : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have htrig : 1 + Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  rw [htrig, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hcos]

/-- Half-angle weight identity on `[0, π]`: `√(1 - cos θ) = √2 * sin(θ / 2)`. -/
theorem sqrt_one_sub_cos_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Real.sqrt (1 - Real.cos θ) = Real.sqrt 2 * Real.sin (θ / 2) := by
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
  have htrig : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  rw [htrig, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hsin]

/-- Semicircle weight identity on `[0, π]`: `√(1 - (cos θ) ^ 2) = sin θ`. -/
theorem sqrt_one_sub_cos_sq_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
  have hsq : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsq, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc ⟨hθ0, hθπ⟩)]

end RealTrigonometric

/-! ### Section 4: Jacobi Polynomial Bridges and Differential Equations -/

section JacobiBridges

variable (K : Type*) [Field K] [CharZero K]

private lemma choose_neg_half_add_succ (n : ℕ) :
    ((n : K) + 1) * Ring.choose (-(1 / 2 : K) + ((n + 1 : ℕ) : K)) (n + 1) =
      ((n : K) + 1 / 2) * Ring.choose (-(1 / 2 : K) + (n : K)) n := by
  have h := Ring.choose_smul_choose (-(1 / 2 : K) + ((n + 1 : ℕ) : K)) (show 1 ≤ n + 1 by omega)
  simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel,
    Nat.cast_one] at h
  have h1 : -(1 / 2 : K) + ((n + 1 : ℕ) : K) = (n : K) + 1 / 2 := by push_cast; ring
  have h2 : -(1 / 2 : K) + ((n + 1 : ℕ) : K) - 1 = -(1 / 2 : K) + (n : K) := by push_cast; ring
  rw [h2] at h
  rw [h1] at h ⊢
  push_cast at h ⊢
  linear_combination h

private lemma choose_neg_half_add_ne_zero (n : ℕ) :
    Ring.choose (-(1 / 2 : K) + (n : K)) n ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    intro h0
    have hstep := choose_neg_half_add_succ K m
    rw [h0, mul_zero] at hstep
    have hhalf : (m : K) + 1 / 2 ≠ 0 := by
      intro hz
      have h2 : ((2 * m + 1 : ℕ) : K) = 0 := by
        have : ((2 * m + 1 : ℕ) : K) = 2 * ((m : K) + 1 / 2) := by push_cast; ring
        rw [this, hz, mul_zero]
      exact Nat.cast_ne_zero.mpr (by omega) h2
    exact mul_ne_zero hhalf ih hstep.symm

/-- Cleared Jacobi normalization bridge for Chebyshev polynomials of the third kind over any
characteristic-zero field `K`:
`C(n - 1/2, n) * V_n(X) = P_n^{(-1/2, 1/2)}(X)`. -/
theorem C_choose_mul_V_eq_jacobiPoly (n : ℕ) :
    Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n) * V K n =
      jacobiPoly K (-(1 / 2)) (1 / 2) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [V_one, jacobiPoly_one]
    have hc : Ring.choose (-(1 / 2 : K) + ((1 : ℕ) : K)) 1 = 1 / 2 := by
      rw [Ring.choose_one_right]; push_cast; ring
    rw [hc, show (-(1 / 2 : K) + 1 / 2 + 2) / 2 = 1 by ring,
      show (-(1 / 2 : K) - 1 / 2) / 2 = -(1 / 2 : K) by ring, map_one, one_mul, map_neg]
    have h2 : (Polynomial.C (1 / 2 : K) * 2 : K[X]) = 1 := by
      rw [← Polynomial.C_ofNat, ← map_mul]; norm_num
    linear_combination X * h2
  | more k ih0 ih1 =>
    have hrec := jacobiPoly_three_term_cleared K (-(1 / 2)) (1 / 2) k
    have hc1 := choose_neg_half_add_succ K k
    have hc2 := choose_neg_half_add_succ K (k + 1)
    have hden_ne : (2 * ((k : K) + 2) * ((k : K) + -(1 / 2 : K) + 1 / 2 + 2) *
        (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2)) ≠ 0 := by
      have heq : 2 * ((k : K) + 2) * ((k : K) + -(1 / 2 : K) + 1 / 2 + 2) *
          (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2) =
          (((2 * (k + 2) * (k + 2) * (2 * k + 2) : ℕ)) : K) := by push_cast; ring
      rw [heq]
      exact Nat.cast_ne_zero.mpr (by positivity)
    apply mul_left_cancel₀ (show Polynomial.C (2 * ((k : K) + 2) *
        ((k : K) + -(1 / 2 : K) + 1 / 2 + 2) *
        (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2)) ≠ 0 by rwa [Ne, Polynomial.C_eq_zero])
    rw [hrec, ← ih1, ← ih0, V_add_two]
    set c0 := Ring.choose (-(1 / 2 : K) + (k : K)) k
    set c1 := Ring.choose (-(1 / 2 : K) + ((k + 1 : ℕ) : K)) (k + 1)
    set c2 := Ring.choose (-(1 / 2 : K) + ((k + 2 : ℕ) : K)) (k + 2)
    have hrel1 : 2 * ((k : K) + 1) * c1 = (2 * (k : K) + 1) * c0 := by
      linear_combination 2 * hc1
    have hrel2 : 2 * ((k : K) + 2) * c2 = (2 * (k : K) + 3) * c1 := by
      push_cast at hc2
      linear_combination 2 * hc2
    have hC1 : Polynomial.C (2 * ((k : K) + 2) * ((k : K) + -(1 / 2 : K) + 1 / 2 + 2) *
        (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2) * c2) =
        Polynomial.C ((2 * (k : K) + 3) * ((k : K) + 2) * (2 * (k : K) + 2) * c1) := by
      congr 1
      linear_combination ((k : K) + 2) * (2 * (k : K) + 2) * hrel2
    have hC2 : Polynomial.C (2 * ((k : K) + 1 + -(1 / 2 : K)) * ((k : K) + 1 + 1 / 2) *
        (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 4) * c0) =
        Polynomial.C ((2 * (k : K) + 3) * ((k : K) + 2) * (2 * (k : K) + 2) * c1) := by
      congr 1
      linear_combination -(2 * (k : K) + 3) * ((k : K) + 2) * hrel1
    have hC3 : Polynomial.C ((2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 3) *
        ((2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2) * (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 4))) =
        Polynomial.C (2 * ((2 * (k : K) + 3) * ((k : K) + 2) * (2 * (k : K) + 2))) := by
      congr 1; ring
    have hsq : (-(1 / 2 : K)) ^ 2 - (1 / 2 : K) ^ 2 = 0 := by ring
    rw [hsq, map_zero, add_zero]
    have hL : Polynomial.C (2 * ((k : K) + 2) * ((k : K) + -(1 / 2 : K) + 1 / 2 + 2) *
          (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2)) *
        (Polynomial.C c2 * (2 * X * V K (k + 1) - V K k)) =
        Polynomial.C (2 * ((k : K) + 2) * ((k : K) + -(1 / 2 : K) + 1 / 2 + 2) *
          (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2) * c2) *
        (2 * X * V K (k + 1) - V K k) := by
      rw [← mul_assoc, ← map_mul]
    have hR1 : Polynomial.C (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 3) *
        (Polynomial.C ((2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2) *
          (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 4)) * X) * (Polynomial.C c1 * V K (k + 1)) =
        Polynomial.C ((2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 3) *
          ((2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 2) *
            (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 4))) *
          Polynomial.C c1 * X * V K (k + 1) := by
      simp only [map_mul]
      ring
    have hR2 : Polynomial.C (2 * ((k : K) + 1 + -(1 / 2 : K)) * ((k : K) + 1 + 1 / 2) *
          (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 4)) *
        (Polynomial.C c0 * V K k) =
        Polynomial.C (2 * ((k : K) + 1 + -(1 / 2 : K)) * ((k : K) + 1 + 1 / 2) *
          (2 * (k : K) + -(1 / 2 : K) + 1 / 2 + 4) * c0) * V K k := by
      rw [← mul_assoc, ← map_mul]
    rw [hL, hR1, hR2, hC1, hC2, hC3]
    simp only [map_mul, map_ofNat]
    ring

/-- Jacobi polynomial representation of `V_n` over any characteristic-zero field `K`:
`V_n(X) = C(n - 1/2, n)⁻¹ * P_n^{(-1/2, 1/2)}(X)`. -/
theorem V_eq_C_mul_jacobiPoly (n : ℕ) :
    V K n = Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n)⁻¹ *
      jacobiPoly K (-(1 / 2)) (1 / 2) n := by
  have hne := choose_neg_half_add_ne_zero K n
  rw [← C_choose_mul_V_eq_jacobiPoly K n, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne,
    map_one, one_mul]

/-- Cleared Jacobi normalization bridge for Chebyshev polynomials of the fourth kind over any
characteristic-zero field `K`:
`C(n - 1/2, n) * W_n(X) = P_n^{(1/2, -1/2)}(X)`. -/
theorem C_choose_mul_W_eq_jacobiPoly (n : ℕ) :
    Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n) * W K n =
      jacobiPoly K (1 / 2) (-(1 / 2)) n := by
  have h := congrArg (fun p : K[X] ↦ p.comp (-X)) (C_choose_mul_V_eq_jacobiPoly K n)
  rw [mul_comp, C_comp, V_comp_neg_X, jacobiPoly_comp_neg_X] at h
  have hsign : Polynomial.C ((-1 : K) ^ n) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]
    exact pow_ne_zero n (by norm_num)
  apply mul_left_cancel₀ hsign
  linear_combination h

/-- Jacobi polynomial representation of `W_n` over any characteristic-zero field `K`:
`W_n(X) = C(n - 1/2, n)⁻¹ * P_n^{(1/2, -1/2)}(X)`. -/
theorem W_eq_C_mul_jacobiPoly (n : ℕ) :
    W K n = Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n)⁻¹ *
      jacobiPoly K (1 / 2) (-(1 / 2)) n := by
  have hne := choose_neg_half_add_ne_zero K n
  rw [← C_choose_mul_W_eq_jacobiPoly K n, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne,
    map_one, one_mul]

/-- Endpoint-normalized Jacobi representation of `W_n` matching `U_eq_C_mul_jacobiPoly`:
`W_n(X) = (2n + 1) * C(n + 1/2, n)⁻¹ * P_n^{(1/2, -1/2)}(X)`. -/
theorem W_eq_C_choose_add_half_mul_jacobiPoly (n : ℕ) :
    W K n = Polynomial.C ((2 * (n : K) + 1) * (Ring.choose ((n : K) + 1 / 2) n)⁻¹) *
      jacobiPoly K (1 / 2) (-(1 / 2)) n := by
  have hev := congrArg (Polynomial.eval (1 : K)) (C_choose_mul_W_eq_jacobiPoly K n)
  simp only [eval_mul, eval_C, W_eval_one, eval_one_jacobiPoly] at hev
  rw [add_comm (1 / 2 : K) (n : K)] at hev
  have hodd_ne : 2 * (n : K) + 1 ≠ 0 := by
    have hpos : ((2 * n + 1 : ℕ) : K) = 2 * (n : K) + 1 := by push_cast; ring
    rw [← hpos]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hscalar : (Ring.choose (-(1 / 2 : K) + (n : K)) n)⁻¹ =
      (2 * (n : K) + 1) * (Ring.choose ((n : K) + 1 / 2) n)⁻¹ := by
    rw [← hev, mul_inv, ← mul_assoc, mul_comm (2 * (n : K) + 1), mul_assoc,
      mul_inv_cancel₀ hodd_ne, mul_one]
  rw [W_eq_C_mul_jacobiPoly, hscalar]

/-- Second-order Jacobi differential equation for Chebyshev polynomials of the third kind:
`(1 - X ^ 2) * V_n'' + (1 - 2 * X) * V_n' + n * (n + 1) * V_n = 0`. -/
theorem V_ode (n : ℕ) :
    (1 - X ^ 2) * (V K n).derivative.derivative + (1 - 2 * X) * (V K n).derivative +
      Polynomial.C ((n : K) * ((n : K) + 1)) * V K n = 0 := by
  have hode := jacobiPoly_ode K (-(1 / 2)) (1 / 2) n
  rw [← C_choose_mul_V_eq_jacobiPoly K n] at hode
  simp only [derivative_C_mul] at hode
  have hc1 : (1 / 2 : K) - -(1 / 2 : K) = 1 := by ring
  have hc2 : -(1 / 2 : K) + 1 / 2 + 2 = 2 := by ring
  have hc3 : (n : K) * ((n : K) + -(1 / 2 : K) + 1 / 2 + 1) = (n : K) * ((n : K) + 1) := by ring
  rw [hc1, hc2, hc3, map_one, map_ofNat] at hode
  have hfac : Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n) *
      ((1 - X ^ 2) * (V K n).derivative.derivative + (1 - 2 * X) * (V K n).derivative +
        Polynomial.C ((n : K) * ((n : K) + 1)) * V K n) = 0 := by
    linear_combination hode
  exact (mul_eq_zero.mp hfac).resolve_left
    (Polynomial.C_ne_zero.mpr (choose_neg_half_add_ne_zero K n))

/-- Second-order Jacobi differential equation for Chebyshev polynomials of the fourth kind:
`(1 - X ^ 2) * W_n'' + (-1 - 2 * X) * W_n' + n * (n + 1) * W_n = 0`. -/
theorem W_ode (n : ℕ) :
    (1 - X ^ 2) * (W K n).derivative.derivative + (-1 - 2 * X) * (W K n).derivative +
      Polynomial.C ((n : K) * ((n : K) + 1)) * W K n = 0 := by
  have hode := jacobiPoly_ode K (1 / 2) (-(1 / 2)) n
  rw [← C_choose_mul_W_eq_jacobiPoly K n] at hode
  simp only [derivative_C_mul] at hode
  have hc1 : -(1 / 2 : K) - 1 / 2 = -1 := by ring
  have hc2 : (1 / 2 : K) + -(1 / 2 : K) + 2 = 2 := by ring
  have hc3 : (n : K) * ((n : K) + 1 / 2 + -(1 / 2 : K) + 1) = (n : K) * ((n : K) + 1) := by ring
  rw [hc1, hc2, hc3, map_neg, map_one, map_ofNat] at hode
  have hfac : Polynomial.C (Ring.choose (-(1 / 2 : K) + (n : K)) n) *
      ((1 - X ^ 2) * (W K n).derivative.derivative + (-1 - 2 * X) * (W K n).derivative +
        Polynomial.C ((n : K) * ((n : K) + 1)) * W K n) = 0 := by
    linear_combination hode
  exact (mul_eq_zero.mp hfac).resolve_left
    (Polynomial.C_ne_zero.mpr (choose_neg_half_add_ne_zero K n))

end JacobiBridges

/-! ### Section 5: Weighted `[-1, 1]` Uniform Bounds and Alternating Extrema -/

section WeightedExtremality

/-- Trigonometric evaluation of `monicChebyshevT ℝ n` at `cos θ`. -/
theorem eval_monicChebyshevT_cos (n : ℕ) (θ : ℝ) :
    (monicChebyshevT ℝ n).eval (Real.cos θ) =
      ((2 : ℝ) ^ (n - 1))⁻¹ * Real.cos ((n : ℝ) * θ) := by
  rw [monicChebyshevT_def, eval_mul, eval_C, T_real_cos, Int.cast_natCast]

/-- Weighted trigonometric evaluation of `monicChebyshevU ℝ n` on `[0, π]`. -/
theorem sqrt_one_sub_sq_mul_eval_monicChebyshevU_cos (n : ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Real.sqrt (1 - (Real.cos θ) ^ 2) * (monicChebyshevU ℝ n).eval (Real.cos θ) =
      ((2 : ℝ) ^ n)⁻¹ * Real.sin (((n : ℝ) + 1) * θ) := by
  rw [sqrt_one_sub_cos_sq_eq hθ0 hθπ, monicChebyshevU_def, eval_mul, eval_C]
  have hU := U_real_cos θ (n : ℤ)
  push_cast at hU
  calc Real.sin θ * (((2 : ℝ) ^ n)⁻¹ * (U ℝ (n : ℤ)).eval (Real.cos θ))
      = ((2 : ℝ) ^ n)⁻¹ * ((U ℝ (n : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
    _ = ((2 : ℝ) ^ n)⁻¹ * Real.sin (((n : ℝ) + 1) * θ) := by rw [hU]

/-- Weighted trigonometric evaluation of `monicChebyshevV ℝ n` on `[0, π]`. -/
theorem sqrt_one_add_mul_eval_monicChebyshevV_cos (n : ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Real.sqrt (1 + Real.cos θ) * (monicChebyshevV ℝ n).eval (Real.cos θ) =
      Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ * Real.cos (((n : ℝ) + 1 / 2) * θ) := by
  rw [sqrt_one_add_cos_eq hθ0 hθπ, monicChebyshevV_def, eval_mul, eval_C]
  calc Real.sqrt 2 * Real.cos (θ / 2) * (((2 : ℝ) ^ n)⁻¹ * (V ℝ n).eval (Real.cos θ))
      = Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ * (Real.cos (θ / 2) * (V ℝ n).eval (Real.cos θ)) := by ring
    _ = Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ * Real.cos (((n : ℝ) + 1 / 2) * θ) := by rw [V_real_cos]

/-- Weighted trigonometric evaluation of `monicChebyshevW ℝ n` on `[0, π]`. -/
theorem sqrt_one_sub_mul_eval_monicChebyshevW_cos (n : ℕ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    Real.sqrt (1 - Real.cos θ) * (monicChebyshevW ℝ n).eval (Real.cos θ) =
      Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ * Real.sin (((n : ℝ) + 1 / 2) * θ) := by
  rw [sqrt_one_sub_cos_eq hθ0 hθπ, monicChebyshevW_def, eval_mul, eval_C]
  calc Real.sqrt 2 * Real.sin (θ / 2) * (((2 : ℝ) ^ n)⁻¹ * (W ℝ n).eval (Real.cos θ))
      = Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ * (Real.sin (θ / 2) * (W ℝ n).eval (Real.cos θ)) := by ring
    _ = Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ * Real.sin (((n : ℝ) + 1 / 2) * θ) := by rw [W_real_cos]

/-- Real-power bridge for `n ≥ 1`: `(2 ^ (n - 1))⁻¹ = 2 ^ (1 - n)`. -/
theorem inv_two_pow_pred_eq_rpow {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ (n - 1))⁻¹ = (2 : ℝ) ^ (1 - (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_sub hn]
  push_cast
  congr 1
  ring

/-- Real-power bridge for `(1/2, 1/2)`: `(2 ^ n)⁻¹ = 2 ^ (1 - n - 1/2 - 1/2)`. -/
theorem inv_two_pow_eq_rpow (n : ℕ) :
    ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (1 - (n : ℝ) - 1 / 2 - 1 / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Real-power bridge for `(0, 1/2)` and `(1/2, 0)`: `√2 * (2 ^ n)⁻¹ = 2 ^ (1 - n - 1/2)`. -/
theorem sqrt_two_mul_inv_two_pow_eq_rpow (n : ℕ) :
    Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (1 - (n : ℝ) - 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Uniform bound on `[-1, 1]` for `monicChebyshevT ℝ n` (valid for all `n : ℕ`):
`|monicChebyshevT ℝ n (x)| ≤ (2 ^ (n - 1))⁻¹`. -/
theorem abs_eval_monicChebyshevT_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(monicChebyshevT ℝ n).eval x| ≤ ((2 : ℝ) ^ (n - 1))⁻¹ := by
  rw [← Real.cos_arccos hx.1 hx.2, eval_monicChebyshevT_cos, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (n - 1))⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Real-power uniform bound on `[-1, 1]` for `monicChebyshevT ℝ n` (`n ≥ 1`):
`|monicChebyshevT ℝ n (x)| ≤ 2 ^ (1 - n)`. -/
theorem abs_eval_monicChebyshevT_le_rpow {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(monicChebyshevT ℝ n).eval x| ≤ (2 : ℝ) ^ (1 - (n : ℝ)) := by
  rw [← inv_two_pow_pred_eq_rpow hn]
  exact abs_eval_monicChebyshevT_le n hx

/-- Uniform weighted bound on `[-1, 1]` for `monicChebyshevU ℝ n` (all `n : ℕ`):
`|√(1 - x^2) * monicChebyshevU ℝ n (x)| ≤ (2 ^ n)⁻¹`. -/
theorem abs_sqrt_one_sub_sq_mul_eval_monicChebyshevU_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.sqrt (1 - x ^ 2) * (monicChebyshevU ℝ n).eval x| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  rw [← Real.cos_arccos hx.1 hx.2,
    sqrt_one_sub_sq_mul_eval_monicChebyshevU_cos n (Real.arccos_nonneg x) (Real.arccos_le_pi x),
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Uniform weighted bound on `[-1, 1]` for `monicChebyshevV ℝ n` (all `n : ℕ`):
`|√(1 + x) * monicChebyshevV ℝ n (x)| ≤ √2 * (2 ^ n)⁻¹`. -/
theorem abs_sqrt_one_add_mul_eval_monicChebyshevV_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.sqrt (1 + x) * (monicChebyshevV ℝ n).eval x| ≤ Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ := by
  rw [← Real.cos_arccos hx.1 hx.2,
    sqrt_one_add_mul_eval_monicChebyshevV_cos n (Real.arccos_nonneg x) (Real.arccos_le_pi x),
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Uniform weighted bound on `[-1, 1]` for `monicChebyshevW ℝ n` (all `n : ℕ`):
`|√(1 - x) * monicChebyshevW ℝ n (x)| ≤ √2 * (2 ^ n)⁻¹`. -/
theorem abs_sqrt_one_sub_mul_eval_monicChebyshevW_le (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.sqrt (1 - x) * (monicChebyshevW ℝ n).eval x| ≤ Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ := by
  rw [← Real.cos_arccos hx.1 hx.2,
    sqrt_one_sub_mul_eval_monicChebyshevW_cos n (Real.arccos_nonneg x) (Real.arccos_le_pi x),
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma affine_angle_mem_Icc_and_strictMono_cos {n : ℕ} {a b d : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d) (hbd : a * (n : ℝ) + b ≤ d) :
    let θ : Fin (n + 1) → ℝ := fun j ↦ (a * ((n - (j : ℕ) : ℕ) : ℝ) + b) * Real.pi / d
    (∀ j, θ j ∈ Set.Icc (0 : ℝ) Real.pi) ∧ StrictMono (fun j ↦ Real.cos (θ j)) := by
  intro θ
  have hmem : ∀ j : Fin (n + 1), θ j ∈ Set.Icc (0 : ℝ) Real.pi := fun j ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hd]
    have hle : ((n - (j : ℕ) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n j
    have hnum : a * ((n - (j : ℕ) : ℕ) : ℝ) + b ≤ d := by nlinarith
    nlinarith [Real.pi_pos]
  have hanti : StrictAnti θ := fun i j hij ↦ by
    dsimp only [θ]
    have hlt : n - (j : ℕ) < n - (i : ℕ) := by omega
    have hltR : ((n - (j : ℕ) : ℕ) : ℝ) < ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hlt
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by nlinarith) Real.pi_pos) hd
  exact ⟨hmem, fun _ _ hij ↦ Real.strictAntiOn_cos (hmem _) (hmem _) (hanti hij)⟩

/-- Exact `(n + 1)`-point alternating extrema of `monicChebyshevT ℝ n` on `[-1, 1]` for `n ≥ 1`,
attaining `(-1) ^ (n - j) * (2 ^ (n - 1))⁻¹` at `x_j = cos((n - j) * π / n)`. -/
theorem exists_equioscillation_monicChebyshevT {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ j, (monicChebyshevT ℝ n).eval (x j) =
        (-1 : ℝ) ^ (n - (j : ℕ)) * ((2 : ℝ) ^ (n - 1))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hmono⟩ := affine_angle_mem_Icc_and_strictMono_cos (n := n) (a := 1) (b := 0)
    (d := (n : ℝ)) zero_lt_one le_rfl hn_pos (by linarith)
  refine ⟨fun j ↦ Real.cos ((1 * ((n - (j : ℕ) : ℕ) : ℝ) + 0) * Real.pi / (n : ℝ)),
    hmono, fun j ↦ Real.cos_mem_Icc _, fun j ↦ ?_⟩
  rw [eval_monicChebyshevT_cos]
  have harg : (n : ℝ) * ((1 * ((n - (j : ℕ) : ℕ) : ℝ) + 0) * Real.pi / (n : ℝ)) =
      ((n - (j : ℕ) : ℕ) : ℝ) * Real.pi := by
    field_simp [hn_pos.ne']
    ring
  rw [harg, Real.cos_nat_mul_pi, mul_comm]

/-- Exact `(n + 1)`-point alternating extrema of `√(1 - x^2) * monicChebyshevU ℝ n (x)` on `[-1, 1]`
for all `n : ℕ`, attaining `(-1) ^ (n - j) * (2 ^ n)⁻¹` at
`x_j = cos((2(n - j) + 1) * π / (2(n + 1)))`. -/
theorem exists_equioscillation_monicChebyshevU (n : ℕ) :
    ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ j, Real.sqrt (1 - (x j) ^ 2) * (monicChebyshevU ℝ n).eval (x j) =
        (-1 : ℝ) ^ (n - (j : ℕ)) * ((2 : ℝ) ^ n)⁻¹ := by
  obtain ⟨hmem, hmono⟩ := affine_angle_mem_Icc_and_strictMono_cos (n := n) (a := 2) (b := 1)
    (d := 2 * ((n : ℝ) + 1)) (by norm_num) (by norm_num) (by positivity) (by linarith)
  refine ⟨fun j ↦ Real.cos ((2 * ((n - (j : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))),
    hmono, fun j ↦ Real.cos_mem_Icc _, fun j ↦ ?_⟩
  rw [sqrt_one_sub_sq_mul_eval_monicChebyshevU_cos n (hmem j).1 (hmem j).2]
  have harg : ((n : ℝ) + 1) * ((2 * ((n - (j : ℕ) : ℕ) : ℝ) + 1) * Real.pi /
      (2 * ((n : ℝ) + 1))) = ((n - (j : ℕ) : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, mul_comm]

/-- Exact `(n + 1)`-point alternating extrema of `√(1 + x) * monicChebyshevV ℝ n (x)` on `[-1, 1]`
for all `n : ℕ`, attaining `(-1) ^ (n - j) * (√2 * (2 ^ n)⁻¹)` at
`x_j = cos(2(n - j) * π / (2n + 1))`. -/
theorem exists_equioscillation_monicChebyshevV (n : ℕ) :
    ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ j, Real.sqrt (1 + x j) * (monicChebyshevV ℝ n).eval (x j) =
        (-1 : ℝ) ^ (n - (j : ℕ)) * (Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹) := by
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  obtain ⟨hmem, hmono⟩ := affine_angle_mem_Icc_and_strictMono_cos (n := n) (a := 2) (b := 0)
    (d := 2 * (n : ℝ) + 1) (by norm_num) le_rfl hden (by linarith)
  refine ⟨fun j ↦ Real.cos ((2 * ((n - (j : ℕ) : ℕ) : ℝ) + 0) * Real.pi / (2 * (n : ℝ) + 1)),
    hmono, fun j ↦ Real.cos_mem_Icc _, fun j ↦ ?_⟩
  rw [sqrt_one_add_mul_eval_monicChebyshevV_cos n (hmem j).1 (hmem j).2]
  have harg : ((n : ℝ) + 1 / 2) * ((2 * ((n - (j : ℕ) : ℕ) : ℝ) + 0) * Real.pi /
      (2 * (n : ℝ) + 1)) = ((n - (j : ℕ) : ℕ) : ℝ) * Real.pi := by
    field_simp [hden.ne']
    ring
  rw [harg, Real.cos_nat_mul_pi, mul_comm]

/-- Exact `(n + 1)`-point alternating extrema of `√(1 - x) * monicChebyshevW ℝ n (x)` on `[-1, 1]`
for all `n : ℕ`, attaining `(-1) ^ (n - j) * (√2 * (2 ^ n)⁻¹)` at
`x_j = cos((2(n - j) + 1) * π / (2n + 1))`. -/
theorem exists_equioscillation_monicChebyshevW (n : ℕ) :
    ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ j, Real.sqrt (1 - x j) * (monicChebyshevW ℝ n).eval (x j) =
        (-1 : ℝ) ^ (n - (j : ℕ)) * (Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹) := by
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  obtain ⟨hmem, hmono⟩ := affine_angle_mem_Icc_and_strictMono_cos (n := n) (a := 2) (b := 1)
    (d := 2 * (n : ℝ) + 1) (by norm_num) (by norm_num) hden (by linarith)
  refine ⟨fun j ↦ Real.cos ((2 * ((n - (j : ℕ) : ℕ) : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 1)),
    hmono, fun j ↦ Real.cos_mem_Icc _, fun j ↦ ?_⟩
  rw [sqrt_one_sub_mul_eval_monicChebyshevW_cos n (hmem j).1 (hmem j).2]
  have harg : ((n : ℝ) + 1 / 2) * ((2 * ((n - (j : ℕ) : ℕ) : ℝ) + 1) * Real.pi /
      (2 * (n : ℝ) + 1)) = ((n - (j : ℕ) : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
    field_simp [hden.ne']
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, mul_comm]

end WeightedExtremality

/-! ### Section 6: Low-Degree Integer and Boundary Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete degree-`0` witness for `V` over `ℤ`: `V ℤ 0 = 1`. -/
theorem V_int_zero : V ℤ 0 = 1 := V_zero ℤ

/-- Concrete degree-`1` witness for `V` over `ℤ`: `V ℤ 1 = 2 * X - 1`. -/
theorem V_int_one : V ℤ 1 = 2 * X - 1 := V_one ℤ

/-- Concrete degree-`2` witness for `V` over `ℤ`: `V ℤ 2 = 4 * X ^ 2 - 2 * X - 1`. -/
theorem V_int_two : V ℤ 2 = 4 * X ^ 2 - 2 * X - 1 := V_two ℤ

/-- Concrete degree-`0` witness for `W` over `ℤ`: `W ℤ 0 = 1`. -/
theorem W_int_zero : W ℤ 0 = 1 := W_zero ℤ

/-- Concrete degree-`1` witness for `W` over `ℤ`: `W ℤ 1 = 2 * X + 1`. -/
theorem W_int_one : W ℤ 1 = 2 * X + 1 := W_one ℤ

/-- Concrete degree-`2` witness for `W` over `ℤ`: `W ℤ 2 = 4 * X ^ 2 + 2 * X - 1`. -/
theorem W_int_two : W ℤ 2 = 4 * X ^ 2 + 2 * X - 1 := W_two ℤ

/-- Concrete degree-`0` Turán witness for `V` over `ℤ`: both sides vanish identically because
`U ℤ (-1) = 0`, demonstrating exact validity at `n = 0`. -/
theorem V_int_zero_sq_sub_one :
    V ℤ 0 ^ 2 - 1 = 2 * (X - 1) * U ℤ (-1) * U ℤ 0 ∧
      U ℤ (-1) = (0 : ℤ[X]) ∧ V ℤ 0 ^ 2 - 1 = (0 : ℤ[X]) := by
  refine ⟨by simp, U_neg_one ℤ, by simp⟩

/-- Concrete degree-`0` Turán witness for `W` over `ℤ`: both sides vanish identically because
`U ℤ (-1) = 0`, demonstrating exact validity at `n = 0`. -/
theorem W_int_zero_sq_sub_one :
    W ℤ 0 ^ 2 - 1 = 2 * (X + 1) * U ℤ (-1) * U ℤ 0 ∧
      U ℤ (-1) = (0 : ℤ[X]) ∧ W ℤ 0 ^ 2 - 1 = (0 : ℤ[X]) := by
  refine ⟨by simp, U_neg_one ℤ, by simp⟩

/-- Concrete degree-`1` Turán witness for `V` over `ℤ`:
`V ℤ 1 ^ 2 - 1 = 2 * (X - 1) * U ℤ 0 * U ℤ 1 = 4 * X ^ 2 - 4 * X ≠ 0`. -/
theorem V_int_one_sq_sub_one :
    V ℤ 1 ^ 2 - 1 = 2 * (X - 1) * U ℤ 0 * U ℤ 1 ∧
      V ℤ 1 ^ 2 - 1 = 4 * X ^ 2 - 4 * X ∧ V ℤ 1 ^ 2 - 1 ≠ (0 : ℤ[X]) := by
  have h1 : V ℤ 1 ^ 2 - 1 = 2 * (X - 1) * U ℤ 0 * U ℤ 1 := by
    simpa using V_sq_sub_one ℤ 1
  have h2 : V ℤ 1 ^ 2 - 1 = 4 * X ^ 2 - 4 * X := by
    rw [V_one]; ring
  refine ⟨h1, h2, fun h0 ↦ ?_⟩
  have hev := congrArg (Polynomial.eval (2 : ℤ)) (h2.symm.trans h0)
  simp at hev

/-- Concrete degree-`1` Turán witness for `W` over `ℤ`:
`W ℤ 1 ^ 2 - 1 = 2 * (X + 1) * U ℤ 0 * U ℤ 1 = 4 * X ^ 2 + 4 * X ≠ 0`. -/
theorem W_int_one_sq_sub_one :
    W ℤ 1 ^ 2 - 1 = 2 * (X + 1) * U ℤ 0 * U ℤ 1 ∧
      W ℤ 1 ^ 2 - 1 = 4 * X ^ 2 + 4 * X ∧ W ℤ 1 ^ 2 - 1 ≠ (0 : ℤ[X]) := by
  have h1 : W ℤ 1 ^ 2 - 1 = 2 * (X + 1) * U ℤ 0 * U ℤ 1 := by
    simpa using W_sq_sub_one ℤ 1
  have h2 : W ℤ 1 ^ 2 - 1 = 4 * X ^ 2 + 4 * X := by
    rw [W_one]; ring
  refine ⟨h1, h2, fun h0 ↦ ?_⟩
  have hev := congrArg (Polynomial.eval (2 : ℤ)) (h2.symm.trans h0)
  simp at hev

/-- Boundary sharpness witness at `n = 0` for the first-kind bound: `monicChebyshevT ℝ 0 = 1`
has constant modulus `1 ≠ 2 = 2 ^ (1 - 0)` on `ℝ`, showing that `2 ^ (1 - n)` is sharp only
for `n ≥ 1`. -/
theorem abs_eval_monicChebyshevT_zero_ne_two (x : ℝ) :
    |(monicChebyshevT ℝ 0).eval x| = 1 ∧ (1 : ℝ) ≠ (2 : ℝ) ^ (1 - ((0 : ℕ) : ℝ)) := by
  refine ⟨by simp, ?_⟩
  norm_num

end ConcreteWitnesses

end Polynomial.Chebyshev
