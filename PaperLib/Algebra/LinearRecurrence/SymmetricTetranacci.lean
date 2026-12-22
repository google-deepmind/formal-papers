module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric Tetranacci Recurrences, Vieta--Fibonacci Polynomials, and Closed Forms

This file develops the algebraic and complex-analytic closed-form theory of two-sided symmetric
fourth-order linear recurrences
`ξ (n + 4) = η * ξ (n + 3) - ζ * ξ (n + 2) + η * ξ (n + 1) - ξ n` (`n : ℤ`),
whose palindromic characteristic polynomial `X^4 - η X^3 + ζ X^2 - η X + 1` factors over a
splitting of its quadratic trace parameters as `(X^2 - s₁ X + 1)(X^2 - s₂ X + 1)` with
`η = s₁ + s₂` and `ζ = s₁ * s₂ + 2`.

## Main declarations

* `Polynomial.symmFibPoly`: shifted Vieta--Fibonacci / Chebyshev-second-kind evaluation
  `symmFibPoly R s n = (Polynomial.Chebyshev.S R (n - 1)).eval s` for `n : ℤ`, with initial
  values, two-sided recurrence, odd symmetry `symmFibPoly_neg`, parabolic specializations at
  `s = ±2`, and relation to `Polynomial.Chebyshev.U`.
* `LinearRecurrence.IsSymmTetranacciSeq`, `LinearRecurrence.isSymmTetranacciSeq_eq_of_init`,
  `LinearRecurrence.symmTetranacciSeq`: two-sided symmetric tetranacci sequences on `ℤ`,
  uniqueness from four consecutive initial values `(-2, -1, 0, 1)`, and explicit construction
  from arbitrary initial values.
* `LinearRecurrence.mul_sub_eq_symmTetranacci_closedForm`,
  `LinearRecurrence.symmTetranacci_closedForm_of_ne`: distinct-root closed form (`s₁ ≠ s₂`).
* `LinearRecurrence.mul_sq_sub_four_eq_symmTetranacci_closedForm`,
  `LinearRecurrence.symmTetranacci_closedForm_of_eq_of_sq_ne_four`: degenerate non-parabolic
  closed form (`s₁ = s₂ = s`, `s ^ 2 ≠ 4`).
* `LinearRecurrence.twelve_mul_eq_symmTetranacci_closedForm`,
  `LinearRecurrence.symmTetranacci_closedForm_of_eq_of_sq_eq_four`: doubly degenerate parabolic
  closed form (`s ^ 2 = 4`).
* `LinearRecurrence.exp_mul_sub_rec`, `LinearRecurrence.symmTetranacci_binet_isSymmTetranacciSeq`,
  `LinearRecurrence.existsUnique_symmTetranacci_binet`,
  `LinearRecurrence.exists_symmTetranacci_binet`: complex exponential / Binet representation and
  uniqueness.
* Concrete witnesses over `ℤ`, `ℚ`, and `ℂ` covering all three closed-form regimes.

## References

* José Concepción Torres-Guzmán, Alfredo Díaz-de-Anda, Jesús Arriaga, *Exact closed forms for
  the transmittance of electromagnetic waves in one-dimensional anisotropic periodic media*,
  arXiv:2403.00150 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section CommRing

variable (R : Type*) [CommRing R]

/-- Shifted Vieta--Fibonacci (rescaled Chebyshev polynomial of the second kind) evaluation at `s`,
indexed so that `symmFibPoly R s 0 = 0`, `symmFibPoly R s 1 = 1`, and
`symmFibPoly R s (n + 1) = s * symmFibPoly R s n - symmFibPoly R s (n - 1)` for all `n : ℤ`. -/
noncomputable def symmFibPoly (s : R) (n : ℤ) : R :=
  (Polynomial.Chebyshev.S R (n - 1)).eval s

/-- Definitional unfolding of `Polynomial.symmFibPoly`. -/
theorem symmFibPoly_def (s : R) (n : ℤ) :
    symmFibPoly R s n = (Polynomial.Chebyshev.S R (n - 1)).eval s := by
  rfl

@[simp]
theorem symmFibPoly_zero (s : R) : symmFibPoly R s 0 = 0 := by
  simp [symmFibPoly_def]

@[simp]
theorem symmFibPoly_one (s : R) : symmFibPoly R s 1 = 1 := by
  simp [symmFibPoly_def]

@[simp]
theorem symmFibPoly_neg_one (s : R) : symmFibPoly R s (-1) = -1 := by
  rw [symmFibPoly_def]
  have h : (-1 - 1 : ℤ) = -2 := by norm_num
  rw [h, Polynomial.Chebyshev.S_neg_two]
  simp

@[simp]
theorem symmFibPoly_two (s : R) : symmFibPoly R s 2 = s := by
  rw [symmFibPoly_def]
  have h : (2 - 1 : ℤ) = 1 := by norm_num
  rw [h, Polynomial.Chebyshev.S_one]
  simp

/-- Evaluation of `symmFibPoly` at `-2`. -/
@[simp]
theorem symmFibPoly_neg_two (s : R) : symmFibPoly R s (-2) = -s := by
  rw [symmFibPoly_def]
  have h : (-2 - 1 : ℤ) = (-1 : ℤ) - 2 := by norm_num
  rw [h, Polynomial.Chebyshev.S_neg_sub_two]
  simp

/-- Forward second-order recurrence satisfied by `symmFibPoly R s`. -/
theorem symmFibPoly_add_one (s : R) (n : ℤ) :
    symmFibPoly R s (n + 1) = s * symmFibPoly R s n - symmFibPoly R s (n - 1) := by
  simp only [symmFibPoly_def]
  have h := congrArg (fun p : R[X] ↦ p.eval s) (Polynomial.Chebyshev.S_add_one R (n - 1))
  have h1 : (n - 1 + 1 : ℤ) = n := by omega
  have h3 : n + 1 - 1 = n := by omega
  rw [h1] at h
  rw [h3]
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] using h

/-- Backward second-order recurrence satisfied by `symmFibPoly R s`. -/
theorem symmFibPoly_sub_one (s : R) (n : ℤ) :
    symmFibPoly R s (n - 1) = s * symmFibPoly R s n - symmFibPoly R s (n + 1) := by
  linear_combination (norm := ring_nf) symmFibPoly_add_one R s n

/-- Odd symmetry `symmFibPoly R s (-n) = -symmFibPoly R s n` for all `n : ℤ`. -/
theorem symmFibPoly_neg (s : R) (n : ℤ) :
    symmFibPoly R s (-n) = -symmFibPoly R s n := by
  simp only [symmFibPoly_def]
  have h := congrArg (fun p : R[X] ↦ p.eval s) (Polynomial.Chebyshev.S_neg_sub_one R n)
  simpa only [Polynomial.eval_neg] using h

/-- Parabolic specialization at `s = 2`: `symmFibPoly R 2 n = n`. -/
theorem symmFibPoly_eval_two (n : ℤ) : symmFibPoly R 2 n = (n : R) := by
  rw [symmFibPoly_def, Polynomial.Chebyshev.S_eval_two]
  push_cast
  ring

/-- Parabolic specialization at `s = -2`: `symmFibPoly R (-2) n = (n - 1).negOnePow * n`. -/
theorem symmFibPoly_eval_neg_two (n : ℤ) :
    symmFibPoly R (-2) n = (n - 1).negOnePow * (n : R) := by
  rw [symmFibPoly_def, Polynomial.Chebyshev.S_eval_neg_two]
  push_cast
  ring

/-- Relation between `symmFibPoly` and Chebyshev polynomials of the second kind
`Polynomial.Chebyshev.U`. -/
theorem symmFibPoly_eq_chebyshevU [Invertible (2 : R)] (s : R) (n : ℤ) :
    symmFibPoly R s n = (Polynomial.Chebyshev.U R (n - 1)).eval (⅟(2 : R) * s) := by
  rw [symmFibPoly_def, Polynomial.Chebyshev.S_eq_U_comp_half_mul_X]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

end CommRing

section Complex

private lemma exp_sub_exp_neg_eq (z : ℂ) :
    Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z) =
      2 * Complex.I * Complex.sin z := by
  rw [show Complex.I * z = z * Complex.I by ring,
    show -Complex.I * z = -(z * Complex.I) by ring,
    Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
  have hcos_sin : Complex.cos z ^ 2 + Complex.sin z ^ 2 = 1 := Complex.cos_sq_add_sin_sq z
  have hinv : (Complex.cos z + Complex.sin z * Complex.I)⁻¹ =
      Complex.cos z - Complex.sin z * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (norm := (ring_nf; simp [Complex.I_sq])) hcos_sin
  rw [hinv]
  ring

/-- Complex trigonometric evaluation of `symmFibPoly` at `2 * Complex.cos φ`. -/
theorem symmFibPoly_complex_two_mul_cos (φ : ℂ) (n : ℤ) :
    symmFibPoly ℂ (2 * Complex.cos φ) n * Complex.sin φ = Complex.sin (n * φ) := by
  rw [symmFibPoly_def]
  have h := Polynomial.Chebyshev.S_two_mul_complex_cos φ (n - 1)
  simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using h

/-- Complex exponential ratio formula for `symmFibPoly` when `2 * Complex.cos φ = s` and
`Complex.sin φ ≠ 0`. -/
theorem symmFibPoly_complex_eq_div {φ s : ℂ} (hs : 2 * Complex.cos φ = s)
    (hsin : Complex.sin φ ≠ 0) (n : ℤ) :
    symmFibPoly ℂ s n =
      (Complex.exp (Complex.I * φ * n) - Complex.exp (-Complex.I * φ * n)) /
        (Complex.exp (Complex.I * φ) - Complex.exp (-Complex.I * φ)) := by
  have hden_ne : Complex.exp (Complex.I * φ) - Complex.exp (-Complex.I * φ) ≠ 0 := by
    rw [exp_sub_exp_neg_eq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin
  rw [eq_div_iff hden_ne, exp_sub_exp_neg_eq φ,
    show Complex.I * φ * n = Complex.I * ((n : ℂ) * φ) by ring,
    show -Complex.I * φ * n = -Complex.I * ((n : ℂ) * φ) by ring,
    exp_sub_exp_neg_eq ((n : ℂ) * φ)]
  have hmul := symmFibPoly_complex_two_mul_cos φ n
  rw [hs] at hmul
  calc
    symmFibPoly ℂ s n * (2 * Complex.I * Complex.sin φ)
      = 2 * Complex.I * (symmFibPoly ℂ s n * Complex.sin φ) := by ring
    _ = 2 * Complex.I * Complex.sin (n * φ) := by rw [hmul]

end Complex

end Polynomial

namespace LinearRecurrence

open Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Two-sided symmetric tetranacci sequences -/

/-- Predicate characterizing two-sided sequences `ξ : ℤ → R` satisfying the symmetric
fourth-order linear recurrence
`ξ (n + 4) = η * ξ (n + 3) - ζ * ξ (n + 2) + η * ξ (n + 1) - ξ n`. -/
def IsSymmTetranacciSeq (η ζ : R) (ξ : ℤ → R) : Prop :=
  ∀ n : ℤ, ξ (n + 4) = η * ξ (n + 3) - ζ * ξ (n + 2) + η * ξ (n + 1) - ξ n

/-- Definitional unfolding of `LinearRecurrence.IsSymmTetranacciSeq`. -/
theorem isSymmTetranacciSeq_def (η ζ : R) (ξ : ℤ → R) :
    IsSymmTetranacciSeq η ζ ξ =
      ∀ n : ℤ, ξ (n + 4) = η * ξ (n + 3) - ζ * ξ (n + 2) + η * ξ (n + 1) - ξ n := by
  rfl

/-- Equational characterization of `LinearRecurrence.IsSymmTetranacciSeq`. -/
theorem isSymmTetranacciSeq_iff (η ζ : R) (ξ : ℤ → R) :
    IsSymmTetranacciSeq η ζ ξ ↔
      ∀ n : ℤ, ξ (n + 4) = η * ξ (n + 3) - ζ * ξ (n + 2) + η * ξ (n + 1) - ξ n := by
  rfl

namespace IsSymmTetranacciSeq

/-- Forward recurrence step for a symmetric tetranacci sequence. -/
theorem step_add {η ζ : R} {ξ : ℤ → R} (h : IsSymmTetranacciSeq η ζ ξ) (n : ℤ) :
    ξ (n + 4) = η * ξ (n + 3) - ζ * ξ (n + 2) + η * ξ (n + 1) - ξ n :=
  (isSymmTetranacciSeq_iff η ζ ξ).mp h n

/-- Backward recurrence step expressing `ξ n` in terms of `ξ (n + 1), …, ξ (n + 4)`. -/
theorem step_sub {η ζ : R} {ξ : ℤ → R} (h : IsSymmTetranacciSeq η ζ ξ) (n : ℤ) :
    ξ n = η * ξ (n + 1) - ζ * ξ (n + 2) + η * ξ (n + 3) - ξ (n + 4) := by
  linear_combination (norm := ring_nf) h.step_add n

/-- The zero sequence satisfies `IsSymmTetranacciSeq η ζ`. -/
theorem zero (η ζ : R) : IsSymmTetranacciSeq η ζ (fun _ ↦ 0) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  simp

/-- Pointwise sum of two symmetric tetranacci sequences is a symmetric tetranacci sequence. -/
theorem add {η ζ : R} {ξ₁ ξ₂ : ℤ → R} (h₁ : IsSymmTetranacciSeq η ζ ξ₁)
    (h₂ : IsSymmTetranacciSeq η ζ ξ₂) :
    IsSymmTetranacciSeq η ζ (fun n ↦ ξ₁ n + ξ₂ n) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  linear_combination h₁.step_add n + h₂.step_add n

/-- Pointwise negation of a symmetric tetranacci sequence is a symmetric tetranacci sequence. -/
theorem neg {η ζ : R} {ξ : ℤ → R} (h : IsSymmTetranacciSeq η ζ ξ) :
    IsSymmTetranacciSeq η ζ (fun n ↦ -ξ n) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  linear_combination -(h.step_add n)

/-- Pointwise difference of two symmetric tetranacci sequences is a symmetric tetranacci
sequence. -/
theorem sub {η ζ : R} {ξ₁ ξ₂ : ℤ → R} (h₁ : IsSymmTetranacciSeq η ζ ξ₁)
    (h₂ : IsSymmTetranacciSeq η ζ ξ₂) :
    IsSymmTetranacciSeq η ζ (fun n ↦ ξ₁ n - ξ₂ n) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  linear_combination h₁.step_add n - h₂.step_add n

/-- Constant scalar multiple of a symmetric tetranacci sequence is a symmetric tetranacci
sequence. -/
theorem const_mul {η ζ : R} (c : R) {ξ : ℤ → R} (h : IsSymmTetranacciSeq η ζ ξ) :
    IsSymmTetranacciSeq η ζ (fun n ↦ c * ξ n) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  linear_combination c * h.step_add n

/-- Any integer index shift of a symmetric tetranacci sequence is a symmetric tetranacci
sequence. -/
theorem shift {η ζ : R} {ξ : ℤ → R} (h : IsSymmTetranacciSeq η ζ ξ) (k : ℤ) :
    IsSymmTetranacciSeq η ζ (fun n ↦ ξ (n + k)) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  have hn := h.step_add (n + k)
  simpa [add_assoc, add_comm 4 k, add_comm 3 k, add_comm 2 k, add_comm 1 k] using hn

end IsSymmTetranacciSeq

/-- Uniqueness on `ℤ`: two symmetric tetranacci sequences with the same parameters `η, ζ` that
agree at `-2, -1, 0, 1` agree for all `n : ℤ`. -/
theorem isSymmTetranacciSeq_eq_of_init {η ζ : R} {ξ₁ ξ₂ : ℤ → R}
    (h₁ : IsSymmTetranacciSeq η ζ ξ₁) (h₂ : IsSymmTetranacciSeq η ζ ξ₂)
    (hm2 : ξ₁ (-2) = ξ₂ (-2)) (hm1 : ξ₁ (-1) = ξ₂ (-1))
    (h0 : ξ₁ 0 = ξ₂ 0) (h1 : ξ₁ 1 = ξ₂ 1) (n : ℤ) :
    ξ₁ n = ξ₂ n := by
  have hfwd : ∀ k : ℕ, ξ₁ (-2 + k) = ξ₂ (-2 + k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | _ | k
      · simpa using hm2
      · simpa using hm1
      · simpa using h0
      · simpa using h1
      · have ih0 := ih k (by omega)
        have ih1 := ih (k + 1) (by omega)
        have ih2 := ih (k + 2) (by omega)
        have ih3 := ih (k + 3) (by omega)
        have hs1 := h₁.step_add (-2 + k)
        have hs2 := h₂.step_add (-2 + k)
        have e1 : (-2 : ℤ) + ↑(k + 1) = -2 + ↑k + 1 := by push_cast; ring
        have e2 : (-2 : ℤ) + ↑(k + 2) = -2 + ↑k + 2 := by push_cast; ring
        have e3 : (-2 : ℤ) + ↑(k + 3) = -2 + ↑k + 3 := by push_cast; ring
        have e4 : (-2 : ℤ) + ↑(k + 4) = -2 + ↑k + 4 := by push_cast; ring
        rw [e1] at ih1
        rw [e2] at ih2
        rw [e3] at ih3
        rw [e4, hs1, hs2, ih0, ih1, ih2, ih3]
  have hbwd : ∀ k : ℕ, ξ₁ (1 - k) = ξ₂ (1 - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | _ | k
      · simpa using h1
      · simpa using h0
      · simpa using hm1
      · simpa using hm2
      · have ih0 := ih k (by omega)
        have ih1 := ih (k + 1) (by omega)
        have ih2 := ih (k + 2) (by omega)
        have ih3 := ih (k + 3) (by omega)
        have hs1 := h₁.step_sub (1 - ↑(k + 4))
        have hs2 := h₂.step_sub (1 - ↑(k + 4))
        have e0 : (1 : ℤ) - ↑(k + 4) + 4 = 1 - ↑k := by push_cast; ring
        have e1 : (1 : ℤ) - ↑(k + 4) + 3 = 1 - ↑(k + 1) := by push_cast; ring
        have e2 : (1 : ℤ) - ↑(k + 4) + 2 = 1 - ↑(k + 2) := by push_cast; ring
        have e3 : (1 : ℤ) - ↑(k + 4) + 1 = 1 - ↑(k + 3) := by push_cast; ring
        rw [e0, e1, e2, e3] at hs1 hs2
        rw [hs1, hs2, ih0, ih1, ih2, ih3]
  by_cases hn : -2 ≤ n
  · have hnat := hfwd (n + 2).toNat
    have heq : (-2 : ℤ) + ↑(n + 2).toNat = n := by omega
    rwa [heq] at hnat
  · have hnat := hbwd (1 - n).toNat
    have heq : (1 : ℤ) - ↑(1 - n).toNat = n := by omega
    rwa [heq] at hnat

/-- Explicit two-sided symmetric tetranacci sequence taking prescribed initial values
`(xm2, xm1, x0, x1)` at indices `-2, -1, 0, 1`. -/
def symmTetranacciSeq (η ζ xm2 xm1 x0 x1 : R) (n : ℤ) : R :=
  let step : R × R × R × R → R × R × R × R :=
    fun p ↦ (p.2.1, p.2.2.1, p.2.2.2, η * p.2.2.2 - ζ * p.2.2.1 + η * p.2.1 - p.1)
  if -2 ≤ n then (step^[(n + 2).toNat] (xm2, xm1, x0, x1)).1
  else (step^[(1 - n).toNat] (x1, x0, xm1, xm2)).1

/-- Definitional unfolding of `LinearRecurrence.symmTetranacciSeq`. -/
theorem symmTetranacciSeq_def (η ζ xm2 xm1 x0 x1 : R) (n : ℤ) :
    symmTetranacciSeq η ζ xm2 xm1 x0 x1 n =
      let step : R × R × R × R → R × R × R × R :=
        fun p ↦ (p.2.1, p.2.2.1, p.2.2.2, η * p.2.2.2 - ζ * p.2.2.1 + η * p.2.1 - p.1)
      if -2 ≤ n then (step^[(n + 2).toNat] (xm2, xm1, x0, x1)).1
      else (step^[(1 - n).toNat] (x1, x0, xm1, xm2)).1 := by
  rfl

@[simp]
theorem symmTetranacciSeq_neg_two (η ζ xm2 xm1 x0 x1 : R) :
    symmTetranacciSeq η ζ xm2 xm1 x0 x1 (-2) = xm2 := by
  simp [symmTetranacciSeq_def]

@[simp]
theorem symmTetranacciSeq_neg_one (η ζ xm2 xm1 x0 x1 : R) :
    symmTetranacciSeq η ζ xm2 xm1 x0 x1 (-1) = xm1 := by
  simp [symmTetranacciSeq_def]

@[simp]
theorem symmTetranacciSeq_zero (η ζ xm2 xm1 x0 x1 : R) :
    symmTetranacciSeq η ζ xm2 xm1 x0 x1 0 = x0 := by
  simp [symmTetranacciSeq_def]

@[simp]
theorem symmTetranacciSeq_one (η ζ xm2 xm1 x0 x1 : R) :
    symmTetranacciSeq η ζ xm2 xm1 x0 x1 1 = x1 := by
  simp [symmTetranacciSeq_def]

private lemma symmTetranacciStep_rec (η ζ : R) (p : R × R × R × R) (k : ℕ) :
    let step : R × R × R × R → R × R × R × R :=
      fun q ↦ (q.2.1, q.2.2.1, q.2.2.2, η * q.2.2.2 - ζ * q.2.2.1 + η * q.2.1 - q.1)
    (step^[k + 4] p).1 =
      η * (step^[k + 3] p).1 - ζ * (step^[k + 2] p).1 +
        η * (step^[k + 1] p).1 - (step^[k] p).1 := by
  dsimp only
  set step : R × R × R × R → R × R × R × R :=
    fun q ↦ (q.2.1, q.2.2.1, q.2.2.2, η * q.2.2.2 - ζ * q.2.2.1 + η * q.2.1 - q.1)
  have h1 : (step^[k + 1] p).1 = (step^[k] p).2.1 := by
    rw [Function.iterate_succ_apply']
  have h2 : (step^[k + 2] p).1 = (step^[k] p).2.2.1 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  have h3 : (step^[k + 3] p).1 = (step^[k] p).2.2.2 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
  have h4 : (step^[k + 4] p).1 =
      η * (step^[k] p).2.2.2 - ζ * (step^[k] p).2.2.1 +
        η * (step^[k] p).2.1 - (step^[k] p).1 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [h1, h2, h3, h4]

private lemma symmTetranacciSeq_eq_bwd (η ζ xm2 xm1 x0 x1 : R) {n : ℤ} (hn : n ≤ 1) :
    let step : R × R × R × R → R × R × R × R :=
      fun q ↦ (q.2.1, q.2.2.1, q.2.2.2, η * q.2.2.2 - ζ * q.2.2.1 + η * q.2.1 - q.1)
    symmTetranacciSeq η ζ xm2 xm1 x0 x1 n =
      (step^[(1 - n).toNat] (x1, x0, xm1, xm2)).1 := by
  dsimp only
  by_cases hge : -2 ≤ n
  · have hcases : n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [symmTetranacciSeq_def]
  · rw [symmTetranacciSeq_def, ite_eq_right_iff.mpr (fun h ↦ (hge h).elim)]

/-- Every sequence constructed by `symmTetranacciSeq` satisfies `IsSymmTetranacciSeq`. -/
theorem isSymmTetranacciSeq_symmTetranacciSeq (η ζ xm2 xm1 x0 x1 : R) :
    IsSymmTetranacciSeq η ζ (symmTetranacciSeq η ζ xm2 xm1 x0 x1) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  by_cases hge : -2 ≤ n
  · have h1 : -2 ≤ n + 1 := by omega
    have h2 : -2 ≤ n + 2 := by omega
    have h3 : -2 ≤ n + 3 := by omega
    have h4 : -2 ≤ n + 4 := by omega
    simp only [symmTetranacciSeq_def, ite_eq_left_iff.mpr (fun h ↦ (h hge).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h3).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h h4).elim)]
    have e1 : (n + 1 + 2).toNat = (n + 2).toNat + 1 := by omega
    have e2 : (n + 2 + 2).toNat = (n + 2).toNat + 2 := by omega
    have e3 : (n + 3 + 2).toNat = (n + 2).toNat + 3 := by omega
    have e4 : (n + 4 + 2).toNat = (n + 2).toNat + 4 := by omega
    rw [e1, e2, e3, e4]
    exact symmTetranacciStep_rec η ζ (xm2, xm1, x0, x1) (n + 2).toNat
  · have hn0 : n ≤ 1 := by omega
    have hn1 : n + 1 ≤ 1 := by omega
    have hn2 : n + 2 ≤ 1 := by omega
    have hn3 : n + 3 ≤ 1 := by omega
    have hn4 : n + 4 ≤ 1 := by omega
    rw [symmTetranacciSeq_eq_bwd η ζ xm2 xm1 x0 x1 hn0,
      symmTetranacciSeq_eq_bwd η ζ xm2 xm1 x0 x1 hn1,
      symmTetranacciSeq_eq_bwd η ζ xm2 xm1 x0 x1 hn2,
      symmTetranacciSeq_eq_bwd η ζ xm2 xm1 x0 x1 hn3,
      symmTetranacciSeq_eq_bwd η ζ xm2 xm1 x0 x1 hn4]
    set k := (1 - (n + 4)).toNat
    have e3 : (1 - (n + 3)).toNat = k + 1 := by omega
    have e2 : (1 - (n + 2)).toNat = k + 2 := by omega
    have e1 : (1 - (n + 1)).toNat = k + 3 := by omega
    have e0 : (1 - n).toNat = k + 4 := by omega
    rw [e3, e2, e1, e0]
    have hstep := symmTetranacciStep_rec η ζ (x1, x0, xm1, xm2) k
    dsimp only at hstep
    linear_combination hstep

/-- Characterization of any symmetric tetranacci sequence as `symmTetranacciSeq` determined by
its values at `-2, -1, 0, 1`. -/
theorem symmTetranacciSeq_eq_of_isSymmTetranacciSeq {η ζ : R} {ξ : ℤ → R}
    (hξ : IsSymmTetranacciSeq η ζ ξ) (n : ℤ) :
    ξ n = symmTetranacciSeq η ζ (ξ (-2)) (ξ (-1)) (ξ 0) (ξ 1) n :=
  isSymmTetranacciSeq_eq_of_init hξ (isSymmTetranacciSeq_symmTetranacciSeq η ζ _ _ _ _)
    (by simp) (by simp) (by simp) (by simp) n

/-! ### Auxiliary recurrence lemmas for `symmFibPoly` products -/

private lemma symmFibPoly_second_order_step (s : R) (n : ℤ) :
    symmFibPoly R s (n + 2) - s * symmFibPoly R s (n + 1) + symmFibPoly R s n = 0 := by
  have h := symmFibPoly_add_one R s (n + 1)
  linear_combination (norm := ring_nf) h

private lemma isSymmTetranacciSeq_of_second_order {s₁ s₂ : R} {u : ℤ → R}
    (hu : ∀ n : ℤ, u (n + 2) - s₁ * u (n + 1) + u n = 0) :
    IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) u := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  have h0 := hu n
  have h1 := hu (n + 1)
  have h2 := hu (n + 2)
  linear_combination (norm := ring_nf) h2 - s₂ * h1 + h0

private lemma isSymmTetranacciSeq_symmFibPoly_left (s₁ s₂ : R) (m : ℤ) :
    IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) (fun n ↦ symmFibPoly R s₁ (n + m)) := by
  refine isSymmTetranacciSeq_of_second_order fun n ↦ ?_
  have h := symmFibPoly_second_order_step (R := R) s₁ (n + m)
  simpa only [add_assoc, add_comm 2 m, add_comm 1 m] using h

private lemma isSymmTetranacciSeq_symmFibPoly_right (s₁ s₂ : R) (m : ℤ) :
    IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) (fun n ↦ symmFibPoly R s₂ (n + m)) := by
  rw [add_comm s₁ s₂, mul_comm s₁ s₂]
  exact isSymmTetranacciSeq_symmFibPoly_left s₂ s₁ m

private lemma isSymmTetranacciSeq_mul_symmFibPoly (s : R) (m : ℤ) :
    IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) (fun n ↦ (n : R) * symmFibPoly R s (n + m)) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  have h0 := symmFibPoly_second_order_step (R := R) s (n + m)
  have h1 := symmFibPoly_second_order_step (R := R) s (n + m + 1)
  have h2 := symmFibPoly_second_order_step (R := R) s (n + m + 2)
  have e1 : n + 1 + m = n + m + 1 := by omega
  have e2 : n + 2 + m = n + m + 2 := by omega
  have e3 : n + 3 + m = n + m + 3 := by omega
  have e4 : n + 4 + m = n + m + 4 := by omega
  have e1' : n + m + 1 + 1 = n + m + 2 := by omega
  have e2' : n + m + 1 + 2 = n + m + 3 := by omega
  have e3' : n + m + 2 + 1 = n + m + 3 := by omega
  have e4' : n + m + 2 + 2 = n + m + 4 := by omega
  rw [e1', e2'] at h1
  rw [e3', e4'] at h2
  rw [e1, e2, e3, e4]
  linear_combination (norm := (push_cast; ring_nf))
    ((n : R) + 4) * h2 - ((n : R) + 2) * s * h1 + (n : R) * h0

private lemma isSymmTetranacciSeq_sq_mul_symmFibPoly {s : R} (hs : s ^ 2 = 4) (m : ℤ) :
    IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2)
      (fun n ↦ (n : R) ^ 2 * symmFibPoly R s (n + m)) := by
  rw [isSymmTetranacciSeq_iff]
  intro n
  have h0 := symmFibPoly_second_order_step (R := R) s (n + m)
  have h1 := symmFibPoly_second_order_step (R := R) s (n + m + 1)
  have h2 := symmFibPoly_second_order_step (R := R) s (n + m + 2)
  have e1 : n + 1 + m = n + m + 1 := by omega
  have e2 : n + 2 + m = n + m + 2 := by omega
  have e3 : n + 3 + m = n + m + 3 := by omega
  have e4 : n + 4 + m = n + m + 4 := by omega
  have e1' : n + m + 1 + 1 = n + m + 2 := by omega
  have e2' : n + m + 1 + 2 = n + m + 3 := by omega
  have e3' : n + m + 2 + 1 = n + m + 3 := by omega
  have e4' : n + m + 2 + 2 = n + m + 4 := by omega
  rw [e1', e2'] at h1
  rw [e3', e4'] at h2
  rw [e1, e2, e3, e4]
  linear_combination (norm := (push_cast; ring_nf))
    ((n : R) + 4) ^ 2 * h2 - (((n : R) ^ 2 + 4 * (n : R) + 2) * s) * h1 +
      (n : R) ^ 2 * h0 + 2 * symmFibPoly R s (n + m + 2) * hs

/-! ### Leumer (2023) closed-form theorems -/

/-- **Leumer closed-form formula (distinct roots, ring version).** Over any commutative ring `R`,
every two-sided symmetric tetranacci sequence `ξ` with parameters `η = s₁ + s₂` and
`ζ = s₁ * s₂ + 2` satisfies the division-free closed form in terms of `symmFibPoly`. -/
theorem mul_sub_eq_symmTetranacci_closedForm {s₁ s₂ : R} {ξ : ℤ → R}
    (hξ : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) ξ) (n : ℤ) :
    (s₁ - s₂) * ξ n =
      symmFibPoly R s₂ n * (ξ (-2) - s₁ * ξ (-1) + ξ 0) -
        symmFibPoly R s₁ n * (ξ (-2) - s₂ * ξ (-1) + ξ 0) +
        symmFibPoly R s₁ (n + 1) * (ξ (-1) - s₂ * ξ 0 + ξ 1) -
        symmFibPoly R s₂ (n + 1) * (ξ (-1) - s₁ * ξ 0 + ξ 1) := by
  let a₁ := ξ (-2) - s₁ * ξ (-1) + ξ 0
  let a₂ := ξ (-2) - s₂ * ξ (-1) + ξ 0
  let b₁ := ξ (-1) - s₂ * ξ 0 + ξ 1
  let b₂ := ξ (-1) - s₁ * ξ 0 + ξ 1
  let lhs : ℤ → R := fun m ↦ (s₁ - s₂) * ξ m
  let rhs : ℤ → R := fun m ↦
    symmFibPoly R s₂ m * a₁ - symmFibPoly R s₁ m * a₂ +
      symmFibPoly R s₁ (m + 1) * b₁ - symmFibPoly R s₂ (m + 1) * b₂
  have hlhs : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) lhs := hξ.const_mul (s₁ - s₂)
  have hrhs : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) rhs := by
    have p1 := (isSymmTetranacciSeq_symmFibPoly_right (R := R) s₁ s₂ 0).const_mul a₁
    have p2 := (isSymmTetranacciSeq_symmFibPoly_left (R := R) s₁ s₂ 0).const_mul a₂
    have p3 := (isSymmTetranacciSeq_symmFibPoly_left (R := R) s₁ s₂ 1).const_mul b₁
    have p4 := (isSymmTetranacciSeq_symmFibPoly_right (R := R) s₁ s₂ 1).const_mul b₂
    have hcomb := ((p1.sub p2).add p3).sub p4
    rw [isSymmTetranacciSeq_iff] at hcomb ⊢
    intro m
    have hm := hcomb m
    simpa only [rhs, add_zero, mul_comm] using hm
  refine isSymmTetranacciSeq_eq_of_init hlhs hrhs ?_ ?_ ?_ ?_ n
  · dsimp only [lhs, rhs, a₁, a₂, b₁, b₂]
    rw [show (-2 + 1 : ℤ) = -1 by norm_num]
    simp only [symmFibPoly_neg_two, symmFibPoly_neg_one]
    ring
  · dsimp only [lhs, rhs, a₁, a₂, b₁, b₂]
    rw [show (-1 + 1 : ℤ) = 0 by norm_num]
    simp only [symmFibPoly_neg_one, symmFibPoly_zero]
    ring
  · dsimp only [lhs, rhs, a₁, a₂, b₁, b₂]
    simp only [zero_add, symmFibPoly_zero, symmFibPoly_one]
    ring
  · dsimp only [lhs, rhs, a₁, a₂, b₁, b₂]
    rw [show (1 + 1 : ℤ) = 2 by norm_num]
    simp only [symmFibPoly_one, symmFibPoly_two]
    ring

/-- **Leumer closed-form formula (degenerate non-parabolic roots, ring version).** Over any
commutative ring `R`, every two-sided symmetric tetranacci sequence `ξ` with parameters
`η = 2 * s` and `ζ = s ^ 2 + 2` satisfies the `(s ^ 2 - 4)`-cleared closed form. -/
theorem mul_sq_sub_four_eq_symmTetranacci_closedForm {s : R} {ξ : ℤ → R}
    (hξ : IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) ξ) (n : ℤ) :
    (s ^ 2 - 4) * ξ n =
      symmFibPoly R s (n + 2) * ((n : R) * ξ 1 - 3 * ((n : R) + 1) * s * ξ 0) +
        symmFibPoly R s (n + 1) *
          ((1 - (n : R)) * ξ (-2) + 2 * ((n : R) + 2) * (s ^ 2 - 1) * ξ 0) +
        symmFibPoly R s n *
          (-((n : R) + 2) * ξ 1 + 2 * ((n : R) - 1) * (s ^ 2 - 1) * ξ (-1)) +
        symmFibPoly R s (n - 1) * (((n : R) + 1) * ξ (-2) - 3 * (n : R) * s * ξ (-1)) := by
  let lhs : ℤ → R := fun m ↦ (s ^ 2 - 4) * ξ m
  let rhs : ℤ → R := fun m ↦
    symmFibPoly R s (m + 2) * ((m : R) * ξ 1 - 3 * ((m : R) + 1) * s * ξ 0) +
      symmFibPoly R s (m + 1) *
        ((1 - (m : R)) * ξ (-2) + 2 * ((m : R) + 2) * (s ^ 2 - 1) * ξ 0) +
      symmFibPoly R s m *
        (-((m : R) + 2) * ξ 1 + 2 * ((m : R) - 1) * (s ^ 2 - 1) * ξ (-1)) +
      symmFibPoly R s (m - 1) * (((m : R) + 1) * ξ (-2) - 3 * (m : R) * s * ξ (-1))
  have hlhs : IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) lhs := hξ.const_mul (s ^ 2 - 4)
  have hfib (k : ℤ) :
      IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) (fun m ↦ symmFibPoly R s (m + k)) := by
    rw [two_mul, sq]
    exact isSymmTetranacciSeq_symmFibPoly_left s s k
  have hmfib (k : ℤ) :
      IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) (fun m ↦ (m : R) * symmFibPoly R s (m + k)) :=
    isSymmTetranacciSeq_mul_symmFibPoly s k
  have hrhs : IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) rhs := by
    have t1 := (hmfib 2).const_mul (ξ 1 - 3 * s * ξ 0)
    have t2 := (hfib 2).const_mul (-3 * s * ξ 0)
    have t3 := (hmfib 1).const_mul (-ξ (-2) + 2 * (s ^ 2 - 1) * ξ 0)
    have t4 := (hfib 1).const_mul (ξ (-2) + 4 * (s ^ 2 - 1) * ξ 0)
    have t5 := (hmfib 0).const_mul (-ξ 1 + 2 * (s ^ 2 - 1) * ξ (-1))
    have t6 := (hfib 0).const_mul (-2 * ξ 1 - 2 * (s ^ 2 - 1) * ξ (-1))
    have t7 := (hmfib (-1)).const_mul (ξ (-2) - 3 * s * ξ (-1))
    have t8 := (hfib (-1)).const_mul (ξ (-2))
    have hsum := ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8
    have hrw (m : ℤ) :
        rhs m =
          (ξ 1 - 3 * s * ξ 0) * ((m : R) * symmFibPoly R s (m + 2)) +
          (-3 * s * ξ 0) * symmFibPoly R s (m + 2) +
          (-ξ (-2) + 2 * (s ^ 2 - 1) * ξ 0) * ((m : R) * symmFibPoly R s (m + 1)) +
          (ξ (-2) + 4 * (s ^ 2 - 1) * ξ 0) * symmFibPoly R s (m + 1) +
          (-ξ 1 + 2 * (s ^ 2 - 1) * ξ (-1)) * ((m : R) * symmFibPoly R s (m + 0)) +
          (-2 * ξ 1 - 2 * (s ^ 2 - 1) * ξ (-1)) * symmFibPoly R s (m + 0) +
          (ξ (-2) - 3 * s * ξ (-1)) * ((m : R) * symmFibPoly R s (m + -1)) +
          ξ (-2) * symmFibPoly R s (m + -1) := by
      simp only [rhs, add_zero, ← sub_eq_add_neg]
      ring
    rw [isSymmTetranacciSeq_iff] at hsum ⊢
    intro m
    have hm := hsum m
    rw [← hrw m, ← hrw (m + 1), ← hrw (m + 2), ← hrw (m + 3), ← hrw (m + 4)] at hm
    exact hm
  refine isSymmTetranacciSeq_eq_of_init hlhs hrhs ?_ ?_ ?_ ?_ n
  · simp only [lhs, rhs, Int.cast_neg, Int.cast_ofNat]
    have e0 : (-2 + 2 : ℤ) = 0 := by norm_num
    have e1 : (-2 + 1 : ℤ) = -1 := by norm_num
    have e2 : (-2 - 1 : ℤ) = -3 := by norm_num
    have h3 : symmFibPoly R s (-3) = -(s ^ 2 - 1) := by
      have hr := symmFibPoly_sub_one R s (-2)
      have hn : (-2 - 1 : ℤ) = -3 := by norm_num
      have hp : (-2 + 1 : ℤ) = -1 := by norm_num
      rw [hn, hp, symmFibPoly_neg_two, symmFibPoly_neg_one] at hr
      linear_combination (norm := ring_nf) hr
    rw [e0, e1, e2, symmFibPoly_zero, symmFibPoly_neg_one, symmFibPoly_neg_two, h3]
    ring
  · simp only [lhs, rhs, Int.cast_neg, Int.cast_one]
    have e0 : (-1 + 2 : ℤ) = 1 := by norm_num
    have e1 : (-1 + 1 : ℤ) = 0 := by norm_num
    have e2 : (-1 - 1 : ℤ) = -2 := by norm_num
    rw [e0, e1, e2, symmFibPoly_one, symmFibPoly_zero, symmFibPoly_neg_one, symmFibPoly_neg_two]
    ring
  · simp only [lhs, rhs, Int.cast_zero]
    simp only [zero_add, zero_sub, symmFibPoly_two, symmFibPoly_one, symmFibPoly_zero,
      symmFibPoly_neg_one]
    ring
  · simp only [lhs, rhs, Int.cast_one]
    have e0 : (1 + 2 : ℤ) = 3 := by norm_num
    have e1 : (1 + 1 : ℤ) = 2 := by norm_num
    have e2 : (1 - 1 : ℤ) = 0 := by norm_num
    have h3 : symmFibPoly R s 3 = s ^ 2 - 1 := by
      have hr := symmFibPoly_add_one R s 2
      have hp : (2 + 1 : ℤ) = 3 := by norm_num
      have hm : (2 - 1 : ℤ) = 1 := by norm_num
      rw [hp, hm, symmFibPoly_two, symmFibPoly_one] at hr
      linear_combination (norm := ring_nf) hr
    rw [e0, e1, e2, h3, symmFibPoly_two, symmFibPoly_one, symmFibPoly_zero]
    ring

/-- **Leumer closed-form formula (doubly degenerate parabolic roots, ring version).** Over any
commutative ring `R`, if `s ^ 2 = 4` and `ξ` solves `IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) ξ`,
then `12 * ξ n` is given by the explicit quadratic-times-`symmFibPoly` closed form. -/
theorem twelve_mul_eq_symmTetranacci_closedForm {s : R} (hs : s ^ 2 = 4) {ξ : ℤ → R}
    (hξ : IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) ξ) (n : ℤ) :
    (12 : R) * ξ n =
      s * (((n : R) + 1) * ((n : R) + 3) * ξ 0 * symmFibPoly R s (n + 2) +
        (n : R) * ((n : R) + 2) * (ξ 1 - 2 * s * ξ 0) * symmFibPoly R s (n + 1) +
        ((n : R) ^ 2 - 1) * (2 * s * ξ (-1) - ξ (-2)) * symmFibPoly R s n +
        (n : R) * (2 - (n : R)) * ξ (-1) * symmFibPoly R s (n - 1)) := by
  let lhs : ℤ → R := fun m ↦ (12 : R) * ξ m
  let rhs : ℤ → R := fun m ↦
    s * (((m : R) + 1) * ((m : R) + 3) * ξ 0 * symmFibPoly R s (m + 2) +
      (m : R) * ((m : R) + 2) * (ξ 1 - 2 * s * ξ 0) * symmFibPoly R s (m + 1) +
      ((m : R) ^ 2 - 1) * (2 * s * ξ (-1) - ξ (-2)) * symmFibPoly R s m +
      (m : R) * (2 - (m : R)) * ξ (-1) * symmFibPoly R s (m - 1))
  have hlhs : IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) lhs := hξ.const_mul 12
  have hfib (k : ℤ) :
      IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) (fun m ↦ symmFibPoly R s (m + k)) := by
    rw [two_mul, sq]
    exact isSymmTetranacciSeq_symmFibPoly_left s s k
  have hmfib (k : ℤ) :
      IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) (fun m ↦ (m : R) * symmFibPoly R s (m + k)) :=
    isSymmTetranacciSeq_mul_symmFibPoly s k
  have hsqfib (k : ℤ) :
      IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2)
        (fun m ↦ (m : R) ^ 2 * symmFibPoly R s (m + k)) :=
    isSymmTetranacciSeq_sq_mul_symmFibPoly hs k
  have hrhs : IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) rhs := by
    have a1 := (hsqfib 2).const_mul (s * ξ 0)
    have a2 := (hmfib 2).const_mul (4 * s * ξ 0)
    have a3 := (hfib 2).const_mul (3 * s * ξ 0)
    have b1 := (hsqfib 1).const_mul (s * (ξ 1 - 2 * s * ξ 0))
    have b2 := (hmfib 1).const_mul (2 * s * (ξ 1 - 2 * s * ξ 0))
    have c1 := (hsqfib 0).const_mul (s * (2 * s * ξ (-1) - ξ (-2)))
    have c3 := (hfib 0).const_mul (-s * (2 * s * ξ (-1) - ξ (-2)))
    have d1 := (hsqfib (-1)).const_mul (-s * ξ (-1))
    have d2 := (hmfib (-1)).const_mul (2 * s * ξ (-1))
    have hsum := (((((((a1.add a2).add a3).add b1).add b2).add c1).add c3).add d1).add d2
    have hrw (m : ℤ) :
        rhs m =
          (s * ξ 0) * ((m : R) ^ 2 * symmFibPoly R s (m + 2)) +
          (4 * s * ξ 0) * ((m : R) * symmFibPoly R s (m + 2)) +
          (3 * s * ξ 0) * symmFibPoly R s (m + 2) +
          (s * (ξ 1 - 2 * s * ξ 0)) * ((m : R) ^ 2 * symmFibPoly R s (m + 1)) +
          (2 * s * (ξ 1 - 2 * s * ξ 0)) * ((m : R) * symmFibPoly R s (m + 1)) +
          (s * (2 * s * ξ (-1) - ξ (-2))) * ((m : R) ^ 2 * symmFibPoly R s (m + 0)) +
          (-s * (2 * s * ξ (-1) - ξ (-2))) * symmFibPoly R s (m + 0) +
          (-s * ξ (-1)) * ((m : R) ^ 2 * symmFibPoly R s (m + -1)) +
          (2 * s * ξ (-1)) * ((m : R) * symmFibPoly R s (m + -1)) := by
      simp only [rhs, add_zero, ← sub_eq_add_neg]
      ring
    rw [isSymmTetranacciSeq_iff] at hsum ⊢
    intro m
    have hm := hsum m
    rw [← hrw m, ← hrw (m + 1), ← hrw (m + 2), ← hrw (m + 3), ← hrw (m + 4)] at hm
    exact hm
  have hs3 : s ^ 3 = 4 * s := by linear_combination s * hs
  refine isSymmTetranacciSeq_eq_of_init hlhs hrhs ?_ ?_ ?_ ?_ n
  · simp only [lhs, rhs, Int.cast_neg, Int.cast_ofNat]
    have e0 : (-2 + 2 : ℤ) = 0 := by norm_num
    have e1 : (-2 + 1 : ℤ) = -1 := by norm_num
    have e2 : (-2 - 1 : ℤ) = -3 := by norm_num
    have h3 : symmFibPoly R s (-3) = -(s ^ 2 - 1) := by
      have hr := symmFibPoly_sub_one R s (-2)
      have hn : (-2 - 1 : ℤ) = -3 := by norm_num
      have hp : (-2 + 1 : ℤ) = -1 := by norm_num
      rw [hn, hp, symmFibPoly_neg_two, symmFibPoly_neg_one] at hr
      linear_combination (norm := ring_nf) hr
    rw [e0, e1, e2, symmFibPoly_zero, symmFibPoly_neg_one, symmFibPoly_neg_two, h3]
    ring_nf
    simp only [hs, hs3]
    ring
  · simp only [lhs, rhs, Int.cast_neg, Int.cast_one]
    have e0 : (-1 + 2 : ℤ) = 1 := by norm_num
    have e1 : (-1 + 1 : ℤ) = 0 := by norm_num
    have e2 : (-1 - 1 : ℤ) = -2 := by norm_num
    rw [e0, e1, e2, symmFibPoly_one, symmFibPoly_zero, symmFibPoly_neg_one, symmFibPoly_neg_two]
    ring_nf
    simp only [hs]
    ring
  · simp only [lhs, rhs, Int.cast_zero]
    simp only [zero_add, zero_sub, symmFibPoly_two, symmFibPoly_one, symmFibPoly_zero,
      symmFibPoly_neg_one]
    ring_nf
    simp only [hs]
    ring
  · simp only [lhs, rhs, Int.cast_one]
    have e0 : (1 + 2 : ℤ) = 3 := by norm_num
    have e1 : (1 + 1 : ℤ) = 2 := by norm_num
    have e2 : (1 - 1 : ℤ) = 0 := by norm_num
    have h3 : symmFibPoly R s 3 = s ^ 2 - 1 := by
      have hr := symmFibPoly_add_one R s 2
      have hp : (2 + 1 : ℤ) = 3 := by norm_num
      have hm : (2 - 1 : ℤ) = 1 := by norm_num
      rw [hp, hm, symmFibPoly_two, symmFibPoly_one] at hr
      linear_combination (norm := ring_nf) hr
    rw [e0, e1, e2, h3, symmFibPoly_two, symmFibPoly_one, symmFibPoly_zero]
    ring_nf
    simp only [hs, hs3]
    ring

end CommRing

section Field

variable {F : Type*} [Field F]

/-- **Leumer closed-form formula (distinct roots, field version).** Over a field `F`, when
`s₁ ≠ s₂`, every solution of `IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) ξ` is given by
dividing `mul_sub_eq_symmTetranacci_closedForm` by `s₁ - s₂`. -/
theorem symmTetranacci_closedForm_of_ne {s₁ s₂ : F} (hne : s₁ ≠ s₂) {ξ : ℤ → F}
    (hξ : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) ξ) (n : ℤ) :
    ξ n =
      (symmFibPoly F s₂ n * (ξ (-2) - s₁ * ξ (-1) + ξ 0) -
        symmFibPoly F s₁ n * (ξ (-2) - s₂ * ξ (-1) + ξ 0) +
        symmFibPoly F s₁ (n + 1) * (ξ (-1) - s₂ * ξ 0 + ξ 1) -
        symmFibPoly F s₂ (n + 1) * (ξ (-1) - s₁ * ξ 0 + ξ 1)) / (s₁ - s₂) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm, mul_sub_eq_symmTetranacci_closedForm hξ n]

/-- **Leumer closed-form formula (degenerate non-parabolic roots, field version).** Over a field
`F`, when `s ^ 2 ≠ 4`, every solution of `IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) ξ` is given by
dividing `mul_sq_sub_four_eq_symmTetranacci_closedForm` by `s ^ 2 - 4`. -/
theorem symmTetranacci_closedForm_of_eq_of_sq_ne_four {s : F} (hsq : s ^ 2 ≠ 4) {ξ : ℤ → F}
    (hξ : IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) ξ) (n : ℤ) :
    ξ n =
      (symmFibPoly F s (n + 2) * ((n : F) * ξ 1 - 3 * ((n : F) + 1) * s * ξ 0) +
        symmFibPoly F s (n + 1) *
          ((1 - (n : F)) * ξ (-2) + 2 * ((n : F) + 2) * (s ^ 2 - 1) * ξ 0) +
        symmFibPoly F s n *
          (-((n : F) + 2) * ξ 1 + 2 * ((n : F) - 1) * (s ^ 2 - 1) * ξ (-1)) +
        symmFibPoly F s (n - 1) * (((n : F) + 1) * ξ (-2) - 3 * (n : F) * s * ξ (-1))) /
      (s ^ 2 - 4) := by
  rw [eq_div_iff (sub_ne_zero.mpr hsq), mul_comm,
    mul_sq_sub_four_eq_symmTetranacci_closedForm hξ n]

/-- **Leumer closed-form formula (doubly degenerate parabolic roots, field version).** Over a
field `F` with `NeZero (12 : F)`, when `s ^ 2 = 4`, every solution of
`IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) ξ` is given by dividing
`twelve_mul_eq_symmTetranacci_closedForm` by `12`. -/
theorem symmTetranacci_closedForm_of_eq_of_sq_eq_four [NeZero (12 : F)] {s : F} (hs : s ^ 2 = 4)
    {ξ : ℤ → F} (hξ : IsSymmTetranacciSeq (2 * s) (s ^ 2 + 2) ξ) (n : ℤ) :
    ξ n =
      s * (((n : F) + 1) * ((n : F) + 3) * ξ 0 * symmFibPoly F s (n + 2) +
        (n : F) * ((n : F) + 2) * (ξ 1 - 2 * s * ξ 0) * symmFibPoly F s (n + 1) +
        ((n : F) ^ 2 - 1) * (2 * s * ξ (-1) - ξ (-2)) * symmFibPoly F s n +
        (n : F) * (2 - (n : F)) * ξ (-1) * symmFibPoly F s (n - 1)) / 12 := by
  rw [eq_div_iff (NeZero.ne (12 : F)), mul_comm, twelve_mul_eq_symmTetranacci_closedForm hs hξ n]

end Field

/-! ### Complex exponential / Binet solutions -/

section ComplexBinet

/-- If `2 * Complex.cos φ = s`, then `w = Complex.exp (Complex.I * φ)` satisfies
`w ^ 2 - s * w + 1 = 0`. -/
theorem exp_I_mul_sq_sub_add_one {φ s : ℂ} (hs : 2 * Complex.cos φ = s) :
    Complex.exp (Complex.I * φ) ^ 2 - s * Complex.exp (Complex.I * φ) + 1 = 0 := by
  have hcos : Complex.cos φ = s / 2 := by
    rw [← hs]
    ring
  have hq := (Complex.cos_eq_iff_quadratic (z := φ) (w := s / 2)).mp hcos
  rw [show φ * Complex.I = Complex.I * φ by ring] at hq
  linear_combination hq

/-- If `2 * Complex.cos φ = s`, then `w⁻¹ = Complex.exp (-Complex.I * φ)` satisfies
`(w⁻¹) ^ 2 - s * w⁻¹ + 1 = 0`. -/
theorem exp_neg_I_mul_sq_sub_add_one {φ s : ℂ} (hs : 2 * Complex.cos φ = s) :
    (Complex.exp (Complex.I * φ))⁻¹ ^ 2 - s * (Complex.exp (Complex.I * φ))⁻¹ + 1 = 0 := by
  rw [← Complex.exp_neg, show -(Complex.I * φ) = Complex.I * (-φ) by ring]
  refine exp_I_mul_sq_sub_add_one ?_
  simpa [Complex.cos_neg] using hs

/-- If `2 * Complex.cos φ = s`, then `n ↦ Complex.exp (Complex.I * φ * n)` satisfies the
second-order recurrence `u (n + 1) = s * u n - u (n - 1)` for all `n : ℤ`. -/
theorem exp_mul_sub_rec {φ s : ℂ} (hs : 2 * Complex.cos φ = s) (n : ℤ) :
    Complex.exp (Complex.I * φ * ((n + 1 : ℤ) : ℂ)) =
      s * Complex.exp (Complex.I * φ * (n : ℂ)) -
        Complex.exp (Complex.I * φ * ((n - 1 : ℤ) : ℂ)) := by
  have hq := exp_I_mul_sq_sub_add_one hs
  have hmul :
      Complex.exp (Complex.I * φ * ((n + 1 : ℤ) : ℂ)) -
          s * Complex.exp (Complex.I * φ * (n : ℂ)) +
          Complex.exp (Complex.I * φ * ((n - 1 : ℤ) : ℂ)) =
        Complex.exp (Complex.I * φ * ((n - 1 : ℤ) : ℂ)) *
          (Complex.exp (Complex.I * φ) ^ 2 - s * Complex.exp (Complex.I * φ) + 1) := by
    have e1 : Complex.I * φ * ((n + 1 : ℤ) : ℂ) =
        Complex.I * φ * ((n - 1 : ℤ) : ℂ) + (Complex.I * φ + Complex.I * φ) := by
      push_cast
      ring
    have e2 : Complex.I * φ * (n : ℂ) =
        Complex.I * φ * ((n - 1 : ℤ) : ℂ) + Complex.I * φ := by
      push_cast
      ring
    rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_add, sq]
    ring
  rw [hq, mul_zero] at hmul
  linear_combination hmul

/-- Conjugate-angle recurrence: if `2 * Complex.cos φ = s`, then
`n ↦ Complex.exp (-Complex.I * φ * n)` also satisfies `u (n + 1) = s * u n - u (n - 1)`. -/
theorem exp_neg_mul_sub_rec {φ s : ℂ} (hs : 2 * Complex.cos φ = s) (n : ℤ) :
    Complex.exp (-Complex.I * φ * ((n + 1 : ℤ) : ℂ)) =
      s * Complex.exp (-Complex.I * φ * (n : ℂ)) -
        Complex.exp (-Complex.I * φ * ((n - 1 : ℤ) : ℂ)) := by
  have hs' : 2 * Complex.cos (-φ) = s := by simpa [Complex.cos_neg] using hs
  have h := exp_mul_sub_rec hs' n
  simpa only [mul_neg, neg_mul] using h

/-- Every complex Binet exponential linear combination with frequencies `φ₁, φ₂` satisfying
`2 * Complex.cos φ₁ = s₁` and `2 * Complex.cos φ₂ = s₂` is a symmetric tetranacci sequence with
parameters `η = s₁ + s₂` and `ζ = s₁ * s₂ + 2`. -/
theorem symmTetranacci_binet_isSymmTetranacciSeq {φ₁ φ₂ s₁ s₂ : ℂ}
    (h₁ : 2 * Complex.cos φ₁ = s₁) (h₂ : 2 * Complex.cos φ₂ = s₂) (A B C D : ℂ) :
    IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2)
      (fun n : ℤ ↦
        A * Complex.exp (Complex.I * φ₁ * n) +
          B * Complex.exp (-Complex.I * φ₁ * n) +
          C * Complex.exp (Complex.I * φ₂ * n) +
          D * Complex.exp (-Complex.I * φ₂ * n)) := by
  have hu1 : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2)
      (fun n : ℤ ↦ Complex.exp (Complex.I * φ₁ * n)) := by
    refine isSymmTetranacciSeq_of_second_order fun n ↦ ?_
    have h := exp_mul_sub_rec h₁ (n + 1)
    have hn : (n + 1 + 1 : ℤ) = n + 2 := by omega
    have hm : (n + 1 - 1 : ℤ) = n := by omega
    rw [hn, hm] at h
    linear_combination (norm := ring_nf) h
  have hu2 : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2)
      (fun n : ℤ ↦ Complex.exp (-Complex.I * φ₁ * n)) := by
    refine isSymmTetranacciSeq_of_second_order fun n ↦ ?_
    have h := exp_neg_mul_sub_rec h₁ (n + 1)
    have hn : (n + 1 + 1 : ℤ) = n + 2 := by omega
    have hm : (n + 1 - 1 : ℤ) = n := by omega
    rw [hn, hm] at h
    linear_combination (norm := ring_nf) h
  have hu3 : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2)
      (fun n : ℤ ↦ Complex.exp (Complex.I * φ₂ * n)) := by
    rw [add_comm s₁ s₂, mul_comm s₁ s₂]
    refine isSymmTetranacciSeq_of_second_order fun n ↦ ?_
    have h := exp_mul_sub_rec h₂ (n + 1)
    have hn : (n + 1 + 1 : ℤ) = n + 2 := by omega
    have hm : (n + 1 - 1 : ℤ) = n := by omega
    rw [hn, hm] at h
    linear_combination (norm := ring_nf) h
  have hu4 : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2)
      (fun n : ℤ ↦ Complex.exp (-Complex.I * φ₂ * n)) := by
    rw [add_comm s₁ s₂, mul_comm s₁ s₂]
    refine isSymmTetranacciSeq_of_second_order fun n ↦ ?_
    have h := exp_neg_mul_sub_rec h₂ (n + 1)
    have hn : (n + 1 + 1 : ℤ) = n + 2 := by omega
    have hm : (n + 1 - 1 : ℤ) = n := by omega
    rw [hn, hm] at h
    linear_combination (norm := ring_nf) h
  exact (((hu1.const_mul A).add (hu2.const_mul B)).add (hu3.const_mul C)).add (hu4.const_mul D)

private lemma sin_ne_zero_of_two_mul_cos_sq_ne_four {φ s : ℂ}
    (h : 2 * Complex.cos φ = s) (hsq : s ^ 2 ≠ 4) : Complex.sin φ ≠ 0 := by
  intro hsin
  have h1 : Complex.cos φ ^ 2 + Complex.sin φ ^ 2 = 1 := Complex.cos_sq_add_sin_sq φ
  rw [hsin] at h1
  apply hsq
  rw [← h]
  linear_combination (norm := ring_nf) 4 * h1

private lemma exp_ne_exp_neg_of_sin_ne_zero {φ : ℂ} (hsin : Complex.sin φ ≠ 0) :
    Complex.exp (Complex.I * φ) ≠ Complex.exp (-Complex.I * φ) := by
  intro heq
  apply hsin
  have hsub : Complex.exp (Complex.I * φ) - Complex.exp (-Complex.I * φ) = 0 :=
    sub_eq_zero.mpr heq
  rw [exp_sub_exp_neg_eq] at hsub
  rcases mul_eq_zero.mp hsub with h0 | h0
  · exfalso
    exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) h0
  · exact h0

private lemma binet_zero_coeff_pair {φ₁ φ₂ s₁ s₂ : ℂ}
    (h₁ : 2 * Complex.cos φ₁ = s₁) (h₂ : 2 * Complex.cos φ₂ = s₂)
    (hne : s₁ ≠ s₂) (hs₁ : s₁ ^ 2 ≠ 4) {A B C D : ℂ}
    (hzero : ∀ n : ℤ,
      A * Complex.exp (Complex.I * φ₁ * n) +
        B * Complex.exp (-Complex.I * φ₁ * n) +
        C * Complex.exp (Complex.I * φ₂ * n) +
        D * Complex.exp (-Complex.I * φ₂ * n) = 0) :
    A = 0 ∧ B = 0 := by
  let u : ℤ → ℂ := fun n ↦
    A * Complex.exp (Complex.I * φ₁ * n) + B * Complex.exp (-Complex.I * φ₁ * n) +
      C * Complex.exp (Complex.I * φ₂ * n) + D * Complex.exp (-Complex.I * φ₂ * n)
  have hstep (n : ℤ) :
      u (n + 2) - s₂ * u (n + 1) + u n =
        (s₁ - s₂) * (A * Complex.exp (Complex.I * φ₁ * ((n + 1 : ℤ) : ℂ)) +
          B * Complex.exp (-Complex.I * φ₁ * ((n + 1 : ℤ) : ℂ))) := by
    have h1p := exp_mul_sub_rec h₁ (n + 1)
    have h1n := exp_neg_mul_sub_rec h₁ (n + 1)
    have h2p := exp_mul_sub_rec h₂ (n + 1)
    have h2n := exp_neg_mul_sub_rec h₂ (n + 1)
    have ep : (n + 1 + 1 : ℤ) = n + 2 := by omega
    have em : (n + 1 - 1 : ℤ) = n := by omega
    rw [ep, em] at h1p h1n h2p h2n
    dsimp only [u]
    linear_combination (norm := ring_nf) A * h1p + B * h1n + C * h2p + D * h2n
  have hpair (m : ℤ) :
      A * Complex.exp (Complex.I * φ₁ * (m : ℂ)) +
        B * Complex.exp (-Complex.I * φ₁ * (m : ℂ)) = 0 := by
    have hz := hstep (m - 1)
    have h0' : u (m - 1 + 2) - s₂ * u (m - 1 + 1) + u (m - 1) = 0 := by
      dsimp only [u]
      rw [hzero _, hzero _, hzero _]
      ring
    rw [h0', show m - 1 + 1 = m by omega] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (sub_ne_zero.mpr hne)
  have hz0 := hpair 0
  have hz1 := hpair 1
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero, mul_one, Int.cast_one] at hz0 hz1
  have hB : B = -A := eq_neg_of_add_eq_zero_right hz0
  rw [hB] at hz1
  have hfac : A * (Complex.exp (Complex.I * φ₁) - Complex.exp (-Complex.I * φ₁)) = 0 := by
    linear_combination hz1
  have hsin1 : Complex.sin φ₁ ≠ 0 := sin_ne_zero_of_two_mul_cos_sq_ne_four h₁ hs₁
  have hdiff : Complex.exp (Complex.I * φ₁) - Complex.exp (-Complex.I * φ₁) ≠ 0 :=
    sub_ne_zero.mpr (exp_ne_exp_neg_of_sin_ne_zero hsin1)
  have hA : A = 0 := (mul_eq_zero.mp hfac).resolve_right hdiff
  rw [hA, neg_zero] at hB
  exact ⟨hA, hB⟩

/-- Uniqueness of complex Binet coefficients `(A, B, C, D)` for fixed `φ₁, φ₂` with
`2 * cos φ₁ = s₁`, `2 * cos φ₂ = s₂`, `s₁ ≠ s₂`, `s₁ ^ 2 ≠ 4`, and `s₂ ^ 2 ≠ 4`. -/
theorem symmTetranacci_binet_unique {φ₁ φ₂ s₁ s₂ : ℂ}
    (h₁ : 2 * Complex.cos φ₁ = s₁) (h₂ : 2 * Complex.cos φ₂ = s₂)
    (hne : s₁ ≠ s₂) (hs₁ : s₁ ^ 2 ≠ 4) (hs₂ : s₂ ^ 2 ≠ 4)
    {A B C D A' B' C' D' : ℂ}
    (heq : ∀ n : ℤ,
      A * Complex.exp (Complex.I * φ₁ * n) + B * Complex.exp (-Complex.I * φ₁ * n) +
        C * Complex.exp (Complex.I * φ₂ * n) + D * Complex.exp (-Complex.I * φ₂ * n) =
      A' * Complex.exp (Complex.I * φ₁ * n) + B' * Complex.exp (-Complex.I * φ₁ * n) +
        C' * Complex.exp (Complex.I * φ₂ * n) + D' * Complex.exp (-Complex.I * φ₂ * n)) :
    A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  have hzero (n : ℤ) :
      (A - A') * Complex.exp (Complex.I * φ₁ * n) +
        (B - B') * Complex.exp (-Complex.I * φ₁ * n) +
        (C - C') * Complex.exp (Complex.I * φ₂ * n) +
        (D - D') * Complex.exp (-Complex.I * φ₂ * n) = 0 := by
    linear_combination heq n
  have hAB := binet_zero_coeff_pair h₁ h₂ hne hs₁ hzero
  have hzero' (n : ℤ) :
      (C - C') * Complex.exp (Complex.I * φ₂ * n) +
        (D - D') * Complex.exp (-Complex.I * φ₂ * n) +
        (A - A') * Complex.exp (Complex.I * φ₁ * n) +
        (B - B') * Complex.exp (-Complex.I * φ₁ * n) = 0 := by
    linear_combination hzero n
  have hCD := binet_zero_coeff_pair h₂ h₁ hne.symm hs₂ hzero'
  exact ⟨sub_eq_zero.mp hAB.1, sub_eq_zero.mp hAB.2,
    sub_eq_zero.mp hCD.1, sub_eq_zero.mp hCD.2⟩

/-- Existence and uniqueness of the complex Binet representation for fixed `φ₁, φ₂ : ℂ`
satisfying `2 * Complex.cos φ₁ = s₁`, `2 * Complex.cos φ₂ = s₂`, `s₁ ≠ s₂`, `s₁ ^ 2 ≠ 4`, and
`s₂ ^ 2 ≠ 4`. -/
theorem existsUnique_symmTetranacci_binet {φ₁ φ₂ s₁ s₂ : ℂ}
    (h₁ : 2 * Complex.cos φ₁ = s₁) (h₂ : 2 * Complex.cos φ₂ = s₂)
    (hne : s₁ ≠ s₂) (hs₁ : s₁ ^ 2 ≠ 4) (hs₂ : s₂ ^ 2 ≠ 4) {ξ : ℤ → ℂ}
    (hξ : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) ξ) :
    ∃! c : ℂ × ℂ × ℂ × ℂ, ∀ n : ℤ,
      ξ n =
        c.1 * Complex.exp (Complex.I * φ₁ * n) +
          c.2.1 * Complex.exp (-Complex.I * φ₁ * n) +
          c.2.2.1 * Complex.exp (Complex.I * φ₂ * n) +
          c.2.2.2 * Complex.exp (-Complex.I * φ₂ * n) := by
  have hsin1 : Complex.sin φ₁ ≠ 0 := sin_ne_zero_of_two_mul_cos_sq_ne_four h₁ hs₁
  have hsin2 : Complex.sin φ₂ ≠ 0 := sin_ne_zero_of_two_mul_cos_sq_ne_four h₂ hs₂
  let Δ₁ := Complex.exp (Complex.I * φ₁) - Complex.exp (-Complex.I * φ₁)
  let Δ₂ := Complex.exp (Complex.I * φ₂) - Complex.exp (-Complex.I * φ₂)
  have hΔ1 : Δ₁ ≠ 0 := sub_ne_zero.mpr (exp_ne_exp_neg_of_sin_ne_zero hsin1)
  have hΔ2 : Δ₂ ≠ 0 := sub_ne_zero.mpr (exp_ne_exp_neg_of_sin_ne_zero hsin2)
  have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
  let c₁ := ξ (-2) - s₁ * ξ (-1) + ξ 0
  let c₂ := ξ (-2) - s₂ * ξ (-1) + ξ 0
  let d₁ := ξ (-1) - s₂ * ξ 0 + ξ 1
  let d₂ := ξ (-1) - s₁ * ξ 0 + ξ 1
  let A := (-c₂ + d₁ * Complex.exp (Complex.I * φ₁)) / ((s₁ - s₂) * Δ₁)
  let B := (c₂ - d₁ * Complex.exp (-Complex.I * φ₁)) / ((s₁ - s₂) * Δ₁)
  let C := (c₁ - d₂ * Complex.exp (Complex.I * φ₂)) / ((s₁ - s₂) * Δ₂)
  let D := (-c₁ + d₂ * Complex.exp (-Complex.I * φ₂)) / ((s₁ - s₂) * Δ₂)
  have hexpr (n : ℤ) :
      ξ n =
        A * Complex.exp (Complex.I * φ₁ * n) + B * Complex.exp (-Complex.I * φ₁ * n) +
          C * Complex.exp (Complex.I * φ₂ * n) + D * Complex.exp (-Complex.I * φ₂ * n) := by
    have hcf := symmTetranacci_closedForm_of_ne hne hξ n
    rw [hcf, symmFibPoly_complex_eq_div h₁ hsin1 n, symmFibPoly_complex_eq_div h₂ hsin2 n,
      symmFibPoly_complex_eq_div h₁ hsin1 (n + 1), symmFibPoly_complex_eq_div h₂ hsin2 (n + 1)]
    have ep1 : Complex.exp (Complex.I * φ₁ * ((n + 1 : ℤ) : ℂ)) =
        Complex.exp (Complex.I * φ₁) * Complex.exp (Complex.I * φ₁ * n) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have en1 : Complex.exp (-Complex.I * φ₁ * ((n + 1 : ℤ) : ℂ)) =
        Complex.exp (-Complex.I * φ₁) * Complex.exp (-Complex.I * φ₁ * n) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have ep2 : Complex.exp (Complex.I * φ₂ * ((n + 1 : ℤ) : ℂ)) =
        Complex.exp (Complex.I * φ₂) * Complex.exp (Complex.I * φ₂ * n) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have en2 : Complex.exp (-Complex.I * φ₂ * ((n + 1 : ℤ) : ℂ)) =
        Complex.exp (-Complex.I * φ₂) * Complex.exp (-Complex.I * φ₂ * n) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [ep1, en1, ep2, en2]
    dsimp only [A, B, C, D, c₁, c₂, d₁, d₂, Δ₁, Δ₂]
    field_simp [hsub, hΔ1, hΔ2]
    ring
  refine ⟨(A, B, C, D), hexpr, fun c' hc' ↦ ?_⟩
  have hu := symmTetranacci_binet_unique h₁ h₂ hne hs₁ hs₂ fun n ↦ (hc' n).symm.trans (hexpr n)
  rcases c' with ⟨A', B', C', D'⟩
  dsimp only at hu
  rcases hu with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Over `ℂ`, whenever `s₁ ≠ s₂`, `s₁ ^ 2 ≠ 4`, and `s₂ ^ 2 ≠ 4`, every symmetric tetranacci
sequence `IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) ξ` admits a Binet representation in terms
of complex exponentials `exp (±I * φ₁ * n)` and `exp (±I * φ₂ * n)` with `2 * cos φ₁ = s₁` and
`2 * cos φ₂ = s₂`, and for fixed `φ₁, φ₂` the coefficients `(A, B, C, D)` are unique. -/
theorem exists_symmTetranacci_binet {s₁ s₂ : ℂ} (hne : s₁ ≠ s₂)
    (hs₁ : s₁ ^ 2 ≠ 4) (hs₂ : s₂ ^ 2 ≠ 4) {ξ : ℤ → ℂ}
    (hξ : IsSymmTetranacciSeq (s₁ + s₂) (s₁ * s₂ + 2) ξ) :
    ∃ φ₁ φ₂ : ℂ, 2 * Complex.cos φ₁ = s₁ ∧ 2 * Complex.cos φ₂ = s₂ ∧
      ∃! c : ℂ × ℂ × ℂ × ℂ, ∀ n : ℤ,
        ξ n =
          c.1 * Complex.exp (Complex.I * φ₁ * n) +
            c.2.1 * Complex.exp (-Complex.I * φ₁ * n) +
            c.2.2.1 * Complex.exp (Complex.I * φ₂ * n) +
            c.2.2.2 * Complex.exp (-Complex.I * φ₂ * n) := by
  obtain ⟨φ₁, hφ1⟩ := Complex.cos_surjective (s₁ / 2)
  obtain ⟨φ₂, hφ2⟩ := Complex.cos_surjective (s₂ / 2)
  have h1 : 2 * Complex.cos φ₁ = s₁ := by rw [hφ1]; ring
  have h2 : 2 * Complex.cos φ₂ = s₂ := by rw [hφ2]; ring
  exact ⟨φ₁, φ₂, h1, h2, existsUnique_symmTetranacci_binet h1 h2 hne hs₁ hs₂ hξ⟩

end ComplexBinet

/-! ### Concrete witnesses over `ℤ`, `ℚ`, and `ℂ` -/

section Witnesses

private lemma symmTetranacciSeq_eval_two {R : Type*} [CommRing R] (η ζ xm2 xm1 x0 x1 : R) :
    symmTetranacciSeq η ζ xm2 xm1 x0 x1 2 = η * x1 - ζ * x0 + η * xm1 - xm2 := by
  have hr := (isSymmTetranacciSeq_symmTetranacciSeq η ζ xm2 xm1 x0 x1).step_add (-2)
  have e4 : (-2 + 4 : ℤ) = 2 := by norm_num
  have e3 : (-2 + 3 : ℤ) = 1 := by norm_num
  have e2 : (-2 + 2 : ℤ) = 0 := by norm_num
  have e1 : (-2 + 1 : ℤ) = -1 := by norm_num
  rw [e4, e3, e2, e1, symmTetranacciSeq_one, symmTetranacciSeq_zero, symmTetranacciSeq_neg_one,
    symmTetranacciSeq_neg_two] at hr
  exact hr

private lemma symmTetranacciSeq_eval_three {R : Type*} [CommRing R] (η ζ xm2 xm1 x0 x1 : R) :
    symmTetranacciSeq η ζ xm2 xm1 x0 x1 3 =
      η * (η * x1 - ζ * x0 + η * xm1 - xm2) - ζ * x1 + η * x0 - xm1 := by
  have hr := (isSymmTetranacciSeq_symmTetranacciSeq η ζ xm2 xm1 x0 x1).step_add (-1)
  have e4 : (-1 + 4 : ℤ) = 3 := by norm_num
  have e3 : (-1 + 3 : ℤ) = 2 := by norm_num
  have e2 : (-1 + 2 : ℤ) = 1 := by norm_num
  have e1 : (-1 + 1 : ℤ) = 0 := by norm_num
  rw [e4, e3, e2, e1, symmTetranacciSeq_eval_two, symmTetranacciSeq_one, symmTetranacciSeq_zero,
    symmTetranacciSeq_neg_one] at hr
  exact hr

/-- Concrete integer witness for the distinct-root ring closed form (`s₁ = 3`, `s₂ = 1`,
`η = 4`, `ζ = 5`) on the sequence with initial values `(1, 0, 2, 5)`. -/
theorem witness_distinct_symmTetranacci_int :
    let ξ : ℤ → ℤ := symmTetranacciSeq 4 5 1 0 2 5
    IsSymmTetranacciSeq 4 5 ξ ∧
      ξ 2 = 9 ∧
      ξ 3 = 19 ∧
      ∀ n : ℤ,
        2 * ξ n =
          symmFibPoly ℤ 1 n * 3 - symmFibPoly ℤ 3 n * 3 +
            symmFibPoly ℤ 3 (n + 1) * 3 - symmFibPoly ℤ 1 (n + 1) * (-1) := by
  intro ξ
  have hξ : IsSymmTetranacciSeq (3 + 1 : ℤ) (3 * 1 + 2 : ℤ) ξ := by
    simpa only [show (3 + 1 : ℤ) = 4 by norm_num, show (3 * 1 + 2 : ℤ) = 5 by norm_num] using
      isSymmTetranacciSeq_symmTetranacciSeq (4 : ℤ) 5 1 0 2 5
  have h2 : ξ 2 = 9 := by
    dsimp only [ξ]
    rw [symmTetranacciSeq_eval_two]
    norm_num
  have h3 : ξ 3 = 19 := by
    dsimp only [ξ]
    rw [symmTetranacciSeq_eval_three]
    norm_num
  have hξ' : IsSymmTetranacciSeq 4 5 ξ := by
    rw [show (4 : ℤ) = 3 + 1 by norm_num, show (5 : ℤ) = 3 * 1 + 2 by norm_num]
    exact hξ
  refine ⟨hξ', h2, h3, fun n ↦ ?_⟩
  have hcf := mul_sub_eq_symmTetranacci_closedForm hξ n
  dsimp only [ξ] at hcf ⊢
  simp only [symmTetranacciSeq_one, symmTetranacciSeq_zero, symmTetranacciSeq_neg_one,
    symmTetranacciSeq_neg_two] at hcf
  rw [show (3 - 1 : ℤ) = 2 by norm_num] at hcf
  rw [hcf]
  ring

/-- Concrete rational witness for the distinct-root closed form (`s₁ = 3`, `s₂ = 1`,
`η = 4`, `ζ = 5`) on the nontrivial sequence with initial values `(1, 0, 2, 5)`. -/
theorem witness_distinct_symmTetranacci_rat :
    let ξ : ℤ → ℚ := symmTetranacciSeq 4 5 1 0 2 5
    IsSymmTetranacciSeq 4 5 ξ ∧
      ξ 2 = 9 ∧
      ξ 3 = 19 ∧
      ∀ n : ℤ,
        ξ n =
          (symmFibPoly ℚ 1 n * 3 - symmFibPoly ℚ 3 n * 3 +
            symmFibPoly ℚ 3 (n + 1) * 3 - symmFibPoly ℚ 1 (n + 1) * (-1)) / 2 := by
  intro ξ
  have hξ : IsSymmTetranacciSeq (3 + 1 : ℚ) (3 * 1 + 2 : ℚ) ξ := by
    simpa only [show (3 + 1 : ℚ) = 4 by norm_num, show (3 * 1 + 2 : ℚ) = 5 by norm_num] using
      isSymmTetranacciSeq_symmTetranacciSeq (4 : ℚ) 5 1 0 2 5
  have h2 : ξ 2 = 9 := by
    dsimp only [ξ]
    rw [symmTetranacciSeq_eval_two]
    norm_num
  have h3 : ξ 3 = 19 := by
    dsimp only [ξ]
    rw [symmTetranacciSeq_eval_three]
    norm_num
  have hξ' : IsSymmTetranacciSeq 4 5 ξ := by
    rw [show (4 : ℚ) = 3 + 1 by norm_num, show (5 : ℚ) = 3 * 1 + 2 by norm_num]
    exact hξ
  refine ⟨hξ', h2, h3, fun n ↦ ?_⟩
  have hcf := symmTetranacci_closedForm_of_ne (by norm_num : (3 : ℚ) ≠ 1) hξ n
  dsimp only [ξ] at hcf ⊢
  simp only [symmTetranacciSeq_one, symmTetranacciSeq_zero, symmTetranacciSeq_neg_one,
    symmTetranacciSeq_neg_two] at hcf
  rw [hcf]
  ring

/-- Concrete complex Binet witness (`s₁ = 1`, `s₂ = 0`, `φ₁ = π / 3`, `φ₂ = π / 2`,
`η = 1`, `ζ = 2`). -/
theorem witness_distinct_symmTetranacci_complex :
    let ξ : ℤ → ℂ := fun n ↦
      Complex.exp (Complex.I * (Real.pi / 3) * n) +
        Complex.exp (-Complex.I * (Real.pi / 2) * n)
    IsSymmTetranacciSeq 1 2 ξ ∧
      2 * Complex.cos (Real.pi / 3) = (1 : ℂ) ∧
      2 * Complex.cos (Real.pi / 2) = (0 : ℂ) ∧
      ξ 0 = 2 := by
  intro ξ
  have h1 : 2 * Complex.cos (Real.pi / 3) = (1 : ℂ) := by
    have hreal : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hcomplex : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, hreal]
    push_cast at hcomplex
    rw [hcomplex]
    ring
  have h2 : 2 * Complex.cos (Real.pi / 2) = (0 : ℂ) := by
    rw [Complex.cos_pi_div_two, mul_zero]
  have hseq := symmTetranacci_binet_isSymmTetranacciSeq h1 h2 1 0 0 1
  have hξ : IsSymmTetranacciSeq 1 2 ξ := by
    have hcoef : (1 + 0 : ℂ) = 1 ∧ (1 * 0 + 2 : ℂ) = 2 := by constructor <;> ring
    rw [hcoef.1, hcoef.2] at hseq
    simpa only [ξ, one_mul, zero_mul, add_zero] using hseq
  refine ⟨hξ, h1, h2, ?_⟩
  simp only [ξ, Int.cast_zero, mul_zero, Complex.exp_zero]
  norm_num

/-- Concrete rational witness for the degenerate non-parabolic closed form (`s = 3`, `s ^ 2 ≠ 4`,
`η = 6`, `ζ = 11`) on the nontrivial sequence with initial values `(0, 1, 2, 7)`. -/
theorem witness_degenerate_symmTetranacci_rat :
    let ξ : ℤ → ℚ := symmTetranacciSeq 6 11 0 1 2 7
    IsSymmTetranacciSeq 6 11 ξ ∧
      ξ 2 = 26 ∧
      ∀ n : ℤ,
        ξ n =
          (symmFibPoly ℚ 3 (n + 2) * ((n : ℚ) * 7 - 18 * ((n : ℚ) + 1)) +
            symmFibPoly ℚ 3 (n + 1) * (32 * ((n : ℚ) + 2)) +
            symmFibPoly ℚ 3 n * (-((n : ℚ) + 2) * 7 + 16 * ((n : ℚ) - 1)) +
            symmFibPoly ℚ 3 (n - 1) * (-9 * (n : ℚ))) / 5 := by
  intro ξ
  have hξ : IsSymmTetranacciSeq (2 * 3 : ℚ) (3 ^ 2 + 2 : ℚ) ξ := by
    simpa only [show (2 * 3 : ℚ) = 6 by norm_num, show (3 ^ 2 + 2 : ℚ) = 11 by norm_num] using
      isSymmTetranacciSeq_symmTetranacciSeq (6 : ℚ) 11 0 1 2 7
  have h2 : ξ 2 = 26 := by
    dsimp only [ξ]
    rw [symmTetranacciSeq_eval_two]
    norm_num
  have hξ' : IsSymmTetranacciSeq 6 11 ξ := by
    rw [show (6 : ℚ) = 2 * 3 by norm_num, show (11 : ℚ) = 3 ^ 2 + 2 by norm_num]
    exact hξ
  refine ⟨hξ', h2, fun n ↦ ?_⟩
  have hcf := symmTetranacci_closedForm_of_eq_of_sq_ne_four (by norm_num : (3 : ℚ) ^ 2 ≠ 4) hξ n
  dsimp only [ξ] at hcf ⊢
  simp only [symmTetranacciSeq_one, symmTetranacciSeq_zero, symmTetranacciSeq_neg_one,
    symmTetranacciSeq_neg_two] at hcf
  rw [hcf]
  ring

/-- Concrete rational witness for the doubly degenerate parabolic closed form with `s = 2`
(`η = 4`, `ζ = 6`) on the cubic sequence `ξ n = n ^ 3 + 1`. -/
theorem witness_parabolic_pos_symmTetranacci_rat :
    let ξ : ℤ → ℚ := fun n ↦ (n : ℚ) ^ 3 + 1
    IsSymmTetranacciSeq 4 6 ξ ∧
      ∀ n : ℤ,
        12 * ξ n =
          2 * (((n : ℚ) + 1) * ((n : ℚ) + 3) * symmFibPoly ℚ 2 (n + 2) +
            (n : ℚ) * ((n : ℚ) + 2) * (-2) * symmFibPoly ℚ 2 (n + 1) +
            ((n : ℚ) ^ 2 - 1) * 7 * symmFibPoly ℚ 2 n) := by
  intro ξ
  have hξ : IsSymmTetranacciSeq (2 * 2 : ℚ) (2 ^ 2 + 2 : ℚ) ξ := by
    rw [isSymmTetranacciSeq_iff]
    intro n
    simp only [ξ, Int.cast_add, Int.cast_ofNat, Int.cast_one]
    ring
  have hξ' : IsSymmTetranacciSeq 4 6 ξ := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, show (6 : ℚ) = 2 ^ 2 + 2 by norm_num]
    exact hξ
  refine ⟨hξ', fun n ↦ ?_⟩
  have hcf := twelve_mul_eq_symmTetranacci_closedForm (by norm_num : (2 : ℚ) ^ 2 = 4) hξ n
  have hvals : ξ 1 = 2 ∧ ξ 0 = 1 ∧ ξ (-1) = 0 ∧ ξ (-2) = -7 := by
    simp only [ξ]
    norm_num
  rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] at hcf
  rw [hcf]
  ring

/-- Concrete rational witness for the doubly degenerate parabolic closed form with `s = -2`
(`η = -4`, `ζ = 6`) on the alternating cubic sequence `ξ n = n.negOnePow * (n ^ 3 + 1)`. -/
theorem witness_parabolic_neg_symmTetranacci_rat :
    let ξ : ℤ → ℚ := fun n ↦ (n.negOnePow : ℚ) * ((n : ℚ) ^ 3 + 1)
    IsSymmTetranacciSeq (-4) 6 ξ ∧
      ∀ n : ℤ,
        ξ n =
          (-2) * (((n : ℚ) + 1) * ((n : ℚ) + 3) * symmFibPoly ℚ (-2) (n + 2) +
            (n : ℚ) * ((n : ℚ) + 2) * 2 * symmFibPoly ℚ (-2) (n + 1) +
            ((n : ℚ) ^ 2 - 1) * 7 * symmFibPoly ℚ (-2) n) / 12 := by
  intro ξ
  have hξ : IsSymmTetranacciSeq (2 * (-2) : ℚ) ((-2) ^ 2 + 2 : ℚ) ξ := by
    rw [isSymmTetranacciSeq_iff]
    intro n
    simp only [ξ]
    have e1 : (n + 1 : ℤ).negOnePow = -n.negOnePow := Int.negOnePow_succ n
    have e2 : (n + 2 : ℤ).negOnePow = n.negOnePow := by
      have : n + 2 = (n + 1) + 1 := by omega
      rw [this, Int.negOnePow_succ, e1, neg_neg]
    have e3 : (n + 3 : ℤ).negOnePow = -n.negOnePow := by
      have : n + 3 = (n + 2) + 1 := by omega
      rw [this, Int.negOnePow_succ, e2]
    have e4 : (n + 4 : ℤ).negOnePow = n.negOnePow := by
      have : n + 4 = (n + 3) + 1 := by omega
      rw [this, Int.negOnePow_succ, e3, neg_neg]
    simp only [e1, e2, e3, e4, Units.val_neg, Int.cast_neg, Int.cast_add, Int.cast_ofNat,
      Int.cast_one]
    ring
  have hξ' : IsSymmTetranacciSeq (-4) 6 ξ := by
    rw [show (-4 : ℚ) = 2 * (-2) by norm_num, show (6 : ℚ) = (-2) ^ 2 + 2 by norm_num]
    exact hξ
  have : NeZero (12 : ℚ) := ⟨by norm_num⟩
  refine ⟨hξ', fun n ↦ ?_⟩
  have hcf := symmTetranacci_closedForm_of_eq_of_sq_eq_four
    (by norm_num : (-2 : ℚ) ^ 2 = 4) hξ n
  have hvals : ξ 1 = -2 ∧ ξ 0 = 1 ∧ ξ (-1) = 0 ∧ ξ (-2) = -7 := by
    simp only [ξ]
    norm_num
  rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] at hcf
  rw [hcf]
  ring

end Witnesses

end LinearRecurrence
