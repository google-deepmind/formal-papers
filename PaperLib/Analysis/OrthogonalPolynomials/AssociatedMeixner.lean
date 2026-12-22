module

public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerGenerating
public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczek
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Associated Meixner and Associated Meixner–Pollaczek Polynomials

This module defines and studies the associated Meixner polynomials `Polynomial.assocMeixner` over
any field `K` and the associated Meixner–Pollaczek polynomials `Polynomial.assocMeixnerPollaczek`
over `ℂ`, obtained by shifting the recurrence index `n ↦ n + γ` by a complex or field association
parameter `γ`.

For `assocMeixner β c γ n` in `K[X]`, we establish the defining three-term recurrence (both in
`K[X]` and pointwise, together with sequence uniqueness), degree bounds and exact degree/leading
coefficient formulas for `c ≠ 0` and `c ≠ 1`, base-change functoriality under field
homomorphisms, the `γ = 0` reduction to `Polynomial.meixner`, Pfaff reciprocity
`M_n(X; β, c, γ) = c^{-n} M_n(-β - X; β, c^{-1}, γ)`, and the explicit closed form at `c = 1`.
For `assocMeixnerPollaczek lam phi γ n` in `ℂ[X]`, we establish the defining three-term recurrence
and uniqueness, the `γ = 0` reduction to `Polynomial.meixnerPollaczek`, and the complex exponential
bridge relating `assocMeixnerPollaczek` to `assocMeixner` evaluated at `i * x - λ`.

## Main declarations

* `Polynomial.assocMeixner`, `Polynomial.assocMeixner_def`, `Polynomial.assocMeixner_zero`,
  `Polynomial.assocMeixner_one`, `Polynomial.assocMeixner_two`: definition and low-degree
  expansions.
* `Polynomial.assocMeixner_add_two`, `Polynomial.eval_assocMeixner_add_two`,
  `Polynomial.eval_assocMeixner_recurrence`, `Polynomial.eq_mul_eval_assocMeixner_of_recurrence`:
  polynomial and pointwise three-term recurrences and sequence uniqueness for `c ≠ 0`.
* `Polynomial.degree_assocMeixner_le`, `Polynomial.natDegree_assocMeixner_le`,
  `Polynomial.coeff_assocMeixner_self`, `Polynomial.degree_assocMeixner`,
  `Polynomial.natDegree_assocMeixner`, `Polynomial.leadingCoeff_assocMeixner`,
  `Polynomial.assocMeixner_ne_zero`, `Polynomial.map_assocMeixner`: degree, leading term, and
  field-homomorphism functoriality.
* `Polynomial.assocMeixner_zero_param`, `Polynomial.assocMeixner_reciprocity`,
  `Polynomial.C_sub_one_mul_assocMeixner_one_right`, `Polynomial.mul_eval_assocMeixner_one_right`,
  `Polynomial.assocMeixner_one_right`: specialization at `γ = 0`, reciprocity, and `c = 1`
  closed form.
* `Polynomial.assocMeixnerPollaczek`, `Polynomial.assocMeixnerPollaczek_def`,
  `Polynomial.assocMeixnerPollaczek_zero`, `Polynomial.assocMeixnerPollaczek_one`,
  `Polynomial.assocMeixnerPollaczek_two`: definition and low-degree expansions.
* `Polynomial.assocMeixnerPollaczek_add_two`, `Polynomial.eval_assocMeixnerPollaczek_add_two`,
  `Polynomial.eval_assocMeixnerPollaczek_recurrence`,
  `Polynomial.eq_mul_eval_assocMeixnerPollaczek_of_recurrence`,
  `Polynomial.assocMeixnerPollaczek_zero_param`,
  `Polynomial.eval_assocMeixnerPollaczek_eq_assocMeixner`: recurrences, `γ = 0` reduction, and
  bridge to `Polynomial.assocMeixner`.
* `Polynomial.assocMeixner_witness`, `Polynomial.assocMeixnerPollaczek_witness`: concrete
  non-vacuity witnesses.

## References

* Khalid Ahbli, *Closed-form expressions, generating function and Mehler-Heine type formula for
  the associated Meixner polynomials and some applications*, arXiv:2103.08367 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace Polynomial

/-! ### Private Helpers -/

private lemma one_sub_inv_ne_zero_of_ne_one {K : Type*} [Field K] {c : K} (hc : c ≠ 1) :
    1 - c⁻¹ ≠ 0 := by
  intro h
  apply hc
  have hinv : c⁻¹ = 1 := (sub_eq_zero.mp h).symm
  rw [← inv_inv c, hinv, inv_one]

private lemma exp_I_add_exp_neg_I_eq (phi : ℂ) :
    Complex.exp (Complex.I * phi) + Complex.exp (-Complex.I * phi) = 2 * Complex.cos phi := by
  have hcos := Complex.two_cos phi
  rw [show Complex.I * phi = phi * Complex.I by ring,
    show -Complex.I * phi = -phi * Complex.I by ring]
  exact hcos.symm

private lemma exp_I_sub_exp_neg_I_eq (phi : ℂ) :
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

/-! ### Part 1: Associated Meixner Polynomials -/

section Field

variable {K : Type*} [Field K]

/-- The `n`-th associated Meixner polynomial $M_n(X; \beta, c, \gamma) \in K[X]$ over any field
`K`, defined via the shifted Meixner three-term recurrence with association parameter `γ`. -/
def assocMeixner (β c γ : K) : ℕ → K[X]
  | 0 => 1
  | 1 => C c⁻¹ * (C (c - 1) * X + C ((c + 1) * γ + β * c))
  | n + 2 =>
    C c⁻¹ *
      ((C (c - 1) * X + C ((c + 1) * ((n : K) + 1 + γ) + β * c)) *
          assocMeixner β c γ (n + 1) -
        C (((n : K) + 1 + γ) * ((n : K) + γ + β)) * assocMeixner β c γ n)

/-- Definitional case split of `Polynomial.assocMeixner`. -/
theorem assocMeixner_def (β c γ : K) (n : ℕ) :
    assocMeixner β c γ n =
      match n with
      | 0 => 1
      | 1 => C c⁻¹ * (C (c - 1) * X + C ((c + 1) * γ + β * c))
      | k + 2 =>
        C c⁻¹ *
          ((C (c - 1) * X + C ((c + 1) * ((k : K) + 1 + γ) + β * c)) *
              assocMeixner β c γ (k + 1) -
            C (((k : K) + 1 + γ) * ((k : K) + γ + β)) * assocMeixner β c γ k) := by
  rcases n with _ | _ | k <;> rfl

/-- The degree-`0` associated Meixner polynomial is `1`. -/
@[simp, grind =]
theorem assocMeixner_zero (β c γ : K) : assocMeixner β c γ 0 = 1 := by rfl

/-- The degree-`1` associated Meixner polynomial. -/
theorem assocMeixner_one (β c γ : K) :
    assocMeixner β c γ 1 = C c⁻¹ * (C (c - 1) * X + C ((c + 1) * γ + β * c)) := by rfl

/-- Explicit quadratic expansion of `assocMeixner β c γ 2`. -/
theorem assocMeixner_two (β c γ : K) :
    assocMeixner β c γ 2 =
      C (c⁻¹ ^ 2 * (((c + 1) * (1 + γ) + β * c) * ((c + 1) * γ + β * c)) -
          c⁻¹ * ((1 + γ) * (γ + β))) +
        C (c⁻¹ ^ 2 * (c - 1) * ((c + 1) * (2 * γ + 1) + 2 * β * c)) * X +
        C ((c⁻¹ * (c - 1)) ^ 2) * X ^ 2 := by
  rw [assocMeixner_def]
  simp only [Nat.cast_zero, zero_add, assocMeixner_one, assocMeixner_zero, mul_one]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

/-- Three-term recurrence for `assocMeixner` in `K[X]` when `c ≠ 0`. -/
theorem assocMeixner_add_two (β : K) {c : K} (hc : c ≠ 0) (γ : K) (n : ℕ) :
    C c * assocMeixner β c γ (n + 2) -
      (C (c - 1) * X + C ((c + 1) * ((n : K) + 1 + γ) + β * c)) *
        assocMeixner β c γ (n + 1) +
      C (((n : K) + 1 + γ) * ((n : K) + γ + β)) * assocMeixner β c γ n = 0 := by
  rw [assocMeixner_def β c γ (n + 2)]
  dsimp only
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  ring

/-- Pointwise evaluation of `assocMeixner_add_two` at `z : K`. -/
theorem eval_assocMeixner_add_two (β : K) {c : K} (hc : c ≠ 0) (γ z : K) (n : ℕ) :
    c * (assocMeixner β c γ (n + 2)).eval z -
      ((c - 1) * z + (c + 1) * ((n : K) + 1 + γ) + β * c) *
        (assocMeixner β c γ (n + 1)).eval z +
      ((n : K) + 1 + γ) * ((n : K) + γ + β) * (assocMeixner β c γ n).eval z = 0 := by
  have h := congrArg (eval z) (assocMeixner_add_two β hc γ n)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h
  linear_combination h

/-- Pointwise three-term recurrence for `assocMeixner` across all `n : ℕ` when `c ≠ 0`. -/
theorem eval_assocMeixner_recurrence (β : K) {c : K} (hc : c ≠ 0) (γ z : K) (n : ℕ) :
    c * (assocMeixner β c γ (n + 1)).eval z -
      ((c - 1) * z + (c + 1) * ((n : K) + γ) + β * c) *
        (assocMeixner β c γ n).eval z +
      (if n = 0 then 0
       else ((n : K) + γ) * ((n : K) + γ + β - 1) *
         (assocMeixner β c γ (n - 1)).eval z) = 0 := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, ↓reduceIte, add_zero, assocMeixner_zero,
      assocMeixner_one, eval_mul, eval_add, eval_C, eval_X, eval_one, mul_one]
    have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    linear_combination (((c - 1) * z + (c + 1) * γ + β * c)) * hci
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := eval_assocMeixner_add_two β hc γ z m
    push_cast
    linear_combination h

/-- Uniqueness for the associated Meixner three-term recurrence: for `c ≠ 0`, any sequence
`u : ℕ → K` satisfying the shifted Meixner recurrence equals
`n ↦ u 0 * (assocMeixner β c γ n).eval z`. -/
theorem eq_mul_eval_assocMeixner_of_recurrence (β : K) {c : K} (hc : c ≠ 0) (γ z : K)
    (u : ℕ → K)
    (hrec : ∀ n : ℕ,
      c * u (n + 1) - ((c - 1) * z + (c + 1) * ((n : K) + γ) + β * c) * u n +
        (if n = 0 then 0
         else ((n : K) + γ) * ((n : K) + γ + β - 1) * u (n - 1)) = 0)
    (n : ℕ) :
    u n = u 0 * (assocMeixner β c γ n).eval z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [assocMeixner_zero, eval_one, mul_one]
    | succ k =>
      have h1 := hrec k
      have h2 := eval_assocMeixner_recurrence β hc γ z k
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_add, ↓reduceIte, add_zero, assocMeixner_zero, eval_one,
          mul_one] at h1 h2 ⊢
        have hmul : c * u 1 = c * (u 0 * (assocMeixner β c γ 1).eval z) := by
          linear_combination h1 - u 0 * h2
        exact mul_left_cancel₀ hc hmul
      | succ m =>
        have ih_k := ih (m + 1) (Nat.lt_succ_self (m + 1))
        have ih_m := ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)))
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        rw [ih_k, ih_m] at h1
        have hmul : c * u (m + 1 + 1) =
            c * (u 0 * (assocMeixner β c γ (m + 1 + 1)).eval z) := by
          linear_combination h1 - u 0 * h2
        exact mul_left_cancel₀ hc hmul

private lemma assocMeixner_linear_degree_le (a b : K) :
    (C a * X + C b).degree ≤ (1 : WithBot ℕ) :=
  (degree_add_le _ _).trans
    (max_le ((degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp)))
      (degree_C_le.trans (by decide)))

/-- The degree of `assocMeixner β c γ n` is at most `n`. -/
theorem degree_assocMeixner_le (β c γ : K) (n : ℕ) :
    (assocMeixner β c γ n).degree ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [assocMeixner_one]
      exact (degree_mul_le _ _).trans
        ((add_le_add degree_C_le (assocMeixner_linear_degree_le _ _)).trans (by simp))
    | k + 2 =>
      rw [assocMeixner_def]
      dsimp only
      have h1 : ((C (c - 1) * X + C ((c + 1) * ((k : K) + 1 + γ) + β * c)) *
          assocMeixner β c γ (k + 1)).degree ≤ ((k + 2 : ℕ) : WithBot ℕ) := by
        have hih := ih (k + 1) (by omega)
        refine (degree_mul_le _ _).trans
          ((add_le_add (assocMeixner_linear_degree_le _ _) hih).trans ?_)
        norm_cast
        omega
      have h2 : (C (((k : K) + 1 + γ) * ((k : K) + γ + β)) *
          assocMeixner β c γ k).degree ≤ ((k + 2 : ℕ) : WithBot ℕ) := by
        have hih := ih k (by omega)
        refine (degree_mul_le _ _).trans ((add_le_add degree_C_le hih).trans ?_)
        rw [zero_add]
        exact_mod_cast Nat.le_add_right k 2
      exact (degree_mul_le _ _).trans
        ((add_le_add degree_C_le (degree_sub_le_of_le h1 h2)).trans (by simp))

/-- The `natDegree` of `assocMeixner β c γ n` is at most `n`. -/
theorem natDegree_assocMeixner_le (β c γ : K) (n : ℕ) :
    (assocMeixner β c γ n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_assocMeixner_le β c γ n)

/-- When `c ≠ 0`, the `X ^ n`-coefficient of `assocMeixner β c γ n` is `(1 - c⁻¹) ^ n`. -/
theorem coeff_assocMeixner_self (β : K) {c : K} (hc : c ≠ 0) (γ : K) (n : ℕ) :
    (assocMeixner β c γ n).coeff n = (1 - c⁻¹) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [assocMeixner_one, coeff_C_mul, coeff_add, coeff_C_mul, coeff_X_one, coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.one_ne_zero), mul_one, add_zero, pow_one,
        mul_sub, mul_one, inv_mul_cancel₀ hc]
    | k + 2 =>
      rw [assocMeixner_def]
      dsimp only
      have hk_zero : (C (((k : K) + 1 + γ) * ((k : K) + γ + β)) *
          assocMeixner β c γ k).coeff (k + 2) = 0 := by
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_assocMeixner_le β c γ k) (by omega)), mul_zero]
      have hk1_zero : (assocMeixner β c γ (k + 1)).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_assocMeixner_le β c γ (k + 1)) (by omega))
      rw [coeff_C_mul, coeff_sub, hk_zero, sub_zero, add_mul, mul_assoc, coeff_add,
        coeff_C_mul, coeff_X_mul, coeff_C_mul, hk1_zero, mul_zero, add_zero,
        ih (k + 1) (by omega), pow_succ']
      have hci : c⁻¹ * (c - 1) = 1 - c⁻¹ := by
        rw [mul_sub, mul_one, inv_mul_cancel₀ hc]
      linear_combination (1 - c⁻¹) ^ (k + 1) * hci

/-- For `c ≠ 0` and `c ≠ 1`, `assocMeixner β c γ n` has exact degree `n`. -/
theorem degree_assocMeixner (β : K) {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (γ : K) (n : ℕ) :
    (assocMeixner β c γ n).degree = n := by
  refine le_antisymm (degree_assocMeixner_le β c γ n) (le_degree_of_ne_zero ?_)
  rw [coeff_assocMeixner_self β hc0 γ n]
  exact pow_ne_zero n (one_sub_inv_ne_zero_of_ne_one hc1)

/-- For `c ≠ 0` and `c ≠ 1`, `assocMeixner β c γ n` has exact `natDegree` equal to `n`. -/
theorem natDegree_assocMeixner (β : K) {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (γ : K) (n : ℕ) :
    (assocMeixner β c γ n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_assocMeixner β hc0 hc1 γ n)

/-- For `c ≠ 0` and `c ≠ 1`, the leading coefficient of `assocMeixner β c γ n` is
`(1 - c⁻¹) ^ n`. -/
theorem leadingCoeff_assocMeixner (β : K) {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (γ : K) (n : ℕ) :
    (assocMeixner β c γ n).leadingCoeff = (1 - c⁻¹) ^ n := by
  rw [leadingCoeff, natDegree_assocMeixner β hc0 hc1 γ n, coeff_assocMeixner_self β hc0 γ n]

/-- For `c ≠ 0` and `c ≠ 1`, `assocMeixner β c γ n` is nonzero. -/
theorem assocMeixner_ne_zero (β : K) {c : K} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (γ : K) (n : ℕ) :
    assocMeixner β c γ n ≠ 0 := by
  intro h0
  have h := coeff_assocMeixner_self β hc0 γ n
  rw [h0, coeff_zero] at h
  exact pow_ne_zero n (one_sub_inv_ne_zero_of_ne_one hc1) h.symm

private lemma assocMeixner_reciprocity_linear (β : K) {c : K} (hc : c ≠ 0) (t : K) :
    C c⁻¹ * (C (c - 1) * X + C ((c + 1) * t + β * c)) =
      C (c⁻¹ - 1) * (-C β - X) + C ((c⁻¹ + 1) * t + β * c⁻¹) := by
  have hX : c⁻¹ * (c - 1) = -(c⁻¹ - 1) := by
    rw [mul_sub, mul_one, inv_mul_cancel₀ hc]
    ring
  have hC : c⁻¹ * ((c + 1) * t + β * c) = (c⁻¹ - 1) * -β + ((c⁻¹ + 1) * t + β * c⁻¹) := by
    have hc1 : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
    calc c⁻¹ * ((c + 1) * t + β * c)
        = (c⁻¹ * c + c⁻¹) * t + β * (c⁻¹ * c) := by ring
      _ = (1 + c⁻¹) * t + β := by rw [hc1]; ring
      _ = (c⁻¹ - 1) * -β + ((c⁻¹ + 1) * t + β * c⁻¹) := by ring
  calc C c⁻¹ * (C (c - 1) * X + C ((c + 1) * t + β * c))
      = C (c⁻¹ * (c - 1)) * X + C (c⁻¹ * ((c + 1) * t + β * c)) := by
        simp only [mul_add, ← mul_assoc, ← map_mul]
    _ = C (-(c⁻¹ - 1)) * X + C ((c⁻¹ - 1) * -β + ((c⁻¹ + 1) * t + β * c⁻¹)) := by
        rw [hX, hC]
    _ = C (c⁻¹ - 1) * (-C β - X) + C ((c⁻¹ + 1) * t + β * c⁻¹) := by
        simp only [map_add, map_sub, map_mul, map_neg]
        ring

/-- Pfaff reciprocity for associated Meixner polynomials (`c ≠ 0`):
`M_n(X; β, c, γ) = c⁻¹ ^ n * M_n(-β - X; β, c⁻¹, γ)` in `K[X]`. -/
theorem assocMeixner_reciprocity (β : K) {c : K} (hc : c ≠ 0) (γ : K) (n : ℕ) :
    assocMeixner β c γ n = C (c⁻¹ ^ n) * (assocMeixner β c⁻¹ γ n).comp (-C β - X) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [assocMeixner_one, assocMeixner_one, inv_inv, pow_one, mul_comp, C_comp, add_comp,
        mul_comp, C_comp, X_comp, C_comp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one,
        one_mul]
      exact assocMeixner_reciprocity_linear β hc γ
    | k + 2 =>
      rw [assocMeixner_def β c γ (k + 2), assocMeixner_def β c⁻¹ γ (k + 2)]
      dsimp only
      rw [inv_inv, mul_comp, C_comp, sub_comp, mul_comp, add_comp, mul_comp, C_comp, X_comp,
        C_comp, mul_comp, C_comp, ih (k + 1) (by omega), ih k (by omega)]
      have hCpow : C (c⁻¹ ^ (k + 2)) * C c = C (c⁻¹ ^ (k + 1)) := by
        rw [← map_mul, pow_succ, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      have hCpow0 : C c⁻¹ * C (c⁻¹ ^ k) = C (c⁻¹ ^ (k + 1)) := by
        rw [← map_mul, ← pow_succ']
      have hlin := assocMeixner_reciprocity_linear β hc ((k : K) + 1 + γ)
      calc C c⁻¹ *
            ((C (c - 1) * X + C ((c + 1) * ((k : K) + 1 + γ) + β * c)) *
                (C (c⁻¹ ^ (k + 1)) * (assocMeixner β c⁻¹ γ (k + 1)).comp (-C β - X)) -
              C (((k : K) + 1 + γ) * ((k : K) + γ + β)) *
                (C (c⁻¹ ^ k) * (assocMeixner β c⁻¹ γ k).comp (-C β - X)))
          = C (c⁻¹ ^ (k + 1)) *
                (C c⁻¹ * (C (c - 1) * X + C ((c + 1) * ((k : K) + 1 + γ) + β * c))) *
                (assocMeixner β c⁻¹ γ (k + 1)).comp (-C β - X) -
              (C c⁻¹ * C (c⁻¹ ^ k)) * C (((k : K) + 1 + γ) * ((k : K) + γ + β)) *
                (assocMeixner β c⁻¹ γ k).comp (-C β - X) := by ring
        _ = (C (c⁻¹ ^ (k + 2)) * C c) *
                (C (c⁻¹ - 1) * (-C β - X) + C ((c⁻¹ + 1) * ((k : K) + 1 + γ) + β * c⁻¹)) *
                (assocMeixner β c⁻¹ γ (k + 1)).comp (-C β - X) -
              (C (c⁻¹ ^ (k + 2)) * C c) * C (((k : K) + 1 + γ) * ((k : K) + γ + β)) *
                (assocMeixner β c⁻¹ γ k).comp (-C β - X) := by
            rw [hlin, hCpow, hCpow0]
        _ = C (c⁻¹ ^ (k + 2)) *
              (C c *
                ((C (c⁻¹ - 1) * (-C β - X) + C ((c⁻¹ + 1) * ((k : K) + 1 + γ) + β * c⁻¹)) *
                    (assocMeixner β c⁻¹ γ (k + 1)).comp (-C β - X) -
                  C (((k : K) + 1 + γ) * ((k : K) + γ + β)) *
                    (assocMeixner β c⁻¹ γ k).comp (-C β - X))) := by ring

/-- Unconditional closed form for `(β - 1) * assocMeixner β 1 γ n` at `c = 1` over any field
`K`. -/
theorem C_sub_one_mul_assocMeixner_one_right (β γ : K) (n : ℕ) :
    C (β - 1) * assocMeixner β 1 γ n =
      C ((ascPochhammer K (n + 1)).eval (γ + β - 1) - (ascPochhammer K (n + 1)).eval γ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [assocMeixner_zero, mul_one, zero_add, ascPochhammer_one, eval_X]
      congr 1
      ring
    | 1 =>
      rw [assocMeixner_one]
      have h2a : (ascPochhammer K 2).eval (γ + β - 1) = (γ + β - 1) * (γ + β) := by
        rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
        ring
      have h2b : (ascPochhammer K 2).eval γ = γ * (γ + 1) := by
        rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
        ring
      simp only [inv_one, map_one, one_mul, sub_self, map_zero, zero_mul, zero_add, h2a, h2b]
      rw [← map_mul]
      congr 1
      ring
    | k + 2 =>
      rw [assocMeixner_def]
      dsimp only
      simp only [inv_one, map_one, one_mul, sub_self, map_zero, zero_mul, zero_add]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hA1 : (ascPochhammer K (k + 2)).eval (γ + β - 1) =
          (ascPochhammer K (k + 1)).eval (γ + β - 1) * ((k : K) + γ + β) := by
        rw [ascPochhammer_succ_eval]
        congr 1
        push_cast
        ring
      have hA2 : (ascPochhammer K (k + 3)).eval (γ + β - 1) =
          (ascPochhammer K (k + 2)).eval (γ + β - 1) * ((k : K) + 1 + γ + β) := by
        rw [ascPochhammer_succ_eval]
        congr 1
        push_cast
        ring
      have hB1 : (ascPochhammer K (k + 2)).eval γ =
          (ascPochhammer K (k + 1)).eval γ * ((k : K) + 1 + γ) := by
        rw [ascPochhammer_succ_eval]
        congr 1
        push_cast
        ring
      have hB2 : (ascPochhammer K (k + 3)).eval γ =
          (ascPochhammer K (k + 2)).eval γ * ((k : K) + 2 + γ) := by
        rw [ascPochhammer_succ_eval]
        congr 1
        push_cast
        ring
      calc C (β - 1) *
            (C ((1 + 1) * ((k : K) + 1 + γ) + β * 1) * assocMeixner β 1 γ (k + 1) -
              C (((k : K) + 1 + γ) * ((k : K) + γ + β)) * assocMeixner β 1 γ k)
          = C ((1 + 1) * ((k : K) + 1 + γ) + β * 1) * (C (β - 1) * assocMeixner β 1 γ (k + 1)) -
              C (((k : K) + 1 + γ) * ((k : K) + γ + β)) * (C (β - 1) * assocMeixner β 1 γ k) := by
            ring
        _ = C ((1 + 1) * ((k : K) + 1 + γ) + β * 1) *
                C ((ascPochhammer K (k + 2)).eval (γ + β - 1) -
                  (ascPochhammer K (k + 2)).eval γ) -
              C (((k : K) + 1 + γ) * ((k : K) + γ + β)) *
                C ((ascPochhammer K (k + 1)).eval (γ + β - 1) -
                  (ascPochhammer K (k + 1)).eval γ) := by
            rw [ih1, ih0]
        _ = C ((ascPochhammer K (k + 3)).eval (γ + β - 1) - (ascPochhammer K (k + 3)).eval γ) := by
            rw [← map_mul, ← map_mul, ← map_sub]
            congr 1
            rw [hA2, hB2, hA1, hB1]
            ring

/-- Unconditional pointwise product identity for `assocMeixner β 1 γ n` at `c = 1`. -/
theorem mul_eval_assocMeixner_one_right (β γ x : K) (n : ℕ) :
    (β - 1) * (assocMeixner β 1 γ n).eval x =
      (ascPochhammer K (n + 1)).eval (γ + β - 1) - (ascPochhammer K (n + 1)).eval γ := by
  have h := congrArg (eval x) (C_sub_one_mul_assocMeixner_one_right β γ n)
  simpa only [eval_mul, eval_C] using h

/-- Explicit closed form for `assocMeixner β 1 γ n` when `β - 1 ≠ 0`. -/
theorem assocMeixner_one_right {β : K} (hβ : β - 1 ≠ 0) (γ : K) (n : ℕ) :
    assocMeixner β 1 γ n =
      C (((ascPochhammer K (n + 1)).eval (γ + β - 1) -
        (ascPochhammer K (n + 1)).eval γ) / (β - 1)) := by
  have h := C_sub_one_mul_assocMeixner_one_right β γ n
  have hC : (C (β - 1) : K[X]) ≠ 0 := by rwa [Ne, C_eq_zero]
  apply mul_left_cancel₀ hC
  rw [h, ← map_mul, mul_div_cancel₀ _ hβ]

end Field

/-- Functoriality of `assocMeixner` under field homomorphisms. -/
@[simp]
theorem map_assocMeixner {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (β c γ : K) (n : ℕ) :
    (assocMeixner β c γ n).map f = assocMeixner (f β) (f c) (f γ) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [assocMeixner_one, assocMeixner_one]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, map_X]
      simp only [map_inv₀, map_sub, map_add, map_one, map_mul]
    | k + 2 =>
      rw [assocMeixner_def β c γ (k + 2), assocMeixner_def (f β) (f c) (f γ) (k + 2)]
      dsimp only
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C,
        map_X, ih (k + 1) (by omega), ih k (by omega)]
      simp only [map_inv₀, map_sub, map_add, map_one, map_mul, map_natCast]

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Specialization of `assocMeixner β c γ n` at `γ = 0` recovers `meixner β c n` when
`c ≠ 0` over a field of characteristic zero. -/
theorem assocMeixner_zero_param (β : K) {c : K} (hc : c ≠ 0) (n : ℕ) :
    assocMeixner β c 0 n = meixner β c n := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  refine Polynomial.funext fun z ↦ ?_
  have h := eq_mul_eval_assocMeixner_of_recurrence β hc 0 z (fun m ↦ (meixner β c m).eval z)
    (fun m ↦ by simpa using eval_meixner_recurrence β hc z m) n
  simpa using h.symm

end CharZero

/-! ### Part 2: Associated Meixner–Pollaczek Polynomials -/

section AssocMeixnerPollaczek

/-- The `n`-th associated Meixner–Pollaczek polynomial $P_n^{(\lambda)}(X; \phi, \gamma) \in
\mathbb{C}[X]$, defined via the shifted Meixner–Pollaczek three-term recurrence with association
parameter `γ`. -/
def assocMeixnerPollaczek (lam phi γ : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => C ((γ + 1)⁻¹) * (C 2 * (C (Complex.sin phi) * X + C ((γ + lam) * Complex.cos phi)))
  | n + 2 =>
    C (((n : ℂ) + γ + 2)⁻¹) *
      (C 2 * (C (Complex.sin phi) * X + C (((n : ℂ) + 1 + γ + lam) * Complex.cos phi)) *
          assocMeixnerPollaczek lam phi γ (n + 1) -
        C ((n : ℂ) + γ + 2 * lam) * assocMeixnerPollaczek lam phi γ n)

/-- Definitional case split of `Polynomial.assocMeixnerPollaczek`. -/
theorem assocMeixnerPollaczek_def (lam phi γ : ℂ) (n : ℕ) :
    assocMeixnerPollaczek lam phi γ n =
      match n with
      | 0 => 1
      | 1 => C ((γ + 1)⁻¹) * (C 2 * (C (Complex.sin phi) * X + C ((γ + lam) * Complex.cos phi)))
      | k + 2 =>
        C (((k : ℂ) + γ + 2)⁻¹) *
          (C 2 * (C (Complex.sin phi) * X + C (((k : ℂ) + 1 + γ + lam) * Complex.cos phi)) *
              assocMeixnerPollaczek lam phi γ (k + 1) -
            C ((k : ℂ) + γ + 2 * lam) * assocMeixnerPollaczek lam phi γ k) := by
  rcases n with _ | _ | k <;> rfl

/-- The degree-`0` associated Meixner–Pollaczek polynomial is `1`. -/
@[simp, grind =]
theorem assocMeixnerPollaczek_zero (lam phi γ : ℂ) :
    assocMeixnerPollaczek lam phi γ 0 = 1 := by rfl

/-- The degree-`1` associated Meixner–Pollaczek polynomial. -/
theorem assocMeixnerPollaczek_one (lam phi γ : ℂ) :
    assocMeixnerPollaczek lam phi γ 1 =
      C ((γ + 1)⁻¹) * (C 2 * (C (Complex.sin phi) * X + C ((γ + lam) * Complex.cos phi))) := by
  rfl

/-- Explicit quadratic expansion of `assocMeixnerPollaczek lam phi γ 2`. -/
theorem assocMeixnerPollaczek_two (lam phi γ : ℂ) :
    assocMeixnerPollaczek lam phi γ 2 =
      C ((γ + 2)⁻¹ *
          (4 * (γ + 1)⁻¹ * (γ + lam) * (1 + γ + lam) * Complex.cos phi ^ 2 -
            (γ + 2 * lam))) +
        C (4 * (γ + 2)⁻¹ * (γ + 1)⁻¹ * (2 * γ + 2 * lam + 1) *
            Complex.sin phi * Complex.cos phi) * X +
        C (4 * (γ + 2)⁻¹ * (γ + 1)⁻¹ * Complex.sin phi ^ 2) * X ^ 2 := by
  rw [assocMeixnerPollaczek_def]
  simp only [Nat.cast_zero, zero_add, assocMeixnerPollaczek_one, assocMeixnerPollaczek_zero,
    mul_one]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Three-term recurrence for `assocMeixnerPollaczek` in `ℂ[X]` when `γ + n + 2 ≠ 0`. -/
theorem assocMeixnerPollaczek_add_two (lam phi γ : ℂ) (n : ℕ)
    (hγ : γ + (n : ℂ) + 2 ≠ 0) :
    C ((n : ℂ) + γ + 2) * assocMeixnerPollaczek lam phi γ (n + 2) -
      C 2 * (C (Complex.sin phi) * X + C (((n : ℂ) + 1 + γ + lam) * Complex.cos phi)) *
        assocMeixnerPollaczek lam phi γ (n + 1) +
      C ((n : ℂ) + γ + 2 * lam) * assocMeixnerPollaczek lam phi γ n = 0 := by
  have hne : (n : ℂ) + γ + 2 ≠ 0 := fun heq ↦ hγ (by linear_combination heq)
  rw [assocMeixnerPollaczek_def lam phi γ (n + 2)]
  dsimp only
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
  ring

/-- Pointwise evaluation of `assocMeixnerPollaczek_add_two` at `z : ℂ`. -/
theorem eval_assocMeixnerPollaczek_add_two (lam phi γ z : ℂ) (n : ℕ)
    (hγ : γ + (n : ℂ) + 2 ≠ 0) :
    ((n : ℂ) + γ + 2) * (assocMeixnerPollaczek lam phi γ (n + 2)).eval z -
      2 * (z * Complex.sin phi + ((n : ℂ) + 1 + γ + lam) * Complex.cos phi) *
        (assocMeixnerPollaczek lam phi γ (n + 1)).eval z +
      ((n : ℂ) + γ + 2 * lam) * (assocMeixnerPollaczek lam phi γ n).eval z = 0 := by
  have h := congrArg (eval z) (assocMeixnerPollaczek_add_two lam phi γ n hγ)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h
  linear_combination h

/-- Pointwise three-term recurrence for `assocMeixnerPollaczek` across all `n : ℕ` whenever
`γ + k + 1 ≠ 0` for all `k : ℕ`. -/
theorem eval_assocMeixnerPollaczek_recurrence (lam phi γ z : ℂ)
    (hγ : ∀ k : ℕ, γ + (k : ℂ) + 1 ≠ 0) (n : ℕ) :
    ((n : ℂ) + γ + 1) * (assocMeixnerPollaczek lam phi γ (n + 1)).eval z -
      2 * (z * Complex.sin phi + ((n : ℂ) + γ + lam) * Complex.cos phi) *
        (assocMeixnerPollaczek lam phi γ n).eval z +
      (if n = 0 then 0
       else ((n : ℂ) + γ + 2 * lam - 1) *
         (assocMeixnerPollaczek lam phi γ (n - 1)).eval z) = 0 := by
  cases n with
  | zero =>
    have h0 : γ + 1 ≠ 0 := by simpa using hγ 0
    simp only [Nat.cast_zero, zero_add, ↓reduceIte, add_zero, assocMeixnerPollaczek_zero,
      assocMeixnerPollaczek_one, eval_mul, eval_add, eval_C, eval_X, eval_one, mul_one]
    have hinv : (γ + 1) * (γ + 1)⁻¹ = 1 := mul_inv_cancel₀ h0
    linear_combination 2 * (z * Complex.sin phi + (γ + lam) * Complex.cos phi) * hinv
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hne : γ + (m : ℂ) + 2 ≠ 0 :=
      fun heq ↦ hγ (m + 1) (by push_cast; linear_combination heq)
    have h := eval_assocMeixnerPollaczek_add_two lam phi γ z m hne
    push_cast
    linear_combination h

/-- Uniqueness for the associated Meixner–Pollaczek three-term recurrence whenever
`γ + k + 1 ≠ 0` for all `k : ℕ`. -/
theorem eq_mul_eval_assocMeixnerPollaczek_of_recurrence (lam phi γ z : ℂ)
    (hγ : ∀ k : ℕ, γ + (k : ℂ) + 1 ≠ 0) (u : ℕ → ℂ)
    (hrec : ∀ n : ℕ,
      ((n : ℂ) + γ + 1) * u (n + 1) -
        2 * (z * Complex.sin phi + ((n : ℂ) + γ + lam) * Complex.cos phi) * u n +
        (if n = 0 then 0 else ((n : ℂ) + γ + 2 * lam - 1) * u (n - 1)) = 0)
    (n : ℕ) :
    u n = u 0 * (assocMeixnerPollaczek lam phi γ n).eval z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [assocMeixnerPollaczek_zero, eval_one, mul_one]
    | succ k =>
      have hkne : ((k : ℂ) + γ + 1) ≠ 0 := fun heq ↦ hγ k (by linear_combination heq)
      have h1 := hrec k
      have h2 := eval_assocMeixnerPollaczek_recurrence lam phi γ z hγ k
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_add, ↓reduceIte, add_zero, assocMeixnerPollaczek_zero,
          eval_one, mul_one] at h1 h2 ⊢
        have hmul : (γ + 1) * u 1 =
            (γ + 1) * (u 0 * (assocMeixnerPollaczek lam phi γ 1).eval z) := by
          linear_combination h1 - u 0 * h2
        exact mul_left_cancel₀ (by simpa using hγ 0) hmul
      | succ m =>
        have ih_k := ih (m + 1) (Nat.lt_succ_self (m + 1))
        have ih_m := ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)))
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        rw [ih_k, ih_m] at h1
        have hmul : (((m + 1 : ℕ) : ℂ) + γ + 1) * u (m + 1 + 1) =
            (((m + 1 : ℕ) : ℂ) + γ + 1) *
              (u 0 * (assocMeixnerPollaczek lam phi γ (m + 1 + 1)).eval z) := by
          linear_combination h1 - u 0 * h2
        exact mul_left_cancel₀ hkne hmul

/-- Specialization of `assocMeixnerPollaczek lam phi γ n` at `γ = 0` recovers
`meixnerPollaczek lam phi n`. -/
theorem assocMeixnerPollaczek_zero_param (lam phi : ℂ) (n : ℕ) :
    assocMeixnerPollaczek lam phi 0 n = meixnerPollaczek lam phi n := by
  refine Polynomial.funext fun z ↦ ?_
  have hγ : ∀ k : ℕ, (0 : ℂ) + (k : ℂ) + 1 ≠ 0 := fun k ↦ by
    have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact_mod_cast this.ne'
  have h := eq_mul_eval_assocMeixnerPollaczek_of_recurrence lam phi 0 z hγ
    (fun m ↦ (meixnerPollaczek lam phi m).eval z)
    (fun m ↦ by simpa using eval_meixnerPollaczek_recurrence lam phi z m) n
  simpa using h.symm

/-- Bridge identity expressing `assocMeixnerPollaczek` as an evaluated `assocMeixner` polynomial
whenever `γ + k + 1 ≠ 0` for all `k < n`. -/
theorem eval_assocMeixnerPollaczek_eq_assocMeixner (lam phi x γ : ℂ) (n : ℕ)
    (hγ : ∀ k < n, γ + (k : ℂ) + 1 ≠ 0) :
    (assocMeixnerPollaczek lam phi γ n).eval x =
      (Complex.exp (-Complex.I * (n : ℂ) * phi) / (ascPochhammer ℂ n).eval (γ + 1)) *
        (assocMeixner (2 * lam) (Complex.exp (-2 * Complex.I * phi)) γ n).eval
          (Complex.I * x - lam) := by
  set e : ℂ := Complex.exp (Complex.I * phi)
  set c : ℂ := Complex.exp (-2 * Complex.I * phi)
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have he_inv : Complex.exp (-Complex.I * phi) = e⁻¹ := by
    dsimp only [e]
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hc_eq : c = e⁻¹ ^ 2 := by
    dsimp only [c, e]
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hexp_pow : ∀ m : ℕ, Complex.exp (-Complex.I * (m : ℂ) * phi) = e⁻¹ ^ m := by
    intro m
    dsimp only [e]
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]
    congr 1
    ring
  have hcos : 2 * Complex.cos phi = e + e⁻¹ := by
    rw [← he_inv]
    exact (exp_I_add_exp_neg_I_eq phi).symm
  have hsin : 2 * Complex.I * Complex.sin phi = e - e⁻¹ := by
    rw [← he_inv]
    exact (exp_I_sub_exp_neg_I_eq phi).symm
  have hsin' : 2 * Complex.sin phi = -Complex.I * (e - e⁻¹) := by
    rw [← hsin]
    ring_nf
    rw [Complex.I_sq]
    ring
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have h0 : γ + 1 ≠ 0 := by simpa using hγ 0 Nat.zero_lt_one
      rw [assocMeixnerPollaczek_one, assocMeixner_one]
      simp only [eval_mul, eval_C, eval_add, eval_X, Nat.cast_one, mul_one,
        ascPochhammer_one, hc_eq]
      have halg :
          e⁻¹ * (e⁻¹ ^ 2)⁻¹ *
              ((e⁻¹ ^ 2 - 1) * (Complex.I * x - lam) + (e⁻¹ ^ 2 + 1) * γ + 2 * lam * e⁻¹ ^ 2) =
            2 * (Complex.sin phi * x + (γ + lam) * Complex.cos phi) := by
        have hcomb :
            2 * (Complex.sin phi * x + (γ + lam) * Complex.cos phi) =
              x * (2 * Complex.sin phi) + (γ + lam) * (2 * Complex.cos phi) := by ring
        rw [hcomb, hsin', hcos]
        field_simp [he]
        ring_nf
      calc (γ + 1)⁻¹ * (2 * (Complex.sin phi * x + (γ + lam) * Complex.cos phi))
          = (γ + 1)⁻¹ * (e⁻¹ * (e⁻¹ ^ 2)⁻¹ *
              ((e⁻¹ ^ 2 - 1) * (Complex.I * x - lam) + (e⁻¹ ^ 2 + 1) * γ +
                2 * lam * e⁻¹ ^ 2)) := by rw [halg]
        _ = Complex.exp (-Complex.I * phi) / (γ + 1) * ((e⁻¹ ^ 2)⁻¹ *
              ((e⁻¹ ^ 2 - 1) * (Complex.I * x - lam) + ((e⁻¹ ^ 2 + 1) * γ +
                2 * lam * e⁻¹ ^ 2))) := by
            rw [he_inv]
            ring
    | k + 2 =>
      have hk : γ + (k : ℂ) + 1 ≠ 0 :=
        fun heq ↦ hγ k (by omega) (by linear_combination heq)
      have hk1 : γ + (k : ℂ) + 2 ≠ 0 :=
        fun heq ↦ hγ (k + 1) (by omega) (by push_cast; linear_combination heq)
      have hk_poch : (ascPochhammer ℂ k).eval (γ + 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨j, hj, h0⟩
        exact hγ j (by omega) (by linear_combination h0)
      have hk1_poch : (ascPochhammer ℂ (k + 1)).eval (γ + 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨j, hj, h0⟩
        exact hγ j (by omega) (by linear_combination h0)
      have ih1 := ih (k + 1) (by omega) (fun j hj ↦ hγ j (by omega))
      have ih0 := ih k (by omega) (fun j hj ↦ hγ j (by omega))
      have hp1 : (assocMeixnerPollaczek lam phi γ (k + 1)).eval x =
          (e⁻¹ ^ (k + 1) / (ascPochhammer ℂ (k + 1)).eval (γ + 1)) *
            (assocMeixner (2 * lam) c γ (k + 1)).eval (Complex.I * x - lam) := by
        simpa only [hexp_pow (k + 1), c] using ih1
      have hp0 : (assocMeixnerPollaczek lam phi γ k).eval x =
          (e⁻¹ ^ k / (ascPochhammer ℂ k).eval (γ + 1)) *
            (assocMeixner (2 * lam) c γ k).eval (Complex.I * x - lam) := by
        simpa only [hexp_pow k, c] using ih0
      have hrecP := eval_assocMeixnerPollaczek_add_two lam phi γ x k hk1
      have hrecM := eval_assocMeixner_add_two (2 * lam) hc γ (Complex.I * x - lam) k
      have hpoch1 : (ascPochhammer ℂ (k + 1)).eval (γ + 1) =
          (ascPochhammer ℂ k).eval (γ + 1) * ((k : ℂ) + 1 + γ) := by
        rw [ascPochhammer_succ_eval]
        congr 1
        ring
      have hpoch2 : (ascPochhammer ℂ (k + 2)).eval (γ + 1) =
          (ascPochhammer ℂ (k + 1)).eval (γ + 1) * ((k : ℂ) + γ + 2) := by
        rw [ascPochhammer_succ_eval]
        congr 1
        push_cast
        ring
      have hstep1 :
          2 * (x * Complex.sin phi + ((k : ℂ) + 1 + γ + lam) * Complex.cos phi) * e⁻¹ =
            ((c - 1) * (Complex.I * x - lam) + (c + 1) * ((k : ℂ) + 1 + γ) +
              (2 * lam) * c) := by
        have hcomb :
            2 * (x * Complex.sin phi + ((k : ℂ) + 1 + γ + lam) * Complex.cos phi) =
              x * (2 * Complex.sin phi) + ((k : ℂ) + 1 + γ + lam) * (2 * Complex.cos phi) := by
          ring
        rw [hcomb, hsin', hcos, hc_eq]
        field_simp [he]
        ring_nf
      have hek : e⁻¹ ^ (k + 2) = e⁻¹ ^ k * (e⁻¹) ^ 2 := by ring
      have hek1 : e⁻¹ ^ (k + 1) = e⁻¹ ^ k * e⁻¹ := by ring
      have hcomb_eq :
          ((k : ℂ) + γ + 2) * (assocMeixnerPollaczek lam phi γ (k + 2)).eval x =
            ((k : ℂ) + γ + 2) *
              ((Complex.exp (-Complex.I * ((k + 2 : ℕ) : ℂ) * phi) /
                (ascPochhammer ℂ (k + 2)).eval (γ + 1)) *
                (assocMeixner (2 * lam) c γ (k + 2)).eval (Complex.I * x - lam)) := by
        rw [hexp_pow (k + 2), hpoch2, hek, ← hc_eq]
        have hk2_ne : (k : ℂ) + γ + 2 ≠ 0 := fun heq ↦ hk1 (by linear_combination heq)
        have hterm1 :
            2 * (x * Complex.sin phi + ((k : ℂ) + 1 + γ + lam) * Complex.cos phi) *
                (assocMeixnerPollaczek lam phi γ (k + 1)).eval x -
              ((k : ℂ) + γ + 2 * lam) * (assocMeixnerPollaczek lam phi γ k).eval x =
            (e⁻¹ ^ k / (ascPochhammer ℂ (k + 1)).eval (γ + 1)) *
              (c * (assocMeixner (2 * lam) c γ (k + 2)).eval (Complex.I * x - lam)) := by
          rw [hp1, hp0, hek1, hpoch1]
          have hk1_ne : (k : ℂ) + 1 + γ ≠ 0 := fun heq ↦ hk (by linear_combination heq)
          have hlhs_simp :
              2 * (x * Complex.sin phi + ((k : ℂ) + 1 + γ + lam) * Complex.cos phi) *
                  (e⁻¹ ^ k * e⁻¹ / ((ascPochhammer ℂ k).eval (γ + 1) * ((k : ℂ) + 1 + γ)) *
                    (assocMeixner (2 * lam) c γ (k + 1)).eval (Complex.I * x - lam)) -
                ((k : ℂ) + γ + 2 * lam) *
                  (e⁻¹ ^ k / (ascPochhammer ℂ k).eval (γ + 1) *
                    (assocMeixner (2 * lam) c γ k).eval (Complex.I * x - lam)) =
              (e⁻¹ ^ k / ((ascPochhammer ℂ k).eval (γ + 1) * ((k : ℂ) + 1 + γ))) *
                (((c - 1) * (Complex.I * x - lam) + (c + 1) * ((k : ℂ) + 1 + γ) +
                    2 * lam * c) *
                  (assocMeixner (2 * lam) c γ (k + 1)).eval (Complex.I * x - lam) -
                  ((k : ℂ) + 1 + γ) * ((k : ℂ) + γ + 2 * lam) *
                    (assocMeixner (2 * lam) c γ k).eval (Complex.I * x - lam)) := by
            rw [← hstep1]
            field_simp [hk_poch, hk1_ne]
          rw [hlhs_simp]
          congr 1
          linear_combination -hrecM
        have hP : ((k : ℂ) + γ + 2) * (assocMeixnerPollaczek lam phi γ (k + 2)).eval x =
            (e⁻¹ ^ k / (ascPochhammer ℂ (k + 1)).eval (γ + 1)) *
              (c * (assocMeixner (2 * lam) c γ (k + 2)).eval (Complex.I * x - lam)) := by
          linear_combination hrecP + hterm1
        rw [hP]
        field_simp [hk1_poch, hk2_ne]
      exact mul_left_cancel₀ (fun heq ↦ hk1 (by linear_combination heq)) hcomb_eq

end AssocMeixnerPollaczek

/-! ### Part 3: Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for `assocMeixner` over `ℚ` at `β = 2`, `c = 3`, `γ = 1`
(degrees `0`, `1`, `2`, exact `natDegree = 2`, three-term recurrence, and `c = 1` closed form). -/
theorem assocMeixner_witness :
    assocMeixner (2 : ℚ) 3 1 1 = C (10 / 3) + C (2 / 3) * X ∧
      assocMeixner (2 : ℚ) 3 1 2 = C (122 / 9) + C (16 / 3) * X + C (4 / 9) * X ^ 2 ∧
      (assocMeixner (2 : ℚ) 3 1 2).natDegree = 2 ∧
      (assocMeixner (2 : ℚ) 3 1 2).eval 3 = 302 / 9 ∧
      assocMeixner (2 : ℚ) 1 1 2 = C 18 ∧
      (3 : ℚ) * (assocMeixner 2 3 1 2).eval 3 -
        ((3 - 1) * 3 + (3 + 1) * ((0 : ℚ) + 1 + 1) + 2 * 3) *
          (assocMeixner 2 3 1 1).eval 3 +
        ((0 : ℚ) + 1 + 1) * ((0 : ℚ) + 1 + 2) * (assocMeixner 2 3 1 0).eval 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [assocMeixner_one]
    simp only [mul_add, ← mul_assoc, ← map_mul]
    norm_num
    ring
  · rw [assocMeixner_two]
    norm_num
  · exact natDegree_assocMeixner 2 (by norm_num) (by norm_num) 1 2
  · rw [assocMeixner_two]
    norm_num
  · rw [assocMeixner_one_right (β := (2 : ℚ)) (by norm_num) 1 2]
    have hp1 : (ascPochhammer ℚ 3).eval ((1 : ℚ) + 2 - 1) = 24 := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
      norm_num
    have hp2 : (ascPochhammer ℚ 3).eval (1 : ℚ) = 6 := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
      norm_num
    rw [hp1, hp2]
    norm_num
  · exact eval_assocMeixner_add_two (2 : ℚ) (by norm_num) 1 3 0

/-- Concrete non-vacuity witness for `assocMeixnerPollaczek` at `λ = 1`, `φ = π / 2`, `γ = 1`
(degrees `1` and `2`, `γ = 0` specialization, and bridge evaluation against `assocMeixner`). -/
theorem assocMeixnerPollaczek_witness :
    assocMeixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1 1 = X ∧
      assocMeixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1 2 = C (2 / 3 : ℂ) * X ^ 2 - 1 ∧
      assocMeixnerPollaczek 1 ((Real.pi : ℂ) / 2) 0 1 = C 2 * X ∧
      (assocMeixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1 2).eval 1 = -(1 / 3 : ℂ) ∧
      (assocMeixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1 2).eval 1 =
        (Complex.exp (-Complex.I * 2 * ((Real.pi : ℂ) / 2)) /
          (ascPochhammer ℂ 2).eval (1 + 1)) *
          (assocMeixner 2 (Complex.exp (-2 * Complex.I * ((Real.pi : ℂ) / 2))) 1 2).eval
            (Complex.I * 1 - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [assocMeixnerPollaczek_one, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp only [mul_zero, C_0, add_zero, C_1, one_mul, ← mul_assoc, ← map_mul]
    norm_num
  · rw [assocMeixnerPollaczek_two, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    norm_num
    ring
  · rw [assocMeixnerPollaczek_zero_param, meixnerPollaczek_one, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    simp
  · rw [assocMeixnerPollaczek_two, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    norm_num
  · simpa using eval_assocMeixnerPollaczek_eq_assocMeixner 1 ((Real.pi : ℂ) / 2) 1 1 2
      (fun k hk ↦ by
        have : (0 : ℝ) < 1 + (k : ℝ) + 1 := by positivity
        exact_mod_cast this.ne')

end Polynomial

end
