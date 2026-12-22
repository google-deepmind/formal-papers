module

public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import Mathlib.Algebra.Polynomial.Basic

import PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros

/-!
# Associated Charlier Polynomials

This module defines the associated Charlier polynomials `Polynomial.assocCharlier a γ n` in
`K[X]` over an arbitrary field `K` via their shifted three-term recurrence
$$C_0(X; a, \gamma) = 1, \qquad C_1(X; a, \gamma) = a^{-1} (-X + \gamma + a),$$
$$a\, C_{n+2}(X; a, \gamma) = (-X + n + 1 + \gamma + a)\, C_{n+1}(X; a, \gamma)
  - (n + 1 + \gamma)\, C_n(X; a, \gamma),$$
establishes their low-degree formulas, functoriality under field homomorphisms, three-term
recurrences in `K[X]` and at pointwise evaluations (together with sequence uniqueness for `a ≠ 0`),
degree bounds, top-degree coefficient `(-a⁻¹) ^ n`, exact degree and nonvanishing for `a ≠ 0`,
and the `γ = 0` specialization recovering `Polynomial.charlierPoly K a n`.

## Main declarations

* `Polynomial.assocCharlier`, `Polynomial.assocCharlier_def`, `Polynomial.assocCharlier_zero`,
  `Polynomial.assocCharlier_one`, `Polynomial.assocCharlier_succ_succ`,
  `Polynomial.assocCharlier_two`, `Polynomial.assocCharlier_two_of_ne_zero`,
  `Polynomial.map_assocCharlier`: definition, low-degree expansions, and base-change functoriality.
* `Polynomial.assocCharlier_add_two`, `Polynomial.assocCharlier_succ_of_one_le`,
  `Polynomial.eval_assocCharlier_add_two`, `Polynomial.eval_assocCharlier_recurrence`,
  `Polynomial.eq_mul_eval_assocCharlier_of_recurrence`: shifted and unshifted three-term
  recurrences and uniqueness for `a ≠ 0`.
* `Polynomial.degree_assocCharlier_le`, `Polynomial.natDegree_assocCharlier_le`,
  `Polynomial.coeff_assocCharlier_self`, `Polynomial.degree_assocCharlier`,
  `Polynomial.natDegree_assocCharlier`, `Polynomial.leadingCoeff_assocCharlier`,
  `Polynomial.assocCharlier_ne_zero`: degree bounds, top-degree coefficient, exact degree, leading
  coefficient, and nonvanishing.
* `Polynomial.assocCharlier_zero_param`: specialization `assocCharlier a 0 n = charlierPoly K a n`
  for `a ≠ 0` over any field `K`.

## References

* Khalid Ahbli, *Closed-form expressions, generating function and Mehler-Heine type formula for
  the associated Meixner polynomials and some applications*, arXiv:2103.08367 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Nat

namespace Polynomial

/-! ### Section 1: Definition, Low Degrees, and Base Change -/

section Field

variable {K : Type*} [Field K]

/-- The `n`-th associated Charlier polynomial $C_n(X; a, \gamma) \in K[X]$ over a field `K` with
parameters `a γ : K`, defined by the shifted Charlier three-term recurrence. -/
def assocCharlier (a γ : K) : ℕ → K[X]
  | 0 => 1
  | 1 => C a⁻¹ * (-X + C (γ + a))
  | n + 2 =>
    C a⁻¹ * ((-X + C ((n : K) + 1 + γ + a)) * assocCharlier a γ (n + 1) -
      C ((n : K) + 1 + γ) * assocCharlier a γ n)

/-- Definitional case split of `Polynomial.assocCharlier`. -/
theorem assocCharlier_def (a γ : K) (n : ℕ) :
    assocCharlier a γ n =
      match n with
      | 0 => 1
      | 1 => C a⁻¹ * (-X + C (γ + a))
      | k + 2 =>
        C a⁻¹ * ((-X + C ((k : K) + 1 + γ + a)) * assocCharlier a γ (k + 1) -
          C ((k : K) + 1 + γ) * assocCharlier a γ k) := by
  rcases n with _ | _ | k <;> rfl

/-- The degree-`0` associated Charlier polynomial is `1`. -/
@[simp, grind =]
theorem assocCharlier_zero (a γ : K) : assocCharlier a γ 0 = 1 := by
  rfl

/-- The degree-`1` associated Charlier polynomial is `C a⁻¹ * (-X + C (γ + a))`. -/
theorem assocCharlier_one (a γ : K) : assocCharlier a γ 1 = C a⁻¹ * (-X + C (γ + a)) := by
  rfl

/-- Unconditional recursive step for `assocCharlier a γ (n + 2)`. -/
theorem assocCharlier_succ_succ (a γ : K) (n : ℕ) :
    assocCharlier a γ (n + 2) =
      C a⁻¹ * ((-X + C ((n : K) + 1 + γ + a)) * assocCharlier a γ (n + 1) -
        C ((n : K) + 1 + γ) * assocCharlier a γ n) := by
  rfl

/-- Expanded degree-`2` associated Charlier polynomial in `K[X]`. -/
theorem assocCharlier_two (a γ : K) :
    assocCharlier a γ 2 =
      C (a⁻¹ ^ 2 * (γ + a) * (1 + γ + a) - a⁻¹ * (1 + γ)) -
        C (a⁻¹ ^ 2 * (2 * γ + 2 * a + 1)) * X + C (a⁻¹ ^ 2) * X ^ 2 := by
  rw [assocCharlier_succ_succ, assocCharlier_one, assocCharlier_zero]
  simp only [Nat.cast_zero, zero_add, mul_one, map_add, map_sub, map_mul, map_pow, map_one,
    map_ofNat]
  ring

/-- Simplified degree-`2` associated Charlier polynomial when `a ≠ 0`. -/
theorem assocCharlier_two_of_ne_zero {a : K} (ha : a ≠ 0) (γ : K) :
    assocCharlier a γ 2 =
      C (1 + a⁻¹ * γ + a⁻¹ ^ 2 * γ * (1 + γ)) -
        C (2 * a⁻¹ + a⁻¹ ^ 2 * (2 * γ + 1)) * X + C (a⁻¹ ^ 2) * X ^ 2 := by
  rw [assocCharlier_two]
  have h0 : a⁻¹ ^ 2 * (γ + a) * (1 + γ + a) - a⁻¹ * (1 + γ) =
      1 + a⁻¹ * γ + a⁻¹ ^ 2 * γ * (1 + γ) := by
    field_simp [ha]
    ring
  have h1 : a⁻¹ ^ 2 * (2 * γ + 2 * a + 1) = 2 * a⁻¹ + a⁻¹ ^ 2 * (2 * γ + 1) := by
    field_simp [ha]
    ring
  rw [h0, h1]

end Field

/-- Functoriality of `assocCharlier` under field homomorphisms. -/
@[simp]
theorem map_assocCharlier {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (a γ : K) (n : ℕ) :
    (assocCharlier a γ n).map f = assocCharlier (f a) (f γ) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [assocCharlier_one, assocCharlier_one, Polynomial.map_mul, Polynomial.map_C, map_inv₀,
        Polynomial.map_add, Polynomial.map_neg, map_X, Polynomial.map_C, map_add]
    · rw [assocCharlier_succ_succ, assocCharlier_succ_succ, Polynomial.map_mul, Polynomial.map_C,
        map_inv₀, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_neg, map_X, Polynomial.map_C, Polynomial.map_C,
        ih (k + 1) (Nat.lt_succ_self (k + 1)),
        ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))]
      simp only [map_add, map_natCast, map_one]

/-! ### Section 2: Three-Term Recurrence and Sequence Uniqueness -/

section Recurrence

variable {K : Type*} [Field K]

/-- Three-term recurrence for associated Charlier polynomials in `K[X]` (`a ≠ 0`):
`C a * assocCharlier a γ (n + 2) - (-X + C ((n : K) + 1 + γ + a)) * assocCharlier a γ (n + 1)
  + C ((n : K) + 1 + γ) * assocCharlier a γ n = 0`. -/
theorem assocCharlier_add_two {a : K} (ha : a ≠ 0) (γ : K) (n : ℕ) :
    C a * assocCharlier a γ (n + 2) -
      (-X + C ((n : K) + 1 + γ + a)) * assocCharlier a γ (n + 1) +
      C ((n : K) + 1 + γ) * assocCharlier a γ n = 0 := by
  rw [assocCharlier_succ_succ, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  ring

/-- Three-term recurrence for `1 ≤ n` and `a ≠ 0`:
`C a * assocCharlier a γ (n + 1) - (-X + C ((n : K) + γ + a)) * assocCharlier a γ n
  + C ((n : K) + γ) * assocCharlier a γ (n - 1) = 0`. -/
theorem assocCharlier_succ_of_one_le {a : K} (ha : a ≠ 0) (γ : K) {n : ℕ} (hn : 1 ≤ n) :
    C a * assocCharlier a γ (n + 1) -
      (-X + C ((n : K) + γ + a)) * assocCharlier a γ n +
      C ((n : K) + γ) * assocCharlier a γ (n - 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using assocCharlier_add_two ha γ m

/-- Pointwise evaluation of the three-term recurrence `assocCharlier_add_two` at `x : K`. -/
theorem eval_assocCharlier_add_two {a : K} (ha : a ≠ 0) (γ x : K) (n : ℕ) :
    a * (assocCharlier a γ (n + 2)).eval x -
      (-x + ((n : K) + 1 + γ + a)) * (assocCharlier a γ (n + 1)).eval x +
      ((n : K) + 1 + γ) * (assocCharlier a γ n).eval x = 0 := by
  have h := congrArg (eval x) (assocCharlier_add_two ha γ n)
  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_zero] at h
  exact h

/-- Pointwise three-term recurrence for all `n : ℕ` (with the `n = 0` boundary term vanishing). -/
theorem eval_assocCharlier_recurrence {a : K} (ha : a ≠ 0) (γ x : K) (n : ℕ) :
    a * (assocCharlier a γ (n + 1)).eval x -
      (-x + (n : K) + γ + a) * (assocCharlier a γ n).eval x +
      (if n = 0 then 0 else ((n : K) + γ) * (assocCharlier a γ (n - 1)).eval x) = 0 := by
  cases n with
  | zero =>
    rw [Nat.zero_add, assocCharlier_one, assocCharlier_zero]
    simp only [Nat.cast_zero, add_zero, ↓reduceIte, eval_mul, eval_add, eval_neg, eval_C,
      eval_X, eval_one, mul_one]
    have ha_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    linear_combination (-x + γ + a) * ha_inv
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h := eval_assocCharlier_add_two ha γ x m
    push_cast
    linear_combination h

/-- Uniqueness for the three-term associated Charlier recurrence: for `a ≠ 0`, any sequence
`u : ℕ → K` satisfying the associated Charlier three-term recurrence equals
`n ↦ u 0 * (assocCharlier a γ n).eval x`. -/
theorem eq_mul_eval_assocCharlier_of_recurrence {a : K} (ha : a ≠ 0) (γ x : K) (u : ℕ → K)
    (hrec : ∀ n : ℕ,
      a * u (n + 1) - (-x + (n : K) + γ + a) * u n +
        (if n = 0 then 0 else ((n : K) + γ) * u (n - 1)) = 0)
    (n : ℕ) :
    u n = u 0 * (assocCharlier a γ n).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [assocCharlier_zero, eval_one, mul_one]
    | succ k =>
      have h1 := hrec k
      have h2 := eval_assocCharlier_recurrence ha γ x k
      cases k with
      | zero =>
        simp only [Nat.cast_zero, add_zero, ↓reduceIte] at h1 h2 ⊢
        rw [assocCharlier_zero, eval_one, mul_one] at h2
        have hmul : a * u 1 = a * (u 0 * (assocCharlier a γ 1).eval x) := by
          linear_combination h1 - u 0 * h2
        exact mul_left_cancel₀ ha hmul
      | succ m =>
        have ih_k := ih (m + 1) (Nat.lt_succ_self (m + 1))
        have ih_m := ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)))
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        rw [ih_k, ih_m] at h1
        have hmul : a * u (m + 1 + 1) = a * (u 0 * (assocCharlier a γ (m + 1 + 1)).eval x) := by
          linear_combination h1 - u 0 * h2
        exact mul_left_cancel₀ ha hmul

end Recurrence

/-! ### Section 3: Degree Bounds, Top Coefficient, and Charlier Specialization -/

section DegreeAndCharlier

variable {K : Type*} [Field K]

/-- The degree of `assocCharlier a γ n` is at most `n`. -/
theorem degree_assocCharlier_le (a γ : K) (n : ℕ) : (assocCharlier a γ n).degree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [assocCharlier_zero]
      exact degree_one_le
    · rw [assocCharlier_one]
      refine (degree_mul_le _ _).trans ?_
      have hdeg1 : (-X + C (γ + a)).degree ≤ 1 := by
        refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (by simp)))
        rw [degree_neg]
        exact degree_X_le
      exact (add_le_add degree_C_le hdeg1).trans (by simp)
    · rw [assocCharlier_succ_succ]
      have ih1 := ih (k + 1) (Nat.lt_succ_self (k + 1))
      have ih0 := ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))
      have hlin : (-X + C ((k : K) + 1 + γ + a)).degree ≤ 1 := by
        refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (by simp)))
        rw [degree_neg]
        exact degree_X_le
      have hterm1 : ((-X + C ((k : K) + 1 + γ + a)) * assocCharlier a γ (k + 1)).degree ≤
          ((k + 2 : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ?_
        have hle := add_le_add hlin ih1
        exact hle.trans (by norm_cast; omega)
      have hterm0 : (C ((k : K) + 1 + γ) * assocCharlier a γ k).degree ≤
          ((k + 2 : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ?_
        have hle := add_le_add (degree_C_le (a := (k : K) + 1 + γ)) ih0
        exact hle.trans (by norm_cast; omega)
      refine (degree_mul_le _ _).trans ?_
      have hdiff := (degree_sub_le _ _).trans (max_le hterm1 hterm0)
      exact (add_le_add degree_C_le hdiff).trans (by rw [zero_add])

/-- The `natDegree` of `assocCharlier a γ n` is at most `n`. -/
theorem natDegree_assocCharlier_le (a γ : K) (n : ℕ) : (assocCharlier a γ n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_assocCharlier_le a γ n)

/-- The `X ^ n`-coefficient of `assocCharlier a γ n` is `(-a⁻¹) ^ n`. -/
theorem coeff_assocCharlier_self (a γ : K) (n : ℕ) :
    (assocCharlier a γ n).coeff n = (-a⁻¹) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [assocCharlier_one, coeff_C_mul, coeff_add, coeff_neg, coeff_X_one, coeff_C]
      simp
    · rw [assocCharlier_succ_succ, coeff_C_mul, coeff_sub, coeff_C_mul]
      have hlow0 : (assocCharlier a γ k).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt ((natDegree_assocCharlier_le a γ k).trans_lt (by omega))
      have hlow1 : (assocCharlier a γ (k + 1)).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          ((natDegree_assocCharlier_le a γ (k + 1)).trans_lt (by omega))
      rw [hlow0, mul_zero, sub_zero, add_mul, neg_mul, coeff_add, coeff_neg, coeff_X_mul,
        coeff_C_mul, hlow1, mul_zero, add_zero, ih (k + 1) (Nat.lt_succ_self (k + 1)),
        pow_succ']
      ring

/-- For `a ≠ 0`, `assocCharlier a γ n` has exact degree `n`. -/
theorem degree_assocCharlier {a : K} (ha : a ≠ 0) (γ : K) (n : ℕ) :
    (assocCharlier a γ n).degree = n := by
  refine le_antisymm (degree_assocCharlier_le a γ n) (le_degree_of_ne_zero ?_)
  rw [coeff_assocCharlier_self]
  exact pow_ne_zero n (neg_ne_zero.mpr (inv_ne_zero ha))

/-- For `a ≠ 0`, `assocCharlier a γ n` has exact `natDegree` equal to `n`. -/
theorem natDegree_assocCharlier {a : K} (ha : a ≠ 0) (γ : K) (n : ℕ) :
    (assocCharlier a γ n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_assocCharlier ha γ n)

/-- For `a ≠ 0`, the leading coefficient of `assocCharlier a γ n` is `(-a⁻¹) ^ n`. -/
theorem leadingCoeff_assocCharlier {a : K} (ha : a ≠ 0) (γ : K) (n : ℕ) :
    (assocCharlier a γ n).leadingCoeff = (-a⁻¹) ^ n := by
  rw [leadingCoeff, natDegree_assocCharlier ha γ n, coeff_assocCharlier_self]

/-- For `a ≠ 0`, `assocCharlier a γ n` is nonzero. -/
theorem assocCharlier_ne_zero {a : K} (ha : a ≠ 0) (γ : K) (n : ℕ) :
    assocCharlier a γ n ≠ 0 := by
  intro h0
  have h := coeff_assocCharlier_self a γ n
  rw [h0, coeff_zero] at h
  exact pow_ne_zero n (neg_ne_zero.mpr (inv_ne_zero ha)) h.symm

/-- Specialization `γ = 0` recovers the classical Charlier polynomials (`a ≠ 0`) over any
field `K`: `assocCharlier a 0 n = charlierPoly K a n`. -/
theorem assocCharlier_zero_param {a : K} (ha : a ≠ 0) (n : ℕ) :
    assocCharlier a 0 n = charlierPoly K a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [assocCharlier_zero, charlierPoly_zero]
    · rw [assocCharlier_one, charlierPoly_one, zero_add]
      have ha_inv : C a⁻¹ * C a = 1 := by rw [← C_mul, inv_mul_cancel₀ ha, map_one]
      linear_combination (norm := ring) ha_inv
    · rw [assocCharlier_succ_succ, ih (k + 1) (Nat.lt_succ_self (k + 1)),
        ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))]
      have hrec := X_mul_charlierPoly_succ K ha k
      have ha_inv : C a⁻¹ * C a = 1 := by rw [← C_mul, inv_mul_cancel₀ ha, map_one]
      have hmul : C a * charlierPoly K a (k + 2) =
          (-X + C ((k : K) + 1 + 0 + a)) * charlierPoly K a (k + 1) -
            C ((k : K) + 1 + 0) * charlierPoly K a k := by
        simp only [add_zero]
        linear_combination hrec
      calc
        C a⁻¹ * ((-X + C ((k : K) + 1 + 0 + a)) * charlierPoly K a (k + 1) -
            C ((k : K) + 1 + 0) * charlierPoly K a k)
          = C a⁻¹ * (C a * charlierPoly K a (k + 2)) := by rw [hmul]
        _ = (C a⁻¹ * C a) * charlierPoly K a (k + 2) := by rw [mul_assoc]
        _ = charlierPoly K a (k + 2) := by rw [ha_inv, one_mul]

end DegreeAndCharlier

end Polynomial

end
