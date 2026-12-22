module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Associated Laguerre Polynomials

This module establishes the three-term recurrence for the classical generalized Laguerre polynomials
`Polynomial.genLaguerre K α n` over any characteristic-zero field `K` and defines and develops the
associated Laguerre polynomials `Polynomial.assocLaguerre α γ n` in `K[X]` over an arbitrary
field `K` via their shifted three-term recurrence
$$L_0^{(\alpha)}(X; \gamma) = 1, \qquad
  L_1^{(\alpha)}(X; \gamma) = (\gamma + 1)^{-1} (2\gamma + \alpha + 1 - X),$$
$$(\gamma + n + 2)\, L_{n+2}^{(\alpha)}(X; \gamma)
  = \bigl(2(n + 1 + \gamma) + \alpha + 1 - X\bigr)\, L_{n+1}^{(\alpha)}(X; \gamma)
  - (n + 1 + \gamma + \alpha)\, L_n^{(\alpha)}(X; \gamma).$$

It provides the defining low-degree expansions, field-homomorphism functoriality, polynomial and
pointwise three-term recurrences (together with sequence uniqueness when `γ + k + 1 ≠ 0` for all
`k : ℕ`), degree bounds, exact top-degree coefficient `(-1)^n / (γ + 1)_n`, exact degree and
nonvanishing, and the `γ = 0` specialization recovering `Polynomial.genLaguerre K α n`.

## Main declarations

* `Polynomial.genLaguerre_add_two`: three-term recurrence for `Polynomial.genLaguerre K α n`.
* `Polynomial.assocLaguerre`, `Polynomial.assocLaguerre_def`, `Polynomial.assocLaguerre_zero`,
  `Polynomial.assocLaguerre_one`, `Polynomial.assocLaguerre_succ_succ`,
  `Polynomial.assocLaguerre_two`, `Polynomial.map_assocLaguerre`: definition, low-degree
  expansions, and base-change functoriality.
* `Polynomial.assocLaguerre_add_two`, `Polynomial.eval_assocLaguerre_add_two`,
  `Polynomial.eval_assocLaguerre_recurrence`, `Polynomial.eq_mul_eval_assocLaguerre_of_recurrence`:
  polynomial and pointwise three-term recurrences and sequence uniqueness.
* `Polynomial.degree_assocLaguerre_le`, `Polynomial.natDegree_assocLaguerre_le`,
  `Polynomial.coeff_assocLaguerre_self`, `Polynomial.degree_assocLaguerre`,
  `Polynomial.natDegree_assocLaguerre`, `Polynomial.leadingCoeff_assocLaguerre`,
  `Polynomial.assocLaguerre_ne_zero`: degree bounds, top-degree coefficient, exact degree, leading
  coefficient, and nonvanishing.
* `Polynomial.assocLaguerre_zero_param`: specialization `assocLaguerre α 0 n = genLaguerre K α n`
  over any characteristic-zero field `K`.

## References

* Khalid Ahbli, *Closed-form expressions, generating function and Mehler-Heine type formula for
  the associated Meixner polynomials and some applications*, arXiv:2103.08367 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Nat

namespace Polynomial

/-! ### Section 1: Generalized Laguerre Three-Term Recurrence -/

section GenLaguerreRecurrence

private lemma ring_choose_succ_mul_eq {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    ((m : K) + 1) * Ring.choose r (m + 1) = (r - m) * Ring.choose r m := by
  have h := Ring.choose_smul_choose r (show m ≤ m + 1 from Nat.le_succ m)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  linear_combination h

private lemma ring_choose_succ_left_mul_eq {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    ((m : K) + 1) * Ring.choose (r + 1) (m + 1) = (r + 1) * Ring.choose r m := by
  have h := Ring.choose_add_smul_choose r m 1
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at h
  simpa using h

/-- Three-term recurrence for classical generalized Laguerre polynomials in `K[X]` over any
characteristic-zero field `K`:
`C (n + 2) * L_{n+2}^{(α)} - (C (2 * n + α + 3) - X) * L_{n+1}^{(α)}
  + C (n + α + 1) * L_n^{(α)} = 0`. -/
theorem genLaguerre_add_two {K : Type*} [Field K] [CharZero K] (α : K) (n : ℕ) :
    C ((n : K) + 2) * genLaguerre K α (n + 2) -
      (C (2 * (n : K) + α + 3) - X) * genLaguerre K α (n + 1) +
      C ((n : K) + α + 1) * genLaguerre K α n = 0 := by
  ext k
  rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_zero]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, sub_zero, coeff_genLaguerre, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    have h1 := ring_choose_succ_left_mul_eq (α + (n : K) + 1) (n + 1)
    have h2 := ring_choose_succ_left_mul_eq (α + (n : K)) n
    have hcast1 : ((n + 1 : ℕ) : K) + 1 = (n : K) + 2 := by push_cast; ring
    have hcast2 : α + ((n + 2 : ℕ) : K) = α + (n : K) + 1 + 1 := by push_cast; ring
    have hcast3 : α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 := by push_cast; ring
    rw [hcast1, show n + 1 + 1 = n + 2 from rfl] at h1
    rw [hcast2, hcast3]
    linear_combination h1 - h2
  | succ m =>
    rw [coeff_X_mul, coeff_genLaguerre, coeff_genLaguerre, coeff_genLaguerre, coeff_genLaguerre]
    by_cases hm : m + 1 ≤ n
    · have hm1 : m + 1 ≤ n + 1 := by omega
      have hm2 : m + 1 ≤ n + 2 := by omega
      have hm0 : m ≤ n + 1 := by omega
      rw [ite_eq_left hm, ite_eq_left hm1, ite_eq_left hm2, ite_eq_left hm0]
      set j := n - (m + 1)
      have hj2 : n + 1 - (m + 1) = j + 1 := by omega
      have hj3 : n + 2 - (m + 1) = j + 2 := by omega
      have hj4 : n + 1 - m = j + 2 := by omega
      have hj_cast : (j : K) = (n : K) - m - 1 := by
        rw [Nat.cast_sub hm]
        push_cast
        ring
      have hpas := Ring.choose_succ_succ (α + (n : K) + 1) (j + 1)
      have hmul := ring_choose_succ_mul_eq (α + (n : K) + 1) (j + 1)
      have hleft := ring_choose_succ_left_mul_eq (α + (n : K)) j
      push_cast at hmul hpas
      rw [hj_cast] at hmul hleft
      have hm_ne : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [hj2, hj3, hj4, pow_succ, Nat.factorial_succ]
      rw [show α + ((n + 2 : ℕ) : K) = α + (n : K) + 1 + 1 by push_cast; ring,
        show α + ((n + 1 : ℕ) : K) = α + (n : K) + 1 by push_cast; ring]
      push_cast
      field_simp
      linear_combination -((-1 : K) ^ m) * (((n : K) + 2) * hpas + hmul - hleft)
    · by_cases hm1 : m + 1 ≤ n + 1
      · have hmn : m = n := by omega
        subst hmn
        have hm2 : m + 1 ≤ m + 2 := by omega
        rw [ite_eq_right hm, ite_eq_left hm1, ite_eq_left hm2, ite_eq_left (Nat.le_succ m)]
        have hs1 : m + 2 - (m + 1) = 1 := by omega
        have hs2 : m + 1 - m = 1 := by omega
        rw [hs1, hs2, Nat.sub_self, Ring.choose_zero_right, Ring.choose_one_right,
          Ring.choose_one_right]
        simp only [mul_one, mul_zero, add_zero]
        have hm_ne : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        rw [pow_succ, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      · by_cases hm2 : m + 1 ≤ n + 2
        · have hmn : m = n + 1 := by omega
          subst hmn
          rw [ite_eq_right hm, ite_eq_right hm1, ite_eq_left hm2, ite_eq_left le_rfl]
          simp only [Nat.sub_self, Ring.choose_zero_right, mul_one, mul_zero, zero_sub,
            add_zero]
          have hm_ne : ((n + 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
          have hfac : ((n + 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
          rw [pow_succ, Nat.factorial_succ]
          push_cast at hm_ne ⊢
          field_simp
          ring
        · have hm0 : ¬ m ≤ n + 1 := by omega
          rw [ite_eq_right hm, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm0]
          simp

end GenLaguerreRecurrence

/-! ### Section 2: Definition, Low Degrees, and Base Change -/

section Field

variable {K : Type*} [Field K]

/-- The `n`-th associated Laguerre polynomial $L_n^{(\alpha)}(X; \gamma) \in K[X]$ over a
field `K` with parameters `α γ : K`, defined by the shifted Laguerre three-term recurrence. -/
def assocLaguerre (α γ : K) : ℕ → K[X]
  | 0 => 1
  | 1 => C ((γ + 1)⁻¹) * (C (2 * γ + α + 1) - X)
  | n + 2 =>
    C (((n : K) + γ + 2)⁻¹) *
      ((C (2 * ((n : K) + 1 + γ) + α + 1) - X) * assocLaguerre α γ (n + 1) -
        C ((n : K) + 1 + γ + α) * assocLaguerre α γ n)

/-- Definitional case split of `Polynomial.assocLaguerre`. -/
theorem assocLaguerre_def (α γ : K) (n : ℕ) :
    assocLaguerre α γ n =
      match n with
      | 0 => 1
      | 1 => C ((γ + 1)⁻¹) * (C (2 * γ + α + 1) - X)
      | k + 2 =>
        C (((k : K) + γ + 2)⁻¹) *
          ((C (2 * ((k : K) + 1 + γ) + α + 1) - X) * assocLaguerre α γ (k + 1) -
            C ((k : K) + 1 + γ + α) * assocLaguerre α γ k) := by
  rcases n with _ | _ | k <;> rfl

/-- The degree-`0` associated Laguerre polynomial is `1`. -/
@[simp, grind =]
theorem assocLaguerre_zero (α γ : K) : assocLaguerre α γ 0 = 1 := by
  rfl

/-- The degree-`1` associated Laguerre polynomial is `C ((γ + 1)⁻¹) * (C (2 * γ + α + 1) - X)`. -/
theorem assocLaguerre_one (α γ : K) :
    assocLaguerre α γ 1 = C ((γ + 1)⁻¹) * (C (2 * γ + α + 1) - X) := by
  rfl

/-- Unconditional recursive step for `assocLaguerre α γ (n + 2)`. -/
theorem assocLaguerre_succ_succ (α γ : K) (n : ℕ) :
    assocLaguerre α γ (n + 2) =
      C (((n : K) + γ + 2)⁻¹) *
        ((C (2 * ((n : K) + 1 + γ) + α + 1) - X) * assocLaguerre α γ (n + 1) -
          C ((n : K) + 1 + γ + α) * assocLaguerre α γ n) := by
  rfl

/-- Expanded degree-`2` associated Laguerre polynomial in `K[X]`. -/
theorem assocLaguerre_two (α γ : K) :
    assocLaguerre α γ 2 =
      C ((γ + 2)⁻¹ * ((γ + 1)⁻¹ * (2 * γ + α + 3) * (2 * γ + α + 1) - (γ + α + 1))) -
        C ((γ + 2)⁻¹ * (γ + 1)⁻¹ * (4 * γ + 2 * α + 4)) * X +
        C ((γ + 2)⁻¹ * (γ + 1)⁻¹) * X ^ 2 := by
  rw [assocLaguerre_succ_succ, assocLaguerre_one, assocLaguerre_zero]
  simp only [Nat.cast_zero, zero_add, mul_one, map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

end Field

/-- Functoriality of `assocLaguerre` under field homomorphisms. -/
@[simp]
theorem map_assocLaguerre {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (α γ : K) (n : ℕ) :
    (assocLaguerre α γ n).map f = assocLaguerre (f α) (f γ) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [assocLaguerre_one, assocLaguerre_one, Polynomial.map_mul, Polynomial.map_C, map_inv₀,
        Polynomial.map_sub, Polynomial.map_C, map_X]
      simp only [map_add, map_mul, map_ofNat, map_one]
    · rw [assocLaguerre_succ_succ, assocLaguerre_succ_succ, Polynomial.map_mul, Polynomial.map_C,
        map_inv₀, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_C, Polynomial.map_C, map_X,
        ih (k + 1) (Nat.lt_succ_self (k + 1)),
        ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))]
      simp only [map_add, map_mul, map_natCast, map_one, map_ofNat]

/-! ### Section 3: Three-Term Recurrence and Sequence Uniqueness -/

section Recurrence

variable {K : Type*} [Field K]

/-- Three-term recurrence for associated Laguerre polynomials in `K[X]` when `γ + n + 2 ≠ 0`. -/
theorem assocLaguerre_add_two (α γ : K) (n : ℕ) (hγ : γ + (n : K) + 2 ≠ 0) :
    C ((n : K) + γ + 2) * assocLaguerre α γ (n + 2) -
      (C (2 * ((n : K) + 1 + γ) + α + 1) - X) * assocLaguerre α γ (n + 1) +
      C ((n : K) + 1 + γ + α) * assocLaguerre α γ n = 0 := by
  have hne : (n : K) + γ + 2 ≠ 0 := by
    rw [show (n : K) + γ + 2 = γ + (n : K) + 2 by ring]
    exact hγ
  rw [assocLaguerre_succ_succ, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hne, map_one, one_mul]
  ring

/-- Pointwise evaluation of `assocLaguerre_add_two` at `x : K`. -/
theorem eval_assocLaguerre_add_two (α γ x : K) (n : ℕ) (hγ : γ + (n : K) + 2 ≠ 0) :
    ((n : K) + γ + 2) * (assocLaguerre α γ (n + 2)).eval x -
      (2 * ((n : K) + 1 + γ) + α + 1 - x) * (assocLaguerre α γ (n + 1)).eval x +
      ((n : K) + 1 + γ + α) * (assocLaguerre α γ n).eval x = 0 := by
  have h := congrArg (eval x) (assocLaguerre_add_two α γ n hγ)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h
  exact h

/-- Pointwise three-term recurrence for `assocLaguerre` across all `n : ℕ` whenever
`γ + k + 1 ≠ 0` for all `k : ℕ`. -/
theorem eval_assocLaguerre_recurrence (α γ x : K) (hγ : ∀ k : ℕ, γ + (k : K) + 1 ≠ 0) (n : ℕ) :
    ((n : K) + γ + 1) * (assocLaguerre α γ (n + 1)).eval x -
      (2 * ((n : K) + γ) + α + 1 - x) * (assocLaguerre α γ n).eval x +
      (if n = 0 then 0 else ((n : K) + γ + α) * (assocLaguerre α γ (n - 1)).eval x) = 0 := by
  cases n with
  | zero =>
    have h0 : γ + 1 ≠ 0 := by simpa using hγ 0
    simp only [Nat.cast_zero, zero_add, ↓reduceIte, add_zero, assocLaguerre_zero,
      assocLaguerre_one, eval_mul, eval_sub, eval_C, eval_X, eval_one, mul_one]
    have hinv : (γ + 1) * (γ + 1)⁻¹ = 1 := mul_inv_cancel₀ h0
    linear_combination (2 * γ + α + 1 - x) * hinv
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hne : γ + (m : K) + 2 ≠ 0 := by
      rw [show γ + (m : K) + 2 = γ + ((m + 1 : ℕ) : K) + 1 by push_cast; ring]
      exact hγ (m + 1)
    have h := eval_assocLaguerre_add_two α γ x m hne
    push_cast
    linear_combination h

/-- Uniqueness for the associated Laguerre three-term recurrence: whenever `γ + k + 1 ≠ 0` for all
`k : ℕ`, any sequence `u : ℕ → K` satisfying the shifted Laguerre recurrence equals
`n ↦ u 0 * (assocLaguerre α γ n).eval x`. -/
theorem eq_mul_eval_assocLaguerre_of_recurrence (α γ x : K)
    (hγ : ∀ k : ℕ, γ + (k : K) + 1 ≠ 0) (u : ℕ → K)
    (hrec : ∀ n : ℕ,
      ((n : K) + γ + 1) * u (n + 1) - (2 * ((n : K) + γ) + α + 1 - x) * u n +
        (if n = 0 then 0 else ((n : K) + γ + α) * u (n - 1)) = 0)
    (n : ℕ) :
    u n = u 0 * (assocLaguerre α γ n).eval x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [assocLaguerre_zero, eval_one, mul_one]
    | succ k =>
      have hkne : (k : K) + γ + 1 ≠ 0 := by
        rw [show (k : K) + γ + 1 = γ + (k : K) + 1 by ring]
        exact hγ k
      have h1 := hrec k
      have h2 := eval_assocLaguerre_recurrence α γ x hγ k
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_add, ↓reduceIte, add_zero, assocLaguerre_zero, eval_one,
          mul_one] at h1 h2 ⊢
        have hmul : (γ + 1) * u 1 = (γ + 1) * (u 0 * (assocLaguerre α γ 1).eval x) := by
          linear_combination h1 - u 0 * h2
        exact mul_left_cancel₀ (by simpa using hγ 0) hmul
      | succ m =>
        have ih_k := ih (m + 1) (Nat.lt_succ_self (m + 1))
        have ih_m := ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)))
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        rw [ih_k, ih_m] at h1
        have hmul : (((m + 1 : ℕ) : K) + γ + 1) * u (m + 1 + 1) =
            (((m + 1 : ℕ) : K) + γ + 1) *
              (u 0 * (assocLaguerre α γ (m + 1 + 1)).eval x) := by
          linear_combination h1 - u 0 * h2
        exact mul_left_cancel₀ hkne hmul

end Recurrence

/-! ### Section 4: Degree Bounds, Top Coefficient, and Classical Specialization -/

section DegreeAndGenLaguerre

variable {K : Type*} [Field K]

private lemma ascPochhammer_eval_ne_zero (γ : K) (n : ℕ)
    (hγ : ∀ k < n, γ + (k : K) + 1 ≠ 0) :
    (ascPochhammer K n).eval (γ + 1) ≠ 0 := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero (ih fun k hk ↦ hγ k (Nat.lt_succ_of_lt hk)) ?_
    rw [show γ + 1 + (m : K) = γ + (m : K) + 1 by ring]
    exact hγ m (Nat.lt_succ_self m)

/-- The degree of `assocLaguerre α γ n` is at most `n`. -/
theorem degree_assocLaguerre_le (α γ : K) (n : ℕ) : (assocLaguerre α γ n).degree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [assocLaguerre_zero]
      exact degree_one_le
    · rw [assocLaguerre_one]
      have hlin : (C (2 * γ + α + 1) - X).degree ≤ (1 : WithBot ℕ) := by
        refine (degree_sub_le _ _).trans (max_le (degree_C_le.trans (by simp)) ?_)
        exact degree_X_le
      exact (degree_mul_le _ _).trans ((add_le_add degree_C_le hlin).trans (by simp))
    · rw [assocLaguerre_succ_succ]
      have ih1 := ih (k + 1) (Nat.lt_succ_self (k + 1))
      have ih0 := ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))
      have hlin : (C (2 * ((k : K) + 1 + γ) + α + 1) - X).degree ≤ (1 : WithBot ℕ) := by
        refine (degree_sub_le _ _).trans (max_le (degree_C_le.trans (by simp)) ?_)
        exact degree_X_le
      have hterm1 : ((C (2 * ((k : K) + 1 + γ) + α + 1) - X) *
          assocLaguerre α γ (k + 1)).degree ≤ ((k + 2 : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ((add_le_add hlin ih1).trans ?_)
        norm_cast
        omega
      have hterm0 : (C ((k : K) + 1 + γ + α) * assocLaguerre α γ k).degree ≤
          ((k + 2 : ℕ) : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans ((add_le_add degree_C_le ih0).trans ?_)
        rw [zero_add]
        exact_mod_cast (by omega : k ≤ k + 2)
      refine (degree_mul_le _ _).trans ?_
      have hdiff := (degree_sub_le _ _).trans (max_le hterm1 hterm0)
      refine (add_le_add degree_C_le hdiff).trans ?_
      rw [zero_add]

/-- The `natDegree` of `assocLaguerre α γ n` is at most `n`. -/
theorem natDegree_assocLaguerre_le (α γ : K) (n : ℕ) : (assocLaguerre α γ n).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (degree_assocLaguerre_le α γ n)

/-- The `X ^ n`-coefficient of `assocLaguerre α γ n` is `(-1) ^ n / (γ + 1)_n`. -/
theorem coeff_assocLaguerre_self (α γ : K) (n : ℕ) :
    (assocLaguerre α γ n).coeff n = (-1 : K) ^ n / (ascPochhammer K n).eval (γ + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · rw [assocLaguerre_one, coeff_C_mul, coeff_sub, coeff_C, coeff_X_one]
      simp [ascPochhammer_one, neg_div, one_div]
    · rw [assocLaguerre_succ_succ, coeff_C_mul, coeff_sub, coeff_C_mul]
      have hlow0 : (assocLaguerre α γ k).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt ((natDegree_assocLaguerre_le α γ k).trans_lt (by omega))
      have hlow1 : (assocLaguerre α γ (k + 1)).coeff (k + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt
          ((natDegree_assocLaguerre_le α γ (k + 1)).trans_lt (by omega))
      have hih := ih (k + 1) (Nat.lt_succ_self (k + 1))
      have hpoch : (ascPochhammer K (k + 2)).eval (γ + 1) =
          (ascPochhammer K (k + 1)).eval (γ + 1) * ((k : K) + γ + 2) := by
        rw [ascPochhammer_succ_eval]
        push_cast
        ring
      rw [hlow0, mul_zero, sub_zero, sub_mul, coeff_sub, coeff_C_mul, hlow1, mul_zero,
        zero_sub, coeff_X_mul, hih, hpoch, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring

/-- Whenever `γ + k + 1 ≠ 0` for all `k < n`, `assocLaguerre α γ n` has exact degree `n`. -/
theorem degree_assocLaguerre (α γ : K) (n : ℕ) (hγ : ∀ k < n, γ + (k : K) + 1 ≠ 0) :
    (assocLaguerre α γ n).degree = n := by
  refine le_antisymm (degree_assocLaguerre_le α γ n) (le_degree_of_ne_zero ?_)
  rw [coeff_assocLaguerre_self]
  exact div_ne_zero (pow_ne_zero n (by norm_num)) (ascPochhammer_eval_ne_zero γ n hγ)

/-- Whenever `γ + k + 1 ≠ 0` for all `k < n`, `assocLaguerre α γ n` has exact `natDegree` equal to
`n`. -/
theorem natDegree_assocLaguerre (α γ : K) (n : ℕ) (hγ : ∀ k < n, γ + (k : K) + 1 ≠ 0) :
    (assocLaguerre α γ n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_assocLaguerre α γ n hγ)

/-- Whenever `γ + k + 1 ≠ 0` for all `k < n`, the leading coefficient of `assocLaguerre α γ n` is
`(-1) ^ n / (γ + 1)_n`. -/
theorem leadingCoeff_assocLaguerre (α γ : K) (n : ℕ) (hγ : ∀ k < n, γ + (k : K) + 1 ≠ 0) :
    (assocLaguerre α γ n).leadingCoeff = (-1 : K) ^ n / (ascPochhammer K n).eval (γ + 1) := by
  rw [leadingCoeff, natDegree_assocLaguerre α γ n hγ, coeff_assocLaguerre_self]

/-- Whenever `γ + k + 1 ≠ 0` for all `k < n`, `assocLaguerre α γ n` is nonzero. -/
theorem assocLaguerre_ne_zero (α γ : K) (n : ℕ) (hγ : ∀ k < n, γ + (k : K) + 1 ≠ 0) :
    assocLaguerre α γ n ≠ 0 := by
  intro h0
  have h := coeff_assocLaguerre_self α γ n
  rw [h0, coeff_zero] at h
  exact div_ne_zero (pow_ne_zero n (by norm_num)) (ascPochhammer_eval_ne_zero γ n hγ) h.symm

/-- Specialization `γ = 0` recovers the classical generalized Laguerre polynomials over any
characteristic-zero field `K`: `assocLaguerre α 0 n = genLaguerre K α n`. -/
theorem assocLaguerre_zero_param [CharZero K] (α : K) (n : ℕ) :
    assocLaguerre α 0 n = genLaguerre K α n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [assocLaguerre_zero, genLaguerre_zero]
    · rw [assocLaguerre_one, genLaguerre_one]
      simp
    · rw [assocLaguerre_succ_succ, ih (k + 1) (Nat.lt_succ_self (k + 1)),
        ih k (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1)))]
      have hrec := genLaguerre_add_two α k
      have hk2 : (k : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hinv : C (((k : K) + 2)⁻¹) * C ((k : K) + 2) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hk2, map_one]
      have hmul : C ((k : K) + 2) * genLaguerre K α (k + 2) =
          (C (2 * ((k : K) + 1 + 0) + α + 1) - X) * genLaguerre K α (k + 1) -
            C ((k : K) + 1 + 0 + α) * genLaguerre K α k := by
        simp only [add_zero]
        rw [show 2 * ((k : K) + 1) + α + 1 = 2 * (k : K) + α + 3 by ring,
          show (k : K) + 1 + α = (k : K) + α + 1 by ring]
        linear_combination hrec
      calc
        C (((k : K) + 0 + 2)⁻¹) *
            ((C (2 * ((k : K) + 1 + 0) + α + 1) - X) * genLaguerre K α (k + 1) -
              C ((k : K) + 1 + 0 + α) * genLaguerre K α k)
          = C (((k : K) + 2)⁻¹) * (C ((k : K) + 2) * genLaguerre K α (k + 2)) := by
            rw [add_zero, hmul]
        _ = (C (((k : K) + 2)⁻¹) * C ((k : K) + 2)) * genLaguerre K α (k + 2) := by
            rw [mul_assoc]
        _ = genLaguerre K α (k + 2) := by rw [hinv, one_mul]

end DegreeAndGenLaguerre

end Polynomial

end
