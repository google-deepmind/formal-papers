module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Apéry Numbers, Creative Telescoping, Non-Hypergeometricity, and the Almkvist–Guillera Series

This module develops the arithmetic, combinatorial, and D-finite foundations of the Apéry numbers
$A_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2$ alongside the analytic convergence properties
of Almkvist and Guillera's open conjectural $1/\pi^2$ golden-ratio hypergeometric series:

1. **Apéry numbers, initial values, and strict positivity** (`PaperLib.Nat.aperyNumber`,
   `PaperLib.Nat.aperyNumber_zero`, `PaperLib.Nat.aperyNumber_one`,
   `PaperLib.Nat.aperyNumber_two`, `PaperLib.Nat.aperyNumber_three`,
   `PaperLib.Nat.aperyNumber_pos`).
2. **Denominator-free creative telescoping, three-term recurrence, and exponential bound**
   (`PaperLib.Nat.aperyTelescopeCert`, `PaperLib.Nat.aperyTelescopeCert_step`,
   `PaperLib.Nat.aperyNumber_recurrence_zero_base`,
   `PaperLib.Nat.aperyNumber_three_term_recurrence`,
   `PaperLib.Nat.aperyNumber_succ_le_thirty_four_mul`,
   `PaperLib.Nat.aperyNumber_le_pow_thirty_four`).
3. **Non-hypergeometricity over $\mathbb{Q}[X]$**
   (`PaperLib.Nat.not_exists_poly_order_one_aperyNumber`),
   ruling out every nonzero first-order polynomial recurrence $P(n) A_{n+1} = Q(n) A_n$ via
   leading-coefficient comparison and the irrationality of $\sqrt{2}$.
4. **Almkvist–Guillera $1/\pi^2$ series, Galois conjugate divergence, and canonical conjecture**
   (`PaperLib.NumberTheory.almkvistGuilleraTerm`,
   `PaperLib.NumberTheory.almkvistGuilleraConjTerm`,
   `PaperLib.NumberTheory.summable_almkvistGuilleraTerm`,
   `PaperLib.NumberTheory.not_summable_almkvistGuilleraConjTerm`,
   `PaperLib.NumberTheory.AlmkvistGuilleraPiSqConjecture`,
   `PaperLib.NumberTheory.almkvistGuilleraPiSqConjecture_iff_hasSum`).

## Main definitions

- `PaperLib.Nat.aperyNumber`: the $n$-th Apéry number $A_n$.
- `PaperLib.Nat.aperyTelescopeCert`: denominator-free creative-telescoping certificate $G(n,k)$.
- `PaperLib.NumberTheory.almkvistGuilleraTerm`: summand of the Almkvist–Guillera $3/\pi^2$ series.
- `PaperLib.NumberTheory.almkvistGuilleraConjTerm`: $\mathbb{Q}(\sqrt{5})$-Galois conjugate
  summand.
- `PaperLib.NumberTheory.AlmkvistGuilleraPiSqConjecture`: open $3/\pi^2$ series conjecture.

## Main results

- `PaperLib.Nat.aperyNumber_zero`, `PaperLib.Nat.aperyNumber_one`,
  `PaperLib.Nat.aperyNumber_two`, `PaperLib.Nat.aperyNumber_three`,
  `PaperLib.Nat.aperyNumber_pos`.
- `PaperLib.Nat.aperyTelescopeCert_zero`, `PaperLib.Nat.aperyTelescopeCert_succ`,
  `PaperLib.Nat.aperyTelescopeCert_step`, `PaperLib.Nat.aperyNumber_recurrence_zero_base`,
  `PaperLib.Nat.aperyNumber_three_term_recurrence`,
  `PaperLib.Nat.aperyNumber_succ_le_thirty_four_mul`,
  `PaperLib.Nat.aperyNumber_le_pow_thirty_four`.
- `PaperLib.Nat.not_exists_poly_order_one_aperyNumber`.
- `PaperLib.NumberTheory.almkvistGuilleraTerm_def`,
  `PaperLib.NumberTheory.almkvistGuilleraTerm_pos`,
  `PaperLib.NumberTheory.almkvistGuilleraConjTerm_def`,
  `PaperLib.NumberTheory.summable_almkvistGuilleraTerm`,
  `PaperLib.NumberTheory.summable_norm_almkvistGuilleraTerm`,
  `PaperLib.NumberTheory.not_summable_almkvistGuilleraConjTerm`,
  `PaperLib.NumberTheory.almkvistGuilleraPiSqConjecture_def`,
  `PaperLib.NumberTheory.almkvistGuilleraPiSqConjecture_iff`,
  `PaperLib.NumberTheory.almkvistGuilleraPiSqConjecture_iff_hasSum`.

## References

- R. Apéry, *Irrationalité de $\zeta(2)$ et $\zeta(3)$*, Astérisque **61** (1979), 11–13.
- A. van der Poorten, *A proof that Euler missed ...*, Math. Intelligencer **1** (1979),
  195–203.
- G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999.
- J. Guillera, *About a new kind of Ramanujan-type series*, Experiment. Math. **12** (2003),
  507–510.
- J. Guillera, *Generators of some Ramanujan formulas*, Ramanujan J. **11** (2006), 41–48.
- G. Almkvist and J. Guillera, *Ramanujan-like series for $1/\pi^2$ and string theory*,
  Experiment. Math. **21** (2012), 223–234.
* Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*,
  arXiv:2602.06679 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Nat

/-! ### 1. Apéry Numbers, Creative Telescoping, and Exponential Growth -/

/-- The `n`-th Apéry number $A_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2$. -/
def aperyNumber (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2

/-- Unfolding identity for `PaperLib.Nat.aperyNumber`. -/
theorem aperyNumber_def (n : ℕ) :
    aperyNumber n = ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2 := by
  rfl

@[simp, grind =]
theorem aperyNumber_zero : aperyNumber 0 = 1 := by decide

@[simp, grind =]
theorem aperyNumber_one : aperyNumber 1 = 5 := by decide

@[simp, grind =]
theorem aperyNumber_two : aperyNumber 2 = 73 := by decide

@[simp, grind =]
theorem aperyNumber_three : aperyNumber 3 = 1445 := by decide

/-- Every Apéry number is strictly positive ($A_n \ge 1$). -/
theorem aperyNumber_pos (n : ℕ) : 0 < aperyNumber n := by
  rw [aperyNumber_def, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_pow, mul_one]
  omega

/-- Apéry's denominator-free integer creative-telescoping certificate $G(n, k)$ for the binomial
summands $\binom{n}{k}^2 \binom{n+k}{k}^2$. -/
def aperyTelescopeCert (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    -4 * (2 * (n : ℤ) + 1) * ((2 * (n : ℤ) + 1) ^ 2 - (2 * (k : ℤ) + 1) * (k : ℤ)) *
      (n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) ^ 2

@[simp, grind =]
theorem aperyTelescopeCert_zero (n : ℕ) : aperyTelescopeCert n 0 = 0 := by
  rfl

@[simp, grind =]
theorem aperyTelescopeCert_succ (n k : ℕ) :
    aperyTelescopeCert n (k + 1) =
      -4 * (2 * (n : ℤ) + 1) * ((2 * (n : ℤ) + 1) ^ 2 - (2 * (k : ℤ) + 1) * (k : ℤ)) *
        (n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) ^ 2 := by
  rfl

private lemma int_succ_mul_choose_succ (n j : ℕ) :
    ((j : ℤ) + 1) * ((n + 1).choose (j + 1) : ℤ) = ((n : ℤ) + 1) * (n.choose j : ℤ) := by
  have hz : (((n + 1) * n.choose j : ℕ) : ℤ) = (((n + 1).choose (j + 1) * (j + 1) : ℕ) : ℤ) :=
    congrArg Nat.cast (Nat.add_one_mul_choose_eq n j)
  push_cast at hz
  linarith

private lemma int_succ_mul_choose_eq_sub_mul (n j : ℕ) :
    ((j : ℤ) + 1) * (n.choose (j + 1) : ℤ) = ((n : ℤ) - (j : ℤ)) * (n.choose j : ℤ) := by
  by_cases hjn : j < n
  · have hz : ((n.choose (j + 1) * (j + 1) : ℕ) : ℤ) = ((n.choose j * (n - j) : ℕ) : ℤ) :=
      congrArg Nat.cast (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjn.le] at hz
    push_cast at hz
    linarith
  · obtain rfl | hlt := (Nat.not_lt.mp hjn).eq_or_lt
    · simp
    · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]

private lemma int_sub_mul_succ_choose (n j : ℕ) :
    ((n : ℤ) + 1 - (j : ℤ)) * ((n + 1).choose j : ℤ) = ((n : ℤ) + 1) * (n.choose j : ℤ) := by
  cases j with
  | zero => simp
  | succ i =>
    have h1 := int_succ_mul_choose_succ n i
    have h2 := int_succ_mul_choose_eq_sub_mul n i
    apply mul_left_cancel₀ (show ((i : ℤ) + 1) ≠ 0 by positivity)
    push_cast
    linear_combination ((n : ℤ) - (i : ℤ)) * h1 - ((n : ℤ) + 1) * h2

/-- Exact denominator-free creative-telescoping identity for the summands of
`PaperLib.Nat.aperyNumber` over `ℤ`, valid for all `n, k : ℕ`. -/
theorem aperyTelescopeCert_step (n k : ℕ) :
    ((n + 1 : ℤ) ^ 3) * (((n + 1).choose k ^ 2 * (n + 1 + k).choose k ^ 2 : ℕ) : ℤ) -
        (2 * (n : ℤ) + 1) * (17 * (n : ℤ) ^ 2 + 17 * (n : ℤ) + 5) *
          ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ℤ) +
        ((n : ℤ) ^ 3) * (((n - 1).choose k ^ 2 * (n - 1 + k).choose k ^ 2 : ℕ) : ℤ) =
      aperyTelescopeCert n (k + 1) - aperyTelescopeCert n k := by
  cases n with
  | zero =>
    rcases k with _ | _ | k
    · decide
    · decide
    · simp [aperyTelescopeCert_succ, Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
  | succ m =>
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one, aperyTelescopeCert_zero,
        aperyTelescopeCert_succ, Nat.cast_zero, add_zero]
      push_cast
      ring
    | succ j =>
      simp only [Nat.add_sub_cancel, aperyTelescopeCert_succ]
      set U : ℤ := ((m + 1).choose j : ℤ)
      set V : ℤ := ((m + 1 + j).choose j : ℤ)
      have hL1 : ((j : ℤ) + 1) * ((m + 2).choose (j + 1) : ℤ) = ((m : ℤ) + 2) * U := by
        simpa [add_assoc] using int_succ_mul_choose_succ (m + 1) j
      have hL2 : ((j : ℤ) + 1) * ((m + 1).choose (j + 1) : ℤ) =
          ((m : ℤ) + 1 - (j : ℤ)) * U := by
        simpa using int_succ_mul_choose_eq_sub_mul (m + 1) j
      have hL3 : ((m : ℤ) + 1) * ((j : ℤ) + 1) * (m.choose (j + 1) : ℤ) =
          ((m : ℤ) + 1 - (j : ℤ)) * ((m : ℤ) - (j : ℤ)) * U := by
        linear_combination ((m : ℤ) + 1) * int_succ_mul_choose_eq_sub_mul m j -
          ((m : ℤ) - (j : ℤ)) * int_sub_mul_succ_choose m j
      have hU3 : ((j : ℤ) + 1) * ((m + (j + 1)).choose (j + 1) : ℤ) = ((m : ℤ) + 1) * V := by
        have h := int_succ_mul_choose_eq_sub_mul (m + 1 + j) j
        have hm : m + (j + 1) = m + 1 + j := by omega
        rw [hm]; push_cast at h; linarith
      have hU2 : ((j : ℤ) + 1) * ((m + 1 + (j + 1)).choose (j + 1) : ℤ) =
          ((m : ℤ) + (j : ℤ) + 2) * V := by
        have h := int_succ_mul_choose_succ (m + 1 + j) j
        have hm : m + 1 + (j + 1) = m + 1 + j + 1 := by omega
        rw [hm]; push_cast at h; linarith
      have hU1 : ((m : ℤ) + 2) * ((j : ℤ) + 1) * ((m + 1 + 1 + (j + 1)).choose (j + 1) : ℤ) =
          ((m : ℤ) + (j : ℤ) + 3) * ((m : ℤ) + (j : ℤ) + 2) * V := by
        have hstep := int_sub_mul_succ_choose (m + 1 + (j + 1)) (j + 1)
        have ha : m + 1 + 1 + (j + 1) = m + 1 + (j + 1) + 1 := by omega
        rw [ha]; push_cast at hstep
        linear_combination ((j : ℤ) + 1) * hstep + ((m : ℤ) + (j : ℤ) + 3) * hU2
      apply mul_left_cancel₀ (pow_ne_zero 4 (show ((j : ℤ) + 1) ≠ 0 by positivity))
      have hc1 : (m + 1 + 1).choose (j + 1) = (m + 2).choose (j + 1) := rfl
      push_cast [hc1]
      have hp1 := congrArg₂ (· * ·) (congrArg (· ^ 2) hL1) (congrArg (· ^ 2) hU1)
      have hp2 := congrArg₂ (· * ·) (congrArg (· ^ 2) hL2) (congrArg (· ^ 2) hU2)
      have hp3 := congrArg₂ (· * ·) (congrArg (· ^ 2) hL3) (congrArg (· ^ 2) hU3)
      linear_combination
        ((m : ℤ) + 2) * hp1 - (2 * ((m : ℤ) + 1) + 1) *
          (17 * ((m : ℤ) + 1) ^ 2 + 17 * ((m : ℤ) + 1) + 5) * hp2 +
        ((m : ℤ) + 1) * hp3 + 4 * (2 * ((m : ℤ) + 1) + 1) *
          ((2 * ((m : ℤ) + 1) + 1) ^ 2 - (2 * ((j : ℤ) + 1) + 1) * ((j : ℤ) + 1)) * hp2

/-- Apéry's three-term holonomic recurrence in zero-based form (valid for all `n : ℕ`, with the
`n = 0` boundary term annihilated by `(0 : ℤ) ^ 3`). -/
theorem aperyNumber_recurrence_zero_base (n : ℕ) :
    ((n + 1 : ℤ) ^ 3) * (aperyNumber (n + 1) : ℤ) =
      (2 * (n : ℤ) + 1) * (17 * (n : ℤ) ^ 2 + 17 * (n : ℤ) + 5) * (aperyNumber n : ℤ) -
        ((n : ℤ) ^ 3) * (aperyNumber (n - 1) : ℤ) := by
  have hsum : ∑ k ∈ Finset.range (n + 2),
      (((n + 1 : ℤ) ^ 3) * (((n + 1).choose k ^ 2 * (n + 1 + k).choose k ^ 2 : ℕ) : ℤ) -
        (2 * (n : ℤ) + 1) * (17 * (n : ℤ) ^ 2 + 17 * (n : ℤ) + 5) *
          ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ℤ) +
        ((n : ℤ) ^ 3) * (((n - 1).choose k ^ 2 * (n - 1 + k).choose k ^ 2 : ℕ) : ℤ)) = 0 := by
    simp_rw [aperyTelescopeCert_step, Finset.sum_range_sub (aperyTelescopeCert n) (n + 2),
      aperyTelescopeCert_zero, aperyTelescopeCert_succ,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hA1 : ∑ k ∈ Finset.range (n + 2),
      (((n + 1).choose k ^ 2 * (n + 1 + k).choose k ^ 2 : ℕ) : ℤ) =
      (aperyNumber (n + 1) : ℤ) := by
    rw [aperyNumber_def, Nat.cast_sum]
  have hA0 : ∑ k ∈ Finset.range (n + 2),
      ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ℤ) = (aperyNumber n : ℤ) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), aperyNumber_def,
      Nat.cast_sum]
    simp
  have hAm1 : ((n : ℤ) ^ 3) * ∑ k ∈ Finset.range (n + 2),
      (((n - 1).choose k ^ 2 * (n - 1 + k).choose k ^ 2 : ℕ) : ℤ) =
      ((n : ℤ) ^ 3) * (aperyNumber (n - 1) : ℤ) := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self m)),
        aperyNumber_def, Nat.cast_sum]
      simp
  rw [hA1, hA0, hAm1] at hsum
  linarith

/-- Apéry's three-term holonomic recurrence relating $A_{n+2}$, $A_{n+1}$, and $A_n$ for all
`n : ℕ`. -/
theorem aperyNumber_three_term_recurrence (n : ℕ) :
    ((n + 2 : ℤ) ^ 3) * (aperyNumber (n + 2) : ℤ) =
      (2 * (n : ℤ) + 3) * (17 * (n + 1 : ℤ) ^ 2 + 17 * (n + 1 : ℤ) + 5) *
        (aperyNumber (n + 1) : ℤ) - ((n + 1 : ℤ) ^ 3) * (aperyNumber n : ℤ) := by
  have h := aperyNumber_recurrence_zero_base (n + 1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  linarith

/-- Every consecutive ratio of Apéry numbers satisfies $A_{n+1} \le 34 A_n$. -/
theorem aperyNumber_succ_le_thirty_four_mul (n : ℕ) :
    aperyNumber (n + 1) ≤ 34 * aperyNumber n := by
  have hrec := aperyNumber_recurrence_zero_base n
  have hAm1 : (0 : ℤ) ≤ ((n : ℤ) ^ 3) * (aperyNumber (n - 1) : ℤ) := by positivity
  have hAn : (0 : ℤ) ≤ (aperyNumber n : ℤ) := by positivity
  have hpoly : (2 * (n : ℤ) + 1) * (17 * (n : ℤ) ^ 2 + 17 * (n : ℤ) + 5) ≤
      34 * ((n + 1 : ℤ) ^ 3) := by
    have hdiff : 34 * ((n + 1 : ℤ) ^ 3) -
        (2 * (n : ℤ) + 1) * (17 * (n : ℤ) ^ 2 + 17 * (n : ℤ) + 5) =
        51 * (n : ℤ) ^ 2 + 75 * (n : ℤ) + 29 := by ring
    have hpos : (0 : ℤ) ≤ 51 * (n : ℤ) ^ 2 + 75 * (n : ℤ) + 29 := by positivity
    linarith
  have hmul : ((n + 1 : ℤ) ^ 3) * (aperyNumber (n + 1) : ℤ) ≤
      ((n + 1 : ℤ) ^ 3) * (34 * (aperyNumber n : ℤ)) := by
    have hstep := mul_le_mul_of_nonneg_right hpoly hAn
    linarith
  have hle_int : (aperyNumber (n + 1) : ℤ) ≤ ((34 * aperyNumber n : ℕ) : ℤ) := by
    push_cast
    exact le_of_mul_le_mul_left hmul (by positivity : (0 : ℤ) < (n + 1 : ℤ) ^ 3)
  exact Nat.cast_le.mp hle_int

/-- Exponential upper bound $A_n \le 34^n$ for all `n : ℕ`. -/
theorem aperyNumber_le_pow_thirty_four (n : ℕ) : aperyNumber n ≤ 34 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      aperyNumber (n + 1) ≤ 34 * aperyNumber n := aperyNumber_succ_le_thirty_four_mul n
      _ ≤ 34 * 34 ^ n := Nat.mul_le_mul_left 34 ih
      _ = 34 ^ (n + 1) := by ring

/-! ### 2. Non-Hypergeometricity of the Apéry Numbers -/

private lemma poly_eq_zero_of_forall_natCast_eval_eq_zero {p : Polynomial ℚ}
    (hp : ∀ n : ℕ, p.eval (n : ℚ) = 0) : p = 0 :=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun i : Fin (p.natDegree + 1) ↦ (i : ℚ))
    (fun _ _ hij ↦ Fin.ext (Nat.cast_injective hij))
    (fun i ↦ hp i) (by simp)

/-- The Apéry sequence is not hypergeometric over `ℚ`: there do not exist polynomials
$P, Q \in \mathbb{Q}[X]$ with $P \ne 0$ such that $P(n) A_{n+1} = Q(n) A_n$ for all $n \in
\mathbb{N}$. -/
theorem not_exists_poly_order_one_aperyNumber :
    ¬ ∃ P Q : Polynomial ℚ,
      P ≠ 0 ∧ ∀ n : ℕ, P.eval (n : ℚ) * (aperyNumber (n + 1) : ℚ) =
        Q.eval (n : ℚ) * (aperyNumber n : ℚ) := by
  rintro ⟨P, Q, hP, hrec⟩
  have hA_ne : ∀ n : ℕ, (aperyNumber n : ℚ) ≠ 0 :=
    fun n ↦ Nat.cast_ne_zero.mpr (aperyNumber_pos n).ne'
  have hQ : Q ≠ 0 := by
    intro hQ0
    apply hP (poly_eq_zero_of_forall_natCast_eval_eq_zero fun n ↦ ?_)
    have hn := hrec n
    rw [hQ0, Polynomial.eval_zero, zero_mul] at hn
    exact mul_right_cancel₀ (hA_ne (n + 1)) (hn.trans (zero_mul _).symm)
  let S : Polynomial ℚ := Polynomial.X + 1
  have hS_monic : S.Monic := Polynomial.monic_X_add_C 1
  have hS_deg : S.natDegree = 1 := Polynomial.natDegree_X_add_C 1
  let P1 : Polynomial ℚ := P.comp S
  let Q1 : Polynomial ℚ := Q.comp S
  have hP1_deg : P1.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hS_deg, mul_one]
  have hQ1_deg : Q1.natDegree = Q.natDegree := by
    rw [Polynomial.natDegree_comp, hS_deg, mul_one]
  have hP1_lc : P1.leadingCoeff = P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hS_deg]; exact one_ne_zero), hS_monic.leadingCoeff,
      one_pow, mul_one]
  have hQ1_lc : Q1.leadingCoeff = Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hS_deg]; exact one_ne_zero), hS_monic.leadingCoeff,
      one_pow, mul_one]
  have hP1_ne : P1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hP1_lc ▸
    Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hQ1_ne : Q1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hQ1_lc ▸
    Polynomial.leadingCoeff_ne_zero.mpr hQ)
  let C1 : Polynomial ℚ := (Polynomial.X + 2) ^ 3
  let C2 : Polynomial ℚ := 34 * Polynomial.X ^ 3 + 153 * Polynomial.X ^ 2 +
    231 * Polynomial.X + 117
  let C3 : Polynomial ℚ := S ^ 3
  have hC1_monic : C1.Monic := (Polynomial.monic_X_add_C 2).pow 3
  have hC1_deg : C1.natDegree = 3 := by dsimp [C1]; compute_degree!
  have hC3_monic : C3.Monic := hS_monic.pow 3
  have hC3_deg : C3.natDegree = 3 := by dsimp [C3, S]; compute_degree!
  have hC2_deg : C2.natDegree = 3 := by dsimp [C2]; compute_degree!
  have hC2_lc : C2.leadingCoeff = 34 := by
    rw [← Polynomial.coeff_natDegree, hC2_deg]; simp [C2, Polynomial.coeff_X]
  have hC2_ne : C2 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hC2_lc]; norm_num)
  let T1 : Polynomial ℚ := C1 * (Q1 * Q)
  let T2 : Polynomial ℚ := C2 * (P1 * Q)
  let T3 : Polynomial ℚ := C3 * (P1 * P)
  let R : Polynomial ℚ := T1 - T2 + T3
  have hR_zero : R = 0 := by
    apply poly_eq_zero_of_forall_natCast_eval_eq_zero
    intro n
    have h3z := congrArg (Int.cast : ℤ → ℚ) (aperyNumber_three_term_recurrence n)
    push_cast at h3z
    have hn0 := hrec n
    have hn1 := hrec (n + 1)
    push_cast at hn1
    have hA2 : P1.eval (n : ℚ) * P.eval (n : ℚ) * (aperyNumber (n + 2) : ℚ) =
        Q1.eval (n : ℚ) * Q.eval (n : ℚ) * (aperyNumber n : ℚ) := by
      have hP1_eval : P1.eval (n : ℚ) = P.eval ((n : ℚ) + 1) := by simp [P1, S]
      have hQ1_eval : Q1.eval (n : ℚ) = Q.eval ((n : ℚ) + 1) := by simp [Q1, S]
      calc
        P1.eval (n : ℚ) * P.eval (n : ℚ) * (aperyNumber (n + 2) : ℚ)
            = P.eval (n : ℚ) * (P.eval ((n : ℚ) + 1) * (aperyNumber (n + 2) : ℚ)) := by
              rw [hP1_eval]; ring
        _ = P.eval (n : ℚ) * (Q.eval ((n : ℚ) + 1) * (aperyNumber (n + 1) : ℚ)) := by rw [hn1]
        _ = Q1.eval (n : ℚ) * (P.eval (n : ℚ) * (aperyNumber (n + 1) : ℚ)) := by
              rw [hQ1_eval]; ring
        _ = Q1.eval (n : ℚ) * (Q.eval (n : ℚ) * (aperyNumber n : ℚ)) := by rw [hn0]
        _ = Q1.eval (n : ℚ) * Q.eval (n : ℚ) * (aperyNumber n : ℚ) := by ring
    have hA1 : P1.eval (n : ℚ) * P.eval (n : ℚ) * (aperyNumber (n + 1) : ℚ) =
        P1.eval (n : ℚ) * Q.eval (n : ℚ) * (aperyNumber n : ℚ) := by
      linear_combination P1.eval (n : ℚ) * hn0
    have hRA : R.eval (n : ℚ) * (aperyNumber n : ℚ) = 0 := by
      simp only [R, T1, T2, T3, C1, C2, C3, S, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      linear_combination
        P1.eval (n : ℚ) * P.eval (n : ℚ) * h3z - ((n : ℚ) + 2) ^ 3 * hA2 +
          (2 * (n : ℚ) + 3) * (17 * ((n : ℚ) + 1) ^ 2 + 17 * ((n : ℚ) + 1) + 5) * hA1
    exact mul_right_cancel₀ (hA_ne n) (hRA.trans (zero_mul _).symm)
  have hT1_deg : T1.natDegree = 3 + 2 * Q.natDegree := by
    rw [Polynomial.natDegree_mul hC1_monic.ne_zero (mul_ne_zero hQ1_ne hQ),
      Polynomial.natDegree_mul hQ1_ne hQ, hC1_deg, hQ1_deg]; ring
  have hT2_deg : T2.natDegree = 3 + P.natDegree + Q.natDegree := by
    rw [Polynomial.natDegree_mul hC2_ne (mul_ne_zero hP1_ne hQ),
      Polynomial.natDegree_mul hP1_ne hQ, hC2_deg, hP1_deg]; ring
  have hT3_deg : T3.natDegree = 3 + 2 * P.natDegree := by
    rw [Polynomial.natDegree_mul hC3_monic.ne_zero (mul_ne_zero hP1_ne hP),
      Polynomial.natDegree_mul hP1_ne hP, hC3_deg, hP1_deg]; ring
  have hT1_lc : T1.leadingCoeff = Q.leadingCoeff ^ 2 := by
    rw [Polynomial.leadingCoeff_mul C1 (Q1 * Q), Polynomial.leadingCoeff_mul Q1 Q,
      hC1_monic.leadingCoeff, hQ1_lc]; ring
  have hT2_lc : T2.leadingCoeff = 34 * P.leadingCoeff * Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul C2 (P1 * Q), Polynomial.leadingCoeff_mul P1 Q,
      hC2_lc, hP1_lc]; ring
  have hT3_lc : T3.leadingCoeff = P.leadingCoeff ^ 2 := by
    rw [Polynomial.leadingCoeff_mul C3 (P1 * P), Polynomial.leadingCoeff_mul P1 P,
      hC3_monic.leadingCoeff, hP1_lc]; ring
  have ha_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hb_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hd_eq : P.natDegree = Q.natDegree := by
    rcases lt_trichotomy P.natDegree Q.natDegree with hlt | heq | hgt
    · exfalso
      have hc := congrArg (fun f : Polynomial ℚ ↦ f.coeff (3 + 2 * Q.natDegree)) hR_zero
      simp only [R, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero] at hc
      rw [← hT1_deg, Polynomial.coeff_natDegree, hT1_lc, hT1_deg,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : T2.natDegree < 3 + 2 * Q.natDegree),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : T3.natDegree < 3 + 2 * Q.natDegree)]
        at hc
      exact pow_ne_zero 2 hb_ne (by linarith)
    · exact heq
    · exfalso
      have hc := congrArg (fun f : Polynomial ℚ ↦ f.coeff (3 + 2 * P.natDegree)) hR_zero
      simp only [R, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero] at hc
      rw [← hT3_deg, Polynomial.coeff_natDegree, hT3_lc, hT3_deg,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : T1.natDegree < 3 + 2 * P.natDegree),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : T2.natDegree < 3 + 2 * P.natDegree)]
        at hc
      exact pow_ne_zero 2 ha_ne (by linarith)
  have hquad : Q.leadingCoeff ^ 2 - 34 * P.leadingCoeff * Q.leadingCoeff +
      P.leadingCoeff ^ 2 = 0 := by
    have hc := congrArg (fun f : Polynomial ℚ ↦ f.coeff (3 + 2 * P.natDegree)) hR_zero
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero] at hc
    have h1 : T1.coeff (3 + 2 * P.natDegree) = Q.leadingCoeff ^ 2 := by
      rw [hd_eq, ← hT1_deg, Polynomial.coeff_natDegree, hT1_lc]
    have h2 : T2.coeff (3 + 2 * P.natDegree) = 34 * P.leadingCoeff * Q.leadingCoeff := by
      rw [show 3 + 2 * P.natDegree = T2.natDegree by omega, Polynomial.coeff_natDegree, hT2_lc]
    have h3 : T3.coeff (3 + 2 * P.natDegree) = P.leadingCoeff ^ 2 := by
      rw [← hT3_deg, Polynomial.coeff_natDegree, hT3_lc]
    rw [h1, h2, h3] at hc
    exact hc
  let r : ℚ := (Q.leadingCoeff - 17 * P.leadingCoeff) / (12 * P.leadingCoeff)
  have hr_sq : r ^ 2 = 2 := by
    have h12 : (12 * P.leadingCoeff : ℚ) ≠ 0 := mul_ne_zero (by norm_num) ha_ne
    dsimp [r]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h12)]
    linear_combination hquad
  have hreal_sq : ((r : ℝ)) ^ 2 = 2 := by exact_mod_cast hr_sq
  have habs : |(r : ℝ)| = Real.sqrt 2 := by rw [← Real.sqrt_sq_eq_abs, hreal_sq]
  rcases le_total 0 r with hr0 | hr0
  · exact irrational_sqrt_two ⟨r, by rwa [abs_of_nonneg (Rat.cast_nonneg.mpr hr0)] at habs⟩
  · exact irrational_sqrt_two ⟨-r, by
      push_cast; rwa [abs_of_nonpos (Rat.cast_nonpos.mpr hr0)] at habs⟩

end Nat

namespace NumberTheory

/-! ### 3. Almkvist–Guillera $1/\pi^2$ Series, Galois Conjugate, and Open Conjecture -/

/-- The `n`-th summand of Almkvist and Guillera's golden-ratio hypergeometric series for
$3 / \pi^2$ (Almkvist–Guillera, *Experiment. Math.* **21** (2012), 223–234). -/
noncomputable def almkvistGuilleraTerm (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ) *
    (20 * (61 - 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
      9 * (101 - 45 * Real.sqrt 5) * (n : ℝ) +
      3 * (56 - 25 * Real.sqrt 5)) *
    ((1 / Real.goldenRatio) ^ (15 * n) / (2 : ℝ) ^ (6 * n))

/-- Unfolding identity for `PaperLib.NumberTheory.almkvistGuilleraTerm`. -/
theorem almkvistGuilleraTerm_def (n : ℕ) :
    almkvistGuilleraTerm n =
      ((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ) *
        (20 * (61 - 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
          9 * (101 - 45 * Real.sqrt 5) * (n : ℝ) +
          3 * (56 - 25 * Real.sqrt 5)) *
        ((1 / Real.goldenRatio) ^ (15 * n) / (2 : ℝ) ^ (6 * n)) := by
  rfl

/-- The formal $\mathbb{Q}(\sqrt{5})$-Galois conjugate companion of
`PaperLib.NumberTheory.almkvistGuilleraTerm`, obtained under $\sqrt{5} \mapsto -\sqrt{5}$ (mapping
$1 / \varphi \mapsto -\varphi$). -/
noncomputable def almkvistGuilleraConjTerm (n : ℕ) : ℝ :=
  ((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ) *
    (20 * (61 + 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
      9 * (101 + 45 * Real.sqrt 5) * (n : ℝ) +
      3 * (56 + 25 * Real.sqrt 5)) *
    ((-Real.goldenRatio) ^ (15 * n) / (2 : ℝ) ^ (6 * n))

/-- Unfolding identity for `PaperLib.NumberTheory.almkvistGuilleraConjTerm`. -/
theorem almkvistGuilleraConjTerm_def (n : ℕ) :
    almkvistGuilleraConjTerm n =
      ((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ) *
        (20 * (61 + 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
          9 * (101 + 45 * Real.sqrt 5) * (n : ℝ) +
          3 * (56 + 25 * Real.sqrt 5)) *
        ((-Real.goldenRatio) ^ (15 * n) / (2 : ℝ) ^ (6 * n)) := by
  rfl

private lemma thousand_twenty_four_lt_goldenRatio_pow_fifteen :
    (1024 : ℝ) < Real.goldenRatio ^ 15 := by
  have hs5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi : (3 / 2 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  have hphi3 : (4 : ℝ) < Real.goldenRatio ^ 3 := by
    have hsq := Real.goldenRatio_sq
    nlinarith
  calc
    (1024 : ℝ) = (4 : ℝ) ^ 5 := by norm_num
    _ < (Real.goldenRatio ^ 3) ^ 5 := pow_lt_pow_left₀ hphi3 (by norm_num) (by norm_num)
    _ = Real.goldenRatio ^ 15 := by ring

private lemma ag_quad_coeff_pos :
    0 < 61 - 27 * Real.sqrt 5 ∧ 0 < 101 - 45 * Real.sqrt 5 ∧ 0 < 56 - 25 * Real.sqrt 5 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private lemma nat_sq_le_four_pow (n : ℕ) : n ^ 2 ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      have hk : (k + 2) ^ 2 ≤ 4 * (k + 1) ^ 2 := by
        zify; nlinarith [Nat.cast_nonneg (α := ℤ) k]
      exact hk.trans ((Nat.mul_le_mul_left 4 ih).trans_eq (by ring))

/-- Every summand `PaperLib.NumberTheory.almkvistGuilleraTerm n` of the Almkvist–Guillera series
is strictly positive. -/
theorem almkvistGuilleraTerm_pos (n : ℕ) : 0 < almkvistGuilleraTerm n := by
  rw [almkvistGuilleraTerm_def]
  obtain ⟨hc2, hc1, hc0⟩ := ag_quad_coeff_pos
  have hch2 : (0 : ℝ) < ((2 * n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch3 : (0 : ℝ) < ((3 * n).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpoly : 0 < 20 * (61 - 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
      9 * (101 - 45 * Real.sqrt 5) * (n : ℝ) + 3 * (56 - 25 * Real.sqrt 5) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hexp : 0 < (1 / Real.goldenRatio) ^ (15 * n) / (2 : ℝ) ^ (6 * n) := by
    have hphi := Real.goldenRatio_pos
    positivity
  positivity

/-- The Almkvist–Guillera series $\sum_{n=0}^\infty t_{\mathrm{AG}}(n)$ is unconditionally
summable in `ℝ`. -/
theorem summable_almkvistGuilleraTerm : Summable almkvistGuilleraTerm := by
  obtain ⟨hc2, hc1, hc0⟩ := ag_quad_coeff_pos
  let C : ℝ := 20 * (61 - 27 * Real.sqrt 5) + 9 * (101 - 45 * Real.sqrt 5) +
    3 * (56 - 25 * Real.sqrt 5)
  have hgeom : Summable (fun n : ℕ ↦ C * (1 / 8 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  refine Summable.of_nonneg_of_le (fun n ↦ (almkvistGuilleraTerm_pos n).le) (fun n ↦ ?_) hgeom
  rw [almkvistGuilleraTerm_def]
  have hb2 : ((2 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    exact_mod_cast Nat.choose_le_two_pow (2 * n) n
  have hb3 : ((3 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (3 * n) := by
    exact_mod_cast Nat.choose_le_two_pow (3 * n) n
  have hbin : ((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ) ≤ (2 : ℝ) ^ (11 * n) := by
    calc
      ((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ)
          ≤ ((2 : ℝ) ^ (2 * n)) ^ 4 * (2 : ℝ) ^ (3 * n) := by gcongr
      _ = (2 : ℝ) ^ (11 * n) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hnsq : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by exact_mod_cast nat_sq_le_four_pow n
  have hn1 : (n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast (show n ≤ n ^ 2 by nlinarith).trans (nat_sq_le_four_pow n)
  have h1le : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpoly : 20 * (61 - 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
      9 * (101 - 45 * Real.sqrt 5) * (n : ℝ) + 3 * (56 - 25 * Real.sqrt 5) ≤
      C * (4 : ℝ) ^ n := by dsimp [C]; nlinarith
  have hpoly_nn : 0 ≤ 20 * (61 - 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
      9 * (101 - 45 * Real.sqrt 5) * (n : ℝ) + 3 * (56 - 25 * Real.sqrt 5) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hphi15 : (1 / Real.goldenRatio) ^ (15 * n) ≤ (1 / 1024 : ℝ) ^ n := by
    rw [pow_mul]
    have hinv : (1 / Real.goldenRatio) ^ 15 ≤ 1 / 1024 := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by norm_num)
        thousand_twenty_four_lt_goldenRatio_pow_fifteen.le
    exact pow_le_pow_left₀ (by have := Real.goldenRatio_pos; positivity) hinv n
  have hexp : (1 / Real.goldenRatio) ^ (15 * n) / (2 : ℝ) ^ (6 * n) ≤
      (1 / 1024 : ℝ) ^ n / (2 : ℝ) ^ (6 * n) := by gcongr
  have hpow_eq : ∀ m : ℕ, (2 : ℝ) ^ (11 * m) * (C * (4 : ℝ) ^ m) *
      ((1 / 1024 : ℝ) ^ m / (2 : ℝ) ^ (6 * m)) = C * (1 / 8 : ℝ) ^ m := by
    intro m; induction m with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.mul_succ 11 k, Nat.mul_succ 6 k, pow_add (2 : ℝ) (11 * k) 11,
        pow_add (2 : ℝ) (6 * k) 6, pow_succ (4 : ℝ) k, pow_succ (1 / 1024 : ℝ) k,
        pow_succ (1 / 8 : ℝ) k]
      have hdiv : ((1 / 1024 : ℝ) ^ k * (1 / 1024)) / ((2 : ℝ) ^ (6 * k) * (2 : ℝ) ^ 6) =
          ((1 / 1024 : ℝ) ^ k / (2 : ℝ) ^ (6 * k)) * (1 / 65536) := by
        rw [mul_div_mul_comm]; norm_num
      rw [hdiv]; linear_combination (1 / 8 : ℝ) * ih
  rw [← hpow_eq n]
  gcongr

/-- Unconditional absolute convergence of the Almkvist–Guillera series. -/
theorem summable_norm_almkvistGuilleraTerm :
    Summable (fun n ↦ ‖almkvistGuilleraTerm n‖) := by
  have h_eq : (fun n ↦ ‖almkvistGuilleraTerm n‖) = almkvistGuilleraTerm :=
    funext fun n ↦ Real.norm_of_nonneg (almkvistGuilleraTerm_pos n).le
  rw [h_eq]
  exact summable_almkvistGuilleraTerm

/-- The formal $\mathbb{Q}(\sqrt{5})$-Galois conjugate series
$\sum_{n=0}^\infty t_{\mathrm{AG}}^{\ast}(n)$ diverges. -/
theorem not_summable_almkvistGuilleraConjTerm : ¬ Summable almkvistGuilleraConjTerm := by
  intro hs
  have hnorm : Filter.Tendsto (fun n ↦ ‖almkvistGuilleraConjTerm n‖) Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  have hge1 : ∀ n : ℕ, 1 ≤ ‖almkvistGuilleraConjTerm n‖ := by
    intro n
    rw [Real.norm_eq_abs, almkvistGuilleraConjTerm_def, abs_mul, abs_mul, abs_div]
    have hb2 : (1 : ℝ) ≤ ((2 * n).choose n : ℝ) ^ 4 :=
      one_le_pow₀ (by exact_mod_cast Nat.choose_pos (by omega))
    have hb3 : (1 : ℝ) ≤ ((3 * n).choose n : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hbin : (1 : ℝ) ≤ |((2 * n).choose n : ℝ) ^ 4 * ((3 * n).choose n : ℝ)| := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have hpoly : (1 : ℝ) ≤ |20 * (61 + 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
        9 * (101 + 45 * Real.sqrt 5) * (n : ℝ) + 3 * (56 + 25 * Real.sqrt 5)| := by
      have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hp : 1 ≤ 20 * (61 + 27 * Real.sqrt 5) * (n : ℝ) ^ 2 +
          9 * (101 + 45 * Real.sqrt 5) * (n : ℝ) + 3 * (56 + 25 * Real.sqrt 5) := by nlinarith
      rwa [abs_of_nonneg (by linarith)]
    have hexp : (1 : ℝ) ≤ |(-Real.goldenRatio) ^ (15 * n)| / |(2 : ℝ) ^ (6 * n)| := by
      rw [abs_pow, abs_neg, abs_of_pos Real.goldenRatio_pos, abs_of_pos (by positivity),
        pow_mul, pow_mul, ← div_pow]
      have hphi15 := thousand_twenty_four_lt_goldenRatio_pow_fifteen
      exact one_le_pow₀ (by norm_num at *; linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbin hpoly) hexp
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm (Filter.Eventually.of_forall hge1)
  linarith

/-- Almkvist and Guillera's open $1/\pi^2$ conjecture (Almkvist–Guillera, *Experiment. Math.*
**21** (2012), 223–234):
$$\sum_{n=0}^\infty \binom{2n}{n}^4 \binom{3n}{n}
  \bigl(20(61 - 27\sqrt{5})n^2 + 9(101 - 45\sqrt{5})n + 3(56 - 25\sqrt{5})\bigr)
  \frac{(1/\varphi)^{15n}}{2^{6n}} = \frac{3}{\pi^2}.$$ -/
def AlmkvistGuilleraPiSqConjecture : Prop :=
  ∑' n : ℕ, almkvistGuilleraTerm n = 3 / Real.pi ^ 2

/-- Unfolding equality for `PaperLib.NumberTheory.AlmkvistGuilleraPiSqConjecture`. -/
theorem almkvistGuilleraPiSqConjecture_def :
    AlmkvistGuilleraPiSqConjecture = (∑' n : ℕ, almkvistGuilleraTerm n = 3 / Real.pi ^ 2) := by
  rfl

@[simp, grind =]
theorem almkvistGuilleraPiSqConjecture_iff :
    AlmkvistGuilleraPiSqConjecture ↔ ∑' n : ℕ, almkvistGuilleraTerm n = 3 / Real.pi ^ 2 := by
  exact Iff.rfl

/-- Because `PaperLib.NumberTheory.almkvistGuilleraTerm` is unconditionally summable,
`PaperLib.NumberTheory.AlmkvistGuilleraPiSqConjecture` is equivalent to
`HasSum PaperLib.NumberTheory.almkvistGuilleraTerm (3 / Real.pi ^ 2)` (free of `tsum` default
totalization). -/
theorem almkvistGuilleraPiSqConjecture_iff_hasSum :
    AlmkvistGuilleraPiSqConjecture ↔ HasSum almkvistGuilleraTerm (3 / Real.pi ^ 2) := by
  rw [almkvistGuilleraPiSqConjecture_iff]
  exact ⟨fun h ↦ h ▸ summable_almkvistGuilleraTerm.hasSum, HasSum.tsum_eq⟩

end NumberTheory

end PaperLib
