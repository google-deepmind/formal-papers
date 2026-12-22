module

public import PaperLib.Analysis.QCalculus.QBinomial

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Generalized $r$-Parameter Truncated Pentagonal Series

Foundational development of the generalized $r$-parameter truncated pentagonal number theorem, its
algebraic Kolitsch--Yao bridge at $r = 1$, tail-series recurrences, finite truncation formulas, and
the convergent $k \to \infty$ limit:

1. **Truncation polynomials and multi-base $q$-Pochhammer products (`CommRing R`)**:
   `QSeries.pentagonalTruncPoly`, specializations for $r = 0, 1, 2, 3, 4$, evaluation at $j = 0$
   recovering $(t; q)_r$, and the multi-base product factorization
   $\prod_{i = 0}^{r - 1} (t q^i; q^r)_j = (t; q)_{r j}$.
2. **Truncated pentagonal summands and Kolitsch--Yao bridge (`Field K`)**:
   `QSeries.truncatedPentagonalTerm`, its $j = 0$ value $(t; q)_r$, and the finite telescoping
   identity linking Kolitsch--Yao sums with $r = 1$ truncated pentagonal partial sums.
3. **Tail series, recurrences, finite truncation, and $k \to \infty$ limit (`NormedField 𝕜`)**:
   the tail series `QSeries.pentagonalTailU` and `QSeries.pentagonalTailV`, their coupled
   recurrences, the exact tail representation for arbitrary $r \in \mathbb{N}$ and
   $\lVert q \rVert < 1$, the finite truncation identity with remainder
   `QSeries.truncatedPentagonalRhsTerm` for $\lVert t q^{r k} \rVert < 1$, and unconditional
   convergence of $\sum_{j = 0}^\infty T_r(t, q; j)$ to $(t; q)_\infty$ for $r \ge 1$,
   $\lVert q \rVert < 1$, and arbitrary $t \in \mathbb{k}$.
4. **Concrete non-vacuity and sharpness witnesses on $\mathbb{C}$**:
   convergent evaluation at $(r, t, q) = (2, 1 / 4, 1 / 2)$, finite truncation witness at $k = 2$,
   and divergence of the remainder series at $r = 2, k = 1, q = 1 / 2, t = (1 / 2)^{-5 / 2}$.

## Main declarations

* `QSeries.pentagonalTruncPoly`, `QSeries.pentagonalTruncPoly_def`,
  `QSeries.pentagonalTruncPoly_zero_left`, `QSeries.pentagonalTruncPoly_zero_mid`,
  `QSeries.pentagonalTruncPoly_zero`, `QSeries.pentagonalTruncPoly_one`,
  `QSeries.pentagonalTruncPoly_two`, `QSeries.pentagonalTruncPoly_three`,
  `QSeries.pentagonalTruncPoly_four`, `QSeries.qPochhammer_prod_fin_pow`.
* `QSeries.truncatedPentagonalTerm`, `QSeries.truncatedPentagonalTerm_def`,
  `QSeries.truncatedPentagonalTerm_zero`,
  `QSeries.qPochhammer_mul_sum_kolitsch_eq_sum_truncatedPentagonalTerm`.
* `QSeries.pentagonalTailU`, `QSeries.pentagonalTailV`, `QSeries.pentagonalTailU_def`,
  `QSeries.pentagonalTailV_def`, `QSeries.summable_norm_pentagonalTailU`,
  `QSeries.summable_pentagonalTailU`, `QSeries.summable_norm_pentagonalTailV`,
  `QSeries.summable_pentagonalTailV`, `QSeries.pentagonalTail_relationA`,
  `QSeries.pentagonalTail_relationB`, `QSeries.pentagonalTailU_base`,
  `QSeries.pentagonalTailU_step`, `QSeries.sum_truncatedPentagonalTerm_eq_add_pentagonalTailU`.
* `QSeries.truncatedPentagonalRhsTerm`, `QSeries.truncatedPentagonalRhsTerm_def`,
  `QSeries.truncatedPentagonalRhsTerm_zero`,
  `QSeries.summable_norm_truncatedPentagonalRhsTerm`,
  `QSeries.summable_truncatedPentagonalRhsTerm`,
  `QSeries.qPochhammerInf_mul_tsum_truncatedPentagonalRhsTerm`,
  `QSeries.sum_truncatedPentagonalTerm_eq_mul`,
  `QSeries.inv_qPochhammerInf_mul_sum_truncatedPentagonalTerm`.
* `QSeries.summable_norm_truncatedPentagonalTerm`, `QSeries.summable_truncatedPentagonalTerm`,
  `QSeries.hasSum_truncatedPentagonalTerm`, `QSeries.tsum_truncatedPentagonalTerm`.
* `QSeries.hasSum_truncatedPentagonalTerm_witness_half`,
  `QSeries.sum_truncatedPentagonalTerm_witness`,
  `QSeries.not_summable_truncatedPentagonalRhsTerm_witness`.

## References

* John M. Campbell, *Extensions of the truncated pentagonal number theorem*, arXiv:2504.04697
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QSeries

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [choose_two_succ]; linarith

/-! ### Part 1: Truncation Polynomials and Multi-Base Pochhammer Products -/

section PolynomialHelpers

variable {R : Type*} [CommRing R]

/-- The $r$-parameter truncation polynomial
$1 - t q^{(r + 1) j} \sum_{s = 0}^{r - 1} q^{(j + 1) s} (t q^{r j}; q)_s$ in a commutative ring
`R`. -/
def pentagonalTruncPoly (r : ℕ) (t q : R) (j : ℕ) : R :=
  1 - t * q ^ ((r + 1) * j) *
    ∑ s ∈ Finset.range r, q ^ ((j + 1) * s) * TauCeti.qPochhammer (t * q ^ (r * j)) q s

/-- Defining sum expansion for `QSeries.pentagonalTruncPoly`. -/
theorem pentagonalTruncPoly_def (r : ℕ) (t q : R) (j : ℕ) :
    pentagonalTruncPoly r t q j =
      1 - t * q ^ ((r + 1) * j) *
        ∑ s ∈ Finset.range r, q ^ ((j + 1) * s) * TauCeti.qPochhammer (t * q ^ (r * j)) q s :=
  rfl

/-- At $r = 0$, `QSeries.pentagonalTruncPoly 0 t q j` evaluates to `1`. -/
@[simp]
theorem pentagonalTruncPoly_zero_left (t q : R) (j : ℕ) :
    pentagonalTruncPoly 0 t q j = 1 := by
  simp [pentagonalTruncPoly_def]

/-- At $t = 0$, `QSeries.pentagonalTruncPoly r 0 q j` evaluates to `1`. -/
@[simp]
theorem pentagonalTruncPoly_zero_mid (r : ℕ) (q : R) (j : ℕ) :
    pentagonalTruncPoly r 0 q j = 1 := by
  simp [pentagonalTruncPoly_def]

/-- At $j = 0$, `QSeries.pentagonalTruncPoly r t q 0` evaluates to $(t; q)_r$ for all `r : ℕ`. -/
@[simp]
theorem pentagonalTruncPoly_zero (r : ℕ) (t q : R) :
    pentagonalTruncPoly r t q 0 = TauCeti.qPochhammer t q r := by
  rw [pentagonalTruncPoly_def]
  simp only [mul_zero, pow_zero, mul_one, zero_add, one_mul]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, TauCeti.qPochhammer_succ]
    ring

/-- Explicit expansion of `QSeries.pentagonalTruncPoly` for $r = 1$. -/
theorem pentagonalTruncPoly_one (t q : R) (j : ℕ) :
    pentagonalTruncPoly 1 t q j = 1 - t * q ^ (2 * j) := by
  rw [pentagonalTruncPoly_def]
  simp only [Finset.sum_range_one, mul_zero, pow_zero, TauCeti.qPochhammer_zero, mul_one]

/-- Explicit expansion of `QSeries.pentagonalTruncPoly` for $r = 2$. -/
theorem pentagonalTruncPoly_two (t q : R) (j : ℕ) :
    pentagonalTruncPoly 2 t q j =
      1 - t * q ^ (3 * j) - t * q ^ (4 * j + 1) + t ^ 2 * q ^ (6 * j + 1) := by
  rw [pentagonalTruncPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_zero, pow_zero, TauCeti.qPochhammer_zero, mul_one, TauCeti.qPochhammer_one]
  have h1 : q ^ (3 * j) * q ^ (j + 1) = q ^ (4 * j + 1) := by rw [← pow_add]; congr 1; ring
  have h2 : q ^ (4 * j + 1) * q ^ (2 * j) = q ^ (6 * j + 1) := by rw [← pow_add]; congr 1; ring
  calc 1 - t * q ^ ((2 + 1) * j) * (1 + q ^ (j + 1) * (1 - t * q ^ (2 * j)))
      = 1 - t * q ^ (3 * j) - t * (q ^ (3 * j) * q ^ (j + 1)) +
          t ^ 2 * ((q ^ (3 * j) * q ^ (j + 1)) * q ^ (2 * j)) := by ring
    _ = 1 - t * q ^ (3 * j) - t * q ^ (4 * j + 1) + t ^ 2 * q ^ (6 * j + 1) := by rw [h1, h2]

/-- Explicit expansion of `QSeries.pentagonalTruncPoly` for $r = 3$. -/
theorem pentagonalTruncPoly_three (t q : R) (j : ℕ) :
    pentagonalTruncPoly 3 t q j =
      1 - t * q ^ (4 * j) - t * q ^ (5 * j + 1) - t * q ^ (6 * j + 2) +
        t ^ 2 * q ^ (8 * j + 1) + t ^ 2 * q ^ (9 * j + 2) + t ^ 2 * q ^ (9 * j + 3) -
        t ^ 3 * q ^ (12 * j + 3) := by
  rw [pentagonalTruncPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_zero, pow_zero, TauCeti.qPochhammer_zero, mul_one, one_mul,
    TauCeti.qPochhammer_succ, pow_one]
  have hpow : ∀ a b : ℕ, q ^ a * q ^ b = q ^ (a + b) := fun a b ↦ (pow_add q a b).symm
  calc 1 - t * q ^ ((3 + 1) * j) * (1 + q ^ (j + 1) * (1 - t * q ^ (3 * j)) +
          q ^ ((j + 1) * 2) * ((1 - t * q ^ (3 * j)) * (1 - t * q ^ (3 * j) * q)))
      = 1 - t * q ^ (4 * j) - t * (q ^ (4 * j) * q ^ (j + 1)) -
          t * (q ^ (4 * j) * q ^ (2 * j + 2)) +
          t ^ 2 * (q ^ (4 * j) * q ^ (j + 1) * q ^ (3 * j)) +
          t ^ 2 * (q ^ (4 * j) * q ^ (2 * j + 2) * q ^ (3 * j)) +
          t ^ 2 * (q ^ (4 * j) * q ^ (2 * j + 2) * q ^ (3 * j) * q ^ 1) -
          t ^ 3 * (q ^ (4 * j) * q ^ (2 * j + 2) * q ^ (3 * j) * q ^ (3 * j) * q ^ 1) := by
        simp only [show (j + 1) * 2 = 2 * j + 2 by ring]; ring
    _ = _ := by
        simp only [hpow]
        have he1 : 4 * j + (j + 1) = 5 * j + 1 := by ring
        have he2 : 4 * j + (2 * j + 2) = 6 * j + 2 := by ring
        have he3 : 4 * j + (j + 1) + 3 * j = 8 * j + 1 := by ring
        have he4 : 4 * j + (2 * j + 2) + 3 * j = 9 * j + 2 := by ring
        have he5 : 4 * j + (2 * j + 2) + 3 * j + 1 = 9 * j + 3 := by ring
        have he6 : 4 * j + (2 * j + 2) + 3 * j + 3 * j + 1 = 12 * j + 3 := by ring
        rw [he6, he5, he4, he3, he2, he1]

/-- Explicit expansion of `QSeries.pentagonalTruncPoly` for $r = 4$. -/
theorem pentagonalTruncPoly_four (t q : R) (j : ℕ) :
    pentagonalTruncPoly 4 t q j =
      1 - t * q ^ (5 * j) - t * q ^ (6 * j + 1) - t * q ^ (7 * j + 2) - t * q ^ (8 * j + 3) +
        t ^ 2 * q ^ (10 * j + 1) + t ^ 2 * q ^ (11 * j + 2) + t ^ 2 * q ^ (11 * j + 3) +
        t ^ 2 * q ^ (12 * j + 3) + t ^ 2 * q ^ (12 * j + 4) + t ^ 2 * q ^ (12 * j + 5) -
        t ^ 3 * q ^ (15 * j + 3) - t ^ 3 * q ^ (16 * j + 4) - t ^ 3 * q ^ (16 * j + 5) -
        t ^ 3 * q ^ (16 * j + 6) + t ^ 4 * q ^ (20 * j + 6) := by
  rw [pentagonalTruncPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_zero, pow_zero, TauCeti.qPochhammer_zero, mul_one, one_mul,
    TauCeti.qPochhammer_succ, pow_one]
  have hpow : ∀ a b : ℕ, q ^ a * q ^ b = q ^ (a + b) := fun a b ↦ (pow_add q a b).symm
  have hp2 : (j + 1) * 2 = 2 * j + 2 := by ring
  have hp3 : (j + 1) * 3 = 3 * j + 3 := by ring
  rw [hp2, hp3]
  calc 1 - t * q ^ ((4 + 1) * j) * (1 + q ^ (j + 1) * (1 - t * q ^ (4 * j)) +
          q ^ (2 * j + 2) * ((1 - t * q ^ (4 * j)) * (1 - t * q ^ (4 * j) * q)) +
          q ^ (3 * j + 3) * ((1 - t * q ^ (4 * j)) * (1 - t * q ^ (4 * j) * q) *
            (1 - t * q ^ (4 * j) * q ^ 2)))
      = 1 - t * q ^ (5 * j) - t * (q ^ (5 * j) * q ^ (j + 1)) -
          t * (q ^ (5 * j) * q ^ (2 * j + 2)) - t * (q ^ (5 * j) * q ^ (3 * j + 3)) +
          t ^ 2 * (q ^ (5 * j) * q ^ (j + 1) * q ^ (4 * j)) +
          t ^ 2 * (q ^ (5 * j) * q ^ (2 * j + 2) * q ^ (4 * j)) +
          t ^ 2 * (q ^ (5 * j) * q ^ (2 * j + 2) * q ^ (4 * j) * q ^ 1) +
          t ^ 2 * (q ^ (5 * j) * q ^ (3 * j + 3) * q ^ (4 * j)) +
          t ^ 2 * (q ^ (5 * j) * q ^ (3 * j + 3) * q ^ (4 * j) * q ^ 1) +
          t ^ 2 * (q ^ (5 * j) * q ^ (3 * j + 3) * q ^ (4 * j) * q ^ 2) -
          t ^ 3 * (q ^ (5 * j) * q ^ (2 * j + 2) * q ^ (4 * j) * q ^ (4 * j) * q ^ 1) -
          t ^ 3 * (q ^ (5 * j) * q ^ (3 * j + 3) * q ^ (4 * j) * q ^ (4 * j) * q ^ 1) -
          t ^ 3 * (q ^ (5 * j) * q ^ (3 * j + 3) * q ^ (4 * j) * q ^ (4 * j) * q ^ 2) -
          t ^ 3 * (q ^ (5 * j) * q ^ (3 * j + 3) * q ^ (4 * j) * q ^ (4 * j) * q ^ 1 * q ^ 2) +
          t ^ 4 * (q ^ (5 * j) * q ^ (3 * j + 3) * q ^ (4 * j) * q ^ (4 * j) * q ^ (4 * j) *
            q ^ 1 * q ^ 2) := by
        ring
    _ = _ := by
        simp only [hpow]
        have he1 : 5 * j + (j + 1) = 6 * j + 1 := by ring
        have he2 : 5 * j + (2 * j + 2) = 7 * j + 2 := by ring
        have he3 : 5 * j + (3 * j + 3) = 8 * j + 3 := by ring
        have he4 : 5 * j + (j + 1) + 4 * j = 10 * j + 1 := by ring
        have he5 : 5 * j + (2 * j + 2) + 4 * j = 11 * j + 2 := by ring
        have he6 : 5 * j + (2 * j + 2) + 4 * j + 1 = 11 * j + 3 := by ring
        have he7 : 5 * j + (3 * j + 3) + 4 * j = 12 * j + 3 := by ring
        have he8 : 5 * j + (3 * j + 3) + 4 * j + 1 = 12 * j + 4 := by ring
        have he9 : 5 * j + (3 * j + 3) + 4 * j + 2 = 12 * j + 5 := by ring
        have he10 : 5 * j + (2 * j + 2) + 4 * j + 4 * j + 1 = 15 * j + 3 := by ring
        have he11 : 5 * j + (3 * j + 3) + 4 * j + 4 * j + 1 = 16 * j + 4 := by ring
        have he12 : 5 * j + (3 * j + 3) + 4 * j + 4 * j + 2 = 16 * j + 5 := by ring
        have he13 : 5 * j + (3 * j + 3) + 4 * j + 4 * j + 1 + 2 = 16 * j + 6 := by ring
        have he14 : 5 * j + (3 * j + 3) + 4 * j + 4 * j + 4 * j + 1 + 2 = 20 * j + 6 := by ring
        rw [he14, he13, he12, he11, he10, he9, he8, he7, he6, he5, he4, he3, he2, he1]

/-- Multi-base finite $q$-Pochhammer factorization
$\prod_{i = 0}^{r - 1} (t q^i; q^r)_j = (t; q)_{r j}$ in any commutative ring `R`. -/
theorem qPochhammer_prod_fin_pow (r : ℕ) (t q : R) (j : ℕ) :
    ∏ i : Fin r, TauCeti.qPochhammer (t * q ^ (i : ℕ)) (q ^ r) j =
      TauCeti.qPochhammer t q (r * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp_rw [TauCeti.qPochhammer_succ, Finset.prod_mul_distrib, ih, ← pow_mul, mul_assoc,
      ← pow_add, Fin.prod_univ_eq_prod_range (fun i ↦ 1 - t * q ^ (i + r * j)) r]
    rw [Nat.mul_succ, TauCeti.qPochhammer_add, TauCeti.qPochhammer_def (t * q ^ (r * j))]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_comm i (r * j), pow_add, mul_assoc]

end PolynomialHelpers

/-! ### Part 2: Truncated Pentagonal Summands and Kolitsch--Yao Algebraic Bridge -/

section FieldAlgebra

variable {K : Type*} [Field K]

/-- The $j$-th summand of the generalized $r$-parameter truncated pentagonal series over a field
`K`:
$(-1)^j q^{(2r + 1)\binom{j}{2} + r j} t^j \frac{(t; q)_{r j}}{(q; q)_j} P_r(t, q; j)$. -/
def truncatedPentagonalTerm (r : ℕ) (t q : K) (j : ℕ) : K :=
  (-1 : K) ^ j * q ^ ((2 * r + 1) * j.choose 2 + r * j) * t ^ j *
    (TauCeti.qPochhammer t q (r * j) / TauCeti.qPochhammer q q j) *
    pentagonalTruncPoly r t q j

/-- Defining product formula for `QSeries.truncatedPentagonalTerm`. -/
theorem truncatedPentagonalTerm_def (r : ℕ) (t q : K) (j : ℕ) :
    truncatedPentagonalTerm r t q j =
      (-1 : K) ^ j * q ^ ((2 * r + 1) * j.choose 2 + r * j) * t ^ j *
        (TauCeti.qPochhammer t q (r * j) / TauCeti.qPochhammer q q j) *
        pentagonalTruncPoly r t q j :=
  rfl

/-- At $j = 0$, `QSeries.truncatedPentagonalTerm r t q 0` evaluates to $(t; q)_r$. -/
@[simp]
theorem truncatedPentagonalTerm_zero (r : ℕ) (t q : K) :
    truncatedPentagonalTerm r t q 0 = TauCeti.qPochhammer t q r := by
  simp [truncatedPentagonalTerm_def]

private lemma kolitsch_sum_step (t q : K) {m : ℕ}
    (hm : ∀ j < m + 2, TauCeti.qPochhammer q q j ≠ 0) :
    TauCeti.qPochhammer t q (m + 2) *
        (∑ j ∈ Finset.range (m + 2),
          (-1 : K) ^ j * q ^ ((m + 2) * j + j.choose 2) * t ^ j / TauCeti.qPochhammer q q j) -
      TauCeti.qPochhammer t q (m + 1) *
        (∑ j ∈ Finset.range (m + 1),
          (-1 : K) ^ j * q ^ ((m + 1) * j + j.choose 2) * t ^ j / TauCeti.qPochhammer q q j) =
      truncatedPentagonalTerm 1 t q (m + 1) := by
  let a : ℕ → K := fun j ↦
    (-1 : K) ^ j * q ^ ((m + 1) * j + j.choose 2) * t ^ j / TauCeti.qPochhammer q q j
  have htel : ∀ j ∈ Finset.range (m + 1),
      ((1 - t * q ^ (m + 1)) * q ^ j - 1) * a j =
        (if j = 0 then 0 else a (j - 1) * t * q ^ (m + j)) - a j * t * q ^ (m + 1 + j) := by
    intro j hj
    have hj_lt : j < m + 2 := (Finset.mem_range.mp hj).trans (Nat.lt_succ_self _)
    cases j with
    | zero =>
      simp only [↓reduceIte, pow_zero, mul_one, add_zero, a]
      ring
    | succ j =>
      have hqm1 : TauCeti.qPochhammer q q (j + 1) ≠ 0 := hm (j + 1) hj_lt
      have hqj : 1 - q * q ^ j ≠ 0 := by
        rw [TauCeti.qPochhammer_succ] at hqm1
        exact right_ne_zero_of_mul hqm1
      have ha_shift : -(1 - q ^ (j + 1)) * a (j + 1) = a j * t * q ^ (m + (j + 1)) := by
        dsimp only [a]
        rw [TauCeti.qPochhammer_succ q q j, pow_succ' q j, pow_succ (-1 : K) j,
          pow_succ t j, choose_two_succ]
        have hexp : (m + 1) * (j + 1) + (j.choose 2 + j) =
            ((m + 1) * j + j.choose 2) + (m + (j + 1)) := by ring
        rw [hexp, pow_add]
        field_simp [hm j (Nat.lt_of_succ_lt hj_lt), hqj]
      have hsplit : (1 - t * q ^ (m + 1)) * q ^ (j + 1) - 1 =
          -(1 - q ^ (j + 1)) - t * q ^ (m + 1 + (j + 1)) := by ring
      rw [hsplit, sub_mul, ha_shift]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hsum_tel : ∑ j ∈ Finset.range (m + 1), ((1 - t * q ^ (m + 1)) * q ^ j - 1) * a j =
      -a m * t * q ^ (2 * m + 1) := by
    rw [Finset.sum_congr rfl htel]
    have hshift : ∀ j : ℕ,
        (if j = 0 then (0 : K) else a (j - 1) * t * q ^ (m + j)) - a j * t * q ^ (m + 1 + j) =
          (fun i ↦ if i = 0 then (0 : K) else a (i - 1) * t * q ^ (m + i)) j -
            (fun i ↦ if i = 0 then (0 : K) else a (i - 1) * t * q ^ (m + i)) (j + 1) := by
      intro j
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show m + 1 + j = m + (j + 1) by ring]
    rw [Finset.sum_congr rfl fun j _ ↦ hshift j, Finset.sum_range_sub']
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, zero_sub]
    rw [show m + (m + 1) = 2 * m + 1 by ring]
    ring
  have hdiff : TauCeti.qPochhammer t q (m + 2) *
      (∑ j ∈ Finset.range (m + 2),
        (-1 : K) ^ j * q ^ ((m + 2) * j + j.choose 2) * t ^ j / TauCeti.qPochhammer q q j) -
      TauCeti.qPochhammer t q (m + 1) *
        (∑ j ∈ Finset.range (m + 1),
          (-1 : K) ^ j * q ^ ((m + 1) * j + j.choose 2) * t ^ j / TauCeti.qPochhammer q q j) =
      TauCeti.qPochhammer t q (m + 1) *
        ((-a m * t * q ^ (2 * m + 1)) +
          (1 - t * q ^ (m + 1)) *
            ((-1 : K) ^ (m + 1) * q ^ ((m + 2) * (m + 1) + (m + 1).choose 2) * t ^ (m + 1) /
              TauCeti.qPochhammer q q (m + 1))) := by
    rw [Finset.sum_range_succ, TauCeti.qPochhammer_succ t q (m + 1)]
    have hq_split : ∀ j : ℕ,
        (-1 : K) ^ j * q ^ ((m + 2) * j + j.choose 2) * t ^ j / TauCeti.qPochhammer q q j =
          q ^ j * a j := fun j ↦ by
      dsimp only [a]
      rw [show (m + 2) * j + j.choose 2 = ((m + 1) * j + j.choose 2) + j by ring, pow_add]
      ring
    calc TauCeti.qPochhammer t q (m + 1) * (1 - t * q ^ (m + 1)) *
          ((∑ j ∈ Finset.range (m + 1),
              (-1 : K) ^ j * q ^ ((m + 2) * j + j.choose 2) * t ^ j / TauCeti.qPochhammer q q j) +
            (-1 : K) ^ (m + 1) * q ^ ((m + 2) * (m + 1) + (m + 1).choose 2) * t ^ (m + 1) /
              TauCeti.qPochhammer q q (m + 1)) -
          TauCeti.qPochhammer t q (m + 1) * ∑ j ∈ Finset.range (m + 1), a j
        = TauCeti.qPochhammer t q (m + 1) *
            ((∑ j ∈ Finset.range (m + 1), ((1 - t * q ^ (m + 1)) * q ^ j - 1) * a j) +
              (1 - t * q ^ (m + 1)) *
                ((-1 : K) ^ (m + 1) * q ^ ((m + 2) * (m + 1) + (m + 1).choose 2) * t ^ (m + 1) /
                  TauCeti.qPochhammer q q (m + 1))) := by
          rw [Finset.sum_congr rfl fun j _ ↦ hq_split j,
            mul_assoc (TauCeti.qPochhammer t q (m + 1)), ← mul_sub]
          congr 1
          rw [mul_add, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring) (by ring)
      _ = _ := by rw [hsum_tel]
  rw [hdiff, truncatedPentagonalTerm_def, pentagonalTruncPoly_one, one_mul,
    show (2 * 1 + 1) * (m + 1).choose 2 + (m + 1) = 3 * (m + 1).choose 2 + (m + 1) by ring]
  have hqm : TauCeti.qPochhammer q q m ≠ 0 := hm m (by omega)
  have hqm1 : TauCeti.qPochhammer q q (m + 1) ≠ 0 := hm (m + 1) (Nat.lt_succ_self _)
  have hexp1 : (m + 1) * m + m.choose 2 + (2 * m + 1) = 3 * (m + 1).choose 2 + (m + 1) := by
    have h2 : 2 * m.choose 2 + m = m ^ 2 := two_mul_choose_two_add m
    rw [choose_two_succ]
    linarith
  have hexp2 : (m + 2) * (m + 1) + (m + 1).choose 2 =
      (3 * (m + 1).choose 2 + (m + 1)) + (m + 1) := by
    have h2 : 2 * (m + 1).choose 2 + (m + 1) = (m + 1) ^ 2 := two_mul_choose_two_add (m + 1)
    linarith
  rw [show (-1 : K) ^ (m + 1) * q ^ (3 * (m + 1).choose 2 + (m + 1)) * t ^ (m + 1) *
        (TauCeti.qPochhammer t q (m + 1) / TauCeti.qPochhammer q q (m + 1)) *
        (1 - t * q ^ (2 * (m + 1))) =
      TauCeti.qPochhammer t q (m + 1) *
        ((-1 : K) ^ (m + 1) * q ^ (3 * (m + 1).choose 2 + (m + 1)) * t ^ (m + 1) *
          (1 - t * q ^ (2 * (m + 1))) / TauCeti.qPochhammer q q (m + 1)) by ring]
  congr 1
  dsimp only [a]
  rw [TauCeti.qPochhammer_succ q q m]
  have h1q : 1 - q * q ^ m ≠ 0 := right_ne_zero_of_mul (TauCeti.qPochhammer_succ q q m ▸ hqm1)
  rw [show -((-1 : K) ^ m * q ^ ((m + 1) * m + m.choose 2) * t ^ m / TauCeti.qPochhammer q q m) *
        t * q ^ (2 * m + 1) =
      (-1 : K) ^ (m + 1) * q ^ (3 * (m + 1).choose 2 + (m + 1)) * t ^ (m + 1) *
        (1 - q * q ^ m) / (TauCeti.qPochhammer q q m * (1 - q * q ^ m)) by
    rw [pow_succ (-1 : K) m, pow_succ t m, ← hexp1, pow_add]
    field_simp [hqm, h1q]
    ring]
  rw [hexp2, pow_add q (3 * (m + 1).choose 2 + (m + 1)) (m + 1),
    show 2 * (m + 1) = (m + 1) + (m + 1) by ring, pow_add q (m + 1) (m + 1), pow_succ' q m]
  field_simp [hqm, h1q]
  ring

/-- Kolitsch--Yao algebraic bridge over any field `K`: whenever $(q; q)_j \ne 0$ for all $j < k$,
$(t; q)_k \sum_{j = 0}^{k - 1} \frac{(-1)^j q^{k j + \binom{j}{2}} t^j}{(q; q)_j} =
\sum_{j = 0}^{k - 1} T_1(t, q; j)$. -/
theorem qPochhammer_mul_sum_kolitsch_eq_sum_truncatedPentagonalTerm (t q : K) (k : ℕ)
    (hq : ∀ j < k, TauCeti.qPochhammer q q j ≠ 0) :
    TauCeti.qPochhammer t q k *
        ∑ j ∈ Finset.range k,
          (-1 : K) ^ j * q ^ (k * j + j.choose 2) * t ^ j / TauCeti.qPochhammer q q j =
      ∑ j ∈ Finset.range k, truncatedPentagonalTerm 1 t q j := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have ih' := ih fun j hj ↦ hq j (Nat.lt_succ_of_lt hj)
      rw [Finset.sum_range_succ (fun j ↦ truncatedPentagonalTerm 1 t q j) (m + 1), ← ih',
        ← kolitsch_sum_step t q hq]
      ring

end FieldAlgebra

/-! ### Part 3: Tail Series, Recurrences, and Finite Truncation Theorems -/

section TailDefs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- First pentagonal tail series $U_r(t, q; k) = \sum_{j = 0}^\infty q^{k j} (t; q)_{r k + j}$. -/
noncomputable def pentagonalTailU (r : ℕ) (t q : 𝕜) (k : ℕ) : 𝕜 :=
  ∑' j : ℕ, q ^ (k * j) * TauCeti.qPochhammer t q (r * k + j)

/-- Defining infinite-sum formula for `QSeries.pentagonalTailU`. -/
theorem pentagonalTailU_def (r : ℕ) (t q : 𝕜) (k : ℕ) :
    pentagonalTailU r t q k = ∑' j : ℕ, q ^ (k * j) * TauCeti.qPochhammer t q (r * k + j) :=
  rfl

/-- Second pentagonal tail series
$V_r(t, q; k) = \sum_{j = 0}^\infty q^{(k + 1) j} (t; q)_{r k + j}$. -/
noncomputable def pentagonalTailV (r : ℕ) (t q : 𝕜) (k : ℕ) : 𝕜 :=
  ∑' j : ℕ, q ^ ((k + 1) * j) * TauCeti.qPochhammer t q (r * k + j)

/-- Defining infinite-sum formula for `QSeries.pentagonalTailV`. -/
theorem pentagonalTailV_def (r : ℕ) (t q : 𝕜) (k : ℕ) :
    pentagonalTailV r t q k =
      ∑' j : ℕ, q ^ ((k + 1) * j) * TauCeti.qPochhammer t q (r * k + j) :=
  rfl

/-- Absolute summability of `QSeries.pentagonalTailU` for $1 \le k$ and $\lVert q \rVert < 1$. -/
theorem summable_norm_pentagonalTailU (r : ℕ) (t : 𝕜) {q : 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ ‖q ^ (k * j) * TauCeti.qPochhammer t q (r * k + j)‖ := by
  have hqk : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) k) hqk).mul_right
      (Real.exp (‖t‖ / (1 - ‖q‖))))
  rw [norm_mul, norm_pow, pow_mul]
  exact mul_le_mul_of_nonneg_left (QCalculus.norm_qPochhammer_le_exp t hq (r * k + j))
    (pow_nonneg (pow_nonneg (norm_nonneg q) k) j)

/-- Absolute summability of `QSeries.pentagonalTailV` for all $k \in \mathbb{N}$ and
$\lVert q \rVert < 1$. -/
theorem summable_norm_pentagonalTailV (r : ℕ) (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable fun j : ℕ ↦ ‖q ^ ((k + 1) * j) * TauCeti.qPochhammer t q (r * k + j)‖ := by
  have hqkp : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) (k + 1)) hqkp).mul_right
      (Real.exp (‖t‖ / (1 - ‖q‖))))
  rw [norm_mul, norm_pow, pow_mul]
  exact mul_le_mul_of_nonneg_left (QCalculus.norm_qPochhammer_le_exp t hq (r * k + j))
    (pow_nonneg (pow_nonneg (norm_nonneg q) (k + 1)) j)

/-- The $n$-th remainder summand in the finite truncated pentagonal theorem:
$\mathbf{1}_{n \ge 1} \frac{q^{\binom{k}{2} + r k n} t^n}{(q; q)_n} \binom{n - 1}{k - 1}_q$.
Explicitly guarded at $n = 0$ so $(0 - 1, 1 - 1) = (0, 0)$ does not spuriously emit $1$. -/
noncomputable def truncatedPentagonalRhsTerm (r : ℕ) (t q : 𝕜) (k n : ℕ) : 𝕜 :=
  if n = 0 then 0
  else q ^ (k.choose 2 + r * k * n) * t ^ n / TauCeti.qPochhammer q q n *
    QAnalogue.qBinom q (n - 1) (k - 1)

/-- Defining formula for `QSeries.truncatedPentagonalRhsTerm`. -/
theorem truncatedPentagonalRhsTerm_def (r : ℕ) (t q : 𝕜) (k n : ℕ) :
    truncatedPentagonalRhsTerm r t q k n =
      if n = 0 then 0
      else q ^ (k.choose 2 + r * k * n) * t ^ n / TauCeti.qPochhammer q q n *
        QAnalogue.qBinom q (n - 1) (k - 1) :=
  rfl

/-- At $n = 0$, `QSeries.truncatedPentagonalRhsTerm r t q k 0` vanishes. -/
@[simp]
theorem truncatedPentagonalRhsTerm_zero (r : ℕ) (t q : 𝕜) (k : ℕ) :
    truncatedPentagonalRhsTerm r t q k 0 = 0 := by
  simp [truncatedPentagonalRhsTerm_def]

private lemma truncatedPentagonalRhsTerm_eq_zero_of_lt (r : ℕ) (t q : 𝕜) {k n : ℕ} (hk : 1 ≤ k)
    (hnk : n < k) : truncatedPentagonalRhsTerm r t q k n = 0 := by
  rw [truncatedPentagonalRhsTerm_def]
  split_ifs with h0
  · rfl
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]

private lemma truncatedPentagonalRhsTerm_add (r : ℕ) (t : 𝕜) {q : 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hq : ‖q‖ < 1) (m : ℕ) :
    truncatedPentagonalRhsTerm r t q k (m + k) =
      (q ^ (k.choose 2 + r * k ^ 2) * t ^ k / TauCeti.qPochhammer q q (k - 1)) *
        ((t * q ^ (r * k)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + k))⁻¹) := by
  have hmk0 : m + k ≠ 0 := by omega
  have hmk_pred : m + k - 1 + 1 = m + k := by omega
  have hle : k - 1 ≤ m + k - 1 := by omega
  have hsub : m + k - 1 - (k - 1) = m := by omega
  rw [truncatedPentagonalRhsTerm_def]
  simp only [hmk0, ↓reduceIte]
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hle, hsub]
  have hq_pred : TauCeti.qPochhammer q q (m + k - 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m + k - 1)
  have hqk : TauCeti.qPochhammer q q (k - 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - 1)
  have hqm : TauCeti.qPochhammer q q m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have h1q : 1 - q ^ (m + k) ≠ 0 := by
    have hlt : ‖q ^ (m + k)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hmk0
    exact sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hsplit : TauCeti.qPochhammer q q (m + k) =
      TauCeti.qPochhammer q q (m + k - 1) * (1 - q ^ (m + k)) := by
    nth_rw 1 [← hmk_pred, TauCeti.qPochhammer_succ, ← pow_succ' q (m + k - 1), hmk_pred]
  rw [hsplit, show k.choose 2 + r * k * (m + k) = (k.choose 2 + r * k ^ 2) + r * k * m by ring,
    pow_add, pow_add t m k, mul_pow, ← pow_mul]
  field_simp [hq_pred, hqk, hqm, h1q]

private lemma norm_basicHypergeomTerm_empty (q t : 𝕜) (j : ℕ) :
    ‖QCalculus.basicHypergeomTerm ![] ![] q t j‖ =
      ‖q‖ ^ j.choose 2 * ‖t‖ ^ j / ‖TauCeti.qPochhammer q q j‖ := by
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, mul_one]
  have hexp : ((1 : ℤ) + (0 : ℕ) - (0 : ℕ)) = (1 : ℤ) := rfl
  rw [hexp, zpow_one]
  simp only [norm_mul, norm_inv, norm_one, norm_pow, norm_neg, one_pow, one_mul,
    div_eq_mul_inv]
  ring

end TailDefs

section TailSeries

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of `QSeries.pentagonalTailU` for $1 \le k$ and $\lVert q \rVert < 1$. -/
theorem summable_pentagonalTailU (r : ℕ) (t : 𝕜) {q : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ q ^ (k * j) * TauCeti.qPochhammer t q (r * k + j) :=
  (summable_norm_pentagonalTailU r t hk hq).of_norm

/-- Summability of `QSeries.pentagonalTailV` for all $k \in \mathbb{N}$ and
$\lVert q \rVert < 1$. -/
theorem summable_pentagonalTailV (r : ℕ) (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable fun j : ℕ ↦ q ^ ((k + 1) * j) * TauCeti.qPochhammer t q (r * k + j) :=
  (summable_norm_pentagonalTailV r t hq k).of_norm

/-- First coupled tail-series relation for $1 \le k$ and $\lVert q \rVert < 1$:
$t q^{(r + 1) k} V_r(t, q; k) = (t; q)_{r k} - (1 - q^k) U_r(t, q; k)$. -/
theorem pentagonalTail_relationA (r : ℕ) (t : 𝕜) {q : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hq : ‖q‖ < 1) :
    t * q ^ ((r + 1) * k) * pentagonalTailV r t q k =
      TauCeti.qPochhammer t q (r * k) - (1 - q ^ k) * pentagonalTailU r t q k := by
  have hsU := summable_pentagonalTailU r t hk hq
  have hsU1 : Summable fun j : ℕ ↦ q ^ (k * (j + 1)) * TauCeti.qPochhammer t q (r * k + j) := by
    refine (hsU.mul_left (q ^ k)).congr fun j ↦ ?_
    rw [mul_add, mul_one, add_comm (k * j) k, pow_add, mul_assoc]
  have hsU2 : Summable fun j : ℕ ↦
      q ^ (k * (j + 1)) * TauCeti.qPochhammer t q (r * k + (j + 1)) :=
    (hsU.comp_injective Nat.succ_injective).congr fun j ↦ rfl
  have htel : ∀ j : ℕ,
      t * q ^ ((r + 1) * k) * (q ^ ((k + 1) * j) * TauCeti.qPochhammer t q (r * k + j)) =
        q ^ (k * (j + 1)) * TauCeti.qPochhammer t q (r * k + j) -
          q ^ (k * (j + 1)) * TauCeti.qPochhammer t q (r * k + (j + 1)) := fun j ↦ by
    rw [← add_assoc, TauCeti.qPochhammer_succ,
      show t * q ^ ((r + 1) * k) * (q ^ ((k + 1) * j) * TauCeti.qPochhammer t q (r * k + j)) =
          t * (q ^ ((r + 1) * k) * q ^ ((k + 1) * j)) * TauCeti.qPochhammer t q (r * k + j) by
        ring,
      ← pow_add, show (r + 1) * k + (k + 1) * j = (r * k + j) + k * (j + 1) by ring, pow_add]
    ring
  rw [pentagonalTailV_def, ← tsum_mul_left, tsum_congr htel, hsU1.tsum_sub hsU2]
  have h1 : (∑' j : ℕ, q ^ (k * (j + 1)) * TauCeti.qPochhammer t q (r * k + j)) =
      q ^ k * pentagonalTailU r t q k := by
    rw [pentagonalTailU_def, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [mul_add, mul_one, add_comm (k * j) k, pow_add, mul_assoc]
  have h2 : (∑' j : ℕ, q ^ (k * (j + 1)) * TauCeti.qPochhammer t q (r * k + (j + 1))) =
      pentagonalTailU r t q k - TauCeti.qPochhammer t q (r * k) := by
    have hsplit := hsU.tsum_eq_zero_add
    rw [mul_zero, pow_zero, one_mul, add_zero] at hsplit
    rw [← pentagonalTailU_def] at hsplit
    exact eq_sub_of_add_eq' hsplit.symm
  rw [h1, h2]
  ring

/-- Second coupled tail-series relation for $\lVert q \rVert < 1$:
$V_r(t, q; k) = \sum_{s = 0}^{r - 1} q^{(k + 1) s} (t; q)_{r k + s} +
q^{(k + 1) r} U_r(t, q; k + 1)$. -/
theorem pentagonalTail_relationB (r : ℕ) (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    pentagonalTailV r t q k =
      (∑ s ∈ Finset.range r, q ^ ((k + 1) * s) * TauCeti.qPochhammer t q (r * k + s)) +
        q ^ ((k + 1) * r) * pentagonalTailU r t q (k + 1) := by
  rw [pentagonalTailV_def, ← (summable_pentagonalTailV r t hq k).sum_add_tsum_nat_add r,
    pentagonalTailU_def, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun j ↦ by
    rw [add_comm j r, mul_add (k + 1) r j, pow_add, mul_assoc,
      show r * k + (r + j) = r * (k + 1) + j by ring]

/-- Base relation connecting $U_r(t, q; 1)$ with $(t; q)_\infty$ for $\lVert q \rVert < 1$:
$(t; q)_\infty + t q^r U_r(t, q; 1) = (t; q)_r$. -/
theorem pentagonalTailU_base (r : ℕ) (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf t q + t * q ^ r * pentagonalTailU r t q 1 =
      TauCeti.qPochhammer t q r := by
  have hs := (summable_norm_pentagonalTailU r t le_rfl hq).mul_left ‖t * q ^ r‖
  have hhas : HasSum
      (fun j : ℕ ↦ t * q ^ r * (q ^ (1 * j) * TauCeti.qPochhammer t q (r * 1 + j)))
      (TauCeti.qPochhammer t q r - TauCeti.qPochhammerInf t q) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm (by simpa only [← norm_mul] using hs)]
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ TauCeti.qPochhammer t q r - TauCeti.qPochhammer t q (r + N))
        Filter.atTop (nhds (TauCeti.qPochhammer t q r - TauCeti.qPochhammerInf t q)) :=
      tendsto_const_nhds.sub
        (((TauCeti.tendsto_qPochhammer hq t).comp (Filter.tendsto_add_atTop_nat r)).congr
          fun N ↦ by simp only [Function.comp_apply, add_comm N r])
    refine hlim.congr fun N ↦ ?_
    have htel : ∀ j : ℕ, t * q ^ r * (q ^ (1 * j) * TauCeti.qPochhammer t q (r * 1 + j)) =
        TauCeti.qPochhammer t q (r + j) - TauCeti.qPochhammer t q (r + (j + 1)) := fun j ↦ by
      rw [← add_assoc, TauCeti.qPochhammer_succ, one_mul, mul_one, pow_add]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ htel j,
      Finset.sum_range_sub' (fun n ↦ TauCeti.qPochhammer t q (r + n)) N, add_zero]
  rw [pentagonalTailU_def, ← tsum_mul_left, hhas.tsum_eq]
  ring

/-- Coupled $U$-recurrence for $1 \le k$ and $\lVert q \rVert < 1$:
$(1 - q^k) U_r(t, q; k) + t q^{2 r k + r + k} U_r(t, q; k + 1) = (t; q)_{r k} P_r(t, q; k)$. -/
theorem pentagonalTailU_step (r : ℕ) (t : 𝕜) {q : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hq : ‖q‖ < 1) :
    (1 - q ^ k) * pentagonalTailU r t q k +
        t * q ^ (2 * r * k + r + k) * pentagonalTailU r t q (k + 1) =
      TauCeti.qPochhammer t q (r * k) * pentagonalTruncPoly r t q k := by
  have hA := pentagonalTail_relationA r t hk hq
  have hB := pentagonalTail_relationB r t hq k
  rw [hB, mul_add] at hA
  have hexp : (r + 1) * k + (k + 1) * r = 2 * r * k + r + k := by ring
  have hsub : t * q ^ ((r + 1) * k) * (q ^ ((k + 1) * r) * pentagonalTailU r t q (k + 1)) =
      t * q ^ (2 * r * k + r + k) * pentagonalTailU r t q (k + 1) := by
    rw [← mul_assoc, mul_assoc t, ← pow_add, hexp]
  rw [hsub] at hA
  have hpoly : TauCeti.qPochhammer t q (r * k) - t * q ^ ((r + 1) * k) *
        ∑ s ∈ Finset.range r, q ^ ((k + 1) * s) * TauCeti.qPochhammer t q (r * k + s) =
      TauCeti.qPochhammer t q (r * k) * pentagonalTruncPoly r t q k := by
    rw [pentagonalTruncPoly_def]
    simp_rw [TauCeti.qPochhammer_add t q (r * k), mul_left_comm (q ^ ((k + 1) * _))]
    rw [← Finset.mul_sum]
    ring
  linear_combination hA + hpoly

/-- Exact tail representation of the $k$-th partial sum for all $r \in \mathbb{N}$, $1 \le k$,
$\lVert q \rVert < 1$, and arbitrary $t \in \mathbb{k}$:
$\sum_{j = 0}^{k - 1} T_r(t, q; j) = (t; q)_\infty +
(-1)^{k - 1} \frac{q^{\binom{k}{2} + r k^2} t^k}{(q; q)_{k - 1}} U_r(t, q; k)$. -/
theorem sum_truncatedPentagonalTerm_eq_add_pentagonalTailU (r : ℕ) (t : 𝕜) {q : 𝕜} {k : ℕ}
    (hk : 1 ≤ k) (hq : ‖q‖ < 1) :
    (∑ j ∈ Finset.range k, truncatedPentagonalTerm r t q j) =
      TauCeti.qPochhammerInf t q +
        (-1 : 𝕜) ^ (k - 1) *
          (q ^ (k.choose 2 + r * k ^ 2) * t ^ k / TauCeti.qPochhammer q q (k - 1)) *
          pentagonalTailU r t q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp only [Finset.sum_range_one, truncatedPentagonalTerm_zero, Nat.sub_self, pow_zero,
      one_pow, mul_one, zero_add, pow_one, TauCeti.qPochhammer_zero, div_one, one_mul,
      show Nat.choose 1 2 = 0 by decide]
    rw [← pentagonalTailU_base r t hq]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    set k' : ℕ := m + 1
    have hk' : 1 ≤ k' := by omega
    have hstep := pentagonalTailU_step r t hk' hq
    have hq_k : TauCeti.qPochhammer q q k' ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k'
    have h1q : 1 - q ^ k' ≠ 0 := by
      have hsplit := TauCeti.qPochhammer_succ q q m
      rw [← pow_succ'] at hsplit
      exact right_ne_zero_of_mul (hsplit ▸ hq_k)
    have hq_pred : TauCeti.qPochhammer q q (k' - 1) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k' - 1)
    have hq_succ : TauCeti.qPochhammer q q k' =
        TauCeti.qPochhammer q q (k' - 1) * (1 - q ^ k') := by
      simpa only [k', Nat.add_sub_cancel, ← pow_succ'] using TauCeti.qPochhammer_succ q q m
    have hexp_term : (2 * r + 1) * k'.choose 2 + r * k' = k'.choose 2 + r * k' ^ 2 := by
      have h2 := two_mul_choose_two_add k'
      nlinarith
    have hexp_next : k'.choose 2 + r * k' ^ 2 + (2 * r * k' + r + k') =
        (k' + 1).choose 2 + r * (k' + 1) ^ 2 := by
      rw [choose_two_succ k']
      ring
    have hU_rel : pentagonalTailU r t q k' / TauCeti.qPochhammer q q (k' - 1) =
        (TauCeti.qPochhammer t q (r * k') * pentagonalTruncPoly r t q k' -
          t * q ^ (2 * r * k' + r + k') * pentagonalTailU r t q (k' + 1)) /
          TauCeti.qPochhammer q q k' := by
      rw [hq_succ]
      have hsub : (1 - q ^ k') * pentagonalTailU r t q k' =
          TauCeti.qPochhammer t q (r * k') * pentagonalTruncPoly r t q k' -
            t * q ^ (2 * r * k' + r + k') * pentagonalTailU r t q (k' + 1) :=
        eq_sub_of_add_eq hstep
      rw [← hsub]
      field_simp [hq_pred, h1q]
    have hterm : truncatedPentagonalTerm r t q k' =
        (-1 : 𝕜) ^ k' * (q ^ (k'.choose 2 + r * k' ^ 2) * t ^ k' / TauCeti.qPochhammer q q k') *
          (TauCeti.qPochhammer t q (r * k') * pentagonalTruncPoly r t q k') := by
      rw [truncatedPentagonalTerm_def, hexp_term]
      ring
    rw [show (-1 : 𝕜) ^ (k' - 1) * (q ^ (k'.choose 2 + r * k' ^ 2) * t ^ k' /
          TauCeti.qPochhammer q q (k' - 1)) * pentagonalTailU r t q k' =
        (-1 : 𝕜) ^ (k' - 1) * q ^ (k'.choose 2 + r * k' ^ 2) * t ^ k' *
          (pentagonalTailU r t q k' / TauCeti.qPochhammer q q (k' - 1)) by ring,
      hU_rel, hterm, show (-1 : 𝕜) ^ k' = -((-1 : 𝕜) ^ (k' - 1)) by
        have hk_eq : k' = (k' - 1) + 1 := (Nat.sub_add_cancel hk').symm
        nth_rw 1 [hk_eq]
        rw [pow_succ]; ring]
    calc TauCeti.qPochhammerInf t q +
          (-1 : 𝕜) ^ (k' - 1) * q ^ (k'.choose 2 + r * k' ^ 2) * t ^ k' *
            ((TauCeti.qPochhammer t q (r * k') * pentagonalTruncPoly r t q k' -
                t * q ^ (2 * r * k' + r + k') * pentagonalTailU r t q (k' + 1)) /
              TauCeti.qPochhammer q q k') +
          (-(-1 : 𝕜) ^ (k' - 1)) * (q ^ (k'.choose 2 + r * k' ^ 2) * t ^ k' /
              TauCeti.qPochhammer q q k') *
            (TauCeti.qPochhammer t q (r * k') * pentagonalTruncPoly r t q k')
        = TauCeti.qPochhammerInf t q +
            (-((-1 : 𝕜) ^ (k' - 1))) *
              (q ^ (k'.choose 2 + r * k' ^ 2) * q ^ (2 * r * k' + r + k') *
                (t ^ k' * t) / TauCeti.qPochhammer q q k') *
              pentagonalTailU r t q (k' + 1) := by ring
      _ = _ := by
          rw [← pow_add, hexp_next, ← pow_succ,
            show -((-1 : 𝕜) ^ (k' - 1)) = (-1 : 𝕜) ^ k' by
              have hk_eq : k' = (k' - 1) + 1 := (Nat.sub_add_cancel hk').symm
              nth_rw 2 [hk_eq]
              rw [pow_succ]; ring]
          simp only [Nat.add_sub_cancel]

/-- Absolute summability of `QSeries.truncatedPentagonalRhsTerm` for $1 \le k$,
$\lVert q \rVert < 1$, and $\lVert t q^{r k} \rVert < 1$. -/
theorem summable_norm_truncatedPentagonalRhsTerm (r : ℕ) {t q : 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hq : ‖q‖ < 1) (ht : ‖t * q ^ (r * k)‖ < 1) :
    Summable fun n : ℕ ↦ ‖truncatedPentagonalRhsTerm r t q k n‖ := by
  rw [← summable_nat_add_iff k]
  let C : ℝ := ‖q ^ (k.choose 2 + r * k ^ 2) * t ^ k / TauCeti.qPochhammer q q (k - 1)‖ *
    (1 - ‖q‖)⁻¹
  have hqb : Summable fun m : ℕ ↦ ‖(t * q ^ (r * k)) ^ m / TauCeti.qPochhammer q q m‖ :=
    (QCalculus.summable_norm_qBinomial_term (0 : 𝕜) hq ht).congr fun m ↦ by
      rw [TauCeti.qPochhammer_zero_left, one_div, inv_mul_eq_div]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hqb.mul_left C)
  rw [truncatedPentagonalRhsTerm_add r t hk hq m, norm_mul, norm_mul, norm_inv]
  have h1q : 1 - ‖q‖ ≤ ‖1 - q ^ (m + k)‖ := by
    have hqpow : ‖q ^ (m + k)‖ ≤ ‖q‖ := by
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    linarith [norm_sub_norm_le (1 : 𝕜) (q ^ (m + k)), norm_one (α := 𝕜)]
  have hinv : ‖1 - q ^ (m + k)‖⁻¹ ≤ (1 - ‖q‖)⁻¹ :=
    inv_anti₀ (sub_pos.mpr hq) h1q
  dsimp only [C]
  calc ‖q ^ (k.choose 2 + r * k ^ 2) * t ^ k / TauCeti.qPochhammer q q (k - 1)‖ *
        (‖(t * q ^ (r * k)) ^ m / TauCeti.qPochhammer q q m‖ * ‖1 - q ^ (m + k)‖⁻¹)
      ≤ ‖q ^ (k.choose 2 + r * k ^ 2) * t ^ k / TauCeti.qPochhammer q q (k - 1)‖ *
          (‖(t * q ^ (r * k)) ^ m / TauCeti.qPochhammer q q m‖ * (1 - ‖q‖)⁻¹) := by gcongr
    _ = _ := by ring

/-- Summability of `QSeries.truncatedPentagonalRhsTerm` for $1 \le k$, $\lVert q \rVert < 1$, and
$\lVert t q^{r k} \rVert < 1$. -/
theorem summable_truncatedPentagonalRhsTerm (r : ℕ) {t q : 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hq : ‖q‖ < 1) (ht : ‖t * q ^ (r * k)‖ < 1) :
    Summable (truncatedPentagonalRhsTerm r t q k) :=
  (summable_norm_truncatedPentagonalRhsTerm r hk hq ht).of_norm

/-- Product formula identifying the remainder series with the tail series $U_r(t, q; k)$:
for $r \in \mathbb{N}$, $1 \le k$, $\lVert q \rVert < 1$, and $\lVert t q^{r k} \rVert < 1$,
$(t; q)_\infty \sum_{n = 0}^\infty R_{r, k}(t, q; n) =
\frac{q^{\binom{k}{2} + r k^2} t^k}{(q; q)_{k - 1}} U_r(t, q; k)$. -/
theorem qPochhammerInf_mul_tsum_truncatedPentagonalRhsTerm (r : ℕ) {t q : 𝕜} {k : ℕ}
    (hk : 1 ≤ k) (hq : ‖q‖ < 1) (ht : ‖t * q ^ (r * k)‖ < 1) :
    TauCeti.qPochhammerInf t q * ∑' n : ℕ, truncatedPentagonalRhsTerm r t q k n =
      (q ^ (k.choose 2 + r * k ^ 2) * t ^ k / TauCeti.qPochhammer q q (k - 1)) *
        pentagonalTailU r t q k := by
  have hsR := summable_truncatedPentagonalRhsTerm r hk hq ht
  rw [← hsR.sum_add_tsum_nat_add k,
    Finset.sum_eq_zero (fun n hn ↦
      truncatedPentagonalRhsTerm_eq_zero_of_lt r t q hk (Finset.mem_range.mp hn)),
    zero_add]
  have hrhs_rew : (∑' m : ℕ, truncatedPentagonalRhsTerm r t q k (m + k)) =
      (q ^ (k.choose 2 + r * k ^ 2) * t ^ k / TauCeti.qPochhammer q q (k - 1)) *
        ∑' m : ℕ, (t * q ^ (r * k)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + k))⁻¹ := by
    rw [← tsum_mul_left]
    exact tsum_congr (truncatedPentagonalRhsTerm_add r t hk hq)
  rw [hrhs_rew, mul_left_comm]
  congr 1
  let z : 𝕜 := t * q ^ (r * k)
  let F : ℕ × ℕ → 𝕜 := fun p ↦ (z ^ p.1 / TauCeti.qPochhammer q q p.1) * q ^ ((p.1 + k) * p.2)
  have hsz : Summable fun m : ℕ ↦ ‖z ^ m / TauCeti.qPochhammer q q m‖ :=
    (QCalculus.summable_norm_qBinomial_term (0 : 𝕜) hq ht).congr fun m ↦ by
      rw [TauCeti.qPochhammer_zero_left, one_div, inv_mul_eq_div]
  have hqk : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hsqk : Summable fun j : ℕ ↦ ‖q ^ (k * j)‖ := by
    simpa only [norm_pow, pow_mul] using
      summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) k) hqk
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (summable_mul_of_summable_norm (f := fun m : ℕ ↦ ‖z ^ m / TauCeti.qPochhammer q q m‖)
        (g := fun j : ℕ ↦ ‖q ^ (k * j)‖)
        (by simpa only [norm_norm] using hsz) (by simpa only [norm_norm] using hsqk))
    dsimp only [F]
    rw [norm_mul, norm_pow, norm_pow, add_mul, pow_add, mul_comm (‖q‖ ^ (p.1 * p.2)), ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg q) hq.le)
  have hF : Summable F := hF_norm.of_norm
  have hrow : (∑' p : ℕ × ℕ, F p) =
      ∑' m : ℕ, z ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + k))⁻¹ := by
    rw [hF.tsum_prod]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F]
    rw [tsum_mul_left]
    congr 1
    have hqmk : ‖q ^ (m + k)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [← tsum_geometric_of_norm_lt_one hqmk]
    exact tsum_congr fun j ↦ by rw [← pow_mul]
  have hcol : (∑' p : ℕ × ℕ, F p) =
      ∑' j : ℕ, q ^ (k * j) / TauCeti.qPochhammerInf (z * q ^ j) q := by
    have hF_swap : Summable fun p : ℕ × ℕ ↦ F (p.2, p.1) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq F]
    change (∑' p : ℕ × ℕ, F (p.2, p.1)) = _
    rw [hF_swap.tsum_prod]
    refine tsum_congr fun j ↦ ?_
    dsimp only [F]
    have hq_exp : ∀ m : ℕ, (z ^ m / TauCeti.qPochhammer q q m) * q ^ ((m + k) * j) =
        q ^ (k * j) * ((z * q ^ j) ^ m / TauCeti.qPochhammer q q m) := fun m ↦ by
      calc (z ^ m / TauCeti.qPochhammer q q m) * q ^ ((m + k) * j)
          = q ^ (k * j) * (z ^ m * (q ^ j) ^ m / TauCeti.qPochhammer q q m) := by
            rw [add_mul, pow_add, ← pow_mul, mul_comm m j]; ring
        _ = q ^ (k * j) * ((z * q ^ j) ^ m / TauCeti.qPochhammer q q m) := by
            rw [← mul_pow]
    simp_rw [hq_exp]
    rw [tsum_mul_left]
    have hzj : ‖z * q ^ j‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ht
    rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq hzj]
    ring
  rw [← hrow, hcol, pentagonalTailU_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hzj : ‖z * q ^ j‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ht
  have hne : TauCeti.qPochhammerInf (t * q ^ (r * k + j)) q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
    rwa [pow_add, ← mul_assoc]
  have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq t (r * k + j)
  rw [show z * q ^ j = t * q ^ (r * k + j) by dsimp only [z]; rw [pow_add]; ring, hinf]
  field_simp [hne]

/-- Finite $r$-parameter truncated pentagonal theorem (`qPochhammerInf` factor form):
for $r \in \mathbb{N}$, $1 \le k$, $\lVert q \rVert < 1$, and $\lVert t q^{r k} \rVert < 1$,
$\sum_{j = 0}^{k - 1} T_r(t, q; j) =
(t; q)_\infty \Bigl(1 + (-1)^{k - 1} \sum_{n = 0}^\infty R_{r, k}(t, q; n)\Bigr)$. -/
theorem sum_truncatedPentagonalTerm_eq_mul (r : ℕ) {t q : 𝕜} {k : ℕ} (hk : 1 ≤ k)
    (hq : ‖q‖ < 1) (ht : ‖t * q ^ (r * k)‖ < 1) :
    (∑ j ∈ Finset.range k, truncatedPentagonalTerm r t q j) =
      TauCeti.qPochhammerInf t q *
        (1 + (-1 : 𝕜) ^ (k - 1) * ∑' n : ℕ, truncatedPentagonalRhsTerm r t q k n) := by
  rw [sum_truncatedPentagonalTerm_eq_add_pentagonalTailU r t hk hq,
    mul_assoc ((-1 : 𝕜) ^ (k - 1)),
    ← qPochhammerInf_mul_tsum_truncatedPentagonalRhsTerm r hk hq ht]
  ring

/-- Quotient form of the finite $r$-parameter truncated pentagonal theorem: whenever additionally
$(t; q)_\infty \ne 0$,
$(t; q)_\infty^{-1} \sum_{j = 0}^{k - 1} T_r(t, q; j) =
1 + (-1)^{k - 1} \sum_{n = 0}^\infty R_{r, k}(t, q; n)$. -/
theorem inv_qPochhammerInf_mul_sum_truncatedPentagonalTerm (r : ℕ) {t q : 𝕜} {k : ℕ}
    (hk : 1 ≤ k) (hq : ‖q‖ < 1) (ht : ‖t * q ^ (r * k)‖ < 1)
    (ht_inf : TauCeti.qPochhammerInf t q ≠ 0) :
    (TauCeti.qPochhammerInf t q)⁻¹ * (∑ j ∈ Finset.range k, truncatedPentagonalTerm r t q j) =
      1 + (-1 : 𝕜) ^ (k - 1) * ∑' n : ℕ, truncatedPentagonalRhsTerm r t q k n := by
  rw [sum_truncatedPentagonalTerm_eq_mul r hk hq ht, ← mul_assoc, inv_mul_cancel₀ ht_inf, one_mul]

/-- Absolute summability of the generalized $r$-parameter pentagonal series
$\sum_{j = 0}^\infty T_r(t, q; j)$ for $1 \le r$, $\lVert q \rVert < 1$, and arbitrary
$t \in \mathbb{k}$. -/
theorem summable_norm_truncatedPentagonalTerm {r : ℕ} (hr : 1 ≤ r) (t : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ ‖truncatedPentagonalTerm r t q j‖ := by
  let E : ℝ := Real.exp (‖t‖ / (1 - ‖q‖))
  let P : ℝ := 1 + ‖t‖ * (r : ℝ) * E
  have hE_pos : 0 < E := Real.exp_pos _
  have hP_nn : 0 ≤ P := by positivity
  have hhyp : Summable fun j : ℕ ↦ ‖QCalculus.basicHypergeomTerm ![] ![] q t j‖ :=
    QCalculus.summable_norm_basicHypergeomTerm_of_le (r := 0) (s := 0) le_rfl ![] (b := ![]) hq
      (fun i ↦ Fin.elim0 i) t
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (hhyp.mul_left (E * P))
  have hpoly : ‖pentagonalTruncPoly r t q j‖ ≤ P := by
    rw [pentagonalTruncPoly_def]
    have hsum : ‖∑ s ∈ Finset.range r,
          q ^ ((j + 1) * s) * TauCeti.qPochhammer (t * q ^ (r * j)) q s‖ ≤ (r : ℝ) * E := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ s ∈ Finset.range r,
          ‖q ^ ((j + 1) * s) * TauCeti.qPochhammer (t * q ^ (r * j)) q s‖ ≤ E := fun s _ ↦ by
        rw [norm_mul]
        have hqp : ‖TauCeti.qPochhammer (t * q ^ (r * j)) q s‖ ≤ E := by
          refine (QCalculus.norm_qPochhammer_le_exp (t * q ^ (r * j)) hq s).trans ?_
          apply Real.exp_le_exp.mpr
          gcongr
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg t) (pow_le_one₀ (norm_nonneg q) hq.le)
        calc ‖q ^ ((j + 1) * s)‖ * ‖TauCeti.qPochhammer (t * q ^ (r * j)) q s‖
            ≤ 1 * E := mul_le_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)
                hqp (norm_nonneg _) zero_le_one
          _ = E := one_mul E
      exact (Finset.sum_le_sum hterm).trans (by simp)
    calc ‖1 - t * q ^ ((r + 1) * j) *
            ∑ s ∈ Finset.range r,
              q ^ ((j + 1) * s) * TauCeti.qPochhammer (t * q ^ (r * j)) q s‖
        ≤ ‖(1 : 𝕜)‖ + ‖t * q ^ ((r + 1) * j) *
            ∑ s ∈ Finset.range r,
              q ^ ((j + 1) * s) * TauCeti.qPochhammer (t * q ^ (r * j)) q s‖ := norm_sub_le _ _
      _ = 1 + ‖t‖ * ‖q ^ ((r + 1) * j)‖ *
            ‖∑ s ∈ Finset.range r,
              q ^ ((j + 1) * s) * TauCeti.qPochhammer (t * q ^ (r * j)) q s‖ := by
          rw [norm_one, norm_mul, norm_mul]
      _ ≤ 1 + ‖t‖ * 1 * ((r : ℝ) * E) := by
          gcongr
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = P := by dsimp only [P]; ring
  have hpoch : ‖TauCeti.qPochhammer t q (r * j)‖ ≤ E :=
    QCalculus.norm_qPochhammer_le_exp t hq (r * j)
  have hqpow : ‖q‖ ^ ((2 * r + 1) * j.choose 2 + r * j) ≤ ‖q‖ ^ j.choose 2 := by
    refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    have : 3 * j.choose 2 ≤ (2 * r + 1) * j.choose 2 := by gcongr; omega
    omega
  rw [truncatedPentagonalTerm_def, norm_basicHypergeomTerm_empty]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖q‖ ^ ((2 * r + 1) * j.choose 2 + r * j) * ‖t‖ ^ j *
          (‖TauCeti.qPochhammer t q (r * j)‖ / ‖TauCeti.qPochhammer q q j‖) *
          ‖pentagonalTruncPoly r t q j‖
      = (‖TauCeti.qPochhammer t q (r * j)‖ * ‖pentagonalTruncPoly r t q j‖) *
          (‖q‖ ^ ((2 * r + 1) * j.choose 2 + r * j) * ‖t‖ ^ j / ‖TauCeti.qPochhammer q q j‖) := by
        ring
    _ ≤ (E * P) * (‖q‖ ^ j.choose 2 * ‖t‖ ^ j / ‖TauCeti.qPochhammer q q j‖) := by
        gcongr

/-- Unconditional summability of `QSeries.truncatedPentagonalTerm` for $1 \le r$,
$\lVert q \rVert < 1$, and arbitrary $t \in \mathbb{k}$. -/
theorem summable_truncatedPentagonalTerm {r : ℕ} (hr : 1 ≤ r) (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (truncatedPentagonalTerm r t q) :=
  (summable_norm_truncatedPentagonalTerm hr t hq).of_norm

/-- Convergence of the generalized $r$-parameter pentagonal series (`HasSum` form):
for $1 \le r$, $\lVert q \rVert < 1$, and arbitrary $t \in \mathbb{k}$,
$\sum_{j = 0}^\infty T_r(t, q; j) = (t; q)_\infty$. -/
theorem hasSum_truncatedPentagonalTerm {r : ℕ} (hr : 1 ≤ r) (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (truncatedPentagonalTerm r t q) (TauCeti.qPochhammerInf t q) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_truncatedPentagonalTerm hr t hq),
    ← Filter.tendsto_add_atTop_iff_nat 1]
  let U_bound : ℝ := Real.exp (‖t‖ / (1 - ‖q‖)) / (1 - ‖q‖)
  have hU_nn : 0 ≤ U_bound := by positivity
  have hbh : Summable fun k : ℕ ↦ ‖QCalculus.basicHypergeomTerm ![] ![] q t k‖ :=
    QCalculus.summable_norm_basicHypergeomTerm_of_le (r := 0) (s := 0) le_rfl ![] (b := ![]) hq
      (fun i ↦ Fin.elim0 i) t
  have hbound : Filter.Tendsto (fun k : ℕ ↦
        (‖t‖ * U_bound) * ‖QCalculus.basicHypergeomTerm ![] ![] q t k‖)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hbh.tendsto_atTop_zero.const_mul (‖t‖ * U_bound)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbound
  rw [sum_truncatedPentagonalTerm_eq_add_pentagonalTailU r t (Nat.le_add_left 1 k) hq,
    add_sub_cancel_left, Nat.add_sub_cancel, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_div, norm_mul, norm_pow, norm_pow]
  have hU_le : ‖pentagonalTailU r t q (k + 1)‖ ≤ U_bound := by
    rw [pentagonalTailU_def]
    have hle : ∀ j : ℕ, ‖q ^ ((k + 1) * j) * TauCeti.qPochhammer t q (r * (k + 1) + j)‖ ≤
        (‖q‖ ^ (k + 1)) ^ j * Real.exp (‖t‖ / (1 - ‖q‖)) := fun j ↦ by
      rw [norm_mul, norm_pow, pow_mul]
      exact mul_le_mul_of_nonneg_left (QCalculus.norm_qPochhammer_le_exp t hq _)
        (pow_nonneg (pow_nonneg (norm_nonneg q) _) _)
    have hq1 : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    have hgs : Summable fun j : ℕ ↦ (‖q‖ ^ (k + 1)) ^ j * Real.exp (‖t‖ / (1 - ‖q‖)) :=
      (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _) hq1).mul_right _
    have hnorm_sum := summable_norm_pentagonalTailU r t (Nat.le_add_left 1 k) hq
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hle hgs).trans ?_)
    rw [tsum_mul_right, tsum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _) hq1,
      mul_comm, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le (sub_pos.mpr hq) ?_
    have hqk1 : ‖q‖ ^ (k + 1) ≤ ‖q‖ := by
      calc ‖q‖ ^ (k + 1) = ‖q‖ * ‖q‖ ^ k := pow_succ' _ _
        _ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg q)
        _ = ‖q‖ := mul_one _
    linarith
  have hq_exp : ‖q‖ ^ ((k + 1).choose 2 + r * (k + 1) ^ 2) ≤ ‖q‖ ^ k.choose 2 := by
    refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    have hk2 : k.choose 2 ≤ (k + 1).choose 2 := by rw [choose_two_succ]; omega
    have hrk : (k + 1) ^ 2 ≤ r * (k + 1) ^ 2 := Nat.le_mul_of_pos_left _ hr
    omega
  rw [norm_basicHypergeomTerm_empty, pow_succ ‖t‖ k]
  calc ‖q‖ ^ ((k + 1).choose 2 + r * (k + 1) ^ 2) * (‖t‖ ^ k * ‖t‖) /
          ‖TauCeti.qPochhammer q q k‖ * ‖pentagonalTailU r t q (k + 1)‖
      ≤ ‖q‖ ^ k.choose 2 * (‖t‖ ^ k * ‖t‖) / ‖TauCeti.qPochhammer q q k‖ * U_bound := by gcongr
    _ = ‖t‖ * U_bound * (‖q‖ ^ k.choose 2 * ‖t‖ ^ k / ‖TauCeti.qPochhammer q q k‖) := by ring

/-- Infinite-sum evaluation of the generalized $r$-parameter pentagonal series (`tsum` form):
for $1 \le r$, $\lVert q \rVert < 1$, and arbitrary $t \in \mathbb{k}$,
$\sum_{j = 0}^\infty T_r(t, q; j) = (t; q)_\infty$. -/
theorem tsum_truncatedPentagonalTerm {r : ℕ} (hr : 1 ≤ r) (t : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' j : ℕ, truncatedPentagonalTerm r t q j) = TauCeti.qPochhammerInf t q :=
  (hasSum_truncatedPentagonalTerm hr t hq).tsum_eq

end TailSeries

/-! ### Part 4: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem not_summable_truncatedPentagonalRhsTerm_of_one_le_norm {𝕜 : Type*} [NormedField 𝕜]
    (r : ℕ) {t q : 𝕜} (hq : ‖q‖ < 1) (ht : 1 ≤ ‖t * q ^ r‖) :
    ¬ Summable (truncatedPentagonalRhsTerm r t q 1) := by
  intro hs
  have hzero : Filter.Tendsto (fun n : ℕ ↦ ‖truncatedPentagonalRhsTerm r t q 1 (n + 1)‖)
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (hs.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 1)).norm
  let E : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
  have hE_pos : 0 < E := Real.exp_pos _
  have hle : ∀ n : ℕ, E⁻¹ ≤ ‖truncatedPentagonalRhsTerm r t q 1 (n + 1)‖ := fun n ↦ by
    rw [truncatedPentagonalRhsTerm_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [show Nat.choose 1 2 = 0 by decide, Nat.sub_self, QAnalogue.qBinom_zero_right, mul_one,
      zero_add, mul_one, norm_div, norm_mul, norm_pow, norm_pow]
    have hnum : 1 ≤ ‖q‖ ^ (r * (n + 1)) * ‖t‖ ^ (n + 1) := by
      have hrw : ‖q‖ ^ (r * (n + 1)) * ‖t‖ ^ (n + 1) = ‖t * q ^ r‖ ^ (n + 1) := by
        rw [norm_mul, norm_pow, pow_mul, mul_pow]; ring
      rw [hrw]
      exact one_le_pow₀ ht
    have hden_pos : 0 < ‖TauCeti.qPochhammer q q (n + 1)‖ :=
      norm_pos_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1))
    have hden_le : ‖TauCeti.qPochhammer q q (n + 1)‖ ≤ E :=
      QCalculus.norm_qPochhammer_le_exp q hq (n + 1)
    exact (inv_anti₀ hden_pos hden_le).trans
      ((le_div_iff₀ hden_pos).mpr (by rw [inv_mul_cancel₀ hden_pos.ne']; exact hnum))
  have hnonpos : E⁻¹ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero (Filter.Eventually.of_forall hle)
  exact not_lt_of_ge hnonpos (inv_pos.mpr hE_pos)

/-- Concrete convergent infinite-series witness on $\mathbb{C}$ at $(r, t, q) = (2, 1/4, 1/2)$
together with nonvanishing of its limit $(1/4; 1/2)_\infty$. -/
theorem hasSum_truncatedPentagonalTerm_witness_half :
    HasSum (truncatedPentagonalTerm 2 (1 / 4 : ℂ) (1 / 2))
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2)) ∧
      TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have ht : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  exact ⟨hasSum_truncatedPentagonalTerm (by omega) (1 / 4 : ℂ) hq,
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ht⟩

/-- Concrete finite truncation witness on $\mathbb{C}$ at $(r, k, t, q) = (2, 2, 1/4, 1/2)$,
evaluating the $k = 2$ partial sum explicitly and equating it to the reciprocal remainder
identity. -/
theorem sum_truncatedPentagonalTerm_witness :
    (∑ j ∈ Finset.range 2, truncatedPentagonalTerm 2 (1 / 4 : ℂ) (1 / 2) j) = 302715 / 524288 ∧
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2))⁻¹ * (302715 / 524288 : ℂ) =
        1 - ∑' n : ℕ, truncatedPentagonalRhsTerm 2 (1 / 4 : ℂ) (1 / 2) 2 n := by
  have hsum : (∑ j ∈ Finset.range 2, truncatedPentagonalTerm 2 (1 / 4 : ℂ) (1 / 2) j) =
      302715 / 524288 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, truncatedPentagonalTerm_zero,
      truncatedPentagonalTerm_def, pentagonalTruncPoly_two]
    norm_num [TauCeti.qPochhammer_succ]
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have ht : ‖(1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (2 * 2)‖ < 1 := by norm_num
  have ht_inf : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hinv := inv_qPochhammerInf_mul_sum_truncatedPentagonalTerm 2
    (k := 2) (by omega) hq ht ht_inf
  rw [hsum] at hinv
  norm_num [sub_eq_add_neg] at hinv ⊢
  exact ⟨hsum, hinv⟩

/-- Sharpness divergence witness on $\mathbb{C}$ showing that the remainder series
`QSeries.truncatedPentagonalRhsTerm` fails to converge when $\lVert t q^{r k} \rVert \ge 1$
at $r = 2$, $k = 1$, $q = 1 / 2$, and $t = (1 / 2)^{-5 / 2}$. -/
theorem not_summable_truncatedPentagonalRhsTerm_witness :
    ¬ Summable (truncatedPentagonalRhsTerm 2 ((1 / 2 : ℂ) ^ (-5 / 2 : ℂ)) (1 / 2) 1) := by
  refine not_summable_truncatedPentagonalRhsTerm_of_one_le_norm 2 (by norm_num) ?_
  have hnorm_t : ‖(1 / 2 : ℂ) ^ (-5 / 2 : ℂ)‖ = (1 / 2 : ℝ) ^ (-5 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    norm_num
  have hpow : (1 / 2 : ℝ) ^ (-5 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  rw [norm_mul, norm_pow, hnorm_t, show ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, hpow]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end QSeries
