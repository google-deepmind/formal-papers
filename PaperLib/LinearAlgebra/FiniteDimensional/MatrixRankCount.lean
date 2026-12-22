module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Ring.QPochhammer.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization

/-!
# Matrix Rank Enumeration over Finite Fields and Cauchy $q$-Binomial Identities

This module develops the Cauchy finite $q$-binomial theorem, the algebraic $q$-Vandermonde
identity, polynomial Cauchy expansions of `TauCeti.qPochhammer`, and Landsberg's enumeration of
matrices by rank over finite fields on top of the Gaussian $q$-binomial coefficients `qBinom`:
- Over any commutative ring $R$, the Cauchy finite $q$-binomial product expansions
  `prod_sub_mul_pow_eq_sum_qBinom`, `prod_one_sub_mul_pow_eq_sum_qBinom`, and
  `qPochhammer_eq_sum_qBinom`, together with the monomial expansion and coefficient formula for
  `TauCeti.qPochhammer Polynomial.X (Polynomial.C q) n`.
- Over any semiring $R$, the additive $q$-Vandermonde identity `qBinom_add_eq_sum`.
- Over $\mathbb{N}$ and finite fields $F$, the order `Matrix.cardGL` of the general linear group
  $\mathrm{GL}_r(\mathbb{F}_q)$, the matrix rank counting function `Matrix.rankCount`, and
  Landsberg's theorem (`Matrix.natCard_rank_eq_prod`, `Matrix.natCard_rank_eq`,
  `Matrix.natCard_fin_rank_eq`, `Matrix.sum_rankCount_eq_pow`).
- The matrix rank generating polynomial `Matrix.rankPoly` over $\mathbb{Z}$ with row-step and
  square-matrix recurrences (`Matrix.rankPoly_succ_left`, `Matrix.rankPoly_succ_sq`,
  `Matrix.rankPoly_sq_rec`).
- Concrete finite-field non-vacuity witnesses over $\mathbb{F}_2$ and $\mathbb{F}_3$.

## Main declarations

- `prod_sub_mul_pow_eq_sum_qBinom`, `prod_one_sub_mul_pow_eq_sum_qBinom`, `qBinom_add_eq_sum`:
  Cauchy finite $q$-binomial theorem and algebraic $q$-Vandermonde convolution for `qBinom`.
- `qPochhammer_eq_sum_qBinom`, `qPochhammer_X_C_eq_sum_monomial`, `coeff_qPochhammer_X_C`:
  Cauchy $q$-binomial expansion and polynomial coefficient extraction for `TauCeti.qPochhammer`.
- `Matrix.cardGL`, `Matrix.cardGL_def`, `Matrix.cardGL_zero`, `Matrix.cardGL_one`,
  `Matrix.cardGL_succ`, `Matrix.cardGL_pos`, `Matrix.natCard_GL_eq_cardGL`:
  general linear group cardinality over $\mathbb{F}_q$.
- `Matrix.rankCount`, `Matrix.rankCount_def`, `Matrix.rankCount_zero_rank`,
  `Matrix.rankCount_comm`, `Matrix.rankCount_eq_zero_of_lt_left`,
  `Matrix.rankCount_eq_zero_of_lt_right`, `Matrix.rankCount_pos`, `Matrix.rankCount_pos_iff`,
  `Matrix.qBinom_mul_cardGL`, `Matrix.rankCount_eq_qBinom_mul_prod`,
  `Matrix.rankCount_eq_prod_mul_qBinom`, `Matrix.rankCount_cast_eq_prod_div`,
  `Matrix.rankCount_rat_eq_prod_div`:
  matrix rank counting function, product forms, and field/rational formulas.
- `Matrix.natCard_rank_eq_prod`, `Matrix.natCard_rank_rat_eq_prod_div`,
  `Matrix.natCard_rank_eq`, `Matrix.natCard_fin_rank_eq`, `Matrix.sum_rankCount_eq_pow`:
  Landsberg's rank-counting theorem over finite fields and total matrix-count identity.
- `Matrix.rankPoly`, `Matrix.rankPoly_def`, `Matrix.rankPoly_zero_left`,
  `Matrix.rankPoly_zero_right`, `Matrix.rankPoly_comm`, `Matrix.rankPoly_coeff`,
  `Matrix.rankPoly_eval_one`, `Matrix.rankCount_succ_left_zero`,
  `Matrix.rankCount_succ_left_succ`, `Matrix.rankPoly_succ_left`, `Matrix.rankPoly_succ_sq`,
  `Matrix.rankPoly_sq_rec`:
  matrix rank generating polynomial and row/square recurrences.
- `Matrix.natCard_fin_two_two_rank_zero_zmod_two`,
  `Matrix.natCard_fin_two_two_rank_one_zmod_two`,
  `Matrix.natCard_fin_two_two_rank_two_zmod_two`,
  `Matrix.natCard_fin_two_three_rank_two_zmod_two`,
  `Matrix.natCard_fin_two_two_rank_one_zmod_three`:
  concrete finite-field witnesses over $\mathbb{F}_2$ and $\mathbb{F}_3$.

## References

* Kumar Balasubramanian, Krishna Kaipa, Himanshi Khurana, *On the cardinality of matrices with
  prescribed rank and partial trace over a finite field*, arXiv:2407.14273 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section CauchyQBinomial

/-- **Cauchy Finite $q$-Binomial Theorem** in homogeneous form over any commutative ring $R$:
$\prod_{i=0}^{n-1} (X - Y q^i) =
\sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q X^{n-k} Y^k$. -/
theorem prod_sub_mul_pow_eq_sum_qBinom {R : Type*} [CommRing R] (X Y q : R) (n : ℕ) :
    (∏ i ∈ Finset.range n, (X - Y * q ^ i)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * X ^ (n - k) * Y ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f : ℕ → R := fun k ↦
      (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * X ^ (n - k) * Y ^ k
    rw [Finset.prod_range_succ, ih, mul_sub]
    have hX : (∑ k ∈ Finset.range (n + 1), f k) * X =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * X ^ (n + 1 - k) * Y ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : X ^ (n - k) * X = X ^ (n + 1 - k) := by
        rw [← pow_succ, Nat.sub_add_comm hkn]
      dsimp only [f]
      calc (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * X ^ (n - k) * Y ^ k * X
          = (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * (X ^ (n - k) * X) * Y ^ k := by
            ring
        _ = (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * X ^ (n + 1 - k) * Y ^ k := by
            rw [hpow]
    have hY : (∑ k ∈ Finset.range (n + 1), f k) * (Y * q ^ n) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * q ^ (k.choose 2 + n) * qBinom q n k * X ^ (n - k) * Y ^ (k + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [f]
      rw [pow_add, pow_succ]
      ring
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * X ^ (n + 1 - k) * Y ^ k =
        X ^ (n + 1) + ∑ j ∈ Finset.range (n + 1),
          (-1 : R) ^ (j + 1) * q ^ ((j + 1).choose 2) * qBinom q n (j + 1) *
            X ^ (n - j) * Y ^ (j + 1) := by
      rw [Finset.sum_range_succ' _ n]
      simp only [show Nat.choose 0 2 = 0 from rfl, pow_zero, one_mul, qBinom_zero_right,
        mul_one, Nat.sub_zero, add_comm]
      have htail :
          (∑ j ∈ Finset.range n,
            (-1 : R) ^ (j + 1) * q ^ ((j + 1).choose 2) * qBinom q n (j + 1) *
              X ^ (n + 1 - (j + 1)) * Y ^ (j + 1)) =
          ∑ j ∈ Finset.range (n + 1),
            (-1 : R) ^ (j + 1) * q ^ ((j + 1).choose 2) * qBinom q n (j + 1) *
              X ^ (n - j) * Y ^ (j + 1) := by
        rw [Finset.sum_range_succ _ n, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
        simp only [mul_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub]
      rw [htail]
    have hrhs :
        ∑ k ∈ Finset.range (n + 2),
          (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q (n + 1) k * X ^ (n + 1 - k) * Y ^ k =
        X ^ (n + 1) + ∑ j ∈ Finset.range (n + 1),
          ((-1 : R) ^ (j + 1) * q ^ ((j + 1).choose 2) * qBinom q n (j + 1) *
              X ^ (n - j) * Y ^ (j + 1) -
            (-1 : R) ^ j * q ^ (j.choose 2 + n) * qBinom q n j *
              X ^ (n - j) * Y ^ (j + 1)) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [show Nat.choose 0 2 = 0 from rfl, pow_zero, one_mul, qBinom_zero_right,
        mul_one, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [add_comm _ (X ^ (n + 1))]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hexp : j.choose 2 + j + (n - j) = j.choose 2 + n := by omega
      rw [qBinom_succ_succ_dual q n j, pow_succ' (-1 : R) j, neg_one_mul, hch, pow_add,
        ← hexp, pow_add, pow_add]
      ring
    rw [hX, hY, hsum1, hrhs, Finset.sum_sub_distrib]
    ring

/-- **Cauchy Finite $q$-Binomial Theorem** in one-variable form over any commutative ring $R$:
$\prod_{i=0}^{n-1} (1 - z q^i) = \sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q z^k$. -/
theorem prod_one_sub_mul_pow_eq_sum_qBinom {R : Type*} [CommRing R] (z q : R) (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 - z * q ^ i)) =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * z ^ k := by
  simpa only [one_pow, mul_one] using prod_sub_mul_pow_eq_sum_qBinom (1 : R) z q n

/-- **Algebraic $q$-Vandermonde Identity** over any semiring $R$: for all $q \in R$ and
$a, b, u \in \mathbb{N}$,
$\binom{a + b}{u}_q = \sum_{i=0}^u q^{(a - i)(u - i)} \binom{a}{i}_q \binom{b}{u - i}_q$. -/
theorem qBinom_add_eq_sum {R : Type*} [Semiring R] (q : R) (a b u : ℕ) :
    qBinom q (a + b) u =
      ∑ i ∈ Finset.range (u + 1), q ^ ((a - i) * (u - i)) * qBinom q a i * qBinom q b (u - i) := by
  induction a generalizing u with
  | zero =>
    rw [zero_add, Finset.sum_range_succ' _ u]
    have hzero :
        (∑ k ∈ Finset.range u,
          q ^ ((0 - (k + 1)) * (u - (k + 1))) * qBinom q 0 (k + 1) * qBinom q b (u - (k + 1))) =
          0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [qBinom_zero_left_succ]
    simp [qBinom_zero_left_succ]
  | succ a ih =>
    cases u with
    | zero => simp
    | succ v =>
      rw [Nat.succ_add, qBinom_succ_succ, ih (v + 1), ih v]
      rw [Finset.sum_range_succ' _ (v + 1)]
      have hhead :
          q ^ ((a + 1 - 0) * (v + 1 - 0)) * qBinom q (a + 1) 0 * qBinom q b (v + 1 - 0) =
            q ^ (v + 1) *
              (q ^ ((a - 0) * (v + 1 - 0)) * qBinom q a 0 * qBinom q b (v + 1 - 0)) := by
        simp only [Nat.sub_zero, qBinom_zero_right, mul_one]
        rw [← mul_assoc, ← pow_add, Nat.add_mul, one_mul, add_comm (v + 1)]
      have hsplit :
          (∑ j ∈ Finset.range (v + 1),
            q ^ ((a + 1 - (j + 1)) * (v + 1 - (j + 1))) * qBinom q (a + 1) (j + 1) *
              qBinom q b (v + 1 - (j + 1))) =
            (∑ j ∈ Finset.range (v + 1),
              q ^ (v + 1) * (q ^ ((a - (j + 1)) * (v + 1 - (j + 1))) * qBinom q a (j + 1) *
                qBinom q b (v + 1 - (j + 1)))) +
            ∑ j ∈ Finset.range (v + 1),
              q ^ ((a - j) * (v - j)) * qBinom q a j * qBinom q b (v - j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, qBinom_succ_succ, mul_add, add_mul,
          ← mul_assoc, ← pow_add]
        congr 1
        rcases le_or_gt (j + 1) a with hja | haj
        · have hexp : (a - j) * (v - j) + (j + 1) = (v + 1) + (a - (j + 1)) * (v - j) := by
            have h1 : a - j = (a - (j + 1)) + 1 := by omega
            rw [h1, Nat.add_mul, one_mul]
            omega
          rw [hexp, pow_add]
          simp only [mul_assoc]
        · rw [qBinom_eq_zero_of_lt q haj]
          simp
      rw [mul_add, ← hhead, Finset.mul_sum, add_assoc]
      rw [show
          (∑ i ∈ Finset.range (v + 1),
              q ^ (v + 1) * (q ^ ((a - (i + 1)) * (v + 1 - (i + 1))) * qBinom q a (i + 1) *
                qBinom q b (v + 1 - (i + 1)))) +
            (q ^ ((a + 1 - 0) * (v + 1 - 0)) * qBinom q (a + 1) 0 * qBinom q b (v + 1 - 0) +
              ∑ i ∈ Finset.range (v + 1), q ^ ((a - i) * (v - i)) * qBinom q a i *
                qBinom q b (v - i)) =
          ((∑ i ∈ Finset.range (v + 1),
              q ^ (v + 1) * (q ^ ((a - (i + 1)) * (v + 1 - (i + 1))) * qBinom q a (i + 1) *
                qBinom q b (v + 1 - (i + 1)))) +
            ∑ i ∈ Finset.range (v + 1), q ^ ((a - i) * (v - i)) * qBinom q a i *
              qBinom q b (v - i)) +
            q ^ ((a + 1 - 0) * (v + 1 - 0)) * qBinom q (a + 1) 0 * qBinom q b (v + 1 - 0) by
        ac_rfl]
      rw [← hsplit]
      exact (Finset.sum_range_succ' (fun i ↦
        q ^ ((a + 1 - i) * (v + 1 - i)) * qBinom q (a + 1) i * qBinom q b (v + 1 - i))
        (v + 1)).symm

section QPochhammer

variable {R : Type*} [CommRing R]

/-- Cauchy $q$-binomial expansion of `TauCeti.qPochhammer`:
$(z; q)_n = \sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q z^k$. -/
theorem qPochhammer_eq_sum_qBinom (z q : R) (n : ℕ) :
    TauCeti.qPochhammer z q n =
      ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k * z ^ k := by
  rw [TauCeti.qPochhammer_def, prod_one_sub_mul_pow_eq_sum_qBinom]

/-- Cauchy monomial expansion of the $q$-Pochhammer polynomial
$(X; q)_n = \prod_{i=0}^{n-1} (1 - q^i X)$ in $R[X]$:
$(X; q)_n = \sum_{k=0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q X^k$. -/
theorem qPochhammer_X_C_eq_sum_monomial (q : R) (n : ℕ) :
    TauCeti.qPochhammer (Polynomial.X : Polynomial R) (Polynomial.C q) n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial k ((-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k) := by
  rw [qPochhammer_eq_sum_qBinom]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← RingHom.map_qBinom Polynomial.C q n k]
  simp only [← map_pow, ← map_neg, ← map_one Polynomial.C, ← map_mul,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Coefficient extraction for the $q$-Pochhammer polynomial $(X; q)_n$: for every
$k \in \mathbb{N}$, the $k$-th coefficient of $\prod_{i=0}^{n-1} (1 - q^i X)$ is
$(-1)^k q^{\binom{k}{2}} \binom{n}{k}_q$. -/
@[simp, grind =]
theorem coeff_qPochhammer_X_C (q : R) (n k : ℕ) :
    (TauCeti.qPochhammer (Polynomial.X : Polynomial R) (Polynomial.C q) n).coeff k =
      (-1 : R) ^ k * q ^ (k.choose 2) * qBinom q n k := by
  rw [qPochhammer_X_C_eq_sum_monomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]
  split_ifs with hkn
  · rfl
  · rw [qBinom_eq_zero_of_lt q (not_le.mp hkn), mul_zero]

end QPochhammer

end CauchyQBinomial

namespace Matrix

section GeneralLinearOrder

/-- The finite general linear group order formula
$\mathrm{cardGL}(q, r) = \prod_{i=0}^{r-1} (q^r - q^i)$ in $\mathbb{N}$. -/
def cardGL (q r : ℕ) : ℕ :=
  ∏ i ∈ Finset.range r, (q ^ r - q ^ i)

/-- Definitional unfolding of `Matrix.cardGL`. -/
theorem cardGL_def (q r : ℕ) : cardGL q r = ∏ i ∈ Finset.range r, (q ^ r - q ^ i) := rfl

/-- At rank $r = 0$, `Matrix.cardGL q 0 = 1`. -/
@[simp, grind =]
theorem cardGL_zero (q : ℕ) : cardGL q 0 = 1 := by
  simp [cardGL_def]

/-- At rank $r = 1$, `Matrix.cardGL q 1 = q - 1`. -/
@[simp, grind =]
theorem cardGL_one (q : ℕ) : cardGL q 1 = q - 1 := by
  simp [cardGL_def]

/-- Recurrence for `Matrix.cardGL`:
$\mathrm{cardGL}(q, r + 1) = (q^{r+1} - 1) q^r \, \mathrm{cardGL}(q, r)$. -/
theorem cardGL_succ (q r : ℕ) : cardGL q (r + 1) = (q ^ (r + 1) - 1) * q ^ r * cardGL q r := by
  rw [cardGL_def, cardGL_def, Finset.prod_range_succ' _ r, pow_zero, mul_comm _ (q ^ (r + 1) - 1),
    mul_assoc]
  congr 1
  have hfac :
      ∏ k ∈ Finset.range r, (q ^ (r + 1) - q ^ (k + 1)) =
        ∏ k ∈ Finset.range r, (q * (q ^ r - q ^ k)) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
  rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- For $q \ge 2$ and every $r \in \mathbb{N}$, `Matrix.cardGL q r` is strictly positive. -/
theorem cardGL_pos {q : ℕ} (hq : 2 ≤ q) (r : ℕ) : 0 < cardGL q r := by
  rw [cardGL_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hir : i < r := Finset.mem_range.mp hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega : 1 < q) hir)

/-- Over any finite field $F$ of cardinality $q = |F|$, the cardinality of $\mathrm{GL}_r(F)$
equals `Matrix.cardGL q r`. -/
theorem natCard_GL_eq_cardGL {F : Type*} [Field F] [Fintype F] (r : ℕ) :
    Nat.card (GL (Fin r) F) = cardGL (Fintype.card F) r := by
  rw [Matrix.card_GL_field, cardGL_def,
    Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card F ^ r - Fintype.card F ^ i) r]

end GeneralLinearOrder

section RankCount

/-- The Landsberg count of $m \times n$ matrices of rank $r$ over a finite field of order $q$,
defined as $\binom{m}{r}_q \binom{n}{r}_q \, \mathrm{cardGL}(q, r)$. -/
def rankCount (q m n r : ℕ) : ℕ :=
  qBinom q m r * qBinom q n r * cardGL q r

/-- Definitional unfolding of `Matrix.rankCount`. -/
theorem rankCount_def (q m n r : ℕ) :
    rankCount q m n r = qBinom q m r * qBinom q n r * cardGL q r := rfl

/-- At rank $r = 0$, `Matrix.rankCount q m n 0 = 1`. -/
@[simp, grind =]
theorem rankCount_zero_rank (q m n : ℕ) : rankCount q m n 0 = 1 := by
  simp [rankCount_def]

/-- Symmetry in matrix dimensions: `Matrix.rankCount q m n r = Matrix.rankCount q n m r`. -/
theorem rankCount_comm (q m n r : ℕ) : rankCount q m n r = rankCount q n m r := by
  rw [rankCount_def, rankCount_def, mul_comm (qBinom q m r)]

/-- Vanishing above the row count: if $m < r$, then `Matrix.rankCount q m n r = 0`. -/
theorem rankCount_eq_zero_of_lt_left {q m n r : ℕ} (h : m < r) : rankCount q m n r = 0 := by
  rw [rankCount_def, qBinom_eq_zero_of_lt q h, zero_mul, zero_mul]

/-- Vanishing above the column count: if $n < r$, then `Matrix.rankCount q m n r = 0`. -/
theorem rankCount_eq_zero_of_lt_right {q m n r : ℕ} (h : n < r) : rankCount q m n r = 0 := by
  rw [rankCount_comm]
  exact rankCount_eq_zero_of_lt_left h

/-- For $q \ge 2$ and $r \le m, n$, `Matrix.rankCount q m n r` is strictly positive. -/
theorem rankCount_pos {q m n r : ℕ} (hq : 2 ≤ q) (hm : r ≤ m) (hn : r ≤ n) :
    0 < rankCount q m n r := by
  rw [rankCount_def]
  exact Nat.mul_pos (Nat.mul_pos (Nat.qBinom_pos q hm) (Nat.qBinom_pos q hn)) (cardGL_pos hq r)

/-- For $q \ge 2$, `0 < Matrix.rankCount q m n r` holds if and only if $r \le m$ and $r \le n$. -/
theorem rankCount_pos_iff {q m n r : ℕ} (hq : 2 ≤ q) :
    0 < rankCount q m n r ↔ r ≤ m ∧ r ≤ n := by
  refine ⟨fun hpos ↦ ⟨?_, ?_⟩, fun ⟨hm, hn⟩ ↦ rankCount_pos hq hm hn⟩
  · by_contra hlt
    have h0 := rankCount_eq_zero_of_lt_left (q := q) (n := n) (not_le.mp hlt)
    omega
  · by_contra hlt
    have h0 := rankCount_eq_zero_of_lt_right (q := q) (m := m) (not_le.mp hlt)
    omega

/-- Pure natural-number product identity relating Gaussian $q$-binomial coefficients and
$\mathrm{cardGL}$: for all $q, m, r \in \mathbb{N}$,
$\binom{m}{r}_q \, \mathrm{cardGL}(q, r) = \prod_{i=0}^{r-1} (q^m - q^i)$. -/
theorem qBinom_mul_cardGL (q m r : ℕ) :
    qBinom q m r * cardGL q r = ∏ i ∈ Finset.range r, (q ^ m - q ^ i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [cardGL_succ, ← mul_assoc, ← mul_assoc, mul_assoc (qBinom q m (r + 1)),
      ← mul_assoc (qBinom q m (r + 1)), qBinom_mul_pow_sub_one]
    have hreassoc :
        qBinom q m r * (q ^ (m - r) - 1) * q ^ r * cardGL q r =
          (qBinom q m r * cardGL q r) * (q ^ r * (q ^ (m - r) - 1)) := by ring
    rw [hreassoc, ih]
    rcases lt_or_ge r m with hrm | hmr
    · have hpow : q ^ r * (q ^ (m - r) - 1) = q ^ m - q ^ r := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hrm.le]
      rw [hpow, Finset.prod_range_succ]
    · have hzero : m - r = 0 := Nat.sub_eq_zero_of_le hmr
      rw [hzero, pow_zero, Nat.sub_self, mul_zero, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hmr))
        (Nat.sub_self (q ^ m))).symm

/-- Mixed $q$-binomial/product formula for `Matrix.rankCount`:
$\mathrm{rankCount}(q, m, n, r) = \binom{m}{r}_q \prod_{i=0}^{r-1} (q^n - q^i)$. -/
theorem rankCount_eq_qBinom_mul_prod (q m n r : ℕ) :
    rankCount q m n r = qBinom q m r * ∏ i ∈ Finset.range r, (q ^ n - q ^ i) := by
  rw [rankCount_def, mul_assoc, qBinom_mul_cardGL]

/-- Symmetric mixed product/$q$-binomial formula for `Matrix.rankCount`:
$\mathrm{rankCount}(q, m, n, r) = \bigl(\prod_{i=0}^{r-1} (q^m - q^i)\bigr) \binom{n}{r}_q$. -/
theorem rankCount_eq_prod_mul_qBinom (q m n r : ℕ) :
    rankCount q m n r = (∏ i ∈ Finset.range r, (q ^ m - q ^ i)) * qBinom q n r := by
  rw [rankCount_comm, rankCount_eq_qBinom_mul_prod, mul_comm]

/-- Field-valued Landsberg product formula for `Matrix.rankCount`: for any field $K$ and
natural numbers $q \ge 1$ and $m, n, r \in \mathbb{N}$ such that $q^r \ne q^i$ in $K$ for all
$i < r$,
$(\mathrm{rankCount}(q, m, n, r) : K) =
\prod_{i=0}^{r-1} \frac{(q^m - q^i)(q^n - q^i)}{q^r - q^i}$. -/
theorem rankCount_cast_eq_prod_div {K : Type*} [Field K] {q : ℕ} (hq : 1 ≤ q) (m n r : ℕ)
    (hneq : ∀ i < r, (q : K) ^ r ≠ (q : K) ^ i) :
    (rankCount q m n r : K) =
      ∏ i ∈ Finset.range r,
        (((q : K) ^ m - (q : K) ^ i) * ((q : K) ^ n - (q : K) ^ i) /
          ((q : K) ^ r - (q : K) ^ i)) := by
  rcases lt_or_ge m r with hmr | hrm
  · rw [rankCount_eq_zero_of_lt_left hmr, Nat.cast_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hmr) (by simp)).symm
  · rcases lt_or_ge n r with hnr | hrn
    · rw [rankCount_eq_zero_of_lt_right hnr, Nat.cast_zero]
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr hnr) (by simp)).symm
    · have hnat :
          rankCount q m n r * cardGL q r =
            (∏ i ∈ Finset.range r, (q ^ m - q ^ i)) * ∏ i ∈ Finset.range r, (q ^ n - q ^ i) := by
        rw [rankCount_def, ← qBinom_mul_cardGL q m r, ← qBinom_mul_cardGL q n r]
        ring
      have hcast_prod : ∀ k : ℕ, r ≤ k →
          ((∏ i ∈ Finset.range r, (q ^ k - q ^ i) : ℕ) : K) =
            ∏ i ∈ Finset.range r, ((q : K) ^ k - (q : K) ^ i) := fun k hk ↦ by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hir : i < r := Finset.mem_range.mp hi
        rw [Nat.cast_sub (Nat.pow_le_pow_right hq (hir.le.trans hk)), Nat.cast_pow, Nat.cast_pow]
      have hcast := congrArg (Nat.cast : ℕ → K) hnat
      rw [Nat.cast_mul, Nat.cast_mul, cardGL_def, hcast_prod r le_rfl, hcast_prod m hrm,
        hcast_prod n hrn] at hcast
      have hden : (∏ i ∈ Finset.range r, ((q : K) ^ r - (q : K) ^ i)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i hi
        exact sub_ne_zero.mpr (hneq i (Finset.mem_range.mp hi))
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, eq_div_iff hden]
      exact hcast

/-- Rational Landsberg product formula for `Matrix.rankCount`: for $q \ge 2$ and all
$m, n, r \in \mathbb{N}$,
$(\mathrm{rankCount}(q, m, n, r) : \mathbb{Q}) =
\prod_{i=0}^{r-1} \frac{(q^m - q^i)(q^n - q^i)}{q^r - q^i}$. -/
theorem rankCount_rat_eq_prod_div {q : ℕ} (hq : 2 ≤ q) (m n r : ℕ) :
    (rankCount q m n r : ℚ) =
      ∏ i ∈ Finset.range r,
        (((q : ℚ) ^ m - (q : ℚ) ^ i) * ((q : ℚ) ^ n - (q : ℚ) ^ i) /
          ((q : ℚ) ^ r - (q : ℚ) ^ i)) := by
  refine rankCount_cast_eq_prod_div (by omega) m n r fun i hi ↦ ?_
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 1 < q)
  exact (pow_lt_pow_right₀ hq1 hi).ne'

end RankCount

section Landsberg

private def colRankEquiv {F ι : Type*} [Field F] (r : ℕ) :
    { L : Matrix ι (Fin r) F // L.rank = r } ≃ { s : Fin r → ι → F // LinearIndependent F s } where
  toFun L := ⟨L.val.col, by
    have hr := L.property
    rw [← finrank_span_range_col] at hr
    exact linearIndependent_iff_card_eq_finrank_span.mpr
      (by simpa [Set.finrank, Fintype.card_fin] using hr.symm)⟩
  invFun s := ⟨Matrix.of (fun i j ↦ s.val j i), by
    have hcol : (Matrix.of (fun i j ↦ s.val j i)).col = s.val := rfl
    rw [← finrank_span_range_col, hcol]
    exact (linearIndependent_iff_card_eq_finrank_span.mp s.property).symm.trans
      (Fintype.card_fin r)⟩
  left_inv L := Subtype.ext (by ext i j; rfl)
  right_inv s := Subtype.ext (by ext j i; rfl)

private lemma natCard_col_rank_eq {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ℕ}
    (hr : r ≤ Fintype.card ι) :
    Nat.card { L : Matrix ι (Fin r) F // L.rank = r } =
      ∏ i ∈ Finset.range r, (Fintype.card F ^ Fintype.card ι - Fintype.card F ^ i) := by
  rw [Nat.card_congr (colRankEquiv r), card_linearIndependent, Module.finrank_fintype_fun_eq_card,
    Fin.prod_univ_eq_prod_range
      (fun i ↦ Fintype.card F ^ Fintype.card ι - Fintype.card F ^ i) r]
  simpa [Module.finrank_fintype_fun_eq_card] using hr

private lemma natCard_row_rank_eq {F κ : Type*} [Field F] [Fintype F] [Fintype κ] {r : ℕ}
    (hr : r ≤ Fintype.card κ) :
    Nat.card { R : Matrix (Fin r) κ F // R.rank = r } =
      ∏ i ∈ Finset.range r, (Fintype.card F ^ Fintype.card κ - Fintype.card F ^ i) := by
  let e : { R : Matrix (Fin r) κ F // R.rank = r } ≃ { L : Matrix κ (Fin r) F // L.rank = r } :=
    { toFun := fun R ↦ ⟨R.valᵀ, by rw [Matrix.rank_transpose, R.property]⟩
      invFun := fun L ↦ ⟨L.valᵀ, by rw [Matrix.rank_transpose, L.property]⟩
      left_inv := fun R ↦ Subtype.ext (Matrix.transpose_transpose R.val)
      right_inv := fun L ↦ Subtype.ext (Matrix.transpose_transpose L.val) }
  rw [Nat.card_congr e]
  exact natCard_col_rank_eq hr

private lemma natCard_rank_mul_cardGL {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι]
    [Fintype κ] {r : ℕ} (hr1 : r ≤ Fintype.card ι) (hr2 : r ≤ Fintype.card κ) :
    Nat.card { X : Matrix ι κ F // X.rank = r } * cardGL (Fintype.card F) r =
      (∏ i ∈ Finset.range r, (Fintype.card F ^ Fintype.card ι - Fintype.card F ^ i)) *
        ∏ i ∈ Finset.range r, (Fintype.card F ^ Fintype.card κ - Fintype.card F ^ i) := by
  classical
  let Lset := { L : Matrix ι (Fin r) F // L.rank = r }
  let Rset := { R : Matrix (Fin r) κ F // R.rank = r }
  let Xset := { X : Matrix ι κ F // X.rank = r }
  let mulMap : Lset × Rset → Xset := fun p ↦
    ⟨p.1.val * p.2.val, by
      rw [Matrix.rank_mul_eq_right_of_rank_eq_card p.1.val p.2.val
        (by simpa [Fintype.card_fin] using p.1.property), p.2.property]⟩
  have hfiber : ∀ x : Xset, Nat.card { p : Lset × Rset // mulMap p = x } =
      Nat.card (GL (Fin r) F) := fun x ↦ by
    obtain ⟨L₀', R₀', hX'⟩ := x.val.exists_eq_mul_fin_rank
    let e : Fin r ≃ Fin x.val.rank := finCongr x.property.symm
    let L₀ : Matrix ι (Fin r) F := L₀'.submatrix id e
    let R₀ : Matrix (Fin r) κ F := R₀'.submatrix e id
    have hfact : x.val = L₀ * R₀ := by
      simpa [L₀, R₀, Matrix.submatrix_mul_equiv] using hX'
    have hL₀ : L₀.rank = Fintype.card (Fin r) :=
      Matrix.rank_left_factor_eq (by simpa [Fintype.card_fin] using x.property) hfact
    have hR₀ : R₀.rank = r := by
      rw [← Matrix.rank_mul_eq_right_of_rank_eq_card L₀ R₀ hL₀, ← hfact, x.property]
    let ψ : GL (Fin r) F → { p : Lset × Rset // mulMap p = x } := fun g ↦
      ⟨(⟨L₀ * (g : Matrix (Fin r) (Fin r) F), by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnits_det_units g), hL₀,
            Fintype.card_fin]⟩,
        ⟨((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) * R₀, by
          rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnits_det_units g⁻¹), hR₀]⟩),
        Subtype.ext (by
          change (L₀ * (g : Matrix (Fin r) (Fin r) F)) *
              (((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) * R₀) = x.val
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g : Matrix (Fin r) (Fin r) F),
            ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, ← hfact])⟩
    have hψ : Function.Bijective ψ := by
      constructor
      · intro g₁ g₂ hg
        have hL : L₀ * (g₁ : Matrix (Fin r) (Fin r) F) = L₀ * (g₂ : Matrix (Fin r) (Fin r) F) :=
          congrArg (fun z ↦ z.val.1.val) hg
        have hinj : Function.Injective L₀.mulVec :=
          (Matrix.rank_eq_card_iff_mulVec_injective L₀).mp hL₀
        exact Units.ext (Matrix.mul_left_cancel_of_mulVec_injective hinj hL)
      · rintro ⟨⟨⟨L, hL⟩, ⟨R, hR⟩⟩, hp⟩
        have hp' : L * R = x.val := congrArg Subtype.val hp
        obtain ⟨g, hLg, hRg⟩ := Matrix.exists_unit_eq_mul_of_rank_factorization
          (by simpa [Fintype.card_fin] using x.property) hfact hp'.symm
        refine ⟨g, Subtype.ext ?_⟩
        ext1 <;> exact Subtype.ext (by simp [ψ, hLg, hRg])
    exact (Nat.card_congr (Equiv.ofBijective ψ hψ)).symm
  have hprod : Nat.card (Lset × Rset) = Nat.card Xset * Nat.card (GL (Fin r) F) := by
    have hsig := Nat.card_congr (Equiv.sigmaFiberEquiv mulMap)
    rw [Nat.card_sigma] at hsig
    rw [← hsig]
    calc ∑ x : Xset, Nat.card { p : Lset × Rset // mulMap p = x }
        = ∑ _x : Xset, Nat.card (GL (Fin r) F) := Finset.sum_congr rfl fun x _ ↦ hfiber x
      _ = Nat.card Xset * Nat.card (GL (Fin r) F) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [Nat.card_prod, natCard_col_rank_eq hr1, natCard_row_rank_eq hr2,
    natCard_GL_eq_cardGL] at hprod
  exact hprod.symm

/-- **Landsberg's Theorem** (mixed $q$-binomial/product form): over any finite field $F$ of
cardinality $q = |F|$, the number of $\iota \times \kappa$ matrices of rank $r$ over $F$ is
$\binom{|\iota|}{r}_q \prod_{i=0}^{r-1} (q^{|\kappa|} - q^i)$. -/
theorem natCard_rank_eq_prod {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype κ]
    (r : ℕ) :
    Nat.card { X : Matrix ι κ F // X.rank = r } =
      qBinom (Fintype.card F) (Fintype.card ι) r *
        ∏ i ∈ Finset.range r, (Fintype.card F ^ Fintype.card κ - Fintype.card F ^ i) := by
  rcases lt_or_ge (Fintype.card ι) r with hlt1 | hr1
  · let : IsEmpty { X : Matrix ι κ F // X.rank = r } :=
      ⟨fun X ↦ absurd ((X.property ▸ X.val.rank_le_card_height).trans_lt hlt1) (lt_irrefl _)⟩
    rw [Nat.card_of_isEmpty, qBinom_eq_zero_of_lt _ hlt1, zero_mul]
  · rcases lt_or_ge (Fintype.card κ) r with hlt2 | hr2
    · let : IsEmpty { X : Matrix ι κ F // X.rank = r } :=
        ⟨fun X ↦ absurd ((X.property ▸ X.val.rank_le_card_width).trans_lt hlt2) (lt_irrefl _)⟩
      have hzero : ∏ i ∈ Finset.range r,
          (Fintype.card F ^ Fintype.card κ - Fintype.card F ^ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt2) (Nat.sub_self _)
      rw [Nat.card_of_isEmpty, hzero, mul_zero]
    · have hmul := natCard_rank_mul_cardGL (F := F) hr1 hr2
      rw [← qBinom_mul_cardGL (Fintype.card F) (Fintype.card ι) r] at hmul
      have hreassoc :
          qBinom (Fintype.card F) (Fintype.card ι) r * cardGL (Fintype.card F) r *
              ∏ i ∈ Finset.range r, (Fintype.card F ^ Fintype.card κ - Fintype.card F ^ i) =
            (qBinom (Fintype.card F) (Fintype.card ι) r *
              ∏ i ∈ Finset.range r, (Fintype.card F ^ Fintype.card κ - Fintype.card F ^ i)) *
              cardGL (Fintype.card F) r := by ring
      rw [hreassoc] at hmul
      exact Nat.eq_of_mul_eq_mul_right (cardGL_pos Fintype.one_lt_card r) hmul

/-- **Landsberg's Theorem** (`Matrix.rankCount` form): over any finite field $F$ of cardinality
$q = |F|$, the number of $\iota \times \kappa$ matrices of rank $r$ over $F$ is
`Matrix.rankCount q |ι| |κ| r`. -/
theorem natCard_rank_eq {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype κ]
    (r : ℕ) :
    Nat.card { X : Matrix ι κ F // X.rank = r } =
      rankCount (Fintype.card F) (Fintype.card ι) (Fintype.card κ) r := by
  rw [natCard_rank_eq_prod, rankCount_eq_qBinom_mul_prod]

/-- **Landsberg's Theorem** (rational product form): over any finite field $F$ of cardinality
$q = |F|$, the rational cardinality of rank-$r$ matrices of shape $\iota \times \kappa$ is
$\prod_{i=0}^{r-1} \frac{(q^{|\iota|} - q^i)(q^{|\kappa|} - q^i)}{q^r - q^i}$. -/
theorem natCard_rank_rat_eq_prod_div {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι]
    [Fintype κ] (r : ℕ) :
    (Nat.card { X : Matrix ι κ F // X.rank = r } : ℚ) =
      ∏ i ∈ Finset.range r,
        (((Fintype.card F : ℚ) ^ Fintype.card ι - (Fintype.card F : ℚ) ^ i) *
          ((Fintype.card F : ℚ) ^ Fintype.card κ - (Fintype.card F : ℚ) ^ i) /
          ((Fintype.card F : ℚ) ^ r - (Fintype.card F : ℚ) ^ i)) := by
  rw [natCard_rank_eq, rankCount_rat_eq_prod_div Fintype.one_lt_card]

/-- Specialization of Landsberg's theorem to $\mathrm{Fin}\, m \times \mathrm{Fin}\, n$ matrices
over a finite field $F$ of cardinality $q = |F|$. -/
theorem natCard_fin_rank_eq {F : Type*} [Field F] [Fintype F] (m n r : ℕ) :
    Nat.card { X : Matrix (Fin m) (Fin n) F // X.rank = r } =
      rankCount (Fintype.card F) m n r := by
  simpa only [Fintype.card_fin] using natCard_rank_eq (F := F) (ι := Fin m) (κ := Fin n) r

/-- Partitioning all $m \times n$ matrices over a finite field $F$ of cardinality $q = |F|$ by
rank yields $\sum_{r=0}^{\min(m, n)} \mathrm{rankCount}(q, m, n, r) = q^{m n}$. -/
theorem sum_rankCount_eq_pow {F : Type*} [Field F] [Fintype F] (m n : ℕ) :
    ∑ r ∈ Finset.range (min m n + 1), rankCount (Fintype.card F) m n r =
      Fintype.card F ^ (m * n) := by
  classical
  have hpart :
      (Finset.univ : Finset (Matrix (Fin m) (Fin n) F)).card =
        ∑ r ∈ Finset.range (min m n + 1),
          (Finset.univ.filter (fun X : Matrix (Fin m) (Fin n) F ↦ X.rank = r)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun X : Matrix (Fin m) (Fin n) F ↦ X.rank)
      fun X _ ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
    exact ⟨X.rank_le_height, X.rank_le_width⟩
  have hsum :
      ∑ r ∈ Finset.range (min m n + 1),
          (Finset.univ.filter (fun X : Matrix (Fin m) (Fin n) F ↦ X.rank = r)).card =
        ∑ r ∈ Finset.range (min m n + 1), rankCount (Fintype.card F) m n r := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_fin_rank_eq]
  rw [← hsum, ← hpart, Finset.card_univ, ← Nat.card_eq_fintype_card, Matrix.card_matrix,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, mul_comm n m]

end Landsberg

section RankPoly

/-- The matrix rank generating polynomial
$\sum_{r=0}^{\min(m, n)} \mathrm{rankCount}(q, m, n, r) X^r \in \mathbb{Z}[X]$. -/
noncomputable def rankPoly (q m n : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (min m n + 1), Polynomial.monomial r (rankCount q m n r : ℤ)

/-- Definitional unfolding of `Matrix.rankPoly`. -/
theorem rankPoly_def (q m n : ℕ) :
    rankPoly q m n =
      ∑ r ∈ Finset.range (min m n + 1), Polynomial.monomial r (rankCount q m n r : ℤ) := rfl

/-- When $m = 0$, `Matrix.rankPoly q 0 n = 1`. -/
@[simp, grind =]
theorem rankPoly_zero_left (q n : ℕ) : rankPoly q 0 n = 1 := by
  simp [rankPoly_def]

/-- When $n = 0$, `Matrix.rankPoly q m 0 = 1`. -/
@[simp, grind =]
theorem rankPoly_zero_right (q m : ℕ) : rankPoly q m 0 = 1 := by
  simp [rankPoly_def]

/-- Symmetry of `Matrix.rankPoly` in the matrix dimensions $m$ and $n$. -/
theorem rankPoly_comm (q m n : ℕ) : rankPoly q m n = rankPoly q n m := by
  rw [rankPoly_def, rankPoly_def, min_comm m n]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [rankCount_comm]

/-- Coefficient extraction for `Matrix.rankPoly`: for every $r \in \mathbb{N}$,
the $r$-th coefficient of `Matrix.rankPoly q m n` is `(Matrix.rankCount q m n r : ℤ)`. -/
@[simp, grind =]
theorem rankPoly_coeff (q m n r : ℕ) : (rankPoly q m n).coeff r = (rankCount q m n r : ℤ) := by
  rw [rankPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]
  split_ifs with hr
  · rfl
  · rcases lt_or_ge m r with hmr | hrm
    · rw [rankCount_eq_zero_of_lt_left hmr, Nat.cast_zero]
    · have hnr : n < r := by omega
      rw [rankCount_eq_zero_of_lt_right hnr, Nat.cast_zero]

/-- Evaluating `Matrix.rankPoly (Fintype.card F) m n` at $1$ yields $|F|^{mn}$ for any finite
field $F$. -/
theorem rankPoly_eval_one {F : Type*} [Field F] [Fintype F] (m n : ℕ) :
    (rankPoly (Fintype.card F) m n).eval 1 = (Fintype.card F : ℤ) ^ (m * n) := by
  rw [rankPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, one_pow, mul_one]
  exact_mod_cast sum_rankCount_eq_pow (F := F) m n

/-- Boundary row-step identity for `Matrix.rankCount` at rank $0$. -/
theorem rankCount_succ_left_zero (q m n : ℕ) : rankCount q (m + 1) n 0 = 1 :=
  rankCount_zero_rank q (m + 1) n

/-- Row-step recurrence for `Matrix.rankCount` at positive rank $r + 1$:
$\mathrm{rankCount}(q, m+1, n, r+1) = q^{r+1} \mathrm{rankCount}(q, m, n, r+1) +
(q^n - q^r) \mathrm{rankCount}(q, m, n, r)$. -/
theorem rankCount_succ_left_succ (q m n r : ℕ) :
    rankCount q (m + 1) n (r + 1) =
      q ^ (r + 1) * rankCount q m n (r + 1) + (q ^ n - q ^ r) * rankCount q m n r := by
  rw [rankCount_eq_qBinom_mul_prod, rankCount_eq_qBinom_mul_prod, rankCount_eq_qBinom_mul_prod,
    qBinom_succ_succ, add_mul, Finset.prod_range_succ]
  ring

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (P : Polynomial R) (a : R) (k : ℕ) :
    (P.comp (Polynomial.C a * Polynomial.X)).coeff k = a ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc,
      ← Polynomial.C_mul]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      ring
    · rw [mul_zero]

private lemma comp_C_mul_X_assoc {R : Type*} [CommRing R] (P : Polynomial R) (a b : R) :
    (P.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C b * Polynomial.X) =
      P.comp (Polynomial.C (a * b) * Polynomial.X) := by
  rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul]

/-- Row-step polynomial recurrence for `Matrix.rankPoly`: for $q \ge 1$ and $m, n \in \mathbb{N}$,
$P_{q, m+1, n}(X) = (1 - X) P_{q, m, n}(q X) + q^n X P_{q, m, n}(X)$. -/
theorem rankPoly_succ_left {q : ℕ} (hq : 1 ≤ q) (m n : ℕ) :
    rankPoly q (m + 1) n =
      (1 - Polynomial.X) * (rankPoly q m n).comp (Polynomial.C (q : ℤ) * Polynomial.X) +
        Polynomial.C ((q : ℤ) ^ n) * Polynomial.X * rankPoly q m n := by
  ext k
  rw [rankPoly_coeff, Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub,
    coeff_comp_C_mul_X, mul_assoc (Polynomial.C ((q : ℤ) ^ n)), Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    rw [rankCount_succ_left_zero]
    simp [rankPoly_coeff]
  | succ r =>
    simp only [Polynomial.coeff_X_mul, rankPoly_coeff, coeff_comp_C_mul_X]
    have hrec := congrArg (Nat.cast : ℕ → ℤ) (rankCount_succ_left_succ q m n r)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at hrec
    rcases le_or_gt r n with hrn | hnr
    · rw [Nat.cast_sub (Nat.pow_le_pow_right hq hrn), Nat.cast_pow, Nat.cast_pow] at hrec
      rw [hrec]
      ring
    · simp only [rankCount_eq_zero_of_lt_right hnr, Nat.cast_zero, mul_zero, add_zero,
        sub_zero] at hrec ⊢
      rw [hrec]

/-- Square-matrix polynomial recurrence for `Matrix.rankPoly`: for $q \ge 1$ and $n \in \mathbb{N}$,
$P_{q, n+1, n+1}(X) = (1 - X)(1 - q X) P_{q, n, n}(q^2 X) +
2 q^{n+1} X (1 - X) P_{q, n, n}(q X) + q^{2n+1} X^2 P_{q, n, n}(X)$. -/
theorem rankPoly_succ_sq {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    rankPoly q (n + 1) (n + 1) =
      (1 - Polynomial.X) * (1 - Polynomial.C (q : ℤ) * Polynomial.X) *
          (rankPoly q n n).comp (Polynomial.C ((q : ℤ) ^ 2) * Polynomial.X) +
        2 * Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X * (1 - Polynomial.X) *
          (rankPoly q n n).comp (Polynomial.C (q : ℤ) * Polynomial.X) +
        Polynomial.C ((q : ℤ) ^ (2 * n + 1)) * Polynomial.X ^ 2 * rankPoly q n n := by
  have h1 := rankPoly_succ_left hq n (n + 1)
  have h0 : rankPoly q n (n + 1) =
      (1 - Polynomial.X) * (rankPoly q n n).comp (Polynomial.C (q : ℤ) * Polynomial.X) +
        Polynomial.C ((q : ℤ) ^ n) * Polynomial.X * rankPoly q n n := by
    rw [rankPoly_comm, rankPoly_succ_left hq n n]
  have h0comp :
      (rankPoly q n (n + 1)).comp (Polynomial.C (q : ℤ) * Polynomial.X) =
        (1 - Polynomial.C (q : ℤ) * Polynomial.X) *
            (rankPoly q n n).comp (Polynomial.C ((q : ℤ) ^ 2) * Polynomial.X) +
          Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X *
            (rankPoly q n n).comp (Polynomial.C (q : ℤ) * Polynomial.X) := by
    rw [h0, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp, Polynomial.C_comp,
      comp_C_mul_X_assoc, ← sq (q : ℤ)]
    have hpow : Polynomial.C ((q : ℤ) ^ n) * (Polynomial.C (q : ℤ) * Polynomial.X) =
        Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X := by
      rw [← mul_assoc, ← Polynomial.C_mul, ← pow_succ]
    rw [hpow]
  have hpow2 :
      Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X *
          (Polynomial.C ((q : ℤ) ^ n) * Polynomial.X * rankPoly q n n) =
        Polynomial.C ((q : ℤ) ^ (2 * n + 1)) * Polynomial.X ^ 2 * rankPoly q n n := by
    have hexp : n + 1 + n = 2 * n + 1 := by omega
    calc Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X *
          (Polynomial.C ((q : ℤ) ^ n) * Polynomial.X * rankPoly q n n)
        = (Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.C ((q : ℤ) ^ n)) *
            (Polynomial.X * Polynomial.X) * rankPoly q n n := by ring
      _ = Polynomial.C ((q : ℤ) ^ (2 * n + 1)) * Polynomial.X ^ 2 * rankPoly q n n := by
          rw [← Polynomial.C_mul, ← pow_add, hexp, ← sq]
  rw [h1, h0comp, h0, mul_add, mul_add, ← add_assoc, hpow2]
  ring

/-- Shifted square-matrix polynomial recurrence for `Matrix.rankPoly`: for $q \ge 1$ and $n \ge 1$,
$P_{q, n, n}(X) = (1 - X)(1 - q X) P_{q, n-1, n-1}(q^2 X) +
2 q^n X (1 - X) P_{q, n-1, n-1}(q X) + q^{2n-1} X^2 P_{q, n-1, n-1}(X)$. -/
theorem rankPoly_sq_rec {q : ℕ} (hq : 1 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    rankPoly q n n =
      (1 - Polynomial.X) * (1 - Polynomial.C (q : ℤ) * Polynomial.X) *
          (rankPoly q (n - 1) (n - 1)).comp (Polynomial.C ((q : ℤ) ^ 2) * Polynomial.X) +
        2 * Polynomial.C ((q : ℤ) ^ n) * Polynomial.X * (1 - Polynomial.X) *
          (rankPoly q (n - 1) (n - 1)).comp (Polynomial.C (q : ℤ) * Polynomial.X) +
        Polynomial.C ((q : ℤ) ^ (2 * n - 1)) * Polynomial.X ^ 2 *
          rankPoly q (n - 1) (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    simpa only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
      rankPoly_succ_sq hq m

end RankPoly

section MatrixRankWitnesses

/-- Concrete witness over $\mathbb{F}_2$: there is exactly $1$ rank-$0$ matrix of size
$2 \times 2$. -/
theorem natCard_fin_two_two_rank_zero_zmod_two :
    Nat.card { X : Matrix (Fin 2) (Fin 2) (ZMod 2) // X.rank = 0 } = 1 := by
  rw [natCard_fin_rank_eq, ZMod.card]
  decide

/-- Concrete witness over $\mathbb{F}_2$: there are exactly $9$ rank-$1$ matrices of size
$2 \times 2$. -/
theorem natCard_fin_two_two_rank_one_zmod_two :
    Nat.card { X : Matrix (Fin 2) (Fin 2) (ZMod 2) // X.rank = 1 } = 9 := by
  rw [natCard_fin_rank_eq, ZMod.card]
  decide

/-- Concrete witness over $\mathbb{F}_2$: there are exactly $6$ rank-$2$ matrices of size
$2 \times 2$. -/
theorem natCard_fin_two_two_rank_two_zmod_two :
    Nat.card { X : Matrix (Fin 2) (Fin 2) (ZMod 2) // X.rank = 2 } = 6 := by
  rw [natCard_fin_rank_eq, ZMod.card]
  decide

/-- Concrete witness over $\mathbb{F}_2$: there are exactly $42$ rank-$2$ matrices of size
$2 \times 3$. -/
theorem natCard_fin_two_three_rank_two_zmod_two :
    Nat.card { X : Matrix (Fin 2) (Fin 3) (ZMod 2) // X.rank = 2 } = 42 := by
  rw [natCard_fin_rank_eq, ZMod.card]
  decide

/-- Concrete witness over $\mathbb{F}_3$: there are exactly $32$ rank-$1$ matrices of size
$2 \times 2$. -/
theorem natCard_fin_two_two_rank_one_zmod_three :
    Nat.card { X : Matrix (Fin 2) (Fin 2) (ZMod 3) // X.rank = 1 } = 32 := by
  rw [natCard_fin_rank_eq, ZMod.card]
  decide

end MatrixRankWitnesses

end Matrix
