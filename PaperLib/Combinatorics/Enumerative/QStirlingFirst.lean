module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Unsigned $q$-Stirling Numbers of the First Kind

This module develops the unsigned $q$-Stirling numbers of the first kind $c_q(n, k)$ over
arbitrary semirings and rings, their universal polynomials $c_X(n, k) \in R[X]$, coefficient
nonnegativity over $\mathbb{Z}$, rising $q$-Pochhammer products, and monomial expansions of
rising $q$-Pochhammer products and shifted $q$-integer products.

## Main declarations

- `PaperLib.QAnalogue.qUnsignedStirlingFirst`: unsigned $q$-Stirling numbers of the first kind
  $c_q(n, k)$ over a semiring.
- `PaperLib.QAnalogue.polyQUnsignedStirlingFirst`: universal polynomial $c_X(n, k) \in R[X]$ over
  a semiring.
- `PaperLib.QAnalogue.qUnsignedStirlingFirst_of_lt`,
  `PaperLib.QAnalogue.qUnsignedStirlingFirst_self`,
  `PaperLib.QAnalogue.qUnsignedStirlingFirst_succ_one`,
  `PaperLib.QAnalogue.map_qUnsignedStirlingFirst`,
  `PaperLib.QAnalogue.qUnsignedStirlingFirst_one_left`,
  `PaperLib.QAnalogue.qUnsignedStirlingFirst_one_left_eq_signed`,
  `PaperLib.QAnalogue.qUnsignedStirlingFirst_zero_left`: vanishing, diagonal and first-column
  evaluations, functoriality, and specializations at $q = 1$ and $q = 0$.
- `PaperLib.QAnalogue.qRisingPochhammer`: rising $q$-Pochhammer product
  $\prod_{m = 0}^{n - 1} ([m]_q + q^m x)$ over a semiring.
- `PaperLib.QAnalogue.prod_qInt_add_pow_mul_X_eq_sum_qUnsignedStirlingFirst`,
  `PaperLib.QAnalogue.qRisingPochhammer_eq_sum_qUnsignedStirlingFirst`,
  `PaperLib.QAnalogue.prod_qInt_add_eq_sum_qUnsignedStirlingFirst`,
  `PaperLib.QAnalogue.sum_qUnsignedStirlingFirst`: rising $q$-Pochhammer and shifted $q$-integer
  product expansions over commutative semirings, and the row-sum identity
  $\sum_{k=0}^n c_q(n, k) = [n]_q!$.
- `PaperLib.QAnalogue.coeff_polyQUnsignedStirlingFirst_nonneg`: coefficient nonnegativity of
  $c_X(n, k) \in \mathbb{Z}[X]$.
- `PaperLib.QAnalogue.qUnsignedStirlingFirst_three_two`: concrete evaluation
  $c_q(3, 2) = q + 2 q^2$.

## References

* Takao Komatsu, Rusen Li, *Summation formulas of $q$-hyperharmonic numbers*, arXiv:2102.12688
  (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.QAnalogue

open _root_.QAnalogue

section QUnsignedStirlingFirstSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The unsigned $q$-Stirling number of the first kind $c_q(n, k)$ over a semiring `A`, defined by
$c_q(0, 0) = 1$, $c_q(0, k + 1) = 0$, $c_q(n + 1, 0) = 0$, and
$c_q(n + 1, k + 1) = [n]_q c_q(n, k + 1) + q^n c_q(n, k)$. -/
@[expose] def qUnsignedStirlingFirst (q : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    qInt q n * qUnsignedStirlingFirst q n (k + 1) + q ^ n * qUnsignedStirlingFirst q n k

/-- Structural unfolding of `PaperLib.QAnalogue.qUnsignedStirlingFirst` in a semiring `A`. -/
lemma qUnsignedStirlingFirst_def (q : A) (n k : ℕ) :
    qUnsignedStirlingFirst q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        qInt q n * qUnsignedStirlingFirst q n (k + 1) + q ^ n * qUnsignedStirlingFirst q n k := by
  cases n <;> cases k <;> rfl

/-- Base case $c_q(0, 0) = 1$ in a semiring `A`. -/
lemma qUnsignedStirlingFirst_zero_zero (q : A) : qUnsignedStirlingFirst q 0 0 = 1 := rfl

/-- Boundary vanishing $c_q(0, k + 1) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma qUnsignedStirlingFirst_zero_succ (q : A) (k : ℕ) :
    qUnsignedStirlingFirst q 0 (k + 1) = 0 := rfl

/-- Boundary vanishing $c_q(n + 1, 0) = 0$ in a semiring `A`. -/
@[simp, grind =] lemma qUnsignedStirlingFirst_succ_zero (q : A) (n : ℕ) :
    qUnsignedStirlingFirst q (n + 1) 0 = 0 := rfl

/-- Triangular recurrence $c_q(n + 1, k + 1) = [n]_q c_q(n, k + 1) + q^n c_q(n, k)$ in a
semiring `A`. -/
@[grind =] lemma qUnsignedStirlingFirst_succ_succ (q : A) (n k : ℕ) :
    qUnsignedStirlingFirst q (n + 1) (k + 1) =
      qInt q n * qUnsignedStirlingFirst q n (k + 1) + q ^ n * qUnsignedStirlingFirst q n k := rfl

/-- Vanishing of $c_q(n, k)$ above the diagonal ($n < k$) in a semiring `A`. -/
lemma qUnsignedStirlingFirst_of_lt (q : A) {n k : ℕ} (h : n < k) :
    qUnsignedStirlingFirst q n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h); rfl
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [qUnsignedStirlingFirst_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero,
        mul_zero, add_zero]

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Diagonal evaluation $c_q(n, n) = q^{\binom{n}{2}}$ in a semiring `A`. -/
@[simp, grind =] lemma qUnsignedStirlingFirst_self (q : A) (n : ℕ) :
    qUnsignedStirlingFirst q n n = q ^ (n.choose 2) := by
  induction n with
  | zero => simp [qUnsignedStirlingFirst_zero_zero]
  | succ n ih =>
    rw [qUnsignedStirlingFirst_succ_succ, qUnsignedStirlingFirst_of_lt q (Nat.lt_succ_self n),
      mul_zero, zero_add, ih, ← pow_add, ← choose_two_succ]

private lemma qInt_mul_pow_comm_aux (q : A) (m r : ℕ) : qInt q m * q ^ r = q ^ r * qInt q m := by
  induction m with
  | zero => simp
  | succ m ih => rw [qInt_succ, add_mul, mul_add, ih, ← pow_add, ← pow_add, add_comm m r]

private lemma qInt_comm (q : A) (m k : ℕ) : qInt q m * qInt q k = qInt q k * qInt q m := by
  induction k with
  | zero => simp
  | succ k ih => rw [qInt_succ, mul_add, add_mul, ih, qInt_mul_pow_comm_aux]

private lemma qInt_mul_qFactorial_comm (q : A) (m n : ℕ) :
    qInt q m * qFactorial q n = qFactorial q n * qInt q m := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ, ← mul_assoc, ih, mul_assoc, qInt_comm, ← mul_assoc]

/-- First-column evaluation $c_q(n + 1, 1) = [n]_q!$ in a semiring `A`. -/
lemma qUnsignedStirlingFirst_succ_one (q : A) (n : ℕ) :
    qUnsignedStirlingFirst q (n + 1) 1 = qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qUnsignedStirlingFirst_succ_succ, qUnsignedStirlingFirst_succ_zero, mul_zero, add_zero, ih,
      qInt_mul_qFactorial_comm, qFactorial_succ]

/-- Every ring homomorphism between semirings preserves
`PaperLib.QAnalogue.qUnsignedStirlingFirst`. -/
lemma map_qUnsignedStirlingFirst (f : A →+* B) (q : A) (n k : ℕ) :
    f (qUnsignedStirlingFirst q n k) = qUnsignedStirlingFirst (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [qUnsignedStirlingFirst_succ_succ, ih, map_qInt]

/-- Specialization $c_1(n, k) = \genfrac{[}{]}{0pt}{}{n}{k}$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qUnsignedStirlingFirst_one_left (n k : ℕ) :
    qUnsignedStirlingFirst (1 : A) n k = (Nat.stirlingFirst n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k <;> simp [qUnsignedStirlingFirst_succ_succ, ih, Nat.stirlingFirst_succ_succ]

private lemma qInt_zero_left_succ (k : ℕ) : qInt (0 : A) (k + 1) = 1 := by
  rw [qInt_succ', zero_mul, add_zero]

private lemma qFactorial_zero_left (n : ℕ) : qFactorial (0 : A) n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ, ih, qInt_zero_left_succ, mul_one]

private lemma qUnsignedStirlingFirst_zero_left_add_two (n k : ℕ) :
    qUnsignedStirlingFirst (0 : A) (n + 1) (k + 2) = 0 := by
  induction n with
  | zero => exact qUnsignedStirlingFirst_of_lt (0 : A) (by omega : 1 < k + 2)
  | succ n ih =>
    rw [qUnsignedStirlingFirst_succ_succ, ih, mul_zero, zero_add,
      zero_pow (Nat.succ_ne_zero n), zero_mul]

/-- Complete specialization of $c_0(n, k)$ at $q = 0$ in a semiring `A`. -/
lemma qUnsignedStirlingFirst_zero_left (n k : ℕ) :
    qUnsignedStirlingFirst (0 : A) n k = if (n = 0 ∧ k = 0) ∨ (1 ≤ n ∧ k = 1) then 1 else 0 := by
  cases n with
  | zero => cases k <;> simp
  | succ n =>
    match k with
    | 0 => simp
    | 1 => rw [qUnsignedStirlingFirst_succ_one, qFactorial_zero_left]; simp
    | k + 2 => rw [qUnsignedStirlingFirst_zero_left_add_two]; simp

/-- Row-sum evaluation $\sum_{k=0}^{n} c_q(n, k) = [n]_q!$ in any semiring `A`. -/
theorem sum_qUnsignedStirlingFirst (q : A) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), qUnsignedStirlingFirst q n k = qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        qInt q n * ∑ k ∈ Finset.range (n + 1), qUnsignedStirlingFirst q n (k + 1) =
          qInt q n * ∑ k ∈ Finset.range (n + 1), qUnsignedStirlingFirst q n k := by
      cases n with
      | zero => simp
      | succ n =>
        congr 1
        rw [Finset.sum_range_succ' (fun k ↦ qUnsignedStirlingFirst q (n + 1) k) (n + 1),
          Finset.sum_range_succ (fun k ↦ qUnsignedStirlingFirst q (n + 1) (k + 1)) (n + 1),
          qUnsignedStirlingFirst_succ_zero, qUnsignedStirlingFirst_of_lt q (Nat.lt_succ_self _),
          add_zero]
    rw [Finset.sum_range_succ' (fun k ↦ qUnsignedStirlingFirst q (n + 1) k) (n + 1),
      qUnsignedStirlingFirst_succ_zero, add_zero]
    simp_rw [qUnsignedStirlingFirst_succ_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hshift, ih, ← add_mul, ← qInt_succ, qInt_mul_qFactorial_comm, qFactorial_succ]

end QUnsignedStirlingFirstSemiring

section QUnsignedStirlingFirstRing

variable {A : Type*} [Ring A]

/-- Specialization at $q = 1$ in terms of signed Stirling numbers of the first kind over any
ring `A`: $c_1(n, k) = (-1)^{n + k} s(n, k)$. -/
lemma qUnsignedStirlingFirst_one_left_eq_signed (n k : ℕ) :
    qUnsignedStirlingFirst (1 : A) n k =
      (((-1 : ℤ) ^ (n + k) * Nat.signedStirlingFirst n k : ℤ) : A) := by
  rw [qUnsignedStirlingFirst_one_left]
  suffices h : (Nat.stirlingFirst n k : ℤ) = (-1 : ℤ) ^ (n + k) * Nat.signedStirlingFirst n k by
    rw [← Int.cast_natCast, h]
  rcases le_or_gt k n with hkn | hnk
  · rw [Nat.signedStirlingFirst_def, ← mul_assoc, ← pow_add]
    have heven : (-1 : ℤ) ^ (n + k + (n - k)) = 1 := by
      rw [show n + k + (n - k) = 2 * n by omega, pow_mul]
      norm_num
    rw [heven, one_mul]
  · rw [Nat.stirlingFirst_eq_zero_of_lt hnk, Nat.signedStirlingFirst_eq_zero_of_lt hnk]
    simp

end QUnsignedStirlingFirstRing

section PolyQUnsignedStirlingFirst
open scoped Polynomial

/-- The universal polynomial unsigned $q$-Stirling number $c_X(n, k) \in R[X]$ over a
semiring `R`. -/
@[expose] noncomputable def polyQUnsignedStirlingFirst (R : Type*) [Semiring R] (n k : ℕ) : R[X] :=
  qUnsignedStirlingFirst (Polynomial.X : R[X]) n k

/-- Explicit unfolding of `PaperLib.QAnalogue.polyQUnsignedStirlingFirst` in terms of
`PaperLib.QAnalogue.qUnsignedStirlingFirst`. -/
lemma polyQUnsignedStirlingFirst_def (R : Type*) [Semiring R] (n k : ℕ) :
    polyQUnsignedStirlingFirst R n k = qUnsignedStirlingFirst (Polynomial.X : R[X]) n k := rfl

/-- Mapping `PaperLib.QAnalogue.polyQUnsignedStirlingFirst` along a ring homomorphism
$f : R \to+* S$ gives `PaperLib.QAnalogue.polyQUnsignedStirlingFirst` over `S`. -/
@[simp, grind =] lemma map_polyQUnsignedStirlingFirst {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n k : ℕ) :
    (polyQUnsignedStirlingFirst R n k).map f = polyQUnsignedStirlingFirst S n k := by
  simpa [polyQUnsignedStirlingFirst_def] using
    map_qUnsignedStirlingFirst (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n k

/-- Evaluating `PaperLib.QAnalogue.polyQUnsignedStirlingFirst` at $q \in R$ recovers $c_q(n, k)$
over any semiring `R`. -/
@[simp, grind =] lemma eval_polyQUnsignedStirlingFirst {R : Type*} [Semiring R] (q : R)
    (n k : ℕ) : (polyQUnsignedStirlingFirst R n k).eval q = qUnsignedStirlingFirst q n k := by
  rw [← map_polyQUnsignedStirlingFirst (Nat.castRingHom R) n k, Polynomial.eval_map]
  change Polynomial.eval₂RingHom' (Nat.castRingHom R) q (fun a ↦ Nat.cast_commute a q)
      (polyQUnsignedStirlingFirst ℕ n k) = qUnsignedStirlingFirst q n k
  rw [polyQUnsignedStirlingFirst_def, map_qUnsignedStirlingFirst]
  simp

/-- Every coefficient of $c_X(n, k) \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_polyQUnsignedStirlingFirst_nonneg (n k d : ℕ) :
    0 ≤ (polyQUnsignedStirlingFirst ℤ n k).coeff d := by
  rw [← map_polyQUnsignedStirlingFirst (Nat.castRingHom ℤ) n k, Polynomial.coeff_map]
  exact Nat.cast_nonneg _

end PolyQUnsignedStirlingFirst

section QRisingPochhammer
open scoped Polynomial

section SemiringPochhammer

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The rising $q$-Pochhammer product $\prod_{m = 0}^{n - 1} ([m]_q + q^m x)$ defined recursively
in any semiring `A`. -/
@[expose] def qRisingPochhammer (q x : A) : ℕ → A
  | 0 => 1
  | n + 1 => qRisingPochhammer q x n * (qInt q n + q ^ n * x)

/-- Base case of `PaperLib.QAnalogue.qRisingPochhammer` at $n = 0$. -/
@[simp, grind =] lemma qRisingPochhammer_zero (q x : A) : qRisingPochhammer q x 0 = 1 := rfl

/-- Step recurrence of `PaperLib.QAnalogue.qRisingPochhammer` from $n$ to $n + 1$ in a semiring
`A`. -/
@[grind =] lemma qRisingPochhammer_succ (q x : A) (n : ℕ) :
    qRisingPochhammer q x (n + 1) = qRisingPochhammer q x n * (qInt q n + q ^ n * x) := rfl

/-- Length-one evaluation of `PaperLib.QAnalogue.qRisingPochhammer` in a semiring `A`. -/
@[simp, grind =] lemma qRisingPochhammer_one (q x : A) : qRisingPochhammer q x 1 = x := by
  rw [qRisingPochhammer_succ, qRisingPochhammer_zero, qInt_zero, pow_zero, one_mul, zero_add,
    one_mul]

/-- Every ring homomorphism between semirings preserves `PaperLib.QAnalogue.qRisingPochhammer`. -/
lemma map_qRisingPochhammer (f : A →+* B) (q x : A) (n : ℕ) :
    f (qRisingPochhammer q x n) = qRisingPochhammer (f q) (f x) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [qRisingPochhammer_succ, ih, map_qInt]

/-- Specialization at $x = 1$ recovers the $q$-factorial: `qRisingPochhammer q 1 n = [n]_q!`. -/
lemma qRisingPochhammer_one_right (q : A) (n : ℕ) :
    qRisingPochhammer q 1 n = qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qRisingPochhammer_succ, ih, mul_one, ← qInt_succ, qFactorial_succ]

/-- Specialization at $q = 1$ recovers the rising Pochhammer evaluation
`(ascPochhammer A n).eval x` in any semiring `A`. -/
lemma qRisingPochhammer_one_left (x : A) (n : ℕ) :
    qRisingPochhammer (1 : A) x n = (ascPochhammer A n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qRisingPochhammer_succ, ih, qInt_one_left, one_pow, one_mul, add_comm (n : A) x,
      ← ascPochhammer_succ_eval]

end SemiringPochhammer

section CommSemiringPochhammer

variable {A : Type*} [CommSemiring A]

/-- Product formula `qRisingPochhammer q x n = ∏ m ∈ Finset.range n, ([m]_q + q^m x)` in a
commutative semiring `A`. -/
lemma qRisingPochhammer_def (q x : A) (n : ℕ) :
    qRisingPochhammer q x n = ∏ m ∈ Finset.range n, (qInt q m + q ^ m * x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [qRisingPochhammer_succ, ih, Finset.prod_range_succ]

/-- Specialization at $x = [l]_q$ gives the shifted $q$-integer product
$\prod_{m = 0}^{n - 1} [l + m]_q$ in a commutative semiring `A`. -/
lemma qRisingPochhammer_qInt (q : A) (l n : ℕ) :
    qRisingPochhammer q (qInt q l) n = ∏ m ∈ Finset.range n, qInt q (l + m) := by
  rw [qRisingPochhammer_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [← qInt_add, add_comm m l]

private lemma sum_range_shift_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ)
    (h0 : f 0 = 0) (hlast : f (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.range (n + 1), f (k + 1) := by
  rw [Finset.sum_range_succ' f n, Finset.sum_range_succ (fun k ↦ f (k + 1)) n, h0, hlast]

/-- Monomial expansion of the rising $q$-Pochhammer polynomial in $A[X]$ over any commutative
semiring `A`:
$\prod_{m = 0}^{n - 1} ([m]_q + q^m X) = \sum_{k = 0}^{n} c_q(n, k) X^k$. -/
theorem prod_qInt_add_pow_mul_X_eq_sum_qUnsignedStirlingFirst (q : A) (n : ℕ) :
    ∏ m ∈ Finset.range n, (Polynomial.C (qInt q m) + Polynomial.C (q ^ m) * Polynomial.X) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (qUnsignedStirlingFirst q n k) * Polynomial.X ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 :
        Polynomial.C (qInt q n * qUnsignedStirlingFirst q n 0) * (Polynomial.X : A[X]) ^ 0 = 0 := by
      cases n <;> simp
    have hlast :
        Polynomial.C (qInt q n * qUnsignedStirlingFirst q n (n + 1)) *
          (Polynomial.X : A[X]) ^ (n + 1) = 0 := by
      simp [qUnsignedStirlingFirst_of_lt q (Nat.lt_succ_self n)]
    have hshift := sum_range_shift_zero
      (fun k ↦ Polynomial.C (qInt q n * qUnsignedStirlingFirst q n k) * (Polynomial.X : A[X]) ^ k)
      n h0 hlast
    rw [Finset.prod_range_succ, ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hfirst :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (qUnsignedStirlingFirst q n k) * Polynomial.X ^ k *
              Polynomial.C (qInt q n) =
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (qInt q n * qUnsignedStirlingFirst q n k) * Polynomial.X ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul]; ring
    have hsecond :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (qUnsignedStirlingFirst q n k) * Polynomial.X ^ k *
              (Polynomial.C (q ^ n) * Polynomial.X) =
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (q ^ n * qUnsignedStirlingFirst q n k) * Polynomial.X ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, pow_succ]; ring
    rw [hfirst, hsecond, hshift, ← Finset.sum_add_distrib,
      Finset.sum_range_succ'
        (fun k ↦ Polynomial.C (qUnsignedStirlingFirst q (n + 1) k) * Polynomial.X ^ k) (n + 1),
      qUnsignedStirlingFirst_succ_zero, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [qUnsignedStirlingFirst_succ_succ, map_add, add_mul]

/-- Monomial expansion of the rising $q$-Pochhammer product in any commutative semiring `A`:
$\prod_{m = 0}^{n - 1} ([m]_q + q^m x) = \sum_{k = 0}^{n} c_q(n, k) x^k$. -/
theorem qRisingPochhammer_eq_sum_qUnsignedStirlingFirst (q x : A) (n : ℕ) :
    qRisingPochhammer q x n =
      ∑ k ∈ Finset.range (n + 1), qUnsignedStirlingFirst q n k * x ^ k := by
  have h := congrArg (Polynomial.eval x)
    (prod_qInt_add_pow_mul_X_eq_sum_qUnsignedStirlingFirst q n)
  rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at h
  rw [qRisingPochhammer_def]
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] using h

/-- Monomial expansion of the shifted $q$-integer product in any commutative semiring `A`:
$\prod_{m = 0}^{n - 1} [l + m]_q = \sum_{k = 0}^{n} c_q(n, k) [l]_q^k$. -/
theorem prod_qInt_add_eq_sum_qUnsignedStirlingFirst (q : A) (l n : ℕ) :
    ∏ m ∈ Finset.range n, qInt q (l + m) =
      ∑ k ∈ Finset.range (n + 1), qUnsignedStirlingFirst q n k * qInt q l ^ k := by
  rw [← qRisingPochhammer_qInt, qRisingPochhammer_eq_sum_qUnsignedStirlingFirst]

end CommSemiringPochhammer

end QRisingPochhammer

section ConcreteWitnesses

/-- Concrete witness $c_q(3, 2) = q + 2 q^2$ in any semiring `A`. -/
lemma qUnsignedStirlingFirst_three_two {A : Type*} [Semiring A] (q : A) :
    qUnsignedStirlingFirst q 3 2 = q + 2 * q ^ 2 := by
  rw [qUnsignedStirlingFirst_succ_succ, qUnsignedStirlingFirst_self,
    qUnsignedStirlingFirst_succ_one, qInt_succ, qInt_one_right, qFactorial_succ,
    qFactorial_zero, one_mul, qInt_one_right, mul_one, Nat.choose_self, pow_one, add_mul,
    one_mul, ← pow_two, add_assoc, ← two_mul]

-- Non-vacuity check on `ℤ` showing `c_2(3, 2) = 10 ≠ 3 = Nat.stirlingFirst 3 2`.
example : qUnsignedStirlingFirst (2 : ℤ) 3 2 ≠ (Nat.stirlingFirst 3 2 : ℤ) := by
  rw [qUnsignedStirlingFirst_three_two, ← qUnsignedStirlingFirst_one_left (A := ℤ),
    qUnsignedStirlingFirst_three_two]
  norm_num

end ConcreteWitnesses

end PaperLib.QAnalogue
