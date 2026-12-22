module

public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.Polynomial.Monic

/-!
# Characteristic-Free $q$-Analogues and Finite $q$-Pochhammer Symbols

Over an arbitrary semiring or commutative ring, standard $q$-analogues must be formulated without
dividing by $1 - q$ or by $q$-factorials, since $1 - q$ and the cyclotomic polynomials specialize
to zero at roots of unity. This module develops the characteristic-free algebra of $q$-integers,
$q$-factorials, Gaussian $q$-binomial coefficients, signed $q$-integers, finite $q$-Pochhammer
symbols, and their universal polynomial specializations in $R[X]$.

## Main declarations

- `QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`: characteristic-free $q$-integers
  $[n]_q$, $q$-factorials $[n]_q!$, and Gaussian $q$-binomial coefficients $\binom{n}{k}_q$ over a
  semiring.
- `QAnalogue.polyQInt`, `QAnalogue.polyQFactorial`, `QAnalogue.polyQBinom`: universal polynomial
  specializations $[n]_X$, $[n]_X!$, and $\binom{n}{k}_X$ in $R[X]$.
- `QAnalogue.signedQInt`: signed $q$-integers $[n]_q$ for $n \in \mathbb{Z}$ and $q \in A^\times$
  over a ring $A$.
- `QAnalogue.qPochhammer`, `QAnalogue.polyQPochhammer`: finite $q$-Pochhammer symbols $(a; q)_n$
  over a commutative ring and the universal Habiro polynomial $(X; X)_n \in R[X]$.
- `QAnalogue.monic_polyQInt`, `QAnalogue.monic_polyQFactorial`,
  `QAnalogue.monic_neg_one_pow_mul_polyQPochhammer`, `QAnalogue.isRegular_polyQPochhammer`,
  `QAnalogue.natDegree_polyQInt`, `QAnalogue.natDegree_polyQFactorial`,
  `QAnalogue.natDegree_polyQPochhammer`: monicity, regularity, and exact degree formulas over
  commutative rings.
- `QAnalogue.mul_pow_of_qCommute`, `QAnalogue.qBinom_add_pow_of_qCommute`,
  `QAnalogue.qBinom_add_pow_of_mul_eq_smul`: the noncommutative quantum-plane $q$-binomial theorem
  over semirings and algebras.
-/

public section

namespace QAnalogue

section QIntSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The characteristic-free $q$-integer $[n]_q = \sum_{i = 0}^{n - 1} q^i$ in a semiring `A`. -/
@[expose] def qInt (q : A) (n : ℕ) : A := ∑ i ∈ Finset.range n, q ^ i

/-- Explicit unfolding of `QAnalogue.qInt` as a finite geometric sum over `Finset.range n`. -/
lemma qInt_def (q : A) (n : ℕ) : qInt q n = ∑ i ∈ Finset.range n, q ^ i := rfl

/-- Base case $[0]_q = 0$ in a semiring `A`. -/
@[simp, grind =] lemma qInt_zero (q : A) : qInt q 0 = 0 := by simp [qInt_def]

/-- Evaluation $[1]_q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qInt_one_right (q : A) : qInt q 1 = 1 := by simp [qInt_def]

/-- Specialization $[n]_1 = n$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qInt_one_left (n : ℕ) : qInt (1 : A) n = (n : A) := by simp [qInt_def]

/-- Right-step recurrence $[n + 1]_q = [n]_q + q^n$ in a semiring `A`. -/
@[grind =] lemma qInt_succ (q : A) (n : ℕ) : qInt q (n + 1) = qInt q n + q ^ n :=
  Finset.sum_range_succ (fun i ↦ q ^ i) n

/-- Left-step recurrence $[n + 1]_q = 1 + q [n]_q$ in a semiring `A`. -/
lemma qInt_succ' (q : A) (n : ℕ) : qInt q (n + 1) = 1 + q * qInt q n := by
  induction n with
  | zero => simp [qInt_succ]
  | succ n ih =>
    calc
      qInt q (n + 2) = qInt q (n + 1) + q ^ (n + 1) := qInt_succ q (n + 1)
      _ = (1 + q * qInt q n) + q * q ^ n := by rw [ih, pow_succ']
      _ = 1 + q * qInt q (n + 1) := by rw [add_assoc, ← mul_add, ← qInt_succ]

/-- Addition law $[m + n]_q = [m]_q + q^m [n]_q$ in a semiring `A`. -/
lemma qInt_add (q : A) (m n : ℕ) : qInt q (m + n) = qInt q m + q ^ m * qInt q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, qInt_succ, ih, qInt_succ, mul_add, ← pow_add, add_assoc]

/-- Every ring homomorphism between semirings preserves `QAnalogue.qInt`. -/
lemma map_qInt (f : A →+* B) (q : A) (n : ℕ) : f (qInt q n) = qInt (f q) n := by simp [qInt_def]

private lemma qInt_mul_pow_comm (q : A) (m r : ℕ) : qInt q m * q ^ r = q ^ r * qInt q m := by
  induction m with
  | zero => simp
  | succ m ih => rw [qInt_succ, add_mul, mul_add, ih, ← pow_add, ← pow_add, add_comm m r]

/-- Multiplicative composition law $[m n]_q = [m]_q [n]_{q^m}$ in a semiring `A`. -/
lemma qInt_mul (q : A) (m n : ℕ) : qInt q (m * n) = qInt q m * qInt (q ^ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, qInt_add, ih, qInt_succ, mul_add, ← pow_mul, qInt_mul_pow_comm]

/-- Divisibility monotonicity: if $m \mid n$ in $\mathbb{N}$, then $[m]_q \mid [n]_q$ in any
semiring `A`. -/
lemma qInt_dvd_of_dvd (q : A) {m n : ℕ} (h : m ∣ n) : qInt q m ∣ qInt q n := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨qInt (q ^ m) r, qInt_mul q m r⟩

/-- Specialization $[n + 1]_0 = 1$ at $q = 0$ in a semiring `A`. -/
@[grind =] lemma qInt_zero_succ (n : ℕ) : qInt (0 : A) (n + 1) = 1 := by
  rw [qInt_def, Finset.sum_range_succ']
  simp

/-- In any semiring `A`, $q$ commutes multiplicatively with $[n]_q$. -/
lemma commute_qInt (q : A) (n : ℕ) : Commute q (qInt q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qInt_succ]
    exact ih.add_right ((Commute.refl q).pow_right n)

/-- For natural numbers $q, n \in \mathbb{N}$ with $n > 0$, $[n]_q > 0$. -/
lemma qInt_pos (q : ℕ) {n : ℕ} (hn : 0 < n) : 0 < qInt q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [qInt_succ']
  exact Nat.add_pos_left Nat.one_pos _

end QIntSemiring

section QIntRing

variable {A : Type*} [Ring A]

/-- Left telescoping identity $(1 - q) [n]_q = 1 - q^n$ in a ring `A`. -/
lemma one_sub_mul_qInt (q : A) (n : ℕ) : (1 - q) * qInt q n = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qInt_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/-- Right telescoping identity $[n]_q (q - 1) = q^n - 1$ in a ring `A`. -/
lemma qInt_mul_sub_one (q : A) (n : ℕ) : qInt q n * (q - 1) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qInt_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

end QIntRing

section QFactorialSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The $q$-factorial $[n]_q! = \prod_{i = 1}^n [i]_q$ defined recursively in a semiring `A`. -/
@[expose] def qFactorial (q : A) : ℕ → A
  | 0 => 1
  | n + 1 => qFactorial q n * qInt q (n + 1)

/-- Base case $[0]_q! = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qFactorial_zero (q : A) : qFactorial q 0 = 1 := rfl

/-- Step recurrence $[n + 1]_q! = [n]_q! [n + 1]_q$ in a semiring `A`. -/
@[grind =] lemma qFactorial_succ (q : A) (n : ℕ) :
    qFactorial q (n + 1) = qFactorial q n * qInt q (n + 1) := rfl

/-- Evaluation $[1]_q! = 1$ in a semiring `A`. -/
@[simp, grind =]
lemma qFactorial_one_right (q : A) : qFactorial q 1 = 1 := by simp [qFactorial_succ]

/-- Specialization $[n]_1! = n!$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qFactorial_one_left (n : ℕ) : qFactorial (1 : A) n = (n.factorial : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ, ih, qInt_one_left, ← Nat.cast_mul, mul_comm, ← Nat.factorial_succ]

/-- Every ring homomorphism between semirings preserves `QAnalogue.qFactorial`. -/
lemma map_qFactorial (f : A →+* B) (q : A) (n : ℕ) : f (qFactorial q n) = qFactorial (f q) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [qFactorial_succ, ih, map_qInt]

/-- For all natural numbers $q, n \in \mathbb{N}$, $[n]_q! > 0$. -/
lemma qFactorial_pos (q n : ℕ) : 0 < qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ]
    exact Nat.mul_pos ih (qInt_pos q (Nat.succ_pos n))

end QFactorialSemiring

section QFactorialCommSemiring

variable {A : Type*} [CommSemiring A]

/-- Product representation $[n]_q! = \prod_{i = 0}^{n - 1} [i + 1]_q$ over `Finset.range n` in a
commutative semiring `A`. -/
lemma qFactorial_def (q : A) (n : ℕ) : qFactorial q n = ∏ i ∈ Finset.range n, qInt q (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ, ih, Finset.prod_range_succ]

/-- Product representation $[n]_q! = \prod_{i \in [1, n]} [i]_q$ over `Finset.Icc 1 n` in a
commutative semiring `A`. -/
lemma qFactorial_eq_prod_Icc (q : A) (n : ℕ) : qFactorial q n = ∏ i ∈ Finset.Icc 1 n, qInt q i := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

end QFactorialCommSemiring

section QBinomSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ defined recursively in a semiring `A`
by $\binom{n}{0}_q = 1$, $\binom{0}{k + 1}_q = 0$, and
$\binom{n + 1}{k + 1}_q = q^{k + 1} \binom{n}{k + 1}_q + \binom{n}{k}_q$. -/
@[expose] def qBinom (q : A) : ℕ → ℕ → A
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k

/-- Explicit structural unfolding of `QAnalogue.qBinom` in a semiring `A`. -/
lemma qBinom_def (q : A) (n k : ℕ) : qBinom q n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k := by
  cases n <;> cases k <;> rfl

/-- Right-zero boundary value $\binom{n}{0}_q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qBinom_zero_right (q : A) (n : ℕ) : qBinom q n 0 = 1 := by cases n <;> rfl

/-- Left-zero boundary value $\binom{0}{k + 1}_q = 0$ in a semiring `A`. -/
@[simp, grind =] lemma qBinom_zero_left_succ (q : A) (k : ℕ) : qBinom q 0 (k + 1) = 0 := rfl

/-- Primary $q$-Pascal recurrence $\binom{n + 1}{k + 1}_q = q^{k + 1} \binom{n}{k + 1}_q +
\binom{n}{k}_q$ in a semiring `A`. -/
@[grind =] lemma qBinom_succ_succ (q : A) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) = q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k := rfl

/-- Vanishing of $\binom{n}{k}_q$ for $n < k$ in a semiring `A`. -/
@[simp, grind =] lemma qBinom_eq_zero_of_lt (q : A) {n k : ℕ} (h : n < k) : qBinom q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact qBinom_zero_left_succ q k
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [qBinom_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero, add_zero]

/-- Diagonal evaluation $\binom{n}{n}_q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qBinom_self (q : A) (n : ℕ) : qBinom q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, zero_add, ih]

/-- Evaluation $\binom{n}{1}_q = [n]_q$ in a semiring `A`. -/
@[simp, grind =] lemma qBinom_one_right (q : A) (n : ℕ) : qBinom q n 1 = qInt q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qBinom_succ_succ, ih, qBinom_zero_right, pow_one, add_comm, qInt_succ']

/-- Specialization $\binom{n}{k}_1 = \binom{n}{k}$ at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qBinom_one_left (n k : ℕ) : qBinom (1 : A) n k = (Nat.choose n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [qBinom_succ_succ, ih, Nat.choose_succ_succ, add_comm]

/-- Every ring homomorphism between semirings preserves Gaussian $q$-binomial coefficients. -/
lemma map_qBinom (f : A →+* B) (q : A) (n k : ℕ) : f (qBinom q n k) = qBinom (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [qBinom_succ_succ, ih]

/-- Dual $q$-Pascal recurrence
$\binom{n + 1}{k + 1}_q = \binom{n}{k + 1}_q + q^{n - k} \binom{n}{k}_q$ in any semiring `A`. -/
theorem qBinom_succ_succ' (q : A) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) = qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    rcases le_or_gt (n + 1) k with hge | hlt
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simp
      · have hgt1 : n + 1 < k + 1 := by omega
        have hgt2 : n + 2 < k + 1 := by omega
        rw [qBinom_eq_zero_of_lt q hgt2, qBinom_eq_zero_of_lt q hgt1,
          qBinom_eq_zero_of_lt q hgt, mul_zero, add_zero]
    · cases k with
      | zero =>
        rw [qBinom_one_right, qBinom_one_right, qBinom_zero_right, Nat.sub_zero, mul_one,
          qInt_succ]
      | succ r =>
        have hr1 : r + 1 ≤ n := by omega
        have hexp1 : (r + 2) + (n - (r + 1)) = n + 1 := by omega
        have hexp2 : (n - r) + (r + 1) = n + 1 := by omega
        have hsub : n + 1 - (r + 1) = n - r := by omega
        calc
          qBinom q (n + 2) (r + 2)
            = q ^ (r + 2) * qBinom q (n + 1) (r + 2) + qBinom q (n + 1) (r + 1) :=
              qBinom_succ_succ q (n + 1) (r + 1)
          _ = q ^ (r + 2) * (qBinom q n (r + 2) + q ^ (n - (r + 1)) * qBinom q n (r + 1)) +
                (qBinom q n (r + 1) + q ^ (n - r) * qBinom q n r) := by
              rw [ih (r + 1), ih r]
          _ = q ^ (r + 2) * qBinom q n (r + 2) +
                (q ^ (n + 1) * qBinom q n (r + 1) +
                  (qBinom q n (r + 1) + q ^ (n - r) * qBinom q n r)) := by
              rw [mul_add, ← mul_assoc, ← pow_add, hexp1, add_assoc]
          _ = (q ^ (r + 2) * qBinom q n (r + 2) + qBinom q n (r + 1)) +
                (q ^ (n + 1) * qBinom q n (r + 1) + q ^ (n - r) * qBinom q n r) := by
              abel
          _ = qBinom q (n + 1) (r + 2) +
                q ^ (n + 1 - (r + 1)) * qBinom q (n + 1) (r + 1) := by
              rw [← qBinom_succ_succ q n (r + 1), hsub, qBinom_succ_succ q n r, mul_add,
                ← mul_assoc, ← pow_add, hexp2]

/-- Symmetry $\binom{n}{n - k}_q = \binom{n}{k}_q$ for $k \le n$ in any semiring `A`. -/
theorem qBinom_sub_self (q : A) {n k : ℕ} (h : k ≤ n) : qBinom q n (n - k) = qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq
        simp
      · have hr1 : r + 1 ≤ n := by omega
        have hr0 : r ≤ n := Nat.le_of_succ_le hr1
        have hsub : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
        have hsub2 : n - (r + 1) + 1 = n - r := by omega
        have hsub3 : n - (n - (r + 1)) = r + 1 := by omega
        rw [hsub, qBinom_succ_succ', hsub2, ih hr0, ih hr1, hsub3, add_comm, ← qBinom_succ_succ]

/-- Dual $q$-Pascal recurrence
$\binom{n + 1}{k + 1}_q = q^{n - k} \binom{n}{k}_q + \binom{n}{k + 1}_q$ in any semiring `A`. -/
theorem qBinom_succ_succ_dual (q : A) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) = q ^ (n - k) * qBinom q n k + qBinom q n (k + 1) := by
  rw [qBinom_succ_succ', add_comm]

/-- Specialization at $q = 0$: $\binom{n}{k}_0 = 1$ if $k \le n$ and $0$ otherwise. -/
theorem qBinom_zero_left (n k : ℕ) : qBinom (0 : A) n k = if k ≤ n then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add, ih k]
      simp

/-- In any semiring `A`, $q$ commutes multiplicatively with $\binom{n}{k}_q$. -/
lemma commute_qBinom (q : A) (n k : ℕ) : Commute q (qBinom q n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      exact (((Commute.refl q).pow_right (k + 1)).mul_right (ih (k + 1))).add_right (ih k)

/-- For natural numbers $q, n, k \in \mathbb{N}$ with $k \le n$, $\binom{n}{k}_q > 0$. -/
lemma qBinom_pos (q : ℕ) {n k : ℕ} (h : k ≤ n) : 0 < qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      exact Nat.add_pos_right _ (ih (Nat.le_of_succ_le_succ h))

end QBinomSemiring

section QBinomCommSemiring

variable {A : Type*} [CommSemiring A]

/-- Denominator-cleared $q$-factorial identity for Gaussian $q$-binomials in a commutative
semiring `A`: for $k \le n$, $\binom{n}{k}_q ([k]_q! [n - k]_q!) = [n]_q!$. -/
theorem qBinom_mul_qFactorial (q : A) {n k : ℕ} (h : k ≤ n) :
    qBinom q n k * (qFactorial q k * qFactorial q (n - k)) = qFactorial q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : k = n := by omega
        simp
      · have hk1 : k + 1 ≤ n := by omega
        have hk0 : k ≤ n := Nat.le_of_succ_le hk1
        have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - (k + 1) + 1 = n - k := by omega
        have hfk : qFactorial q (k + 1) = qFactorial q k * qInt q (k + 1) := qFactorial_succ q k
        have hfnk : qFactorial q (n + 1 - (k + 1)) =
            qFactorial q (n - (k + 1)) * qInt q (n - k) := by
          rw [hsub1, qFactorial_succ, hsub2]
        calc
          qBinom q (n + 1) (k + 1) * (qFactorial q (k + 1) * qFactorial q (n + 1 - (k + 1)))
            = q ^ (k + 1) *
                (qBinom q n (k + 1) * (qFactorial q (k + 1) * qFactorial q (n - (k + 1)))) *
                qInt q (n - k) +
              (qBinom q n k * (qFactorial q k * qFactorial q (n - k))) * qInt q (k + 1) := by
              rw [qBinom_succ_succ, add_mul]
              congr 1
              · rw [hfnk]
                ring
              · rw [show n + 1 - (k + 1) = n - k by omega, hfk]
                ring
          _ = qFactorial q n * (qInt q (k + 1) + q ^ (k + 1) * qInt q (n - k)) := by
              rw [ih hk1, ih hk0]
              ring
          _ = qFactorial q (n + 1) := by
              rw [← qInt_add, show k + 1 + (n - k) = n + 1 by omega, qFactorial_succ]

/-- Left-associated denominator-cleared $q$-factorial identity in a commutative semiring `A`:
for $k \le n$, $\binom{n}{k}_q [k]_q! [n - k]_q! = [n]_q!$. -/
theorem qBinom_mul_qFactorial_mul_qFactorial (q : A) {n k : ℕ} (h : k ≤ n) :
    qBinom q n k * qFactorial q k * qFactorial q (n - k) = qFactorial q n := by
  rw [mul_assoc, qBinom_mul_qFactorial q h]

/-- Absorption identity $\binom{d + 1}{k + 1}_q [k + 1]_q = [d + 1]_q \binom{d}{k}_q$ in a
commutative semiring `A`. -/
lemma qBinom_succ_mul_qInt (q : A) (d k : ℕ) :
    qBinom q (d + 1) (k + 1) * qInt q (k + 1) = qInt q (d + 1) * qBinom q d k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_eq_zero_of_lt q (by omega : 1 < k + 2), zero_mul, qBinom_zero_left_succ,
        mul_zero]
  | succ d ih =>
    cases k with
    | zero => rw [qBinom_one_right, qInt_one_right, mul_one, qBinom_zero_right, mul_one]
    | succ r =>
      calc
        qBinom q (d + 2) (r + 2) * qInt q (r + 2)
          = (q ^ (r + 2) * qBinom q (d + 1) (r + 2) + qBinom q (d + 1) (r + 1)) *
              qInt q (r + 2) := by rw [qBinom_succ_succ]
        _ = q ^ (r + 2) * (qBinom q (d + 1) (r + 2) * qInt q (r + 2)) +
              qBinom q (d + 1) (r + 1) * (1 + q * qInt q (r + 1)) := by
              rw [add_mul, mul_assoc, qInt_succ' q (r + 1)]
        _ = q ^ (r + 2) * (qInt q (d + 1) * qBinom q d (r + 1)) +
              qBinom q (d + 1) (r + 1) +
              q * (qBinom q (d + 1) (r + 1) * qInt q (r + 1)) := by
              rw [ih (r + 1), mul_add, mul_one, ← add_assoc]
              congr 1
              rw [← mul_assoc, mul_comm (qBinom q (d + 1) (r + 1)) q, mul_assoc]
        _ = qBinom q (d + 1) (r + 1) +
              q * qInt q (d + 1) * (q ^ (r + 1) * qBinom q d (r + 1) + qBinom q d r) := by
              rw [ih r, pow_succ' q (r + 1)]
              ring
        _ = (1 + q * qInt q (d + 1)) * qBinom q (d + 1) (r + 1) := by
              rw [← qBinom_succ_succ]
              ring
        _ = qInt q (d + 2) * qBinom q (d + 1) (r + 1) := by rw [← qInt_succ']

/-- Dual absorption identity $\binom{d + 1}{k}_q [d + 1 - k]_q = [d + 1]_q \binom{d}{k}_q$ in a
commutative semiring `A`. -/
lemma qBinom_mul_qInt_sub (q : A) (d k : ℕ) :
    qBinom q (d + 1) k * qInt q (d + 1 - k) = qInt q (d + 1) * qBinom q d k := by
  by_cases hle : k ≤ d
  · have h1 : k ≤ d + 1 := Nat.le_succ_of_le hle
    have hsub : d + 1 - k = (d - k) + 1 := by omega
    rw [← qBinom_sub_self q h1, hsub, qBinom_succ_mul_qInt, qBinom_sub_self q hle]
  · by_cases heq : k = d + 1
    · subst heq
      rw [Nat.sub_self, qInt_zero, mul_zero, qBinom_eq_zero_of_lt q (Nat.lt_succ_self d),
        mul_zero]
    · have hgt1 : d < k := by omega
      have hgt2 : d + 1 < k := by omega
      rw [qBinom_eq_zero_of_lt q hgt2, qBinom_eq_zero_of_lt q hgt1, zero_mul, mul_zero]

end QBinomCommSemiring

section PolyQAnaloguesSemiring
open scoped Polynomial
variable (R : Type*) [Semiring R]

/-- The universal polynomial $q$-integer $[n]_X = \sum_{i = 0}^{n - 1} X^i \in R[X]$ over a
semiring `R`. -/
@[expose] noncomputable def polyQInt (n : ℕ) : R[X] := qInt (Polynomial.X : R[X]) n

/-- Explicit unfolding of `QAnalogue.polyQInt` in terms of `QAnalogue.qInt`. -/
lemma polyQInt_def (n : ℕ) : polyQInt R n = qInt (Polynomial.X : R[X]) n := rfl

/-- Base case $[0]_X = 0$ in $R[X]$. -/
@[simp, grind =] lemma polyQInt_zero : polyQInt R 0 = 0 := qInt_zero _

/-- Evaluation $[1]_X = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQInt_one : polyQInt R 1 = 1 := qInt_one_right _

/-- Right-step recurrence $[n + 1]_X = [n]_X + X^n$ in $R[X]$. -/
@[grind =]
lemma polyQInt_succ (n : ℕ) : polyQInt R (n + 1) = polyQInt R n + Polynomial.X ^ n := qInt_succ _ n

/-- The universal polynomial $q$-factorial $[n]_X! = \prod_{i = 1}^n [i]_X \in R[X]$ over a
semiring `R`. -/
@[expose] noncomputable def polyQFactorial (n : ℕ) : R[X] := qFactorial (Polynomial.X : R[X]) n

/-- Explicit unfolding of `QAnalogue.polyQFactorial` in terms of `QAnalogue.qFactorial`. -/
lemma polyQFactorial_def (n : ℕ) : polyQFactorial R n = qFactorial (Polynomial.X : R[X]) n := rfl

/-- Base case $[0]_X! = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQFactorial_zero : polyQFactorial R 0 = 1 := rfl

/-- Evaluation $[1]_X! = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQFactorial_one : polyQFactorial R 1 = 1 := qFactorial_one_right _

/-- Step recurrence $[n + 1]_X! = [n]_X! [n + 1]_X$ in $R[X]$. -/
@[grind =] lemma polyQFactorial_succ (n : ℕ) :
    polyQFactorial R (n + 1) = polyQFactorial R n * polyQInt R (n + 1) := rfl

/-- The universal Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in R[X]$ over a semiring `R`. -/
@[expose] noncomputable def polyQBinom (n k : ℕ) : R[X] := qBinom (Polynomial.X : R[X]) n k

/-- Explicit unfolding of `QAnalogue.polyQBinom` in terms of `QAnalogue.qBinom`. -/
lemma polyQBinom_def (n k : ℕ) : polyQBinom R n k = qBinom (Polynomial.X : R[X]) n k := rfl

/-- Right-zero boundary value $\binom{n}{0}_X = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQBinom_zero_right (n : ℕ) : polyQBinom R n 0 = 1 := qBinom_zero_right _ n

/-- Left-zero boundary value $\binom{0}{k + 1}_X = 0$ in $R[X]$. -/
@[simp, grind =] lemma polyQBinom_zero_left_succ (k : ℕ) : polyQBinom R 0 (k + 1) = 0 := rfl

/-- Primary $q$-Pascal recurrence for `QAnalogue.polyQBinom` in $R[X]$. -/
@[grind =] lemma polyQBinom_succ_succ (n k : ℕ) : polyQBinom R (n + 1) (k + 1) =
      Polynomial.X ^ (k + 1) * polyQBinom R n (k + 1) + polyQBinom R n k := rfl

/-- Vanishing of `QAnalogue.polyQBinom` when $n < k$ in $R[X]$. -/
@[grind =] lemma polyQBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    polyQBinom R n k = 0 :=
  qBinom_eq_zero_of_lt _ h

/-- Diagonal evaluation $\binom{n}{n}_X = 1$ in $R[X]$. -/
@[grind =] lemma polyQBinom_self (n : ℕ) : polyQBinom R n n = 1 :=
  qBinom_self _ n

/-- First column evaluation $\binom{n}{1}_X = [n]_X$ in $R[X]$. -/
@[grind =] lemma polyQBinom_one_right (n : ℕ) : polyQBinom R n 1 = polyQInt R n :=
  qBinom_one_right _ n

/-- Dual $q$-Pascal recurrence
$\binom{n + 1}{k + 1}_X = \binom{n}{k + 1}_X + X^{n - k} \binom{n}{k}_X$ in $R[X]$. -/
lemma polyQBinom_succ_succ' (n k : ℕ) :
    polyQBinom R (n + 1) (k + 1) =
      polyQBinom R n (k + 1) + Polynomial.X ^ (n - k) * polyQBinom R n k :=
  qBinom_succ_succ' _ n k

/-- Dual $q$-Pascal recurrence
$\binom{n + 1}{k + 1}_X = X^{n - k} \binom{n}{k}_X + \binom{n}{k + 1}_X$ in $R[X]$. -/
lemma polyQBinom_succ_succ_dual (n k : ℕ) :
    polyQBinom R (n + 1) (k + 1) =
      Polynomial.X ^ (n - k) * polyQBinom R n k + polyQBinom R n (k + 1) :=
  qBinom_succ_succ_dual _ n k

/-- Reflection symmetry $\binom{n}{n - k}_X = \binom{n}{k}_X$ for $k \le n$ in $R[X]$. -/
lemma polyQBinom_sub_self {n k : ℕ} (h : k ≤ n) : polyQBinom R n (n - k) = polyQBinom R n k :=
  qBinom_sub_self _ h

end PolyQAnaloguesSemiring

section EvalMapPolyQAnalogues
open scoped Polynomial

/-- Evaluating `QAnalogue.polyQInt` at $q \in R$ recovers `QAnalogue.qInt` over any semiring `R`. -/
@[simp, grind =] lemma eval_polyQInt {R : Type*} [Semiring R] (q : R) (n : ℕ) :
    (polyQInt R n).eval q = qInt q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [polyQInt_succ, Polynomial.eval_add, ih, Polynomial.eval_X_pow, qInt_succ]

/-- Mapping `QAnalogue.polyQInt` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQInt` over `S`. -/
@[simp, grind =] lemma map_polyQInt {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (polyQInt R n).map f = polyQInt S n := by
  simpa [polyQInt_def] using map_qInt (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n

/-- Algebra evaluation of `QAnalogue.polyQInt` at $q \in A$ recovers `QAnalogue.qInt`. -/
@[simp, grind =]
lemma aeval_polyQInt {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (q : A) (n : ℕ) :
    Polynomial.aeval q (polyQInt R n) = qInt q n := by
  simpa [polyQInt_def] using map_qInt (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n

/-- Evaluating `QAnalogue.polyQFactorial` at $q \in R$ recovers `QAnalogue.qFactorial` over a
commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyQFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (polyQFactorial R n).eval q = qFactorial q n := by
  simpa [polyQFactorial_def] using
    map_qFactorial (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n

/-- Mapping `QAnalogue.polyQFactorial` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQFactorial` over `S`. -/
@[simp, grind =]
lemma map_polyQFactorial {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (polyQFactorial R n).map f = polyQFactorial S n := by
  simpa [polyQFactorial_def] using
    map_qFactorial (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n

/-- Algebra evaluation of `QAnalogue.polyQFactorial` at $q \in A$ recovers
`QAnalogue.qFactorial`. -/
@[simp, grind =]
lemma aeval_polyQFactorial {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (q : A) (n : ℕ) :
    Polynomial.aeval q (polyQFactorial R n) = qFactorial q n := by
  simpa [polyQFactorial_def] using
    map_qFactorial (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n

/-- Evaluating `QAnalogue.polyQBinom` at $q \in R$ recovers `QAnalogue.qBinom` over a
commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyQBinom {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    (polyQBinom R n k).eval q = qBinom q n k := by
  simpa [polyQBinom_def] using map_qBinom (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n k

/-- Specialization of `QAnalogue.polyQBinom` at $X = 1$ recovers $\binom{n}{k}$ in a
commutative semiring `R`. -/
lemma polyQBinom_eval_one {R : Type*} [CommSemiring R] (n k : ℕ) :
    (polyQBinom R n k).eval 1 = (Nat.choose n k : R) := by rw [eval_polyQBinom, qBinom_one_left]

/-- Mapping `QAnalogue.polyQBinom` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQBinom` over `S`. -/
@[simp, grind =]
lemma map_polyQBinom {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n k : ℕ) :
    (polyQBinom R n k).map f = polyQBinom S n k := by
  simpa [polyQBinom_def] using map_qBinom (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n k

/-- Algebra evaluation of `QAnalogue.polyQBinom` at $q \in A$ recovers `QAnalogue.qBinom`. -/
@[simp, grind =] lemma aeval_polyQBinom {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (q : A) (n k : ℕ) :
    Polynomial.aeval q (polyQBinom R n k) = qBinom q n k := by
  simpa [polyQBinom_def] using map_qBinom (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n k

/-- Every coefficient of $\binom{n}{k}_X \in R[X]$ is the natural-number cast of the corresponding
coefficient of `polyQBinom ℕ n k`. -/
lemma coeff_polyQBinom_eq_natCast (R : Type*) [Semiring R] (n k d : ℕ) :
    (polyQBinom R n k).coeff d = ((polyQBinom ℕ n k).coeff d : R) := by
  rw [← map_polyQBinom (Nat.castRingHom R) n k, Polynomial.coeff_map, eq_natCast]

/-- For $k \le n$, the constant term of $\binom{n}{k}_X \in R[X]$ is $1$. -/
@[grind =] lemma polyQBinom_coeff_zero {R : Type*} [Semiring R] {n k : ℕ} (h : k ≤ n) :
    (polyQBinom R n k).coeff 0 = 1 := by
  rw [coeff_polyQBinom_eq_natCast, Polynomial.coeff_zero_eq_eval_zero, eval_polyQBinom,
    qBinom_zero_left]
  simp [h]

end EvalMapPolyQAnalogues

section SignedQIntegers

variable {A B : Type*} [Ring A] [Ring B]

/-- The signed $q$-integer $[n]_q \in A$ for $n \in \mathbb{Z}$ and a unit $q \in A^\times$ in a
ring `A`, extending `QAnalogue.qInt` on $\mathbb{N}$ by
$[-(k + 1)]_q = -(q^{-1})^{k + 1} [k + 1]_q$. -/
@[expose] def signedQInt (q : Aˣ) : ℤ → A
  | Int.ofNat k => qInt (q : A) k
  | Int.negSucc k => -((((q⁻¹ : Aˣ) : A) ^ (k + 1)) * qInt (q : A) (k + 1))

/-- Explicit structural unfolding of `QAnalogue.signedQInt`. -/
lemma signedQInt_def (q : Aˣ) (n : ℤ) : signedQInt q n =
      match n with
      | Int.ofNat k => qInt (q : A) k
      | Int.negSucc k => -((((q⁻¹ : Aˣ) : A) ^ (k + 1)) * qInt (q : A) (k + 1)) := rfl

/-- On natural numbers $k \in \mathbb{N}$, `QAnalogue.signedQInt` agrees with `QAnalogue.qInt`. -/
@[simp, grind =] lemma signedQInt_natCast (q : Aˣ) (k : ℕ) :
    signedQInt q (k : ℤ) = qInt (q : A) k := rfl

/-- Base case $[0]_q = 0$ for `QAnalogue.signedQInt`. -/
@[simp, grind =] lemma signedQInt_zero (q : Aˣ) : signedQInt q 0 = 0 := qInt_zero _

/-- Evaluation $[1]_q = 1$ for `QAnalogue.signedQInt`. -/
@[simp, grind =] lemma signedQInt_one (q : Aˣ) : signedQInt q 1 = 1 := qInt_one_right _

/-- Negative-integer evaluation $[-(k + 1)]_q = -(q^{-1})^{k + 1} [k + 1]_q$. -/
@[simp, grind =] lemma signedQInt_negSucc (q : Aˣ) (k : ℕ) :
    signedQInt q (Int.negSucc k) = -((((q⁻¹ : Aˣ) : A) ^ (k + 1)) * qInt (q : A) (k + 1)) := rfl

/-- Successor recurrence $[n + 1]_q = [n]_q + q^n$ for all $n \in \mathbb{Z}$ in a ring `A`. -/
lemma signedQInt_succ (q : Aˣ) (n : ℤ) :
    signedQInt q (n + 1) = signedQInt q n + ((q ^ n : Aˣ) : A) := by
  cases n with
  | ofNat k =>
    change qInt (q : A) (k + 1) = qInt (q : A) k + ((q ^ (k : ℤ) : Aˣ) : A)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, qInt_succ]
  | negSucc k =>
    cases k with
    | zero =>
      change signedQInt q 0 = signedQInt q (Int.negSucc 0) + ((q ^ (-1 : ℤ) : Aˣ) : A)
      rw [signedQInt_zero, signedQInt_negSucc, pow_one, qInt_one_right, mul_one, zpow_neg_one,
        neg_add_cancel]
    | succ k =>
      change signedQInt q (Int.negSucc k) =
        signedQInt q (Int.negSucc (k + 1)) + ((q ^ (Int.negSucc (k + 1)) : Aˣ) : A)
      have hpow : ((q ^ (Int.negSucc (k + 1)) : Aˣ) : A) = ((q⁻¹ : Aˣ) : A) ^ (k + 2) := by
        have hneg : Int.negSucc (k + 1) = -((k + 2 : ℕ) : ℤ) := rfl
        rw [hneg, zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
      have hcancel : (((q⁻¹ : Aˣ) : A) ^ (k + 2)) * (q : A) = ((q⁻¹ : Aˣ) : A) ^ (k + 1) := by
        rw [pow_succ, mul_assoc, Units.inv_mul, mul_one]
      rw [hpow, signedQInt_negSucc, signedQInt_negSucc, show k + 1 + 1 = k + 2 from rfl,
        qInt_succ' (q : A) (k + 1), mul_add, mul_one, ← mul_assoc, hcancel]
      abel

/-- Predecessor recurrence $[n - 1]_q = [n]_q - q^{n - 1}$ for all $n \in \mathbb{Z}$ in a
ring `A`. -/
lemma signedQInt_sub_one (q : Aˣ) (n : ℤ) :
    signedQInt q (n - 1) = signedQInt q n - ((q ^ (n - 1) : Aˣ) : A) := by
  have h := signedQInt_succ q (n - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- Specialization $[n]_1 = n$ at $q = 1 \in A^\times$ for all $n \in \mathbb{Z}$ in a ring `A`. -/
@[simp, grind =] lemma signedQInt_one_left (n : ℤ) : signedQInt (1 : Aˣ) n = (n : A) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => simp [signedQInt_succ, ih]
  | pred k ih => simp [signedQInt_sub_one, ih]

private lemma signedQInt_mul_zpow_comm (q : Aˣ) (m r : ℤ) :
    signedQInt q m * ((q ^ r : Aˣ) : A) = ((q ^ r : Aˣ) : A) * signedQInt q m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [signedQInt_succ, add_mul, mul_add, ih, ← Units.val_mul, ← Units.val_mul,
      ← zpow_add, ← zpow_add, add_comm (k : ℤ) r]
  | pred k ih =>
    rw [signedQInt_sub_one, sub_mul, mul_sub, ih, ← Units.val_mul, ← Units.val_mul,
      ← zpow_add, ← zpow_add, add_comm (-(k : ℤ) - 1) r]

/-- Left telescoping identity $(1 - q) [n]_q = 1 - q^n$ for $n \in \mathbb{Z}$ in a ring `A`. -/
lemma one_sub_mul_signedQInt (q : Aˣ) (n : ℤ) :
    (1 - (q : A)) * signedQInt q n = 1 - ((q ^ n : Aˣ) : A) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [signedQInt_succ, mul_add, ih, sub_mul, one_mul, ← Units.val_mul, ← zpow_one_add,
      add_comm 1]
    abel
  | pred k ih =>
    rw [signedQInt_sub_one, mul_sub, ih, sub_mul, one_mul, ← Units.val_mul, ← zpow_one_add,
      show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by omega]
    abel

/-- Right telescoping identity $[n]_q (q - 1) = q^n - 1$ for $n \in \mathbb{Z}$ in a ring `A`. -/
lemma signedQInt_mul_sub_one (q : Aˣ) (n : ℤ) :
    signedQInt q n * ((q : A) - 1) = ((q ^ n : Aˣ) : A) - 1 := by
  have hcomm : signedQInt q n * (q : A) = (q : A) * signedQInt q n := by
    simpa using signedQInt_mul_zpow_comm q n 1
  calc
    signedQInt q n * ((q : A) - 1) = -((1 - (q : A)) * signedQInt q n) := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hcomm, neg_sub]
    _ = ((q ^ n : Aˣ) : A) - 1 := by rw [one_sub_mul_signedQInt, neg_sub]

/-- Addition formula $[m + n]_q = [m]_q + q^m [n]_q$ for all $m, n \in \mathbb{Z}$ in a ring `A`. -/
lemma signedQInt_add (q : Aˣ) (m n : ℤ) :
    signedQInt q (m + n) = signedQInt q m + ((q ^ m : Aˣ) : A) * signedQInt q n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, signedQInt_succ, ih, signedQInt_succ, mul_add, ← Units.val_mul, ← zpow_add,
      add_assoc]
  | pred k ih =>
    rw [← add_sub_assoc m, signedQInt_sub_one, ih, signedQInt_sub_one, mul_sub, ← Units.val_mul,
      ← zpow_add, ← add_sub_assoc m, add_sub_assoc]

/-- Negation formula $[-n]_q = -(q^{-n} [n]_q)$ for all $n \in \mathbb{Z}$ in a ring `A`. -/
lemma signedQInt_neg (q : Aˣ) (n : ℤ) :
    signedQInt q (-n) = -(((q ^ (-n) : Aˣ) : A) * signedQInt q n) := by
  have h := signedQInt_add q (-n) n
  rw [neg_add_cancel, signedQInt_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Signed multiplicativity $[m n]_q = [m]_q [n]_{q^m}$ for all $m, n \in \mathbb{Z}$ and any
unit $q \in A^\times$ in a ring `A`. -/
theorem signedQInt_mul (q : Aˣ) (m n : ℤ) :
    signedQInt q (m * n) = signedQInt q m * signedQInt (q ^ m) n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, signedQInt_add, ih, signedQInt_succ, mul_add,
      ← zpow_mul, signedQInt_mul_zpow_comm]
  | pred k ih =>
    have hadd := signedQInt_add q (m * (-(k : ℤ) - 1)) m
    have hmul : m * (-(k : ℤ) - 1) + m = m * (-(k : ℤ)) := by ring
    rw [hmul, ih] at hadd
    rw [signedQInt_sub_one (q ^ m), mul_sub (signedQInt q m), ← zpow_mul,
      signedQInt_mul_zpow_comm]
    exact eq_sub_of_add_eq hadd.symm

/-- Every ring homomorphism preserves signed $q$-integers. -/
lemma map_signedQInt (f : A →+* B) (q : Aˣ) (n : ℤ) :
    f (signedQInt q n) = signedQInt (Units.map f.toMonoidHom q) n := by
  cases n with
  | ofNat k =>
    simpa [signedQInt_natCast] using map_qInt f (q : A) k
  | negSucc k =>
    simp [signedQInt_negSucc, map_qInt]

end SignedQIntegers

section QPochhammer

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The finite $q$-Pochhammer symbol $(a; q)_n = \prod_{k = 0}^{n - 1} (1 - a q^k)$ in a
commutative ring `A`. -/
@[expose] def qPochhammer (a q : A) (n : ℕ) : A := ∏ k ∈ Finset.range n, (1 - a * q ^ k)

/-- Explicit unfolding of `QAnalogue.qPochhammer` as a product over `Finset.range n`. -/
lemma qPochhammer_def (a q : A) (n : ℕ) :
    qPochhammer a q n = ∏ k ∈ Finset.range n, (1 - a * q ^ k) := rfl

/-- Empty product base case $(a; q)_0 = 1$ in a commutative ring `A`. -/
@[simp, grind =]
lemma qPochhammer_zero (a q : A) : qPochhammer a q 0 = 1 := by simp [qPochhammer_def]

/-- Length-one evaluation $(a; q)_1 = 1 - a$ in a commutative ring `A`. -/
@[simp, grind =]
lemma qPochhammer_one (a q : A) : qPochhammer a q 1 = 1 - a := by simp [qPochhammer_def]

/-- Specialization $(0; q)_n = 1$ in a commutative ring `A`. -/
@[grind =]
lemma qPochhammer_zero_left (q : A) (n : ℕ) : qPochhammer 0 q n = 1 := by simp [qPochhammer_def]

/-- Specialization $(a; 1)_n = (1 - a)^n$ in a commutative ring `A`. -/
@[grind =]
lemma qPochhammer_one_right (a : A) (n : ℕ) : qPochhammer a 1 n = (1 - a) ^ n := by
  simp [qPochhammer_def]

/-- Right-step recurrence $(a; q)_{n + 1} = (a; q)_n (1 - a q^n)$ in a commutative ring `A`. -/
@[grind =] lemma qPochhammer_succ_right (a q : A) (n : ℕ) :
    qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) :=
  Finset.prod_range_succ (fun k ↦ 1 - a * q ^ k) n

/-- Left-step recurrence $(a; q)_{n + 1} = (1 - a) (a q; q)_n$ in a commutative ring `A`. -/
lemma qPochhammer_succ_left (a q : A) (n : ℕ) :
    qPochhammer a q (n + 1) = (1 - a) * qPochhammer (a * q) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ_right, ih, qPochhammer_succ_right, mul_assoc, pow_succ', ← mul_assoc a q]

/-- Shift-product identity $(a; q)_{m + n} = (a; q)_m (a q^m; q)_n$ in a commutative ring `A`. -/
lemma qPochhammer_add (a q : A) (m n : ℕ) :
    qPochhammer a q (m + n) = qPochhammer a q m * qPochhammer (a * q ^ m) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, qPochhammer_succ_right, ih, qPochhammer_succ_right, mul_assoc, mul_assoc,
      ← pow_add]

/-- Every ring homomorphism between commutative rings preserves `QAnalogue.qPochhammer`. -/
lemma map_qPochhammer (f : A →+* B) (a q : A) (n : ℕ) :
    f (qPochhammer a q n) = qPochhammer (f a) (f q) n := by simp [qPochhammer_def]

/-- Divisibility monotonicity: if $m \le n$, then $(a; q)_m \mid (a; q)_n$ in a commutative
ring `A`. -/
lemma qPochhammer_dvd_of_le (a q : A) {m n : ℕ} (h : m ≤ n) :
    qPochhammer a q m ∣ qPochhammer a q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨qPochhammer (a * q ^ m) q k, qPochhammer_add a q m k⟩

/-- Product representation $(q; q)_d = \prod_{k = 0}^{d - 1} (1 - q^{k + 1})$ over
`Finset.range d`. -/
lemma qPochhammer_self_eq_prod_range (q : A) (d : ℕ) :
    qPochhammer q q d = ∏ k ∈ Finset.range d, (1 - q ^ (k + 1)) := by
  rw [qPochhammer_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pow_succ']

/-- Product representation $(q; q)_d = \prod_{k \in [1, d]} (1 - q^k)$ over `Finset.Icc 1 d`. -/
lemma qPochhammer_self_eq_prod_Icc (q : A) (d : ℕ) :
    qPochhammer q q d = ∏ k ∈ Finset.Icc 1 d, (1 - q ^ k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [qPochhammer_succ_right, ih, Finset.prod_Icc_succ_top (Nat.succ_pos d), pow_succ']

/-- Factorization $(q; q)_d = (1 - q)^d [d]_q!$ in a commutative ring `A`. -/
theorem qPochhammer_self_eq_one_sub_pow_mul_qFactorial (q : A) (d : ℕ) :
    qPochhammer q q d = (1 - q) ^ d * qFactorial q d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [qPochhammer_succ_right, ih, ← pow_succ', ← one_sub_mul_qInt, qFactorial_succ, pow_succ]
    ring

/-- Signed factorization $(q; q)_d = (-1)^d (q - 1)^d [d]_q!$ in a commutative ring `A`. -/
theorem qPochhammer_self_eq_neg_one_pow_mul_sub_one_pow_mul_qFactorial (q : A) (d : ℕ) :
    qPochhammer q q d = (-1 : A) ^ d * (q - 1) ^ d * qFactorial q d := by
  rw [qPochhammer_self_eq_one_sub_pow_mul_qFactorial, ← mul_pow]
  congr 2
  ring

end QPochhammer

section PolyQPochhammer
open scoped Polynomial

/-- The universal Habiro polynomial $(X; X)_d = \prod_{k = 0}^{d - 1} (1 - X^{k + 1}) \in R[X]$
over a commutative ring `R`. -/
@[expose] noncomputable def polyQPochhammer (R : Type*) [CommRing R] (d : ℕ) : R[X] :=
  qPochhammer (Polynomial.X : R[X]) (Polynomial.X : R[X]) d

/-- Explicit unfolding of `QAnalogue.polyQPochhammer` in terms of `QAnalogue.qPochhammer`. -/
lemma polyQPochhammer_def (R : Type*) [CommRing R] (d : ℕ) :
    polyQPochhammer R d = qPochhammer (Polynomial.X : R[X]) (Polynomial.X : R[X]) d := rfl

/-- Empty polynomial $q$-Pochhammer product $(X; X)_0 = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQPochhammer_zero (R : Type*) [CommRing R] : polyQPochhammer R 0 = 1 :=
  qPochhammer_zero _ _

/-- Length-one polynomial $q$-Pochhammer product $(X; X)_1 = 1 - X$ in $R[X]$. -/
@[simp, grind =] lemma polyQPochhammer_one (R : Type*) [CommRing R] :
    polyQPochhammer R 1 = 1 - Polynomial.X := qPochhammer_one _ _

/-- Evaluating `QAnalogue.polyQPochhammer` at $q \in R$ recovers $(q; q)_d$ in a commutative
ring `R`. -/
@[simp, grind =] lemma eval_polyQPochhammer {R : Type*} [CommRing R] (q : R) (d : ℕ) :
    (polyQPochhammer R d).eval q = qPochhammer q q d := by
  simpa [polyQPochhammer_def] using
    map_qPochhammer (Polynomial.evalRingHom q) (Polynomial.X : R[X]) (Polynomial.X : R[X]) d

/-- Algebra evaluation of `QAnalogue.polyQPochhammer` at $q \in A$ recovers $(q; q)_d$. -/
@[simp, grind =] lemma aeval_polyQPochhammer {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : A) (d : ℕ) :
    Polynomial.aeval q (polyQPochhammer R d) = qPochhammer q q d := by
  simpa [polyQPochhammer_def] using
    map_qPochhammer (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) (Polynomial.X : R[X]) d

/-- Mapping `QAnalogue.polyQPochhammer` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQPochhammer` over `S`. -/
@[simp, grind =]
lemma map_polyQPochhammer {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) :
    (polyQPochhammer R d).map f = polyQPochhammer S d := by
  simpa [polyQPochhammer_def] using
    map_qPochhammer (Polynomial.mapRingHom f) (Polynomial.X : R[X]) (Polynomial.X : R[X]) d

end PolyQPochhammer

section MonicityAndDegrees
open scoped Polynomial

/-- Over a nontrivial commutative ring `R`, the polynomial $q$-integer $[m]_X \in R[X]$ has exact
degree $m - 1$ for every $m \ge 1$. -/
theorem natDegree_polyQInt (R : Type*) [CommRing R] [Nontrivial R] {m : ℕ} (hm : 0 < m) :
    (polyQInt R m).natDegree = m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [polyQInt_succ, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simp [ih (Nat.succ_pos k)]

/-- For $m \ge 1$, the polynomial $q$-integer $[m]_X \in R[X]$ is monic over any commutative
ring `R`. -/
theorem monic_polyQInt (R : Type*) [CommRing R] {m : ℕ} (hm : 0 < m) : (polyQInt R m).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Polynomial.monic_of_subsingleton _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    cases k with
    | zero => simp [Polynomial.monic_one]
    | succ k =>
      rw [polyQInt_succ]
      refine (Polynomial.monic_X_pow (k + 1)).add_of_right ?_
      calc
        (polyQInt R (k + 1)).degree ≤ (polyQInt R (k + 1)).natDegree :=
          Polynomial.degree_le_natDegree
        _ = k := by rw [natDegree_polyQInt R (Nat.succ_pos k), Nat.succ_sub_one]
        _ < (k + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self k
        _ = (Polynomial.X ^ (k + 1) : R[X]).degree := (Polynomial.degree_X_pow (k + 1)).symm

/-- For $m \ge 1$, the polynomial $q$-integer $[m]_X \in R[X]$ is a regular element
(non-zerodivisor) over any commutative ring `R`. -/
theorem isRegular_polyQInt (R : Type*) [CommRing R] {m : ℕ} (hm : 0 < m) :
    IsRegular (polyQInt R m) := (monic_polyQInt R hm).isRegular

/-- Every polynomial $q$-factorial $[n]_X! \in R[X]$ is monic over any commutative ring `R`. -/
theorem monic_polyQFactorial (R : Type*) [CommRing R] (n : ℕ) : (polyQFactorial R n).Monic := by
  induction n with
  | zero => exact Polynomial.monic_one
  | succ n ih =>
    rw [polyQFactorial_succ]
    exact ih.mul (monic_polyQInt R (Nat.succ_pos n))

/-- Every polynomial $q$-factorial $[n]_X! \in R[X]$ is a regular element (non-zerodivisor) over
any commutative ring `R`. -/
theorem isRegular_polyQFactorial (R : Type*) [CommRing R] (n : ℕ) :
    IsRegular (polyQFactorial R n) := (monic_polyQFactorial R n).isRegular

/-- Over a nontrivial commutative ring `R`, the polynomial $q$-factorial $[n]_X! \in R[X]$ has
exact degree $\binom{n}{2}$. -/
@[simp, grind =] theorem natDegree_polyQFactorial (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (polyQFactorial R n).natDegree = n.choose 2 := by
  induction n with
  | zero =>
    have hc0 : Nat.choose 0 2 = 0 := rfl
    simp [hc0]
  | succ n ih =>
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [polyQFactorial_succ,
      (monic_polyQFactorial R n).natDegree_mul (monic_polyQInt R (Nat.succ_pos n)),
      ih, natDegree_polyQInt R (Nat.succ_pos n), Nat.succ_sub_one, hch]

private lemma neg_one_pow_mul_polyQPochhammer_succ (R : Type*) [CommRing R] (n : ℕ) :
    (-1 : R[X]) ^ (n + 1) * polyQPochhammer R (n + 1) =
      ((-1 : R[X]) ^ n * polyQPochhammer R n) * (Polynomial.X ^ (n + 1) - 1) := by
  rw [polyQPochhammer_def, qPochhammer_succ_right, ← polyQPochhammer_def, pow_succ, ← pow_succ']
  ring

/-- Over any commutative ring `R`, $(-1)^n (X; X)_n \in R[X]$ is monic for every
$n \in \mathbb{N}$. -/
theorem monic_neg_one_pow_mul_polyQPochhammer (R : Type*) [CommRing R] (n : ℕ) :
    ((-1 : R[X]) ^ n * polyQPochhammer R n).Monic := by
  induction n with
  | zero => simp [Polynomial.monic_one]
  | succ n ih =>
    rw [neg_one_pow_mul_polyQPochhammer_succ, ← map_one (Polynomial.C : R →+* R[X])]
    exact ih.mul (Polynomial.monic_X_pow_sub_C (1 : R) (Nat.succ_ne_zero n))

/-- Every polynomial $q$-Pochhammer symbol $(X; X)_n \in R[X]$ is a regular element
(non-zerodivisor) over any commutative ring `R`. -/
theorem isRegular_polyQPochhammer (R : Type*) [CommRing R] (n : ℕ) :
    IsRegular (polyQPochhammer R n) := by
  have heq : polyQPochhammer R n =
      (-1 : R[X]) ^ n * ((-1 : R[X]) ^ n * polyQPochhammer R n) := by
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [heq]
  exact ((isUnit_one.neg.pow n).isRegular).mul
    (monic_neg_one_pow_mul_polyQPochhammer R n).isRegular

/-- Over a nontrivial commutative ring `R`, the monic polynomial $(-1)^n (X; X)_n \in R[X]$ has
exact degree $\binom{n + 1}{2}$. -/
theorem natDegree_neg_one_pow_mul_polyQPochhammer (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) :
    ((-1 : R[X]) ^ n * polyQPochhammer R n).natDegree = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmon : (Polynomial.X ^ (n + 1) - 1 : R[X]).Monic := by
      rw [← map_one (Polynomial.C : R →+* R[X])]
      exact Polynomial.monic_X_pow_sub_C (1 : R) (Nat.succ_ne_zero n)
    have hdeg : (Polynomial.X ^ (n + 1) - 1 : R[X]).natDegree = n + 1 := by
      rw [← map_one (Polynomial.C : R →+* R[X]), Polynomial.natDegree_X_pow_sub_C]
    have hch : (n + 2).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [neg_one_pow_mul_polyQPochhammer_succ,
      (monic_neg_one_pow_mul_polyQPochhammer R n).natDegree_mul hmon, ih, hdeg, hch]

/-- Over a nontrivial commutative ring `R`, the universal Habiro polynomial $(X; X)_n \in R[X]$
has exact degree $\binom{n + 1}{2}$. -/
@[simp, grind =] theorem natDegree_polyQPochhammer (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (polyQPochhammer R n).natDegree = (n + 1).choose 2 := by
  have hsign : ∀ (k : ℕ) (p : R[X]), ((-1 : R[X]) ^ k * p).natDegree = p.natDegree := by
    intro k p
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ', mul_assoc, neg_one_mul, Polynomial.natDegree_neg, ihk]
  rw [← hsign n (polyQPochhammer R n), natDegree_neg_one_pow_mul_polyQPochhammer]

end MonicityAndDegrees

section NoncommutativeQBinomial

/-- Commutation of $y$ across a power $x^k$ in a quantum plane satisfying $y x = q (x y)$ with
$q$ commuting with $x$. -/
theorem mul_pow_of_qCommute {A : Type*} [Semiring A] {q x y : A}
    (hcomm : y * x = q * (x * y)) (hqx : Commute q x) (k : ℕ) :
    y * x ^ k = q ^ k * (x ^ k * y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      y * x ^ (k + 1) = (y * x ^ k) * x := by rw [pow_succ, mul_assoc]
      _ = q ^ k * (x ^ k * (y * x)) := by rw [ih, mul_assoc, mul_assoc]
      _ = q ^ k * (x ^ k * (q * (x * y))) := by rw [hcomm]
      _ = q ^ k * ((x ^ k * q) * (x * y)) := by rw [mul_assoc (x ^ k) q]
      _ = q ^ k * ((q * x ^ k) * (x * y)) := by rw [(hqx.pow_right k).eq]
      _ = q ^ (k + 1) * (x ^ (k + 1) * y) := by
        rw [pow_succ, pow_succ]
        simp only [mul_assoc]

private lemma commute_qBinom_of_commute {A : Type*} [Semiring A] {q a : A}
    (hqa : Commute q a) (n k : ℕ) : Commute (qBinom q n k) a := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      exact ((hqa.pow_left (k + 1)).mul_left (ih (k + 1))).add_left (ih k)

/-- Noncommutative quantum-plane $q$-binomial theorem: in any semiring `A`, if $y x = q (x y)$
and $q$ commutes with both $x$ and $y$, then
$(x + y)^n = \sum_{k = 0}^n \binom{n}{k}_q x^k y^{n - k}$. -/
theorem qBinom_add_pow_of_qCommute {A : Type*} [Semiring A] {q x y : A}
    (hcomm : y * x = q * (x * y)) (hqx : Commute q x) (hqy : Commute q y) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1), qBinom q n k * x ^ k * y ^ (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hx_sum :
        ∑ k ∈ Finset.range (n + 1), x * (qBinom q n k * x ^ k * y ^ (n - k)) =
          ∑ k ∈ Finset.range (n + 1), qBinom q n k * x ^ (k + 1) * y ^ (n - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcx : x * qBinom q n k = qBinom q n k * x :=
        (commute_qBinom_of_commute hqx n k).symm.eq
      calc
        x * (qBinom q n k * x ^ k * y ^ (n - k))
          = (x * qBinom q n k) * x ^ k * y ^ (n - k) := by simp only [mul_assoc]
        _ = qBinom q n k * (x * x ^ k) * y ^ (n - k) := by rw [hcx]; simp only [mul_assoc]
        _ = qBinom q n k * x ^ (k + 1) * y ^ (n - k) := by rw [← pow_succ']
    have hy_sum :
        ∑ k ∈ Finset.range (n + 1), y * (qBinom q n k * x ^ k * y ^ (n - k)) =
          ∑ k ∈ Finset.range (n + 1), q ^ k * qBinom q n k * x ^ k * y ^ (n + 1 - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcy : y * qBinom q n k = qBinom q n k * y :=
        (commute_qBinom_of_commute hqy n k).symm.eq
      have hcq : qBinom q n k * q ^ k = q ^ k * qBinom q n k :=
        ((commute_qBinom q n k).pow_left k).symm.eq
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      calc
        y * (qBinom q n k * x ^ k * y ^ (n - k))
          = (y * qBinom q n k) * x ^ k * y ^ (n - k) := by simp only [mul_assoc]
        _ = qBinom q n k * (y * x ^ k) * y ^ (n - k) := by rw [hcy]; simp only [mul_assoc]
        _ = qBinom q n k * (q ^ k * (x ^ k * y)) * y ^ (n - k) := by
            rw [mul_pow_of_qCommute hcomm hqx k]
        _ = (qBinom q n k * q ^ k) * x ^ k * (y * y ^ (n - k)) := by simp only [mul_assoc]
        _ = q ^ k * qBinom q n k * x ^ k * y ^ (n + 1 - k) := by
            rw [hcq, ← pow_succ', hsub]
    rw [hx_sum, hy_sum, Finset.sum_range_succ' (f := fun k ↦ qBinom q (n + 1) k * x ^ k *
      y ^ (n + 1 - k))]
    have hy_split :
        ∑ k ∈ Finset.range (n + 1), q ^ k * qBinom q n k * x ^ k * y ^ (n + 1 - k) =
          (∑ k ∈ Finset.range (n + 1),
            q ^ (k + 1) * qBinom q n (k + 1) * x ^ (k + 1) * y ^ (n - k)) +
            y ^ (n + 1) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp
    rw [hy_split, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [qBinom_succ_succ, Nat.succ_sub_succ_eq_sub, add_mul, add_mul, add_comm]
    · simp

/-- Algebra formulation of the noncommutative $q$-binomial theorem: for an `R`-algebra `A` over a
commutative semiring `R` and $q \in R$, if $y x = q \cdot (x y)$ in `A`, then
$(x + y)^n = \sum_{k = 0}^n \binom{n}{k}_q \cdot (x^k y^{n - k})$. -/
theorem qBinom_add_pow_of_mul_eq_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {q : R} {x y : A} (hcomm : y * x = q • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1), qBinom q n k • (x ^ k * y ^ (n - k)) := by
  have hcomm' : y * x = algebraMap R A q * (x * y) := by
    simpa [Algebra.smul_def] using hcomm
  have h := qBinom_add_pow_of_qCommute hcomm' (Algebra.commutes q x) (Algebra.commutes q y) n
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_qBinom (algebraMap R A), Algebra.smul_def, mul_assoc]

end NoncommutativeQBinomial

end QAnalogue
