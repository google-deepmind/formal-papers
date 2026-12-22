module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Twin-Basic $(p, q)$-Numbers, Factorials, and Gaussian $(p, q)$-Binomial Coefficients

Post-quantum $(p, q)$-calculus replaces Jackson's single dilation parameter $q$ by a symmetric pair
of bases $(p, q)$, recovering standard $q$-analogues at $p = 1$ and classical combinatorics at
$(p, q) = (1, 1)$. All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `QCalculus.pqInt`, `QCalculus.pqFactorial`, `QCalculus.pqBinom`: characteristic-free twin-basic
  $(p, q)$-integers $[n]_{p,q}$, $(p, q)$-factorials $[n]_{p,q}!$, and Pascal-defined Gaussian
  $(p, q)$-binomial coefficients $\binom{n}{k}_{p,q}$, with exchange symmetry, dual Pascal
  recurrence, reflection symmetry, factorial clearing, Gauss--Cauchy product
  (`QCalculus.prod_pow_mul_sub_eq_sum_pqBinom`), alternating Gaussian sum
  (`QCalculus.sum_alternating_pqBinom`), normed-field nonvanishing, and single-base $q / p$
  ratio-scaling identities.
- `QCalculus.pqNumber`: real-exponent $(p, q)$-numbers $[x]_{p,q} = (p^x - q^x) / (p - q)$,
  natural-number compatibility, additive shift laws (`QCalculus.pqNumber_add`), negation
  (`QCalculus.pqNumber_neg`), and power-rescaling (`QCalculus.pqNumber_mul_pqNumber_rpow`).

## References

* Lahcen Oussi, *$(p, q)$-analogues of the generalized Touchard polynomials and Stirling
  numbers*, arXiv:2106.12935 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Twin-basic $(p, q)$-integers and Gaussian $(p, q)$-binomials over semirings -/

section PQSemiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The characteristic-free twin-basic $(p, q)$-integer
$[n]_{p,q} = \sum_{k = 0}^{n - 1} p^{n - 1 - k} q^k$ in a semiring `R`. -/
def pqInt (p q : R) (n : ℕ) : R := ∑ k ∈ Finset.range n, p ^ (n - 1 - k) * q ^ k

lemma pqInt_def (p q : R) (n : ℕ) :
    pqInt p q n = ∑ k ∈ Finset.range n, p ^ (n - 1 - k) * q ^ k := by rfl

@[simp, grind =] lemma pqInt_zero (p q : R) : pqInt p q 0 = 0 := by simp [pqInt_def]

@[simp, grind =] lemma pqInt_one_right (p q : R) : pqInt p q 1 = 1 := by simp [pqInt_def]

/-- Evaluation $[2]_{p,q} = p + q$ in a semiring `R`. -/
lemma pqInt_two (p q : R) : pqInt p q 2 = p + q := by
  rw [pqInt_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Right-step recurrence $[n + 1]_{p,q} = p [n]_{p,q} + q^n$ in a semiring `R`. -/
@[grind =] theorem pqInt_succ (p q : R) (n : ℕ) :
    pqInt p q (n + 1) = p * pqInt p q n + q ^ n := by
  rw [pqInt_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
    pqInt_def, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < n := Finset.mem_range.mp hk
  rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ', mul_assoc]

/-- Jackson specialization $[n]_{1,q} = [n]_q$ in a semiring `R`. -/
@[simp, grind =] theorem pqInt_one_left (q : R) (n : ℕ) :
    pqInt 1 q n = QAnalogue.qInt q n := by
  simp [pqInt_def, QAnalogue.qInt_def]

/-- Classical specialization $[n]_{1,1} = n$ in a semiring `R`. -/
theorem pqInt_one_one (n : ℕ) : pqInt (1 : R) 1 n = n := by
  rw [pqInt_one_left, QAnalogue.qInt_one_left]

/-- Every ring homomorphism between semirings preserves `QCalculus.pqInt`. -/
lemma map_pqInt (f : R →+* S) (p q : R) (n : ℕ) : f (pqInt p q n) = pqInt (f p) (f q) n := by
  simp [pqInt_def]

/-- The Gaussian $(p, q)$-binomial coefficient $\binom{n}{k}_{p,q}$ defined recursively in a
semiring `R` by $\binom{n}{0}_{p,q} = 1$, $\binom{0}{k + 1}_{p,q} = 0$, and
$\binom{n + 1}{k + 1}_{p,q} = p^{k + 1} \binom{n}{k + 1}_{p,q} + q^{n - k} \binom{n}{k}_{p,q}$. -/
def pqBinom (p q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => p ^ (k + 1) * pqBinom p q n (k + 1) + q ^ (n - k) * pqBinom p q n k

lemma pqBinom_def (p q : R) (n k : ℕ) : pqBinom p q n k =
    match n, k with
    | _, 0 => 1
    | 0, _ + 1 => 0
    | n + 1, k + 1 => p ^ (k + 1) * pqBinom p q n (k + 1) + q ^ (n - k) * pqBinom p q n k := by
  cases n <;> cases k <;> rfl

@[simp, grind =] lemma pqBinom_zero_right (p q : R) (n : ℕ) : pqBinom p q n 0 = 1 := by
  cases n <;> rfl

@[grind =] lemma pqBinom_zero_succ (p q : R) (k : ℕ) : pqBinom p q 0 (k + 1) = 0 := by rfl

/-- Primary $(p, q)$-Pascal recurrence in a semiring `R`. -/
@[grind =] lemma pqBinom_succ_succ (p q : R) (n k : ℕ) : pqBinom p q (n + 1) (k + 1) =
    p ^ (k + 1) * pqBinom p q n (k + 1) + q ^ (n - k) * pqBinom p q n k := by rfl

@[simp, grind =]
lemma pqBinom_eq_zero_of_lt (p q : R) {n k : ℕ} (h : n < k) : pqBinom p q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact pqBinom_zero_succ p q k
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [pqBinom_succ_succ, ih (Nat.lt_succ_of_lt hnk), ih hnk, mul_zero, mul_zero, add_zero]

@[simp, grind =] lemma pqBinom_self (p q : R) (n : ℕ) : pqBinom p q n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqBinom_succ_succ, pqBinom_eq_zero_of_lt p q (Nat.lt_succ_self n), mul_zero, zero_add,
      Nat.sub_self, pow_zero, one_mul, ih]

@[simp, grind =] lemma pqBinom_one_right (p q : R) (n : ℕ) : pqBinom p q n 1 = pqInt p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pqBinom_succ_succ, pow_one, ih, Nat.sub_zero, pqBinom_zero_right, mul_one, pqInt_succ]

/-- Jackson specialization $\binom{n}{k}_{1,q} = \binom{n}{k}_q$ in a semiring `R`. -/
@[simp, grind =]
theorem pqBinom_one_left (q : R) (n k : ℕ) : pqBinom 1 q n k = QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [pqBinom_succ_succ, one_pow, one_mul, ih, ih, QAnalogue.qBinom_succ_succ']

/-- Classical specialization $\binom{n}{k}_{1,1} = \binom{n}{k}$ in a semiring `R`. -/
theorem pqBinom_one_one (n k : ℕ) : pqBinom (1 : R) 1 n k = Nat.choose n k := by
  rw [pqBinom_one_left, QAnalogue.qBinom_one_left]

/-- Every ring homomorphism between semirings preserves `QCalculus.pqBinom`. -/
lemma map_pqBinom (f : R →+* S) (p q : R) (n k : ℕ) :
    f (pqBinom p q n k) = pqBinom (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [pqBinom_succ_succ, ih]

end PQSemiring

/-! ### Symmetry, $(p, q)$-factorials, dual Pascal recurrence, and factorial clearing -/

section PQCommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Left-step recurrence $[n + 1]_{p,q} = p^n + q [n]_{p,q}$ in a commutative semiring `R`. -/
theorem pqInt_succ' (p q : R) (n : ℕ) : pqInt p q (n + 1) = p ^ n + q * pqInt p q n := by
  induction n with
  | zero => simp [pqInt_succ]
  | succ n ih =>
    calc pqInt p q (n + 2) = p * (p ^ n + q * pqInt p q n) + q * q ^ n := by
          rw [pqInt_succ, ih, pow_succ']
      _ = p ^ (n + 1) + q * (p * pqInt p q n + q ^ n) := by rw [pow_succ']; ring
      _ = p ^ (n + 1) + q * pqInt p q (n + 1) := by rw [← pqInt_succ]

/-- Exchange symmetry $[n]_{p,q} = [n]_{q,p}$ in a commutative semiring `R`. -/
theorem pqInt_comm (p q : R) (n : ℕ) : pqInt p q n = pqInt q p n := by
  rw [pqInt_def, pqInt_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < n := Finset.mem_range.mp hk
  rw [show n - 1 - (n - 1 - k) = k by omega, mul_comm]

/-- Integer addition law $[m + n]_{p,q} = p^m [n]_{p,q} + q^n [m]_{p,q}$ in a commutative
semiring `R`. -/
theorem pqInt_add (p q : R) (m n : ℕ) :
    pqInt p q (m + n) = p ^ m * pqInt p q n + q ^ n * pqInt p q m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, pqInt_succ', ih, pqInt_succ', pow_add p m n, pow_succ' q n]; ring

/-- Swapped integer addition law $[m + n]_{p,q} = q^m [n]_{p,q} + p^n [m]_{p,q}$ in a commutative
semiring `R`. -/
theorem pqInt_add' (p q : R) (m n : ℕ) :
    pqInt p q (m + n) = q ^ m * pqInt p q n + p ^ n * pqInt p q m := by
  rw [add_comm m n, pqInt_add, add_comm]

/-- The $(p, q)$-factorial $[n]_{p,q}! = \prod_{k = 0}^{n - 1} [k + 1]_{p,q}$ in a commutative
semiring `R`. -/
def pqFactorial (p q : R) (n : ℕ) : R := ∏ k ∈ Finset.range n, pqInt p q (k + 1)

lemma pqFactorial_def (p q : R) (n : ℕ) :
    pqFactorial p q n = ∏ k ∈ Finset.range n, pqInt p q (k + 1) := by rfl

@[simp, grind =] lemma pqFactorial_zero (p q : R) : pqFactorial p q 0 = 1 := by
  simp [pqFactorial_def]

@[simp, grind =] lemma pqFactorial_one_right (p q : R) : pqFactorial p q 1 = 1 := by
  simp [pqFactorial_def]

/-- Step recurrence $[n + 1]_{p,q}! = [n]_{p,q}! [n + 1]_{p,q}$ in a commutative semiring `R`. -/
@[grind =] lemma pqFactorial_succ (p q : R) (n : ℕ) :
    pqFactorial p q (n + 1) = pqFactorial p q n * pqInt p q (n + 1) :=
  Finset.prod_range_succ (fun k ↦ pqInt p q (k + 1)) n

/-- Exchange symmetry $[n]_{p,q}! = [n]_{q,p}!$ in a commutative semiring `R`. -/
theorem pqFactorial_comm (p q : R) (n : ℕ) : pqFactorial p q n = pqFactorial q p n := by
  simp_rw [pqFactorial_def, pqInt_comm p q]

/-- Jackson specialization $[n]_{1,q}! = [n]_q!$ in a commutative semiring `R`. -/
@[simp, grind =]
theorem pqFactorial_one_left (q : R) (n : ℕ) : pqFactorial 1 q n = QAnalogue.qFactorial q n := by
  induction n with
  | zero => rw [pqFactorial_zero, QAnalogue.qFactorial_zero]
  | succ n ih => rw [pqFactorial_succ, ih, pqInt_one_left, QAnalogue.qFactorial_succ]

/-- Classical specialization $[n]_{1,1}! = n!$ in a commutative semiring `R`. -/
theorem pqFactorial_one_one (n : ℕ) : pqFactorial (1 : R) 1 n = n.factorial := by
  rw [pqFactorial_one_left, QAnalogue.qFactorial_one_left]

/-- Every ring homomorphism between commutative semirings preserves `QCalculus.pqFactorial`. -/
lemma map_pqFactorial (f : R →+* S) (p q : R) (n : ℕ) :
    f (pqFactorial p q n) = pqFactorial (f p) (f q) n := by simp [pqFactorial_def, map_pqInt]

/-- Dual $(p, q)$-Pascal recurrence
$\binom{n + 1}{k + 1}_{p,q} = q^{k + 1} \binom{n}{k + 1}_{p,q} + p^{n - k} \binom{n}{k}_{p,q}$
in a commutative semiring `R`. -/
theorem pqBinom_succ_succ' (p q : R) (n k : ℕ) : pqBinom p q (n + 1) (k + 1) =
    q ^ (k + 1) * pqBinom p q n (k + 1) + p ^ (n - k) * pqBinom p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    rcases le_or_gt (n + 1) k with hge | hlt
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simp
      · rw [pqBinom_eq_zero_of_lt p q (by omega : n + 2 < k + 1),
          pqBinom_eq_zero_of_lt p q (by omega : n + 1 < k + 1),
          pqBinom_eq_zero_of_lt p q hgt, mul_zero, mul_zero, add_zero]
    · cases k with
      | zero =>
        rw [pqBinom_one_right, pow_one, pqBinom_one_right, Nat.sub_zero, pqBinom_zero_right,
          mul_one, add_comm (q * pqInt p q (n + 1)), ← pqInt_succ']
      | succ r =>
        have hsub : n + 1 - (r + 1) = n - r := by omega
        have hexp1 : (r + 2) + (n - (r + 1)) = n + 1 := by omega
        have hexp2 : (n - r) + (r + 1) = n + 1 := by omega
        calc pqBinom p q (n + 2) (r + 2)
            = p ^ (r + 2) * (q ^ (r + 2) * pqBinom p q n (r + 2) +
                p ^ (n - (r + 1)) * pqBinom p q n (r + 1)) +
              q ^ (n - r) * (q ^ (r + 1) * pqBinom p q n (r + 1) +
                p ^ (n - r) * pqBinom p q n r) := by
              rw [pqBinom_succ_succ, hsub, ih (r + 1), ih r]
          _ = q ^ (r + 2) * (p ^ (r + 2) * pqBinom p q n (r + 2)) +
              p ^ ((r + 2) + (n - (r + 1))) * pqBinom p q n (r + 1) +
              q ^ ((n - r) + (r + 1)) * pqBinom p q n (r + 1) +
              p ^ (n - r) * (q ^ (n - r) * pqBinom p q n r) := by rw [pow_add p, pow_add q]; ring
          _ = q ^ (r + 2) * (p ^ (r + 2) * pqBinom p q n (r + 2) +
                q ^ (n - (r + 1)) * pqBinom p q n (r + 1)) +
              p ^ (n - r) * (p ^ (r + 1) * pqBinom p q n (r + 1) +
                q ^ (n - r) * pqBinom p q n r) := by
            rw [hexp1, hexp2, ← hexp1, pow_add q (r + 2), hexp1, ← hexp2, pow_add p (n - r)]
            ring
          _ = q ^ (r + 2) * pqBinom p q (n + 1) (r + 2) +
              p ^ (n + 1 - (r + 1)) * pqBinom p q (n + 1) (r + 1) := by
            rw [← pqBinom_succ_succ p q n (r + 1), ← pqBinom_succ_succ p q n r, hsub]

/-- Exchange symmetry $\binom{n}{k}_{p,q} = \binom{n}{k}_{q,p}$ in a commutative semiring `R`. -/
theorem pqBinom_comm (p q : R) (n k : ℕ) : pqBinom p q n k = pqBinom q p n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [pqBinom_succ_succ', ih (k + 1), ih k, ← pqBinom_succ_succ]

/-- Reflection symmetry $\binom{n}{n - k}_{p,q} = \binom{n}{k}_{p,q}$ for $k \le n$ in a
commutative semiring `R`. -/
theorem pqBinom_sub_self (p q : R) {n k : ℕ} (h : k ≤ n) :
    pqBinom p q n (n - k) = pqBinom p q n k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq; simp
      · have hr1 : r + 1 ≤ n := by omega
        rw [show n + 1 - (r + 1) = (n - (r + 1)) + 1 by omega, pqBinom_succ_succ',
          show n - (r + 1) + 1 = n - r by omega, ih (Nat.le_of_succ_le hr1), ih hr1,
          show n - (n - (r + 1)) = r + 1 by omega, add_comm, ← pqBinom_succ_succ]

/-- Left-associated denominator-cleared $(p, q)$-factorial identity in a commutative semiring `R`:
for $k \le n$, $\binom{n}{k}_{p,q} [k]_{p,q}! [n - k]_{p,q}! = [n]_{p,q}!$. -/
theorem pqBinom_mul_pqFactorial_mul_pqFactorial (p q : R) {n k : ℕ} (h : k ≤ n) :
    pqBinom p q n k * pqFactorial p q k * pqFactorial p q (n - k) = pqFactorial p q n := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases eq_or_lt_of_le h with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq; simp
      · have hr1 : r + 1 ≤ n := by omega
        have hfnk : pqFactorial p q (n + 1 - (r + 1)) =
            pqFactorial p q (n - (r + 1)) * pqInt p q (n - r) := by
          rw [show n + 1 - (r + 1) = (n - (r + 1)) + 1 by omega, pqFactorial_succ,
            show n - (r + 1) + 1 = n - r by omega]
        calc pqBinom p q (n + 1) (r + 1) * pqFactorial p q (r + 1) *
              pqFactorial p q (n + 1 - (r + 1))
            = p ^ (r + 1) * (pqBinom p q n (r + 1) * pqFactorial p q (r + 1) *
                pqFactorial p q (n - (r + 1))) * pqInt p q (n - r) +
              q ^ (n - r) * (pqBinom p q n r * pqFactorial p q r * pqFactorial p q (n - r)) *
                pqInt p q (r + 1) := by
              rw [pqBinom_succ_succ, add_mul, add_mul]; congr 1
              · rw [hfnk]; ring
              · rw [show n + 1 - (r + 1) = n - r by omega, pqFactorial_succ p q r]; ring
          _ = pqFactorial p q n *
              (p ^ (r + 1) * pqInt p q (n - r) + q ^ (n - r) * pqInt p q (r + 1)) := by
              rw [ih hr1, ih (Nat.le_of_succ_le hr1)]; ring
          _ = pqFactorial p q (n + 1) := by
              rw [← pqInt_add p q (r + 1) (n - r), show r + 1 + (n - r) = n + 1 by omega,
                pqFactorial_succ]

end PQCommSemiring

/-! ### Difference telescoping and Gauss--Cauchy product over commutative rings -/

section PQCommRing

variable {R : Type*} [CommRing R]

/-- Telescoping difference identity $(p - q) [n]_{p,q} = p^n - q^n$ in a commutative ring `R`. -/
theorem sub_mul_pqInt (p q : R) (n : ℕ) : (p - q) * pqInt p q n = p ^ n - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (p - q) * pqInt p q (n + 1) = p * ((p - q) * pqInt p q n) + (p - q) * q ^ n := by
          rw [pqInt_succ]; ring
      _ = p ^ (n + 1) - q ^ (n + 1) := by rw [ih, pow_succ', pow_succ']; ring

/-- Commutative Gauss--Cauchy $(p, q)$-binomial product in a commutative ring `R`:
$\prod_{j = 0}^{n - 1} (p^j x - q^j y) =
\sum_{k = 0}^n (-1)^k p^{\binom{n - k}{2}} q^{\binom{k}{2}} \binom{n}{k}_{p,q} x^{n - k} y^k$. -/
theorem prod_pow_mul_sub_eq_sum_pqBinom (p q x y : R) (n : ℕ) :
    ∏ j ∈ Finset.range n, (p ^ j * x - q ^ j * y) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * p ^ Nat.choose (n - k) 2 * q ^ Nat.choose k 2 *
          pqBinom p q n k * x ^ (n - k) * y ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    set A : ℕ → R := fun k ↦ (-1 : R) ^ k * p ^ Nat.choose (n - k) 2 * q ^ Nat.choose k 2 *
      pqBinom p q n k * x ^ (n - k) * y ^ k
    set B : ℕ → R := fun k ↦ (-1 : R) ^ k * p ^ Nat.choose (n + 1 - k) 2 * q ^ Nat.choose k 2 *
      pqBinom p q (n + 1) k * x ^ (n + 1 - k) * y ^ k
    rw [sub_eq_add_neg, mul_add, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_range_succ' (fun k ↦ A k * (p ^ n * x)) n,
      Finset.sum_range_succ (fun k ↦ A k * (-(q ^ n * y))) n,
      Finset.sum_range_succ' B (n + 1), Finset.sum_range_succ (fun k ↦ B (k + 1)) n]
    have hch_n : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
    have hc0 : Nat.choose 0 2 = 0 := rfl
    have h0 : A 0 * (p ^ n * x) = B 0 := by
      simp only [A, B, Nat.sub_zero, hc0, pow_zero, one_mul, mul_one, pqBinom_zero_right, hch_n,
        pow_add, pow_succ x n]; ring
    have hn : A n * (-(q ^ n * y)) = B (n + 1) := by
      simp only [A, B, Nat.sub_self, hc0, pow_zero, mul_one, pqBinom_self, hch_n, pow_add,
        pow_succ (-1 : R) n, pow_succ y n]; ring
    have hmid : ∑ k ∈ Finset.range n, (A (k + 1) * (p ^ n * x) + A k * (-(q ^ n * y))) =
        ∑ k ∈ Finset.range n, B (k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < n := Finset.mem_range.mp hk
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      have hch_p : Nat.choose (n - (k + 1)) 2 + n = Nat.choose (n - k) 2 + (k + 1) := by
        have hs : Nat.choose (n - k) 2 = Nat.choose (n - (k + 1)) 2 + (n - (k + 1)) := by
          rw [hsub2, Nat.choose_succ_succ' (n - (k + 1)) 1, Nat.choose_one_right, add_comm]
        omega
      have hch_q : Nat.choose k 2 + n = Nat.choose (k + 1) 2 + (n - k) := by
        have hs : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
          rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
        omega
      simp only [A, B, hsub1, pqBinom_succ_succ]
      calc (-1 : R) ^ (k + 1) * p ^ Nat.choose (n - (k + 1)) 2 * q ^ Nat.choose (k + 1) 2 *
              pqBinom p q n (k + 1) * x ^ (n - (k + 1)) * y ^ (k + 1) * (p ^ n * x) +
            (-1 : R) ^ k * p ^ Nat.choose (n - k) 2 * q ^ Nat.choose k 2 *
              pqBinom p q n k * x ^ (n - k) * y ^ k * -(q ^ n * y)
          = (-1 : R) ^ (k + 1) * p ^ (Nat.choose (n - (k + 1)) 2 + n) *
              q ^ Nat.choose (k + 1) 2 * pqBinom p q n (k + 1) *
              x ^ ((n - (k + 1)) + 1) * y ^ (k + 1) +
            (-1 : R) ^ (k + 1) * p ^ Nat.choose (n - k) 2 *
              q ^ (Nat.choose k 2 + n) * pqBinom p q n k * x ^ (n - k) * y ^ (k + 1) := by
            rw [pow_add p, pow_add q, pow_succ x, pow_succ (-1 : R) k, pow_succ y k]; ring
        _ = (-1 : R) ^ (k + 1) * p ^ Nat.choose (n - k) 2 * q ^ Nat.choose (k + 1) 2 *
              (p ^ (k + 1) * pqBinom p q n (k + 1) + q ^ (n - k) * pqBinom p q n k) *
              x ^ (n - k) * y ^ (k + 1) := by
            rw [hch_p, hch_q, ← hsub2, pow_add p, pow_add q]; ring
    rw [← h0, ← hn, ← hmid, Finset.sum_add_distrib]; abel

/-- Alternating Gaussian $(p, q)$-binomial sum in a commutative ring `R`:
$\sum_{k = 0}^n (-1)^k p^{\binom{n - k}{2}} q^{\binom{k}{2}} \binom{n}{k}_{p,q} = \delta_{n, 0}$. -/
theorem sum_alternating_pqBinom (p q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * p ^ Nat.choose (n - k) 2 * q ^ Nat.choose k 2 * pqBinom p q n k =
      if n = 0 then 1 else 0 := by
  have hprod := prod_pow_mul_sub_eq_sum_pqBinom p q (1 : R) 1 n
  simp only [mul_one, one_pow] at hprod; rw [← hprod]
  cases n with
  | zero => simp
  | succ m => rw [Finset.prod_range_succ', pow_zero, pow_zero, sub_self, mul_zero]; simp

end PQCommRing

/-! ### Quotient formulas, normed-field nonvanishing, and single-base $q / p$ ratio scaling -/

section PQField

variable {K : Type*} [Field K]

/-- Difference-quotient representation $[n]_{p,q} = (p^n - q^n) / (p - q)$ over a field `K`
whenever $p \neq q$. -/
theorem pqInt_eq_sub_div {p q : K} (hpq : p ≠ q) (n : ℕ) :
    pqInt p q n = (p ^ n - q ^ n) / (p - q) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hpq) (by rw [mul_comm, sub_mul_pqInt])

/-- Quotient formula $\binom{n}{k}_{p,q} = \frac{[n]_{p,q}!}{[k]_{p,q}! [n - k]_{p,q}!}$ over a
field `K` when $k \le n$, $[k]_{p,q}! \neq 0$, and $[n - k]_{p,q}! \neq 0$. -/
theorem pqBinom_eq_pqFactorial_div {p q : K} {n k : ℕ} (hkn : k ≤ n)
    (hk : pqFactorial p q k ≠ 0) (hnk : pqFactorial p q (n - k) ≠ 0) :
    pqBinom p q n k = pqFactorial p q n / (pqFactorial p q k * pqFactorial p q (n - k)) :=
  eq_div_of_mul_eq (mul_ne_zero hk hnk)
    (by rw [← mul_assoc, pqBinom_mul_pqFactorial_mul_pqFactorial p q hkn])

private lemma pqInt_eq_pow_mul_qInt_div {p : K} (hp : p ≠ 0) (q : K) (j : ℕ) :
    pqInt p q j = p ^ (j - 1) * QAnalogue.qInt (q / p) j := by
  rw [pqInt_def, QAnalogue.qInt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < j := Finset.mem_range.mp hk
  have hpj : p ^ (j - 1) = p ^ (j - 1 - k) * p ^ k := by rw [← pow_add]; congr 1; omega
  symm; rw [hpj, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hp)]

/-- Ratio-scaling reduction $[j]_{q / p} = p^{1 - j} [j]_{p,q}$ for $p \neq 0$ and all
$j \in \mathbb{N}$ over a field `K`. -/
theorem qInt_div_eq_zpow_mul_pqInt {p : K} (hp : p ≠ 0) (q : K) (j : ℕ) :
    QAnalogue.qInt (q / p) j = p ^ (1 - (j : ℤ)) * pqInt p q j := by
  cases j with
  | zero => simp
  | succ m =>
    rw [pqInt_eq_pow_mul_qInt_div hp q (m + 1), Nat.add_sub_cancel, ← mul_assoc,
      ← zpow_natCast p m, ← zpow_add₀ hp]
    have hexp : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) + (m : ℤ) = 0 := by push_cast; ring
    rw [hexp, zpow_zero, one_mul]

/-- Ratio-scaling reduction $[n]_{q / p}! = p^{-\binom{n}{2}} [n]_{p,q}!$ for $p \neq 0$ over a
field `K`. -/
theorem qFactorial_div_eq_zpow_mul_pqFactorial {p : K} (hp : p ≠ 0) (q : K) (n : ℕ) :
    QAnalogue.qFactorial (q / p) n = p ^ (-(Nat.choose n 2 : ℤ)) * pqFactorial p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : -((Nat.choose (n + 1) 2 : ℕ) : ℤ) =
        -((Nat.choose n 2 : ℕ) : ℤ) + (1 - ((n + 1 : ℕ) : ℤ)) := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]; push_cast; ring
    rw [QAnalogue.qFactorial_succ, ih, qInt_div_eq_zpow_mul_pqInt hp q (n + 1), pqFactorial_succ,
      hch, zpow_add₀ hp]; ring

private lemma pqBinom_eq_pow_mul_qBinom_div {p : K} (hp : p ≠ 0) (q : K) {n k : ℕ} (hk : k ≤ n) :
    pqBinom p q n k = p ^ (k * (n - k)) * QAnalogue.qBinom (q / p) n k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ r =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq; simp
      · have hr1 : r + 1 ≤ n := by omega
        have hsub : n + 1 - (r + 1) = n - r := by omega
        have hterm1 : q ^ (r + 1) * p ^ ((r + 1) * (n - (r + 1))) =
            p ^ ((r + 1) * (n - r)) * (q / p) ^ (r + 1) := by
          have hexp1 : (r + 1) * (n - r) = (r + 1) * (n - (r + 1)) + (r + 1) := by
            rw [show n - r = (n - (r + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one]
          rw [hexp1, pow_add p, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero (r + 1) hp),
            mul_comm]
        have hterm2 : p ^ (n - r) * p ^ (r * (n - r)) = p ^ ((r + 1) * (n - r)) := by
          rw [← pow_add, show (n - r) + r * (n - r) = (r + 1) * (n - r) by ring]
        calc pqBinom p q (n + 1) (r + 1)
            = (q ^ (r + 1) * p ^ ((r + 1) * (n - (r + 1)))) * QAnalogue.qBinom (q / p) n (r + 1) +
                (p ^ (n - r) * p ^ (r * (n - r))) * QAnalogue.qBinom (q / p) n r := by
              rw [pqBinom_succ_succ', ih hr1, ih (Nat.le_of_succ_le hr1), mul_assoc, mul_assoc]
          _ = p ^ ((r + 1) * (n - r)) *
              ((q / p) ^ (r + 1) * QAnalogue.qBinom (q / p) n (r + 1) +
                QAnalogue.qBinom (q / p) n r) := by rw [hterm1, hterm2]; ring
          _ = p ^ ((r + 1) * (n + 1 - (r + 1))) * QAnalogue.qBinom (q / p) (n + 1) (r + 1) := by
              rw [← QAnalogue.qBinom_succ_succ, hsub]

/-- Ratio-scaling reduction $\binom{n}{k}_{q / p} = p^{-k (n - k)} \binom{n}{k}_{p,q}$ for
$p \neq 0$ and $k \le n$ over a field `K`. -/
theorem qBinom_div_eq_zpow_mul_pqBinom {p : K} (hp : p ≠ 0) (q : K) {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom (q / p) n k = p ^ (-(k * (n - k) : ℤ)) * pqBinom p q n k := by
  rw [pqBinom_eq_pow_mul_qBinom_div hp q hk, ← mul_assoc, ← zpow_natCast p, ← zpow_add₀ hp]
  have hexp : -((k : ℤ) * ((n : ℤ) - (k : ℤ))) + ((k * (n - k) : ℕ) : ℤ) = 0 := by
    rw [Nat.cast_mul, Nat.cast_sub hk]; ring
  rw [hexp, zpow_zero, one_mul]

end PQField

section PQNormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Nonvanishing $[n]_{p,q} \neq 0$ in any normed field whenever $\|p\| \neq \|q\|$ and
$n \neq 0$. -/
theorem pqInt_ne_zero_of_norm_ne {p q : 𝕜} (hnorm : ‖p‖ ≠ ‖q‖) {n : ℕ} (hn : n ≠ 0) :
    pqInt p q n ≠ 0 := by
  have hpq : p ≠ q := fun h ↦ hnorm (h ▸ rfl)
  rw [pqInt_eq_sub_div hpq]
  refine div_ne_zero (sub_ne_zero.mpr fun hpow ↦ ?_) (sub_ne_zero.mpr hpq)
  have hpow_norm : ‖p‖ ^ n = ‖q‖ ^ n := by
    rw [← norm_pow, ← norm_pow, hpow]
  exact hnorm (pow_left_inj₀ (norm_nonneg p) (norm_nonneg q) hn |>.mp hpow_norm)

/-- Nonvanishing $[n]_{p,q}! \neq 0$ in any normed field whenever $\|p\| \neq \|q\|$. -/
theorem pqFactorial_ne_zero_of_norm_ne {p q : 𝕜} (hnorm : ‖p‖ ≠ ‖q‖) (n : ℕ) :
    pqFactorial p q n ≠ 0 := by
  rw [pqFactorial_def, Finset.prod_ne_zero_iff]
  exact fun k _ ↦ pqInt_ne_zero_of_norm_ne hnorm (Nat.succ_ne_zero k)

end PQNormedField

/-! ### Positivity and real-exponent $(p, q)$-numbers over $\mathbb{R}$ -/

section PQReal

/-- Nonnegativity $0 \le [n]_{p,q}$ for $0 \le p$ and $0 \le q$ in $\mathbb{R}$. -/
lemma pqInt_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) : 0 ≤ pqInt p q n := by
  rw [pqInt_def]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hp _) (pow_nonneg hq _)

/-- Strict positivity $0 < [n]_{p,q}$ for $0 < p$, $0 < q$, and $0 < n$ in $\mathbb{R}$. -/
lemma pqInt_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n : ℕ} (hn : 0 < n) : 0 < pqInt p q n := by
  rw [pqInt_def]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (pow_pos hp _) (pow_pos hq _))
    (Finset.nonempty_range_iff.mpr hn.ne')

/-- Nonvanishing $[n]_{p,q} \neq 0$ for $0 < p$, $0 < q$, and $0 < n$ in $\mathbb{R}$. -/
lemma pqInt_ne_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    pqInt p q n ≠ 0 := (pqInt_pos hp hq hn).ne'

/-- Nonnegativity $0 \le [n]_{p,q}!$ for $0 \le p$ and $0 \le q$ in $\mathbb{R}$. -/
lemma pqFactorial_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ pqFactorial p q n := by
  rw [pqFactorial_def]; exact Finset.prod_nonneg fun k _ ↦ pqInt_nonneg hp hq (k + 1)

/-- Strict positivity $0 < [n]_{p,q}!$ for $0 < p$ and $0 < q$ in $\mathbb{R}$. -/
lemma pqFactorial_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) : 0 < pqFactorial p q n := by
  rw [pqFactorial_def]; exact Finset.prod_pos fun k _ ↦ pqInt_pos hp hq (Nat.succ_pos k)

/-- Nonvanishing $[n]_{p,q}! \neq 0$ for $0 < p$ and $0 < q$ in $\mathbb{R}$. -/
lemma pqFactorial_ne_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    pqFactorial p q n ≠ 0 := (pqFactorial_pos hp hq n).ne'

/-- The real-exponent $(p, q)$-number $[x]_{p,q} = (p^x - q^x) / (p - q)$ for
$p, q, x \in \mathbb{R}$. -/
noncomputable def pqNumber (p q x : ℝ) : ℝ := (p ^ x - q ^ x) / (p - q)

lemma pqNumber_def (p q x : ℝ) : pqNumber p q x = (p ^ x - q ^ x) / (p - q) := by rfl

@[simp, grind =] lemma pqNumber_zero (p q : ℝ) : pqNumber p q 0 = 0 := by simp [pqNumber_def]

/-- At exponent $x = 1$, $[1]_{p,q} = 1$ whenever $p \neq q$. -/
lemma pqNumber_one {p q : ℝ} (hpq : p ≠ q) : pqNumber p q 1 = 1 := by
  rw [pqNumber_def, Real.rpow_one, Real.rpow_one, div_self (sub_ne_zero.mpr hpq)]

/-- Natural-number compatibility: $[n]_{p,q}$ via `QCalculus.pqNumber` agrees with
`QCalculus.pqInt` whenever $p \neq q$. -/
theorem pqNumber_natCast {p q : ℝ} (hpq : p ≠ q) (n : ℕ) :
    pqNumber p q (n : ℝ) = pqInt p q n := by
  rw [pqNumber_def, Real.rpow_natCast, Real.rpow_natCast, pqInt_eq_sub_div hpq]

/-- Exchange symmetry $[x]_{p,q} = [x]_{q,p}$ for all $p, q, x \in \mathbb{R}$. -/
theorem pqNumber_comm (p q x : ℝ) : pqNumber p q x = pqNumber q p x := by
  rw [pqNumber_def, pqNumber_def, ← neg_sub (q ^ x) (p ^ x), ← neg_sub q p, neg_div_neg_eq]

/-- Real-exponent addition law $[x + y]_{p,q} = p^x [y]_{p,q} + q^y [x]_{p,q}$ for $0 < p$ and
$0 < q$. -/
theorem pqNumber_add {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x y : ℝ) :
    pqNumber p q (x + y) = p ^ x * pqNumber p q y + q ^ y * pqNumber p q x := by
  simp only [pqNumber_def, Real.rpow_add hp, Real.rpow_add hq, div_eq_mul_inv]; ring

/-- Swapped real-exponent addition law $[x + y]_{p,q} = q^x [y]_{p,q} + p^y [x]_{p,q}$ for $0 < p$
and $0 < q$. -/
theorem pqNumber_add' {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x y : ℝ) :
    pqNumber p q (x + y) = q ^ x * pqNumber p q y + p ^ y * pqNumber p q x := by
  rw [add_comm x y, pqNumber_add hp hq, add_comm]

/-- Real-exponent negation law $[-x]_{p,q} = -(p q)^{-x} [x]_{p,q}$ for $0 < p$ and $0 < q$. -/
theorem pqNumber_neg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    pqNumber p q (-x) = -(p * q) ^ (-x) * pqNumber p q x := by
  have hp1 : p ^ (-x) * p ^ x = 1 := by rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
  have hq1 : q ^ (-x) * q ^ x = 1 := by rw [← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero]
  rw [pqNumber_def, pqNumber_def, Real.mul_rpow hp.le hq.le]; simp only [div_eq_mul_inv]
  linear_combination (q ^ (-x) * hp1 - p ^ (-x) * hq1) * (p - q)⁻¹

private lemma rpow_ne_rpow {p q m : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hm : m ≠ 0) :
    p ^ m ≠ q ^ m := by
  intro heq; apply hpq
  calc p = (p ^ m) ^ m⁻¹ := by rw [← Real.rpow_mul hp.le, mul_inv_cancel₀ hm, Real.rpow_one]
    _ = (q ^ m) ^ m⁻¹ := by rw [heq]
    _ = q := by rw [← Real.rpow_mul hq.le, mul_inv_cancel₀ hm, Real.rpow_one]

/-- Distinct positive bases remain distinct under nonzero real powers. -/
lemma rpow_ne_rpow_of_ne {p q m : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hm : m ≠ 0) :
    p ^ m ≠ q ^ m :=
  rpow_ne_rpow hp hq hpq hm

/-- Nonvanishing $[x]_{p,q} \neq 0$ for $0 < p$, $0 < q$, $p \neq q$, and $x \neq 0$. -/
lemma pqNumber_ne_zero {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (hx : x ≠ 0) :
    pqNumber p q x ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (rpow_ne_rpow hp hq hpq hx)) (sub_ne_zero.mpr hpq)

/-- Power-rescaling composition $[m]_{p,q} [x]_{p^m, q^m} = [m x]_{p,q}$ for $0 < p$, $0 < q$,
$p \neq q$, and $m \neq 0$. -/
theorem pqNumber_mul_pqNumber_rpow {p q m : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hm : m ≠ 0) (x : ℝ) :
    pqNumber p q m * pqNumber (p ^ m) (q ^ m) x = pqNumber p q (m * x) := by
  have hpmqm : p ^ m - q ^ m ≠ 0 := sub_ne_zero.mpr (rpow_ne_rpow hp hq hpq hm)
  rw [pqNumber_def, pqNumber_def, pqNumber_def, ← Real.rpow_mul hp.le, ← Real.rpow_mul hq.le,
    div_mul_div_cancel₀' hpmqm]

end PQReal

end QCalculus
