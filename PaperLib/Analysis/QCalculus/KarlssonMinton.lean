module

public import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Andrews' Terminating $q$-Binomial Vanishing and Gasper's Karlsson--Minton Summation

Foundational development of Andrews' terminating $q$-binomial polynomial vanishing theorem and
Gasper's Karlsson--Minton ${}_{m + 2}\phi_{m + 1}$ summation formula over arbitrary commutative
rings and fields on top of `TauCeti.qPochhammer` and `QAnalogue.qBinom`:

1. **Andrews' terminating $q$-binomial polynomial identity**
   (G. E. Andrews, *The Theory of Partitions*, p. 36): the finite expansion
   $\prod_{j = 0}^{n - 1} (q^j - z) = \sum_{k = 0}^n (-1)^k q^{\binom{n - k}{2}}
   \binom{n}{k}_q z^k$ over any commutative ring, yielding exact vanishing for every polynomial
   $P \in R[X]$ of degree $\deg(P) < n$ and top-degree evaluation
   $P_n \cdot q^{\binom{n}{2}} (q; q)_n$ when $\deg(P) \le n$.
2. **Gasper's Karlsson--Minton summation formula**
   (G. Gasper & M. Rahman, *Basic Hypergeometric Series*, 2nd ed., (1.9.9)): for any field `K`,
   $q \ne 0$, $b \in K^m$, and $n \in \mathbb{N}^m$ with $N = \sum_{i = 1}^m n_i$,
   $(q; q)_N \ne 0$, and $(b_i; q)_N \ne 0$,
   $\sum_{k = 0}^N \frac{(q^{-N}; q)_k \prod_{i = 1}^m (b_i q^{n_i}; q)_k}
   {(q; q)_k \prod_{i = 1}^m (b_i; q)_k} q^k =
   (-1)^N \frac{(q; q)_N \prod_{i = 1}^m b_i^{n_i}}{\prod_{i = 1}^m (b_i; q)_{n_i}}
   q^{\sum_{i = 1}^m \binom{n_i}{2}}$.
3. **Non-vacuity witnesses**: explicit rational evaluations of Andrews' polynomial evaluation
   identity and Gasper's two-block Karlsson--Minton sum.

## Main declarations

* `QCalculus.prod_sub_qPow_eq_sum_qBinom`: polynomial expansion of
  $\prod_{j = 0}^{n - 1} (q^j - z)$ over any commutative ring.
* `QCalculus.sum_neg_one_pow_qBinom_pow_eq_zero`,
  `QCalculus.sum_neg_one_pow_qBinom_top_eq`: monomial $q$-binomial evaluation at $z = q^j$ for
  $j < n$ and $j = n$.
* `QCalculus.sum_neg_one_pow_qBinom_mul_poly_eval`,
  `QCalculus.sum_neg_one_pow_qBinom_mul_poly_eval_eq_zero`: Andrews' polynomial evaluation and
  vanishing theorems.
* `QCalculus.karlssonMinton_sum`: Gasper's Karlsson--Minton summation formula over any field.
* `QCalculus.sum_neg_one_pow_qBinom_mul_poly_eval_witness`,
  `QCalculus.karlssonMinton_two_witness`: concrete non-vacuity witnesses over $\mathbb{Q}$.

## References

* Haihong He, Xiaoxia Wang, *Two curious q-supercongruences and their extensions*,
  arXiv:2304.00960 (2023) (source licensed under CC BY 4.0).
-/

namespace QCalculus

public section

/-! ### Private Combinatorial, Pochhammer, and Polynomial Helpers -/

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma sum_range_id_eq_choose_two (n : ℕ) : ∑ j ∈ Finset.range n, j = n.choose 2 := by
  rw [Finset.sum_range_id, Nat.choose_two_right]

private lemma choose_two_sub_add_mul {N k : ℕ} (hkn : k ≤ N) :
    (N - k).choose 2 + N * k = N.choose 2 + k.choose 2 + k := by
  have h2 (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left]
  have heq : 2 * (r.choose 2 + (k + r) * k) = 2 * ((k + r).choose 2 + k.choose 2 + k) := by
    rw [mul_add, mul_add, mul_add, h2 r, h2 (k + r), h2 k]
    rcases r with _ | r <;> rcases k with _ | k <;> simp <;> ring
  omega

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {m n : ℕ}
    (hmn : m ≤ n) (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [TauCeti.qPochhammer_add] at hn
  exact left_ne_zero_of_mul hn

private lemma coeff_mul_add_of_natDegree_le {R : Type*} [CommRing R]
    {p q : Polynomial R} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 a with hlt | heq | hgt
    · have hxb : b < x.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hxb), mul_zero]
    · exact absurd (Prod.ext heq (by omega)) hne
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt), zero_mul]
  · intro hab
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : (a, b).1 + (a, b).2 = a + b)) hab

private lemma coeff_prod_sum_of_natDegree_le {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hdeg_a : (f a).natDegree ≤ d a := hdeg a (Finset.mem_insert_self a s)
    have hdeg_s : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i :=
      (Polynomial.natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi))
    rw [coeff_mul_add_of_natDegree_le hdeg_a hdeg_s,
      ih fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)]

/-! ### Andrews' Terminating $q$-Binomial Polynomial Vanishing Theorem -/

/-- Expansion of $\prod_{j = 0}^{n - 1} (q^j - z)$ in Gaussian $q$-binomial coefficients over any
commutative ring `R`:
$\prod_{j = 0}^{n - 1} (q^j - z) =
\sum_{k = 0}^n (-1)^k q^{\binom{n - k}{2}} \binom{n}{k}_q z^k$. -/
theorem prod_sub_qPow_eq_sum_qBinom {R : Type*} [CommRing R] (q z : R) (n : ℕ) :
    (∏ j ∈ Finset.range n, (q ^ j - z)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k * z ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1 + 1),
            (-1 : R) ^ k * q ^ ((n + 1 - k).choose 2) *
              QAnalogue.qBinom q (n + 1) k * z ^ k) =
          (∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (k + 1) * q ^ ((n - k).choose 2) *
              (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1)) * z ^ (k + 1)) +
          (∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (k + 1) * q ^ ((n - k).choose 2) *
              QAnalogue.qBinom q n k * z ^ (k + 1)) +
          q ^ ((n + 1).choose 2) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.sub_zero, pow_zero, QAnalogue.qBinom_zero_right, mul_one, one_mul]
      rw [← Finset.sum_add_distrib]
      refine congrArg (· + q ^ ((n + 1).choose 2)) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [Nat.succ_sub_succ, QAnalogue.qBinom_succ_succ]; ring
    have hfirst :
        (∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (k + 1) * q ^ ((n - k).choose 2) *
              (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1)) * z ^ (k + 1)) +
          q ^ ((n + 1).choose 2) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k * z ^ k) * q ^ n := by
      rw [Finset.sum_mul, Finset.sum_range_succ _ n,
        QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        mul_zero, mul_zero, zero_mul, add_zero, Finset.sum_range_succ' _ n]
      simp only [Nat.sub_zero, pow_zero, QAnalogue.qBinom_zero_right, mul_one, one_mul]
      have h0 : q ^ (n.choose 2) * q ^ n = q ^ ((n + 1).choose 2) := by
        rw [choose_two_succ, pow_add]
      rw [← h0]
      refine congrArg (· + q ^ (n.choose 2) * q ^ n) (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hexp : (n - k).choose 2 + (k + 1) = (n - (k + 1)).choose 2 + n := by
        rw [hsub, choose_two_succ]; omega
      calc
        (-1 : R) ^ (k + 1) * q ^ ((n - k).choose 2) *
            (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1)) * z ^ (k + 1)
            = (-1 : R) ^ (k + 1) * (q ^ ((n - k).choose 2) * q ^ (k + 1)) *
                QAnalogue.qBinom q n (k + 1) * z ^ (k + 1) := by ring
        _ = (-1 : R) ^ (k + 1) * (q ^ ((n - (k + 1)).choose 2) * q ^ n) *
              QAnalogue.qBinom q n (k + 1) * z ^ (k + 1) := by
            rw [← pow_add q, hexp, pow_add q]
        _ = _ := by ring
    have hsecond :
        (∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ (k + 1) * q ^ ((n - k).choose 2) *
              QAnalogue.qBinom q n k * z ^ (k + 1)) =
          -((∑ k ∈ Finset.range (n + 1),
              (-1 : R) ^ k * q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k * z ^ k) * z) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [pow_succ (-1 : R) k, pow_succ z k]; ring
    rw [hsplit, add_right_comm, hfirst, hsecond, ← sub_eq_add_neg, ← mul_sub]

/-- Monomial vanishing of Andrews' $q$-binomial weight for $j < n$ in any commutative ring `R`:
$\sum_{k = 0}^n (-1)^k q^{\binom{n - k}{2} + j k} \binom{n}{k}_q = 0$. -/
theorem sum_neg_one_pow_qBinom_pow_eq_zero {R : Type*} [CommRing R] (q : R) {n j : ℕ}
    (hj : j < n) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * q ^ ((n - k).choose 2 + j * k) * QAnalogue.qBinom q n k) = 0 := by
  have h := prod_sub_qPow_eq_sum_qBinom q (q ^ j) n
  have hzero : (∏ i ∈ Finset.range n, (q ^ i - q ^ j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hj) (sub_self _)
  rw [hzero, eq_comm] at h
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
  rw [pow_add, ← pow_mul]
  ring

/-- Top-degree monomial evaluation of Andrews' $q$-binomial weight in any commutative ring `R`:
$\sum_{k = 0}^n (-1)^k q^{\binom{n - k}{2} + n k} \binom{n}{k}_q =
q^{\binom{n}{2}} (q; q)_n$. -/
theorem sum_neg_one_pow_qBinom_top_eq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * q ^ ((n - k).choose 2 + n * k) * QAnalogue.qBinom q n k) =
      q ^ (n.choose 2) * TauCeti.qPochhammer q q n := by
  have h := (prod_sub_qPow_eq_sum_qBinom q (q ^ n) n).symm
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * q ^ ((n - k).choose 2 + n * k) * QAnalogue.qBinom q n k) =
        ∏ j ∈ Finset.range n, (q ^ j - q ^ n) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
    rw [pow_add, ← pow_mul]
    ring
  rw [hsum]
  have hfac :
      (∏ j ∈ Finset.range n, (q ^ j - q ^ n)) =
        (∏ j ∈ Finset.range n, q ^ j) * ∏ j ∈ Finset.range n, (1 - q ^ (n - j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hj_lt.le]
  have hqpow : (∏ j ∈ Finset.range n, q ^ j) = q ^ (n.choose 2) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two]
  have hpoch : (∏ j ∈ Finset.range n, (1 - q ^ (n - j))) = TauCeti.qPochhammer q q n := by
    rw [TauCeti.qPochhammer_def, ← Finset.prod_range_reflect _ n]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [← pow_succ', show n - (n - 1 - j) = j + 1 by omega]
  rw [hfac, hqpow, hpoch]

/-- Andrews' polynomial evaluation formula over any commutative ring `R`: for any polynomial
`P` with `P.natDegree ≤ n`,
$\sum_{k = 0}^n (-1)^k q^{\binom{n - k}{2}} \binom{n}{k}_q P(q^k) =
P_n \cdot q^{\binom{n}{2}} (q; q)_n$. -/
theorem sum_neg_one_pow_qBinom_mul_poly_eval {R : Type*} [CommRing R] (q : R) (n : ℕ)
    (P : Polynomial R) (hdeg : P.natDegree ≤ n) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k * P.eval (q ^ k)) =
      P.coeff n * q ^ (n.choose 2) * TauCeti.qPochhammer q q n := by
  have heval (k : ℕ) :
      P.eval (q ^ k) = ∑ j ∈ Finset.range (n + 1), P.coeff j * q ^ (j * k) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm k j]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm :
      (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k *
            (P.coeff j * q ^ (j * k))) =
        ∑ j ∈ Finset.range (n + 1), P.coeff j *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * q ^ ((n - k).choose 2 + j * k) * QAnalogue.qBinom q n k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]; ring
  rw [hterm, Finset.sum_range_succ _ n]
  have hvan :
      (∑ j ∈ Finset.range n, P.coeff j *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * q ^ ((n - k).choose 2 + j * k) * QAnalogue.qBinom q n k) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [sum_neg_one_pow_qBinom_pow_eq_zero q (Finset.mem_range.mp hj), mul_zero]
  rw [hvan, zero_add, sum_neg_one_pow_qBinom_top_eq, mul_assoc]

/-- Andrews' terminating $q$-binomial vanishing theorem over any commutative ring `R`: for any
polynomial `P` with `P.natDegree < n`,
$\sum_{k = 0}^n (-1)^k q^{\binom{n - k}{2}} \binom{n}{k}_q P(q^k) = 0$. -/
theorem sum_neg_one_pow_qBinom_mul_poly_eval_eq_zero {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (P : Polynomial R) (hdeg : P.natDegree < n) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : R) ^ k * q ^ ((n - k).choose 2) * QAnalogue.qBinom q n k * P.eval (q ^ k)) = 0 := by
  rw [sum_neg_one_pow_qBinom_mul_poly_eval q n P hdeg.le,
    Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul, zero_mul]

/-! ### Gasper's Karlsson--Minton Summation Formula -/

/-- Gasper's Karlsson--Minton terminating basic hypergeometric summation formula over any
field `K` (Gasper--Rahman (1.9.9)): for $q \ne 0$, $N = \sum_{i = 1}^m n_i$, $(q; q)_N \ne 0$, and
$(b_i; q)_N \ne 0$ for all $i \in \mathrm{Fin}\ m$,
$\sum_{k = 0}^N \frac{(q^{-N}; q)_k \prod_{i = 1}^m (b_i q^{n_i}; q)_k}
{(q; q)_k \prod_{i = 1}^m (b_i; q)_k} q^k =
(-1)^N \frac{(q; q)_N \prod_{i = 1}^m b_i^{n_i}}{\prod_{i = 1}^m (b_i; q)_{n_i}}
q^{\sum_{i = 1}^m \binom{n_i}{2}}$. -/
theorem karlssonMinton_sum {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {m N : ℕ}
    (b : Fin m → K) (n : Fin m → ℕ) (hsum : ∑ i : Fin m, n i = N)
    (hqN : TauCeti.qPochhammer q q N ≠ 0) (hbN : ∀ i : Fin m, TauCeti.qPochhammer (b i) q N ≠ 0) :
    (∑ k ∈ Finset.range (N + 1),
      TauCeti.qPochhammer ((q ^ N)⁻¹) q k *
        (∏ i : Fin m, TauCeti.qPochhammer (b i * q ^ n i) q k) /
        (TauCeti.qPochhammer q q k * ∏ i : Fin m, TauCeti.qPochhammer (b i) q k) * q ^ k) =
      (-1 : K) ^ N * (TauCeti.qPochhammer q q N * ∏ i : Fin m, b i ^ n i) /
        (∏ i : Fin m, TauCeti.qPochhammer (b i) q (n i)) * q ^ (∑ i : Fin m, (n i).choose 2) := by
  let lin : Fin m → ℕ → Polynomial K := fun i r ↦ 1 - Polynomial.C (b i * q ^ r) * Polynomial.X
  let block : Fin m → Polynomial K := fun i ↦ ∏ r ∈ Finset.range (n i), lin i r
  let P : Polynomial K := ∏ i : Fin m, block i
  have hdeg_lin (i : Fin m) (r : ℕ) : (lin i r).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add]
  have hdeg_block (i : Fin m) : (block i).natDegree ≤ n i := by
    calc (block i).natDegree
        ≤ ∑ r ∈ Finset.range (n i), (lin i r).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _r ∈ Finset.range (n i), 1 := Finset.sum_le_sum fun r _ ↦ hdeg_lin i r
      _ = n i := by simp
  have hdegP : P.natDegree ≤ N :=
    (Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hdeg_block i).trans hsum.le)
  have hevalP (k : ℕ) :
      P.eval (q ^ k) = ∏ i : Fin m, TauCeti.qPochhammer (b i * q ^ k) q (n i) := by
    simp only [P, block, lin, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, TauCeti.qPochhammer_def]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun r _ ↦ by
      rw [mul_right_comm]
  have hcoeff_block (i : Fin m) :
      (block i).coeff (n i) = (-1 : K) ^ n i * b i ^ n i * q ^ ((n i).choose 2) := by
    have hsum1 : ∑ _r ∈ Finset.range (n i), 1 = n i := by simp
    have hcb := coeff_prod_sum_of_natDegree_le (Finset.range (n i)) (lin i) (fun _ ↦ 1)
      (fun r _ ↦ hdeg_lin i r)
    rw [hsum1] at hcb
    have hlin1 (r : ℕ) : (lin i r).coeff 1 = -(b i * q ^ r) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_C_zero]
    calc (block i).coeff (n i)
        = ∏ r ∈ Finset.range (n i), (lin i r).coeff 1 := hcb
      _ = ∏ r ∈ Finset.range (n i), ((-1 : K) * b i * q ^ r) :=
          Finset.prod_congr rfl fun r _ ↦ by rw [hlin1]; ring
      _ = (∏ _r ∈ Finset.range (n i), (-1 : K)) * (∏ _r ∈ Finset.range (n i), b i) *
            (∏ r ∈ Finset.range (n i), q ^ r) := by
          simp only [Finset.prod_mul_distrib]
      _ = (-1 : K) ^ n i * b i ^ n i * q ^ ((n i).choose 2) := by
          rw [Finset.prod_const, Finset.card_range, Finset.prod_const, Finset.card_range,
            Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two]
  have hcoeffP :
      P.coeff N =
        (-1 : K) ^ N * (∏ i : Fin m, b i ^ n i) * q ^ (∑ i : Fin m, (n i).choose 2) := by
    have hc := coeff_prod_sum_of_natDegree_le Finset.univ block n (fun i _ ↦ hdeg_block i)
    rw [hsum] at hc
    calc P.coeff N
        = ∏ i : Fin m, (block i).coeff (n i) := hc
      _ = (∏ i : Fin m, (-1 : K) ^ n i) * (∏ i : Fin m, b i ^ n i) *
            (∏ i : Fin m, q ^ ((n i).choose 2)) := by
          simp only [hcoeff_block, Finset.prod_mul_distrib]
      _ = (-1 : K) ^ N * (∏ i : Fin m, b i ^ n i) * q ^ (∑ i : Fin m, (n i).choose 2) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum]
  have hni_le (i : Fin m) : n i ≤ N :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
  have hb_ni (i : Fin m) : TauCeti.qPochhammer (b i) q (n i) ≠ 0 :=
    qPochhammer_ne_zero_of_le (hni_le i) (hbN i)
  let D : K := ∏ i : Fin m, TauCeti.qPochhammer (b i) q (n i)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb_ni i
  have hqN_pow : q ^ (N.choose 2) ≠ 0 := pow_ne_zero (N.choose 2) hq
  have hrew :
      (∑ k ∈ Finset.range (N + 1),
          TauCeti.qPochhammer ((q ^ N)⁻¹) q k *
            (∏ i : Fin m, TauCeti.qPochhammer (b i * q ^ n i) q k) /
            (TauCeti.qPochhammer q q k * ∏ i : Fin m, TauCeti.qPochhammer (b i) q k) * q ^ k) =
        (∑ k ∈ Finset.range (N + 1),
          (-1 : K) ^ k * q ^ ((N - k).choose 2) * QAnalogue.qBinom q N k * P.eval (q ^ k)) /
          (q ^ (N.choose 2) * D) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hkN hqN
    have hqNk : TauCeti.qPochhammer q q (N - k) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le N k) hqN
    have hqNk_pow : q ^ (N * k) ≠ 0 := pow_ne_zero (N * k) hq
    have hb_prod :
        (∏ i : Fin m, TauCeti.qPochhammer (b i * q ^ n i) q k) /
            (∏ i : Fin m, TauCeti.qPochhammer (b i) q k) =
          P.eval (q ^ k) / D := by
      rw [← Finset.prod_div_distrib, hevalP k, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hbik : TauCeti.qPochhammer (b i) q k ≠ 0 := qPochhammer_ne_zero_of_le hkN (hbN i)
      rw [div_eq_div_iff hbik (hb_ni i), mul_comm (TauCeti.qPochhammer (b i * q ^ n i) q k),
        mul_comm (TauCeti.qPochhammer (b i * q ^ k) q (n i)),
        ← TauCeti.qPochhammer_add, ← TauCeti.qPochhammer_add, add_comm (n i) k]
    have hq_pow :
        q ^ (k.choose 2) * (q ^ (N * k))⁻¹ * q ^ k =
          q ^ ((N - k).choose 2) / q ^ (N.choose 2) := by
      rw [eq_div_iff hqN_pow]
      have hexp :
          q ^ (k.choose 2) * q ^ k * q ^ (N.choose 2) = q ^ ((N - k).choose 2) * q ^ (N * k) := by
        rw [← pow_add, ← pow_add, ← pow_add, add_comm (k.choose 2 + k), ← add_assoc,
          ← choose_two_sub_add_mul hkN]
      calc
        q ^ (k.choose 2) * (q ^ (N * k))⁻¹ * q ^ k * q ^ (N.choose 2)
            = (q ^ (k.choose 2) * q ^ k * q ^ (N.choose 2)) * (q ^ (N * k))⁻¹ := by ring
        _ = q ^ ((N - k).choose 2) * (q ^ (N * k) * (q ^ (N * k))⁻¹) := by
            rw [hexp]; ring
        _ = q ^ ((N - k).choose 2) := by rw [mul_inv_cancel₀ hqNk_pow, mul_one]
    have hq_fac :
        TauCeti.qPochhammer ((q ^ N)⁻¹) q k / TauCeti.qPochhammer q q k * q ^ k =
          (-1 : K) ^ k * q ^ ((N - k).choose 2) * QAnalogue.qBinom q N k / q ^ (N.choose 2) := by
      rw [qPochhammer_inv_pow_eq hq hkN hqNk, qBinom_eq_qPochhammer_div hkN hqk hqNk]
      calc
        (-1 : K) ^ k * q ^ (k.choose 2) * (q ^ (N * k))⁻¹ *
            (TauCeti.qPochhammer q q N / TauCeti.qPochhammer q q (N - k)) /
            TauCeti.qPochhammer q q k * q ^ k
            = (-1 : K) ^ k * (q ^ (k.choose 2) * (q ^ (N * k))⁻¹ * q ^ k) *
                (TauCeti.qPochhammer q q N /
                  (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (N - k))) := by
              field_simp [hqk, hqNk]
        _ = _ := by rw [hq_pow]; ring
    calc
      TauCeti.qPochhammer ((q ^ N)⁻¹) q k *
            (∏ i : Fin m, TauCeti.qPochhammer (b i * q ^ n i) q k) /
            (TauCeti.qPochhammer q q k * ∏ i : Fin m, TauCeti.qPochhammer (b i) q k) * q ^ k
          = (TauCeti.qPochhammer ((q ^ N)⁻¹) q k / TauCeti.qPochhammer q q k * q ^ k) *
              ((∏ i : Fin m, TauCeti.qPochhammer (b i * q ^ n i) q k) /
                (∏ i : Fin m, TauCeti.qPochhammer (b i) q k)) := by
            field_simp [hqk]
      _ = ((-1 : K) ^ k * q ^ ((N - k).choose 2) * QAnalogue.qBinom q N k / q ^ (N.choose 2)) *
            (P.eval (q ^ k) / D) := by rw [hq_fac, hb_prod]
      _ = (-1 : K) ^ k * q ^ ((N - k).choose 2) * QAnalogue.qBinom q N k * P.eval (q ^ k) /
            (q ^ (N.choose 2) * D) := by ring
  rw [hrew, sum_neg_one_pow_qBinom_mul_poly_eval q N P hdegP, hcoeffP]
  dsimp only [D]
  field_simp [hqN_pow, hD]

/-! ### Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness for `QCalculus.sum_neg_one_pow_qBinom_mul_poly_eval` and
`QCalculus.sum_neg_one_pow_qBinom_mul_poly_eval_eq_zero` over $\mathbb{Q}$ at $q = 1 / 2$ and
$n = 2$. -/
theorem sum_neg_one_pow_qBinom_mul_poly_eval_witness :
    (∑ k ∈ Finset.range 3,
        (-1 : ℚ) ^ k * (1 / 2 : ℚ) ^ ((2 - k).choose 2) * QAnalogue.qBinom (1 / 2 : ℚ) 2 k *
          (Polynomial.C (2 : ℚ) * Polynomial.X ^ 2 + Polynomial.X + 1).eval ((1 / 2 : ℚ) ^ k)) =
      3 / 8 ∧
      (∑ k ∈ Finset.range 3,
        (-1 : ℚ) ^ k * (1 / 2 : ℚ) ^ ((2 - k).choose 2) * QAnalogue.qBinom (1 / 2 : ℚ) 2 k *
          (Polynomial.X + (1 : Polynomial ℚ)).eval ((1 / 2 : ℚ) ^ k)) = 0 := by
  let P : Polynomial ℚ := Polynomial.C (2 : ℚ) * Polynomial.X ^ 2 + Polynomial.X + 1
  let Q : Polynomial ℚ := Polynomial.X + (1 : Polynomial ℚ)
  have hdegP : P.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
  have hdegQ : Q.natDegree < 2 := by
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by simp) (by simp))
  have hcoeffP : P.coeff 2 = 2 := by
    simp [P, Polynomial.coeff_X, Polynomial.coeff_one]
  have h1 := sum_neg_one_pow_qBinom_mul_poly_eval (1 / 2 : ℚ) 2 P hdegP
  have h2 := sum_neg_one_pow_qBinom_mul_poly_eval_eq_zero (1 / 2 : ℚ) Q hdegQ
  rw [hcoeffP] at h1
  norm_num [TauCeti.qPochhammer_def, Finset.prod_range_succ] at h1
  exact ⟨h1, h2⟩

/-- Concrete non-vacuity witness for `QCalculus.karlssonMinton_sum` over $\mathbb{Q}$ with
$m = 2$, $n = ![1, 2]$, $N = 3$, $q = 1 / 2$, and $b = ![1 / 3, 1 / 5]$, evaluating to
$-7 / 1536 \ne 0$. -/
theorem karlssonMinton_two_witness :
    (∑ k ∈ Finset.range 4,
        TauCeti.qPochhammer (((1 / 2 : ℚ) ^ 3)⁻¹) (1 / 2) k *
          (∏ i : Fin 2, TauCeti.qPochhammer ((![1 / 3, 1 / 5] : Fin 2 → ℚ) i *
            (1 / 2 : ℚ) ^ (![1, 2] : Fin 2 → ℕ) i) (1 / 2) k) /
          (TauCeti.qPochhammer (1 / 2) (1 / 2) k *
            ∏ i : Fin 2, TauCeti.qPochhammer ((![1 / 3, 1 / 5] : Fin 2 → ℚ) i) (1 / 2) k) *
          (1 / 2 : ℚ) ^ k) = -7 / 1536 ∧ (-7 / 1536 : ℚ) ≠ 0 := by
  have hsum : ∑ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i = 3 := by decide
  have hqN : TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2) 3 ≠ 0 := by
    norm_num [TauCeti.qPochhammer_def, Finset.prod_range_succ]
  have hbN :
      ∀ i : Fin 2, TauCeti.qPochhammer ((![1 / 3, 1 / 5] : Fin 2 → ℚ) i) (1 / 2) 3 ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [TauCeti.qPochhammer_def, Finset.prod_range_succ]
  have h := karlssonMinton_sum (q := (1 / 2 : ℚ)) (by norm_num)
    (![1 / 3, 1 / 5] : Fin 2 → ℚ) (![1, 2] : Fin 2 → ℕ) hsum hqN hbN
  refine ⟨h.trans ?_, by norm_num⟩
  norm_num [Fin.prod_univ_two, Fin.sum_univ_two, TauCeti.qPochhammer_def, Finset.prod_range_succ]

end

end QCalculus
