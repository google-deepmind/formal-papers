module

public import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Finite $q$-Binomial, $q$-Chu--Vandermonde, Heine Transformation, $q$-Gauss, and Triple Product

Foundational Layer 3 development of terminating and analytic $q$-hypergeometric summation and
transformation theorems on `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QAnalogue.qBinom`,
`QCalculus.phi01`, `QCalculus.phi21`, and `QCalculus.tsum_qBinomial`:

1. Finite and infinite $q$-Pochhammer base-splitting (even--odd, square-argument, cubic).
2. Cauchy's finite $q$-binomial theorem, Gauss's alternating $q$-binomial evaluations, terminating
   $q$-Chu--Vandermonde summation formulas, and their single-parameter partial-fraction corollary.
3. Euler's second $q$-exponential and Heine's first ${}_2\phi_1$ transformation.
4. Parameter-free Heine $q$-Gauss summation, 1-parameter confluent $q$-Gauss, and the
   Euler--Durfee identity.
5. Bilateral Jacobi triple product, Euler's pentagonal number theorem, and non-vacuity witnesses.
-/

@[expose] public section

namespace QCalculus

/-! ### Finite and infinite $q$-Pochhammer base-splitting identities -/

section BaseSplitting

/-- Cubic base-splitting identity $(a; q)_{3k} = (a; q^3)_k (a q; q^3)_k (a q^2; q^3)_k$ in any
commutative ring `R`. -/
theorem qPochhammer_three_mul {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    TauCeti.qPochhammer a q (3 * k) =
      TauCeti.qPochhammer a (q ^ 3) k * TauCeti.qPochhammer (a * q) (q ^ 3) k *
        TauCeti.qPochhammer (a * q ^ 2) (q ^ 3) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
    rw [h3, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      ← pow_mul, pow_succ q (3 * k + 1), pow_succ q (3 * k)]
    ring

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma tendsto_mul_atTop {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun k : ℕ ↦ m * k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left m h)
    fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hm⟩

/-- Infinite even--odd splitting identity $(a; q)_\infty = (a; q^2)_\infty (a q; q^2)_\infty$ for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_eq_mul_even_odd (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q =
      TauCeti.qPochhammerInf a (q ^ 2) * TauCeti.qPochhammerInf (a * q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  exact tendsto_nhds_unique ((TauCeti.tendsto_qPochhammer hq a).comp (tendsto_mul_atTop two_pos))
    (((TauCeti.tendsto_qPochhammer hq2 a).mul (TauCeti.tendsto_qPochhammer hq2 (a * q))).congr
      fun k ↦ (qPochhammer_two_mul a q k).symm)

/-- Infinite square-argument splitting $(u^2; q^2)_\infty = (u; q)_\infty (-u; q)_\infty$ for
$\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_sq_eq_mul_neg (u : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (u ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf u q * TauCeti.qPochhammerInf (-u) q := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  exact tendsto_nhds_unique (TauCeti.tendsto_qPochhammer hq2 (u ^ 2))
    (((TauCeti.tendsto_qPochhammer hq u).mul (TauCeti.tendsto_qPochhammer hq (-u))).congr
      fun k ↦ (qPochhammer_sq_sq u q k).symm)

/-- Infinite cubic splitting $(a; q)_\infty = (a; q^3)_\infty (a q; q^3)_\infty (a q^2; q^3)_\infty$
for $\lVert q \rVert < 1$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_eq_mul_cube (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf a q =
      TauCeti.qPochhammerInf a (q ^ 3) * TauCeti.qPochhammerInf (a * q) (q ^ 3) *
        TauCeti.qPochhammerInf (a * q ^ 2) (q ^ 3) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact tendsto_nhds_unique ((TauCeti.tendsto_qPochhammer hq a).comp (tendsto_mul_atTop (by omega)))
    ((((TauCeti.tendsto_qPochhammer hq3 a).mul (TauCeti.tendsto_qPochhammer hq3 (a * q))).mul
      (TauCeti.tendsto_qPochhammer hq3 (a * q ^ 2))).congr
        fun k ↦ (qPochhammer_three_mul a q k).symm)

end BaseSplitting

/-! ### Finite $q$-binomial theorem, Gauss's alternating sum, and $q$-Chu--Vandermonde -/

section FiniteIdentitiesCommRing

variable {R : Type*} [CommRing R]

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

/-- Cauchy's finite $q$-binomial theorem in any commutative ring `R`:
$(z; q)_n = \sum_{k = 0}^n (-1)^k q^{\binom{k}{2}} \binom{n}{k}_q z^k$. -/
theorem qPochhammer_eq_sum_qBinom (z q : R) (n : ℕ) :
    TauCeti.qPochhammer z q n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k * z ^ k := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ', ih (z * q), sub_mul, one_mul, Finset.mul_sum]
    have hsplit : (∑ k ∈ Finset.range (n + 1 + 1),
          (-1 : R) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q (n + 1) k * z ^ k) =
        (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) *
          (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1)) * z ^ (k + 1)) +
        (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) *
          QAnalogue.qBinom q n k * z ^ (k + 1)) + 1 := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [pow_zero, Nat.choose_zero_succ, QAnalogue.qBinom_zero_right, mul_one]
      rw [← Finset.sum_add_distrib]
      exact congrArg (· + 1)
        (Finset.sum_congr rfl fun k _ ↦ by rw [QAnalogue.qBinom_succ_succ]; ring)
    have hfirst : (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) *
          (q ^ (k + 1) * QAnalogue.qBinom q n (k + 1)) * z ^ (k + 1)) + 1 =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : R) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k * (z * q) ^ k := by
      rw [Finset.sum_range_succ _ n, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
        mul_zero, mul_zero, zero_mul, add_zero, Finset.sum_range_succ' _ n]
      simp only [pow_zero, Nat.choose_zero_succ, QAnalogue.qBinom_zero_right, mul_one]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring)
    have hsecond : (∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) *
          QAnalogue.qBinom q n k * z ^ (k + 1)) =
        -(∑ k ∈ Finset.range (n + 1),
          z * ((-1 : R) ^ k * q ^ (k.choose 2) * QAnalogue.qBinom q n k * (z * q) ^ k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [choose_two_succ, pow_add q, pow_succ (-1 : R) k, pow_succ z k, mul_pow]; ring
    rw [hsplit, add_right_comm, hfirst, hsecond, sub_eq_add_neg]

private lemma sum_neg_one_pow_mul_qBinom_succ (q : R) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 2), (-1 : R) ^ k * QAnalogue.qBinom q (m + 1) k) =
      ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * (q ^ k - 1) * QAnalogue.qBinom q m k := by
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [pow_zero, QAnalogue.qBinom_zero_right, mul_one]
  have hsplit :
      (∑ k ∈ Finset.range (m + 1), (-1 : R) ^ (k + 1) * QAnalogue.qBinom q (m + 1) (k + 1)) =
      (∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ (k + 1) * q ^ (k + 1) * QAnalogue.qBinom q m (k + 1)) +
      (∑ k ∈ Finset.range (m + 1), (-1 : R) ^ (k + 1) * QAnalogue.qBinom q m k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [QAnalogue.qBinom_succ_succ]; ring
  have h1 : (∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ (k + 1) * q ^ (k + 1) * QAnalogue.qBinom q m (k + 1)) + 1 =
      ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ k * q ^ k * QAnalogue.qBinom q m k := by
    rw [Finset.sum_range_succ _ m, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
      mul_zero, add_zero, Finset.sum_range_succ' _ m]
    simp only [pow_zero, QAnalogue.qBinom_zero_right, mul_one]
  rw [hsplit, add_right_comm, h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ (-1 : R) k]; ring

private lemma neg_one_pow_sub {m k : ℕ} (h : k ≤ m) :
    (-1 : R) ^ (m - k) = (-1 : R) ^ m * (-1 : R) ^ k := by
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : R) ^ (m - k)
      = (-1 : R) ^ (m - k) * ((-1 : R) ^ k * (-1 : R) ^ k) := by rw [hsq, mul_one]
    _ = ((-1 : R) ^ (m - k) * (-1 : R) ^ k) * (-1 : R) ^ k := by ring
    _ = (-1 : R) ^ m * (-1 : R) ^ k := by rw [← pow_add, Nat.sub_add_cancel h]

/-- Odd-index alternating Gaussian $q$-binomial sum vanishes in any commutative ring `R`:
$\sum_{k = 0}^{2n + 1} (-1)^k \binom{2n + 1}{k}_q = 0$. -/
theorem sum_neg_one_pow_mul_qBinom_odd (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n + 2), (-1 : R) ^ k * QAnalogue.qBinom q (2 * n + 1) k) = 0 := by
  have hpair :
      (∑ k ∈ Finset.range (2 * n + 2), (-1 : R) ^ k * QAnalogue.qBinom q (2 * n + 1) k) =
        ∑ k ∈ Finset.range (n + 1), ((-1 : R) ^ k * QAnalogue.qBinom q (2 * n + 1) k +
          (-1 : R) ^ (2 * n + 1 - k) * QAnalogue.qBinom q (2 * n + 1) (2 * n + 1 - k)) := by
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by omega, Finset.sum_range_add, Finset.sum_add_distrib]
    congr 1; rw [← Finset.sum_range_reflect _ (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show n + 1 + (n + 1 - 1 - k) = 2 * n + 1 - k by omega]
  rw [hpair]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' : k ≤ 2 * n + 1 := by have := Finset.mem_range.mp hk; omega
  rw [QAnalogue.qBinom_sub_self q hk', neg_one_pow_sub hk', pow_succ, pow_mul, neg_one_sq, one_pow]
  ring

/-- Gauss's alternating $q$-binomial identity in any commutative ring `R`:
$\sum_{k = 0}^{2n} (-1)^k \binom{2n}{k}_q = (q; q^2)_n$. -/
theorem sum_neg_one_pow_mul_qBinom_even (q : R) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n + 1), (-1 : R) ^ k * QAnalogue.qBinom q (2 * n) k) =
      TauCeti.qPochhammer q (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, sum_neg_one_pow_mul_qBinom_succ,
      Finset.sum_range_succ' _ (2 * n + 1)]
    simp only [pow_zero, sub_self, mul_zero, zero_mul, add_zero]
    have hsplit :
        (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : R) ^ (k + 1) * (q ^ (k + 1) - 1) * QAnalogue.qBinom q (2 * n + 1) (k + 1)) =
          (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : R) ^ (k + 1) * (q ^ (k + 1) - 1) * QAnalogue.qBinom q (2 * n) (k + 1)) +
          (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : R) ^ (k + 1) * (q ^ (k + 1) - 1) *
              (q ^ (2 * n - k) * QAnalogue.qBinom q (2 * n) k)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [QAnalogue.qBinom_succ_succ']; ring
    have hodd := sum_neg_one_pow_mul_qBinom_odd q n
    rw [sum_neg_one_pow_mul_qBinom_succ] at hodd
    have hzero :
        (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : R) ^ (k + 1) * (q ^ (k + 1) - 1) * QAnalogue.qBinom q (2 * n) (k + 1)) = 0 := by
      rw [Finset.sum_range_succ _ (2 * n),
        QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self (2 * n)), mul_zero, add_zero]
      rw [Finset.sum_range_succ' _ (2 * n)] at hodd
      simpa only [pow_zero, sub_self, mul_zero, zero_mul, add_zero] using hodd
    have hqsum :
        (∑ k ∈ Finset.range (2 * n + 1), (-1 : R) ^ k * q ^ k * QAnalogue.qBinom q (2 * n) k) =
          ∑ k ∈ Finset.range (2 * n + 1), (-1 : R) ^ k * QAnalogue.qBinom q (2 * n) k :=
      sub_eq_zero.mp (by
        rw [← Finset.sum_sub_distrib, ← hodd]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hrevsum :
        (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : R) ^ k * q ^ (2 * n - k) * QAnalogue.qBinom q (2 * n) k) =
          ∑ k ∈ Finset.range (2 * n + 1), (-1 : R) ^ k * QAnalogue.qBinom q (2 * n) k := by
      rw [← hqsum, ← Finset.sum_range_reflect _ (2 * n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [show 2 * n + 1 - 1 - k = 2 * n - k by omega, QAnalogue.qBinom_sub_self q hk',
        Nat.sub_sub_self hk', neg_one_pow_sub hk', pow_mul, neg_one_sq, one_pow, one_mul]
    have hrew :
        (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : R) ^ (k + 1) * (q ^ (k + 1) - 1) *
              (q ^ (2 * n - k) * QAnalogue.qBinom q (2 * n) k)) =
          (∑ k ∈ Finset.range (2 * n + 1),
            (-1 : R) ^ k * q ^ (2 * n - k) * QAnalogue.qBinom q (2 * n) k) -
          q ^ (2 * n + 1) *
            (∑ k ∈ Finset.range (2 * n + 1), (-1 : R) ^ k * QAnalogue.qBinom q (2 * n) k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hexp : q ^ (k + 1) * q ^ (2 * n - k) = q ^ (2 * n + 1) := by
        rw [← pow_add, show k + 1 + (2 * n - k) = 2 * n + 1 by omega]
      rw [pow_succ (-1 : R) k, ← hexp]; ring
    rw [hsplit, hzero, zero_add, hrew, hrevsum, ih, TauCeti.qPochhammer_succ, ← pow_mul,
      ← pow_succ']
    ring

end FiniteIdentitiesCommRing

section FiniteIdentitiesField

variable {K : Type*} [Field K]

private lemma qPochhammer_ne_zero_of_le {a q : K} {m n : ℕ} (hmn : m ≤ n)
    (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [TauCeti.qPochhammer_add] at hn
  exact left_ne_zero_of_mul hn

/-- Cauchy's finite $q$-binomial identity in $q$-Pochhammer quotient form over a field `K`:
for $(q; q)_n \ne 0$,
$\sum_{k = 0}^n \frac{(-1)^k q^{\binom{k}{2}} z^k}{(q; q)_k (q; q)_{n - k}} =
\frac{(z; q)_n}{(q; q)_n}$. -/
theorem sum_qBinomial_finite (z : K) {q : K} {n : ℕ} (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : K) ^ k * q ^ (k.choose 2) * z ^ k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k))) =
      TauCeti.qPochhammer z q n / TauCeti.qPochhammer q q n := by
  rw [qPochhammer_eq_sum_qBinom z q n, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hk0 : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hkn hqn
  have hnk0 : TauCeti.qPochhammer q q (n - k) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le n k) hqn
  rw [qBinom_eq_qPochhammer_div hkn hk0 hnk0]
  field_simp [hqn, hk0, hnk0]

/-- Gauss's alternating $q$-binomial identity in $q$-Pochhammer quotient form over a field `K`:
for $(q; q)_{2n} \ne 0$,
$\sum_{k = 0}^{2n} \frac{(-1)^k}{(q; q)_k (q; q)_{2n - k}} = \frac{(q; q^2)_n}{(q; q)_{2n}}$. -/
theorem sum_neg_one_pow_div_qPochhammer_even {q : K} {n : ℕ}
    (hqn : TauCeti.qPochhammer q q (2 * n) ≠ 0) :
    (∑ k ∈ Finset.range (2 * n + 1),
        (-1 : K) ^ k / (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (2 * n - k))) =
      TauCeti.qPochhammer q (q ^ 2) n / TauCeti.qPochhammer q q (2 * n) := by
  rw [← sum_neg_one_pow_mul_qBinom_even q n, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hk0 : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le hkn hqn
  have hnk0 : TauCeti.qPochhammer q q (2 * n - k) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le (2 * n) k) hqn
  rw [qBinom_eq_qPochhammer_div hkn hk0 hnk0]
  field_simp [hqn, hk0, hnk0]

private lemma qPochhammer_inv_pow_succ_step {q : K} (hq : q ≠ 0) (n k : ℕ) :
    TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (k + 1) =
      TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) -
        (q ^ (n + 1))⁻¹ * (1 - q ^ (k + 1)) * TauCeti.qPochhammer ((q ^ n)⁻¹) q k := by
  have hshift : (q ^ (n + 1))⁻¹ * q = (q ^ n)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]
  have h := qPochhammer_sub_mul_succ ((q ^ (n + 1))⁻¹) q k
  rw [hshift] at h
  linear_combination h

private lemma qPochhammer_inv_pow_succ_mul_pow {q : K} (hq : q ≠ 0) (n k : ℕ) :
    TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (k + 1) * q ^ (k + 1) =
      TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) -
        (1 - q ^ (k + 1)) * TauCeti.qPochhammer ((q ^ n)⁻¹) q k := by
  have hshift : (q ^ (n + 1))⁻¹ * q = (q ^ n)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]
  have hfac : (1 - (q ^ (n + 1))⁻¹) * q ^ (k + 1) =
      (1 - (q ^ n)⁻¹ * q ^ k) - (1 - q ^ (k + 1)) := by
    rw [pow_succ' q k, pow_succ q n]
    field_simp [hq, pow_ne_zero n hq]; ring
  rw [TauCeti.qPochhammer_succ' ((q ^ (n + 1))⁻¹) q k, hshift,
    TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q k]
  calc (1 - (q ^ (n + 1))⁻¹) * TauCeti.qPochhammer ((q ^ n)⁻¹) q k * q ^ (k + 1)
      = ((1 - (q ^ (n + 1))⁻¹) * q ^ (k + 1)) * TauCeti.qPochhammer ((q ^ n)⁻¹) q k := by ring
    _ = ((1 - (q ^ n)⁻¹ * q ^ k) - (1 - q ^ (k + 1))) *
          TauCeti.qPochhammer ((q ^ n)⁻¹) q k := by rw [hfac]
    _ = _ := by ring

private lemma qChu_shift_sum {q : K} (hq : q ≠ 0) (b c w : K) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * TauCeti.qPochhammer b q (k + 1) /
          (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) * w ^ (k + 1)) + 1 =
      ∑ k ∈ Finset.range (n + 1),
        TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer b q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) * w ^ k := by
  rw [Finset.sum_range_succ _ n, qPochhammer_inv_pow_eq_zero_of_lt hq (Nat.lt_succ_self n),
    zero_mul, zero_div, zero_mul, add_zero, Finset.sum_range_succ' _ n]
  simp only [TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero]

/-- Terminating $q$-Chu--Vandermonde summation (argument $z = q$, valid for arbitrary $b \in K$
including $b = 0$): for $q \ne 0$, $(q; q)_n \ne 0$, and $(c; q)_n \ne 0$,
$\sum_{k = 0}^n \frac{(q^{-n}; q)_k (b; q)_k}{(q; q)_k (c; q)_k} q^k =
\frac{\prod_{j = 0}^{n - 1} (b - c q^j)}{(c; q)_n}$. -/
theorem sum_qChuVandermonde_right {q : K} (hq : q ≠ 0) (b c : K) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (hcn : TauCeti.qPochhammer c q n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
        TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer b q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) * q ^ k) =
      (∏ j ∈ Finset.range n, (b - c * q ^ j)) / TauCeti.qPochhammer c q n := by
  induction n generalizing b c with
  | zero => simp
  | succ n ih =>
    have hqn' := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn
    have hcn' := qPochhammer_ne_zero_of_le (Nat.le_succ n) hcn
    have hcl := TauCeti.qPochhammer_succ' c q n
    have hcr := TauCeti.qPochhammer_succ c q n
    have hc1 : 1 - c ≠ 0 := left_ne_zero_of_mul (hcl ▸ hcn)
    have hcq : TauCeti.qPochhammer (c * q) q n ≠ 0 := right_ne_zero_of_mul (hcl ▸ hcn)
    have h1cn : 1 - c * q ^ n ≠ 0 := right_ne_zero_of_mul (hcr ▸ hcn)
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
            TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (k + 1) * TauCeti.qPochhammer b q (k + 1) /
              (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) * q ^ (k + 1)) =
          (∑ k ∈ Finset.range (n + 1),
            TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * TauCeti.qPochhammer b q (k + 1) /
              (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) * q ^ (k + 1)) -
          (q ^ n)⁻¹ * ((1 - b) / (1 - c)) *
            (∑ k ∈ Finset.range (n + 1),
              TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (b * q) q k /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (c * q) q k) * q ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      have hqk1 := qPochhammer_ne_zero_of_le hk1 hqn
      have hqk := qPochhammer_ne_zero_of_le (Nat.le_succ k) hqk1
      have h1q : 1 - q ^ (k + 1) ≠ 0 :=
        right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, ← pow_succ'] at hqk1)
      have h1q' : 1 - q * q ^ k ≠ 0 := by rwa [← pow_succ']
      have hckq : TauCeti.qPochhammer (c * q) q k ≠ 0 := right_ne_zero_of_mul
        (TauCeti.qPochhammer_succ' c q k ▸ qPochhammer_ne_zero_of_le hk1 hcn)
      rw [qPochhammer_inv_pow_succ_step hq n k, TauCeti.qPochhammer_succ' b q k,
        TauCeti.qPochhammer_succ' c q k, TauCeti.qPochhammer_succ q q k, ← pow_succ' q k,
        pow_succ q n, pow_succ q k]
      field_simp [hq, pow_ne_zero n hq, hqk, h1q, h1q', hc1, hckq]
    have hprod_q : (∏ j ∈ Finset.range n, (b * q - c * q * q ^ j)) =
        q ^ n * ∏ j ∈ Finset.range n, (b - c * q ^ j) := by
      simpa [Finset.prod_mul_distrib, Finset.prod_const] using
        Finset.prod_congr (s₁ := Finset.range n) rfl fun j _ ↦
          show b * q - c * q * q ^ j = q * (b - c * q ^ j) by ring
    rw [hsplit, sub_add_eq_add_sub, qChu_shift_sum hq b c q n, ih b c hqn' hcn',
      ih (b * q) (c * q) hqn' hcq, hprod_q, Finset.prod_range_succ, hcr]
    calc (∏ j ∈ Finset.range n, (b - c * q ^ j)) / TauCeti.qPochhammer c q n -
            (q ^ n)⁻¹ * ((1 - b) / (1 - c)) *
              (q ^ n * (∏ j ∈ Finset.range n, (b - c * q ^ j)) /
                TauCeti.qPochhammer (c * q) q n)
        = (∏ j ∈ Finset.range n, (b - c * q ^ j)) / TauCeti.qPochhammer c q n -
            ((1 - b) * (∏ j ∈ Finset.range n, (b - c * q ^ j))) /
              (TauCeti.qPochhammer c q n * (1 - c * q ^ n)) := by
          rw [← hcr, hcl]; field_simp [hq, pow_ne_zero n hq, hc1, hcq]
      _ = _ := by field_simp [hcn', h1cn]; ring

/-- Terminating $q$-Chu--Vandermonde summation (standard argument $z = c q^n / b$) over a field
`K`: for $q \ne 0$, $b \ne 0$, $(q; q)_n \ne 0$, and $(c; q)_n \ne 0$,
$\sum_{k = 0}^n \frac{(q^{-n}; q)_k (b; q)_k}{(q; q)_k (c; q)_k} \left(\frac{c q^n}{b}\right)^k =
\frac{(c / b; q)_n}{(c; q)_n}$. -/
theorem sum_qChuVandermonde {q b c : K} (hq : q ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (hcn : TauCeti.qPochhammer c q n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1),
        TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer b q k /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) * (c * q ^ n / b) ^ k) =
      TauCeti.qPochhammer (c / b) q n / TauCeti.qPochhammer c q n := by
  induction n generalizing b c with
  | zero => simp
  | succ n ih =>
    have hqn' := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn
    have hcn' := qPochhammer_ne_zero_of_le (Nat.le_succ n) hcn
    have hcl := TauCeti.qPochhammer_succ' c q n
    have hcr := TauCeti.qPochhammer_succ c q n
    have hc1 : 1 - c ≠ 0 := left_ne_zero_of_mul (hcl ▸ hcn)
    have hcq : TauCeti.qPochhammer (c * q) q n ≠ 0 := right_ne_zero_of_mul (hcl ▸ hcn)
    have h1cn : 1 - c * q ^ n ≠ 0 := right_ne_zero_of_mul (hcr ▸ hcn)
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero]
    have hsplit :
        (∑ k ∈ Finset.range (n + 1),
            TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (k + 1) * TauCeti.qPochhammer b q (k + 1) /
              (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) *
              (c * q ^ (n + 1) / b) ^ (k + 1)) =
          (∑ k ∈ Finset.range (n + 1),
            TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * TauCeti.qPochhammer b q (k + 1) /
              (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) *
              (c * q ^ n / b) ^ (k + 1)) -
          ((1 - b) / (1 - c)) * (c * q ^ n / b) *
            (∑ k ∈ Finset.range (n + 1),
              TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (b * q) q k /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (c * q) q k) *
                (c * q * q ^ n / (b * q)) ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      have hqk1 := qPochhammer_ne_zero_of_le hk1 hqn
      have hqk := qPochhammer_ne_zero_of_le (Nat.le_succ k) hqk1
      have h1q : 1 - q ^ (k + 1) ≠ 0 :=
        right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, ← pow_succ'] at hqk1)
      have hckq : TauCeti.qPochhammer (c * q) q k ≠ 0 := right_ne_zero_of_mul
        (TauCeti.qPochhammer_succ' c q k ▸ qPochhammer_ne_zero_of_le hk1 hcn)
      rw [show c * q * q ^ n / (b * q) = c * q ^ n / b by field_simp [hq, hb],
        show (c * q ^ (n + 1) / b) ^ (k + 1) = q ^ (k + 1) * (c * q ^ n / b) ^ (k + 1) by
          rw [← mul_pow, pow_succ q n]; congr 1; ring]
      rw [show TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (k + 1) * TauCeti.qPochhammer b q (k + 1) /
              (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) *
              (q ^ (k + 1) * (c * q ^ n / b) ^ (k + 1)) =
            (TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (k + 1) * q ^ (k + 1)) *
              TauCeti.qPochhammer b q (k + 1) /
              (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) *
              (c * q ^ n / b) ^ (k + 1) by ring,
        qPochhammer_inv_pow_succ_mul_pow hq n k, TauCeti.qPochhammer_succ' b q k,
        TauCeti.qPochhammer_succ' c q k, TauCeti.qPochhammer_succ q q k, ← pow_succ' q k,
        pow_succ' (c * q ^ n / b) k]
      field_simp [hqk, h1q, hc1, hckq]
    rw [hsplit, sub_add_eq_add_sub, qChu_shift_sum hq b c (c * q ^ n / b) n, ih hb hqn' hcn',
      ih (mul_ne_zero hb hq) hqn' hcq, show (c * q) / (b * q) = c / b by field_simp [hq, hb],
      TauCeti.qPochhammer_succ (c / b) q n, hcr]
    calc TauCeti.qPochhammer (c / b) q n / TauCeti.qPochhammer c q n -
            (1 - b) / (1 - c) * (c * q ^ n / b) *
              (TauCeti.qPochhammer (c / b) q n / TauCeti.qPochhammer (c * q) q n)
        = TauCeti.qPochhammer (c / b) q n / TauCeti.qPochhammer c q n -
            (1 - b) * (c * q ^ n / b) * TauCeti.qPochhammer (c / b) q n /
              (TauCeti.qPochhammer c q n * (1 - c * q ^ n)) := by
          rw [← hcr, hcl]; field_simp [hb, hc1, hcq]
      _ = _ := by field_simp [hb, hcn', h1cn]; ring

/-- Single-parameter partial-fraction corollary of terminating $q$-Chu--Vandermonde over a field
`K`: for $(Q; Q)_m \ne 0$ and $(q; Q)_{m + 1} \ne 0$,
$\sum_{j = 0}^m \frac{(-1)^j Q^{\binom{j}{2} + j}}{(Q; Q)_{m - j} (Q; Q)_j (1 - q Q^j)} =
\frac{1}{(q; Q)_{m + 1}}$. -/
theorem sum_qChuVandermonde_inv_one_sub {q Q : K} {m : ℕ}
    (hQm : TauCeti.qPochhammer Q Q m ≠ 0) (hqQ : TauCeti.qPochhammer q Q (m + 1) ≠ 0) :
    (∑ j ∈ Finset.range (m + 1),
        (-1 : K) ^ j * Q ^ (j.choose 2 + j) /
          (TauCeti.qPochhammer Q Q (m - j) * TauCeti.qPochhammer Q Q j * (1 - q * Q ^ j))) =
      1 / TauCeti.qPochhammer q Q (m + 1) := by
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [Finset.sum_range_succ' _ m]
    have htail : (∑ j ∈ Finset.range m,
        (-1 : K) ^ (j + 1) * (0 : K) ^ ((j + 1).choose 2 + (j + 1)) /
          (TauCeti.qPochhammer 0 0 (m - (j + 1)) * TauCeti.qPochhammer 0 0 (j + 1) *
            (1 - q * (0 : K) ^ (j + 1)))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [zero_pow (by omega : (j + 1).choose 2 + (j + 1) ≠ 0), mul_zero, zero_div]
    rw [htail, zero_add]; simp [TauCeti.qPochhammer_zero_right]
  · by_cases hq0 : q = 0
    · subst hq0
      simp only [zero_mul, sub_zero, mul_one, TauCeti.qPochhammer_zero_left, div_one]
      have hfin := sum_qBinomial_finite Q hQm; rw [div_self hQm] at hfin
      exact (Finset.sum_congr rfl fun j _ ↦ by rw [pow_add Q]; ring).trans hfin
    · have h1q : 1 - q ≠ 0 := left_ne_zero_of_mul (TauCeti.qPochhammer_succ' q Q m ▸ hqQ)
      have hqQm : TauCeti.qPochhammer (q * Q) Q m ≠ 0 :=
        right_ne_zero_of_mul (TauCeti.qPochhammer_succ' q Q m ▸ hqQ)
      have hcv' : (∑ j ∈ Finset.range (m + 1),
            TauCeti.qPochhammer ((Q ^ m)⁻¹) Q j * TauCeti.qPochhammer q Q j /
              (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer (q * Q) Q j) * (Q ^ (m + 1)) ^ j) =
          TauCeti.qPochhammer Q Q m / TauCeti.qPochhammer (q * Q) Q m := by
        simpa only [mul_div_cancel_left₀ Q hq0, show q * Q * Q ^ m / q = Q ^ (m + 1) by
          rw [pow_succ']; field_simp [hq0]] using sum_qChuVandermonde hQ0 hq0 hQm hqQm
      have hdiv := congrArg (· / ((1 - q) * TauCeti.qPochhammer Q Q m)) hcv'
      rw [Finset.sum_div] at hdiv
      calc (∑ j ∈ Finset.range (m + 1), (-1 : K) ^ j * Q ^ (j.choose 2 + j) /
              (TauCeti.qPochhammer Q Q (m - j) * TauCeti.qPochhammer Q Q j * (1 - q * Q ^ j)))
          = ∑ j ∈ Finset.range (m + 1),
              TauCeti.qPochhammer ((Q ^ m)⁻¹) Q j * TauCeti.qPochhammer q Q j /
                (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer (q * Q) Q j) *
                (Q ^ (m + 1)) ^ j / ((1 - q) * TauCeti.qPochhammer Q Q m) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            have hQj := qPochhammer_ne_zero_of_le hjm hQm
            have hQmj := qPochhammer_ne_zero_of_le (Nat.sub_le m j) hQm
            have hqQj := qPochhammer_ne_zero_of_le hjm hqQm
            have h1qj : 1 - q * Q ^ j ≠ 0 := right_ne_zero_of_mul (TauCeti.qPochhammer_succ q Q j ▸
              qPochhammer_ne_zero_of_le (Nat.succ_le_succ hjm) hqQ)
            have hrat : TauCeti.qPochhammer q Q j =
                (1 - q) * TauCeti.qPochhammer (q * Q) Q j / (1 - q * Q ^ j) := eq_div_of_mul_eq
              h1qj (by rw [← TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ'])
            rw [qPochhammer_inv_pow_eq hQ0 hjm hQmj, hrat, pow_succ Q m, mul_pow, ← pow_mul,
              pow_add Q]
            field_simp [hQm, hQj, hQmj, hqQj, h1q, h1qj, pow_ne_zero (m * j) hQ0]
        _ = TauCeti.qPochhammer Q Q m / TauCeti.qPochhammer (q * Q) Q m /
              ((1 - q) * TauCeti.qPochhammer Q Q m) := hdiv
        _ = 1 / TauCeti.qPochhammer q Q (m + 1) := by
            rw [TauCeti.qPochhammer_succ']; field_simp [hQm, h1q, hqQm]

end FiniteIdentitiesField

/-! ### Analytic norm helpers, Euler's second $q$-exponential, and Heine's first transformation -/

section AnalyticHelpers

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_mul_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_one_sub_mul_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (n : ℕ) :
    ‖1 - a * q ^ n‖ ≤ 1 + ‖a‖ :=
  (norm_sub_le (1 : 𝕜) (a * q ^ n)).trans (by rw [norm_one]; linarith [norm_mul_pow_le hq a n])

private lemma norm_qPochhammer_mul_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (N n : ℕ) :
    ‖TauCeti.qPochhammer (a * q ^ N) q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) :=
  (norm_qPochhammer_le_exp (a * q ^ N) hq n).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (norm_mul_pow_le hq a N) (sub_pos.mpr hq).le))

private lemma norm_qPochhammerInf_mul_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (a * q ^ n) q‖ ≤ (1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have h1 := norm_one_sub_mul_pow_le hq a n
  have h2 : ‖q‖ * ‖a * q ^ n‖ / (1 - ‖q‖) ≤ ‖a‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans (norm_mul_pow_le hq a n))
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (a * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma one_sub_pow_succ_ne_zero' {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) : 1 - q ^ (k + 1) ≠ 0 := by
  intro h
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma tendsto_qPochhammer_mul_pow_one (b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (b * q ^ N) q n) Filter.atTop (nhds 1) := by
  have harg : Filter.Tendsto (fun N : ℕ ↦ b * q ^ N) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  have h := tendsto_finsetProd (Finset.range n) fun k _ ↦ by
    simpa using (tendsto_const_nhds (x := (1 : 𝕜))).sub (harg.mul_const (q ^ k))
  rw [Finset.prod_const_one] at h
  simpa only [TauCeti.qPochhammer_def] using h

private lemma tendsto_qPochhammerInf_mul_pow_one (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (a * q ^ N) q) Filter.atTop (nhds 1) :=
  TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hq
    (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq))

private lemma norm_pow_mul_pred_le_choose_two {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖q‖ ^ (k * (k - 1)) ≤ ‖q‖ ^ k.choose 2 :=
  pow_le_pow_of_le_one (norm_nonneg q) hq.le
    (by rw [Nat.choose_two_right]; exact Nat.div_le_self _ 2)

private lemma eq_mul_pow_of_step {q : 𝕜} {F : 𝕜 → 𝕜} (hstep : ∀ w, F w = F (w * q))
    (a : 𝕜) (N : ℕ) : F a = F (a * q ^ N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [ih, hstep, show a * q ^ N * q = a * q ^ (N + 1) by rw [pow_succ]; ring]

private lemma eq_qPochhammer_mul_of_step {q c : 𝕜} {F : 𝕜 → 𝕜}
    (hstep : ∀ w, F w = (1 - w * c) * F (w * q)) (a : 𝕜) (N : ℕ) :
    F a = TauCeti.qPochhammer (a * c) q N * F (a * q ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, hstep, TauCeti.qPochhammer_succ, show a * q ^ N * c = a * c * q ^ N by ring,
      show a * q ^ N * q = a * q ^ (N + 1) by rw [pow_succ]; ring]; ring

end AnalyticHelpers

section AnalyticQSeries

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma summable_one_sub_mul_pow_mul {q : 𝕜} (hq : ‖q‖ < 1) {g : ℕ → 𝕜}
    (hg : Summable fun n ↦ ‖g n‖) (c : 𝕜) : Summable fun n ↦ (1 - c * q ^ n) * g n :=
  Summable.of_norm_bounded (hg.mul_left (1 + ‖c‖)) fun n ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_one_sub_mul_pow_le hq c n) (norm_nonneg _)

private lemma summable_mul_pow_mul {q : 𝕜} (hq : ‖q‖ < 1) {g : ℕ → 𝕜}
    (hg : Summable fun n ↦ ‖g n‖) (c : 𝕜) : Summable fun n ↦ (c * q ^ n) * g n :=
  Summable.of_norm_bounded (hg.mul_left ‖c‖) fun n ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_mul_pow_le hq c n) (norm_nonneg _)

private lemma qPochhammerInf_mul_div_self {c q : 𝕜} (hq : ‖q‖ < 1)
    (hc : TauCeti.qPochhammerInf c q ≠ 0) (n : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammerInf c q =
      (TauCeti.qPochhammer c q n)⁻¹ := by
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c n
  rw [hfac]
  field_simp [left_ne_zero_of_mul (hfac ▸ hc), right_ne_zero_of_mul (hfac ▸ hc)]

private lemma norm_inv_qPochhammer_self_le {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  rw [← qPochhammerInf_mul_div_self hq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) k,
    norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ‖1 - q * q ^ k‖ ≤ 2 := (norm_one_sub_mul_pow_le hq q k).trans (by linarith)
  have h2 : ‖q‖ * ‖q * q ^ k‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg q) ((norm_mul_pow_le hq q k).trans hq.le))
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q * q ^ k)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))

/-- Absolute summability of Euler's second $q$-exponential series
$\sum_{k = 0}^\infty (-1)^k q^{\binom{k}{2}} z^k / (q; q)_k$ for $\lVert q \rVert < 1$ and all
$z \in \mathbb{k}$. -/
theorem summable_norm_euler_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦
      ‖(-1 : 𝕜) ^ k * q ^ (k.choose 2) * z ^ k / TauCeti.qPochhammer q q k‖ := by
  refine (summable_norm_basicHypergeomTerm_of_le (r := 0) (s := 0) le_rfl ![] (b := ![]) hq
    (fun j ↦ Fin.elim0 j) z).congr fun k ↦ ?_
  rw [basicHypergeomTerm_def, Fin.prod_univ_zero, mul_one,
    show ((1 : ℤ) + (0 : ℕ) - (0 : ℕ)) = 1 from rfl, zpow_one]; congr 1; ring

private lemma summable_norm_pow_choose_two_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_norm_euler_qPochhammerInf hq z).mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
  have hne : ‖TauCeti.qPochhammer q q k‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (qPochhammer_self_ne_zero_of_norm_lt_one hq k)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hle := mul_le_mul_of_nonneg_right (norm_qPochhammer_le_exp q hq k)
    (div_nonneg (by positivity : 0 ≤ ‖q‖ ^ k.choose 2 * ‖z‖ ^ k)
      (norm_nonneg (TauCeti.qPochhammer q q k)))
  rwa [mul_div_cancel₀ _ hne] at hle

private lemma euler_qPochhammerInf_step {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    (∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (k.choose 2) * z ^ k / TauCeti.qPochhammer q q k) =
      (1 - z) *
        ∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (z * q) ^ k / TauCeti.qPochhammer q q k := by
  have hs1 := (summable_norm_euler_qPochhammerInf hq z).of_norm
  have hs2 := (summable_norm_euler_qPochhammerInf hq (z * q)).of_norm
  have hdiff :
      (∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (k.choose 2) * z ^ k / TauCeti.qPochhammer q q k) -
        (∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (z * q) ^ k / TauCeti.qPochhammer q q k) =
        -z * ∑' k : ℕ,
          (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (z * q) ^ k / TauCeti.qPochhammer q q k := by
    rw [← hs1.tsum_sub hs2, (hs1.sub hs2).tsum_eq_zero_add]
    simp only [pow_zero, Nat.choose_zero_succ, TauCeti.qPochhammer_zero, mul_one, div_one,
      sub_self, zero_add]
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [choose_two_succ, pow_add q, pow_succ (-1 : 𝕜) k, pow_succ z k, mul_pow, mul_pow,
      TauCeti.qPochhammer_succ q q k, ← pow_succ' q k]
    field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hq k, one_sub_pow_succ_ne_zero' hq k]; ring
  linear_combination hdiff

/-- Euler's second $q$-exponential identity (`HasSum` form) over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$ and every $z \in \mathbb{k}$,
$\sum_{k = 0}^\infty \frac{(-1)^k q^{\binom{k}{2}} z^k}{(q; q)_k} = (z; q)_\infty$. -/
theorem hasSum_euler_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    HasSum (fun k : ℕ ↦ (-1 : 𝕜) ^ k * q ^ (k.choose 2) * z ^ k / TauCeti.qPochhammer q q k)
      (TauCeti.qPochhammerInf z q) := by
  let E : 𝕜 → 𝕜 := fun w ↦
    ∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (k.choose 2) * w ^ k / TauCeti.qPochhammer q q k
  have hiter : ∀ N : ℕ, E z = TauCeti.qPochhammer z q N * E (z * q ^ N) := by
    simpa only [mul_one] using eq_qPochhammer_mul_of_step (c := 1) (F := E)
      (fun w ↦ by simpa only [mul_one] using euler_qPochhammerInf_step hq w) z
  have hlimE : Filter.Tendsto (fun N : ℕ ↦ E (z * q ^ N)) Filter.atTop (nhds 1) := by
    have h0 : E 0 = 1 := by
      dsimp only [E]; rw [tsum_eq_single 0]
      · simp
      · intro k hk; rw [zero_pow hk, mul_zero, zero_div]
    rw [← h0]
    refine tendsto_tsum_of_dominated_convergence (summable_norm_euler_qPochhammerInf hq z)
      (fun k ↦ ?_) (Filter.Eventually.of_forall fun N k ↦ ?_)
    · have harg : Filter.Tendsto (fun N : ℕ ↦ z * q ^ N) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
      exact (tendsto_const_nhds.mul (harg.pow k)).div_const _
    · simp only [norm_div, norm_mul, norm_pow]
      have hzk : (‖z‖ * ‖q‖ ^ N) ^ k ≤ ‖z‖ ^ k := by
        rw [← norm_pow, ← norm_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_pow_le hq z N) k
      gcongr
  have hlim : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer z q N * E (z * q ^ N))
      Filter.atTop (nhds (TauCeti.qPochhammerInf z q)) := by
    simpa only [mul_one] using (TauCeti.tendsto_qPochhammer hq z).mul hlimE
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr hiter) hlim) ▸
    (summable_norm_euler_qPochhammerInf hq z).of_norm.hasSum

/-- Euler's second $q$-exponential identity (`tsum` form) over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$ and every $z \in \mathbb{k}$,
$\sum_{k = 0}^\infty \frac{(-1)^k q^{\binom{k}{2}} z^k}{(q; q)_k} = (z; q)_\infty$. -/
theorem tsum_euler_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    (∑' k : ℕ, (-1 : 𝕜) ^ k * q ^ (k.choose 2) * z ^ k / TauCeti.qPochhammer q q k) =
      TauCeti.qPochhammerInf z q :=
  (hasSum_euler_qPochhammerInf hq z).tsum_eq

/-- Absolute summability of the ${}_2\phi_1(a, b; c \mid q; z)$ series for $\lVert q \rVert < 1$,
$\lVert z \rVert < 1$, and $c q^k \ne 1$. -/
theorem summable_norm_phi21_term (a b : 𝕜) {c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) :
    Summable fun k : ℕ ↦
      ‖TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) * z ^ k‖ := by
  refine (summable_norm_basicHypergeomTerm_of_eq_succ (r := 2) (s := 1) rfl ![a, b] (b := ![c])
    hq hz fun j k ↦ by fin_cases j; exact hc k).congr fun k ↦ ?_
  rw [basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one,
    show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Summability of the ${}_2\phi_1(a, b; c \mid q; z)$ series for $\lVert q \rVert < 1$,
$\lVert z \rVert < 1$, and $c q^k \ne 1$. -/
theorem summable_phi21_term (a b : 𝕜) {c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) :
    Summable fun k : ℕ ↦
      TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) * z ^ k :=
  (summable_norm_phi21_term a b hq hz hc).of_norm

/-- Heine's first ${}_2\phi_1$ transformation over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$, $\lVert z \rVert < 1$, $\lVert b \rVert < 1$, $b \ne 0$, and nonvanishing
denominator factors $c q^k \ne 1$ and $a z q^k \ne 1$,
${}_2\phi_1(a, b; c \mid q; z) = \frac{(b; q)_\infty (a z; q)_\infty}{(c; q)_\infty (z; q)_\infty}
\,{}_2\phi_1(c / b, z; a z \mid q; b)$. -/
theorem heine_first_transform (a : 𝕜) {b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hc : ∀ k : ℕ, c * q ^ k ≠ 1)
    (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    phi21 a b c q z =
      (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (a * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        phi21 (c / b) z (a * z) q b := by
  have hc_inf := TauCeti.qPochhammerInf_ne_zero hq hc
  have haz_inf := TauCeti.qPochhammerInf_ne_zero hq haz
  have hz_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  set F : ℕ → ℕ → 𝕜 := fun n m ↦
    (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
      (TauCeti.qPochhammer (c / b) q m / TauCeti.qPochhammer q q m) * z ^ n * b ^ m * q ^ (n * m)
  have hF_sum : Summable (Function.uncurry F) := by
    have hprod := (summable_norm_qBinomial_term a hq hz).mul_of_nonneg
      (summable_norm_qBinomial_term (c / b) hq hb) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    have hqnm : ‖q ^ (p.1 * p.2)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖TauCeti.qPochhammer a q p.1 / TauCeti.qPochhammer q q p.1 *
            (TauCeti.qPochhammer (c / b) q p.2 / TauCeti.qPochhammer q q p.2) *
            z ^ p.1 * b ^ p.2 * q ^ (p.1 * p.2)‖
        = (‖TauCeti.qPochhammer a q p.1 / TauCeti.qPochhammer q q p.1 * z ^ p.1‖ *
            ‖TauCeti.qPochhammer (c / b) q p.2 / TauCeti.qPochhammer q q p.2 * b ^ p.2‖) *
            ‖q ^ (p.1 * p.2)‖ := by simp only [norm_mul]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hqnm
  have hrow : ∀ n : ℕ,
      (TauCeti.qPochhammerInf b q / TauCeti.qPochhammerInf c q) * (∑' m : ℕ, F n m) =
        TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n) * z ^ n := fun n ↦ by
    have hbn : ‖b * q ^ n‖ < 1 := (norm_mul_pow_le hq b n).trans_lt hb
    have hterm : (fun m : ℕ ↦ F n m) = fun m : ℕ ↦
        (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n) *
          (TauCeti.qPochhammer (c / b) q m / TauCeti.qPochhammer q q m * (b * q ^ n) ^ m) :=
      funext fun m ↦ by dsimp only [F]; rw [mul_pow, ← pow_mul, mul_comm n m]; ring
    rw [hterm, tsum_mul_left, tsum_qBinomial (c / b) hq hbn,
      show c / b * (b * q ^ n) = c * q ^ n by field_simp [hb0]]
    have hbn_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbn
    calc TauCeti.qPochhammerInf b q / TauCeti.qPochhammerInf c q *
            (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n *
              (TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammerInf (b * q ^ n) q))
        = TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n *
            (TauCeti.qPochhammerInf b q / TauCeti.qPochhammerInf (b * q ^ n) q) *
            (TauCeti.qPochhammerInf (c * q ^ n) q / TauCeti.qPochhammerInf c q) := by ring
      _ = _ := by
        rw [qPochhammerInf_mul_div_self hq hc_inf n,
          TauCeti.qPochhammerInf_eq_qPochhammer_mul hq b n, mul_div_cancel_right₀ _ hbn_inf]
        ring
  have hcol : ∀ m : ℕ,
      (TauCeti.qPochhammerInf b q / TauCeti.qPochhammerInf c q) * (∑' n : ℕ, F n m) =
        (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (a * z) q) /
          (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
          (TauCeti.qPochhammer (c / b) q m * TauCeti.qPochhammer z q m /
            (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (a * z) q m) * b ^ m) := fun m ↦ by
    have hzm : ‖z * q ^ m‖ < 1 := (norm_mul_pow_le hq z m).trans_lt hz
    have hterm : (fun n : ℕ ↦ F n m) = fun n : ℕ ↦
        (TauCeti.qPochhammer (c / b) q m / TauCeti.qPochhammer q q m * b ^ m) *
          (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * (z * q ^ m) ^ n) :=
      funext fun n ↦ by dsimp only [F]; rw [mul_pow, ← pow_mul, mul_comm m n]; ring
    rw [hterm, tsum_mul_left, tsum_qBinomial a hq hzm, ← mul_assoc a z (q ^ m)]
    have hzm_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hzm
    calc TauCeti.qPochhammerInf b q / TauCeti.qPochhammerInf c q *
            (TauCeti.qPochhammer (c / b) q m / TauCeti.qPochhammer q q m * b ^ m *
              (TauCeti.qPochhammerInf (a * z * q ^ m) q / TauCeti.qPochhammerInf (z * q ^ m) q))
        = (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (a * z) q) /
            (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
            (TauCeti.qPochhammer (c / b) q m / TauCeti.qPochhammer q q m * b ^ m) *
            (TauCeti.qPochhammerInf z q / TauCeti.qPochhammerInf (z * q ^ m) q) *
            (TauCeti.qPochhammerInf (a * z * q ^ m) q / TauCeti.qPochhammerInf (a * z) q) := by
          field_simp [hc_inf, haz_inf, hz_inf, hzm_inf]
      _ = _ := by
        rw [qPochhammerInf_mul_div_self hq haz_inf m,
          TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z m, mul_div_cancel_right₀ _ hzm_inf]
        ring
  rw [phi21_eq_tsum, phi21_eq_tsum, ← tsum_mul_left, ← tsum_congr hrow, tsum_mul_left,
    ← hF_sum.tsum_comm, ← tsum_mul_left, tsum_congr hcol, tsum_mul_left]

/-! ### Heine's $q$-Gauss summation theorem and confluent limits -/

/-- Absolute summability of the denominator-cleared $q$-Gauss series for $\lVert q \rVert < 1$,
$\lVert x \rVert < 1$, and arbitrary $a, b \in \mathbb{k}$. -/
theorem summable_norm_qGauss_mul_qPochhammerInf (a b : 𝕜) {q x : 𝕜} (hq : ‖q‖ < 1)
    (hx : ‖x‖ < 1) :
    Summable fun n : ℕ ↦
      ‖TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
        TauCeti.qPochhammerInf (a * b * x * q ^ n) q / TauCeti.qPochhammer q q n * x ^ n‖ := by
  let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) *
    ((1 + ‖a * b * x‖) * Real.exp (‖a * b * x‖ / (1 - ‖q‖))) *
    (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left C)
  rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := norm_qPochhammer_le_exp a hq n
  have h2 := norm_qPochhammer_le_exp b hq n
  have h3 := norm_qPochhammerInf_mul_pow_le hq (a * b * x) n
  have h4 := norm_inv_qPochhammer_self_le hq n
  dsimp only [C]; gcongr

private lemma qGauss_mul_qPochhammerInf_step (a b : 𝕜) {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
        TauCeti.qPochhammerInf (a * b * x * q ^ n) q / TauCeti.qPochhammer q q n * x ^ n) =
      (1 - b * x) *
        ∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer (b * q) q n *
          TauCeti.qPochhammerInf (a * (b * q) * x * q ^ n) q /
            TauCeti.qPochhammer q q n * x ^ n := by
  let f : ℕ → 𝕜 := fun n ↦ TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
    TauCeti.qPochhammerInf (a * b * x * q ^ n) q / TauCeti.qPochhammer q q n * x ^ n
  let g : ℕ → 𝕜 := fun n ↦ TauCeti.qPochhammer a q n * TauCeti.qPochhammer (b * q) q n *
    TauCeti.qPochhammerInf (a * (b * q) * x * q ^ n) q / TauCeti.qPochhammer q q n * x ^ n
  let h : ℕ → 𝕜 := fun n ↦ (1 - a * b * x * q ^ n) * g n
  have hsf : Summable f := (summable_norm_qGauss_mul_qPochhammerInf a b hq hx).of_norm
  have hsg_n := summable_norm_qGauss_mul_qPochhammerInf a (b * q) hq hx
  have hsh : Summable h := summable_one_sub_mul_pow_mul hq hsg_n (a * b * x)
  have hh_eq : ∀ n : ℕ, h n = TauCeti.qPochhammer a q n * TauCeti.qPochhammer (b * q) q n *
      TauCeti.qPochhammerInf (a * b * x * q ^ n) q / TauCeti.qPochhammer q q n * x ^ n := fun n ↦ by
    dsimp only [h, g]
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (a * b * x * q ^ n)
    rw [show a * b * x * q ^ n * q = a * (b * q) * x * q ^ n by ring] at hshift
    rw [hshift]; ring
  have hdiff : (∑' n : ℕ, f n) - (∑' n : ℕ, h n) =
      ∑' m : ℕ, -(b * x * (1 - a * q ^ m)) * g m := by
    rw [← hsf.tsum_sub hsh, (hsf.sub hsh).tsum_eq_zero_add,
      show f 0 - h 0 = 0 by rw [hh_eq 0]; simp [f], zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [hh_eq (m + 1)]; dsimp only [f, g]
    rw [show a * b * x * q ^ (m + 1) = a * (b * q) * x * q ^ m by rw [pow_succ']; ring,
      TauCeti.qPochhammer_succ a q m, TauCeti.qPochhammer_succ q q m, ← pow_succ' q m,
      pow_succ x m, ← sub_mul, ← sub_div, ← sub_mul, ← mul_sub, qPochhammer_sub_mul_succ]
    field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hq m, one_sub_pow_succ_ne_zero' hq m]
  have hsd : Summable fun m : ℕ ↦ -(b * x * (1 - a * q ^ m)) * g m :=
    ((summable_one_sub_mul_pow_mul hq hsg_n a).mul_left (-(b * x))).congr fun m ↦ by
      dsimp only [g]; ring
  rw [eq_add_of_sub_eq' hdiff, ← hsh.tsum_add hsd, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by dsimp only [h]; ring

/-- Denominator-cleared Heine $q$-Gauss summation theorem (`HasSum` form) over any complete normed
field `𝕜`: for $\lVert q \rVert < 1$, $\lVert x \rVert < 1$, and arbitrary $a, b \in \mathbb{k}$,
$\sum_{n = 0}^\infty \frac{(a; q)_n (b; q)_n (a b x q^n; q)_\infty}{(q; q)_n} x^n =
\frac{(a x; q)_\infty (b x; q)_\infty}{(x; q)_\infty}$. -/
theorem hasSum_qGauss_mul_qPochhammerInf (a b : 𝕜) {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    HasSum
      (fun n : ℕ ↦ TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
        TauCeti.qPochhammerInf (a * b * x * q ^ n) q / TauCeti.qPochhammer q q n * x ^ n)
      (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q /
        TauCeti.qPochhammerInf x q) := by
  let T : 𝕜 → 𝕜 := fun w ↦ ∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer w q n *
    TauCeti.qPochhammerInf (a * w * x * q ^ n) q / TauCeti.qPochhammer q q n * x ^ n
  have hiter : ∀ N : ℕ, T b = TauCeti.qPochhammer (b * x) q N * T (b * q ^ N) :=
    eq_qPochhammer_mul_of_step (fun w ↦ qGauss_mul_qPochhammerInf_step a w hq hx) b
  have hT0 : T 0 = TauCeti.qPochhammerInf (a * x) q / TauCeti.qPochhammerInf x q := by
    simpa [T] using tsum_qBinomial a hq hx
  have hlimT : Filter.Tendsto (fun N : ℕ ↦ T (b * q ^ N)) Filter.atTop (nhds (T 0)) := by
    let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) *
      ((1 + ‖a * b * x‖) * Real.exp (‖a * b * x‖ / (1 - ‖q‖))) *
      (2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left C)
      (fun n ↦ ?_) (Filter.Eventually.of_forall fun N n ↦ ?_)
    · have h2 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (a * (b * q ^ N) * x * q ^ n) q)
          Filter.atTop (nhds 1) :=
        (tendsto_qPochhammerInf_mul_pow_one (a * b * x * q ^ n) hq).congr fun N ↦ by ring_nf
      simpa only [TauCeti.qPochhammer_zero_left, mul_zero, zero_mul,
        TauCeti.qPochhammerInf_zero_left, mul_one] using
        (((tendsto_const_nhds.mul (tendsto_qPochhammer_mul_pow_one b hq n)).mul h2).div_const
          _).mul_const (x ^ n)
    · rw [norm_mul, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
      have h1 := norm_qPochhammer_le_exp a hq n
      have h2 := norm_qPochhammer_mul_pow_le hq b N n
      have h3 : ‖TauCeti.qPochhammerInf (a * (b * q ^ N) * x * q ^ n) q‖ ≤
          (1 + ‖a * b * x‖) * Real.exp (‖a * b * x‖ / (1 - ‖q‖)) := by
        rw [show a * (b * q ^ N) * x * q ^ n = (a * b * x) * q ^ (N + n) by rw [pow_add]; ring]
        exact norm_qPochhammerInf_mul_pow_le hq (a * b * x) (N + n)
      have h4 := norm_inv_qPochhammer_self_le hq n
      dsimp only [C]; gcongr
  have hlim : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammer (b * x) q N * T (b * q ^ N))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q /
        TauCeti.qPochhammerInf x q)) := by
    have hm := (TauCeti.tendsto_qPochhammer hq (b * x)).mul hlimT
    rwa [hT0, mul_div_assoc', mul_comm (TauCeti.qPochhammerInf (b * x) q)] at hm
  exact (tendsto_nhds_unique (tendsto_const_nhds.congr hiter) hlim) ▸
    (summable_norm_qGauss_mul_qPochhammerInf a b hq hx).of_norm.hasSum

/-- Denominator-cleared Heine $q$-Gauss summation theorem (`tsum` form) over any complete normed
field `𝕜`. -/
theorem tsum_qGauss_mul_qPochhammerInf (a b : 𝕜) {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
        TauCeti.qPochhammerInf (a * b * x * q ^ n) q / TauCeti.qPochhammer q q n * x ^ n) =
      TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q /
        TauCeti.qPochhammerInf x q :=
  (hasSum_qGauss_mul_qPochhammerInf a b hq hx).tsum_eq

/-- Heine's $q$-Gauss summation theorem in Bailey-ready form over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$, $\lVert x \rVert < 1$, and $(a b x; q)_\infty \ne 0$,
$\sum_{n = 0}^\infty \frac{(a; q)_n (b; q)_n}{(q; q)_n (a b x; q)_n} x^n =
\frac{(a x; q)_\infty (b x; q)_\infty}{(x; q)_\infty (a b x; q)_\infty}$. -/
theorem tsum_qGauss (a b : 𝕜) {q x : 𝕜} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1)
    (hc : TauCeti.qPochhammerInf (a * b * x) q ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * b * x) q n) * x ^ n) =
      TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (b * x) q /
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (a * b * x) q) := by
  have h := congrArg (· / TauCeti.qPochhammerInf (a * b * x) q)
    (tsum_qGauss_mul_qPochhammerInf a b hq hx)
  rw [← tsum_div_const, div_div] at h; rw [← h]
  refine tsum_congr fun n ↦ ?_
  calc TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * b * x) q n) * x ^ n
      = TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n *
          (TauCeti.qPochhammer (a * b * x) q n)⁻¹ / TauCeti.qPochhammer q q n * x ^ n := by ring
    _ = _ := by rw [← qPochhammerInf_mul_div_self hq hc n]; ring

/-- Heine's $q$-Gauss summation theorem in standard ${}_2\phi_1$ form over any complete normed field
`𝕜`: for $\lVert q \rVert < 1$, $a \ne 0$, $b \ne 0$, $\lVert c / (a b) \rVert < 1$, and
$(c; q)_\infty \ne 0$,
${}_2\phi_1(a, b; c \mid q; c / (a b)) =
\frac{(c / a; q)_\infty (c / b; q)_\infty}{(c; q)_\infty (c / (a b); q)_\infty}$. -/
theorem phi21_qGauss {a b c q : 𝕜} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcab : ‖c / (a * b)‖ < 1) (hc : TauCeti.qPochhammerInf c q ≠ 0) :
    phi21 a b c q (c / (a * b)) =
      TauCeti.qPochhammerInf (c / a) q * TauCeti.qPochhammerInf (c / b) q /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf (c / (a * b)) q) := by
  have habx : a * b * (c / (a * b)) = c := mul_div_cancel₀ c (mul_ne_zero ha hb)
  rw [phi21_eq_tsum]
  have hg := tsum_qGauss a b hq hcab (habx.symm ▸ hc)
  rwa [habx, show a * (c / (a * b)) = c / b by field_simp [ha, hb],
    show b * (c / (a * b)) = c / a by field_simp [ha, hb],
    mul_comm (TauCeti.qPochhammerInf (c / b) q),
    mul_comm (TauCeti.qPochhammerInf (c / (a * b)) q)] at hg

/-- Absolute summability of the 1-parameter confluent $q$-Gauss series for $\lVert q \rVert < 1$
and arbitrary $a, y \in \mathbb{k}$. -/
theorem summable_norm_confluent_qGauss_mul_qPochhammerInf (a y : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer a q n *
        TauCeti.qPochhammerInf (a * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n‖ := by
  let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) * ((1 + ‖a * y‖) * Real.exp (‖a * y‖ / (1 - ‖q‖)))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_euler_qPochhammerInf hq y).mul_left C)
  have h1 := norm_qPochhammer_le_exp a hq n
  have h2 := norm_qPochhammerInf_mul_pow_le hq (a * y) n
  have hrew : ‖(-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer a q n *
        TauCeti.qPochhammerInf (a * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n‖ =
      (‖TauCeti.qPochhammer a q n‖ * ‖TauCeti.qPochhammerInf (a * y * q ^ n) q‖) *
        ‖(-1 : 𝕜) ^ n * q ^ (n.choose 2) * y ^ n / TauCeti.qPochhammer q q n‖ := by
    simp only [norm_div, norm_mul]; ring
  rw [hrew]; dsimp only [C]; gcongr

private lemma confluent_qGauss_step (a y : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer a q n *
        TauCeti.qPochhammerInf (a * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer (a * q) q n *
        TauCeti.qPochhammerInf (a * q * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n := by
  let f : ℕ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer a q n *
    TauCeti.qPochhammerInf (a * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n
  let g : ℕ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer (a * q) q n *
    TauCeti.qPochhammerInf (a * q * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n
  let h : ℕ → 𝕜 := fun n ↦ (1 - a * y * q ^ n) * g n
  have hsf : Summable f := (summable_norm_confluent_qGauss_mul_qPochhammerInf a y hq).of_norm
  have hsg_n := summable_norm_confluent_qGauss_mul_qPochhammerInf (a * q) y hq
  have hsh : Summable h := summable_one_sub_mul_pow_mul hq hsg_n (a * y)
  have hh_eq : ∀ n : ℕ, h n = (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer (a * q) q n *
      TauCeti.qPochhammerInf (a * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n := fun n ↦ by
    dsimp only [h, g]
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (a * y * q ^ n)
    rw [show a * y * q ^ n * q = a * q * y * q ^ n by ring] at hshift
    rw [hshift]; ring
  have hdiff : (∑' n : ℕ, f n) - (∑' n : ℕ, h n) = ∑' m : ℕ, (a * y * q ^ m) * g m := by
    rw [← hsf.tsum_sub hsh, (hsf.sub hsh).tsum_eq_zero_add,
      show f 0 - h 0 = 0 by rw [hh_eq 0]; simp [f], zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [hh_eq (m + 1)]; dsimp only [f, g]
    rw [show a * y * q ^ (m + 1) = a * q * y * q ^ m by rw [pow_succ']; ring,
      choose_two_succ, pow_add q, pow_succ (-1 : 𝕜) m, pow_succ y m,
      TauCeti.qPochhammer_succ q q m, ← pow_succ' q m,
      ← sub_mul, ← sub_div, ← sub_mul, ← mul_sub, qPochhammer_sub_mul_succ]
    field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hq m, one_sub_pow_succ_ne_zero' hq m]
  rw [eq_add_of_sub_eq' hdiff, ← hsh.tsum_add (summable_mul_pow_mul hq hsg_n (a * y))]
  exact tsum_congr fun m ↦ by dsimp only [h]; ring

/-- Denominator-cleared 1-parameter confluent $q$-Gauss summation over any complete normed field
`𝕜`: for $\lVert q \rVert < 1$ and arbitrary $a, y \in \mathbb{k}$,
$\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n}{2}} (a; q)_n (a y q^n; q)_\infty}{(q; q)_n} y^n =
(y; q)_\infty$. -/
theorem tsum_confluent_qGauss_mul_qPochhammerInf (a y : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer a q n *
        TauCeti.qPochhammerInf (a * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n) =
      TauCeti.qPochhammerInf y q := by
  let U : 𝕜 → 𝕜 := fun w ↦ ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer w q n *
    TauCeti.qPochhammerInf (w * y * q ^ n) q / TauCeti.qPochhammer q q n * y ^ n
  have hiter : ∀ N : ℕ, U a = U (a * q ^ N) :=
    eq_mul_pow_of_step (fun w ↦ confluent_qGauss_step w y hq) a
  have hU0 : U 0 = TauCeti.qPochhammerInf y q := by
    rw [← tsum_euler_qPochhammerInf hq y]; refine tsum_congr fun n ↦ by simp; ring
  have hlim : Filter.Tendsto (fun N : ℕ ↦ U (a * q ^ N)) Filter.atTop (nhds (U 0)) := by
    let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) * ((1 + ‖a * y‖) * Real.exp (‖a * y‖ / (1 - ‖q‖)))
    refine tendsto_tsum_of_dominated_convergence
      ((summable_norm_euler_qPochhammerInf hq y).mul_left C)
      (fun n ↦ ?_) (Filter.Eventually.of_forall fun N n ↦ ?_)
    · have h2 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (a * q ^ N * y * q ^ n) q)
          Filter.atTop (nhds 1) :=
        (tendsto_qPochhammerInf_mul_pow_one (a * y * q ^ n) hq).congr fun N ↦ by ring_nf
      simpa only [TauCeti.qPochhammer_zero_left, zero_mul, TauCeti.qPochhammerInf_zero_left,
        mul_one] using
        (((tendsto_const_nhds.mul (tendsto_qPochhammer_mul_pow_one a hq n)).mul h2).div_const
          _).mul_const (y ^ n)
    · have h1 := norm_qPochhammer_mul_pow_le hq a N n
      have h2 : ‖TauCeti.qPochhammerInf (a * q ^ N * y * q ^ n) q‖ ≤
          (1 + ‖a * y‖) * Real.exp (‖a * y‖ / (1 - ‖q‖)) := by
        rw [show a * q ^ N * y * q ^ n = (a * y) * q ^ (N + n) by rw [pow_add]; ring]
        exact norm_qPochhammerInf_mul_pow_le hq (a * y) (N + n)
      have hrew : ‖(-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer (a * q ^ N) q n *
            TauCeti.qPochhammerInf (a * q ^ N * y * q ^ n) q /
              TauCeti.qPochhammer q q n * y ^ n‖ =
          (‖TauCeti.qPochhammer (a * q ^ N) q n‖ *
            ‖TauCeti.qPochhammerInf (a * q ^ N * y * q ^ n) q‖) *
            ‖(-1 : 𝕜) ^ n * q ^ (n.choose 2) * y ^ n / TauCeti.qPochhammer q q n‖ := by
        simp only [norm_div, norm_mul]; ring
      rw [hrew]; dsimp only [C]; gcongr
  rw [← hU0]; exact tendsto_nhds_unique (tendsto_const_nhds.congr hiter) hlim

/-- Standard 1-parameter confluent $q$-Gauss summation over any complete normed field `𝕜`:
for $\lVert q \rVert < 1$ and $(a y; q)_\infty \ne 0$,
$\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n}{2}} (a; q)_n}{(q; q)_n (a y; q)_n} y^n =
\frac{(y; q)_\infty}{(a y; q)_\infty}$. -/
theorem tsum_confluent_qGauss (a y : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hay : TauCeti.qPochhammerInf (a * y) q ≠ 0) :
    (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer a q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * y) q n) * y ^ n) =
      TauCeti.qPochhammerInf y q / TauCeti.qPochhammerInf (a * y) q := by
  have h := congrArg (· / TauCeti.qPochhammerInf (a * y) q)
    (tsum_confluent_qGauss_mul_qPochhammerInf a y hq)
  rw [← tsum_div_const] at h; rw [← h]
  refine tsum_congr fun n ↦ ?_
  calc (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer a q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * y) q n) * y ^ n
      = (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer a q n *
          (TauCeti.qPochhammer (a * y) q n)⁻¹ / TauCeti.qPochhammer q q n * y ^ n := by ring
    _ = _ := by rw [← qPochhammerInf_mul_div_self hq hay n]; ring

/-- Absolute summability of the denominator-cleared Euler--Durfee series for $\lVert q \rVert < 1$
and arbitrary $z \in \mathbb{k}$. -/
theorem summable_norm_durfee_mul_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦
      ‖q ^ (k * (k - 1)) * z ^ k * TauCeti.qPochhammerInf (z * q ^ k) q /
        TauCeti.qPochhammer q q k‖ := by
  let C : ℝ := (1 + ‖z‖) * Real.exp (‖z‖ / (1 - ‖q‖))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_euler_qPochhammerInf hq z).mul_left C)
  have h1 := norm_qPochhammerInf_mul_pow_le hq z k
  have hqpow := norm_pow_mul_pred_le_choose_two hq k
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc ‖q‖ ^ (k * (k - 1)) * ‖z‖ ^ k * ‖TauCeti.qPochhammerInf (z * q ^ k) q‖ /
          ‖TauCeti.qPochhammer q q k‖
      ≤ ‖q‖ ^ k.choose 2 * ‖z‖ ^ k * C / ‖TauCeti.qPochhammer q q k‖ := by dsimp only [C]; gcongr
    _ = C * (‖q‖ ^ k.choose 2 * ‖z‖ ^ k / ‖TauCeti.qPochhammer q q k‖) := by ring

private lemma durfee_mul_qPochhammerInf_step {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    (∑' k : ℕ, q ^ (k * (k - 1)) * z ^ k * TauCeti.qPochhammerInf (z * q ^ k) q /
        TauCeti.qPochhammer q q k) =
      ∑' k : ℕ, q ^ (k * (k - 1)) * (z * q) ^ k * TauCeti.qPochhammerInf (z * q * q ^ k) q /
        TauCeti.qPochhammer q q k := by
  let v : ℕ → 𝕜 := fun k ↦ q ^ (k * (k - 1)) * z ^ k *
    TauCeti.qPochhammerInf (z * q ^ k) q / TauCeti.qPochhammer q q k
  let g : ℕ → 𝕜 := fun k ↦ q ^ (k * (k - 1)) * (z * q) ^ k *
    TauCeti.qPochhammerInf (z * q * q ^ k) q / TauCeti.qPochhammer q q k
  let h : ℕ → 𝕜 := fun k ↦ (1 - z * q ^ k) * g k
  have hsv : Summable v := (summable_norm_durfee_mul_qPochhammerInf hq z).of_norm
  have hsg_n := summable_norm_durfee_mul_qPochhammerInf hq (z * q)
  have hsh : Summable h := summable_one_sub_mul_pow_mul hq hsg_n z
  have hh_eq : ∀ k : ℕ, h k = q ^ k * v k := fun k ↦ by
    dsimp only [h, g, v]
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (z * q ^ k)
    rw [show z * q ^ k * q = z * q * q ^ k by ring] at hshift
    rw [hshift, mul_pow]; ring
  have hdiff : (∑' k : ℕ, v k) - (∑' k : ℕ, h k) = ∑' m : ℕ, (z * q ^ m) * g m := by
    rw [← hsv.tsum_sub hsh, (hsv.sub hsh).tsum_eq_zero_add,
      show v 0 - h 0 = 0 by rw [hh_eq 0]; simp, zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [hh_eq (m + 1)]; dsimp only [v, g]
    have hexp : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by cases m <;> simp; ring
    rw [hexp, pow_add q, two_mul, pow_add q, pow_succ z m, mul_pow,
      show z * q ^ (m + 1) = z * q * q ^ m by rw [pow_succ']; ring,
      TauCeti.qPochhammer_succ q q m, ← pow_succ' q m]
    field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hq m, one_sub_pow_succ_ne_zero' hq m]
  rw [eq_add_of_sub_eq' hdiff, ← hsh.tsum_add (summable_mul_pow_mul hq hsg_n z)]
  exact tsum_congr fun m ↦ by dsimp only [h]; ring

/-- Denominator-cleared Euler--Durfee identity over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and arbitrary $z \in \mathbb{k}$,
$\sum_{k = 0}^\infty \frac{q^{k(k - 1)} z^k (z q^k; q)_\infty}{(q; q)_k} = 1$. -/
theorem tsum_durfee_mul_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    (∑' k : ℕ, q ^ (k * (k - 1)) * z ^ k * TauCeti.qPochhammerInf (z * q ^ k) q /
        TauCeti.qPochhammer q q k) = 1 := by
  let V : 𝕜 → 𝕜 := fun w ↦ ∑' k : ℕ, q ^ (k * (k - 1)) * w ^ k *
    TauCeti.qPochhammerInf (w * q ^ k) q / TauCeti.qPochhammer q q k
  have hiter : ∀ N : ℕ, V z = V (z * q ^ N) :=
    eq_mul_pow_of_step (fun w ↦ durfee_mul_qPochhammerInf_step hq w) z
  have hV0 : V 0 = 1 := by
    dsimp only [V]; rw [tsum_eq_single 0]
    · simp
    · intro k hk; rw [zero_pow hk, mul_zero, zero_mul, zero_div]
  have hlim : Filter.Tendsto (fun N : ℕ ↦ V (z * q ^ N)) Filter.atTop (nhds (V 0)) := by
    let C : ℝ := (1 + ‖z‖) * Real.exp (‖z‖ / (1 - ‖q‖))
    refine tendsto_tsum_of_dominated_convergence
      ((summable_norm_euler_qPochhammerInf hq z).mul_left C)
      (fun k ↦ ?_) (Filter.Eventually.of_forall fun N k ↦ ?_)
    · have harg : Filter.Tendsto (fun N : ℕ ↦ z * q ^ N) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
      have h2 : Filter.Tendsto (fun N : ℕ ↦ TauCeti.qPochhammerInf (z * q ^ N * q ^ k) q)
          Filter.atTop (nhds 1) :=
        (tendsto_qPochhammerInf_mul_pow_one (z * q ^ k) hq).congr fun N ↦ by ring_nf
      simpa only [zero_mul, TauCeti.qPochhammerInf_zero_left] using
        ((tendsto_const_nhds.mul (harg.pow k)).mul h2).div_const _
    · have h1 : ‖TauCeti.qPochhammerInf (z * q ^ N * q ^ k) q‖ ≤ C := by
        rw [show z * q ^ N * q ^ k = z * q ^ (N + k) by rw [pow_add]; ring]
        exact norm_qPochhammerInf_mul_pow_le hq z (N + k)
      have hqpow := norm_pow_mul_pred_le_choose_two hq k
      have hzk : ‖z * q ^ N‖ ^ k ≤ ‖z‖ ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_mul_pow_le hq z N) k
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc ‖q‖ ^ (k * (k - 1)) * (‖z‖ * ‖q‖ ^ N) ^ k *
              ‖TauCeti.qPochhammerInf (z * q ^ N * q ^ k) q‖ / ‖TauCeti.qPochhammer q q k‖
          = ‖q‖ ^ (k * (k - 1)) * ‖z * q ^ N‖ ^ k *
              ‖TauCeti.qPochhammerInf (z * q ^ N * q ^ k) q‖ / ‖TauCeti.qPochhammer q q k‖ := by
            rw [norm_mul, norm_pow]
        _ ≤ ‖q‖ ^ k.choose 2 * ‖z‖ ^ k * C / ‖TauCeti.qPochhammer q q k‖ := by gcongr
        _ = C * (‖q‖ ^ k.choose 2 * ‖z‖ ^ k / ‖TauCeti.qPochhammer q q k‖) := by ring
  rw [← hV0]; exact tendsto_nhds_unique (tendsto_const_nhds.congr hiter) hlim

/-- Euler--Durfee identity over any complete normed field `𝕜`: for $\lVert q \rVert < 1$ and
$(z; q)_\infty \ne 0$,
$\sum_{k = 0}^\infty \frac{q^{k(k - 1)} z^k}{(q; q)_k (z; q)_k} = \frac{1}{(z; q)_\infty}$. -/
theorem tsum_durfee {q z : 𝕜} (hq : ‖q‖ < 1) (hz : TauCeti.qPochhammerInf z q ≠ 0) :
    (∑' k : ℕ, q ^ (k * (k - 1)) * z ^ k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer z q k)) =
      1 / TauCeti.qPochhammerInf z q := by
  have h := congrArg (· / TauCeti.qPochhammerInf z q) (tsum_durfee_mul_qPochhammerInf hq z)
  rw [← tsum_div_const] at h; rw [← h]
  refine tsum_congr fun k ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq z k
  rw [hfac]; field_simp [right_ne_zero_of_mul (hfac ▸ hz)]

/-- Basic hypergeometric ${}_0\phi_1$ form of the Euler--Durfee identity: for $\lVert q \rVert < 1$
and $(z; q)_\infty \ne 0$, ${}_0\phi_1(-; z \mid q; z) = 1 / (z; q)_\infty$. -/
theorem phi01_self {q z : 𝕜} (hq : ‖q‖ < 1) (hz : TauCeti.qPochhammerInf z q ≠ 0) :
    phi01 z q z = 1 / TauCeti.qPochhammerInf z q := by
  rw [phi01_eq_tsum, ← tsum_durfee hq hz]; exact tsum_congr fun k ↦ by ring

/-! ### Jacobi triple product identity and Euler's pentagonal number theorem -/

private def jtpEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun | (Int.ofNat r, k) => (r + k, k) | (Int.negSucc r, k) => (k, r + 1 + k)
  invFun | (m, k) => if k ≤ m then (↑(m - k), k) else (Int.negSucc (k - m - 1), m)
  left_inv := by
    rintro ⟨r | r, k⟩ <;> dsimp only
    · simp
    · simp [show ¬ (r + 1 + k ≤ k) by omega]
  right_inv := by
    rintro ⟨m, k⟩; dsimp only; split_ifs with h <;> dsimp only
    · exact Prod.ext (Nat.sub_add_cancel h) rfl
    · exact Prod.ext rfl (by omega)

private lemma int_mul_pred_div_two_ofNat (r : ℕ) :
    ((r : ℤ) * ((r : ℤ) - 1) / 2) = ((r.choose 2 : ℕ) : ℤ) := by
  rw [Nat.choose_two_right]; cases r <;> simp

private lemma int_mul_pred_div_two_negSucc (r : ℕ) :
    ((Int.negSucc r) * ((Int.negSucc r) - 1) / 2) =
      (((r + 1).choose 2 + (r + 1) : ℕ) : ℤ) := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Int.negSucc_eq]
  have h1 : (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) - 1) = ((r + 1) * (r + 2) : ℕ) := by push_cast; ring
  rw [h1, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]; congr 1
  rw [show (r + 1) * (r + 2) = (r + 1) * r + 2 * (r + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

omit [CompleteSpace 𝕜] in
private lemma neg_one_zpow_negSucc (r : ℕ) : (-1 : 𝕜) ^ (Int.negSucc r) = (-1 : 𝕜) ^ (r + 1) := by
  rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma choose_two_add (r k : ℕ) :
    (r + k).choose 2 + k.choose 2 + k = r.choose 2 + (k * (k - 1) + (r + 1) * k) := by
  have h (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  cases k with
  | zero => simp
  | succ k =>
    have h2 : 2 * ((r + (k + 1)).choose 2 + (k + 1).choose 2 + (k + 1)) =
        2 * (r.choose 2 + ((k + 1) * k + (r + 1) * (k + 1))) := by
      have hr := h r
      have hk := h (k + 1); rw [Nat.add_sub_cancel] at hk
      have hrk := h (r + (k + 1))
      rw [show r + (k + 1) - 1 = r + k by omega] at hrk
      cases r with
      | zero => simp at hrk ⊢; linarith
      | succ r => rw [Nat.add_sub_cancel] at hr; linarith
    simpa only [Nat.add_sub_cancel] using Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2

private lemma jtp_inner_sum_nat {q w₁ w₂ : 𝕜} (hq : ‖q‖ < 1) (hw : w₁ * w₂ = q) (r : ℕ) :
    (∑' k : ℕ, ((-1 : 𝕜) ^ (r + k) * q ^ ((r + k).choose 2) * w₁ ^ (r + k) /
          TauCeti.qPochhammer q q (r + k)) *
        ((-1 : 𝕜) ^ k * q ^ (k.choose 2) * w₂ ^ k / TauCeti.qPochhammer q q k)) =
      (-1 : 𝕜) ^ r * q ^ (r.choose 2) * w₁ ^ r / TauCeti.qPochhammerInf q q := by
  have hqr_inf : TauCeti.qPochhammerInf (q ^ (r + 1)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero r))
  have hterm :
      (fun k : ℕ ↦ ((-1 : 𝕜) ^ (r + k) * q ^ ((r + k).choose 2) * w₁ ^ (r + k) /
            TauCeti.qPochhammer q q (r + k)) *
          ((-1 : 𝕜) ^ k * q ^ (k.choose 2) * w₂ ^ k / TauCeti.qPochhammer q q k)) =
        fun k : ℕ ↦ ((-1 : 𝕜) ^ r * q ^ (r.choose 2) * w₁ ^ r / TauCeti.qPochhammer q q r) *
          (q ^ (k * (k - 1)) * (q ^ (r + 1)) ^ k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (r + 1)) q k)) :=
      funext fun k ↦ by
    have hqr := TauCeti.qPochhammer_add q q r k; rw [← pow_succ' q r] at hqr
    have hsign : (-1 : 𝕜) ^ (r + k) * (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ r := by
      rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    have hqk := qPochhammer_self_ne_zero_of_norm_lt_one hq k
    have hqr_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq r
    have hqrk_ne : TauCeti.qPochhammer (q ^ (r + 1)) q k ≠ 0 :=
      right_ne_zero_of_mul (hqr ▸ qPochhammer_self_ne_zero_of_norm_lt_one hq (r + k))
    have hww : w₁ ^ (r + k) * w₂ ^ k = w₁ ^ r * q ^ k := by rw [pow_add, mul_assoc, ← mul_pow, hw]
    have hqp : q ^ (r + k).choose 2 * q ^ k.choose 2 * q ^ k =
        q ^ r.choose 2 * q ^ (k * (k - 1) + (r + 1) * k) := by
      rw [← pow_add, ← pow_add, choose_two_add r k, pow_add]
    rw [hqr, ← pow_mul q (r + 1) k]
    field_simp [hqk, hqr_ne, hqrk_ne]
    calc (-1 : 𝕜) ^ (r + k) * q ^ (r + k).choose 2 * w₁ ^ (r + k) *
          (-1 : 𝕜) ^ k * q ^ k.choose 2 * w₂ ^ k
        = ((-1 : 𝕜) ^ (r + k) * (-1 : 𝕜) ^ k) * (q ^ (r + k).choose 2 * q ^ k.choose 2) *
            (w₁ ^ (r + k) * w₂ ^ k) := by ring
      _ = (-1 : 𝕜) ^ r * w₁ ^ r * (q ^ (r + k).choose 2 * q ^ k.choose 2 * q ^ k) := by
            rw [hsign, hww]; ring
      _ = (-1 : 𝕜) ^ r * w₁ ^ r * (q ^ r.choose 2 * q ^ (k * (k - 1) + (r + 1) * k)) := by
            rw [hqp]
      _ = _ := by rw [pow_add]; ring
  rw [hterm, tsum_mul_left, tsum_durfee hq hqr_inf]
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q r; rw [← pow_succ' q r] at hfac
  rw [hfac]; field_simp [qPochhammer_self_ne_zero_of_norm_lt_one hq r, hqr_inf]

/-- Absolute summability of the bilateral Jacobi triple product series
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n(n - 1)/2} z^n$ for $\lVert q \rVert < 1$ and $z \ne 0$. -/
theorem summable_norm_jacobi_triple_product {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℤ ↦ ‖(-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n‖ := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_norm_pow_choose_two_mul_pow hq z).congr fun r ↦ ?_, ?_⟩
  · rw [int_mul_pred_div_two_ofNat, zpow_natCast, zpow_natCast, zpow_natCast, norm_mul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow]
  · rw [← summable_nat_add_iff 1]
    refine ((summable_norm_pow_choose_two_mul_pow hq (q / z)).comp_injective
      Nat.succ_injective).congr fun r ↦ ?_
    dsimp only [Function.comp_apply]
    have hneg : -((r + 1 : ℕ) : ℤ) = Int.negSucc r := rfl
    rw [hneg, int_mul_pred_div_two_negSucc, neg_one_zpow_negSucc, zpow_natCast, Int.negSucc_eq,
      zpow_neg, ← Nat.cast_succ, zpow_natCast, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_pow, norm_inv, norm_pow, norm_div, div_pow, pow_add]
    field_simp [norm_ne_zero_iff.mpr hz]

/-- Jacobi triple product identity (`HasSum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $z \ne 0$,
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n(n - 1)/2} z^n =
(q; q)_\infty (z; q)_\infty (q / z; q)_\infty$. -/
theorem hasSum_jacobi_triple_product {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n)
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (q / z) q) := by
  let e : 𝕜 → ℕ → 𝕜 := fun w k ↦
    (-1 : 𝕜) ^ k * q ^ (k.choose 2) * w ^ k / TauCeti.qPochhammer q q k
  let P : ℕ × ℕ → 𝕜 := fun p ↦ e z p.1 * e (q / z) p.2
  have hP_sum : Summable P :=
    summable_mul_of_summable_norm (summable_norm_euler_qPochhammerInf hq z)
      (summable_norm_euler_qPochhammerInf hq (q / z))
  have hprod : TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q =
      ∑' p : ℕ × ℕ, P p := by
    rw [← tsum_euler_qPochhammerInf hq z, ← tsum_euler_qPochhammerInf hq (q / z)]
    exact tsum_mul_tsum_of_summable_norm (summable_norm_euler_qPochhammerInf hq z)
      (summable_norm_euler_qPochhammerInf hq (q / z))
  have hinner : ∀ n : ℤ, (∑' k : ℕ, P (jtpEquiv (n, k))) =
      (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n / TauCeti.qPochhammerInf q q := by
    rintro (r | r)
    · simpa only [P, e, jtpEquiv, Equiv.coe_fn_mk, Int.ofNat_eq_natCast,
        int_mul_pred_div_two_ofNat, zpow_natCast] using
        jtp_inner_sum_nat hq (mul_div_cancel₀ q hz) r
    · have hcomm : (fun k : ℕ ↦ P (jtpEquiv (Int.negSucc r, k))) = fun k : ℕ ↦
          e (q / z) (r + 1 + k) * e z k := funext fun k ↦ mul_comm _ _
      rw [hcomm, jtp_inner_sum_nat hq (div_mul_cancel₀ q hz) (r + 1),
        int_mul_pred_div_two_negSucc, neg_one_zpow_negSucc, zpow_natCast, Int.negSucc_eq,
        zpow_neg, ← Nat.cast_succ, zpow_natCast, Nat.succ_eq_add_one, div_pow, pow_add q]
      ring
  have hsum_eq : TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q =
      (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n) / TauCeti.qPochhammerInf q q := by
    calc TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q
        = ∑' p : ℕ × ℕ, P p := hprod
      _ = ∑' p : ℤ × ℕ, P (jtpEquiv p) := (jtpEquiv.tsum_eq P).symm
      _ = ∑' n : ℤ, ∑' k : ℕ, P (jtpEquiv (n, k)) := (jtpEquiv.summable_iff.mpr hP_sum).tsum_prod
      _ = ∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n / TauCeti.qPochhammerInf q q :=
          tsum_congr hinner
      _ = (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n) / TauCeti.qPochhammerInf q q :=
          tsum_div_const
  have hts : (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (q / z) q := by
    rw [eq_div_iff (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)] at hsum_eq
    linear_combination -hsum_eq
  exact hts ▸ (summable_norm_jacobi_triple_product hq hz).of_norm.hasSum

/-- Jacobi triple product identity (`tsum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $z \ne 0$,
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n(n - 1)/2} z^n =
(q; q)_\infty (z; q)_\infty (q / z; q)_\infty$. -/
theorem tsum_jacobi_triple_product {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf z q *
        TauCeti.qPochhammerInf (q / z) q :=
  (hasSum_jacobi_triple_product hq hz).tsum_eq

/-- Positive-sign Jacobi triple product identity over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $z \ne 0$,
$\sum_{n \in \mathbb{Z}} q^{n(n - 1)/2} z^n =
(q; q)_\infty (-z; q)_\infty (-q / z; q)_\infty$. -/
theorem tsum_jacobi_triple_product_pos {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' n : ℤ, q ^ (n * (n - 1) / 2) * z ^ n) =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-z) q *
        TauCeti.qPochhammerInf (-q / z) q := by
  have h := tsum_jacobi_triple_product hq (neg_ne_zero.mpr hz)
  rw [div_neg, ← neg_div] at h; rw [← h]
  refine tsum_congr fun n ↦ ?_
  have hsq : (-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two, neg_mul_neg,
      one_mul, one_zpow]
  rw [neg_eq_neg_one_mul z, mul_zpow]
  calc q ^ (n * (n - 1) / 2) * z ^ n
      = ((-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n) * q ^ (n * (n - 1) / 2) * z ^ n := by rw [hsq, one_mul]
    _ = (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * ((-1 : 𝕜) ^ n * z ^ n) := by ring

/-- Euler's pentagonal number theorem over any complete normed field `𝕜`: for $\lVert q \rVert < 1$,
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n - 1)/2} = (q; q)_\infty$. -/
theorem tsum_pentagonal_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2)) = TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0; rw [TauCeti.qPochhammerInf_zero_right, sub_zero, tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn
      have hpos : 0 < n * (3 * n - 1) / 2 := by
        have : 2 ≤ n * (3 * n - 1) := by rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
        omega
      rw [zero_zpow _ hpos.ne', mul_zero]
  · have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hjtp := tsum_jacobi_triple_product hq3 hq0
    have hcube := qPochhammerInf_eq_mul_cube q hq
    rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at hcube
    rw [show q ^ 3 / q = q ^ 2 by field_simp [hq0]] at hjtp
    rw [hcube]
    calc (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2))
        = ∑' n : ℤ, (-1 : 𝕜) ^ n * (q ^ 3) ^ (n * (n - 1) / 2) * q ^ n := by
          refine tsum_congr fun n ↦ ?_
          have hexp : 3 * (n * (n - 1) / 2) + n = n * (3 * n - 1) / 2 := by
            obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
            rw [show n * (n - 1) / 2 = m by omega,
              show n * (3 * n - 1) = 2 * (3 * m + n) by linear_combination 3 * hm,
              Int.mul_ediv_cancel_left _ (by norm_num)]
          rw [mul_assoc, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, hexp]
      _ = TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * TauCeti.qPochhammerInf q (q ^ 3) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 3) := hjtp
      _ = _ := by ring

end AnalyticQSeries

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete convergent witness for Heine's $q$-Gauss summation theorem on $\mathbb{C}$ at
$(a, b, q, x) = (1 / 4, 1 / 4, 1 / 2, 1 / 2)$ together with nonvanishing of its sum. -/
theorem hasSum_qGauss_witness :
    HasSum
      (fun n : ℕ ↦ TauCeti.qPochhammer (1 / 4 : ℂ) (1 / 2) n *
        TauCeti.qPochhammer (1 / 4) (1 / 2) n *
        TauCeti.qPochhammerInf ((1 / 4) * (1 / 4) * (1 / 2) * (1 / 2) ^ n) (1 / 2) /
        TauCeti.qPochhammer (1 / 2) (1 / 2) n * (1 / 2) ^ n)
      (TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) * TauCeti.qPochhammerInf (1 / 8) (1 / 2) /
        TauCeti.qPochhammerInf (1 / 2) (1 / 2)) ∧
      TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) * TauCeti.qPochhammerInf (1 / 8) (1 / 2) /
        TauCeti.qPochhammerInf (1 / 2) (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h18 : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  have h := hasSum_qGauss_mul_qPochhammerInf (1 / 4 : ℂ) (1 / 4) hq hq
  rw [show (1 / 4 : ℂ) * (1 / 2) = 1 / 8 by norm_num] at h
  exact ⟨h, div_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq h18)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq h18))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)⟩

/-- Concrete non-vacuity witness for the Jacobi triple product identity on $\mathbb{C}$ at
$(q, z) = (1 / 2, -1 / 2)$ together with nonvanishing of its sum. -/
theorem tsum_jacobi_triple_product_witness :
    (∑' n : ℤ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n - 1) / 2) * (-1 / 2 : ℂ) ^ n) =
      TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) * TauCeti.qPochhammerInf (-1 / 2) (1 / 2) *
        TauCeti.qPochhammerInf (-1) (1 / 2) ∧
      (∑' n : ℤ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n * (n - 1) / 2) * (-1 / 2 : ℂ) ^ n) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hneg : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have heq := tsum_jacobi_triple_product hq (by norm_num : (-1 / 2 : ℂ) ≠ 0)
  rw [show (1 / 2 : ℂ) / (-1 / 2) = -1 by norm_num] at heq
  refine ⟨heq, heq ▸ mul_ne_zero (mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hneg)) ?_⟩
  refine TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ ?_
  cases k with
  | zero => norm_num at hk
  | succ k =>
    have hlt : ‖(-1 : ℂ) * (1 / 2 : ℂ) ^ (k + 1)‖ < 1 := by
      rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero k)
    rw [hk, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Concrete non-vacuity witness for Euler's pentagonal number theorem at $q = 1 / 2$ on
$\mathbb{R}$. -/
theorem tsum_pentagonal_one_half_ne_zero :
    (∑' n : ℤ, (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n * (3 * n - 1) / 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  rw [tsum_pentagonal_eq_qPochhammerInf hq]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

end Witnesses

end QCalculus
