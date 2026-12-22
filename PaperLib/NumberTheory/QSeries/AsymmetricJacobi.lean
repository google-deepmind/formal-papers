module

public import PaperLib.Analysis.QCalculus.QuintupleProduct
public import PaperLib.NumberTheory.QSeries.ZBinomial
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.NumberTheory.LegendreSymbol.Eisenstein
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Tactic.FieldSimp

/-!
# Asymmetric Finite Jacobi Triple Product, Quintuple Product, and Modulo-$3$ Sums

This module develops asymmetric finite $q$-binomial forms of the Jacobi triple product identity,
together with analytic bilateral $q$-quadratic and quintuple-product summation identities and
modulo-$3$ Legendre-symbol series splittings (cf. G. E. Andrews, *The Theory of Partitions*,
Addison--Wesley, 1976; G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Cambridge
Univ. Press, 2004).

1. **Finite asymmetric Jacobi triple product**: algebraic evaluations of
   $\prod_{i = 0}^{L - 1} (1 + x q^{2 i + 1})$ and $(-x q; q^2)_L$ in terms of Gaussian
   $q$-binomial coefficients $\binom{L}{i}_{q^2}$, extended to the two-parameter bilateral sums
   $\sum_{i = -n}^{m} q^{i^2} x^i \binom{n + m}{n + i}_{q^2} = (-q / x; q^2)_n (-q x; q^2)_m$,
   the dual reflected form over $[-m, n]$, and arbitrary superset `Finset.Icc a b` intervals.
2. **Analytic bilateral quadratic series and quintuple product forms**: summability, `HasSum`,
   and `tsum` evaluations of $\sum_{i \in \mathbb{Z}} q^{i^2} x^i$ on $\lVert q \rVert < 1$,
   the combined $(1 + x q^k)$ form of Watson's quintuple product identity, and the ordered
   five-factor $q$-Pochhammer expansion of `QCalculus.quintupleProduct`.
3. **Modulo-$3$ series splitting and Legendre character sums**: `Equiv`-based decomposition of
   any summable $\mathbb{Z}$-indexed series into the residue classes $3k - s$, $3k + 1 - s$,
   and $-3k - 1 - s$, and the weighted character sum
   $\sum_{j \in \mathbb{Z}} \left(\frac{j + s}{3}\right) f(j)$.

## Main declarations

* `QAnalogue.prod_one_add_mul_sq_pow`, `QAnalogue.qPochhammer_neg_mul_eq_sum_qBinom`:
  finite Gauss $q$-binomial expansions at base $q^2$.
* `QAnalogue.sum_zBinom_sq_mul_zpow_eq_qPochhammer`,
  `QAnalogue.sum_zBinom_sq_mul_zpow_sub_eq_qPochhammer`,
  `QAnalogue.sum_Icc_zBinom_sq_mul_zpow_eq_qPochhammer`,
  `QAnalogue.sum_Icc_zBinom_sq_mul_zpow_sub_eq_qPochhammer`:
  asymmetric finite Jacobi triple product identities over any field `K`.
* `QCalculus.summable_sq_mul_zpow`, `QCalculus.hasSum_sq_mul_zpow`,
  `QCalculus.tsum_sq_mul_zpow_eq_qPochhammerInf`:
  bilateral quadratic-exponent Jacobi triple product series.
* `QCalculus.hasSum_quintuple_product_one_add`, `QCalculus.tsum_quintuple_product_one_add`,
  `QCalculus.quintupleProduct_eq_prod_five`:
  combined $(1 + x q^k)$ quintuple-product identity and five-factor ordering.
* `QCalculus.tsum_int_split_mod_three`, `QCalculus.tsum_legendreSym_three_mul`:
  shifted modulo-$3$ splitting and Legendre-symbol weighted sum over $\mathbb{Z}$.

## References

* Alexander Berkovich, *On the q-binomial identities involving the Legendre symbol modulo 3*,
  arXiv:2302.06017 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace QAnalogue

/-! ### Finite $q$-binomial expansions and asymmetric Jacobi triple product -/

section FiniteAsymmetricJacobi

private lemma two_mul_mul_pred_div_two_add (i : ℕ) : 2 * (i * (i - 1) / 2) + i = i ^ 2 := by
  have hmul : 2 * (i * (i - 1) / 2) = i * (i - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self i))
  rw [hmul, sq]
  cases i with
  | zero => rfl
  | succ k => rw [Nat.add_sub_cancel]; ring

/-- Finite Gauss $q$-binomial expansion at base $q^2$ over any commutative semiring `R`:
$\prod_{i = 0}^{L - 1} (1 + x q^{2i + 1}) =
\sum_{i = 0}^L q^{i^2} x^i \binom{L}{i}_{q^2}$. -/
theorem prod_one_add_mul_sq_pow {R : Type*} [CommSemiring R] (q x : R) (L : ℕ) :
    ∏ i ∈ Finset.range L, (1 + x * q ^ (2 * i + 1)) =
      ∑ i ∈ Finset.range (L + 1), q ^ (i ^ 2) * x ^ i * qBinom (q ^ 2) L i := by
  have h := prod_one_add_mul_pow (q ^ 2) (x * q) L
  have hlhs : ∏ i ∈ Finset.range L, (1 + x * q ^ (2 * i + 1)) =
      ∏ i ∈ Finset.range L, (1 + x * q * (q ^ 2) ^ i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, mul_assoc, ← pow_succ']
  have hrhs : ∑ i ∈ Finset.range (L + 1), qBinom (q ^ 2) L i * (q ^ 2) ^ (i * (i - 1) / 2) *
        (x * q) ^ i =
      ∑ i ∈ Finset.range (L + 1), q ^ (i ^ 2) * x ^ i * qBinom (q ^ 2) L i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, mul_pow]
    calc
      qBinom (q ^ 2) L i * q ^ (2 * (i * (i - 1) / 2)) * (x ^ i * q ^ i)
        = q ^ (2 * (i * (i - 1) / 2) + i) * x ^ i * qBinom (q ^ 2) L i := by
          rw [pow_add]; ring
      _ = q ^ (i ^ 2) * x ^ i * qBinom (q ^ 2) L i := by
          rw [two_mul_mul_pred_div_two_add]
  exact hlhs.trans (h.trans hrhs)

/-- Finite $q$-Pochhammer expansion at base $q^2$ over any commutative ring `R`:
$(-x q; q^2)_L = \sum_{i = 0}^L q^{i^2} x^i \binom{L}{i}_{q^2}$. -/
theorem qPochhammer_neg_mul_eq_sum_qBinom {R : Type*} [CommRing R] (q x : R) (L : ℕ) :
    TauCeti.qPochhammer (-x * q) (q ^ 2) L =
      ∑ i ∈ Finset.range (L + 1), q ^ (i ^ 2) * x ^ i * qBinom (q ^ 2) L i := by
  rw [TauCeti.qPochhammer_def, ← prod_one_add_mul_sq_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← pow_succ']

private lemma zpow_sq_add_two_mul_zpow {K : Type*} [Field K] (q : K) (n : ℕ) {i : ℤ}
    (hi : -((n + 1 : ℕ) : ℤ) ≤ i) :
    q ^ (2 * n + 1) * q ^ ((i + 1) ^ 2) =
      q ^ (i ^ 2) * (q ^ 2) ^ ((n + 1 : ℤ) + i).toNat := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_pow (by omega), zero_mul]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [zpow_zero, one_mul, zero_pow (by omega)]
    · have hisq : i ^ 2 ≠ 0 := pow_ne_zero 2 hi0
      rw [zero_zpow _ hisq, zero_mul]
  · have hk : (((n + 1 : ℤ) + i).toNat : ℤ) = (n + 1 : ℤ) + i := by omega
    rw [← zpow_natCast q (2 * n + 1), ← zpow_add₀ hq0, ← zpow_natCast (q ^ 2),
      ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, hk]
    congr 1
    push_cast
    ring

/-- **Asymmetric finite Jacobi triple product identity** over any field `K`: for $q, x \in K$
with $x \ne 0$ and $n, m \in \mathbb{N}$,
$\sum_{i = -n}^m q^{i^2} x^i \binom{n + m}{n + i}_{q^2} = (-q / x; q^2)_n (-q x; q^2)_m$. -/
theorem sum_zBinom_sq_mul_zpow_eq_qPochhammer {K : Type*} [Field K] (q : K) {x : K}
    (hx : x ≠ 0) (n m : ℕ) :
    ∑ i ∈ Finset.Icc (-(n : ℤ)) m,
        q ^ (i ^ 2) * x ^ i * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + i) =
      TauCeti.qPochhammer (-q / x) (q ^ 2) n * TauCeti.qPochhammer (-q * x) (q ^ 2) m := by
  induction n with
  | zero =>
    rw [TauCeti.qPochhammer_zero, one_mul, neg_mul, show -(q * x) = -x * q by ring,
      qPochhammer_neg_mul_eq_sum_qBinom]
    refine Finset.sum_nbij' (fun i ↦ i.toNat) (fun k ↦ (k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro k _; exact Int.toNat_natCast k
    · intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      simp only [Nat.cast_zero, zero_add, Int.toNat_natCast, zBinom_natCast]
      rw [show ((k : ℤ) ^ 2) = ((k ^ 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, zpow_natCast]
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ, mul_right_comm, ← ih, sub_eq_add_neg, mul_add, mul_one]
    set S₁ : K := ∑ i ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) m,
      q ^ (i ^ 2) * x ^ i * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + i)
    set S₂ : K := ∑ i ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) m,
      q ^ (i ^ 2) * x ^ i * ((q ^ 2) ^ ((n + 1 : ℤ) + i).toNat *
        zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n + 1 : ℤ) + i))
    have hS₁ : ∑ i ∈ Finset.Icc (-(n : ℤ)) m,
        q ^ (i ^ 2) * x ^ i * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + i) = S₁ := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun i hi hni ↦ ?_
      rw [Finset.mem_Icc] at hi hni
      rw [zBinom_of_neg_right _ _ (by omega), mul_zero]
    have hS₂_shift : (∑ i ∈ Finset.Icc (-(n : ℤ)) m,
          q ^ (i ^ 2) * x ^ i * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + i)) *
        (-(-q / x * (q ^ 2) ^ n)) =
      ∑ i ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((m : ℤ) - 1),
        q ^ (i ^ 2) * x ^ i * ((q ^ 2) ^ ((n + 1 : ℤ) + i).toNat *
          zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n + 1 : ℤ) + i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_nbij' (fun j ↦ j - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Icc]; omega
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_Icc]; omega
      · intro _ _; omega
      · intro _ _; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hxpow : x ^ j * x⁻¹ = x ^ (j - 1) := by
          rw [← zpow_neg_one, ← zpow_add₀ hx, sub_eq_add_neg]
        have hqpow : q ^ (2 * n + 1) * q ^ (j ^ 2) =
            q ^ ((j - 1) ^ 2) * (q ^ 2) ^ ((n : ℤ) + j).toNat := by
          have h0 := zpow_sq_add_two_mul_zpow q n (i := j - 1) (by omega)
          rwa [sub_add_cancel, show (n + 1 : ℤ) + (j - 1) = (n : ℤ) + j by ring] at h0
        have hfac : -(-q / x * (q ^ 2) ^ n) = q ^ (2 * n + 1) * x⁻¹ := by
          rw [← pow_mul, pow_succ', div_eq_mul_inv]
          ring
        rw [hfac, show (n + 1 : ℤ) + (j - 1) = (n : ℤ) + j by ring]
        calc
          q ^ (j ^ 2) * x ^ j * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + j) *
              (q ^ (2 * n + 1) * x⁻¹)
            = (q ^ (2 * n + 1) * q ^ (j ^ 2)) * (x ^ j * x⁻¹) *
                zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + j) := by ring
          _ = q ^ ((j - 1) ^ 2) * x ^ (j - 1) *
                ((q ^ 2) ^ ((n : ℤ) + j).toNat *
                  zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + j)) := by
              rw [hqpow, hxpow]; ring
    have hS₂ : (∑ i ∈ Finset.Icc (-(n : ℤ)) m,
          q ^ (i ^ 2) * x ^ i * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + i)) *
        (-(-q / x * (q ^ 2) ^ n)) = S₂ := by
      rw [hS₂_shift]
      refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun i hi hni ↦ ?_
      rw [Finset.mem_Icc] at hi hni
      rw [zBinom_eq_zero_of_lt _ (by omega), mul_zero, mul_zero]
    rw [hS₂, hS₁]
    dsimp only [S₁, S₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrec := zBinom_succ_left (q ^ 2) (n := ((n + m : ℕ) : ℤ)) (by omega) ((n + 1 : ℤ) + i)
    rw [show (((n + m : ℕ) : ℤ) + 1) = ((n + 1 + m : ℕ) : ℤ) by push_cast; ring,
      show (n + 1 : ℤ) + i - 1 = (n : ℤ) + i by ring] at hrec
    rw [show ((n + 1 : ℕ) : ℤ) + i = (n + 1 : ℤ) + i by push_cast; ring, hrec]
    ring

/-- Reflected asymmetric finite Jacobi triple product identity over `Finset.Icc (-(m : ℤ)) n`:
for any field `K` and $q, x \in K$ with $x \ne 0$ and $n, m \in \mathbb{N}$,
$\sum_{i = -m}^n q^{i^2} x^i \binom{n + m}{n - i}_{q^2} = (-q x; q^2)_n (-q / x; q^2)_m$. -/
theorem sum_zBinom_sq_mul_zpow_sub_eq_qPochhammer {K : Type*} [Field K] (q : K) {x : K}
    (hx : x ≠ 0) (n m : ℕ) :
    ∑ i ∈ Finset.Icc (-(m : ℤ)) n,
        q ^ (i ^ 2) * x ^ i * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) - i) =
      TauCeti.qPochhammer (-q * x) (q ^ 2) n * TauCeti.qPochhammer (-q / x) (q ^ 2) m := by
  have h := sum_zBinom_sq_mul_zpow_eq_qPochhammer q (inv_ne_zero hx) n m
  rw [div_inv_eq_mul, ← div_eq_mul_inv] at h
  rw [← h]
  refine Finset.sum_nbij' Neg.neg Neg.neg ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_Icc]; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Icc]; omega
  · intro i _; exact neg_neg i
  · intro j _; exact neg_neg j
  · intro i _
    rw [neg_sq, inv_zpow, zpow_neg, inv_inv, ← sub_eq_add_neg]

/-- Superset-interval version of `QAnalogue.sum_zBinom_sq_mul_zpow_eq_qPochhammer` over any
`Finset.Icc a b` containing `Finset.Icc (-(n : ℤ)) m`. -/
theorem sum_Icc_zBinom_sq_mul_zpow_eq_qPochhammer {K : Type*} [Field K] (q : K) {x : K}
    (hx : x ≠ 0) (n m : ℕ) {a b : ℤ} (ha : a ≤ -(n : ℤ)) (hb : (m : ℤ) ≤ b) :
    ∑ i ∈ Finset.Icc a b,
        q ^ (i ^ 2) * x ^ i * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + i) =
      TauCeti.qPochhammer (-q / x) (q ^ 2) n * TauCeti.qPochhammer (-q * x) (q ^ 2) m := by
  rw [← sum_zBinom_sq_mul_zpow_eq_qPochhammer q hx n m]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc ha hb) fun i hi hni ↦ ?_
  rw [Finset.mem_Icc] at hi hni
  rcases not_and_or.mp hni with hlt | hgt
  · rw [zBinom_of_neg_right _ _ (by omega), mul_zero]
  · rw [zBinom_eq_zero_of_lt _ (by omega), mul_zero]

/-- Superset-interval version of `QAnalogue.sum_zBinom_sq_mul_zpow_sub_eq_qPochhammer` over any
`Finset.Icc a b` containing `Finset.Icc (-(m : ℤ)) n`. -/
theorem sum_Icc_zBinom_sq_mul_zpow_sub_eq_qPochhammer {K : Type*} [Field K] (q : K) {x : K}
    (hx : x ≠ 0) (n m : ℕ) {a b : ℤ} (ha : a ≤ -(m : ℤ)) (hb : (n : ℤ) ≤ b) :
    ∑ i ∈ Finset.Icc a b,
        q ^ (i ^ 2) * x ^ i * zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) - i) =
      TauCeti.qPochhammer (-q * x) (q ^ 2) n * TauCeti.qPochhammer (-q / x) (q ^ 2) m := by
  rw [← sum_zBinom_sq_mul_zpow_sub_eq_qPochhammer q hx n m]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc ha hb) fun i hi hni ↦ ?_
  rw [Finset.mem_Icc] at hi hni
  rcases not_and_or.mp hni with hlt | hgt
  · rw [zBinom_eq_zero_of_lt _ (by omega), mul_zero]
  · rw [zBinom_of_neg_right _ _ (by omega), mul_zero]

end FiniteAsymmetricJacobi

end QAnalogue

namespace QCalculus

/-! ### Bilateral quadratic Jacobi series and $(1 + x q^k)$ quintuple product -/

section AnalyticJacobiAndQuintuple

private lemma two_mul_int_mul_pred_div_two_add (i : ℤ) :
    2 * (i * (i - 1) / 2) + i = i ^ 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self i).two_dvd
  rw [show i * (i - 1) / 2 = m by omega]
  linear_combination -hm

private lemma pentagonal_div_two_add (k : ℤ) :
    k * (3 * k - 1) / 2 + k = k * (3 * k + 1) / 2 := by
  have hdvd : 2 ∣ k * (3 * k - 1) := by
    rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
    exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
  obtain ⟨m, hm⟩ := hdvd
  rw [show k * (3 * k - 1) / 2 = m by omega,
    show k * (3 * k + 1) = 2 * (m + k) by linear_combination hm,
    Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma quintuple_one_add_term_eq {𝕜 : Type*} [NormedField 𝕜] (x q : 𝕜) (k : ℤ) :
    (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) * (1 + x * q ^ k) =
      (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) +
        (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h1 : k * (3 * k - 1) / 2 ≠ 0 := by
        have : 2 ≤ k * (3 * k - 1) := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
        omega
      have h2 : k * (3 * k + 1) / 2 ≠ 0 := by
        have : 2 ≤ k * (3 * k + 1) := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
        omega
      rw [zero_zpow _ h1, zero_zpow _ h2, mul_zero, zero_mul, zero_mul, zero_mul, zero_add]
  · by_cases hx : x = 0
    · subst hx
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have h1 : 3 * k ≠ 0 := by omega
        have h2 : 3 * k + 1 ≠ 0 := by omega
        rw [zero_zpow _ h1, zero_zpow _ h2, mul_zero, zero_mul, mul_zero, add_zero]
    · rw [mul_add, mul_one]
      congr 1
      calc
        (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) * (x * q ^ k)
          = (-1 : 𝕜) ^ k * (q ^ (k * (3 * k - 1) / 2) * q ^ k) * (x ^ (3 * k) * x) := by ring
        _ = (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1) := by
            rw [← zpow_add₀ hq0, pentagonal_div_two_add, ← zpow_add_one₀ hx]

section CompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Analytic bilateral quadratic Jacobi triple product identity (`HasSum` form) over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$ and $x \ne 0$,
$\sum_{i \in \mathbb{Z}} q^{i^2} x^i = (-q / x; q^2)_\infty (-q x; q^2)_\infty (q^2; q^2)_\infty$.
-/
theorem hasSum_sq_mul_zpow {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    HasSum (fun i : ℤ ↦ q ^ (i ^ 2) * x ^ i)
      (TauCeti.qPochhammerInf (-q / x) (q ^ 2) * TauCeti.qPochhammerInf (-q * x) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [neg_zero, zero_div, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, TauCeti.qPochhammerInf_zero_right, sub_zero, mul_one]
    rw [show (1 : 𝕜) = (0 : 𝕜) ^ ((0 : ℤ) ^ 2) * x ^ (0 : ℤ) by simp]
    exact hasSum_single (0 : ℤ) fun i hi ↦ by
      rw [zero_zpow _ (pow_ne_zero 2 hi), zero_mul]
  · have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hzx : -(q * x) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hq0 hx)
    have h := hasSum_jacobi_triple_product hq2 hzx
    rw [show q ^ 2 / -(q * x) = -q / x by field_simp [hq0, hx],
      show -(q * x) = -q * x by ring,
      show TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (-q * x) (q ^ 2) *
          TauCeti.qPochhammerInf (-q / x) (q ^ 2) =
        TauCeti.qPochhammerInf (-q / x) (q ^ 2) * TauCeti.qPochhammerInf (-q * x) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) by ring] at h
    refine h.congr_fun fun i ↦ ?_
    symm
    calc
      (-1 : 𝕜) ^ i * (q ^ 2) ^ (i * (i - 1) / 2) * (-q * x) ^ i
        = ((-1 : 𝕜) ^ i * (-1 : 𝕜) ^ i) *
            ((q ^ 2) ^ (i * (i - 1) / 2) * q ^ i) * x ^ i := by
          rw [show -q * x = (-1 : 𝕜) * (q * x) by ring, mul_zpow, mul_zpow]; ring
      _ = q ^ (i ^ 2) * x ^ i := by
          rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two,
            neg_mul_neg, one_mul, one_zpow, one_mul, ← zpow_natCast q 2, ← zpow_mul,
            Nat.cast_ofNat, ← zpow_add₀ hq0, two_mul_int_mul_pred_div_two_add]

/-- Summability of $\sum_{i \in \mathbb{Z}} q^{i^2} x^i$ for $\lVert q \rVert < 1$ and
$x \ne 0$ over any complete normed field `𝕜`. -/
theorem summable_sq_mul_zpow {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun i : ℤ ↦ q ^ (i ^ 2) * x ^ i :=
  (hasSum_sq_mul_zpow hq hx).summable

/-- Analytic bilateral quadratic Jacobi triple product identity (`tsum` form) over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$ and $x \ne 0$,
$\sum_{i \in \mathbb{Z}} q^{i^2} x^i = (-q / x; q^2)_\infty (-q x; q^2)_\infty (q^2; q^2)_\infty$.
-/
theorem tsum_sq_mul_zpow_eq_qPochhammerInf {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    (∑' i : ℤ, q ^ (i ^ 2) * x ^ i) =
      TauCeti.qPochhammerInf (-q / x) (q ^ 2) * TauCeti.qPochhammerInf (-q * x) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  (hasSum_sq_mul_zpow hq hx).tsum_eq

/-- Combined $(1 + x q^k)$ form of Watson's quintuple product identity (`tsum` form) over any
complete normed field `𝕜`: for $\lVert q \rVert < 1$ and $x \ne 0$,
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} x^{3k} (1 + x q^k) = \mathcal{Q}(x; q)$. -/
theorem tsum_quintuple_product_one_add {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    (∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) * (1 + x * q ^ k)) =
      quintupleProduct x q := by
  have hs1 : Summable fun k : ℤ ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) :=
    (summable_norm_quintuple_product_left hq hx).of_norm
  have hs2 : Summable fun k : ℤ ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1) :=
    (summable_norm_quintuple_product_right hq hx).of_norm
  calc
    (∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) * (1 + x * q ^ k))
      = ∑' k : ℤ, ((-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) +
          (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1)) :=
          tsum_congr (quintuple_one_add_term_eq x q)
    _ = (∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k)) +
          ∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1) := hs1.tsum_add hs2
    _ = quintupleProduct x q := tsum_quintuple_product_add hq hx

/-- Combined $(1 + x q^k)$ form of Watson's quintuple product identity (`HasSum` form) over any
complete normed field `𝕜`: for $\lVert q \rVert < 1$ and $x \ne 0$,
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} x^{3k} (1 + x q^k) = \mathcal{Q}(x; q)$. -/
theorem hasSum_quintuple_product_one_add {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    HasSum
      (fun k : ℤ ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) * (1 + x * q ^ k))
      (quintupleProduct x q) := by
  have hs1 : Summable fun k : ℤ ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) :=
    (summable_norm_quintuple_product_left hq hx).of_norm
  have hs2 : Summable fun k : ℤ ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1) :=
    (summable_norm_quintuple_product_right hq hx).of_norm
  have hs : Summable
      (fun k : ℤ ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k) * (1 + x * q ^ k)) :=
    (hs1.add hs2).congr fun k ↦ (quintuple_one_add_term_eq x q k).symm
  exact tsum_quintuple_product_one_add hq hx ▸ hs.hasSum

end CompleteNormedField

/-- Ordered five-factor $q$-Pochhammer expansion of `QCalculus.quintupleProduct`:
$\mathcal{Q}(x; q) =
(q; q)_\infty (-x; q)_\infty (-q / x; q)_\infty (q / x^2; q^2)_\infty (x^2 q; q^2)_\infty$
over any normed field `𝕜`. -/
theorem quintupleProduct_eq_prod_five {𝕜 : Type*} [NormedField 𝕜] (x q : 𝕜) :
    quintupleProduct x q =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-x) q *
        TauCeti.qPochhammerInf (-q / x) q * TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (x ^ 2 * q) (q ^ 2) := by
  rw [quintupleProduct_def, mul_comm q (x ^ 2)]
  ring

end AnalyticJacobiAndQuintuple

/-! ### Shifted modulo-$3$ splitting and Legendre-symbol sums -/

section ModThreeSplitting

private def modThreeShiftEquiv (s : ℤ) : ℤ × Fin 3 ≃ ℤ where
  toFun
    | (k, 0) => 3 * k - s
    | (k, 1) => 3 * k + 1 - s
    | (k, 2) => -3 * k - 1 - s
  invFun j :=
    if (j + s) % 3 = 0 then ((j + s) / 3, 0)
    else if (j + s) % 3 = 1 then ((j + s) / 3, 1)
    else (-((j + s) / 3) - 1, 2)
  left_inv p := by
    rcases p with ⟨k, r⟩
    fin_cases r <;> dsimp only
    · rw [ite_eq_left (by omega)]
      exact Prod.ext (by omega) rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact Prod.ext (by omega) rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Prod.ext (by omega) rfl
  right_inv j := by
    dsimp only
    split_ifs <;> dsimp only <;> omega

private def sumEquivProdFinThree : ℤ ⊕ (ℤ ⊕ ℤ) ≃ ℤ × Fin 3 where
  toFun
    | Sum.inl k => (k, 0)
    | Sum.inr (Sum.inl k) => (k, 1)
    | Sum.inr (Sum.inr k) => (k, 2)
  invFun
    | (k, 0) => Sum.inl k
    | (k, 1) => Sum.inr (Sum.inl k)
    | (k, 2) => Sum.inr (Sum.inr k)
  left_inv x := by rcases x with k | (k | k) <;> rfl
  right_inv p := by rcases p with ⟨k, r⟩; fin_cases r <;> rfl

/-- Shifted modulo-$3$ splitting of a summable $\mathbb{Z}$-indexed series over any complete
Hausdorff uniform commutative group `G`:
$\sum_{j \in \mathbb{Z}} f(j) =
\sum_{k \in \mathbb{Z}} f(3k - s) + \sum_{k \in \mathbb{Z}} f(3k + 1 - s) +
\sum_{k \in \mathbb{Z}} f(-3k - 1 - s)$. -/
theorem tsum_int_split_mod_three {G : Type*} [AddCommGroup G] [UniformSpace G]
    [IsUniformAddGroup G] [CompleteSpace G] [T2Space G] {f : ℤ → G} (hf : Summable f) (s : ℤ) :
    (∑' j : ℤ, f j) =
      (∑' k : ℤ, f (3 * k - s)) + (∑' k : ℤ, f (3 * k + 1 - s)) +
        (∑' k : ℤ, f (-3 * k - 1 - s)) := by
  let e : ℤ ⊕ (ℤ ⊕ ℤ) ≃ ℤ := sumEquivProdFinThree.trans (modThreeShiftEquiv s)
  have hfe : Summable (f ∘ e) := e.summable_iff.mpr hf
  have h0 : Summable ((f ∘ e) ∘ Sum.inl) := hfe.comp_injective Sum.inl_injective
  have h12 : Summable ((f ∘ e) ∘ Sum.inr) := hfe.comp_injective Sum.inr_injective
  have h1 : Summable (((f ∘ e) ∘ Sum.inr) ∘ Sum.inl) := h12.comp_injective Sum.inl_injective
  have h2 : Summable (((f ∘ e) ∘ Sum.inr) ∘ Sum.inr) := h12.comp_injective Sum.inr_injective
  rw [← e.tsum_eq f, show (fun c ↦ f (e c)) = f ∘ e from rfl, h0.tsum_sum h12,
    show (fun i ↦ (f ∘ e) (Sum.inr i)) = ((f ∘ e) ∘ Sum.inr) from rfl, h1.tsum_sum h2,
    ← add_assoc]
  rfl

/-- Legendre-symbol modulo-$3$ weighted sum over $\mathbb{Z}$: for any summable family
`f : ℤ → R` in a complete Hausdorff uniform ring `R`,
$\sum_{j \in \mathbb{Z}} \left(\frac{j + s}{3}\right) f(j) =
\sum_{k \in \mathbb{Z}} f(3k + 1 - s) - \sum_{k \in \mathbb{Z}} f(-3k - 1 - s)$. -/
theorem tsum_legendreSym_three_mul {R : Type*} [Ring R] [UniformSpace R] [IsUniformAddGroup R]
    [CompleteSpace R] [T2Space R] {f : ℤ → R} (hf : Summable f) (s : ℤ) :
    (∑' j : ℤ, (legendreSym 3 (j + s) : R) * f j) =
      (∑' k : ℤ, f (3 * k + 1 - s)) - (∑' k : ℤ, f (-3 * k - 1 - s)) := by
  let g : ℤ → R := fun j ↦ (legendreSym 3 (j + s) : R) * f j
  let e : ℤ ⊕ (ℤ ⊕ ℤ) ≃ ℤ := sumEquivProdFinThree.trans (modThreeShiftEquiv s)
  have hg0 : ∀ k : ℤ, g (3 * k - s) = 0 := fun k ↦ by
    dsimp only [g]
    have hrem : (3 * k - s + s) % 3 = 0 := by omega
    rw [ZMod.legendreSym_three_eq_ite, ite_eq_right (by omega), ite_eq_right (by omega),
      Int.cast_zero, zero_mul]
  have hg1 : ∀ k : ℤ, g (3 * k + 1 - s) = f (3 * k + 1 - s) := fun k ↦ by
    dsimp only [g]
    have hrem : (3 * k + 1 - s + s) % 3 = 1 := by omega
    rw [ZMod.legendreSym_three_eq_ite, ite_eq_left hrem, Int.cast_one, one_mul]
  have hg2 : ∀ k : ℤ, g (-3 * k - 1 - s) = -f (-3 * k - 1 - s) := fun k ↦ by
    dsimp only [g]
    have hrem : (-3 * k - 1 - s + s) % 3 = 2 := by omega
    rw [ZMod.legendreSym_three_eq_ite, ite_eq_right (by omega), ite_eq_left hrem, Int.cast_neg,
      Int.cast_one, neg_one_mul]
  have hfe : Summable (f ∘ e) := e.summable_iff.mpr hf
  have hf12 : Summable ((f ∘ e) ∘ Sum.inr) := hfe.comp_injective Sum.inr_injective
  have hf1 : Summable fun k : ℤ ↦ f (3 * k + 1 - s) := hf12.comp_injective Sum.inl_injective
  have hf2 : Summable fun k : ℤ ↦ f (-3 * k - 1 - s) := hf12.comp_injective Sum.inr_injective
  have hs0 : Summable ((g ∘ e) ∘ Sum.inl) := by
    change Summable fun k : ℤ ↦ g (3 * k - s)
    simp_rw [hg0]
    exact summable_zero
  have hs1 : Summable (((g ∘ e) ∘ Sum.inr) ∘ Sum.inl) := by
    change Summable fun k : ℤ ↦ g (3 * k + 1 - s)
    simp_rw [hg1]
    exact hf1
  have hs2 : Summable (((g ∘ e) ∘ Sum.inr) ∘ Sum.inr) := by
    change Summable fun k : ℤ ↦ g (-3 * k - 1 - s)
    simp_rw [hg2]
    exact hf2.neg
  have hs12 : Summable ((g ∘ e) ∘ Sum.inr) := Summable.sum _ hs1 hs2
  have hg_sum : Summable g := e.summable_iff.mp (Summable.sum _ hs0 hs12)
  rw [tsum_int_split_mod_three hg_sum s]
  simp_rw [hg0, hg1, hg2, tsum_zero, zero_add, tsum_neg, ← sub_eq_add_neg]

end ModThreeSplitting

end QCalculus
