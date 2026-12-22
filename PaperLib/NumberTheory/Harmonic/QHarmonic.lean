module

public import PaperLib.Analysis.QCalculus.QBinomial
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# $q$-Harmonic Numbers, Parametric $q$-Harmonic Sums, and Shifted $q$-Pochhammer Derivatives

This module develops finite $q$-harmonic numbers $\mathcal{H}_n(q) = \sum_{k=1}^n [k]_q^{-1}$,
parametric $q$-harmonic sums $\mathcal{H}_{n, q}(x) = \sum_{i=1}^n \frac{q^i}{1 - x q^i}$,
reciprocal sums and products over geometric interpolation nodes $\{1, q^{-1}, \dots, q^{-n}\}$,
shifted $q$-Pochhammer ratio and reversal identities, and logarithmic derivatives of polynomial
$q$-shifted factorials in $R[X]$ and $K[X]$, following:
* $q$-harmonic numbers `Harmonic.qHarmonic`, parametric $q$-harmonic sums
  `Harmonic.paramQHarmonic`, step recurrences, shift-difference formulas, field-homomorphism
  invariance, classical $q = 1$ specialization $\mathcal{H}_n(1) = H_n$ in characteristic zero,
  and base-inversion identities relating $\mathcal{H}_n(q^{-1})$ to $\mathcal{H}_n(q)$ and
  $\mathcal{H}_{n, q}(1)$;
* reciprocal geometric node sums $\sum_{i \neq j} (1 - q^{j - i})^{-1}$ and full and punctured
  node products $\prod_{i=0}^n (x - q^{-i})$ and $\prod_{i \neq j} (q^{-j} - q^{-i})$;
* shifted $q$-Pochhammer ratio and reversal identities for $(y q^j; q)_n$, $(q^{j+1}; q)_n$, and
  $(q / (x q^i); q)_n$;
* polynomial $q$-shifted factorials `Harmonic.polyQPochhammerLinear` and
  `Harmonic.polyShiftedRootProd`, their exact degrees, monicity, and logarithmic derivatives.

## Main declarations

- `Harmonic.qHarmonic`, `Harmonic.paramQHarmonic`, `Harmonic.qHarmonic_one_right`,
  `Harmonic.qHarmonic_div_one_sub`, `Harmonic.qHarmonic_inv`,
  `Harmonic.qHarmonic_sub_mul_qHarmonic_inv`, `Harmonic.paramQHarmonic_one_right_eq`: $q$-harmonic
  numbers, parametric $q$-harmonic sums, classical specialization, and base-inversion formulas
- `Harmonic.sum_one_div_one_sub_zpow_sub`, `Harmonic.sum_one_div_inv_pow_sub`,
  `Harmonic.mul_sum_pow_div_one_sub_zpow_sub`, `Harmonic.mul_sum_one_div_inv_pow_sub`,
  `Harmonic.prod_sub_inv_pow`, `Harmonic.prod_inv_pow_sub_inv_pow`: reciprocal sums and products
  over geometric nodes $q^{-i}$
- `Harmonic.qPochhammer_mul_pow_mul`, `Harmonic.qPochhammer_mul_pow_eq_div`,
  `Harmonic.qPochhammer_pow_succ_eq`, `Harmonic.qPochhammer_div_mul_pow_eq`,
  `Harmonic.qPochhammer_inv_pow_add_eq`: shifted $q$-Pochhammer ratio and reversal identities
- `Harmonic.polyQPochhammerLinear`, `Harmonic.polyShiftedRootProd`,
  `Harmonic.eval_derivative_polyQPochhammerLinear`,
  `Harmonic.eval_derivative_polyShiftedRootProd`: polynomial $q$-shifted factorials and
  logarithmic derivatives

## References

* Said Zriaa, Mohammed Mouçouf, *Algebraic identities on q-harmonic numbers and q-binomial
  coefficients*, arXiv:2301.13747 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Harmonic

open Finset
open scoped Polynomial

/-! ### $q$-Harmonic Numbers and Parametric $q$-Harmonic Sums -/

section Defs

variable {K : Type*} [Field K]

/-- For $n \in \mathbb{N}$ and $q$ in a field `K`, the $q$-harmonic number $\mathcal{H}_n(q)$ is
the finite sum $\sum_{k=1}^n \frac{1}{[k]_q}$, where $[k]_q = \sum_{r=0}^{k-1} q^r$. -/
@[expose]
def qHarmonic (n : ℕ) (q : K) : K :=
  ∑ k ∈ Icc 1 n, 1 / QAnalogue.qInt q k

/-- Unfolding equation for `Harmonic.qHarmonic`. -/
lemma qHarmonic_def (n : ℕ) (q : K) :
    qHarmonic n q = ∑ k ∈ Icc 1 n, 1 / QAnalogue.qInt q k := rfl

/-- Representation of `Harmonic.qHarmonic` using field inverses $[k]_q^{-1}$. -/
lemma qHarmonic_eq_sum_inv (n : ℕ) (q : K) :
    qHarmonic n q = ∑ k ∈ Icc 1 n, (QAnalogue.qInt q k)⁻¹ := by simp [qHarmonic_def]

/-- Reindexed `Finset.range` form $\mathcal{H}_n(q) = \sum_{k=0}^{n-1} \frac{1}{[k + 1]_q}$. -/
lemma qHarmonic_eq_sum_range (n : ℕ) (q : K) :
    qHarmonic n q = ∑ k ∈ range n, 1 / QAnalogue.qInt q (k + 1) := by
  induction n with
  | zero => simp [qHarmonic_def]
  | succ n ih =>
    rw [qHarmonic_def, sum_Icc_succ_top (Nat.succ_pos n), ← qHarmonic_def, ih, sum_range_succ]

/-- At $n = 0$, $\mathcal{H}_0(q) = 0$ for every $q \in K$. -/
@[simp, grind =]
lemma qHarmonic_zero (q : K) : qHarmonic 0 q = 0 := by simp [qHarmonic_def]

/-- Step recursion $\mathcal{H}_{n + 1}(q) = \mathcal{H}_n(q) + [n + 1]_q^{-1}$. -/
@[grind =]
lemma qHarmonic_succ (n : ℕ) (q : K) :
    qHarmonic (n + 1) q = qHarmonic n q + (QAnalogue.qInt q (n + 1))⁻¹ := by
  rw [qHarmonic_def, sum_Icc_succ_top (Nat.succ_pos n), ← qHarmonic_def, one_div]

/-- At $n = 1$, $\mathcal{H}_1(q) = 1$ for every $q \in K$. -/
@[simp, grind =]
lemma qHarmonic_one_left (q : K) : qHarmonic 1 q = 1 := by
  rw [qHarmonic_succ 0 q, qHarmonic_zero, zero_add, QAnalogue.qInt_one_right, inv_one]

/-- Shift-difference formula
$\mathcal{H}_{m + j}(q) - \mathcal{H}_j(q) = \sum_{k=1}^m \frac{1}{[k + j]_q}$. -/
theorem qHarmonic_add_sub (m j : ℕ) (q : K) :
    qHarmonic (m + j) q - qHarmonic j q = ∑ k ∈ Icc 1 m, 1 / QAnalogue.qInt q (k + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, qHarmonic_succ, add_sub_right_comm, ih, sum_Icc_succ_top (Nat.succ_pos m),
      one_div, show m + 1 + j = m + j + 1 by omega]

/-- Every field homomorphism preserves `Harmonic.qHarmonic`. -/
theorem map_qHarmonic {L : Type*} [Field L] (f : K →+* L) (n : ℕ) (q : K) :
    f (qHarmonic n q) = qHarmonic n (f q) := by simp [qHarmonic_def, QAnalogue.map_qInt]

/-- For $n \in \mathbb{N}$ and $q, x$ in a field `K`, the parametric $q$-harmonic sum
$\mathcal{H}_{n, q}(x)$ is $\sum_{i=1}^n \frac{q^i}{1 - x q^i}$. -/
@[expose]
def paramQHarmonic (n : ℕ) (q x : K) : K := ∑ i ∈ Icc 1 n, q ^ i / (1 - x * q ^ i)

/-- Unfolding equation for `Harmonic.paramQHarmonic`. -/
lemma paramQHarmonic_def (n : ℕ) (q x : K) :
    paramQHarmonic n q x = ∑ i ∈ Icc 1 n, q ^ i / (1 - x * q ^ i) := rfl

/-- Reindexed `Finset.range` form
$\mathcal{H}_{n, q}(x) = \sum_{i=0}^{n-1} \frac{q^{i + 1}}{1 - x q^{i + 1}}$. -/
lemma paramQHarmonic_eq_sum_range (n : ℕ) (q x : K) :
    paramQHarmonic n q x = ∑ i ∈ range n, q ^ (i + 1) / (1 - x * q ^ (i + 1)) := by
  induction n with
  | zero => simp [paramQHarmonic_def]
  | succ n ih =>
    rw [paramQHarmonic_def, sum_Icc_succ_top (Nat.succ_pos n), ← paramQHarmonic_def, ih,
      sum_range_succ]

/-- At $n = 0$, $\mathcal{H}_{0, q}(x) = 0$. -/
@[simp, grind =]
lemma paramQHarmonic_zero (q x : K) : paramQHarmonic 0 q x = 0 := by simp [paramQHarmonic_def]

/-- Step recursion
$\mathcal{H}_{n + 1, q}(x) = \mathcal{H}_{n, q}(x) + \frac{q^{n + 1}}{1 - x q^{n + 1}}$. -/
@[grind =]
lemma paramQHarmonic_succ (n : ℕ) (q x : K) :
    paramQHarmonic (n + 1) q x =
      paramQHarmonic n q x + q ^ (n + 1) / (1 - x * q ^ (n + 1)) :=
  sum_Icc_succ_top (Nat.succ_pos n) (fun i ↦ q ^ i / (1 - x * q ^ i))

/-- At $n = 1$, $\mathcal{H}_{1, q}(x) = \frac{q}{1 - x q}$. -/
@[simp, grind =]
lemma paramQHarmonic_one_left (q x : K) : paramQHarmonic 1 q x = q / (1 - x * q) := by
  rw [paramQHarmonic_succ 0 q x, paramQHarmonic_zero, zero_add, pow_one]

/-- At $q = 0$, $\mathcal{H}_{n, 0}(x) = 0$ for every $n \in \mathbb{N}$ and $x \in K$. -/
@[simp, grind =]
lemma paramQHarmonic_zero_mid (n : ℕ) (x : K) : paramQHarmonic n 0 x = 0 := by
  simp [paramQHarmonic_eq_sum_range]

/-- At $x = 0$, $\mathcal{H}_{n, q}(0) = q [n]_q$ for every $n \in \mathbb{N}$ and $q \in K$. -/
@[simp, grind =]
lemma paramQHarmonic_zero_right (n : ℕ) (q : K) :
    paramQHarmonic n q 0 = q * QAnalogue.qInt q n := by
  rw [paramQHarmonic_eq_sum_range, QAnalogue.qInt_def, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [zero_mul, sub_zero, div_one, pow_succ']

/-- Shift-difference formula
$\mathcal{H}_{m + j, q}(x) - \mathcal{H}_{j, q}(x) =
\sum_{i=1}^m \frac{q^{i + j}}{1 - x q^{i + j}}$. -/
theorem paramQHarmonic_add_sub (m j : ℕ) (q x : K) :
    paramQHarmonic (m + j) q x - paramQHarmonic j q x =
      ∑ i ∈ Icc 1 m, q ^ (i + j) / (1 - x * q ^ (i + j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, paramQHarmonic_succ, add_sub_right_comm, ih,
      sum_Icc_succ_top (Nat.succ_pos m), show m + 1 + j = m + j + 1 by omega]

/-- Every field homomorphism preserves `Harmonic.paramQHarmonic`. -/
theorem map_paramQHarmonic {L : Type*} [Field L] (f : K →+* L) (n : ℕ) (q x : K) :
    f (paramQHarmonic n q x) = paramQHarmonic n (f q) (f x) := by simp [paramQHarmonic_def]

/-- Dyadic rational sanity evaluation $\mathcal{H}_2(1 / 2) = 5 / 3$ in $\mathbb{Q}$. -/
theorem qHarmonic_two_one_half : qHarmonic 2 (1 / 2 : ℚ) = 5 / 3 := by
  rw [qHarmonic_succ 1, qHarmonic_one_left, QAnalogue.qInt_succ, QAnalogue.qInt_one_right]; norm_num

/-- Dyadic rational sanity evaluation $\mathcal{H}_{2, 1/2}(1) = 4 / 3$ in $\mathbb{Q}$. -/
theorem paramQHarmonic_two_one_half_one : paramQHarmonic 2 (1 / 2 : ℚ) 1 = 4 / 3 := by
  rw [paramQHarmonic_succ 1, paramQHarmonic_one_left]; norm_num

end Defs

/-! ### Classical Specialization and Base-Inversion Identities -/

section BasicInversion

variable {K : Type*} [Field K]

/-- Over any field `K`, $\mathcal{H}_n(1) = \sum_{k=1}^n \frac{1}{k}$. -/
theorem qHarmonic_one_eq_sum (n : ℕ) :
    qHarmonic n (1 : K) = ∑ k ∈ Icc 1 n, 1 / (k : K) := by
  simp [qHarmonic_def]

/-- Over a field `K` of characteristic zero, $\mathcal{H}_n(1)$ coincides with the classical
harmonic number `harmonic n` cast from $\mathbb{Q}$ to `K`. -/
@[simp, grind =]
theorem qHarmonic_one_right [CharZero K] (n : ℕ) :
    qHarmonic n (1 : K) = (harmonic n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qHarmonic_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      QAnalogue.qInt_one_left]

/-- For $q \neq 1$ in a field `K`,
$\frac{\mathcal{H}_n(q)}{1 - q} = \sum_{k=1}^n \frac{1}{1 - q^k}$. -/
theorem qHarmonic_div_one_sub {q : K} (hq : q ≠ 1) (n : ℕ) :
    qHarmonic n q / (1 - q) = ∑ k ∈ Icc 1 n, 1 / (1 - q ^ k) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [qHarmonic_def, sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [QCalculus.qInt_eq_one_sub_pow_div hq, one_div_div, div_right_comm, div_self h1q]

/-- For $q \neq 1$ in a field `K`,
$\frac{\mathcal{H}_{m + j}(q) - \mathcal{H}_j(q)}{1 - q} =
\sum_{k=1}^m \frac{1}{1 - q^{k + j}}$. -/
theorem qHarmonic_add_sub_div_one_sub {q : K} (hq : q ≠ 1) (m j : ℕ) :
    (qHarmonic (m + j) q - qHarmonic j q) / (1 - q) =
      ∑ k ∈ Icc 1 m, 1 / (1 - q ^ (k + j)) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [qHarmonic_add_sub, sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [QCalculus.qInt_eq_one_sub_pow_div hq, one_div_div, div_right_comm, div_self h1q]

/-- Base-inversion identity $[k]_{q^{-1}} = (q^{k - 1})^{-1} [k]_q$ for $q \neq 0$ and $k \ge 1$ in
a field `K`. -/
theorem qInt_inv_of_pos {q : K} (hq : q ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    QAnalogue.qInt q⁻¹ k = (q ^ (k - 1))⁻¹ * QAnalogue.qInt q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel] at hprev ⊢
    rw [QAnalogue.qInt_succ q⁻¹ (m + 1), hprev, QAnalogue.qInt_succ' q (m + 1), mul_add, mul_one,
      inv_pow, pow_succ q m, mul_inv]
    field_simp [hq, pow_ne_zero m hq]
    ring

/-- Base-inversion identity $[k]_{q^{-1}} = q^{1 - k} [k]_q$ for $q \neq 0$ and all
$k \in \mathbb{N}$ in a field `K`. -/
theorem qInt_inv {q : K} (hq : q ≠ 0) (k : ℕ) :
    QAnalogue.qInt q⁻¹ k = q ^ (1 - (k : ℤ)) * QAnalogue.qInt q k := by
  rcases k with _ | m
  · simp
  · rw [qInt_inv_of_pos hq (Nat.succ_pos m), Nat.succ_sub_one]
    have hexp : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]

/-- Base-inverted $q$-harmonic expansion
$\mathcal{H}_n(q^{-1}) = \sum_{k=1}^n \frac{q^{k - 1}}{[k]_q}$ for $q \neq 0$ in a field `K`. -/
theorem qHarmonic_inv {q : K} (hq : q ≠ 0) (n : ℕ) :
    qHarmonic n q⁻¹ = ∑ k ∈ Icc 1 n, q ^ (k - 1) / QAnalogue.qInt q k := by
  rw [qHarmonic_def]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [qInt_inv_of_pos hq (mem_Icc.mp hk).1, one_div, mul_inv, inv_inv, div_eq_mul_inv]

/-- Base-inversion difference identity
$\mathcal{H}_n(q) - q\,\mathcal{H}_n(q^{-1}) = n(1 - q)$ for $q \neq 0$ when $[k]_q \neq 0$ for all
$1 \le k \le n$. -/
theorem qHarmonic_sub_mul_qHarmonic_inv {q : K} (hq : q ≠ 0) {n : ℕ}
    (hqk : ∀ k ∈ Icc 1 n, QAnalogue.qInt q k ≠ 0) :
    qHarmonic n q - q * qHarmonic n q⁻¹ = (n : K) * (1 - q) := by
  rw [qHarmonic_def, qHarmonic_inv hq, mul_sum, ← sum_sub_distrib]
  have hterm : ∀ k ∈ Icc 1 n,
      1 / QAnalogue.qInt q k - q * (q ^ (k - 1) / QAnalogue.qInt q k) = 1 - q := fun k hk ↦ by
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hpow : q * q ^ (k - 1) = q ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    rw [← mul_div_assoc, hpow, ← sub_div, ← QAnalogue.one_sub_mul_qInt q k,
      mul_div_cancel_right₀ _ (hqk k hk)]
  rw [sum_congr rfl hterm, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Closed form $\frac{q\,\mathcal{H}_n(q^{-1})}{1 - q} = \sum_{k=1}^n \frac{q^k}{1 - q^k}$ for
$q \neq 0$ and $q \neq 1$ in a field `K`. -/
theorem mul_qHarmonic_inv_div_one_sub {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) :
    q * qHarmonic n q⁻¹ / (1 - q) = ∑ k ∈ Icc 1 n, q ^ k / (1 - q ^ k) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  rw [qHarmonic_inv hq0, mul_sum, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have hpow : q * q ^ (k - 1) = q ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (mem_Icc.mp hk).1]
  rw [← mul_div_assoc, hpow, QCalculus.qInt_eq_one_sub_pow_div hq1, div_div_eq_mul_div,
    div_right_comm, mul_div_cancel_right₀ _ h1q]

/-- Termwise negation identity
$\sum_{k=1}^n \frac{q^k}{1 - q^k} = -\sum_{k=1}^n \frac{1}{1 - (q^{-1})^k}$ for $q \neq 0$ in a
field `K`. -/
theorem sum_pow_div_one_sub_pow_eq_neg_sum {q : K} (hq0 : q ≠ 0) (n : ℕ) :
    (∑ k ∈ Icc 1 n, q ^ k / (1 - q ^ k)) = -∑ k ∈ Icc 1 n, 1 / (1 - (q⁻¹) ^ k) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
  by_cases h1 : q ^ k = 1
  · simp [inv_pow, h1]
  · have hsub : 1 - q ^ k ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hsub' : 1 - (q ^ k)⁻¹ ≠ 0 := by
      intro h
      exact h1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
    rw [inv_pow]
    field_simp [hqk, hsub, hsub']
    ring

/-- Negative-exponent form
$\frac{q\,\mathcal{H}_n(q^{-1})}{1 - q} = -\sum_{k=1}^n \frac{1}{1 - (q^{-1})^k}$ for $q \neq 0$
and $q \neq 1$ in a field `K`. -/
theorem mul_qHarmonic_inv_div_one_sub_eq_neg_sum {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) :
    q * qHarmonic n q⁻¹ / (1 - q) = -∑ k ∈ Icc 1 n, 1 / (1 - (q⁻¹) ^ k) := by
  rw [mul_qHarmonic_inv_div_one_sub hq0 hq1, sum_pow_div_one_sub_pow_eq_neg_sum hq0]

/-- Specialization $\mathcal{H}_{n, q}(1) = \sum_{k=1}^n \frac{q^k}{1 - q^k}$ at $x = 1$. -/
theorem paramQHarmonic_one_right (n : ℕ) (q : K) :
    paramQHarmonic n q 1 = ∑ k ∈ Icc 1 n, q ^ k / (1 - q ^ k) := by
  simp [paramQHarmonic_def]

/-- Connection $\mathcal{H}_{n, q}(1) = \frac{q\,\mathcal{H}_n(q^{-1})}{1 - q}$ for $q \neq 0$ and
$q \neq 1$ in a field `K`. -/
theorem paramQHarmonic_one_right_eq {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (n : ℕ) :
    paramQHarmonic n q 1 = q * qHarmonic n q⁻¹ / (1 - q) := by
  rw [paramQHarmonic_one_right, mul_qHarmonic_inv_div_one_sub hq0 hq1]

end BasicInversion

/-! ### Reciprocal Geometric Node Sums and Node Products -/

section NodeSumsAndProducts

variable {K : Type*} [Field K]

private lemma erase_Icc_zero_eq_union {j n : ℕ} (hjn : j ≤ n) :
    (Icc 0 n).erase j = range j ∪ Icc (j + 1) n := by
  ext i; simp only [mem_erase, mem_Icc, zero_le, true_and, mem_union, mem_range]; omega

private lemma disjoint_range_Icc_succ (j n : ℕ) : Disjoint (range j) (Icc (j + 1) n) := by
  rw [disjoint_left]; intro i hi1 hi2; rw [mem_range] at hi1; rw [mem_Icc] at hi2; omega

/-- Reciprocal geometric node-sum identity: for $q \in K$ with $q \neq 0$, $q \neq 1$, $j \le n$,
and $q^k \neq 1$ for $1 \le k \le n$,
$\sum_{i \in \{0, \dots, n\} \setminus \{j\}} \frac{1}{1 - q^{j - i}} =
\frac{\mathcal{H}_j(q) - q\,\mathcal{H}_{n - j}(q^{-1})}{1 - q}$. -/
theorem sum_one_div_one_sub_zpow_sub {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {j n : ℕ}
    (hjn : j ≤ n) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    (∑ i ∈ (Icc 0 n).erase j, 1 / (1 - q ^ ((j : ℤ) - (i : ℤ)))) =
      (qHarmonic j q - q * qHarmonic (n - j) q⁻¹) / (1 - q) := by
  rw [erase_Icc_zero_eq_union hjn, sum_union (disjoint_range_Icc_succ j n)]
  have hleft :
      (∑ i ∈ range j, 1 / (1 - q ^ ((j : ℤ) - (i : ℤ)))) = qHarmonic j q / (1 - q) := by
    rw [qHarmonic_div_one_sub hq1]
    refine sum_bij (fun i _ ↦ j - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ _; rw [mem_range] at hi₁ hi₂; omega
    · intro k hk; rw [mem_Icc] at hk; exact ⟨j - k, mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [mem_range] at hi
      rw [show (j : ℤ) - (i : ℤ) = ((j - i : ℕ) : ℤ) by omega, zpow_natCast]
  have hright :
      (∑ i ∈ Icc (j + 1) n, 1 / (1 - q ^ ((j : ℤ) - (i : ℤ)))) =
        -(q * qHarmonic (n - j) q⁻¹ / (1 - q)) := by
    rw [mul_qHarmonic_inv_div_one_sub hq0 hq1, ← sum_neg_distrib]
    refine sum_bij (fun i _ ↦ i - j) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Icc] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ _; rw [mem_Icc] at hi₁ hi₂; omega
    · intro r hr; rw [mem_Icc] at hr; exact ⟨j + r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [mem_Icc] at hi
      set r := i - j
      have hqr1 : q ^ r ≠ 1 := hqk r (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hqr0 : q ^ r ≠ 0 := pow_ne_zero r hq0
      have hsub1 : 1 - q ^ r ≠ 0 := sub_ne_zero.mpr hqr1.symm
      have hsub2 : 1 - (q ^ r)⁻¹ ≠ 0 := fun h ↦ hqr1 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
      rw [show (j : ℤ) - (i : ℤ) = -(r : ℤ) by omega, zpow_neg, zpow_natCast]
      field_simp [hqr0, hsub1, hsub2]; ring
  rw [hleft, hright, ← sub_eq_add_neg, sub_div]

/-- Scaled reciprocal geometric node-sum identity: for $m \in K$, $q \in K$ with $q \neq 0$,
$q \neq 1$, $j \le n$, and $q^k \neq 1$ for $1 \le k \le n$,
$m \sum_{i \in \{0, \dots, n\} \setminus \{j\}} \frac{q^j}{1 - q^{j - i}} =
\frac{q^j m}{1 - q} (\mathcal{H}_j(q) - q\,\mathcal{H}_{n - j}(q^{-1}))$. -/
theorem mul_sum_pow_div_one_sub_zpow_sub (m : K) {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {j n : ℕ}
    (hjn : j ≤ n) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    m * (∑ i ∈ (Icc 0 n).erase j, q ^ j / (1 - q ^ ((j : ℤ) - (i : ℤ)))) =
      q ^ j * m / (1 - q) * (qHarmonic j q - q * qHarmonic (n - j) q⁻¹) := by
  have hfactor :
      (∑ i ∈ (Icc 0 n).erase j, q ^ j / (1 - q ^ ((j : ℤ) - (i : ℤ)))) =
        q ^ j * ∑ i ∈ (Icc 0 n).erase j, 1 / (1 - q ^ ((j : ℤ) - (i : ℤ))) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [mul_one_div]
  rw [hfactor, sum_one_div_one_sub_zpow_sub hq0 hq1 hjn hqk]; ring

/-- Unscaled node-difference reciprocal sum over $\{1, q^{-1}, \dots, q^{-n}\}$: for $q \in K$
with $q \neq 0$, $q \neq 1$, $j \le n$, and $q^k \neq 1$ for $1 \le k \le n$,
$\sum_{i \in \{0, \dots, n\} \setminus \{j\}} \frac{1}{q^{-j} - q^{-i}} =
\frac{q^j}{1 - q} (\mathcal{H}_j(q) - q\,\mathcal{H}_{n - j}(q^{-1}))$. -/
theorem sum_one_div_inv_pow_sub {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {j n : ℕ}
    (hjn : j ≤ n) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    (∑ i ∈ (Icc 0 n).erase j, 1 / ((q ^ j)⁻¹ - (q ^ i)⁻¹)) =
      q ^ j / (1 - q) * (qHarmonic j q - q * qHarmonic (n - j) q⁻¹) := by
  have hsum :
      (∑ i ∈ (Icc 0 n).erase j, 1 / ((q ^ j)⁻¹ - (q ^ i)⁻¹)) =
        q ^ j * ∑ i ∈ (Icc 0 n).erase j, 1 / (1 - q ^ ((j : ℤ) - (i : ℤ))) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hzpow : q ^ ((j : ℤ) - (i : ℤ)) = q ^ j * (q ^ i)⁻¹ := by
      rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    have hden : (q ^ j)⁻¹ - (q ^ i)⁻¹ = (q ^ j)⁻¹ * (1 - q ^ ((j : ℤ) - (i : ℤ))) := by
      rw [hzpow, mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hq0), one_mul]
    rw [hden, one_div, one_div, mul_inv, inv_inv]
  rw [hsum, sum_one_div_one_sub_zpow_sub hq0 hq1 hjn hqk]
  ring

/-- Node-difference reciprocal sum over $\{1, q^{-1}, \dots, q^{-n}\}$: for $m \in K$, $q \in K$
with $q \neq 0$, $q \neq 1$, $j \le n$, and $q^k \neq 1$ for $1 \le k \le n$,
$m \sum_{i \in \{0, \dots, n\} \setminus \{j\}} \frac{1}{q^{-j} - q^{-i}} =
\frac{q^j m}{1 - q} (\mathcal{H}_j(q) - q\,\mathcal{H}_{n - j}(q^{-1}))$. -/
theorem mul_sum_one_div_inv_pow_sub (m : K) {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {j n : ℕ}
    (hjn : j ≤ n) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    m * (∑ i ∈ (Icc 0 n).erase j, 1 / ((q ^ j)⁻¹ - (q ^ i)⁻¹)) =
      q ^ j * m / (1 - q) * (qHarmonic j q - q * qHarmonic (n - j) q⁻¹) := by
  rw [sum_one_div_inv_pow_sub hq0 hq1 hjn hqk]
  ring

private lemma choose_succ_two (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma choose_two_add_succ_choose_two (n : ℕ) :
    n.choose 2 + (n + 1).choose 2 = n * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_succ_two n, choose_succ_two (n + 1)]; nlinarith

private lemma prod_range_sub_inv_pow {q : K} (hq0 : q ≠ 0) (x : K) (m : ℕ) :
    (∏ i ∈ range m, (x - (q ^ i)⁻¹)) =
      (-1 : K) ^ m * (q ^ (m.choose 2))⁻¹ * TauCeti.qPochhammer x q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac : x - (q ^ m)⁻¹ = -(q ^ m)⁻¹ * (1 - x * q ^ m) := by
      calc x - (q ^ m)⁻¹ = x * ((q ^ m)⁻¹ * q ^ m) - (q ^ m)⁻¹ := by
            rw [inv_mul_cancel₀ (pow_ne_zero m hq0), mul_one]
        _ = -(q ^ m)⁻¹ * (1 - x * q ^ m) := by ring
    rw [prod_range_succ, ih, hfac, TauCeti.qPochhammer_succ, choose_succ_two m,
      pow_add q (m.choose 2) m, mul_inv, pow_succ (-1 : K) m]; ring

/-- Full geometric node-product identity: for $q \in K \setminus \{0\}$, $x \in K$, and
$n \in \mathbb{N}$,
$\prod_{i=0}^n (x - q^{-i}) = (-1)^{n + 1} (q^{\binom{n + 1}{2}})^{-1} (x; q)_{n + 1}$. -/
theorem prod_sub_inv_pow {q : K} (hq0 : q ≠ 0) (x : K) (n : ℕ) :
    (∏ i ∈ Icc 0 n, (x - (q ^ i)⁻¹)) =
      (-1 : K) ^ (n + 1) * (q ^ ((n + 1).choose 2))⁻¹ * TauCeti.qPochhammer x q (n + 1) := by
  have hset : Icc 0 n = range (n + 1) := by
    ext i; simp only [mem_Icc, zero_le, true_and, mem_range]; omega
  rw [hset, prod_range_sub_inv_pow hq0 x (n + 1)]

private lemma choose_two_add_choose_two_eq {j n : ℕ} (hjn : j ≤ n) :
    j * j + (j * (n - j) + (n - j + 1).choose 2) = (n + 1).choose 2 + j.choose 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn; clear hjn
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    have hc1 : (1 : ℕ).choose 2 = 0 := rfl
    simp only [mul_zero, zero_add, hc1, add_zero]
    linarith [choose_two_add_succ_choose_two j]
  | succ d ih =>
    rw [choose_succ_two (d + 1), show j + (d + 1) + 1 = (j + d + 1) + 1 by omega,
      choose_succ_two (j + d + 1)]; nlinarith

private lemma prod_range_shifted_inv_pow (q : K) (j m : ℕ) :
    (∏ k ∈ range m, (-(q ^ (j + 1 + k))⁻¹ * (1 - q * q ^ k))) =
      (-1 : K) ^ m * (q ^ (j * m + (m + 1).choose 2))⁻¹ * TauCeti.qPochhammer q q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hexp : j * (m + 1) + (m + 2).choose 2 = (j * m + (m + 1).choose 2) + (j + 1 + m) := by
      rw [choose_succ_two (m + 1)]; ring
    rw [prod_range_succ, ih, TauCeti.qPochhammer_succ, hexp,
      pow_add q (j * m + (m + 1).choose 2) (j + 1 + m), mul_inv, pow_succ (-1 : K) m]; ring

/-- Denominator-free punctured geometric node-product identity: for $q \in K \setminus \{0\}$ and
$0 \le j \le n$,
$\prod_{i \in \{0, \dots, n\} \setminus \{j\}} (q^{-j} - q^{-i}) =
(-1)^{n - j} (q^{\binom{n + 1}{2} + \binom{j}{2}})^{-1} (q; q)_j (q; q)_{n - j}$. -/
theorem prod_inv_pow_sub_inv_pow_eq_mul {q : K} (hq0 : q ≠ 0) {j n : ℕ} (hjn : j ≤ n) :
    (∏ i ∈ (Icc 0 n).erase j, ((q ^ j)⁻¹ - (q ^ i)⁻¹)) =
      (-1 : K) ^ (n - j) * (q ^ ((n + 1).choose 2 + j.choose 2))⁻¹ *
        (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (n - j)) := by
  rw [erase_Icc_zero_eq_union hjn, prod_union (disjoint_range_Icc_succ j n)]
  have hleft :
      (∏ i ∈ range j, ((q ^ j)⁻¹ - (q ^ i)⁻¹)) =
        (q ^ (j * j))⁻¹ * TauCeti.qPochhammer q q j := by
    have hbij :
        (∏ i ∈ range j, ((q ^ j)⁻¹ - (q ^ i)⁻¹)) =
          ∏ k ∈ range j, ((q ^ j)⁻¹ * (1 - q * q ^ k)) := by
      refine prod_bij (fun i _ ↦ j - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_range] at hi; exact mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ _; rw [mem_range] at hi₁ hi₂; omega
      · intro k hk; rw [mem_range] at hk; exact ⟨j - 1 - k, mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [mem_range] at hi
        have hqj_eq : q ^ j = q ^ i * (q * q ^ (j - 1 - i)) := by
          rw [← pow_succ', ← pow_add, show i + (j - 1 - i + 1) = j by omega]
        have hrem : q * q ^ (j - 1 - i) ≠ 0 := mul_ne_zero hq0 (pow_ne_zero _ hq0)
        calc (q ^ j)⁻¹ - (q ^ i)⁻¹ = (q ^ j)⁻¹ - (q ^ j)⁻¹ * (q * q ^ (j - 1 - i)) := by
              congr 1; rw [hqj_eq, mul_inv, mul_assoc, inv_mul_cancel₀ hrem, mul_one]
          _ = (q ^ j)⁻¹ * (1 - q * q ^ (j - 1 - i)) := by ring
    rw [hbij, prod_mul_distrib, prod_const, card_range, ← TauCeti.qPochhammer_def,
      inv_pow (q ^ j) j, ← pow_mul]
  have hright :
      (∏ i ∈ Icc (j + 1) n, ((q ^ j)⁻¹ - (q ^ i)⁻¹)) =
        (-1 : K) ^ (n - j) * (q ^ (j * (n - j) + (n - j + 1).choose 2))⁻¹ *
          TauCeti.qPochhammer q q (n - j) := by
    rw [← prod_range_shifted_inv_pow q j (n - j)]
    refine prod_bij (fun i _ ↦ i - (j + 1)) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Icc] at hi; exact mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ _; rw [mem_Icc] at hi₁ hi₂; omega
    · intro k hk; rw [mem_range] at hk
      exact ⟨j + 1 + k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [mem_Icc] at hi
      have hqi_eq : q ^ i = q ^ j * (q * q ^ (i - (j + 1))) := by
        rw [← pow_succ', ← pow_add, show j + (i - (j + 1) + 1) = i by omega]
      have hrem : q * q ^ (i - (j + 1)) ≠ 0 := mul_ne_zero hq0 (pow_ne_zero _ hq0)
      rw [show j + 1 + (i - (j + 1)) = i by omega]
      calc (q ^ j)⁻¹ - (q ^ i)⁻¹ = (q ^ i)⁻¹ * (q * q ^ (i - (j + 1))) - (q ^ i)⁻¹ := by
            congr 1; rw [hqi_eq, mul_inv, mul_assoc, inv_mul_cancel₀ hrem, mul_one]
        _ = -(q ^ i)⁻¹ * (1 - q * q ^ (i - (j + 1))) := by ring
  rw [hleft, hright, ← choose_two_add_choose_two_eq hjn, pow_add, mul_inv]; ring

/-- Nonvanishing of $(q; q)_m$ for $m \le n$ when $q^k \neq 1$ for all $1 \le k \le n$. -/
theorem qPochhammer_self_ne_zero_of_pow_ne_one {q : K} {m n : ℕ} (hmn : m ≤ n)
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    TauCeti.qPochhammer q q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k hk
  rw [← pow_succ']
  exact hqk (k + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Nonvanishing of the Gaussian $q$-binomial coefficient $\binom{n}{j}_q$ for $j \le n$ when
$q^k \neq 1$ for all $1 \le k \le n$. -/
theorem qBinom_ne_zero_of_pow_ne_one {q : K} {j n : ℕ} (hjn : j ≤ n)
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    QAnalogue.qBinom q n j ≠ 0 := by
  have hmul := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q hjn
  have hqn := qPochhammer_self_ne_zero_of_pow_ne_one le_rfl hqk
  exact left_ne_zero_of_mul (hmul.symm ▸ hqn)

/-- Punctured geometric node-product identity in $q$-binomial form: for $q \in K \setminus \{0\}$,
$0 \le j \le n$, and $q^k \neq 1$ for all $1 \le k \le n$,
$\prod_{i \in \{0, \dots, n\} \setminus \{j\}} (q^{-j} - q^{-i}) =
(-1)^{n - j} (q^{\binom{n + 1}{2} + \binom{j}{2}})^{-1} \frac{(q; q)_n}{\binom{n}{j}_q}$. -/
theorem prod_inv_pow_sub_inv_pow {q : K} (hq0 : q ≠ 0) {j n : ℕ} (hjn : j ≤ n)
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    (∏ i ∈ (Icc 0 n).erase j, ((q ^ j)⁻¹ - (q ^ i)⁻¹)) =
      (-1 : K) ^ (n - j) * (q ^ ((n + 1).choose 2 + j.choose 2))⁻¹ *
        (TauCeti.qPochhammer q q n / QAnalogue.qBinom q n j) := by
  have hbinom := qBinom_ne_zero_of_pow_ne_one hjn hqk
  have hprod : TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (n - j) =
      TauCeti.qPochhammer q q n / QAnalogue.qBinom q n j := by
    apply eq_div_of_mul_eq hbinom
    rw [mul_comm, QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q hjn]
  rw [prod_inv_pow_sub_inv_pow_eq_mul hq0 hjn, hprod]

end NodeSumsAndProducts

/-! ### Shifted $q$-Pochhammer Ratio and Reversal Identities -/

section ShiftedQPochhammer

/-- Commutative-ring shifted $q$-Pochhammer product identity
$(y q^j; q)_n (y; q)_j = (y; q)_{n + j}$. -/
theorem qPochhammer_mul_pow_mul {R : Type*} [CommRing R] (y q : R) (n j : ℕ) :
    TauCeti.qPochhammer (y * q ^ j) q n * TauCeti.qPochhammer y q j =
      TauCeti.qPochhammer y q (n + j) := by
  rw [mul_comm, ← TauCeti.qPochhammer_add, add_comm]

variable {K : Type*} [Field K]

/-- Quotient form of the shifted $q$-Pochhammer identity over a field `K`: when $(y; q)_j \neq 0$,
$(y q^j; q)_n = \frac{(y; q)_{n + j}}{(y; q)_j}$. -/
theorem qPochhammer_mul_pow_eq_div {y q : K} (n : ℕ) {j : ℕ}
    (hyj : TauCeti.qPochhammer y q j ≠ 0) :
    TauCeti.qPochhammer (y * q ^ j) q n =
      TauCeti.qPochhammer y q (n + j) / TauCeti.qPochhammer y q j :=
  eq_div_of_mul_eq hyj (qPochhammer_mul_pow_mul y q n j)

/-- $q$-Binomial evaluation of $(q^{j + 1}; q)_n$ over a field `K`: when $(q; q)_j \neq 0$,
$(q^{j + 1}; q)_n = \binom{n + j}{j}_q (q; q)_n$. -/
theorem qPochhammer_pow_succ_eq {q : K} (n : ℕ) {j : ℕ}
    (hqj : TauCeti.qPochhammer q q j ≠ 0) :
    TauCeti.qPochhammer (q ^ (j + 1)) q n =
      QAnalogue.qBinom q (n + j) j * TauCeti.qPochhammer q q n := by
  apply mul_right_cancel₀ hqj
  have h1 : TauCeti.qPochhammer (q ^ (j + 1)) q n * TauCeti.qPochhammer q q j =
      TauCeti.qPochhammer q q (n + j) := by
    rw [pow_succ', qPochhammer_mul_pow_mul]
  have h2 := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (Nat.le_add_left j n)
  rw [Nat.add_sub_cancel_right] at h2
  rw [h1, ← h2]
  ring

/-- Reversal identity for $(q / (x q^i); q)_n$ over a field `K`: for $x \neq 0$ and $q \neq 0$,
$(q / (x q^i); q)_n = (-1)^n q^{n - i n} x^{-n} q^{\binom{n}{2}} (x q^{i - n}; q)_n$. -/
theorem qPochhammer_div_mul_pow_eq {x q : K} (hx : x ≠ 0) (hq : q ≠ 0) (i n : ℕ) :
    TauCeti.qPochhammer (q / (x * q ^ i)) q n =
      (-1 : K) ^ n * q ^ ((n : ℤ) - (i * n : ℤ)) * (x ^ n)⁻¹ * q ^ (n.choose 2) *
        TauCeti.qPochhammer (x * q ^ ((i : ℤ) - (n : ℤ))) q n := by
  have ht : x * q ^ i ≠ 0 := mul_ne_zero hx (pow_ne_zero i hq)
  have hrev := QCalculus.qPochhammer_mul_inv_pow_eq hq ht n
  have harg : x * q ^ i * (q ^ n)⁻¹ = x * q ^ ((i : ℤ) - (n : ℤ)) := by
    rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_assoc]
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
  have hzpow : q ^ ((n : ℤ) - (i * n : ℤ)) = q ^ n * (q ^ (i * n))⁻¹ := by
    have hcast : (i : ℤ) * (n : ℤ) = ((i * n : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, zpow_sub₀ hq, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  have hqin : q ^ (i * n) ≠ 0 := pow_ne_zero (i * n) hq
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
  have hqch : q ^ (n.choose 2) ≠ 0 := pow_ne_zero _ hq
  have hsign : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [harg, mul_pow, ← pow_mul, hch, pow_add q (n.choose 2) n, mul_inv] at hrev
  rw [hzpow]
  calc
    TauCeti.qPochhammer (q / (x * q ^ i)) q n
        = ((-1 : K) ^ n * (-1 : K) ^ n) *
            ((x ^ n)⁻¹ * x ^ n) *
            ((q ^ (i * n))⁻¹ * q ^ (i * n)) *
            (q ^ (n.choose 2) * (q ^ (n.choose 2))⁻¹) *
            (q ^ n * (q ^ n)⁻¹) *
            TauCeti.qPochhammer (q / (x * q ^ i)) q n := by
          rw [hsign, inv_mul_cancel₀ hxn, inv_mul_cancel₀ hqin, mul_inv_cancel₀ hqch,
            mul_inv_cancel₀ hqn]
          ring
    _ = (-1 : K) ^ n * (q ^ n * (q ^ (i * n))⁻¹) * (x ^ n)⁻¹ * q ^ (n.choose 2) *
          ((-1 : K) ^ n * (x ^ n * q ^ (i * n)) * ((q ^ (n.choose 2))⁻¹ * (q ^ n)⁻¹) *
            TauCeti.qPochhammer (q / (x * q ^ i)) q n) := by
          ring
    _ = (-1 : K) ^ n * (q ^ n * (q ^ (i * n))⁻¹) * (x ^ n)⁻¹ * q ^ (n.choose 2) *
          TauCeti.qPochhammer (x * q ^ ((i : ℤ) - (n : ℤ))) q n := by
          rw [← hrev]

end ShiftedQPochhammer

/-! ### Polynomial $q$-Shifted Factorials and Logarithmic Derivatives -/

section PolynomialQPochhammerCommRing

variable {R : Type*} [CommRing R]

/-- The linear $q$-shifted factorial polynomial
$F_{a, q, n}(X) = \prod_{k=0}^{n-1} (1 - a q^k X) \in R[X]$ representing $(a X; q)_n$ over a
commutative ring `R`. -/
@[expose]
noncomputable def polyQPochhammerLinear (a q : R) (n : ℕ) : R[X] :=
  ∏ k ∈ range n, (1 - Polynomial.C (a * q ^ k) * Polynomial.X)

/-- Unfolding equation for `Harmonic.polyQPochhammerLinear`. -/
lemma polyQPochhammerLinear_def (a q : R) (n : ℕ) :
    polyQPochhammerLinear a q n =
      ∏ k ∈ range n, (1 - Polynomial.C (a * q ^ k) * Polynomial.X) := rfl

/-- At $n = 0$, $F_{a, q, 0}(X) = 1$ in $R[X]$. -/
@[simp, grind =]
lemma polyQPochhammerLinear_zero (a q : R) : polyQPochhammerLinear a q 0 = 1 := by
  simp [polyQPochhammerLinear_def]

/-- At $n = 1$, $F_{a, q, 1}(X) = 1 - a X$ in $R[X]$. -/
@[simp, grind =]
lemma polyQPochhammerLinear_one (a q : R) :
    polyQPochhammerLinear a q 1 = 1 - Polynomial.C a * Polynomial.X := by
  simp [polyQPochhammerLinear_def]

/-- Step recurrence $F_{a, q, n + 1}(X) = F_{a, q, n}(X) (1 - a q^n X)$ in $R[X]$. -/
@[grind =]
lemma polyQPochhammerLinear_succ (a q : R) (n : ℕ) :
    polyQPochhammerLinear a q (n + 1) =
      polyQPochhammerLinear a q n * (1 - Polynomial.C (a * q ^ n) * Polynomial.X) :=
  prod_range_succ (fun k ↦ 1 - Polynomial.C (a * q ^ k) * Polynomial.X) n

/-- Evaluating `Harmonic.polyQPochhammerLinear` at $x \in R$ recovers $(a x; q)_n$. -/
@[simp, grind =]
theorem eval_polyQPochhammerLinear (a q x : R) (n : ℕ) :
    (polyQPochhammerLinear a q n).eval x = TauCeti.qPochhammer (a * x) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyQPochhammerLinear_succ, Polynomial.eval_mul, ih, TauCeti.qPochhammer_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring

/-- Degree bound $\deg F_{a, q, n} \le n$ in `WithBot ℕ` over any commutative ring `R`. -/
theorem degree_polyQPochhammerLinear_le (a q : R) (n : ℕ) :
    (polyQPochhammerLinear a q n).degree ≤ (n : WithBot ℕ) := by
  induction n with
  | zero =>
    rw [polyQPochhammerLinear_zero, Nat.cast_zero]
    exact Polynomial.degree_one_le
  | succ n ih =>
    have hlin : (1 - Polynomial.C (a * q ^ n) * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
      (Polynomial.degree_sub_le _ _).trans
        (max_le (Polynomial.degree_one_le.trans (zero_le_one' (WithBot ℕ)))
          (Polynomial.degree_C_mul_X_le (a * q ^ n)))
    rw [polyQPochhammerLinear_succ, Nat.cast_add, Nat.cast_one]
    exact (Polynomial.degree_mul_le _ _).trans (add_le_add ih hlin)

/-- The shifted $q$-root product polynomial
$M_{y, q, n}(X) = \prod_{k=0}^{n-1} (X - y q^k) \in R[X]$ over a commutative ring `R`. -/
@[expose]
noncomputable def polyShiftedRootProd (y q : R) (n : ℕ) : R[X] :=
  ∏ k ∈ range n, (Polynomial.X - Polynomial.C (y * q ^ k))

/-- Unfolding equation for `Harmonic.polyShiftedRootProd`. -/
lemma polyShiftedRootProd_def (y q : R) (n : ℕ) :
    polyShiftedRootProd y q n = ∏ k ∈ range n, (Polynomial.X - Polynomial.C (y * q ^ k)) := rfl

/-- At $n = 0$, $M_{y, q, 0}(X) = 1$ in $R[X]$. -/
@[simp, grind =]
lemma polyShiftedRootProd_zero (y q : R) : polyShiftedRootProd y q 0 = 1 := by
  simp [polyShiftedRootProd_def]

/-- At $n = 1$, $M_{y, q, 1}(X) = X - y$ in $R[X]$. -/
@[simp, grind =]
lemma polyShiftedRootProd_one (y q : R) :
    polyShiftedRootProd y q 1 = Polynomial.X - Polynomial.C y := by
  simp [polyShiftedRootProd_def]

/-- Step recurrence $M_{y, q, n + 1}(X) = M_{y, q, n}(X) (X - y q^n)$ in $R[X]$. -/
@[grind =]
lemma polyShiftedRootProd_succ (y q : R) (n : ℕ) :
    polyShiftedRootProd y q (n + 1) =
      polyShiftedRootProd y q n * (Polynomial.X - Polynomial.C (y * q ^ n)) :=
  prod_range_succ (fun k ↦ Polynomial.X - Polynomial.C (y * q ^ k)) n

/-- Evaluating `Harmonic.polyShiftedRootProd` at $x \in R$ gives $\prod_{k=0}^{n-1} (x - y q^k)$. -/
@[simp, grind =]
lemma eval_polyShiftedRootProd (y q x : R) (n : ℕ) :
    (polyShiftedRootProd y q n).eval x = ∏ k ∈ range n, (x - y * q ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyShiftedRootProd_succ, Polynomial.eval_mul, ih, prod_range_succ]
    simp

/-- Every shifted $q$-root product polynomial $M_{y, q, n}(X)$ is monic over any commutative
ring `R`. -/
theorem monic_polyShiftedRootProd (y q : R) (n : ℕ) :
    (polyShiftedRootProd y q n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (y * q ^ k)

/-- Over a nontrivial commutative ring `R`, $\deg M_{y, q, n} = n$ in `WithBot ℕ`. -/
@[simp, grind =]
theorem degree_polyShiftedRootProd [Nontrivial R] (y q : R) (n : ℕ) :
    (polyShiftedRootProd y q n).degree = (n : WithBot ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyShiftedRootProd_succ, (Polynomial.monic_X_sub_C (y * q ^ n)).degree_mul, ih,
      Polynomial.degree_X_sub_C, Nat.cast_add, Nat.cast_one]

end PolynomialQPochhammerCommRing

section PolynomialQPochhammerField

variable {K : Type*} [Field K]

/-- Over a field `K`, for $x \neq 0$, $M_{y, q, n}(x) = x^n (y / x; q)_n$. -/
theorem eval_polyShiftedRootProd_of_ne_zero (y q : K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (polyShiftedRootProd y q n).eval x = x ^ n * TauCeti.qPochhammer (y / x) q n := by
  have hxn : x ^ n = ∏ _k ∈ range n, x := by simp
  rw [eval_polyShiftedRootProd, TauCeti.qPochhammer_def, hxn, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  field_simp [hx]

/-- Over a field `K`, for $q \neq 0$, $M_{y, q, n}(q^{-j}) = (q^{j n})^{-1} (y q^j; q)_n$. -/
theorem eval_polyShiftedRootProd_inv_pow (y : K) {q : K} (hq0 : q ≠ 0) (n j : ℕ) :
    (polyShiftedRootProd y q n).eval ((q ^ j)⁻¹) =
      (q ^ (j * n))⁻¹ * TauCeti.qPochhammer (y * q ^ j) q n := by
  have hqj : (q ^ j)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero j hq0)
  rw [eval_polyShiftedRootProd_of_ne_zero y q hqj n, div_inv_eq_mul, inv_pow, ← pow_mul]

/-- Logarithmic derivative of $F_{a, q, n}(X) = \prod_{k=0}^{n-1} (1 - a q^k X)$ over a field `K`:
when $a x q^k \neq 1$ for all $k < n$,
$F'_{a, q, n}(x) = -(a x; q)_n \sum_{k=0}^{n-1} \frac{a q^k}{1 - a x q^k}$. -/
theorem eval_derivative_polyQPochhammerLinear {a q x : K} {n : ℕ}
    (hnz : ∀ k ∈ range n, a * x * q ^ k ≠ 1) :
    (Polynomial.derivative (polyQPochhammerLinear a q n)).eval x =
      -TauCeti.qPochhammer (a * x) q n * ∑ k ∈ range n, a * q ^ k / (1 - a * x * q ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun k hk ↦ hnz k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
    have hlast : 1 - a * x * q ^ n ≠ 0 :=
      sub_ne_zero.mpr (hnz n (self_mem_range_succ n)).symm
    have hderiv_lin :
        Polynomial.derivative (1 - Polynomial.C (a * q ^ n) * Polynomial.X) =
          -Polynomial.C (a * q ^ n) := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul_X,
        zero_sub]
    rw [polyQPochhammerLinear_succ, Polynomial.derivative_mul, hderiv_lin, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, hprev, eval_polyQPochhammerLinear,
      sum_range_succ, TauCeti.qPochhammer_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_neg]
    have hcancel :
        TauCeti.qPochhammer (a * x) q n * (1 - a * x * q ^ n) *
            (a * q ^ n / (1 - a * x * q ^ n)) =
          TauCeti.qPochhammer (a * x) q n * (a * q ^ n) := by
      rw [mul_assoc, mul_div_cancel₀ _ hlast]
    have hexp : 1 - a * q ^ n * x = 1 - a * x * q ^ n := by ring
    rw [hexp]
    linear_combination hcancel

/-- Logarithmic derivative of $M_{y, q, n}(X) = \prod_{k=0}^{n-1} (X - y q^k)$ over a field `K`:
when $x - y q^k \neq 0$ for all $k < n$,
$M'_{y, q, n}(x) = M_{y, q, n}(x) \sum_{k=0}^{n-1} \frac{1}{x - y q^k}$. -/
theorem eval_derivative_polyShiftedRootProd {y q x : K} {n : ℕ}
    (hnz : ∀ k ∈ range n, x - y * q ^ k ≠ 0) :
    (Polynomial.derivative (polyShiftedRootProd y q n)).eval x =
      (polyShiftedRootProd y q n).eval x * ∑ k ∈ range n, 1 / (x - y * q ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun k hk ↦ hnz k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
    have hlast : x - y * q ^ n ≠ 0 := hnz n (self_mem_range_succ n)
    have hderiv_lin :
        Polynomial.derivative (Polynomial.X - Polynomial.C (y * q ^ n)) = 1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
    rw [polyShiftedRootProd_succ, Polynomial.derivative_mul, hderiv_lin, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hprev, sum_range_succ]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hcancel :
        (polyShiftedRootProd y q n).eval x * (x - y * q ^ n) * (1 / (x - y * q ^ n)) =
          (polyShiftedRootProd y q n).eval x := by
      rw [mul_assoc, mul_one_div_cancel hlast, mul_one]
    linear_combination -hcancel

/-- Closed-form $q$-binomial evaluation of $(q^{-(n + j)}; q)_n$ over a field `K`: for $q \neq 0$
and $q^k \neq 1$ for all $1 \le k \le n + j$,
$(q^{-(n + j)}; q)_n = (-1)^n (q^{\binom{n + 1}{2} + n j})^{-1} (q; q)_n \binom{n + j}{j}_q$. -/
theorem qPochhammer_inv_pow_add_eq {q : K} (hq0 : q ≠ 0) {n j : ℕ}
    (hqk : ∀ k ∈ Icc 1 (n + j), q ^ k ≠ 1) :
    TauCeti.qPochhammer ((q ^ (n + j))⁻¹) q n =
      (-1 : K) ^ n * (q ^ ((n + 1).choose 2 + n * j))⁻¹ *
        TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n + j) j := by
  have hqj : TauCeti.qPochhammer q q j ≠ 0 :=
    qPochhammer_self_ne_zero_of_pow_ne_one (Nat.le_add_left j n) hqk
  have hsub : n + j - n = j := Nat.add_sub_cancel_left n j
  have hqj' : TauCeti.qPochhammer q q (n + j - n) ≠ 0 := by rwa [hsub]
  rw [QCalculus.qPochhammer_inv_pow_eq hq0 (Nat.le_add_right n j) hqj', hsub]
  have hdiv : TauCeti.qPochhammer q q (n + j) / TauCeti.qPochhammer q q j =
      TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n + j) j := by
    apply div_eq_of_eq_mul hqj
    have hmul := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (Nat.le_add_left j n)
    rw [Nat.add_sub_cancel_right] at hmul; linear_combination -hmul
  have hexp : (n + j) * n = n.choose 2 + ((n + 1).choose 2 + n * j) := by
    nlinarith [choose_two_add_succ_choose_two n]
  rw [hdiv, hexp, pow_add q (n.choose 2) ((n + 1).choose 2 + n * j), mul_inv]
  calc
    (-1 : K) ^ n * q ^ (n.choose 2) *
        ((q ^ (n.choose 2))⁻¹ * (q ^ ((n + 1).choose 2 + n * j))⁻¹) *
        (TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n + j) j)
        = (-1 : K) ^ n * (q ^ (n.choose 2) * (q ^ (n.choose 2))⁻¹) *
            (q ^ ((n + 1).choose 2 + n * j))⁻¹ *
            TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n + j) j := by ring
    _ = (-1 : K) ^ n * (q ^ ((n + 1).choose 2 + n * j))⁻¹ *
          TauCeti.qPochhammer q q n * QAnalogue.qBinom q (n + j) j := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hq0), mul_one]

end PolynomialQPochhammerField

end Harmonic
