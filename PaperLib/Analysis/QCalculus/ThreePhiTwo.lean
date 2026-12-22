/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QCalculus.Basic

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Pfaff--Saalschütz Summation and Hall--Sears ${}_3\phi_2$ Transformations

Reusable hypergeometric theory of terminating and non-terminating ${}_3\phi_2$ basic hypergeometric
series built on `QCalculus.phi32`, `TauCeti.qPochhammer`, and `TauCeti.qPochhammerInf`:

1. **$q$-Vandermonde and Pfaff--Saalschütz convolutions**: `QCalculus.sum_qVandermonde_conv`,
   `QCalculus.sum_qSaalschutz_conv`, and Gasper--Rahman `(II.12)` terminating balanced summation
   `QCalculus.phi32_qSaalschutz`.
2. **Hall's and Sears's non-terminating ${}_3\phi_2$ transformations**: Gasper--Rahman `(III.9)`
   (`QCalculus.phi32_hall_transform`, Hall 1936) and `(III.10)`
   (`QCalculus.phi32_sears_transform`, Sears 1951) over arbitrary complete normed fields, together
   with a concrete non-terminating real witness `QCalculus.phi32_hall_sears_witness`.

## Main declarations

* `QCalculus.sum_qVandermonde_conv`: convolution form of the $q$-Chu--Vandermonde identity over any
  field `K`.
* `QCalculus.sum_qSaalschutz_conv`, `QCalculus.phi32_qSaalschutz`: convolution form and terminating
  balanced ${}_3\phi_2$ form of the $q$-Pfaff--Saalschütz summation formula.
* `QCalculus.phi32_hall_transform`: Hall's two-term ${}_3\phi_2$ transformation formula over any
  complete normed field `𝕜`.
* `QCalculus.phi32_sears_transform`: Sears's two-term ${}_3\phi_2$ transformation formula over any
  complete normed field `𝕜`.
* `QCalculus.phi32_hall_sears_witness`: concrete non-terminating witness on `ℝ` verifying joint
  satisfiability and strict inequality $1 < {}_3\phi_2$.

## Source correspondence

* Gasper and Rahman (2004), *Basic Hypergeometric Series*, 2nd ed., Cambridge University Press,
  Equations `(II.12)`, `(III.9)`, and `(III.10)`; Hall (1936); Sears (1951).

## References

* George E. Andrews, Mohamed El Bachraoui, *Legendre theorems for certain overpartitions and
  overpartition pairs*, arXiv:2412.11508 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

section PrivateSymmetry

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma phi32_comm_12 (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi32 a₂ a₁ a₃ b₁ b₂ q z := by
  simp only [phi32_eq_tsum]
  exact tsum_congr fun k ↦ by rw [mul_comm (TauCeti.qPochhammer a₁ q k)]

private lemma phi32_comm_23 (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi32 a₁ a₃ a₂ b₁ b₂ q z := by
  simp only [phi32_eq_tsum]
  exact tsum_congr fun k ↦ by
    rw [mul_assoc (TauCeti.qPochhammer a₁ q k),
      mul_comm (TauCeti.qPochhammer a₂ q k), ← mul_assoc]

private lemma phi32_lower_comm (a₁ a₂ a₃ b₁ b₂ q z : 𝕜) :
    phi32 a₁ a₂ a₃ b₁ b₂ q z = phi32 a₁ a₂ a₃ b₂ b₁ q z := by
  simp only [phi32_eq_tsum]
  exact tsum_congr fun k ↦ by rw [mul_comm (TauCeti.qPochhammer b₁ q k)]

end PrivateSymmetry

/-! ### $q$-Vandermonde and $q$-Pfaff--Saalschütz convolutions -/

section FiniteConvolutions

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {m n : ℕ} (hmn : m ≤ n)
    (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [TauCeti.qPochhammer_add] at hn
  exact left_ne_zero_of_mul hn

private lemma sum_qBinom_qVandermonde {R : Type*} [CommRing R] (a b q : R) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
        QAnalogue.qBinom q n m * TauCeti.qPochhammer a q m *
          TauCeti.qPochhammer b q (n - m) * b ^ m) =
      TauCeti.qPochhammer (a * b) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.qPochhammer_succ (a * b) q n, ← ih, Finset.sum_mul]
    have hsplit :
        (∑ m ∈ Finset.range (n + 2),
            QAnalogue.qBinom q (n + 1) m * TauCeti.qPochhammer a q m *
              TauCeti.qPochhammer b q (n + 1 - m) * b ^ m) =
          (∑ m ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n m * TauCeti.qPochhammer a q m *
              TauCeti.qPochhammer b q (n + 1 - m) * b ^ m) +
          (∑ m ∈ Finset.range (n + 1),
            q ^ (n - m) * QAnalogue.qBinom q n m * TauCeti.qPochhammer a q (m + 1) *
              TauCeti.qPochhammer b q (n - m) * b ^ (m + 1)) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, one_mul, Nat.sub_zero,
        pow_zero, mul_one]
      have hsum_add :
          (∑ m ∈ Finset.range (n + 1),
              QAnalogue.qBinom q (n + 1) (m + 1) * TauCeti.qPochhammer a q (m + 1) *
                TauCeti.qPochhammer b q (n + 1 - (m + 1)) * b ^ (m + 1)) =
            (∑ m ∈ Finset.range (n + 1),
              QAnalogue.qBinom q n (m + 1) * TauCeti.qPochhammer a q (m + 1) *
                TauCeti.qPochhammer b q (n + 1 - (m + 1)) * b ^ (m + 1)) +
            (∑ m ∈ Finset.range (n + 1),
              q ^ (n - m) * QAnalogue.qBinom q n m * TauCeti.qPochhammer a q (m + 1) *
                TauCeti.qPochhammer b q (n - m) * b ^ (m + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [QAnalogue.qBinom_succ_succ', Nat.succ_sub_succ_eq_sub]
        ring
      have hfirst :
          (∑ m ∈ Finset.range (n + 1),
              QAnalogue.qBinom q n (m + 1) * TauCeti.qPochhammer a q (m + 1) *
                TauCeti.qPochhammer b q (n + 1 - (m + 1)) * b ^ (m + 1)) +
            TauCeti.qPochhammer b q (n + 1) =
          ∑ m ∈ Finset.range (n + 1),
            QAnalogue.qBinom q n m * TauCeti.qPochhammer a q m *
              TauCeti.qPochhammer b q (n + 1 - m) * b ^ m := by
        rw [Finset.sum_range_succ _ n, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n),
          zero_mul, zero_mul, zero_mul, add_zero, Finset.sum_range_succ' _ n]
        simp only [QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero, one_mul, Nat.sub_zero,
          pow_zero, mul_one]
      rw [hsum_add, add_right_comm, hfirst]
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hsub : n + 1 - m = n - m + 1 := by omega
    have hqn : q ^ n = q ^ m * q ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hsub, TauCeti.qPochhammer_succ b q (n - m), TauCeti.qPochhammer_succ a q m,
      pow_succ b m, hqn]
    ring

/-- Convolution form of the $q$-Chu--Vandermonde identity over any field `K`: for $(q; q)_n \ne 0$,
$\sum_{m = 0}^n \frac{(a; q)_m (b; q)_{n - m} b^m}{(q; q)_m (q; q)_{n - m}} =
\frac{(a b; q)_n}{(q; q)_n}$. -/
theorem sum_qVandermonde_conv {K : Type*} [Field K] (a b q : K) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (∑ m ∈ Finset.range (n + 1),
      TauCeti.qPochhammer a q m * TauCeti.qPochhammer b q (n - m) * b ^ m /
        (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (n - m))) =
      TauCeti.qPochhammer (a * b) q n / TauCeti.qPochhammer q q n := by
  rw [← sum_qBinom_qVandermonde a b q n, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hqm : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_ne_zero_of_le hmn hqn
  have hqnm : TauCeti.qPochhammer q q (n - m) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le n m) hqn
  rw [qBinom_eq_qPochhammer_div hmn hqm hqnm]
  field_simp [hqn, hqm, hqnm]

private lemma sum_range_triangular_swap {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1), G j i) =
      ∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n - i + 1), G (i + m) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), ih, Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ (fun i ↦ ∑ m ∈ Finset.range (n + 1 - i + 1), G (i + m) i) (n + 1)]
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [show n + 1 - i = n - i + 1 by omega, Finset.sum_range_succ _ (n - i + 1),
      show i + (n - i + 1) = n + 1 by omega]

private lemma sum_one_sub_mul_pow_add_pow {R : Type*} [CommRing R] (u : R) (k : ℕ) :
    (∑ m ∈ Finset.range k, (1 - u) * u ^ (m + 1)) + u ^ (k + 1) = u := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (∑ m ∈ Finset.range (k + 1), (1 - u) * u ^ (m + 1)) + u ^ (k + 2)
        = (∑ m ∈ Finset.range k, (1 - u) * u ^ (m + 1)) +
            ((1 - u) * u ^ (k + 1) + u ^ (k + 2)) := by rw [Finset.sum_range_succ, add_assoc]
      _ = (∑ m ∈ Finset.range k, (1 - u) * u ^ (m + 1)) + u ^ (k + 1) := by
          congr 1; rw [pow_succ u (k + 1)]; ring
      _ = u := ih

private lemma sum_qSaalschutz_conv_zero {K : Type*} [Field K] {b c d : K}
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) {n : ℕ}
    (hdn : TauCeti.qPochhammer d 0 n ≠ 0) :
    (∑ j ∈ Finset.range (n + 1),
      TauCeti.qPochhammer (d / b) 0 j * TauCeti.qPochhammer (d / c) 0 j *
        TauCeti.qPochhammer (b * c / d) 0 (n - j) * (b * c / d) ^ j /
        (TauCeti.qPochhammer 0 0 j * TauCeti.qPochhammer d 0 j *
          TauCeti.qPochhammer 0 0 (n - j))) =
      TauCeti.qPochhammer b 0 n * TauCeti.qPochhammer c 0 n /
        (TauCeti.qPochhammer 0 0 n * TauCeti.qPochhammer d 0 n) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [TauCeti.qPochhammer_base_zero_succ d k] at hdn
    simp only [TauCeti.qPochhammer_zero_left, one_mul, mul_one,
      TauCeti.qPochhammer_base_zero_succ b k, TauCeti.qPochhammer_base_zero_succ c k,
      TauCeti.qPochhammer_base_zero_succ d k]
    rw [Finset.sum_range_succ' _ (k + 1)]
    simp only [TauCeti.qPochhammer_zero, Nat.sub_zero,
      TauCeti.qPochhammer_base_zero_succ (b * c / d) k, pow_zero, mul_one, div_one]
    rw [Finset.sum_range_succ _ k]
    simp only [Nat.sub_self, TauCeti.qPochhammer_zero, mul_one,
      TauCeti.qPochhammer_base_zero_succ (d / b), TauCeti.qPochhammer_base_zero_succ (d / c),
      TauCeti.qPochhammer_base_zero_succ d]
    have hmid :
        (∑ m ∈ Finset.range k,
            (1 - d / b) * (1 - d / c) *
              TauCeti.qPochhammer (b * c / d) 0 (k + 1 - (m + 1)) * (b * c / d) ^ (m + 1) /
              (1 - d)) +
          (1 - d / b) * (1 - d / c) * (b * c / d) ^ (k + 1) / (1 - d) =
        ((1 - d / b) * (1 - d / c) / (1 - d)) * (b * c / d) := by
      have hrew :
          (∑ m ∈ Finset.range k,
              (1 - d / b) * (1 - d / c) *
                TauCeti.qPochhammer (b * c / d) 0 (k + 1 - (m + 1)) * (b * c / d) ^ (m + 1) /
                (1 - d)) =
          ((1 - d / b) * (1 - d / c) / (1 - d)) *
            ∑ m ∈ Finset.range k, (1 - b * c / d) * (b * c / d) ^ (m + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m < k := Finset.mem_range.mp hm
        rw [show k + 1 - (m + 1) = (k - m - 1) + 1 by omega,
          TauCeti.qPochhammer_base_zero_succ]
        ring
      rw [hrew,
        show (1 - d / b) * (1 - d / c) * (b * c / d) ^ (k + 1) / (1 - d) =
          ((1 - d / b) * (1 - d / c) / (1 - d)) * (b * c / d) ^ (k + 1) by ring,
        ← mul_add, sum_one_sub_mul_pow_add_pow]
    rw [hmid]
    field_simp [hb, hc, hd, hdn]
    ring

/-- Convolution form of the $q$-Pfaff--Saalschütz identity over any field `K`: for $b, c, d \ne 0$,
$(q; q)_n \ne 0$, and $(d; q)_n \ne 0$,
$\sum_{j = 0}^n \frac{(d / b; q)_j (d / c; q)_j (b c / d; q)_{n - j} (b c / d)^j}
{(q; q)_j (d; q)_j (q; q)_{n - j}} = \frac{(b; q)_n (c; q)_n}{(q; q)_n (d; q)_n}$. -/
theorem sum_qSaalschutz_conv {K : Type*} [Field K] {b c d q : K}
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (hdn : TauCeti.qPochhammer d q n ≠ 0) :
    (∑ j ∈ Finset.range (n + 1),
      TauCeti.qPochhammer (d / b) q j * TauCeti.qPochhammer (d / c) q j *
        TauCeti.qPochhammer (b * c / d) q (n - j) * (b * c / d) ^ j /
        (TauCeti.qPochhammer q q j * TauCeti.qPochhammer d q j *
          TauCeti.qPochhammer q q (n - j))) =
      TauCeti.qPochhammer b q n * TauCeti.qPochhammer c q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer d q n) := by
  by_cases hq : q = 0
  · subst hq; exact sum_qSaalschutz_conv_zero hb hc hd hdn
  let G : ℕ → ℕ → K := fun j i ↦
    ((-1 : K) ^ i * q ^ (i.choose 2) * (d / c) ^ i * TauCeti.qPochhammer c q i /
        (TauCeti.qPochhammer q q i * TauCeti.qPochhammer d q i)) *
      (TauCeti.qPochhammer (d / b) q j * TauCeti.qPochhammer (b * c / d) q (n - j) *
        (b * c / d) ^ j /
        (TauCeti.qPochhammer q q (j - i) * TauCeti.qPochhammer q q (n - j)))
  have hexpand : ∀ j ∈ Finset.range (n + 1),
      TauCeti.qPochhammer (d / b) q j * TauCeti.qPochhammer (d / c) q j *
          TauCeti.qPochhammer (b * c / d) q (n - j) * (b * c / d) ^ j /
          (TauCeti.qPochhammer q q j * TauCeti.qPochhammer d q j *
            TauCeti.qPochhammer q q (n - j)) =
        ∑ i ∈ Finset.range (j + 1), G j i := fun j hj ↦ by
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hqj : TauCeti.qPochhammer q q j ≠ 0 := qPochhammer_ne_zero_of_le hjn hqn
    have hdj : TauCeti.qPochhammer d q j ≠ 0 := qPochhammer_ne_zero_of_le hjn hdn
    have hqnj : TauCeti.qPochhammer q q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) hqn
    have hchu := sum_qChuVandermonde (b := c) (c := d) hq hc hqj hdj
    have hfac :
        TauCeti.qPochhammer (d / b) q j * TauCeti.qPochhammer (d / c) q j *
            TauCeti.qPochhammer (b * c / d) q (n - j) * (b * c / d) ^ j /
            (TauCeti.qPochhammer q q j * TauCeti.qPochhammer d q j *
              TauCeti.qPochhammer q q (n - j)) =
          (TauCeti.qPochhammer (d / c) q j / TauCeti.qPochhammer d q j) *
            (TauCeti.qPochhammer (d / b) q j * TauCeti.qPochhammer (b * c / d) q (n - j) *
              (b * c / d) ^ j /
              (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (n - j))) := by
      field_simp [hqj, hdj, hqnj]
    rw [hfac, ← hchu, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hqi : TauCeti.qPochhammer q q i ≠ 0 := qPochhammer_ne_zero_of_le hij hqj
    have hdi : TauCeti.qPochhammer d q i ≠ 0 := qPochhammer_ne_zero_of_le hij hdj
    have hqji : TauCeti.qPochhammer q q (j - i) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le j i) hqj
    have hqpow : q ^ (j * i) ≠ 0 := pow_ne_zero (j * i) hq
    have harg : (d * q ^ j / c) ^ i = (d / c) ^ i * q ^ (j * i) := by
      rw [div_eq_mul_inv, mul_right_comm d (q ^ j) c⁻¹, ← div_eq_mul_inv, mul_pow, pow_mul]
    rw [qPochhammer_inv_pow_eq hq hij hqji, harg]
    dsimp only [G]
    field_simp [hqj, hqnj, hqi, hdi, hqji, hqpow]
  rw [Finset.sum_congr rfl hexpand, sum_range_triangular_swap]
  have hinner : ∀ i ∈ Finset.range (n + 1),
      (∑ m ∈ Finset.range (n - i + 1), G (i + m) i) =
        TauCeti.qPochhammer c q n / TauCeti.qPochhammer q q n *
          (TauCeti.qPochhammer ((q ^ n)⁻¹) q i * TauCeti.qPochhammer (d / b) q i /
            (TauCeti.qPochhammer q q i * TauCeti.qPochhammer d q i) *
            (d * q ^ n / (d / b)) ^ i) := fun i hi ↦ by
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hqi : TauCeti.qPochhammer q q i ≠ 0 := qPochhammer_ne_zero_of_le hin hqn
    have hdi : TauCeti.qPochhammer d q i ≠ 0 := qPochhammer_ne_zero_of_le hin hdn
    have hqni : TauCeti.qPochhammer q q (n - i) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n i) hqn
    have hstep : ∀ m ∈ Finset.range (n - i + 1),
        G (i + m) i =
          ((-1 : K) ^ i * q ^ (i.choose 2) * (d / c) ^ i * TauCeti.qPochhammer c q i *
              TauCeti.qPochhammer (d / b) q i * (b * c / d) ^ i /
              (TauCeti.qPochhammer q q i * TauCeti.qPochhammer d q i)) *
            (TauCeti.qPochhammer (d / b * q ^ i) q m *
              TauCeti.qPochhammer (b * c / d) q (n - i - m) * (b * c / d) ^ m /
              (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (n - i - m))) := fun m _ ↦ by
      dsimp only [G]
      rw [Nat.add_sub_cancel_left, show n - (i + m) = n - i - m by omega,
        TauCeti.qPochhammer_add (d / b) q i m, pow_add (b * c / d) i m]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
      sum_qVandermonde_conv (d / b * q ^ i) (b * c / d) q hqni,
      show d / b * q ^ i * (b * c / d) = c * q ^ i by field_simp [hb, hd]]
    have hc_add : TauCeti.qPochhammer c q i * TauCeti.qPochhammer (c * q ^ i) q (n - i) =
        TauCeti.qPochhammer c q n := by
      simpa only [Nat.add_sub_of_le hin] using (TauCeti.qPochhammer_add c q i (n - i)).symm
    have hprod_pow : (d / c) ^ i * (b * c / d) ^ i = b ^ i := by
      rw [← mul_pow, show (d / c) * (b * c / d) = b by field_simp [hc, hd]]
    have harg_b : (d * q ^ n / (d / b)) ^ i = b ^ i * q ^ (n * i) := by
      rw [show d * q ^ n / (d / b) = b * q ^ n by field_simp [hb, hd], mul_pow, pow_mul]
    have hqpow : q ^ (n * i) ≠ 0 := pow_ne_zero (n * i) hq
    rw [qPochhammer_inv_pow_eq hq hin hqni, harg_b]
    calc ((-1 : K) ^ i * q ^ i.choose 2 * (d / c) ^ i * TauCeti.qPochhammer c q i *
              TauCeti.qPochhammer (d / b) q i * (b * c / d) ^ i /
              (TauCeti.qPochhammer q q i * TauCeti.qPochhammer d q i)) *
            (TauCeti.qPochhammer (c * q ^ i) q (n - i) / TauCeti.qPochhammer q q (n - i))
        = (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (c * q ^ i) q (n - i)) *
            ((-1 : K) ^ i * q ^ i.choose 2 * ((d / c) ^ i * (b * c / d) ^ i) *
              TauCeti.qPochhammer (d / b) q i) /
            (TauCeti.qPochhammer q q i * TauCeti.qPochhammer d q i *
              TauCeti.qPochhammer q q (n - i)) := by ring
      _ = TauCeti.qPochhammer c q n *
            ((-1 : K) ^ i * q ^ i.choose 2 * b ^ i * TauCeti.qPochhammer (d / b) q i) /
            (TauCeti.qPochhammer q q i * TauCeti.qPochhammer d q i *
              TauCeti.qPochhammer q q (n - i)) := by rw [hc_add, hprod_pow]
      _ = _ := by field_simp [hqn, hqi, hdi, hqni, hqpow]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    sum_qChuVandermonde (b := d / b) (c := d) hq (div_ne_zero hd hb) hqn hdn,
    show d / (d / b) = b by field_simp [hb, hd]]
  field_simp [hqn, hdn]

private lemma choose_two_succ_add_self (j : ℕ) :
    (j + 1).choose 2 + j.choose 2 = j * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (j + 2).choose 2 = (j + 1).choose 2 + (j + 1) := by
      rw [Nat.choose_succ_succ' (j + 1) 1, Nat.choose_one_right, add_comm]
    have h2 : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, add_comm]
    rw [h1]
    calc (j + 1).choose 2 + (j + 1) + (j + 1).choose 2
        = ((j + 1).choose 2 + j.choose 2) + 2 * j + 1 := by rw [h2]; ring
      _ = (j + 1) * (j + 1) := by rw [ih]; ring

/-- Terminating balanced ${}_3\phi_2$ Pfaff--Saalschütz summation formula (Gasper--Rahman
`(II.12)`) over any normed field `𝕜`: for $q, a, b, c \ne 0$, $(q; q)_n \ne 0$, $(c; q)_n \ne 0$,
and $(c / (a b); q)_n \ne 0$,
${}_3\phi_2(q^{-n}, a, b; c, a b q^{1 - n} / c; q, q) =
\frac{(c / a; q)_n (c / b; q)_n}{(c; q)_n (c / (a b); q)_n}$. -/
theorem phi32_qSaalschutz {𝕜 : Type*} [NormedField 𝕜] {a b c q : 𝕜}
    (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {n : ℕ}
    (hqn : TauCeti.qPochhammer q q n ≠ 0) (hcn : TauCeti.qPochhammer c q n ≠ 0)
    (hcab : TauCeti.qPochhammer (c / (a * b)) q n ≠ 0) :
    phi32 ((q ^ n)⁻¹) a b c (a * b * q * (q ^ n)⁻¹ / c) q q =
      TauCeti.qPochhammer (c / a) q n * TauCeti.qPochhammer (c / b) q n /
        (TauCeti.qPochhammer c q n * TauCeti.qPochhammer (c / (a * b)) q n) := by
  let u : 𝕜 := c / (a * b)
  let e : 𝕜 := a * b * q * (q ^ n)⁻¹ / c
  have hu : u ≠ 0 := div_ne_zero hc (mul_ne_zero ha hb)
  rw [phi32_inv_pow_eq_sum_range hq n a b c e q]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q j * TauCeti.qPochhammer a q j *
          TauCeti.qPochhammer b q j /
        (TauCeti.qPochhammer q q j *
          (TauCeti.qPochhammer c q j * TauCeti.qPochhammer e q j))) * q ^ j =
        (TauCeti.qPochhammer q q n / TauCeti.qPochhammer u q n) *
          (TauCeti.qPochhammer (c / (c / a)) q j * TauCeti.qPochhammer (c / (c / b)) q j *
            TauCeti.qPochhammer ((c / a) * (c / b) / c) q (n - j) *
            ((c / a) * (c / b) / c) ^ j /
            (TauCeti.qPochhammer q q j * TauCeti.qPochhammer c q j *
              TauCeti.qPochhammer q q (n - j))) := fun j hj ↦ by
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hqj : TauCeti.qPochhammer q q j ≠ 0 := qPochhammer_ne_zero_of_le hjn hqn
    have hcj : TauCeti.qPochhammer c q j ≠ 0 := qPochhammer_ne_zero_of_le hjn hcn
    have hqnj : TauCeti.qPochhammer q q (n - j) ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.sub_le n j) hqn
    have hu_split : TauCeti.qPochhammer u q n =
        TauCeti.qPochhammer u q (n - j) * TauCeti.qPochhammer (u * q ^ (n - j)) q j := by
      simpa only [Nat.sub_add_cancel hjn] using TauCeti.qPochhammer_add u q (n - j) j
    have hu_tail : TauCeti.qPochhammer (u * q ^ (n - j)) q j ≠ 0 :=
      right_ne_zero_of_mul (hu_split ▸ hcab)
    let t : 𝕜 := q * (u * q ^ (n - j))⁻¹
    have ht : t ≠ 0 := mul_ne_zero hq (inv_ne_zero (mul_ne_zero hu (pow_ne_zero _ hq)))
    have hte : t * (q ^ j)⁻¹ = e := by
      dsimp only [t, u, e]
      have hqn_split : q ^ (n - j) * q ^ j = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hjn]
      field_simp [hq, ha, hb, hc, pow_ne_zero n hq, pow_ne_zero j hq, pow_ne_zero (n - j) hq]
      exact hqn_split.symm
    have hqt : q / t = u * q ^ (n - j) := by
      dsimp only [t]; field_simp [hq, hu, pow_ne_zero (n - j) hq]
    have he_eq : TauCeti.qPochhammer e q j =
        (-1 : 𝕜) ^ j * t ^ j * (q ^ ((j + 1).choose 2))⁻¹ *
          TauCeti.qPochhammer (u * q ^ (n - j)) q j := by
      rw [← hte, qPochhammer_mul_inv_pow_eq hq ht j, hqt]
    have hej : TauCeti.qPochhammer e q j ≠ 0 := by
      rw [he_eq]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num)) (pow_ne_zero j ht))
          (inv_ne_zero (pow_ne_zero _ hq))) hu_tail
    have hpow_id : t ^ j * u ^ j * q ^ (n * j) =
        q ^ ((j + 1).choose 2) * (q ^ (j.choose 2) * q ^ j) := by
      have hbase : t * u * q ^ n = q * q ^ j := by
        dsimp only [t]
        have hqn_split : q ^ (n - j) * q ^ j = q ^ n := by rw [← pow_add, Nat.sub_add_cancel hjn]
        rw [← hqn_split]
        field_simp [hu, pow_ne_zero (n - j) hq]
      calc t ^ j * u ^ j * q ^ (n * j)
          = (t * u * q ^ n) ^ j := by rw [pow_mul, ← mul_pow, ← mul_pow]
        _ = (q * q ^ j) ^ j := by rw [hbase]
        _ = q ^ j * q ^ (j * j) := by rw [mul_pow, ← pow_mul]
        _ = q ^ ((j + 1).choose 2) * (q ^ (j.choose 2) * q ^ j) := by
              rw [← choose_two_succ_add_self j, pow_add]; ring
    have hratio :
        TauCeti.qPochhammer ((q ^ n)⁻¹) q j * q ^ j *
            TauCeti.qPochhammer q q (n - j) * TauCeti.qPochhammer u q n =
          TauCeti.qPochhammer e q j * TauCeti.qPochhammer u q (n - j) *
            u ^ j * TauCeti.qPochhammer q q n := by
      have hinv := qPochhammer_inv_pow_mul hq hjn
      have hqnj_pow : q ^ (n * j) ≠ 0 := pow_ne_zero (n * j) hq
      apply mul_right_cancel₀ hqnj_pow
      calc TauCeti.qPochhammer ((q ^ n)⁻¹) q j * q ^ j *
              TauCeti.qPochhammer q q (n - j) * TauCeti.qPochhammer u q n * q ^ (n * j)
          = (TauCeti.qPochhammer ((q ^ n)⁻¹) q j * TauCeti.qPochhammer q q (n - j) *
              q ^ (n * j)) * q ^ j * TauCeti.qPochhammer u q n := by ring
        _ = (-1 : 𝕜) ^ j * (q ^ (j.choose 2) * q ^ j) *
              TauCeti.qPochhammer q q n * TauCeti.qPochhammer u q n := by rw [hinv]; ring
        _ = (-1 : 𝕜) ^ j * (q ^ ((j + 1).choose 2))⁻¹ *
              (q ^ ((j + 1).choose 2) * (q ^ (j.choose 2) * q ^ j)) *
              TauCeti.qPochhammer q q n * TauCeti.qPochhammer u q n := by
              linear_combination -((-1 : 𝕜) ^ j * (q ^ (j.choose 2) * q ^ j) *
                TauCeti.qPochhammer q q n * TauCeti.qPochhammer u q n) *
                inv_mul_cancel₀ (pow_ne_zero ((j + 1).choose 2) hq)
        _ = (-1 : 𝕜) ^ j * (q ^ ((j + 1).choose 2))⁻¹ * (t ^ j * u ^ j * q ^ (n * j)) *
              TauCeti.qPochhammer q q n *
              (TauCeti.qPochhammer u q (n - j) *
                TauCeti.qPochhammer (u * q ^ (n - j)) q j) := by rw [← hpow_id, hu_split]
        _ = _ := by rw [he_eq]; ring
    have hca : c / (c / a) = a := by field_simp [ha, hc]
    have hcb : c / (c / b) = b := by field_simp [hb, hc]
    have hcab_eq : (c / a) * (c / b) / c = u := by dsimp only [u]; field_simp [ha, hb, hc]
    rw [hca, hcb, hcab_eq, div_mul_eq_mul_div₀, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hqj (mul_ne_zero hcj hej))
        (mul_ne_zero hcab (mul_ne_zero (mul_ne_zero hqj hcj) hqnj))]
    linear_combination TauCeti.qPochhammer a q j * TauCeti.qPochhammer b q j *
      TauCeti.qPochhammer q q j * TauCeti.qPochhammer c q j * hratio
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_qSaalschutz_conv (div_ne_zero hc ha) (div_ne_zero hc hb) hc hqn hcn]
  dsimp only [u]
  field_simp [hqn, hcn, hcab]

end FiniteConvolutions

/-! ### Hall's and Sears's non-terminating ${}_3\phi_2$ transformations -/

section Transformations

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Hall's ${}_3\phi_2$ transformation formula (Gasper--Rahman `(III.9)`, Hall 1936) over any
complete normed field `𝕜`: for $\lVert q \rVert < 1$, $a, b, c, d \ne 0$,
$\lVert d e / (a b c) \rVert < 1$, $\lVert e / a \rVert < 1$, $d q^k \ne 1$, $(e; q)_\infty \ne 0$,
and $(d e / (b c)) q^k \ne 1$,
${}_3\phi_2(a, b, c; d, e; q, d e / (a b c)) =
\frac{(e / a; q)_\infty (d e / (b c); q)_\infty}{(e; q)_\infty (d e / (a b c); q)_\infty}
{}_3\phi_2(a, d / b, d / c; d, d e / (b c); q, e / a)$. -/
theorem phi32_hall_transform {a b c d e q : 𝕜}
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hz : ‖d * e / (a * b * c)‖ < 1) (hea : ‖e / a‖ < 1)
    (hd_ne : ∀ k : ℕ, d * q ^ k ≠ 1)
    (he_inf : TauCeti.qPochhammerInf e q ≠ 0)
    (hdebc_ne : ∀ k : ℕ, d * e / (b * c) * q ^ k ≠ 1) :
    phi32 a b c d e q (d * e / (a * b * c)) =
      (TauCeti.qPochhammerInf (e / a) q * TauCeti.qPochhammerInf (d * e / (b * c)) q /
        (TauCeti.qPochhammerInf e q * TauCeti.qPochhammerInf (d * e / (a * b * c)) q)) *
        phi32 a (d / b) (d / c) d (d * e / (b * c)) q (e / a) := by
  set z : 𝕜 := d * e / (a * b * c)
  have hd_inf : TauCeti.qPochhammerInf d q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq hd_ne
  have hq_inf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hz_inf : TauCeti.qPochhammerInf z q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have hbcz : b * c / d * z = e / a := by dsimp only [z]; field_simp [ha, hb, hc, hd]
  have haz : a * z = d * e / (b * c) := by dsimp only [z]; field_simp [ha, hb, hc]
  let F : ℕ → ℕ → 𝕜 := fun n j ↦
    (TauCeti.qPochhammer a q n / TauCeti.qPochhammer e q n) * z ^ n *
      (TauCeti.qPochhammer (d / b) q j * TauCeti.qPochhammer (d / c) q j *
        TauCeti.qPochhammer (b * c / d) q (n - j) * (b * c / d) ^ j /
        (TauCeti.qPochhammer q q j * TauCeti.qPochhammer d q j *
          TauCeti.qPochhammer q q (n - j)))
  have hF_diag : ∀ j m : ℕ,
      F (j + m) j =
        (TauCeti.qPochhammer (d / b) q j * TauCeti.qPochhammer (d / c) q j *
          TauCeti.qPochhammer (b * c / d) q m * TauCeti.qPochhammer a q (j + m)) *
          ((TauCeti.qPochhammer q q j)⁻¹ * (TauCeti.qPochhammer d q j)⁻¹ *
            (TauCeti.qPochhammer q q m)⁻¹ * (TauCeti.qPochhammer e q (j + m))⁻¹) *
          ((e / a) ^ j * z ^ m) := fun j m ↦ by
    dsimp only [F]
    rw [Nat.add_sub_cancel_left, pow_add z j m, ← hbcz, mul_pow]
    ring
  have hF_sum : Summable fun p : ℕ × ℕ ↦ F (p.1 + p.2) p.1 := by
    let C₁ : ℝ := Real.exp (‖d / b‖ / (1 - ‖q‖)) * Real.exp (‖d / c‖ / (1 - ‖q‖)) *
      Real.exp (‖b * c / d‖ / (1 - ‖q‖)) * Real.exp (‖a‖ / (1 - ‖q‖))
    let Cq : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
    let Cd : ℝ := (1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖
    let Ce : ℝ := (1 + ‖e‖) * Real.exp (‖e‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf e q‖
    let C : ℝ := C₁ * (Cq * Cd * Cq * Ce)
    have hgeom : Summable fun p : ℕ × ℕ ↦ ‖e / a‖ ^ p.1 * ‖z‖ ^ p.2 :=
      (summable_geometric_of_lt_one (norm_nonneg _) hea).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg _) hz)
        (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hgeom.mul_left C)
    rw [hF_diag]
    have h1 := norm_qPochhammer_le_exp (d / b) hq p.1
    have h2 := norm_qPochhammer_le_exp (d / c) hq p.1
    have h3 := norm_qPochhammer_le_exp (b * c / d) hq p.2
    have h4 := norm_qPochhammer_le_exp a hq (p.1 + p.2)
    have h5 := norm_inv_qPochhammer_le hq hq_inf p.1
    have h6 := norm_inv_qPochhammer_le hq hd_inf p.1
    have h7 := norm_inv_qPochhammer_le hq hq_inf p.2
    have h8 := norm_inv_qPochhammer_le hq he_inf (p.1 + p.2)
    simp only [norm_mul, norm_pow]
    dsimp only [C, C₁, Cq, Cd, Ce]
    gcongr
  have hlhs : phi32 a b c d e q z = ∑' n : ℕ, ∑ j ∈ Finset.range (n + 1), F n j := by
    rw [phi32_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [← Finset.mul_sum,
      sum_qSaalschutz_conv hb hc hd (qPochhammer_self_ne_zero_of_norm_lt_one hq n)
        (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hd_inf n)]
    ring
  have hrhs_row : ∀ j : ℕ,
      (∑' m : ℕ, F (j + m) j) =
        (TauCeti.qPochhammerInf (e / a) q * TauCeti.qPochhammerInf (d * e / (b * c)) q /
          (TauCeti.qPochhammerInf e q * TauCeti.qPochhammerInf z q)) *
          ((TauCeti.qPochhammer a q j * TauCeti.qPochhammer (d / b) q j *
              TauCeti.qPochhammer (d / c) q j /
            (TauCeti.qPochhammer q q j *
              (TauCeti.qPochhammer d q j * TauCeti.qPochhammer (d * e / (b * c)) q j))) *
            (e / a) ^ j) := fun j ↦ by
    have he_fac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq e j
    have hej_ne : TauCeti.qPochhammer e q j ≠ 0 := left_ne_zero_of_mul (he_fac ▸ he_inf)
    have heqj_inf : TauCeti.qPochhammerInf (e * q ^ j) q ≠ 0 :=
      right_ne_zero_of_mul (he_fac ▸ he_inf)
    have hdebc_fac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (d * e / (b * c)) j
    have hdebc_j_ne : TauCeti.qPochhammer (d * e / (b * c)) q j ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hdebc_ne k
    have habx : b * c / d * (a * q ^ j) * z = e * q ^ j := by
      calc b * c / d * (a * q ^ j) * z = (b * c / d * z) * a * q ^ j := by ring
        _ = e * q ^ j := by rw [hbcz, div_mul_cancel₀ e ha]
    have hg := tsum_qGauss (b * c / d) (a * q ^ j) hq hz (habx.symm ▸ heqj_inf)
    rw [habx, hbcz, show a * q ^ j * z = d * e / (b * c) * q ^ j by rw [← haz]; ring] at hg
    have hpull : ∀ m : ℕ,
        F (j + m) j =
          (TauCeti.qPochhammer a q j * TauCeti.qPochhammer (d / b) q j *
              TauCeti.qPochhammer (d / c) q j * (e / a) ^ j /
              (TauCeti.qPochhammer q q j * TauCeti.qPochhammer d q j *
                TauCeti.qPochhammer e q j)) *
            (TauCeti.qPochhammer (b * c / d) q m * TauCeti.qPochhammer (a * q ^ j) q m /
              (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (e * q ^ j) q m) * z ^ m) :=
        fun m ↦ by
      dsimp only [F]
      rw [Nat.add_sub_cancel_left, TauCeti.qPochhammer_add a q j m,
        TauCeti.qPochhammer_add e q j m, pow_add z j m, ← hbcz, mul_pow]
      ring
    rw [tsum_congr hpull, tsum_mul_left, hg, he_fac, hdebc_fac]
    have hqj_ne := qPochhammer_self_ne_zero_of_norm_lt_one hq j
    have hdj_ne := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hd_inf j
    have hrhs_mul :
        (TauCeti.qPochhammer a q j * TauCeti.qPochhammer (d / b) q j *
            TauCeti.qPochhammer (d / c) q j /
          (TauCeti.qPochhammer q q j *
            (TauCeti.qPochhammer d q j * TauCeti.qPochhammer (d * e / (b * c)) q j))) *
          (e / a) ^ j =
        (TauCeti.qPochhammer a q j * TauCeti.qPochhammer (d / b) q j *
            TauCeti.qPochhammer (d / c) q j * (e / a) ^ j) /
          (TauCeti.qPochhammer q q j *
            (TauCeti.qPochhammer d q j * TauCeti.qPochhammer (d * e / (b * c)) q j)) := by ring
    rw [hrhs_mul, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hqj_ne hdj_ne) hej_ne)
          (mul_ne_zero hz_inf heqj_inf))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hej_ne heqj_inf) hz_inf)
          (mul_ne_zero hqj_ne (mul_ne_zero hdj_ne hdebc_j_ne)))]
    ring
  rw [hlhs, tsum_range_triangular hF_sum, tsum_congr hrhs_row, tsum_mul_left, phi32_eq_tsum]

/-- Sears's ${}_3\phi_2$ transformation formula (Gasper--Rahman `(III.10)`, Sears 1951) over any
complete normed field `𝕜`: for $\lVert q \rVert < 1$, $a, b, c, d, e \ne 0$,
$\lVert d e / (a b c) \rVert < 1$, $\lVert e / a \rVert < 1$, $\lVert b \rVert < 1$, and
nonvanishing lower parameters $d q^k \ne 1$, $e q^k \ne 1$, $(d e / (a b)) q^k \ne 1$, and
$(d e / (b c)) q^k \ne 1$,
${}_3\phi_2(a, b, c; d, e; q, d e / (a b c)) =
\frac{(b; q)_\infty (d e / (a b); q)_\infty (d e / (b c); q)_\infty}
{(d; q)_\infty (e; q)_\infty (d e / (a b c); q)_\infty}
{}_3\phi_2(d / b, e / b, d e / (a b c); d e / (a b), d e / (b c); q, b)$. -/
theorem phi32_sears_transform {a b c d e q : 𝕜}
    (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hz : ‖d * e / (a * b * c)‖ < 1) (hea : ‖e / a‖ < 1) (hb1 : ‖b‖ < 1)
    (hd_ne : ∀ k : ℕ, d * q ^ k ≠ 1) (he_ne : ∀ k : ℕ, e * q ^ k ≠ 1)
    (hdeab_ne : ∀ k : ℕ, d * e / (a * b) * q ^ k ≠ 1)
    (hdebc_ne : ∀ k : ℕ, d * e / (b * c) * q ^ k ≠ 1) :
    phi32 a b c d e q (d * e / (a * b * c)) =
      (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (d * e / (a * b)) q *
          TauCeti.qPochhammerInf (d * e / (b * c)) q /
        (TauCeti.qPochhammerInf d q * TauCeti.qPochhammerInf e q *
          TauCeti.qPochhammerInf (d * e / (a * b * c)) q)) *
        phi32 (d / b) (e / b) (d * e / (a * b * c)) (d * e / (a * b)) (d * e / (b * c)) q b := by
  have hd_inf : TauCeti.qPochhammerInf d q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq hd_ne
  have he_inf : TauCeti.qPochhammerInf e q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq he_ne
  have hz_inf : TauCeti.qPochhammerInf (d * e / (a * b * c)) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have hea_inf : TauCeti.qPochhammerInf (e / a) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hea
  have hh1 := phi32_hall_transform hq ha hb hc hd hz hea hd_ne he_inf hdebc_ne
  rw [phi32_comm_12 a (d / b) (d / c), phi32_lower_comm (d / b) a (d / c) d] at hh1
  have hz2 : d * e / (b * c) * d / (d / b * a * (d / c)) = e / a := by
    field_simp [ha, hb, hc, hd]
  have hea2 : d / (d / b) = b := by field_simp [hb, hd]
  have hdebc2 : d * e / (b * c) * d / (a * (d / c)) = d * e / (a * b) := by
    field_simp [ha, hb, hc, hd]
  have hh2 := phi32_hall_transform (a := d / b) (b := a) (c := d / c)
    (d := d * e / (b * c)) (e := d) (q := q)
    hq (div_ne_zero hd hb) ha (div_ne_zero hd hc)
    (div_ne_zero (mul_ne_zero hd he) (mul_ne_zero hb hc))
    (hz2.symm ▸ hea) (hea2.symm ▸ hb1) hdebc_ne hd_inf (hdebc2.symm ▸ hdeab_ne)
  rw [hz2, hea2, hdebc2,
    show d * e / (b * c) / a = d * e / (a * b * c) by field_simp [ha, hb, hc],
    show d * e / (b * c) / (d / c) = e / b by field_simp [hb, hc, hd],
    phi32_comm_23 (d / b) (d * e / (a * b * c)) (e / b),
    phi32_lower_comm (d / b) (e / b) (d * e / (a * b * c)) (d * e / (b * c))] at hh2
  rw [hh1, hh2, ← mul_assoc]
  congr 1
  field_simp [hd_inf, he_inf, hz_inf, hea_inf]

end Transformations

/-! ### Concrete non-vacuity and non-degeneracy witness -/

section Witness

/-- Concrete non-terminating witness on `ℝ` at $(a, b, c, d, e, q) =
(-2, 1 / 4, -2, -1 / 2, -1 / 2, 1 / 4)$ simultaneously instantiating both Hall's and Sears's
${}_3\phi_2$ transformations with $1 < {}_3\phi_2(-2, 1 / 4, -2; -1 / 2, -1 / 2; 1 / 4, 1 / 4)$. -/
theorem phi32_hall_sears_witness :
    1 < phi32 (-2 : ℝ) (1 / 4) (-2) (-1 / 2) (-1 / 2) (1 / 4) (1 / 4) ∧
    phi32 (-2 : ℝ) (1 / 4) (-2) (-1 / 2) (-1 / 2) (1 / 4) (1 / 4) =
      (TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) /
        TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)) *
        phi32 (-2 : ℝ) (-2) (1 / 4) (-1 / 2) (-1 / 2) (1 / 4) (1 / 4) ∧
    phi32 (-2 : ℝ) (1 / 4) (-2) (-1 / 2) (-1 / 2) (1 / 4) (1 / 4) =
      phi32 (-2 : ℝ) (-2) (1 / 4) (-1 / 2) (-1 / 2) (1 / 4) (1 / 4) := by
  have hq : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hneg_ne : ∀ k : ℕ, (-1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ≠ 1 := fun k hk ↦ by
    have hle : (-1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (by norm_num) k)
    linarith
  have he_inf : TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq hneg_ne
  have hq_inf : TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hsears := phi32_sears_transform (a := (-2 : ℝ)) (b := 1 / 4) (c := -2)
    (d := -1 / 2) (e := -1 / 2) (q := 1 / 4)
    hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hneg_ne hneg_ne
    (by intro k; simpa only [show (-1 / 2 : ℝ) * (-1 / 2) / (-2 * (1 / 4)) = -1 / 2 by norm_num]
          using hneg_ne k)
    (by intro k; simpa only [show (-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2) = -1 / 2 by norm_num]
          using hneg_ne k)
  rw [show (-1 / 2 : ℝ) * (-1 / 2) / (-2 * (1 / 4)) = -1 / 2 by norm_num,
    show (-1 / 2 : ℝ) * (-1 / 2) / (1 / 4 * -2) = -1 / 2 by norm_num,
    show (-1 / 2 : ℝ) * (-1 / 2) / (-2 * (1 / 4) * -2) = 1 / 4 by norm_num,
    show (-1 / 2 : ℝ) / (1 / 4) = -2 by norm_num] at hsears
  have hpre :
      TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) *
          TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) *
          TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) /
        (TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) *
          TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4) *
          TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)) = 1 := by
    rw [mul_comm (TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)), mul_assoc,
      mul_comm (TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)), ← mul_assoc]
    exact div_self (mul_ne_zero (mul_ne_zero he_inf he_inf) hq_inf)
  rw [hpre, one_mul] at hsears
  have hgt : 1 < phi32 (-2 : ℝ) (1 / 4) (-2) (-1 / 2) (-1 / 2) (1 / 4) (1 / 4) := by
    let f : ℕ → ℝ := fun k ↦
      (TauCeti.qPochhammer (-2 : ℝ) (1 / 4) k * TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k *
          TauCeti.qPochhammer (-2 : ℝ) (1 / 4) k /
        (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k *
          (TauCeti.qPochhammer (-1 / 2 : ℝ) (1 / 4) k *
            TauCeti.qPochhammer (-1 / 2 : ℝ) (1 / 4) k))) * (1 / 4 : ℝ) ^ k
    have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ by
      dsimp only [f]
      have p1 := TauCeti.qPochhammer_pos (a := (-2 : ℝ)) (q := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) k
      have p2 := TauCeti.qPochhammer_pos (a := (1 / 4 : ℝ)) (q := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) k
      have p3 := TauCeti.qPochhammer_pos (a := (-1 / 2 : ℝ)) (q := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) k
      positivity
    have hf_sum : Summable f := by
      let C₁ : ℝ := Real.exp (‖(-2 : ℝ)‖ / (1 - ‖(1 / 4 : ℝ)‖)) *
        Real.exp (‖(1 / 4 : ℝ)‖ / (1 - ‖(1 / 4 : ℝ)‖)) *
        Real.exp (‖(-2 : ℝ)‖ / (1 - ‖(1 / 4 : ℝ)‖))
      let Cq : ℝ := (1 + ‖(1 / 4 : ℝ)‖) * Real.exp (‖(1 / 4 : ℝ)‖ / (1 - ‖(1 / 4 : ℝ)‖)) /
        ‖TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4)‖
      let Ce : ℝ := (1 + ‖(-1 / 2 : ℝ)‖) * Real.exp (‖(-1 / 2 : ℝ)‖ / (1 - ‖(1 / 4 : ℝ)‖)) /
        ‖TauCeti.qPochhammerInf (-1 / 2 : ℝ) (1 / 4)‖
      refine Summable.of_nonneg_of_le (fun k ↦ (hf_pos k).le) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg (1 / 4 : ℝ)) hq).mul_left
          (C₁ * (Cq * Ce * Ce)))
      have h1 := norm_qPochhammer_le_exp (-2 : ℝ) hq k
      have h2 := norm_qPochhammer_le_exp (1 / 4 : ℝ) hq k
      have h3 := norm_inv_qPochhammer_le hq hq_inf k
      have h4 := norm_inv_qPochhammer_le hq he_inf k
      rw [← Real.norm_of_nonneg (hf_pos k).le]
      dsimp only [f, C₁, Cq, Ce]
      rw [div_eq_mul_inv, mul_inv, mul_inv, mul_assoc]
      simp only [norm_mul, norm_pow]
      calc (‖TauCeti.qPochhammer (-2 : ℝ) (1 / 4) k‖ *
              ‖TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k‖ *
              ‖TauCeti.qPochhammer (-2 : ℝ) (1 / 4) k‖) *
            ((‖(TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k)⁻¹‖ *
              (‖(TauCeti.qPochhammer (-1 / 2 : ℝ) (1 / 4) k)⁻¹‖ *
                ‖(TauCeti.qPochhammer (-1 / 2 : ℝ) (1 / 4) k)⁻¹‖)) *
              ‖(1 / 4 : ℝ)‖ ^ k)
          = (‖TauCeti.qPochhammer (-2 : ℝ) (1 / 4) k‖ *
              ‖TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k‖ *
              ‖TauCeti.qPochhammer (-2 : ℝ) (1 / 4) k‖) *
            (‖(TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) k)⁻¹‖ *
              ‖(TauCeti.qPochhammer (-1 / 2 : ℝ) (1 / 4) k)⁻¹‖ *
              ‖(TauCeti.qPochhammer (-1 / 2 : ℝ) (1 / 4) k)⁻¹‖) *
            ‖(1 / 4 : ℝ)‖ ^ k := by ring
        _ ≤ _ := by gcongr
    rw [phi32_eq_tsum]
    change 1 < ∑' k : ℕ, f k
    have hle := hf_sum.sum_le_tsum ({0, 1} : Finset ℕ) (fun k _ ↦ (hf_pos k).le)
    rw [Finset.sum_pair (by decide)] at hle
    have hf0 : f 0 = 1 := by simp [f]
    linarith [hf_pos 1]
  refine ⟨hgt, ?_, hsears⟩
  rw [div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq), one_mul, hsears]

end Witness

end QCalculus
