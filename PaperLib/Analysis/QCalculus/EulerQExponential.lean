/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QCalculus.Hahn
public import PaperLib.Analysis.QCalculus.Laguerre
public import PaperLib.Analysis.QCalculus.QGauss

import PaperLib.RingTheory.HabiroRing.QFallingFactorial

/-!
# Euler $q$-Exponentials, $q$-Binomial Inversion, and Rogers--Szegő Extensions

Reusable theory of Gaussian $q$-binomial product and base-inversion laws, Euler's first and second
$q$-exponential functions $\mathrm{e}_q(z)$ and $\mathrm{E}_q(z)$, extension properties of the
homogeneous Rogers--Szegő polynomials $\mathrm{r}_n(x, y \mid q)$, and the Gaussian $q$-binomial
expansion of sign-reversed Stieltjes--Wigert polynomials $\mathrm{S}_n(-x; q)$ over semirings,
fields, and complete normed fields.

## Main declarations

* `QAnalogue.qBinom_mul_qBinom`: characteristic-free Gaussian $q$-binomial product identity
  $\binom{n}{i}_q \binom{i}{k}_q = \binom{n}{k}_q \binom{n - k}{i - k}_q$ for $k \le i$ over any
  semiring.
* `QCalculus.qBinom_inv`: base-inversion identity
  $\binom{n}{k}_{q^{-1}} = (q^{-1})^{k (n - k)} \binom{n}{k}_q$ for $q \ne 0$ and $k \le n$.
* `QCalculus.qExpFirst`, `QCalculus.qExpSecond`: Euler's first and second $q$-exponential series
  $\mathrm{e}_q(z)$ and $\mathrm{E}_q(z)$, with summability, infinite-product representations
  `QCalculus.qExpFirst_eq_inv_qPochhammerInf` and `QCalculus.qExpSecond_eq_qPochhammerInf_neg`,
  and first-order $q$-difference equations `QCalculus.one_sub_mul_qExpFirst` and
  `QCalculus.qExpSecond_eq_one_add_mul`.
* `QCalculus.rogersSzego_one_right`, `QCalculus.rogersSzego_one_left`,
  `QCalculus.map_rogersSzego`, `QCalculus.continuous_rogersSzego`,
  `QCalculus.rogersSzego_recurrence`: univariate $y = 1$ specialization, $q = 1$ binomial
  specialization, ring-homomorphism functoriality, continuity, and three-term recurrence for
  `QCalculus.rogersSzego`.
* `QCalculus.stieltjesWigert_neg_eq_sum_qBinom`: Gaussian $q$-binomial expansion
  $\mathrm{S}_n(-x; q) = (q; q)_n^{-1} \sum_{k = 0}^n \binom{n}{k}_q q^{k^2} x^k$.

## References

* Ronald Orozco López, *Homogeneous Linear Calculus of Order 1 and a $λ$-Taylor Formula*,
  arXiv:2506.22976 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace QAnalogue

section QBinomProduct

/-- Characteristic-free Gaussian $q$-binomial product identity
$\binom{n}{i}_q \binom{i}{k}_q = \binom{n}{k}_q \binom{n - k}{i - k}_q$ for $k \le i$ in any
semiring `R`. -/
theorem qBinom_mul_qBinom {R : Type*} [Semiring R] (q : R) (n i k : ℕ) (hki : k ≤ i) :
    qBinom q n i * qBinom q i k = qBinom q n k * qBinom q (n - k) (i - k) := by
  rcases le_or_gt i n with hin | hni
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hki
    have hi : i = r + k := by omega
    rw [hi, Nat.add_sub_cancel]
    exact qBinom_mul_qBinom_add q (hi ▸ hin)
  · rw [qBinom_eq_zero_of_lt _ hni, zero_mul]
    rcases lt_or_ge n k with hnk | hkn
    · rw [qBinom_eq_zero_of_lt _ hnk, zero_mul]
    · rw [qBinom_eq_zero_of_lt _ (by omega : n - k < i - k), mul_zero]

end QBinomProduct

end QAnalogue

namespace QCalculus

/-! ### Gaussian $q$-binomial base inversion -/

section QBinomInversion

/-- Base-inversion identity $\binom{n}{k}_{q^{-1}} = (q^{-1})^{k (n - k)} \binom{n}{k}_q$ over
any field `K` with `q ≠ 0` and `k ≤ n`. -/
theorem qBinom_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q⁻¹ n k = (q⁻¹) ^ (k * (n - k)) * QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le hkn with heq | hlt
      · obtain rfl : k = n := Nat.succ.inj heq
        simp
      · have hk1 : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
        have hk0 : k ≤ n := Nat.le_of_succ_le hk1
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = 1 + (n - (k + 1)) := by omega
        have hexp1 : (k + 1) + (k + 1) * (n - (k + 1)) = (k + 1) * (n - k) := by
          rw [hsub2, mul_add, mul_one]
        have hexp2 : (k + 1) * (n - k) = k * (n - k) + (n - k) := by
          rw [add_mul, one_mul]
        rw [QAnalogue.qBinom_succ_succ, ih hk1, ih hk0, hsub1,
          QAnalogue.qBinom_succ_succ' q n k, ← mul_assoc ((q⁻¹) ^ (k + 1)), ← pow_add, hexp1,
          hexp2, pow_add (q⁻¹) (k * (n - k)) (n - k)]
        have hinv : (q⁻¹) ^ (n - k) * q ^ (n - k) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
        calc
          (q⁻¹) ^ (k * (n - k)) * (q⁻¹) ^ (n - k) * QAnalogue.qBinom q n (k + 1) +
              (q⁻¹) ^ (k * (n - k)) * QAnalogue.qBinom q n k
            = (q⁻¹) ^ (k * (n - k)) * (q⁻¹) ^ (n - k) * QAnalogue.qBinom q n (k + 1) +
                ((q⁻¹) ^ (k * (n - k)) * ((q⁻¹) ^ (n - k) * q ^ (n - k))) *
                  QAnalogue.qBinom q n k := by rw [hinv, mul_one]
          _ = (q⁻¹) ^ (k * (n - k)) * (q⁻¹) ^ (n - k) *
                (QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k) := by ring

end QBinomInversion

/-! ### Euler's first and second $q$-exponential functions -/

section EulerQExponentials

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Euler's first $q$-exponential function
$\mathrm{e}_q(z) = \sum_{n = 0}^\infty \frac{z^n}{(q; q)_n}$ over a normed field `𝕜`. -/
noncomputable def qExpFirst (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, z ^ n / TauCeti.qPochhammer q q n

/-- Defining series of `QCalculus.qExpFirst`. -/
theorem qExpFirst_def (q z : 𝕜) :
    qExpFirst q z = ∑' n : ℕ, z ^ n / TauCeti.qPochhammer q q n := by rfl

/-- Evaluation $\mathrm{e}_q(0) = 1$ in any normed field `𝕜`. -/
@[simp, grind =]
theorem qExpFirst_zero_right (q : 𝕜) : qExpFirst q 0 = 1 := by
  rw [qExpFirst_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, zero_div]

/-- Specialization $\mathrm{e}_0(z) = (1 - z)^{-1}$ at $q = 0$ when $\lVert z \rVert < 1$ over a
complete normed field `𝕜`. -/
@[simp, grind =]
theorem qExpFirst_zero_left [CompleteSpace 𝕜] {z : 𝕜} (hz : ‖z‖ < 1) :
    qExpFirst 0 z = (1 - z)⁻¹ := by
  rw [qExpFirst_def, ← one_div]
  have h := tsum_inv_qPochhammer_mul_pow (q := (0 : 𝕜)) (by simp) hz
  simpa only [TauCeti.qPochhammerInf_zero_right] using h

/-- Euler's second $q$-exponential function
$\mathrm{E}_q(z) = \sum_{n = 0}^\infty q^{\binom{n}{2}} \frac{z^n}{(q; q)_n}$ over a normed
field `𝕜`. -/
noncomputable def qExpSecond (q z : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (n.choose 2) * z ^ n / TauCeti.qPochhammer q q n

/-- Defining series of `QCalculus.qExpSecond`. -/
theorem qExpSecond_def (q z : 𝕜) :
    qExpSecond q z = ∑' n : ℕ, q ^ (n.choose 2) * z ^ n / TauCeti.qPochhammer q q n := by rfl

/-- Evaluation $\mathrm{E}_q(0) = 1$ in any normed field `𝕜`. -/
@[simp, grind =]
theorem qExpSecond_zero_right (q : 𝕜) : qExpSecond q 0 = 1 := by
  rw [qExpSecond_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, mul_zero, zero_div]

/-- Specialization $\mathrm{E}_0(z) = 1 + z$ at $q = 0$ in any normed field `𝕜`. -/
@[simp, grind =]
theorem qExpSecond_zero_left (z : 𝕜) : qExpSecond 0 z = 1 + z := by
  rw [qExpSecond_def]
  have hsum : (∑' n : ℕ, (0 : 𝕜) ^ (n.choose 2) * z ^ n / TauCeti.qPochhammer 0 0 n) =
      ∑ n ∈ Finset.range 2, (0 : 𝕜) ^ (n.choose 2) * z ^ n / TauCeti.qPochhammer 0 0 n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have hch : n.choose 2 ≠ 0 := by
      have hpos : 0 < n.choose 2 := Nat.choose_pos hn
      omega
    rw [zero_pow hch, zero_mul, zero_div]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp

variable [CompleteSpace 𝕜]

/-- Summability of Euler's first $q$-exponential series for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$ over a complete normed field `𝕜`. -/
theorem summable_qExpFirst {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ z ^ n / TauCeti.qPochhammer q q n := by
  have h := summable_qBinomial_term (0 : 𝕜) hq hz
  exact h.congr fun n ↦ by rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]

/-- Summability of Euler's second $q$-exponential series for $\lVert q \rVert < 1$ and all
$z \in \mathbb{k}$ over a complete normed field `𝕜`. -/
theorem summable_qExpSecond {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ q ^ (n.choose 2) * z ^ n / TauCeti.qPochhammer q q n := by
  have h := (summable_norm_euler_qPochhammerInf hq (-z)).of_norm
  exact h.congr fun n ↦ by
    rw [mul_right_comm ((-1 : 𝕜) ^ n), ← mul_pow, neg_one_mul, neg_neg, mul_comm (z ^ n)]

/-- Infinite-product representation $\mathrm{e}_q(z) = (z; q)_\infty^{-1}$ for $\lVert q \rVert < 1$
and $\lVert z \rVert < 1$ over a complete normed field `𝕜`. -/
theorem qExpFirst_eq_inv_qPochhammerInf {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    qExpFirst q z = (TauCeti.qPochhammerInf z q)⁻¹ := by
  rw [qExpFirst_def, tsum_inv_qPochhammer_mul_pow hq hz, one_div]

/-- Infinite-product representation $\mathrm{E}_q(z) = (-z; q)_\infty$ for $\lVert q \rVert < 1$
and all $z \in \mathbb{k}$ over a complete normed field `𝕜`. -/
theorem qExpSecond_eq_qPochhammerInf_neg {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qExpSecond q z = TauCeti.qPochhammerInf (-z) q := by
  rw [qExpSecond_def, ← tsum_euler_qPochhammerInf hq (-z)]
  exact tsum_congr fun n ↦ by
    rw [mul_right_comm ((-1 : 𝕜) ^ n), ← mul_pow, neg_one_mul, neg_neg, mul_comm (z ^ n)]

/-- First-order $q$-difference equation $(1 - z)\,\mathrm{e}_q(z) = \mathrm{e}_q(q z)$ for
$\lVert q \rVert < 1$ and $\lVert z \rVert < 1$ over a complete normed field `𝕜`. -/
theorem one_sub_mul_qExpFirst {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * qExpFirst q z = qExpFirst q (q * z) := by
  have hqz : ‖q * z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hq.le).trans_lt hz
  have hne : TauCeti.qPochhammerInf (z * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by rw [mul_comm]; exact hqz)
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  rw [qExpFirst_eq_inv_qPochhammerInf hq hz, qExpFirst_eq_inv_qPochhammerInf hq hqz,
    TauCeti.qPochhammerInf_eq_mul_shift hq z, mul_comm q z]
  field_simp [hne, h1z]

/-- First-order $q$-difference equation $\mathrm{E}_q(z) = (1 + z)\,\mathrm{E}_q(q z)$ for
$\lVert q \rVert < 1$ and all $z \in \mathbb{k}$ over a complete normed field `𝕜`. -/
theorem qExpSecond_eq_one_add_mul {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    qExpSecond q z = (1 + z) * qExpSecond q (q * z) := by
  rw [qExpSecond_eq_qPochhammerInf_neg hq z, qExpSecond_eq_qPochhammerInf_neg hq (q * z),
    TauCeti.qPochhammerInf_eq_mul_shift hq (-z)]
  ring_nf

end EulerQExponentials

/-! ### Extensions of Rogers--Szegő polynomials and sign-reversed Stieltjes--Wigert bridge -/

section RogersSzegoAndStieltjesWigert

/-- Univariate specialization $\mathrm{r}_n(x, 1 \mid q) = \sum_{k = 0}^n \binom{n}{k}_q x^k$ of
`QCalculus.rogersSzego` over a commutative ring `R`. -/
theorem rogersSzego_one_right {R : Type*} [CommRing R] (n : ℕ) (q x : R) :
    rogersSzego n q x 1 = ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k := by
  simp [rogersSzego_def]

/-- Classical $q = 1$ specialization $\mathrm{r}_n(x, y \mid 1) = (y + x)^n$ of
`QCalculus.rogersSzego` over a commutative ring `R`. -/
@[simp, grind =]
theorem rogersSzego_one_left {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    rogersSzego n 1 x y = (y + x) ^ n := by
  rw [rogersSzego_def, add_comm y x, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [QAnalogue.qBinom_one_left]
  ring

/-- Ring homomorphisms commute with `QCalculus.rogersSzego`. -/
theorem map_rogersSzego {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (q x y : R) : f (rogersSzego n q x y) = rogersSzego n (f q) (f x) (f y) := by
  simp [rogersSzego_def, QAnalogue.map_qBinom]

/-- Continuity of $x \mapsto \mathrm{r}_n(x, y \mid q)$ over any topological commutative ring
`R`. -/
theorem continuous_rogersSzego {R : Type*} [CommRing R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousMul R] (n : ℕ) (q y : R) :
    Continuous fun x ↦ rogersSzego n q x y := by
  rw [show (fun x ↦ rogersSzego n q x y) =
      fun x ↦ ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k * y ^ (n - k)
    from funext fun x ↦ rogersSzego_def n q x y]
  fun_prop

/-- Homogeneous three-term recurrence for Rogers--Szegő polynomials over any commutative ring `R`:
$\mathrm{r}_{n + 2}(x, y \mid q) = (y + x)\,\mathrm{r}_{n + 1}(x, y \mid q) -
(1 - q^{n + 1}) x y\,\mathrm{r}_n(x, y \mid q)$. -/
theorem rogersSzego_recurrence {R : Type*} [CommRing R] (n : ℕ) (q x y : R) :
    rogersSzego (n + 2) q x y =
      (y + x) * rogersSzego (n + 1) q x y -
        (1 - q ^ (n + 1)) * x * y * rogersSzego n q x y := by
  rw [rogersSzego_def, rogersSzego_def, rogersSzego_def]
  have h1 : (y + x) * ∑ k ∈ Finset.range (n + 2),
        QAnalogue.qBinom q (n + 1) k * x ^ k * y ^ (n + 1 - k) =
      (∑ k ∈ Finset.range (n + 2), QAnalogue.qBinom q (n + 1) k * x ^ k * y ^ (n + 2 - k)) +
      ∑ k ∈ Finset.range (n + 2),
        QAnalogue.qBinom q (n + 1) k * x ^ (k + 1) * y ^ (n + 1 - k) := by
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
    · have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hy : y * y ^ (n + 1 - k) = y ^ (n + 2 - k) := by
        rw [← pow_succ', show n + 1 - k + 1 = n + 2 - k by omega]
      calc
        y * (QAnalogue.qBinom q (n + 1) k * x ^ k * y ^ (n + 1 - k))
          = QAnalogue.qBinom q (n + 1) k * x ^ k * (y * y ^ (n + 1 - k)) := by ring
        _ = QAnalogue.qBinom q (n + 1) k * x ^ k * y ^ (n + 2 - k) := by rw [hy]
    · rw [pow_succ']
      ring
  have h2 : (1 - q ^ (n + 1)) * x * y *
        ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * x ^ k * y ^ (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k * x ^ (k + 1) * y ^ (n + 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hy : y * y ^ (n - k) = y ^ (n + 1 - k) := by
      rw [← pow_succ', show n - k + 1 = n + 1 - k by omega]
    calc
      (1 - q ^ (n + 1)) * x * y * (QAnalogue.qBinom q n k * x ^ k * y ^ (n - k))
        = (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k * (x ^ k * x) * (y * y ^ (n - k)) := by
            ring
      _ = (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k * x ^ (k + 1) * y ^ (n + 1 - k) := by
            rw [← pow_succ, hy]
  rw [h1, h2, Finset.sum_range_succ' _ (n + 2)]
  conv_rhs =>
    rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [QAnalogue.qBinom_zero_right, pow_zero, Nat.sub_zero, one_mul,
    Nat.succ_sub_succ_eq_sub]
  have hp1 :
      (∑ k ∈ Finset.range (n + 1),
          QAnalogue.qBinom q (n + 1) (k + 1) * x ^ (k + 1) * y ^ (n + 1 - k)) =
      ∑ k ∈ Finset.range (n + 2),
        QAnalogue.qBinom q (n + 1) (k + 1) * x ^ (k + 1) * y ^ (n + 1 - k) := by
    rw [Finset.sum_range_succ _ (n + 1),
      QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self (n + 1)), zero_mul, zero_mul, add_zero]
  have hp2 :
      (∑ k ∈ Finset.range (n + 1),
          (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k * x ^ (k + 1) * y ^ (n + 1 - k)) =
      ∑ k ∈ Finset.range (n + 2),
        (1 - q ^ (n + 1)) * QAnalogue.qBinom q n k * x ^ (k + 1) * y ^ (n + 1 - k) := by
    rw [Finset.sum_range_succ _ (n + 1),
      QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, zero_mul, zero_mul,
      add_zero]
  rw [hp1, hp2]
  conv_rhs =>
    rw [add_comm _ (y ^ (n + 2)), add_assoc (y ^ (n + 2)), add_sub_assoc (y ^ (n + 2)),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, add_comm (y ^ (n + 2))]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with rfl | hkn
  · simp
  · cases k with
    | zero =>
      simp only [zero_add, Nat.sub_zero, QAnalogue.qBinom_one_right, QAnalogue.qBinom_zero_right,
        mul_one, QAnalogue.qInt_succ]
      ring
    | succ m =>
      have hmn : m ≤ n := by omega
      have hsub : n + 1 - (m + 1) = n - m := by omega
      have hexp : q ^ (n - m) * q ^ (m + 1) = q ^ (n + 1) := by
        rw [← pow_add, show n - m + (m + 1) = n + 1 by omega]
      have hstep : q ^ (n - m) * QAnalogue.qBinom q (n + 1) (m + 1) =
          QAnalogue.qBinom q (n + 1) (m + 1) -
            (1 - q ^ (n + 1)) * QAnalogue.qBinom q n (m + 1) := by
        calc
          q ^ (n - m) * QAnalogue.qBinom q (n + 1) (m + 1)
            = q ^ (n - m) * (q ^ (m + 1) * QAnalogue.qBinom q n (m + 1) +
                QAnalogue.qBinom q n m) := by rw [QAnalogue.qBinom_succ_succ]
          _ = (q ^ (n - m) * q ^ (m + 1)) * QAnalogue.qBinom q n (m + 1) +
                q ^ (n - m) * QAnalogue.qBinom q n m := by ring
          _ = (QAnalogue.qBinom q n (m + 1) + q ^ (n - m) * QAnalogue.qBinom q n m) -
                (1 - q ^ (n + 1)) * QAnalogue.qBinom q n (m + 1) := by
              rw [hexp]; ring
          _ = QAnalogue.qBinom q (n + 1) (m + 1) -
                (1 - q ^ (n + 1)) * QAnalogue.qBinom q n (m + 1) := by
              rw [← QAnalogue.qBinom_succ_succ']
      have hcoeff : QAnalogue.qBinom q (n + 2) (m + 2) =
          QAnalogue.qBinom q (n + 1) (m + 2) + QAnalogue.qBinom q (n + 1) (m + 1) -
            (1 - q ^ (n + 1)) * QAnalogue.qBinom q n (m + 1) := by
        rw [QAnalogue.qBinom_succ_succ' q (n + 1) (m + 1), hsub, hstep, add_sub_assoc]
      rw [show m + 1 + 1 = m + 2 from rfl, hcoeff]
      ring

private lemma qPochhammer_ne_zero_of_le_field {K : Type*} [Field K] {a q : K} {m n : ℕ}
    (hmn : m ≤ n) (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [TauCeti.qPochhammer_add] at hn
  exact left_ne_zero_of_mul hn

/-- Gaussian $q$-binomial expansion of sign-reversed Stieltjes--Wigert polynomials
$\mathrm{S}_n(-x; q) = \frac{1}{(q; q)_n} \sum_{k = 0}^n \binom{n}{k}_q q^{k^2} x^k$ over any
normed field `𝕜` with `q ≠ 0`. -/
theorem stieltjesWigert_neg_eq_sum_qBinom {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : q ≠ 0) (n : ℕ) (x : 𝕜) :
    stieltjesWigert n q (-x) =
      (TauCeti.qPochhammer q q n)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n k * q ^ (k ^ 2) * x ^ k := by
  by_cases hqn : TauCeti.qPochhammer q q n = 0
  · rw [stieltjesWigert_def, hqn, inv_zero, zero_mul, zero_mul]
  · rw [stieltjesWigert_eq_sum_range hq n (-x)]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le_field hkn hqn
    have hqnk : TauCeti.qPochhammer q q (n - k) ≠ 0 :=
      qPochhammer_ne_zero_of_le_field (Nat.sub_le n k) hqn
    have hmul := qPochhammer_inv_pow_mul hq hkn
    have hqb := qBinom_eq_qPochhammer_div hkn hqk hqnk
    have hinv_eq : TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k =
        (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (q ^ (n * k))⁻¹ * QAnalogue.qBinom q n k := by
      rw [hqb]
      have h1 : TauCeti.qPochhammer ((q ^ n)⁻¹) q k *
            (TauCeti.qPochhammer q q (n - k) * q ^ (n * k)) =
          (-1 : 𝕜) ^ k * q ^ (k.choose 2) * TauCeti.qPochhammer q q n := by
        linear_combination hmul
      have hqpow : q ^ (n * k) ≠ 0 := pow_ne_zero (n * k) hq
      field_simp [hqk, hqnk, hqpow]
      rw [one_div]
      linear_combination h1
    have hexp : 2 * k.choose 2 + (n + 1) * k = n * k + k ^ 2 := by
      have hch : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
      zify [hch]
      rcases k with _ | m
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
    rw [hinv_eq, mul_pow, ← pow_mul q (n + 1) k]
    have hneg : (-1 : 𝕜) ^ k * (-x) ^ k = x ^ k := by
      rw [← mul_pow, neg_one_mul, neg_neg]
    have hqpow : q ^ (n * k) ≠ 0 := pow_ne_zero (n * k) hq
    calc
      (-1 : 𝕜) ^ k * q ^ (k.choose 2) * (q ^ (n * k))⁻¹ * QAnalogue.qBinom q n k *
          q ^ (k.choose 2) * (q ^ ((n + 1) * k) * (-x) ^ k)
        = ((-1 : 𝕜) ^ k * (-x) ^ k) * QAnalogue.qBinom q n k *
            (q ^ (2 * k.choose 2 + (n + 1) * k) * (q ^ (n * k))⁻¹) := by
          rw [two_mul, pow_add, pow_add]; ring
      _ = x ^ k * QAnalogue.qBinom q n k * ((q ^ (n * k) * (q ^ (n * k))⁻¹) * q ^ k ^ 2) := by
          rw [hneg, hexp, pow_add]; ring
      _ = QAnalogue.qBinom q n k * q ^ (k ^ 2) * x ^ k := by
          rw [mul_inv_cancel₀ hqpow, one_mul]; ring

end RogersSzegoAndStieltjesWigert

end QCalculus
