module

public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Lebesgue's Consecutive Power Equation $x^m = y^2 + 1$ and Coprime Power Factors

This module develops coprime factor power extraction over $\mathbb{N}$ and $\mathbb{Z}$ together
with an unconditional proof of **Lebesgue's theorem (1850)** classifying all solutions to
$x^m = y^2 + 1$ for exponents $m \ge 2$ under standard Lean axioms:

1. **Coprime power factor extraction** (`Nat.exists_pow_eq_of_coprime_mul_eq_pow`,
   `Int.exists_pos_pow_eq_of_isCoprime_mul_eq_pow`): whenever $a b = c^n$ with $\gcd(a, b) = 1$
   (handling $n = 0$ and $c = 0$), the factor $a$ is an $n$-th power; over $\mathbb{Z}$ with
   $a > 0$, $a = z^n$ for a positive natural number $z > 0$.
2. **Lebesgue's theorem (1850)** (`Nat.pow_ne_sq_add_one`, `Nat.pow_eq_sq_add_one_iff`): for every
   $m \ge 2$, the only natural-number solution to $x^m = y^2 + 1$ is $(x, y) = (1, 0)$. For even
   $m$, adjacent squares give $(y + 1)^2 > y^2 + 1$; for odd $m = 2n + 1 \ge 3$, parity forces $y$
   even and $x$ odd, coprime factorization in the Gaussian integers $\mathbb{Z}[i]$ yields
   $y + i = (a + b i)^m$ with $b = \pm 1$, $2 \mid a \ne 0$, and $2$-adic valuation comparison
   of the binomial expansion of $\mathrm{im}((a + bi)^m) = 1$ yields a contradiction.
3. **Signed integer and quartic corollaries** (`Int.pow_sub_sq_eq_one_iff`,
   `Int.pow_sub_sq_eq_one_pos_iff`, `Int.pow_sub_pow_four_eq_one_iff`,
   `Int.pow_sub_pow_four_eq_one_pos_iff`): complete integer classifications of $x^m - y^2 = 1$ and
   $x^m - y^4 = 1$ for $m \ge 2$ (allowing $x = -1$ when $m$ is even, and forcing $x = 1, y = 0$
   when $x > 0$).
4. **Sharpness witnesses** (`Nat.exists_pow_one_eq_sq_add_one`, `Nat.exists_sq_eq_pow_add_one`):
   $5^1 = 2^2 + 1$ shows $m \ge 2$ is sharp, and $3^2 = 2^3 + 1$ shows the asymmetry with
   $x^2 = y^m + 1$.

## Main declarations

- `Nat.exists_pow_eq_of_coprime_mul_eq_pow`: coprime factor power extraction over $\mathbb{N}$.
- `Int.exists_pos_pow_eq_of_isCoprime_mul_eq_pow`: positive coprime factor power extraction over
  $\mathbb{Z}$.
- `Nat.pow_ne_sq_add_one`, `Nat.pow_eq_sq_add_one_iff`: Lebesgue's theorem on $x^m = y^2 + 1$ for
  $m \ge 2$ over $\mathbb{N}$.
- `Int.pow_sub_sq_eq_one_iff`, `Int.pow_sub_sq_eq_one_pos_iff`: integer classification of
  $x^m - y^2 = 1$ for $m \ge 2$.
- `Int.pow_sub_pow_four_eq_one_iff`, `Int.pow_sub_pow_four_eq_one_pos_iff`: integer
  classification of $x^m - y^4 = 1$ for $m \ge 2$.
- `Nat.exists_pow_one_eq_sq_add_one`, `Nat.exists_sq_eq_pow_add_one`: sharpness and asymmetry
  witnesses.

## References

* Stevan Gajović, *Reverse engineered Diophantine equations*, arXiv:2205.09684 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-- **Coprime factor power extraction over $\mathbb{N}$**: if $\gcd(a, b) = 1$ and $a b = c^n$,
then $a = u^n$ for some $u \in \mathbb{N}$. -/
theorem exists_pow_eq_of_coprime_mul_eq_pow {a b c n : ℕ} (hcop : a.Coprime b)
    (h : a * b = c ^ n) : ∃ u : ℕ, a = u ^ n := by
  have hunit : IsUnit (GCDMonoid.gcd a b) := by
    rw [gcd_eq_nat_gcd, hcop.gcd_eq_one]
    exact isUnit_one
  exact exists_eq_pow_of_mul_eq_pow hunit h

end Nat

namespace Int

/-- **Coprime factor power extraction over $\mathbb{Z}$**: if $a > 0$, $\gcd(a, b) = 1$, and
$a b = y^n$, then $a = z^n$ for some positive natural number $z > 0$. -/
theorem exists_pos_pow_eq_of_isCoprime_mul_eq_pow {a b y : ℤ} {n : ℕ} (ha : 0 < a)
    (hcop : IsCoprime a b) (h : a * b = y ^ n) : ∃ z : ℕ, 0 < z ∧ a = (z : ℤ) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero] at h
    refine ⟨1, Nat.one_pos, ?_⟩
    simpa using Int.eq_one_of_mul_eq_one_right ha.le h
  · have hnat : a.natAbs * b.natAbs = y.natAbs ^ n := by
      rw [← Int.natAbs_mul, h, Int.natAbs_pow]
    obtain ⟨z, hz⟩ :=
      Nat.exists_pow_eq_of_coprime_mul_eq_pow (Int.isCoprime_iff_nat_coprime.mp hcop) hnat
    have ha_abs_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha.ne'
    have hz_pos : 0 < z := by
      by_contra hz0
      have hz_eq : z = 0 := by omega
      rw [hz_eq, zero_pow hn] at hz
      omega
    refine ⟨z, hz_pos, ?_⟩
    have ha_cast : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha.le).symm
    rw [ha_cast, hz, Int.natCast_pow]

end Int

namespace Nat

section LebesgueProof

private lemma gaussianInt_unit_eq_pow_of_odd {u : GaussianIntˣ} {m : ℕ} (hm : Odd m) :
    ∃ v : GaussianInt, v ^ m = (u : GaussianInt) := by
  have hnorm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) (u : GaussianInt)).mpr u.isUnit
  rw [Zsqrtd.norm_def] at hnorm
  generalize (u : GaussianInt) = w at hnorm ⊢
  obtain ⟨ur, ui⟩ := w
  simp only at hnorm
  have hsq : ur ^ 2 + ui ^ 2 = 1 := by linear_combination hnorm
  rcases hm with ⟨n, rfl⟩
  have hmodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hi_sq : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by ext <;> decide
  have hi_pow : (⟨0, 1⟩ : GaussianInt) ^ (2 * n + 1) = (-1 : GaussianInt) ^ n * ⟨0, 1⟩ := by
    rw [pow_succ, pow_mul, hi_sq]
  have hni_pow : (⟨0, -1⟩ : GaussianInt) ^ (2 * n + 1) = -((-1 : GaussianInt) ^ n * ⟨0, 1⟩) := by
    rw [show (⟨0, -1⟩ : GaussianInt) = -⟨0, 1⟩ by ext <;> decide, hmodd.neg_pow, hi_pow]
  rcases eq_or_ne ui 0 with rfl | hui
  · rcases sq_eq_one_iff.mp (by linear_combination hsq : ur ^ 2 = 1) with rfl | rfl
    · exact ⟨1, one_pow _⟩
    · refine ⟨-1, ?_⟩
      rw [hmodd.neg_one_pow]
      ext <;> decide
  · have hui1 : 1 ≤ ui ^ 2 := by
      have habs : 1 ≤ |ui| := Int.one_le_abs hui
      nlinarith [sq_abs ui]
    have hur0 : ur = 0 := by nlinarith [sq_nonneg ur]
    subst hur0
    rcases Nat.even_or_odd n with hn | hn
    · have hn1 : (-1 : GaussianInt) ^ n = 1 := hn.neg_one_pow
      rw [hn1, one_mul] at hi_pow hni_pow
      rcases sq_eq_one_iff.mp (by linear_combination hsq : ui ^ 2 = 1) with rfl | rfl
      · exact ⟨⟨0, 1⟩, hi_pow⟩
      · exact ⟨⟨0, -1⟩, hni_pow⟩
    · have hn1 : (-1 : GaussianInt) ^ n = -1 := hn.neg_one_pow
      rw [hn1, neg_one_mul] at hi_pow hni_pow
      have hneg_i : -(⟨0, 1⟩ : GaussianInt) = ⟨0, -1⟩ := by ext <;> decide
      have hneg_ni : -(-(⟨0, 1⟩ : GaussianInt)) = ⟨0, 1⟩ := by ext <;> decide
      rw [hneg_i] at hi_pow
      rw [hneg_ni] at hni_pow
      rcases sq_eq_one_iff.mp (by linear_combination hsq : ui ^ 2 = 1) with rfl | rfl
      · exact ⟨⟨0, -1⟩, hni_pow⟩
      · exact ⟨⟨0, 1⟩, hi_pow⟩

private lemma gaussianInt_im_dvd_pow_im (a b : ℤ) :
    ∀ k : ℕ, b ∣ ((⟨a, b⟩ : GaussianInt) ^ k).im
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left b _) ((gaussianInt_im_dvd_pow_im a b k).mul_right a)

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ K, ∑ k ∈ Finset.range (2 * K), f k = ∑ j ∈ Finset.range K, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | K + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f K, add_assoc]

private lemma gaussianInt_pow_odd_im_eq {a b : ℤ} (hb : b ^ 2 = 1) (n : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (2 * n + 1)).im =
      b * ∑ j ∈ Finset.range (n + 1),
        ((2 * n + 1).choose (2 * j) : ℤ) * (-1) ^ (n - j) * a ^ (2 * j) := by
  let ib : GaussianInt := ⟨0, b⟩
  have hib_sq : ib ^ 2 = -1 := by
    ext
    · simp [ib, sq]; linarith
    · simp [ib, sq]
  have hz_add : (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + ib := by ext <;> simp [ib]
  have hz_sub : star (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) - ib := by ext <;> simp [ib]
  have hdiff :
      (⟨a, b⟩ : GaussianInt) ^ (2 * n + 1) - (star (⟨a, b⟩ : GaussianInt)) ^ (2 * n + 1) =
        (2 * ib) * ∑ j ∈ Finset.range (n + 1),
          (((((2 * n + 1).choose (2 * j) : ℤ) * (-1) ^ (n - j) * a ^ (2 * j)) : ℤ) :
            GaussianInt) := by
    rw [hz_sub, hz_add, sub_eq_add_neg (a : GaussianInt) ib, add_pow, add_pow,
      ← Finset.sum_sub_distrib, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, sum_range_two_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have heven_exp : 2 * n + 1 - (2 * j + 1) = 2 * (n - j) := by omega
    have hodd_exp : 2 * n + 1 - 2 * j = 2 * (n - j) + 1 := by omega
    have hodd_term :
        (a : GaussianInt) ^ (2 * j + 1) * ib ^ (2 * n + 1 - (2 * j + 1)) *
            ((2 * n + 1).choose (2 * j + 1) : GaussianInt) -
          (a : GaussianInt) ^ (2 * j + 1) * (-ib) ^ (2 * n + 1 - (2 * j + 1)) *
            ((2 * n + 1).choose (2 * j + 1) : GaussianInt) = 0 := by
      rw [heven_exp, (by exact ⟨n - j, by omega⟩ : Even (2 * (n - j))).neg_pow, sub_self]
    have heven_term :
        ib ^ (2 * n + 1 - 2 * j) - (-ib) ^ (2 * n + 1 - 2 * j) =
          2 * (-1 : GaussianInt) ^ (n - j) * ib := by
      rw [hodd_exp, (by exact ⟨n - j, rfl⟩ : Odd (2 * (n - j) + 1)).neg_pow, sub_neg_eq_add,
        pow_succ, pow_mul, hib_sq]
      ring
    rw [hodd_term, add_zero, ← sub_mul, ← mul_sub, heven_term]
    push_cast
    ring
  have him := congrArg Zsqrtd.im hdiff
  have hlhs :
      ((⟨a, b⟩ : GaussianInt) ^ (2 * n + 1) - (star (⟨a, b⟩ : GaussianInt)) ^ (2 * n + 1)).im =
        2 * ((⟨a, b⟩ : GaussianInt) ^ (2 * n + 1)).im := by
    rw [Zsqrtd.im_sub, ← star_pow, Zsqrtd.im_star]
    ring
  have hrhs :
      ((2 * ib) * ∑ j ∈ Finset.range (n + 1),
          (((((2 * n + 1).choose (2 * j) : ℤ) * (-1) ^ (n - j) * a ^ (2 * j)) : ℤ) :
            GaussianInt)).im =
        2 * (b * ∑ j ∈ Finset.range (n + 1),
          ((2 * n + 1).choose (2 * j) : ℤ) * (-1) ^ (n - j) * a ^ (2 * j)) := by
    set S : ℤ :=
      ∑ j ∈ Finset.range (n + 1), ((2 * n + 1).choose (2 * j) : ℤ) * (-1) ^ (n - j) * a ^ (2 * j)
    have hcast :
        (∑ j ∈ Finset.range (n + 1),
          (((((2 * n + 1).choose (2 * j) : ℤ) * (-1) ^ (n - j) * a ^ (2 * j)) : ℤ) :
            GaussianInt)) = (S : GaussianInt) := by
      simp [S]
    rw [hcast, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
    have hib_im : (2 * ib).im = 2 * b := by
      rw [show (2 : GaussianInt) = ((2 : ℤ) : GaussianInt) from rfl, Zsqrtd.im_mul]
      simp [ib]
    rw [hib_im]
    ring
  rw [hlhs, hrhs] at him
  linarith

private lemma two_mul_lt_two_pow_two_mul_sub_one {j : ℕ} (hj : 2 ≤ j) :
    2 * j < 2 ^ (2 * j - 1) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hk1 : k = 1 := by omega
      subst hk1
      decide
    · have hk_lt := ih hk
      have hpow : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
        rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
        ring
      rw [hpow]
      omega

private lemma mul_pred_mul_choose_eq {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    k * (k - 1) * m.choose k = m * (m - 1) * (m - 2).choose (k - 2) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : (m' + 1 + 1) * (m' + 1).choose (k' + 1) = (m' + 2).choose (k' + 2) * (k' + 2) :=
    Nat.add_one_mul_choose_eq (m' + 1) (k' + 1)
  have h2 : (m' + 1) * m'.choose k' = (m' + 1).choose (k' + 1) * (k' + 1) :=
    Nat.add_one_mul_choose_eq m' k'
  have hm1 : m' + 2 - 1 = m' + 1 := by omega
  have hm2 : m' + 2 - 2 = m' := by omega
  have hk1 : k' + 2 - 1 = k' + 1 := by omega
  have hk2 : k' + 2 - 2 = k' := by omega
  rw [hm1, hm2, hk1, hk2]
  nlinarith

private lemma two_pow_dvd_choose_mul_pow {m r c j v d : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r) (hj : 2 ≤ j)
    (hm1 : m - 1 = 2 ^ v * d) :
    2 ^ (v + 2 * r) ∣ m.choose (2 * j) * (2 ^ r * c) ^ (2 * j) := by
  have hj2_ne : 2 * j ≠ 0 := by omega
  obtain ⟨s, u, hu_odd, h2j_eq⟩ := Nat.exists_eq_two_pow_mul_odd hj2_ne
  have hs_lt : s < 2 * j - 1 := by
    have h2s_le : 2 ^ s ≤ 2 * j := by
      rw [h2j_eq]
      exact Nat.le_mul_of_pos_right _ hu_odd.pos
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt h2s_le (two_mul_lt_two_pow_two_mul_sub_one hj))
  have hs_le : s ≤ 2 * j - 2 := by omega
  have h2rj_ge : 2 * r + s ≤ 2 * r * j := by
    have hmul1 : (j - 1) * 2 ≤ (j - 1) * (2 * r) := Nat.mul_le_mul_left (j - 1) (by omega)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hmul2 : 2 * r + (j'.succ - 1) * (2 * r) = 2 * r * j'.succ := by
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    omega
  have hpow_split : (2 ^ r * c) ^ (2 * j) = 2 ^ s * (2 ^ (2 * r * j - s) * c ^ (2 * j)) := by
    have hexp : r * (2 * j) = s + (2 * r * j - s) := by
      have hrj : r * (2 * j) = 2 * r * j := by ring
      omega
    conv_lhs => rw [mul_pow, ← pow_mul, hexp, pow_add]
    ring
  have hmul_eq :
      (2 * j - 1) * u * (m.choose (2 * j) * (2 ^ r * c) ^ (2 * j)) =
        2 ^ (v + (2 * r * j - s)) * (m * d * (m - 2).choose (2 * j - 2) * c ^ (2 * j)) := by
    calc
      (2 * j - 1) * u * (m.choose (2 * j) * (2 ^ r * c) ^ (2 * j))
          = (2 * j - 1) * u *
              (m.choose (2 * j) * (2 ^ s * (2 ^ (2 * r * j - s) * c ^ (2 * j)))) := by
            rw [hpow_split]
      _ = ((2 ^ s * u) * (2 * j - 1) * m.choose (2 * j)) *
            (2 ^ (2 * r * j - s) * c ^ (2 * j)) := by
            ring
      _ = (2 * j * (2 * j - 1) * m.choose (2 * j)) * (2 ^ (2 * r * j - s) * c ^ (2 * j)) := by
            rw [← h2j_eq]
      _ = (m * (m - 1) * (m - 2).choose (2 * j - 2)) * (2 ^ (2 * r * j - s) * c ^ (2 * j)) := by
            rw [mul_pred_mul_choose_eq (by omega) (by omega)]
      _ = 2 ^ (v + (2 * r * j - s)) * (m * d * (m - 2).choose (2 * j - 2) * c ^ (2 * j)) := by
            rw [hm1, pow_add]; ring
  have hdvd_mul :
      2 ^ (v + 2 * r) ∣ (2 * j - 1) * u * (m.choose (2 * j) * (2 ^ r * c) ^ (2 * j)) := by
    rw [hmul_eq]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
  have h2j1_odd : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
  have hprod_odd : Odd ((2 * j - 1) * u) := h2j1_odd.mul hu_odd
  have hcop : Nat.Coprime (2 ^ (v + 2 * r)) ((2 * j - 1) * u) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_even_iff_odd.mpr hprod_odd ∘ even_iff_two_dvd.mpr)).pow_left _
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

private lemma gaussianInt_pow_eq_of_pow_eq_sq_add_one_odd {x y m : ℕ} (hm : 2 ≤ m)
    (hm_odd : Odd m) (hy : y ≠ 0) (h : x ^ m = y ^ 2 + 1) :
    ∃ a b : ℤ,
      b ^ 2 = 1 ∧ (2 : ℤ) ∣ a ∧ a ≠ 0 ∧ (⟨a, b⟩ : GaussianInt) ^ m = ⟨(y : ℤ), 1⟩ := by
  have hy_even : Even y := by
    by_contra hy_odd
    rw [Nat.not_even_iff_odd] at hy_odd
    obtain ⟨t, rfl⟩ := hy_odd
    have hmod4 : x ^ m % 4 = 2 := by
      rw [h, show (2 * t + 1) ^ 2 + 1 = 4 * (t ^ 2 + t) + 2 by ring]
      omega
    rcases Nat.even_or_odd x with ⟨k, rfl⟩ | hx_odd
    · have h4 : 4 ∣ (k + k) ^ m := by
        rw [← two_mul, mul_pow]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hm) _
      omega
    · have hxm_odd : Odd (x ^ m) := hx_odd.pow
      rcases hxm_odd with ⟨s, hs⟩
      omega
  have hx_odd : Odd x := by
    rw [← Nat.not_even_iff_odd]
    intro hx_even
    have hxm_even : Even (x ^ m) := hx_even.pow_of_ne_zero (by omega)
    have hsq_even : Even (y ^ 2) := hy_even.pow_of_ne_zero (by decide)
    rcases hxm_even with ⟨s, hs⟩
    rcases hsq_even with ⟨t, ht⟩
    omega
  set α : GaussianInt := ⟨(y : ℤ), 1⟩ with hα
  have hprod : α * star α = (x : GaussianInt) ^ m := by
    have hZ : (y : ℤ) ^ 2 + 1 = (x : ℤ) ^ m := by exact_mod_cast h.symm
    rw [show (x : GaussianInt) ^ m = (((x : ℤ) ^ m : ℤ) : GaussianInt) by norm_cast, ← hZ]
    ext <;> simp [hα, -Int.cast_pow, -Int.cast_add]
    ring
  have hcop : IsCoprime α (star α) := by
    have hoddZ : Odd ((x : ℤ) ^ m) := by
      rcases hx_odd.pow with ⟨s, hs⟩
      exact ⟨s, by exact_mod_cast hs⟩
    obtain ⟨r, s, hrs⟩ := Int.isCoprime_two_left.mpr hoddZ
    refine ⟨⟨0, -r⟩ + (s : GaussianInt) * star α, ⟨0, r⟩, ?_⟩
    ext <;> simp [hα, Zsqrtd.intCast_val]
    · have hZ : (y : ℤ) ^ 2 + 1 = (x : ℤ) ^ m := by exact_mod_cast h.symm
      linear_combination hrs + s * hZ
    · ring
  obtain ⟨δ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  obtain ⟨v, hv⟩ := gaussianInt_unit_eq_pow_of_odd hm_odd
  have hz_pow : (δ * v) ^ m = α := by rw [mul_pow, hv, hu]
  generalize δ * v = z at hz_pow
  obtain ⟨a, b⟩ := z
  have hnorm : (a ^ 2 + b ^ 2) ^ m = (x : ℤ) ^ m := by
    have hn := congrArg Zsqrtd.norm hz_pow
    change Zsqrtd.normMonoidHom (⟨a, b⟩ ^ m) = Zsqrtd.norm α at hn
    rw [map_pow] at hn
    change (Zsqrtd.norm (⟨a, b⟩ : GaussianInt)) ^ m = Zsqrtd.norm α at hn
    rw [Zsqrtd.norm_def, Zsqrtd.norm_def] at hn
    have hZ : (y : ℤ) ^ 2 + 1 = (x : ℤ) ^ m := by exact_mod_cast h.symm
    simp only [hα] at hn
    linear_combination hn + hZ
  have hsum_eq : a ^ 2 + b ^ 2 = (x : ℤ) := hm_odd.strictMono_pow.injective hnorm
  have hb_dvd : b ∣ 1 := by
    have him := congrArg Zsqrtd.im hz_pow
    have hdvd := gaussianInt_im_dvd_pow_im a b m
    rwa [him, hα] at hdvd
  have hb_cases : b = 1 ∨ b = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hb_dvd)
  have hb_sq : b ^ 2 = 1 := by
    rcases hb_cases with rfl | rfl <;> norm_num
  have ha_even : (2 : ℤ) ∣ a := by
    have hax : a ^ 2 + 1 = (x : ℤ) := by linarith
    rcases hx_odd with ⟨s, hs⟩
    have ha2 : a ^ 2 = 2 * (s : ℤ) := by omega
    have ha2_even : Even (a ^ 2) := ⟨(s : ℤ), by linarith⟩
    exact even_iff_two_dvd.mp ((Int.even_pow.mp ha2_even).1)
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at hsum_eq
    have hx1 : x = 1 := by linarith [hb_sq]
    rw [hx1, one_pow] at h
    have hy0 : y ^ 2 = 0 := by omega
    exact hy (sq_eq_zero_iff.mp hy0)
  exact ⟨a, b, hb_sq, ha_even, ha_ne, hz_pow⟩

private lemma false_of_gaussianInt_pow_odd_eq {y n : ℕ} {a b : ℤ} (hn : 1 ≤ n) (hb_sq : b ^ 2 = 1)
    (ha_even : (2 : ℤ) ∣ a) (ha_ne : a ≠ 0)
    (hz_pow : (⟨a, b⟩ : GaussianInt) ^ (2 * n + 1) = ⟨(y : ℤ), 1⟩) : False := by
  set m : ℕ := 2 * n + 1
  have hm3 : 3 ≤ m := by omega
  have hb_cases : b = 1 ∨ b = -1 := sq_eq_one_iff.mp hb_sq
  have him_eq :
      b * ∑ j ∈ Finset.range (n + 1),
        (m.choose (2 * j) : ℤ) * (-1) ^ (n - j) * a ^ (2 * j) = 1 := by
    have him := congrArg Zsqrtd.im hz_pow
    rw [gaussianInt_pow_odd_im_eq hb_sq n] at him
    simpa [m] using him
  rw [Finset.sum_range_succ'] at him_eq
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, one_mul,
    mul_one] at him_eq
  set S : ℤ :=
    ∑ j ∈ Finset.range n,
      (m.choose (2 * (j + 1)) : ℤ) * (-1) ^ (n - (j + 1)) * a ^ (2 * (j + 1))
  have h4_dvd_S : (4 : ℤ) ∣ S := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    have h4_a : (4 : ℤ) ∣ a ^ (2 * (j + 1)) := by
      obtain ⟨k, rfl⟩ := ha_even
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
      exact ⟨k ^ 2 * (2 * k) ^ (2 * j), by ring⟩
    exact dvd_mul_of_dvd_right h4_a _
  have hb_sign : b * (-1) ^ n = 1 := by
    have h4_diff : (4 : ℤ) ∣ 1 - b * (-1) ^ n := by
      rw [show 1 - b * (-1) ^ n = b * S by linear_combination -him_eq]
      exact dvd_mul_of_dvd_right h4_dvd_S b
    have hneg1 : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
      rcases Nat.even_or_odd n with hn_ev | hn_od
      · exact Or.inl hn_ev.neg_one_pow
      · exact Or.inr hn_od.neg_one_pow
    have hcases : b * (-1) ^ n = 1 ∨ b * (-1) ^ n = -1 := by
      rcases hb_cases with h1 | h1 <;> rcases hneg1 with h2 | h2 <;> simp [h1, h2]
    rcases hcases with h1 | h1
    · exact h1
    · rw [h1] at h4_diff
      omega
  have hS_zero : S = 0 := by
    have hb_nz : b ≠ 0 := by
      intro hb0
      rw [hb0] at hb_sq
      norm_num at hb_sq
    have hbS : b * S = 0 := by linear_combination him_eq - hb_sign
    exact (Int.mul_eq_zero.mp hbS).resolve_left hb_nz
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hS_split :
      S =
        (∑ j ∈ Finset.range n',
          (m.choose (2 * (j + 2)) : ℤ) * (-1) ^ (n - (j + 2)) * a ^ (2 * (j + 2))) +
        (m.choose 2 : ℤ) * (-1) ^ (n - 1) * a ^ 2 := by
    simp only [S]
    conv_lhs => rw [hn', Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj2 : 2 * (j + 1 + 1) = 2 * (j + 2) := by omega
      have hj1 : n - (j + 1 + 1) = n - (j + 2) := by omega
      rw [hj2, ← hn', hj1]
    · simp [hn']
  have hm1_ne : m - 1 ≠ 0 := by omega
  obtain ⟨v, d, hd_odd, hm1_eq⟩ := Nat.exists_eq_two_pow_mul_odd hm1_ne
  have hv1 : 1 ≤ v := by
    by_contra hv0
    have hv_eq : v = 0 := by omega
    rw [hv_eq, pow_zero, one_mul] at hm1_eq
    rcases hd_odd with ⟨t, ht⟩
    omega
  have ha_abs_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha_ne
  obtain ⟨r, c, hc_odd, ha_abs_eq⟩ := Nat.exists_eq_two_pow_mul_odd ha_abs_ne
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, pow_zero, one_mul] at ha_abs_eq
    have h2_abs : 2 ∣ a.natAbs := Int.natCast_dvd.mp ha_even
    rcases hc_odd with ⟨t, ht⟩
    omega
  have hdvd_tail :
      (2 : ℤ) ^ (v + 2 * r) ∣
        ∑ j ∈ Finset.range n',
          (m.choose (2 * (j + 2)) : ℤ) * (-1) ^ (n - (j + 2)) * a ^ (2 * (j + 2)) := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    have hdvd_nat : 2 ^ (v + 2 * r) ∣ m.choose (2 * (j + 2)) * a.natAbs ^ (2 * (j + 2)) := by
      rw [ha_abs_eq]
      exact two_pow_dvd_choose_mul_pow hm3 hr1 (by omega) hm1_eq
    have hdvd_z :
        (2 : ℤ) ^ (v + 2 * r) ∣
          (m.choose (2 * (j + 2)) : ℤ) * (a.natAbs : ℤ) ^ (2 * (j + 2)) := by
      exact_mod_cast hdvd_nat
    have ha_pow : (a.natAbs : ℤ) ^ (2 * (j + 2)) = a ^ (2 * (j + 2)) := by
      rw [← Int.natCast_pow, ← Int.natAbs_pow,
        Int.natAbs_of_nonneg (Even.pow_nonneg ⟨j + 2, by omega⟩ a)]
    rw [ha_pow] at hdvd_z
    have hrearr :
        (m.choose (2 * (j + 2)) : ℤ) * (-1) ^ (n - (j + 2)) * a ^ (2 * (j + 2)) =
          (-1) ^ (n - (j + 2)) * ((m.choose (2 * (j + 2)) : ℤ) * a ^ (2 * (j + 2))) := by
      ring
    rw [hrearr]
    exact dvd_mul_of_dvd_right hdvd_z _
  have hdvd_head : (2 : ℤ) ^ (v + 2 * r) ∣ (m.choose 2 : ℤ) * (-1) ^ (n - 1) * a ^ 2 := by
    have hneg :
        (m.choose 2 : ℤ) * (-1) ^ (n - 1) * a ^ 2 =
          -(∑ j ∈ Finset.range n',
            (m.choose (2 * (j + 2)) : ℤ) * (-1) ^ (n - (j + 2)) * a ^ (2 * (j + 2))) := by
      linarith [hS_zero, hS_split]
    rw [hneg]
    exact dvd_neg.mpr hdvd_tail
  have hdvd_head_nat : 2 ^ (v + 2 * r) ∣ m.choose 2 * a.natAbs ^ 2 := by
    have h1 := Int.natCast_dvd.mp hdvd_head
    have h2 :
        ((m.choose 2 : ℤ) * (-1) ^ (n - 1) * a ^ 2).natAbs = m.choose 2 * a.natAbs ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_pow,
        show ((-1 : ℤ)).natAbs = 1 by decide, one_pow, mul_one]
    rwa [h2] at h1
  have hchoose2 : m.choose 2 = 2 ^ (v - 1) * (m * d) := by
    rw [Nat.choose_two_right, hm1_eq]
    have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
    rw [h2v]
    have hmul : m * (2 * 2 ^ (v - 1) * d) = 2 * (2 ^ (v - 1) * (m * d)) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  have hprod_head : m.choose 2 * a.natAbs ^ 2 = 2 ^ (v - 1 + 2 * r) * (m * d * c ^ 2) := by
    rw [hchoose2, ha_abs_eq, mul_pow, ← pow_mul, pow_add]
    ring
  rw [hprod_head, show v + 2 * r = (v - 1 + 2 * r) + 1 by omega, pow_succ] at hdvd_head_nat
  have h2_dvd : 2 ∣ m * d * c ^ 2 :=
    (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (v - 1 + 2 * r))).mp hdvd_head_nat
  have hm_odd : Odd m := ⟨n, rfl⟩
  have hodd_prod : Odd (m * d * c ^ 2) := (hm_odd.mul hd_odd).mul hc_odd.pow
  exact (Nat.not_even_iff_odd.mpr hodd_prod) (even_iff_two_dvd.mpr h2_dvd)

end LebesgueProof

/-- **Lebesgue's theorem (1850)** in negative form: for every $m \ge 2$ and $y \neq 0$, the
equation $x^m = y^2 + 1$ has no solution in natural numbers. -/
theorem pow_ne_sq_add_one {x y m : ℕ} (hm : 2 ≤ m) (hy : y ≠ 0) : x ^ m ≠ y ^ 2 + 1 := by
  intro h
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · obtain ⟨k, rfl⟩ := hm_even
    have hsq : (x ^ k) ^ 2 = y ^ 2 + 1 := by
      rw [← pow_mul, mul_two, h]
    have hlt : y < x ^ k := by
      by_contra hle
      push Not at hle
      have hle2 : (x ^ k) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    have hle : (y + 1) ^ 2 ≤ (x ^ k) ^ 2 := Nat.pow_le_pow_left hlt 2
    have hexp : (y + 1) ^ 2 = y ^ 2 + 2 * y + 1 := by ring
    rw [hexp, hsq] at hle
    omega
  · obtain ⟨a, b, hb_sq, ha_even, ha_ne, hz_pow⟩ :=
      gaussianInt_pow_eq_of_pow_eq_sq_add_one_odd hm hm_odd hy h
    rcases hm_odd with ⟨n, rfl⟩
    exact false_of_gaussianInt_pow_odd_eq (by omega) hb_sq ha_even ha_ne hz_pow

/-- **Lebesgue's theorem (1850)** over $\mathbb{N}$: for every $m \ge 2$, we have
$x^m = y^2 + 1$ if and only if $x = 1$ and $y = 0$. -/
theorem pow_eq_sq_add_one_iff {x y m : ℕ} (hm : 2 ≤ m) :
    x ^ m = y ^ 2 + 1 ↔ x = 1 ∧ y = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]; simp⟩
  have hy0 : y = 0 := by
    by_contra hy_ne
    exact pow_ne_sq_add_one hm hy_ne h
  subst hy0
  have hxm1 : x ^ m = 1 := by simpa using h
  exact ⟨(Nat.pow_eq_one.mp hxm1).resolve_right (by omega), rfl⟩

/-- Sharpness witness for $m \ge 2$ in Lebesgue's theorem: $5^1 = 2^2 + 1$ has $y = 2 \neq 0$
when $m = 1$. -/
theorem exists_pow_one_eq_sq_add_one : ∃ x y : ℕ, y ≠ 0 ∧ x ^ 1 = y ^ 2 + 1 :=
  ⟨5, 2, by decide, by decide⟩

/-- Asymmetry witness for Lebesgue's theorem: switching the exponent $m$ to the right-hand side
allows $3^2 = 2^3 + 1$ with $m = 3 \ge 2$ and $y = 2 \neq 0$. -/
theorem exists_sq_eq_pow_add_one : ∃ x y m : ℕ, 2 ≤ m ∧ y ≠ 0 ∧ x ^ 2 = y ^ m + 1 :=
  ⟨3, 2, 3, by decide, by decide, by decide⟩

end Nat

namespace Int

/-- **Lebesgue's theorem (1850)** over $\mathbb{Z}$: for $m \ge 2$, integers $x, y \in \mathbb{Z}$
satisfy $x^m - y^2 = 1$ if and only if $x^m = 1$ and $y = 0$ (so $x = 1$, or $x = -1$ when $m$ is
even). -/
theorem pow_sub_sq_eq_one_iff {x y : ℤ} {m : ℕ} (hm : 2 ≤ m) :
    x ^ m - y ^ 2 = 1 ↔ x ^ m = 1 ∧ y = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]; norm_num⟩
  have hnat : x.natAbs ^ m = y.natAbs ^ 2 + 1 := by
    have habs : (x ^ m).natAbs = (y ^ 2 + 1).natAbs :=
      congrArg Int.natAbs (by omega : x ^ m = y ^ 2 + 1)
    rw [Int.natAbs_pow] at habs
    have hrhs : (y ^ 2 + 1 : ℤ) = ((y.natAbs ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs]
    rw [hrhs, Int.natAbs_natCast] at habs
    exact habs
  obtain ⟨hx1, hy0⟩ := (Nat.pow_eq_sq_add_one_iff hm).mp hnat
  have hy_eq : y = 0 := Int.natAbs_eq_zero.mp hy0
  subst hy_eq
  exact ⟨by omega, rfl⟩

/-- **Lebesgue's theorem (1850)** for positive $x > 0$ over $\mathbb{Z}$: for $m \ge 2$ and
$x > 0$, we have $x^m - y^2 = 1$ if and only if $x = 1$ and $y = 0$. -/
theorem pow_sub_sq_eq_one_pos_iff {x y : ℤ} {m : ℕ} (hm : 2 ≤ m) (hx : 0 < x) :
    x ^ m - y ^ 2 = 1 ↔ x = 1 ∧ y = 0 := by
  rw [pow_sub_sq_eq_one_iff hm]
  refine ⟨fun ⟨hxm, hy⟩ ↦ ⟨?_, hy⟩, fun ⟨hx1, hy⟩ ↦ ⟨by rw [hx1, one_pow], hy⟩⟩
  by_contra hx_ne
  have hx2 : 2 ≤ x := by omega
  have hxm_ge : 4 ≤ x ^ m := by
    have hpow2 : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hpowx : (2 : ℤ) ^ m ≤ x ^ m := by
      gcongr
    linarith
  omega

/-- **Quartic Lebesgue theorem** over $\mathbb{Z}$: for $m \ge 2$, integers $x, y \in \mathbb{Z}$
satisfy $x^m - y^4 = 1$ if and only if $x^m = 1$ and $y = 0$. -/
theorem pow_sub_pow_four_eq_one_iff {x y : ℤ} {m : ℕ} (hm : 2 ≤ m) :
    x ^ m - y ^ 4 = 1 ↔ x ^ m = 1 ∧ y = 0 := by
  have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
  rw [hy4, pow_sub_sq_eq_one_iff hm, sq_eq_zero_iff]

/-- **Quartic Lebesgue theorem** for positive $x > 0$ over $\mathbb{Z}$: for $m \ge 2$ and $x > 0$,
we have $x^m - y^4 = 1$ if and only if $x = 1$ and $y = 0$. -/
theorem pow_sub_pow_four_eq_one_pos_iff {x y : ℤ} {m : ℕ} (hm : 2 ≤ m) (hx : 0 < x) :
    x ^ m - y ^ 4 = 1 ↔ x = 1 ∧ y = 0 := by
  have hy4 : y ^ 4 = (y ^ 2) ^ 2 := by ring
  rw [hy4, pow_sub_sq_eq_one_pos_iff hm hx, sq_eq_zero_iff]

end Int
