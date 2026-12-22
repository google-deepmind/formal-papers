module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-Exponent Pell-Power Classification $x^2 + 1 = 2 y^n$

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that for every odd integer $n \ge 3$ (and in particular every odd prime $p$), the
only natural-number solution to the Pell-power equation $x^2 + 1 = 2 y^n$ is $(x, y) = (1, 1)$.

The proof combines unique factorization in the Gaussian integers $\mathbb{Z}[i]$ with an exact
binomial shift expansion of $\mathrm{Re}((1 + v i)^{2 m + 1})$ in powers of $w = v^2 - 1$
and a $2$-adic valuation comparison: for odd $v \ne \pm 1$ one has $8 \mid w$, and the leading
linear term (when $m$ is odd) or quadratic term (when $m$ is even) strictly dominates the $2$-adic
valuation of all remaining terms.

## Main declarations

- `Nat.sq_add_one_eq_two_mul_pow_odd_prime`: for every odd prime $p$, $x^2 + 1 = 2 y^p$ implies
  $x = 1 \wedge y = 1$.
- `Nat.sq_add_one_eq_two_mul_pow_odd_prime_iff`: bidirectional characterization for odd primes $p$.
- `Nat.sq_add_one_eq_two_mul_pow_odd_ge_three_iff`: bidirectional characterization for all odd
  exponents $n \ge 3$.
- `Nat.exists_sq_add_one_eq_two_mul_pow_two_ne_one`,
  `Nat.exists_sq_add_one_eq_two_mul_pow_one_ne_one`: sharpness witnesses at $n = 2$ and $n = 1$.
-/

public section

/-! ### 1. Gaussian-Integer Power Extraction and Shift Expansion -/

section Helpers

private lemma mul_mul_choose_add_two (p k : ℕ) :
    (k + 2) * (k + 1) * p.choose (k + 2) = p * (p - 1) * (p - 2).choose k := by
  rcases p with _ | _ | n
  · simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  · have h1 := Nat.add_one_mul_choose_eq (n + 1) (k + 1)
    have h2 := Nat.add_one_mul_choose_eq n k
    calc (k + 2) * (k + 1) * (n + 2).choose (k + 2)
        = ((n + 2).choose (k + 2) * (k + 2)) * (k + 1) := by ring
      _ = (n + 2) * ((n + 1).choose (k + 1) * (k + 1)) := by rw [← h1]; ring
      _ = (n + 2) * (n + 1) * n.choose k := by rw [← h2]; ring

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), f k = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f n, Finset.sum_range_succ, add_assoc]

private lemma zsqrtd_re_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni, Zsqrtd.re_add, ih]

private lemma zsqrtd_norm_pow (z : GaussianInt) : ∀ m : ℕ, Zsqrtd.norm (z ^ m) = Zsqrtd.norm z ^ m
  | 0 => by simp
  | m + 1 => by rw [pow_succ, pow_succ, Zsqrtd.norm_mul, zsqrtd_norm_pow z m]

private lemma gaussianInt_unit_pow_four_eq_one (u : GaussianIntˣ) : (u : GaussianInt) ^ 4 = 1 := by
  have hn : Zsqrtd.norm (u : GaussianInt) = 1 ∨ Zsqrtd.norm (u : GaussianInt) = -1 :=
    Int.isUnit_iff.mp (u.isUnit.map Zsqrtd.normMonoidHom)
  have hnn := Zsqrtd.norm_nonneg (by decide : (-1 : ℤ) ≤ 0) (u : GaussianInt)
  have hnorm : Zsqrtd.norm (u : GaussianInt) = 1 := by omega
  rw [Zsqrtd.norm_def] at hnorm
  generalize (u : GaussianInt) = w at hnorm ⊢
  obtain ⟨ur, ui⟩ := w
  have hsq : ur ^ 2 + ui ^ 2 = 1 := by simp only at hnorm; linear_combination hnorm
  rcases eq_or_ne ui 0 with rfl | hui
  · rcases sq_eq_one_iff.mp (by linear_combination hsq : ur ^ 2 = 1) with rfl | rfl <;> decide
  · have hur0 : ur = 0 := by nlinarith [sq_abs ui, Int.one_le_abs hui, sq_nonneg ur]
    subst hur0
    rcases sq_eq_one_iff.mp (by linear_combination hsq : ui ^ 2 = 1) with rfl | rfl <;> decide

private lemma gaussianInt_pow_eq_of_sq_add_sq_eq_pow {x c y : ℤ} {n : ℕ}
    (hn : Odd n) (hy : Odd y) (hcop : IsCoprime x y) (heq : x ^ 2 + c ^ 2 = y ^ n) :
    ∃ u v : ℤ, (⟨u, v⟩ : GaussianInt) ^ n = ⟨x, c⟩ ∧ u ^ 2 + v ^ 2 = y := by
  set α : GaussianInt := ⟨x, c⟩ with hα
  have hprod : α * star α = (y : GaussianInt) ^ n := by
    rw [← Int.cast_pow, ← heq]; ext <;> simp [hα, -Int.cast_pow, -Int.cast_add] <;> ring
  obtain ⟨r, s, hrs⟩ := ((Int.isCoprime_two_left.mpr hy).mul_left hcop).pow_right (n := n)
  have hcop_α : IsCoprime α (star α) := by
    refine ⟨(r : GaussianInt) + (s : GaussianInt) * star α, (r : GaussianInt), ?_⟩
    ext <;> simp [hα, Zsqrtd.intCast_val]; · linear_combination hrs + s * heq
    · ring
  obtain ⟨δ, u_unit, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop_α hprod
  have hw4 := gaussianInt_unit_pow_four_eq_one u_unit
  have hex_root : ∃ ν : GaussianInt, ν ^ n = (u_unit : GaussianInt) := by
    obtain ⟨k, hk⟩ := hn
    rcases Int.even_or_odd (k : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨(u_unit : GaussianInt), ?_⟩
      rw [hk, show k = 2 * m.toNat by omega, show 2 * (2 * m.toNat) + 1 = 4 * m.toNat + 1 by ring,
        pow_add, pow_mul, hw4, one_pow, one_mul, pow_one]
    · refine ⟨(u_unit : GaussianInt) ^ 3, ?_⟩
      rw [← pow_mul, hk, show k = 2 * m.toNat + 1 by omega,
        show 3 * (2 * (2 * m.toNat + 1) + 1) = 4 * (3 * m.toNat + 2) + 1 by ring,
        pow_add, pow_mul, hw4, one_pow, one_mul, pow_one]
  obtain ⟨ν, hν⟩ := hex_root
  have hpow : (δ * ν) ^ n = α := by rw [mul_pow, hν, hu]
  generalize δ * ν = ε at hpow
  obtain ⟨u, v⟩ := ε
  have hnorm_eq : (u ^ 2 + v ^ 2) ^ n = y ^ n := by
    have hn_z := congrArg Zsqrtd.norm hpow
    rw [zsqrtd_norm_pow, Zsqrtd.norm_def, Zsqrtd.norm_def] at hn_z
    simp only [hα] at hn_z; linear_combination hn_z + heq
  exact ⟨u, v, hpow, hn.strictMono_pow.injective hnorm_eq⟩

private lemma gaussianInt_natCast (n : ℕ) : (n : GaussianInt) = ⟨(n : ℤ), 0⟩ := by ext <;> simp

private lemma gaussianInt_pure_re_pow (a : ℤ) :
    ∀ k : ℕ, (⟨a, 0⟩ : GaussianInt) ^ k = ⟨a ^ k, 0⟩
  | 0 => by ext <;> simp
  | k + 1 => by rw [pow_succ, pow_succ, gaussianInt_pure_re_pow a k]; ext <;> simp

private lemma gaussianInt_pure_im_pow_two_mul (b : ℤ) :
    ∀ j : ℕ, (⟨0, b⟩ : GaussianInt) ^ (2 * j) = ⟨(-1) ^ j * b ^ (2 * j), 0⟩
  | 0 => by ext <;> simp
  | j + 1 => by
    rw [Nat.mul_succ, pow_add, gaussianInt_pure_im_pow_two_mul b j]; ext <;> simp [pow_succ]; ring

private lemma gaussianInt_pure_im_pow_two_mul_add_one (b : ℤ) (j : ℕ) :
    (⟨0, b⟩ : GaussianInt) ^ (2 * j + 1) = ⟨0, (-1) ^ j * b ^ (2 * j + 1)⟩ := by
  rw [pow_succ, gaussianInt_pure_im_pow_two_mul, pow_succ]; ext <;> simp; ring

private lemma gaussianInt_one_im_pow_odd_re (w : ℤ) (m : ℕ) :
    ((⟨1, w⟩ : GaussianInt) ^ (2 * m + 1)).re = ∑ j ∈ Finset.range (m + 1),
      (-1) ^ j * (((2 * m + 1).choose (2 * j) : ℕ) : ℤ) * w ^ (2 * j) := by
  rw [show (⟨1, w⟩ : GaussianInt) = ⟨0, w⟩ + 1 by ext <;> simp, add_pow,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul, zsqrtd_re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Zsqrtd.re_add, one_pow, mul_one, one_pow, mul_one, gaussianInt_pure_im_pow_two_mul,
    gaussianInt_pure_im_pow_two_mul_add_one, gaussianInt_natCast, gaussianInt_natCast]
  simp only [Zsqrtd.re_mul, mul_zero, zero_mul, add_zero]; ring

private lemma gaussianInt_re_dvd_pow_odd (u v : ℤ) :
    ∀ m : ℕ, u ∣ ((⟨u, v⟩ : GaussianInt) ^ (2 * m + 1)).re
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, Zsqrtd.re_mul]
    have hsq_im : ((⟨u, v⟩ : GaussianInt) ^ 2).im = 2 * u * v := by
      simp [sq, Zsqrtd.im_mul]; ring
    rw [hsq_im]
    exact dvd_add ((gaussianInt_re_dvd_pow_odd u v m).mul_right _)
      ⟨-1 * ((⟨u, v⟩ : GaussianInt) ^ (2 * m + 1)).im * (2 * v), by ring⟩

private def pellShiftTerm (d : ℕ) (w : ℤ) : ℤ :=
  if d % 2 = 0 then (-1) ^ (d / 2) * (2 : ℤ) ^ d * (1 + w) ^ (d / 2)
  else (-1) ^ (d / 2 + 1) * (2 : ℤ) ^ d * (1 + w) ^ (d / 2 + 1)

private lemma gaussianInt_one_im_mul_pure_im_pow_re (v : ℤ) (d : ℕ) :
    ((⟨1, v⟩ : GaussianInt) * (⟨0, 2 * v⟩ : GaussianInt) ^ d).re = pellShiftTerm d (v ^ 2 - 1) := by
  rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by ring, gaussianInt_pure_im_pow_two_mul]
    simp only [Zsqrtd.re_mul, mul_zero, one_mul, pellShiftTerm,
      Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [show (1 : ℤ) + (v ^ 2 - 1) = v ^ 2 by ring, mul_pow, ← _root_.pow_mul]; ring
  · rw [gaussianInt_pure_im_pow_two_mul_add_one]
    simp only [Zsqrtd.re_mul, mul_zero, pellShiftTerm,
      show (2 * t + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      show (2 * t + 1) / 2 = t by omega]
    rw [show (1 : ℤ) + (v ^ 2 - 1) = v ^ 2 by ring, mul_pow, pow_succ, pow_succ,
      ← _root_.pow_mul, show 2 * (t + 1) = 2 * t + 2 by ring, pow_add]
    ring

private lemma gaussianInt_one_im_pow_odd_re_eq_shift (v : ℤ) (m : ℕ) :
    ((⟨1, v⟩ : GaussianInt) ^ (2 * m + 1)).re =
      ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℕ) : ℤ) * (-(v ^ 2 - 1)) ^ k * pellShiftTerm (m - k) (v ^ 2 - 1) := by
  have hsq : (⟨1, v⟩ : GaussianInt) ^ 2 = ⟨-(v ^ 2 - 1), 0⟩ + ⟨0, 2 * v⟩ := by
    ext <;> simp [sq] <;> ring
  rw [show 2 * m + 1 = 1 + 2 * m by ring, pow_add, pow_one, _root_.pow_mul, hsq, add_pow,
    Finset.mul_sum, zsqrtd_re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gaussianInt_pure_re_pow, gaussianInt_natCast]
  have hre : ((⟨1, v⟩ : GaussianInt) * ((⟨(-(v ^ 2 - 1)) ^ k, 0⟩ : GaussianInt) *
      (⟨0, 2 * v⟩ : GaussianInt) ^ (m - k) * ⟨(m.choose k : ℤ), 0⟩)).re =
      ((m.choose k : ℕ) : ℤ) * (-(v ^ 2 - 1)) ^ k *
        ((⟨1, v⟩ : GaussianInt) * (⟨0, 2 * v⟩ : GaussianInt) ^ (m - k)).re := by
    set z : GaussianInt := (⟨1, v⟩ : GaussianInt) * (⟨0, 2 * v⟩ : GaussianInt) ^ (m - k)
    have hmul : (⟨1, v⟩ : GaussianInt) * ((⟨(-(v ^ 2 - 1)) ^ k, 0⟩ : GaussianInt) *
        (⟨0, 2 * v⟩ : GaussianInt) ^ (m - k) * ⟨(m.choose k : ℤ), 0⟩) =
        z * ⟨((m.choose k : ℕ) : ℤ) * (-(v ^ 2 - 1)) ^ k, 0⟩ := by
      dsimp only [z]
      have hcomm : (⟨(-(v ^ 2 - 1)) ^ k, 0⟩ : GaussianInt) * ⟨(m.choose k : ℤ), 0⟩ =
          ⟨((m.choose k : ℕ) : ℤ) * (-(v ^ 2 - 1)) ^ k, 0⟩ := by ext <;> simp; ring
      rw [← hcomm]; ring
    rw [hmul, Zsqrtd.re_mul]; simp only [mul_zero]; ring
  rw [hre, gaussianInt_one_im_mul_pure_im_pow_re]

private lemma gaussianInt_one_one_pow_odd_re (m : ℕ) :
    ((⟨1, 1⟩ : GaussianInt) ^ (2 * m + 1)).re = pellShiftTerm m 0 := by
  rw [gaussianInt_one_im_pow_odd_re_eq_shift]
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hrest : ∑ k ∈ Finset.Icc 1 m,
      ((m.choose k : ℕ) : ℤ) * (-((1 : ℤ) ^ 2 - 1)) ^ k * pellShiftTerm (m - k) (1 ^ 2 - 1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show -((1 : ℤ) ^ 2 - 1) = 0 by ring, zero_pow (by omega), mul_zero, zero_mul]
  rw [hrest, add_zero]; simp

/-! ### 2. $2$-Adic Binomial Divisibility and Shift Contradiction -/

private lemma nat_le_two_pow_sub_one : ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ (n - 1)
  | 0, h => absurd h (by decide)
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := nat_le_two_pow_sub_one (n + 1) (by omega)
    rw [show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ]; omega

private lemma two_pow_dvd_choose_mul_two_pow_of_ge_two {s r t e j : ℕ}
    (hs : s = 2 ^ r * t) (he : 3 ≤ e) (hj : 2 ≤ j) :
    2 ^ (r + 2 * e - 1) ∣ s.choose j * 2 ^ (j * e) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
  obtain ⟨a, q, hq_odd, hj_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j ≠ 0)
  have ha_le : a ≤ (j - 2) * e + 1 := by
    have h2a_le : 2 ^ a ≤ j := hj_eq ▸ Nat.le_mul_of_pos_right _ hq_odd.pos
    have hpow : 2 ^ a ≤ 2 ^ ((j - 2) * e + 1) := by
      rcases eq_or_ne j 2 with rfl | hj2
      · exact h2a_le.trans (by norm_num)
      · have hj3 : 3 ≤ j := by omega
        have h1 : j - 1 ≤ (j - 2) * e + 1 := by
          calc j - 1 ≤ (j - 2) * 3 + 1 := by omega
            _ ≤ (j - 2) * e + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ he) 1
        exact h2a_le.trans ((nat_le_two_pow_sub_one j (by omega)).trans
          (Nat.pow_le_pow_right (by decide) h1))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hch : j * s.choose j = s * (s - 1).choose (j - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (s - 1) (j - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.sub_add_cancel (by omega : 1 ≤ j)] at h1
    linarith
  have hexp : 2 ^ a * 2 ^ (r + 2 * e - 1) * 2 ^ ((j - 2) * e + 1 - a) = 2 ^ r * 2 ^ (j * e) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1
    have hje : 2 * e + (j - 2) * e = j * e := by
      calc 2 * e + (j - 2) * e = (2 + (j - 2)) * e := by ring
        _ = j * e := by rw [Nat.add_sub_cancel' hj]
    omega
  have hmul : 2 ^ a * (q * (s.choose j * 2 ^ (j * e))) =
      2 ^ a * (2 ^ (r + 2 * e - 1) *
        (2 ^ ((j - 2) * e + 1 - a) * t * (s - 1).choose (j - 1))) := by
    calc 2 ^ a * (q * (s.choose j * 2 ^ (j * e)))
        = (j * s.choose j) * 2 ^ (j * e) := by rw [hj_eq]; ring
      _ = (s * (s - 1).choose (j - 1)) * 2 ^ (j * e) := by rw [hch]
      _ = (2 ^ r * 2 ^ (j * e)) * (t * (s - 1).choose (j - 1)) := by rw [hs]; ring
      _ = 2 ^ a * (2 ^ (r + 2 * e - 1) *
            (2 ^ ((j - 2) * e + 1 - a) * t * (s - 1).choose (j - 1))) := by rw [← hexp]; ring
  have hdvd : 2 ^ (r + 2 * e - 1) ∣ q * (s.choose j * 2 ^ (j * e)) :=
    ⟨_, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hmul⟩
  exact (hq_odd.coprime_two_left.pow_left _).dvd_of_dvd_mul_left hdvd

private lemma two_pow_dvd_two_mul_choose_mul_two_pow_of_ge_three {s r t e k : ℕ}
    (hs : s = 2 ^ r * t) (he : 3 ≤ e) (hk : 3 ≤ k) (hkm : k ≤ 2 * s) :
    2 ^ (2 * s - 1 + r + 2 * e) ∣ (2 * s).choose k * 2 ^ (2 * s - k + k * e) := by
  obtain ⟨a, q, hq_odd, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have ha_le : a ≤ (k - 2) * (e - 1) := by
    have h2a_le : 2 ^ a ≤ k := hk_eq ▸ Nat.le_mul_of_pos_right _ hq_odd.pos
    have hpow : 2 ^ a ≤ 2 ^ ((k - 2) * (e - 1)) := by
      rcases eq_or_ne k 3 with rfl | hk3
      · exact h2a_le.trans ((by decide : 3 ≤ 2 ^ 2).trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · rcases eq_or_ne k 4 with rfl | hk4
        · exact h2a_le.trans ((by decide : 4 ≤ 2 ^ 4).trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
        · have hk5 : 5 ≤ k := by omega
          have h1 : k - 1 ≤ (k - 2) * (e - 1) := by
            calc k - 1 ≤ (k - 2) * 2 := by omega
              _ ≤ (k - 2) * (e - 1) := Nat.mul_le_mul_left _ (by omega)
          exact h2a_le.trans ((nat_le_two_pow_sub_one k (by omega)).trans
            (Nat.pow_le_pow_right (by decide) h1))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hch : k * (2 * s).choose k = (2 * s) * (2 * s - 1).choose (k - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (2 * s - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * s), Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
    linarith
  have hke : 2 * e + (k - 2) * e = k * e := by
    calc 2 * e + (k - 2) * e = (2 + (k - 2)) * e := by ring
      _ = k * e := by rw [Nat.add_sub_cancel' (by omega : 2 ≤ k)]
  have hexp : 2 ^ a * 2 ^ (2 * s - 1 + r + 2 * e) * 2 ^ ((k - 2) * (e - 1) - a) =
      2 ^ (r + 1) * 2 ^ (2 * s - k + k * e) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1
    have hke2 : (k - 2) * (e - 1) + (k - 2) = (k - 2) * e := by
      calc (k - 2) * (e - 1) + (k - 2) = (k - 2) * (e - 1 + 1) := by ring
        _ = (k - 2) * e := by rw [Nat.sub_add_cancel (by omega : 1 ≤ e)]
    omega
  have hmul : 2 ^ a * (q * ((2 * s).choose k * 2 ^ (2 * s - k + k * e))) =
      2 ^ a * (2 ^ (2 * s - 1 + r + 2 * e) *
        (2 ^ ((k - 2) * (e - 1) - a) * t * (2 * s - 1).choose (k - 1))) := by
    calc 2 ^ a * (q * ((2 * s).choose k * 2 ^ (2 * s - k + k * e)))
        = (k * (2 * s).choose k) * 2 ^ (2 * s - k + k * e) := by rw [hk_eq]; ring
      _ = (2 * s * (2 * s - 1).choose (k - 1)) * 2 ^ (2 * s - k + k * e) := by rw [hch]
      _ = (2 ^ (r + 1) * 2 ^ (2 * s - k + k * e)) * (t * (2 * s - 1).choose (k - 1)) := by
            rw [hs, pow_succ]; ring
      _ = 2 ^ a * (2 ^ (2 * s - 1 + r + 2 * e) *
            (2 ^ ((k - 2) * (e - 1) - a) * t * (2 * s - 1).choose (k - 1))) := by
            rw [← hexp]; ring
  have hdvd : 2 ^ (2 * s - 1 + r + 2 * e) ∣ q * ((2 * s).choose k * 2 ^ (2 * s - k + k * e)) :=
    ⟨_, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) hmul⟩
  exact (hq_odd.coprime_two_left.pow_left _).dvd_of_dvd_mul_left hdvd

private lemma odd_sq_eq_one_of_gaussianInt_one_im_pow_re_eq {v : ℤ} {m : ℕ}
    (hv : Odd v) (hm : 1 ≤ m)
    (heq : ((⟨1, v⟩ : GaussianInt) ^ (2 * m + 1)).re =
      ((⟨1, 1⟩ : GaussianInt) ^ (2 * m + 1)).re) :
    v ^ 2 = 1 := by
  by_contra hne
  set w : ℤ := v ^ 2 - 1 with hw_def
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨e, b, hb_odd, hw_abs⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hw_ne)
  have he3 : 3 ≤ e := by
    have h8 : (8 : ℤ) ∣ w := Int.eight_dvd_sq_sub_one_of_odd hv
    have h8_nat : 8 ∣ w.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h8
    rw [hw_abs] at h8_nat
    have h8_pow : 2 ^ 3 ∣ 2 ^ e :=
      (hb_odd.coprime_two_right.pow_right 3).symm.dvd_of_dvd_mul_right h8_nat
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h8_pow
  have h2e_w : ((2 ^ e : ℕ) : ℤ) ∣ w :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ⟨b, hw_abs⟩)
  rw [gaussianInt_one_im_pow_odd_re_eq_shift, gaussianInt_one_one_pow_odd_re] at heq
  have h2d_term (d : ℕ) : ((2 ^ d : ℕ) : ℤ) ∣ pellShiftTerm d w := by
    unfold pellShiftTerm; split_ifs
    · exact ⟨(-1) ^ (d / 2) * (1 + w) ^ (d / 2), by push_cast; ring⟩
    · exact ⟨(-1) ^ (d / 2 + 1) * (1 + w) ^ (d / 2 + 1), by push_cast; ring⟩
  rcases Nat.even_or_odd m with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have hs1 : 1 ≤ s := by omega
    rw [show s + s = 2 * s by ring] at heq
    obtain ⟨r, t, ht_odd, hs_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : s ≠ 0)
    have h2r_s : ((2 ^ r : ℕ) : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.mpr ⟨t, hs_eq⟩
    have hrange : Finset.range (2 * s + 1) =
        insert 0 (insert 1 (insert 2 (Finset.Icc 3 (2 * s)))) :=
      by ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)] at heq
    set M : ℕ := 2 * s - 1 + r + 2 * e
    have htail_dvd : ((2 ^ M : ℕ) : ℤ) ∣ ∑ k ∈ Finset.Icc 3 (2 * s),
        (((2 * s).choose k : ℕ) : ℤ) * (-w) ^ k * pellShiftTerm (2 * s - k) w := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ 2 * s := (Finset.mem_Icc.mp hk).2
      have hwk : ((2 ^ (k * e) : ℕ) : ℤ) ∣ (-w) ^ k := by
        rw [mul_comm k e, Nat.pow_mul, Nat.cast_pow]
        exact pow_dvd_pow_of_dvd (dvd_neg.mpr h2e_w) k
      have hnat := two_pow_dvd_two_mul_choose_mul_two_pow_of_ge_three hs_eq he3 hk3 hkm
      have hnat' : 2 ^ M ∣ (2 * s).choose k * 2 ^ (2 * s - k) * 2 ^ (k * e) := by
        rw [mul_assoc, ← pow_add]; exact hnat
      have hint : ((2 ^ M : ℕ) : ℤ) ∣
          (((2 * s).choose k : ℕ) : ℤ) * ((2 ^ (2 * s - k) : ℕ) : ℤ) * ((2 ^ (k * e) : ℕ) : ℤ) :=
        by exact_mod_cast hnat'
      have hprod := mul_dvd_mul (mul_dvd_mul (dvd_refl (((2 * s).choose k : ℕ) : ℤ)) hwk)
        (h2d_term (2 * s - k))
      exact dvd_trans hint (by convert hprod using 1; ring)
    have ht0 : pellShiftTerm (2 * s) w = (-1) ^ s * (2 : ℤ) ^ (2 * s) * (1 + w) ^ s := by
      simp [pellShiftTerm]
    have ht00 : pellShiftTerm (2 * s) 0 = (-1) ^ s * (2 : ℤ) ^ (2 * s) := by
      simp [pellShiftTerm]
    have ht1 : pellShiftTerm (2 * s - 1) w = (-1) ^ s * (2 : ℤ) ^ (2 * s - 1) * (1 + w) ^ s := by
      unfold pellShiftTerm
      simp only [show (2 * s - 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show (2 * s - 1) / 2 + 1 = s by omega]
    have ht2 : pellShiftTerm (2 * s - 2) w =
        (-1) ^ (s - 1) * (2 : ℤ) ^ (2 * s - 2) * (1 + w) ^ (s - 1) := by
      unfold pellShiftTerm
      simp only [show (2 * s - 2) % 2 = 0 by omega, ↓reduceIte,
        show (2 * s - 2) / 2 = s - 1 by omega]
    have h1w_sub : (1 + w) ^ s - 1 - (s : ℤ) * w =
        ∑ j ∈ Finset.Icc 2 s, ((s.choose j : ℕ) : ℤ) * w ^ j := by
      rw [add_comm 1 w, add_pow]
      have hr : Finset.range (s + 1) = insert 0 (insert 1 (Finset.Icc 2 s)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
        Nat.cast_one]
      have hcomm_sum : ∑ x ∈ Finset.Icc 2 s, w ^ x * (s.choose x : ℤ) =
          ∑ x ∈ Finset.Icc 2 s, (s.choose x : ℤ) * w ^ x :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm_sum]; ring
    have h01_dvd : ((2 ^ M : ℕ) : ℤ) ∣
        (pellShiftTerm (2 * s) w - pellShiftTerm (2 * s) 0) +
          (((2 * s).choose 1 : ℕ) : ℤ) * (-w) ^ 1 * pellShiftTerm (2 * s - 1) w := by
      have hcomb : (pellShiftTerm (2 * s) w - pellShiftTerm (2 * s) 0) +
            (((2 * s).choose 1 : ℕ) : ℤ) * (-w) ^ 1 * pellShiftTerm (2 * s - 1) w =
          (-1) ^ s * ((2 : ℤ) ^ (2 * s) *
            (((1 + w) ^ s - 1 - (s : ℤ) * w) - (s : ℤ) * w * ((1 + w) ^ s - 1))) := by
        rw [ht0, ht00, ht1, Nat.choose_one_right, pow_one]
        have h2s : (2 : ℤ) ^ (2 * s) = 2 * (2 : ℤ) ^ (2 * s - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * s), pow_succ']
        push_cast; rw [h2s]; ring
      rw [hcomb, h1w_sub]
      refine dvd_mul_of_dvd_right ?_ ((-1) ^ s)
      rw [mul_sub]
      refine _root_.dvd_sub ?_ ?_
      · rw [Finset.mul_sum]
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        have hnat := two_pow_dvd_choose_mul_two_pow_of_ge_two hs_eq he3 hj2
        have hint : ((2 ^ (r + 2 * e - 1) : ℕ) : ℤ) ∣
            ((s.choose j : ℕ) : ℤ) * ((2 ^ (j * e) : ℕ) : ℤ) := by exact_mod_cast hnat
        have hwj : ((2 ^ (j * e) : ℕ) : ℤ) ∣ w ^ j := by
          rw [mul_comm j e, Nat.pow_mul, Nat.cast_pow]; exact pow_dvd_pow_of_dvd h2e_w j
        have h2M : ((2 ^ M : ℕ) : ℤ) =
            (2 : ℤ) ^ (2 * s) * ((2 ^ (r + 2 * e - 1) : ℕ) : ℤ) := by
          push_cast; rw [← pow_add]; congr 1; dsimp [M]; omega
        rw [h2M]
        exact mul_dvd_mul dvd_rfl (dvd_trans hint (mul_dvd_mul dvd_rfl hwj))
      · have hwdvd : w ∣ (1 + w) ^ s - 1 := by
          simpa using sub_dvd_pow_sub_pow (1 + w) 1 s
        have h2e2 : ((2 ^ (2 * e) : ℕ) : ℤ) ∣ w * ((1 + w) ^ s - 1) := by
          rw [show 2 * e = e + e by ring, pow_add, Nat.cast_mul]
          exact mul_dvd_mul h2e_w (dvd_trans h2e_w hwdvd)
        have h2M : ((2 ^ M : ℕ) : ℤ) ∣
            (2 : ℤ) ^ (2 * s) * ((2 ^ r : ℕ) : ℤ) * ((2 ^ (2 * e) : ℕ) : ℤ) := by
          push_cast; rw [← pow_add, ← pow_add]; exact pow_dvd_pow (2 : ℤ) (by omega)
        exact dvd_trans h2M (by
          convert mul_dvd_mul (mul_dvd_mul dvd_rfl h2r_s) h2e2 using 1; ring)
    have hch2 : (2 * s).choose 2 = s * (2 * s - 1) := by
      have h1 := mul_mul_choose_add_two (2 * s) 0
      simp only [zero_add, mul_one, Nat.choose_zero_right] at h1
      have h2 : 2 * (2 * s).choose 2 = 2 * (s * (2 * s - 1)) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
    have ht2_tail_dvd : ((2 ^ M : ℕ) : ℤ) ∣
        (((2 * s).choose 2 : ℕ) : ℤ) * (-w) ^ 2 *
          ((-1) ^ (s - 1) * (2 : ℤ) ^ (2 * s - 2) * ((1 + w) ^ (s - 1) - 1)) := by
      have hwdvd : w ∣ (1 + w) ^ (s - 1) - 1 := by
        simpa using sub_dvd_pow_sub_pow (1 + w) 1 (s - 1)
      have h2e3 : ((2 ^ (3 * e) : ℕ) : ℤ) ∣ (-w) ^ 2 * ((1 + w) ^ (s - 1) - 1) := by
        rw [neg_sq, show 3 * e = e + e + e by ring, pow_add, pow_add, Nat.cast_mul, Nat.cast_mul,
          sq]
        exact mul_dvd_mul (mul_dvd_mul h2e_w h2e_w) (dvd_trans h2e_w hwdvd)
      have h2M : ((2 ^ M : ℕ) : ℤ) ∣
          ((2 ^ r : ℕ) : ℤ) * (2 : ℤ) ^ (2 * s - 2) * ((2 ^ (3 * e) : ℕ) : ℤ) := by
        push_cast; rw [← pow_add, ← pow_add]; exact pow_dvd_pow (2 : ℤ) (by omega)
      rw [hch2, Nat.cast_mul]
      exact dvd_trans h2M (by
        have hd := mul_dvd_mul (mul_dvd_mul h2r_s (dvd_refl ((2 : ℤ) ^ (2 * s - 2)))) h2e3
        exact dvd_trans hd ⟨((2 * s - 1 : ℕ) : ℤ) * (-1) ^ (s - 1), by ring⟩)
    have hlead_dvd : ((2 ^ M : ℕ) : ℤ) ∣
        (((2 * s).choose 2 : ℕ) : ℤ) * (-w) ^ 2 * ((-1) ^ (s - 1) * (2 : ℤ) ^ (2 * s - 2)) := by
      have hsplit : (((2 * s).choose 2 : ℕ) : ℤ) * (-w) ^ 2 *
            ((-1) ^ (s - 1) * (2 : ℤ) ^ (2 * s - 2)) =
          -((pellShiftTerm (2 * s) w - pellShiftTerm (2 * s) 0) +
              (((2 * s).choose 1 : ℕ) : ℤ) * (-w) ^ 1 * pellShiftTerm (2 * s - 1) w) -
          (((2 * s).choose 2 : ℕ) : ℤ) * (-w) ^ 2 *
            ((-1) ^ (s - 1) * (2 : ℤ) ^ (2 * s - 2) * ((1 + w) ^ (s - 1) - 1)) -
          ∑ k ∈ Finset.Icc 3 (2 * s),
            (((2 * s).choose k : ℕ) : ℤ) * (-w) ^ k * pellShiftTerm (2 * s - k) w := by
        rw [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero] at heq
        rw [ht2] at heq; linarith
      rw [hsplit]
      exact _root_.dvd_sub (_root_.dvd_sub (dvd_neg.mpr h01_dvd) ht2_tail_dvd) htail_dvd
    have hnat_lead : 2 ^ M ∣ s * (2 * s - 1) * w.natAbs ^ 2 * 2 ^ (2 * s - 2) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hlead_dvd
      rw [hch2, neg_sq] at h1
      simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc, mul_left_comm, mul_comm] using h1
    have hnat_eq : s * (2 * s - 1) * w.natAbs ^ 2 * 2 ^ (2 * s - 2) =
        2 ^ (2 * s - 2 + r + 2 * e) * (t * (2 * s - 1) * b ^ 2) := by
      calc s * (2 * s - 1) * w.natAbs ^ 2 * 2 ^ (2 * s - 2)
          = (2 ^ r * t) * (2 * s - 1) * (2 ^ e * b) ^ 2 * 2 ^ (2 * s - 2) := by
            rw [← hs_eq, ← hw_abs]
        _ = 2 ^ (2 * s - 2 + r + 2 * e) * (t * (2 * s - 1) * b ^ 2) := by
            rw [mul_pow, ← pow_mul, pow_add, pow_add]; ring
    rw [hnat_eq,
      show 2 ^ M = 2 ^ (2 * s - 2 + r + 2 * e) * 2 by
        rw [← pow_succ]; congr 1; dsimp [M]; omega] at hnat_lead
    have h2_odd : 2 ∣ t * (2 * s - 1) * b ^ 2 :=
      (mul_dvd_mul_iff_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))).mp hnat_lead
    have h2s1_odd : Odd (2 * s - 1) := ⟨s - 1, by omega⟩
    exact (Nat.not_even_iff_odd.mpr (Odd.mul (Odd.mul ht_odd h2s1_odd) hb_odd.pow))
      (even_iff_two_dvd.mpr h2_odd)
  · set m : ℕ := 2 * s + 1
    set M : ℕ := m + e
    have hrange : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at heq
    have htail_dvd : ((2 ^ M : ℕ) : ℤ) ∣ ∑ k ∈ Finset.Icc 2 m,
        ((m.choose k : ℕ) : ℤ) * (-w) ^ k * pellShiftTerm (m - k) w := by
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hwk : ((2 ^ (k * e) : ℕ) : ℤ) ∣ (-w) ^ k := by
        rw [mul_comm k e, Nat.pow_mul, Nat.cast_pow]
        exact pow_dvd_pow_of_dvd (dvd_neg.mpr h2e_w) k
      have h2M : ((2 ^ M : ℕ) : ℤ) ∣ ((2 ^ (k * e) : ℕ) : ℤ) * ((2 ^ (m - k) : ℕ) : ℤ) := by
        push_cast; rw [← pow_add]; apply pow_dvd_pow; dsimp [M]
        have hke_ge : e + k ≤ k * e := by nlinarith
        omega
      exact dvd_trans h2M (by
        have hd := mul_dvd_mul hwk (h2d_term (m - k))
        exact dvd_trans hd ⟨(m.choose k : ℤ), by ring⟩)
    have h0_dvd : ((2 ^ M : ℕ) : ℤ) ∣ pellShiftTerm m w - pellShiftTerm m 0 := by
      unfold pellShiftTerm
      simp only [show m % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        show m / 2 = s by omega]
      rw [show (-1 : ℤ) ^ (s + 1) * 2 ^ m * (1 + w) ^ (s + 1) -
            (-1) ^ (s + 1) * 2 ^ m * (1 + 0) ^ (s + 1) =
          (-1) ^ (s + 1) * (2 ^ m * ((1 + w) ^ (s + 1) - 1)) by ring]
      have hwdvd : w ∣ (1 + w) ^ (s + 1) - 1 := by
        simpa using sub_dvd_pow_sub_pow (1 + w) 1 (s + 1)
      have h2M : ((2 ^ M : ℕ) : ℤ) = (2 : ℤ) ^ m * ((2 ^ e : ℕ) : ℤ) := by
        push_cast; rw [← pow_add]
      rw [h2M]
      exact dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl (dvd_trans h2e_w hwdvd)) _
    have ht1 : pellShiftTerm (m - 1) w = (-1) ^ s * (2 : ℤ) ^ (m - 1) * (1 + w) ^ s := by
      unfold pellShiftTerm
      simp only [show (m - 1) % 2 = 0 by omega, ↓reduceIte, show (m - 1) / 2 = s by omega]
    have ht1_tail_dvd : ((2 ^ M : ℕ) : ℤ) ∣
        ((m.choose 1 : ℕ) : ℤ) * (-w) ^ 1 * ((-1) ^ s * (2 : ℤ) ^ (m - 1) * ((1 + w) ^ s - 1)) := by
      have hwdvd : w ∣ (1 + w) ^ s - 1 := by simpa using sub_dvd_pow_sub_pow (1 + w) 1 s
      have h2e2 : ((2 ^ (2 * e) : ℕ) : ℤ) ∣ (-w) * ((1 + w) ^ s - 1) := by
        rw [show 2 * e = e + e by ring, pow_add, Nat.cast_mul]
        exact mul_dvd_mul (dvd_neg.mpr h2e_w) (dvd_trans h2e_w hwdvd)
      have h2M : ((2 ^ M : ℕ) : ℤ) ∣ (2 : ℤ) ^ (m - 1) * ((2 ^ (2 * e) : ℕ) : ℤ) := by
        push_cast; rw [← pow_add]; apply pow_dvd_pow; dsimp [M]; omega
      rw [pow_one]
      exact dvd_trans h2M (by
        have hd := mul_dvd_mul (dvd_refl ((2 : ℤ) ^ (m - 1))) h2e2
        exact dvd_trans hd ⟨((m.choose 1 : ℕ) : ℤ) * (-1) ^ s, by ring⟩)
    have hlead_dvd : ((2 ^ M : ℕ) : ℤ) ∣
        ((m.choose 1 : ℕ) : ℤ) * (-w) * ((-1) ^ s * (2 : ℤ) ^ (m - 1)) := by
      have hsplit : ((m.choose 1 : ℕ) : ℤ) * (-w) * ((-1) ^ s * (2 : ℤ) ^ (m - 1)) =
          -(pellShiftTerm m w - pellShiftTerm m 0) -
          ((m.choose 1 : ℕ) : ℤ) * (-w) ^ 1 * ((-1) ^ s * (2 : ℤ) ^ (m - 1) * ((1 + w) ^ s - 1)) -
          ∑ k ∈ Finset.Icc 2 m, ((m.choose k : ℕ) : ℤ) * (-w) ^ k * pellShiftTerm (m - k) w := by
        rw [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero, ht1] at heq
        linarith
      rw [hsplit]
      exact _root_.dvd_sub (_root_.dvd_sub (dvd_neg.mpr h0_dvd) ht1_tail_dvd) htail_dvd
    have hnat_lead : 2 ^ M ∣ m * w.natAbs * 2 ^ (m - 1) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hlead_dvd
      rw [Nat.choose_one_right] at h1
      simpa [Int.natAbs_mul, Int.natAbs_pow, mul_assoc, mul_left_comm, mul_comm] using h1
    rw [hw_abs,
      show m * (2 ^ e * b) * 2 ^ (m - 1) = 2 ^ (m - 1 + e) * (m * b) by rw [pow_add]; ring,
      show 2 ^ M = 2 ^ (m - 1 + e) * 2 by rw [← pow_succ]; congr 1; dsimp [M]; omega] at hnat_lead
    have h2_odd : 2 ∣ m * b :=
      (mul_dvd_mul_iff_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))).mp hnat_lead
    exact (Nat.not_even_iff_odd.mpr (Odd.mul ⟨s, rfl⟩ hb_odd)) (even_iff_two_dvd.mpr h2_odd)

end Helpers

/-! ### 3. Main Odd-Exponent Pell-Power Theorems and Sharpness Witnesses -/

namespace Nat

/-- **Størmer's odd-prime Pell-power theorem**: for every odd prime $p$ and all
$x, y \in \mathbb{N}$, if $x^2 + 1 = 2 y^p$, then $x = 1$ and $y = 1$. -/
theorem sq_add_one_eq_two_mul_pow_odd_prime {p x y : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (h : x ^ 2 + 1 = 2 * y ^ p) :
    x = 1 ∧ y = 1 := by
  obtain ⟨m, hm_eq⟩ := hp_odd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hm1 : 1 ≤ m := by omega
  have hx_odd : Odd x := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨q, rfl⟩; have : (q + q) ^ 2 = 4 * q ^ 2 := by ring
    omega
  obtain ⟨k, rfl⟩ := hx_odd
  have hk_eq : ((k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 = (y : ℤ) ^ p := by
    have hZ : ((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1 = 2 * (y : ℤ) ^ p := by exact_mod_cast h
    push_cast at hZ; linarith
  have hy_odd : Odd (y : ℤ) := by
    have hyp_odd : Odd ((y : ℤ) ^ p) := hk_eq ▸ ⟨(k : ℤ) ^ 2 + (k : ℤ), by ring⟩
    rw [← Int.not_even_iff_odd]; intro hy_ev
    exact (Int.not_even_iff_odd.mpr hyp_odd) (hy_ev.pow_of_ne_zero (by omega))
  have hcop_ky : IsCoprime ((k : ℤ) + 1) (y : ℤ) := by
    have hcop_k : IsCoprime ((k : ℤ) + 1) (k : ℤ) := ⟨1, -1, by ring⟩
    obtain ⟨r, s, hrs⟩ := IsCoprime.pow_right (n := 2) hcop_k
    exact ⟨r - s * ((k : ℤ) + 1), s * (y : ℤ) ^ (p - 1), by
      have hyp : (y : ℤ) ^ (p - 1) * (y : ℤ) = (y : ℤ) ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      linear_combination hrs - s * hk_eq + s * hyp⟩
  obtain ⟨c, d, hcd, hcd_norm⟩ :=
    gaussianInt_pow_eq_of_sq_add_sq_eq_pow ⟨m, hm_eq⟩ hy_odd hcop_ky hk_eq
  have hex_uv : ∃ u v : ℤ, u ^ 2 + v ^ 2 = 2 * (y : ℤ) ∧
      (((⟨u, v⟩ : GaussianInt) ^ p).re = (2 : ℤ) ^ m ∨
        ((⟨u, v⟩ : GaussianInt) ^ p).re = -(2 : ℤ) ^ m) := by
    have h11_four : (⟨1, 1⟩ : GaussianInt) ^ 4 = ⟨-4, 0⟩ := by decide
    have h1m_four : (⟨1, -1⟩ : GaussianInt) ^ 4 = ⟨-4, 0⟩ := by decide
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · refine ⟨c - d, c + d, by linear_combination 2 * hcd_norm, ?_⟩
      have hfac : (⟨c - d, c + d⟩ : GaussianInt) = ⟨1, 1⟩ * ⟨c, d⟩ := by ext <;> simp <;> ring
      have hp_eq : p = 4 * q + 1 := by omega
      have hpow11 : (⟨1, 1⟩ : GaussianInt) ^ p = ⟨(-4) ^ q, 0⟩ * ⟨1, 1⟩ := by
        rw [hp_eq, pow_add, pow_one, _root_.pow_mul, h11_four, gaussianInt_pure_re_pow]
      have hpow_uv : (⟨c - d, c + d⟩ : GaussianInt) ^ p =
          ⟨(-4) ^ q, 0⟩ * ⟨1, 2 * (k : ℤ) + 1⟩ := by
        rw [hfac, mul_pow, hpow11, hcd, mul_assoc]
        congr 1; ext <;> simp; ring
      have hre : ((⟨c - d, c + d⟩ : GaussianInt) ^ p).re = (-1) ^ q * (2 : ℤ) ^ (q + q) := by
        rw [hpow_uv, Zsqrtd.re_mul]; simp only [mul_zero, mul_one]
        rw [show (-4 : ℤ) = (-1) * 2 ^ 2 by ring, mul_pow, ← _root_.pow_mul,
          show q + q = 2 * q by ring]; ring
      rcases neg_one_pow_eq_or ℤ q with hs | hs
      · exact Or.inl (by rw [hre, hs, one_mul])
      · exact Or.inr (by rw [hre, hs, neg_one_mul])
    · refine ⟨c + d, d - c, by linear_combination 2 * hcd_norm, ?_⟩
      have hfac : (⟨c + d, d - c⟩ : GaussianInt) = ⟨1, -1⟩ * ⟨c, d⟩ := by ext <;> simp; ring
      have hp_eq : p = 4 * q + 3 := by omega
      have h1m_three : (⟨1, -1⟩ : GaussianInt) ^ 3 = ⟨-2, 0⟩ * ⟨1, 1⟩ := by decide
      have hpow1m : (⟨1, -1⟩ : GaussianInt) ^ p = ⟨(-4) ^ q * (-2), 0⟩ * ⟨1, 1⟩ := by
        rw [hp_eq, pow_add, _root_.pow_mul, h1m_four, h1m_three, gaussianInt_pure_re_pow,
          ← mul_assoc]
        congr 1; ext <;> simp
      have hpow_uv : (⟨c + d, d - c⟩ : GaussianInt) ^ p =
          ⟨(-4) ^ q * (-2), 0⟩ * ⟨1, 2 * (k : ℤ) + 1⟩ := by
        rw [hfac, mul_pow, hpow1m, hcd, mul_assoc]
        congr 1; ext <;> simp; ring
      have hre : ((⟨c + d, d - c⟩ : GaussianInt) ^ p).re =
          (-1) ^ (q + 1) * (2 : ℤ) ^ (2 * q + 1) := by
        rw [hpow_uv, Zsqrtd.re_mul]; simp only [mul_zero, mul_one]
        rw [show (-4 : ℤ) = (-1) * 2 ^ 2 by ring, mul_pow, ← _root_.pow_mul, pow_succ, pow_succ]
        ring
      rcases neg_one_pow_eq_or ℤ (q + 1) with hs | hs
      · exact Or.inl (by rw [hre, hs, one_mul])
      · exact Or.inr (by rw [hre, hs, neg_one_mul])
  obtain ⟨u, v, huv_norm, hre_uv⟩ := hex_uv
  have hu_odd : Odd u := by
    rw [← Int.not_even_iff_odd]; rintro ⟨qu, rfl⟩
    have hv_even : Even v := (Int.even_pow.mp (by
      exact ⟨(y : ℤ) - 2 * qu ^ 2, by linarith⟩ : Even (v ^ 2))).1
    rcases hv_even with ⟨qv, rfl⟩
    rcases hy_odd with ⟨qy, hqy⟩
    have : 2 * (2 * qy + 1) = 4 * (qu ^ 2 + qv ^ 2) := by linear_combination -huv_norm - 2 * hqy
    omega
  have hv_odd : Odd v := by
    rw [← Int.not_even_iff_odd]; rintro ⟨qv, rfl⟩
    rcases hu_odd with ⟨qu, rfl⟩; rcases hy_odd with ⟨qy, hqy⟩
    have : 2 * (2 * qy + 1) = 4 * (qu ^ 2 + qu + qv ^ 2) + 1 := by
      linear_combination -huv_norm - 2 * hqy
    omega
  have hu_dvd : u ∣ (2 : ℤ) ^ m := by
    have hd := hm_eq ▸ gaussianInt_re_dvd_pow_odd u v m
    rcases hre_uv with h1 | h1
    · rwa [h1] at hd
    · exact dvd_neg.mp (h1 ▸ hd)
  have hu_abs1 : u.natAbs = 1 := by
    have hd_nat : u.natAbs ∣ 2 ^ m := by simpa using Int.natAbs_dvd_natAbs.mpr hu_dvd
    have hcop2 : Nat.Coprime u.natAbs (2 ^ m) :=
      (Int.natAbs_odd.mpr hu_odd).coprime_two_right.pow_right m
    exact Nat.eq_one_of_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_nat)
  obtain ⟨v', hv'_odd, hv'_norm, hv'_re⟩ : ∃ v' : ℤ, Odd v' ∧ 1 + v' ^ 2 = 2 * (y : ℤ) ∧
      (((⟨1, v'⟩ : GaussianInt) ^ (2 * m + 1)).re = (2 : ℤ) ^ m ∨
        ((⟨1, v'⟩ : GaussianInt) ^ (2 * m + 1)).re = -(2 : ℤ) ^ m) := by
    rcases Int.natAbs_eq_iff.mp hu_abs1 with rfl | rfl
    · exact ⟨v, hv_odd, by push_cast at huv_norm; linarith, by simpa [hm_eq] using hre_uv⟩
    · refine ⟨-v, hv_odd.neg, by push_cast at huv_norm; linarith, ?_⟩
      have hneg : (⟨1, -v⟩ : GaussianInt) = -⟨-1, v⟩ := by ext <;> simp
      have hp_odd' : Odd p := ⟨m, hm_eq⟩
      have hpow_neg : ((⟨1, -v⟩ : GaussianInt) ^ p).re = -((⟨-1, v⟩ : GaussianInt) ^ p).re := by
        rw [hneg, hp_odd'.neg_pow]; rfl
      rw [← hm_eq, hpow_neg]
      simp only [Nat.cast_one] at hre_uv
      rcases hre_uv with h1 | h1
      · exact Or.inr (by rw [h1])
      · exact Or.inl (by rw [h1, neg_neg])
  have hmod_p (w : ℤ) : (p : ℤ) ∣ ((⟨1, w⟩ : GaussianInt) ^ (2 * m + 1)).re - 1 := by
    rw [gaussianInt_one_im_pow_odd_re, ← hm_eq]
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [mul_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hp_ch : p ∣ p.choose (2 * j) := hp.dvd_choose_self (by omega) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast hp_ch) _) _
  have hre_11_pm : ((⟨1, 1⟩ : GaussianInt) ^ (2 * m + 1)).re = (2 : ℤ) ^ m ∨
      ((⟨1, 1⟩ : GaussianInt) ^ (2 * m + 1)).re = -(2 : ℤ) ^ m := by
    rw [gaussianInt_one_one_pow_odd_re]; unfold pellShiftTerm; split_ifs
    · simp only [add_zero, one_pow, mul_one]
      rcases neg_one_pow_eq_or ℤ (m / 2) with hs | hs
      · exact Or.inl (by rw [hs, one_mul])
      · exact Or.inr (by rw [hs, neg_one_mul])
    · simp only [add_zero, one_pow, mul_one]
      rcases neg_one_pow_eq_or ℤ (m / 2 + 1) with hs | hs
      · exact Or.inl (by rw [hs, one_mul])
      · exact Or.inr (by rw [hs, neg_one_mul])
  have hre_eq : ((⟨1, v'⟩ : GaussianInt) ^ (2 * m + 1)).re =
      ((⟨1, 1⟩ : GaussianInt) ^ (2 * m + 1)).re := by
    have hdiff_dvd : (p : ℤ) ∣ ((⟨1, v'⟩ : GaussianInt) ^ (2 * m + 1)).re -
        ((⟨1, 1⟩ : GaussianInt) ^ (2 * m + 1)).re := by
      have h1 := _root_.dvd_sub (hmod_p v') (hmod_p 1)
      simpa [sub_sub_sub_cancel_right] using h1
    have hp_ndvd : ¬ (p : ℤ) ∣ (2 : ℤ) ^ (m + 1) := by
      intro hd
      have hnat : p ∣ 2 ^ (m + 1) := by exact_mod_cast hd
      have hp2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hnat)).resolve_left hp.ne_one
      omega
    rcases hv'_re with hv1 | hv1 <;> rcases hre_11_pm with h11 | h11
    · rw [hv1, h11]
    · exfalso; rw [hv1, h11, sub_neg_eq_add, show (2 : ℤ) ^ m + 2 ^ m = 2 ^ (m + 1) by
        rw [pow_succ]; ring] at hdiff_dvd; exact hp_ndvd hdiff_dvd
    · exfalso; rw [hv1, h11, show -(2 : ℤ) ^ m - 2 ^ m = -(2 ^ (m + 1)) by
        rw [pow_succ]; ring] at hdiff_dvd; exact hp_ndvd (dvd_neg.mp hdiff_dvd)
    · rw [hv1, h11]
  have hv'_sq : v' ^ 2 = 1 := odd_sq_eq_one_of_gaussianInt_one_im_pow_re_eq hv'_odd hm1 hre_eq
  have hy1 : y = 1 := by exact_mod_cast (by linarith : (y : ℤ) = 1)
  subst hy1
  rw [_root_.one_pow] at h
  exact ⟨by nlinarith, rfl⟩

/-- Bidirectional characterization of $x^2 + 1 = 2 y^p$ for odd primes $p$. -/
theorem sq_add_one_eq_two_mul_pow_odd_prime_iff {p x y : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    x ^ 2 + 1 = 2 * y ^ p ↔ x = 1 ∧ y = 1 :=
  ⟨sq_add_one_eq_two_mul_pow_odd_prime hp hp_odd, by rintro ⟨rfl, rfl⟩; norm_num⟩

/-- **Størmer's odd-exponent Pell-power classification**: for every odd integer $n \ge 3$ and all
$x, y \in \mathbb{N}$, $x^2 + 1 = 2 y^n$ holds if and only if $x = 1$ and $y = 1$. -/
theorem sq_add_one_eq_two_mul_pow_odd_ge_three_iff {n x y : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) :
    x ^ 2 + 1 = 2 * y ^ n ↔ x = 1 ∧ y = 1 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_odd : Odd p := hp.odd_of_ne_two fun hp2 ↦ hn_odd.not_two_dvd_nat (hp2 ▸ hp_dvd)
  obtain ⟨q, hnq⟩ := hp_dvd
  have hq1 : 1 ≤ q := by rcases eq_or_ne q 0 with rfl | _ <;> omega
  rw [hnq, mul_comm p q, _root_.pow_mul y q p] at h
  obtain ⟨hx1, hyq1⟩ := sq_add_one_eq_two_mul_pow_odd_prime hp hp_odd h
  refine ⟨hx1, ?_⟩
  rcases y with _ | _ | y'
  · rw [zero_pow (by omega)] at hyq1; omega
  · rfl
  · have hlt := Nat.one_lt_pow (by omega : q ≠ 0) (by omega : 1 < y' + 2)
    rw [hyq1] at hlt; omega

/-- Sharpness witness showing the oddness hypothesis cannot be dropped to $p = 2$:
$7^2 + 1 = 2 \cdot 5^2$. -/
theorem exists_sq_add_one_eq_two_mul_pow_two_ne_one :
    ∃ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 2 ∧ ¬ (x = 1 ∧ y = 1) :=
  ⟨7, 5, by decide, by decide⟩

/-- Sharpness witness showing $3 \le n$ cannot be dropped to $n = 1$:
$3^2 + 1 = 2 \cdot 5^1$. -/
theorem exists_sq_add_one_eq_two_mul_pow_one_ne_one :
    ∃ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 1 ∧ ¬ (x = 1 ∧ y = 1) :=
  ⟨3, 5, by decide, by decide⟩

end Nat
