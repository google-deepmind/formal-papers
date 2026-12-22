module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ExponentialEquation.GaussianPowerSum

import PaperLib.NumberTheory.Diophantine.PellPowerPrime
import PaperLib.NumberTheory.Diophantine.QuarticBinomialPade
import PaperLib.NumberTheory.ExponentialEquation.NegativePellRecurrence
import PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutier
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Perfect Pell Powers, Ljunggren's Quartic Theorem, and Zhu–Le–Togbé

This module formalizes the perfect Pell power classifications and exponential sum-of-squares
consequences:

1. **Cubic and quintic Pell base cases and sharpness witnesses (in Lean with standard Lean
   axioms)**: proves unconditionally that `2 * z ^ 3 = y ^ 2 + 1 ↔ y = 1 ∧ z = 1` and
   `2 * z ^ 5 = y ^ 2 + 1 ↔ y = 1 ∧ z = 1` via Mordell's symmetric odd-exponent Gaussian-integer
   parametrization, and establishes explicit arithmetic sharpness witnesses for exponents
   `k ∈ {1, 2, 4}` in `2 * z ^ k = y ^ 2 + 1` and for the consecutive-square and coprimality
   hypotheses of Zhu–Le–Togbé.
2. **Ljunggren's quartic Pell theorem (1942) (in Lean with standard Lean axioms)**
   (`Nat.ljunggren_two_mul_pow_four_eq_sq_add_one`): proves unconditionally that the only
   natural-number solutions to `2 * z ^ 4 = y ^ 2 + 1` are `(y, z) ∈ {(1, 1), (239, 13)}`,
   combining the negative Pell recurrence classification for `z ≤ 2 * 10 ^ 21` with diagonal
   Padé approximants to `(1 - z) ^ (1 / 4)` at `z₀ = (1 - i) / (120 + 119 * i)` for
   `z > 2 * 10 ^ 21`.
3. **Cohn's perfect Pell powers theorem and odd powers of consecutive-square sums** (standard
   Lean axioms): for `k > 2`, reduce to Ljunggren's quartic theorem when `4 ∣ k`, and otherwise
   apply `Nat.sq_add_one_eq_two_mul_pow_odd_prime` at an odd prime divisor of `k`. This also
   excludes `y ^ q = a ^ 2 + (a + 1) ^ 2` for odd `q ≥ 3` and `y, a > 0`.
4. **Zhu–Le–Togbé (2012)** (`@[megatheorem_corollary]`): for a prime `p`, a prime `n > 3`,
   and coprime `x, y > 0` with `m > 0` and `y` not a sum of two consecutive squares, exclude
   `x ^ 2 + p ^ (2 * m) = 2 * y ^ n`. This result still uses the Bilu–Hanrot–Voutier
   primitive-divisor theorem at prime exponents `n ≥ 7`.

## Main declarations

* `Nat.two_mul_pow_three_eq_sq_add_one_iff`, `Nat.two_mul_pow_five_eq_sq_add_one_iff`: cubic and
  quintic Pell classifications proved in Lean with standard Lean axioms.
* `Nat.pellPower_sharpness_exp_one`, `Nat.pellPower_sharpness_exp_two`,
  `Nat.pellPower_sharpness_exp_four`, `Nat.zhuLeTogbe_sharpness_consec_squares`,
  `Nat.zhuLeTogbe_sharpness_not_coprime`: sharpness witnesses proved in Lean with standard Lean
  axioms.
* `Nat.ljunggren_two_mul_pow_four_eq_sq_add_one`,
  `Nat.ljunggren_two_mul_pow_four_eq_sq_add_one_iff`: Ljunggren's (1942) quartic Pell theorem
  and its bidirectional equivalence, proved unconditionally with standard Lean axioms.
* `Nat.two_mul_pow_eq_sq_add_one_iff`: Cohn's (1996) perfect Pell powers theorem (`k > 2`,
  standard Lean axioms).
* `Nat.pow_ne_sq_add_succ_sq_of_odd`: impossibility of `y ^ q = a ^ 2 + (a + 1) ^ 2` for odd
  `q ≥ 3` and `y, a > 0` (standard Lean axioms).
* `Nat.sq_add_prime_even_pow_ne_two_mul_pow`: nonexistence of `x ^ 2 + p ^ (2 * m) = 2 * y ^ n`
  for primes `p` and `n > 3` (`@[megatheorem_corollary]`).

## References

* Refik Keskin, Zafer Şiar, *A Note on Terai's Conjecture Concerning the Exponential Diophantine
  Equation x^{2}+b^{y}=c^{z}*, arXiv:2105.14814 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### 1. Cubic and Quintic Pell Base Cases and Sharpness Witnesses -/

/-- Parity and coprime sum-of-squares reduction for `2 * z ^ m = y ^ 2 + 1` at odd exponents `m`:
both `y` and `z` are positive and odd, and `X = (y + 1) / 2`, `Y = (y - 1) / 2` satisfy
`X - Y = 1`, `IsCoprime X Y`, and `X ^ 2 + Y ^ 2 = z ^ m`. -/
private lemma exists_coprime_sq_add_sq_of_two_mul_odd_pow_eq_sq_add_one {y z m : ℕ}
    (hm : Odd m) (heq : 2 * z ^ m = y ^ 2 + 1) :
    0 < z ∧ Odd z ∧ ∃ X Y : ℤ, X - Y = 1 ∧ IsCoprime X Y ∧ X ^ 2 + Y ^ 2 = (z : ℤ) ^ m := by
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  have hz_pos : 0 < z := by
    by_contra hz0
    obtain rfl : z = 0 := by omega
    rw [zero_pow hm_pos.ne', mul_zero] at heq
    omega
  have hy_odd : Odd y := by
    by_contra hy_ev
    rw [Nat.not_odd_iff_even] at hy_ev
    rcases hy_ev with ⟨k, rfl⟩
    have : 2 * z ^ m = 2 * (2 * k ^ 2) + 1 := by rw [heq]; ring
    omega
  rcases hy_odd with ⟨k, rfl⟩
  have hz_odd : Odd z := by
    by_contra hz_ev
    rw [Nat.not_odd_iff_even] at hz_ev
    rcases hz_ev with ⟨r, rfl⟩
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have h4 : 4 ∣ 2 * (r + r) ^ (m' + 1) :=
      ⟨r * (r + r) ^ m', by rw [pow_succ']; ring⟩
    rcases h4 with ⟨t, ht⟩
    have : 4 * t = 4 * (k ^ 2 + k) + 2 := by rw [← ht, heq]; ring
    omega
  let X : ℤ := (k : ℤ) + 1
  let Y : ℤ := (k : ℤ)
  refine ⟨hz_pos, hz_odd, X, Y, by dsimp [X, Y]; ring, ⟨1, -1, by dsimp [X, Y]; ring⟩, ?_⟩
  have heqz : 2 * (z : ℤ) ^ m = ((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1 := by exact_mod_cast heq
  have h2 : 2 * (X ^ 2 + Y ^ 2 - (z : ℤ) ^ m) = 0 := by
    calc 2 * (X ^ 2 + Y ^ 2 - (z : ℤ) ^ m)
        = ((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1 - 2 * (z : ℤ) ^ m := by
          dsimp [X, Y]; ring
      _ = 0 := by rw [heqz]; ring
  linarith

private lemma odd_sub_and_add_and_isCoprime_of_odd_sq_add_sq {c d z : ℤ}
    (hz_odd : Odd z) (hz_cd : z = c ^ 2 + d ^ 2) (hcd_cop : IsCoprime c d) :
    Odd (c - d) ∧ Odd (c + d) ∧ IsCoprime (c - d) (c + d) := by
  have hsub_odd : Odd (c - d) := by
    by_contra hev
    rw [Int.not_odd_iff_even] at hev
    rcases hev with ⟨k, hk⟩
    have hc_eq : c = d + 2 * k := by linarith
    rcases hz_odd with ⟨t, ht⟩
    have : 2 * t + 1 = 2 * (d ^ 2 + 2 * d * k + 2 * k ^ 2) := by rw [← ht, hz_cd, hc_eq]; ring
    omega
  have hadd_odd : Odd (c + d) := by
    rcases hsub_odd with ⟨k, hk⟩
    exact ⟨k + d, by linarith⟩
  have hcop : IsCoprime (c - d) (c + d) := by
    rcases hcd_cop with ⟨rc, rd, hrcd⟩
    rcases hsub_odd with ⟨ku, hku⟩
    refine ⟨1 - ku * (rc - rd), -ku * (rc + rd), ?_⟩
    linear_combination hku - 2 * ku * hrcd
  exact ⟨hsub_odd, hadd_odd, hcop⟩

private lemma four_dvd_quintic_companion_of_odd {u v : ℤ} (hu : Odd u) (hv : Odd v) :
    (4 : ℤ) ∣ u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4 := by
  rcases hu with ⟨ku, hku⟩
  rcases hv with ⟨kv, hkv⟩
  refine ⟨4 * ku ^ 4 + 8 * ku ^ 3 + 6 * ku ^ 2 + 2 * ku -
    40 * ku ^ 2 * kv ^ 2 - 40 * ku ^ 2 * kv - 10 * ku ^ 2 - 40 * ku * kv ^ 2 -
    40 * ku * kv - 10 * ku - 10 * kv ^ 2 - 10 * kv + 20 * kv ^ 4 + 40 * kv ^ 3 +
    30 * kv ^ 2 + 10 * kv - 1, ?_⟩
  rw [hku, hkv]
  ring

/-- **Cubic Pell classification**: the only natural-number solution to `2 * z ^ 3 = y ^ 2 + 1` is
`(y, z) = (1, 1)`. -/
theorem two_mul_pow_three_eq_sq_add_one_iff {y z : ℕ} :
    2 * z ^ 3 = y ^ 2 + 1 ↔ y = 1 ∧ z = 1 := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; decide⟩
  obtain ⟨hz_pos, hz_odd, X, Y, hXY_sub, hXY_cop, hXY_sq⟩ :=
    exists_coprime_sq_add_sq_of_two_mul_odd_pow_eq_sq_add_one (by decide : Odd 3) heq
  have hz_odd_z : Odd (z : ℤ) := by rcases hz_odd with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
  obtain ⟨c, d, hz_cd, _, hcd_pow⟩ :=
    GaussianInt.exists_odd_pow_of_sq_add_sq_eq_pow (by exact_mod_cast hz_pos) hz_odd_z
      (by decide : Odd 3) hXY_cop hXY_sq
  have hpow3 : (⟨c, d⟩ : GaussianInt) ^ 3 = ⟨c ^ 3 - 3 * c * d ^ 2, 3 * c ^ 2 * d - d ^ 3⟩ := by
    ext <;> simp [pow_succ, pow_zero] <;> ring
  rw [hpow3, Zsqrtd.ext_iff] at hcd_pow
  rcases hcd_pow with ⟨hX_cd, hY_cd⟩
  dsimp at hX_cd hY_cd
  have hfac : (c + d) * (c ^ 2 - 4 * c * d + d ^ 2) = 1 := by
    calc (c + d) * (c ^ 2 - 4 * c * d + d ^ 2) = X - Y := by rw [hX_cd, hY_cd]; ring
      _ = 1 := hXY_sub
  have habs : (c + d).natAbs = 1 :=
    Nat.eq_one_of_mul_eq_one_right (by simpa [Int.natAbs_mul] using congrArg Int.natAbs hfac)
  rcases Int.natAbs_eq (c + d) with hcd1 | hcd1 <;> rw [habs] at hcd1 <;> push_cast at hcd1
  · have hquad : c ^ 2 - 4 * c * d + d ^ 2 = 1 := by rw [hcd1, one_mul] at hfac; exact hfac
    have hsq : c ^ 2 + 2 * c * d + d ^ 2 = 1 := by linear_combination (c + d + 1) * hcd1
    have hcd0 : c * d = 0 := by linarith
    have hz1 : z = 1 := by exact_mod_cast (by linarith : (z : ℤ) = 1)
    subst hz1
    exact ⟨by nlinarith, rfl⟩
  · have hquad : c ^ 2 - 4 * c * d + d ^ 2 = -1 := by
      rw [hcd1, neg_one_mul] at hfac
      linarith
    have hsq : c ^ 2 + 2 * c * d + d ^ 2 = 1 := by linear_combination (c + d - 1) * hcd1
    have h6 : 6 * (c * d) = 2 := by linarith
    omega

/-- **Quintic Pell classification**: the only natural-number solution to `2 * z ^ 5 = y ^ 2 + 1`
is `(y, z) = (1, 1)`. -/
theorem two_mul_pow_five_eq_sq_add_one_iff {y z : ℕ} :
    2 * z ^ 5 = y ^ 2 + 1 ↔ y = 1 ∧ z = 1 := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; decide⟩
  obtain ⟨hz_pos, hz_odd, X, Y, hXY_sub, hXY_cop, hXY_sq⟩ :=
    exists_coprime_sq_add_sq_of_two_mul_odd_pow_eq_sq_add_one (by decide : Odd 5) heq
  have hz_odd_z : Odd (z : ℤ) := by rcases hz_odd with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
  obtain ⟨c, d, hz_cd, hcd_cop, hcd_pow⟩ :=
    GaussianInt.exists_odd_pow_of_sq_add_sq_eq_pow (by exact_mod_cast hz_pos) hz_odd_z
      (by decide : Odd 5) hXY_cop hXY_sq
  have hpow5 : (⟨c, d⟩ : GaussianInt) ^ 5 =
      ⟨c ^ 5 - 10 * c ^ 3 * d ^ 2 + 5 * c * d ^ 4,
       5 * c ^ 4 * d - 10 * c ^ 2 * d ^ 3 + d ^ 5⟩ := by
    ext <;> simp [pow_succ, pow_zero] <;> ring
  rw [hpow5, Zsqrtd.ext_iff] at hcd_pow
  rcases hcd_pow with ⟨hX_cd, hY_cd⟩
  dsimp at hX_cd hY_cd
  obtain ⟨hu_odd, hv_odd, _⟩ :=
    odd_sub_and_add_and_isCoprime_of_odd_sq_add_sq hz_odd_z hz_cd hcd_cop
  let u : ℤ := c - d
  let v : ℤ := c + d
  have huv_eq : u * (u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4) = -4 := by
    calc u * (u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4)
        = 4 * (Y - X) := by rw [hX_cd, hY_cd]; dsimp [u, v]; ring
      _ = -4 := by linarith
  obtain ⟨W, hW⟩ := four_dvd_quintic_companion_of_odd hu_odd hv_odd
  have huW : u * W = -1 := by
    have h4 : u * (4 * W) = -4 := by
      change u ^ 4 - 10 * u ^ 2 * v ^ 2 + 5 * v ^ 4 = 4 * W at hW
      rwa [hW] at huv_eq
    linarith
  have hu_abs : u.natAbs = 1 :=
    Nat.eq_one_of_mul_eq_one_right (by simpa [Int.natAbs_mul] using congrArg Int.natAbs huW)
  rcases Int.natAbs_eq u with hu1 | hu1 <;> rw [hu_abs] at hu1 <;> push_cast at hu1
  · have hv_eq : 5 * (v ^ 2 - 1) ^ 2 = 0 := by
      rw [hu1, one_pow, one_pow, one_mul, mul_one] at huv_eq
      linarith
    have hv2 : v ^ 2 = 1 := by nlinarith
    have hz1 : z = 1 := by
      have h2z : 2 * (z : ℤ) = u ^ 2 + v ^ 2 := by rw [hz_cd]; dsimp [u, v]; ring
      exact_mod_cast (by rw [hu1, hv2] at h2z; linarith : (z : ℤ) = 1)
    subst hz1
    exact ⟨by nlinarith, rfl⟩
  · have hv_eq : 5 * (v ^ 4 - 2 * v ^ 2) = 3 := by
      have hu2 : u ^ 2 = 1 := by rw [hu1]; ring
      have hu4 : u ^ 4 = 1 := by rw [hu1]; ring
      rw [hu4, hu2, hu1] at huv_eq
      linarith
    omega

/-- Sharpness witness for `2 * z ^ k = y ^ 2 + 1` at `k = 1`: `(y, z) = (3, 5) ≠ (1, 1)` satisfies
`2 * 5 ^ 1 = 3 ^ 2 + 1`. -/
theorem pellPower_sharpness_exp_one :
    2 * 5 ^ 1 = 3 ^ 2 + 1 ∧ (3, 5) ≠ (1, 1) := by
  decide

/-- Sharpness witnesses for `2 * z ^ k = y ^ 2 + 1` at `k = 2`: `(y, z) = (7, 5)` and
`(y, z) = (41, 29)` satisfy the negative Pell equation `2 * z ^ 2 = y ^ 2 + 1`. -/
theorem pellPower_sharpness_exp_two :
    2 * 5 ^ 2 = 7 ^ 2 + 1 ∧ 2 * 29 ^ 2 = 41 ^ 2 + 1 := by
  decide

/-- Sporadic seventh-convergent witness for `2 * z ^ k = y ^ 2 + 1` at `k = 4`:
`(y, z) = (239, 13) ≠ (1, 1)` satisfies `2 * 13 ^ 4 = 57122 = 239 ^ 2 + 1`. -/
theorem pellPower_sharpness_exp_four :
    2 * 13 ^ 4 = 239 ^ 2 + 1 ∧ (239, 13) ≠ (1, 1) := by
  decide

/-- Sharpness of `¬ Nat.IsSumOfConsecutiveSquares y` in Zhu–Le–Togbé: at
`(p, x, y, m, n) = (3, 79, 5, 1, 5)`, `3` and `5` are prime with `3 < 5`, `Nat.Coprime 79 5`,
`y = 5 = 1 ^ 2 + 2 ^ 2` is a sum of two consecutive squares, and `79 ^ 2 + 3 ^ 2 = 2 * 5 ^ 5`. -/
theorem zhuLeTogbe_sharpness_consec_squares :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ 3 < 5 ∧ Nat.Coprime 79 5 ∧
      Nat.IsSumOfConsecutiveSquares 5 ∧ 79 ^ 2 + 3 ^ (2 * 1) = 2 * 5 ^ 5 :=
  ⟨by decide, by decide, by decide, by decide, isSumOfConsecutiveSquares_five, by decide⟩

/-- Sharpness of `Nat.Coprime x y` in Zhu–Le–Togbé: at `(p, x, y, m, n) = (3, 243, 9, 5, 5)`,
`3` and `5` are prime with `3 < 5`, `9` is not a sum of two consecutive squares,
`¬ Nat.Coprime 243 9`, and `243 ^ 2 + 3 ^ 10 = 2 * 9 ^ 5`. -/
theorem zhuLeTogbe_sharpness_not_coprime :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ 3 < 5 ∧ ¬ Nat.Coprime 243 9 ∧
      ¬ Nat.IsSumOfConsecutiveSquares 9 ∧ 243 ^ 2 + 3 ^ (2 * 5) = 2 * 9 ^ 5 :=
  ⟨by decide, by decide, by decide, by decide, not_isSumOfConsecutiveSquares_nine, by decide⟩

/-! ### 2. Ljunggren's Quartic Pell Theorem -/

private noncomputable def ljunggrenM : ℂ := 120 + 119 * Complex.I

private def ljunggrenGaussToC (g : GaussianInt) : ℂ :=
  (g.re : ℂ) + (g.im : ℂ) * Complex.I

private lemma ljunggrenGaussToC_add (g₁ g₂ : GaussianInt) :
    ljunggrenGaussToC (g₁ + g₂) = ljunggrenGaussToC g₁ + ljunggrenGaussToC g₂ := by
  simp only [ljunggrenGaussToC, Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
  ring

private lemma ljunggrenGaussToC_sub (g₁ g₂ : GaussianInt) :
    ljunggrenGaussToC (g₁ - g₂) = ljunggrenGaussToC g₁ - ljunggrenGaussToC g₂ := by
  simp only [ljunggrenGaussToC, Zsqrtd.re_sub, Zsqrtd.im_sub, Int.cast_sub]
  ring

private lemma ljunggrenGaussToC_mul (g₁ g₂ : GaussianInt) :
    ljunggrenGaussToC (g₁ * g₂) = ljunggrenGaussToC g₁ * ljunggrenGaussToC g₂ := by
  simp only [ljunggrenGaussToC, Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul,
    Int.cast_neg, Int.cast_one]
  linear_combination -(g₁.im : ℂ) * (g₂.im : ℂ) * (Complex.I_sq)

private lemma ljunggrenGaussToC_pow (g : GaussianInt) (n : ℕ) :
    ljunggrenGaussToC (g ^ n) = ljunggrenGaussToC g ^ n := by
  induction n with
  | zero => simp [ljunggrenGaussToC]
  | succ n ih => rw [pow_succ, pow_succ, ljunggrenGaussToC_mul, ih]

private lemma ljunggrenGaussToC_intCast (k : ℤ) :
    ljunggrenGaussToC (k : GaussianInt) = (k : ℂ) := by
  simp [ljunggrenGaussToC]

private lemma ljunggrenGaussToC_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    ljunggrenGaussToC (∑ i ∈ s, f i) = ∑ i ∈ s, ljunggrenGaussToC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ljunggrenGaussToC]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ljunggrenGaussToC_add, ih]

private lemma one_le_norm_ljunggrenGaussToC {g : GaussianInt} (hg : ljunggrenGaussToC g ≠ 0) :
    (1 : ℝ) ≤ ‖ljunggrenGaussToC g‖ := by
  have hsq : ‖ljunggrenGaussToC g‖ ^ 2 = (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [ljunggrenGaussToC]
    ring
  have hne : g.re ≠ 0 ∨ g.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (by simp [ljunggrenGaussToC, h.1, h.2])
  have hge1_int : (1 : ℤ) ≤ g.re ^ 2 + g.im ^ 2 := by
    rcases hne with hre | him
    · have : (1 : ℤ) ≤ g.re ^ 2 := by
        rcases (by omega : g.re ≤ -1 ∨ 1 ≤ g.re) with h | h <;> nlinarith
      nlinarith
    · have : (1 : ℤ) ≤ g.im ^ 2 := by
        rcases (by omega : g.im ≤ -1 ∨ 1 ≤ g.im) with h | h <;> nlinarith
      nlinarith
  have hge1 : (1 : ℝ) ≤ ‖ljunggrenGaussToC g‖ ^ 2 := by
    rw [hsq]
    exact_mod_cast hge1_int
  nlinarith [norm_nonneg (ljunggrenGaussToC g)]

private lemma ljunggrenM_ne_zero : ljunggrenM ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [ljunggrenM] at hre

private lemma norm_ljunggrenM : ‖ljunggrenM‖ = 169 := by
  have hsq : ‖ljunggrenM‖ ^ 2 = (169 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [ljunggrenM]
    norm_num
  nlinarith [norm_nonneg ljunggrenM]

private lemma ljunggrenM_mul_baseZ : ljunggrenM * Complex.ljunggrenBaseZ = 1 - Complex.I := by
  rw [Complex.ljunggrenBaseZ_def]
  exact mul_div_cancel₀ _ ljunggrenM_ne_zero

private lemma ljunggrenM_mul_one_sub_baseZ :
    ljunggrenM * (1 - Complex.ljunggrenBaseZ) = 119 + 120 * Complex.I := by
  rw [mul_sub, mul_one, ljunggrenM_mul_baseZ]
  dsimp only [ljunggrenM]
  ring

private lemma norm_one_sub_I : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  have hsq : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.I),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private lemma norm_ljunggrenBaseZ : ‖Complex.ljunggrenBaseZ‖ = Real.sqrt 2 / 169 := by
  rw [Complex.ljunggrenBaseZ_def, norm_div, norm_one_sub_I]
  exact congrArg (Real.sqrt 2 / ·) norm_ljunggrenM

private lemma norm_ljunggrenBaseZ_lt_one : ‖Complex.ljunggrenBaseZ‖ < 1 := by
  rw [norm_ljunggrenBaseZ]
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

private lemma ljunggrenBaseZ_ne_zero : Complex.ljunggrenBaseZ ≠ 0 := by
  intro h
  have h0 := congrArg (‖·‖) h
  rw [norm_ljunggrenBaseZ, norm_zero] at h0
  have hpos : (0 : ℝ) < Real.sqrt 2 / 169 := by positivity
  linarith

private lemma norm_ljunggrenM_mul_baseZ :
    ‖ljunggrenM * Complex.ljunggrenBaseZ‖ = Real.sqrt 2 := by
  rw [ljunggrenM_mul_baseZ, norm_one_sub_I]

private lemma norm_ljunggrenM_mul_one_sub_baseZ :
    ‖ljunggrenM * (1 - Complex.ljunggrenBaseZ)‖ = 169 := by
  rw [ljunggrenM_mul_one_sub_baseZ]
  have hsq : ‖(119 : ℂ) + 120 * Complex.I‖ ^ 2 = (169 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  nlinarith [norm_nonneg ((119 : ℂ) + 120 * Complex.I)]

private lemma exists_gaussianInt_scaled_padeP (r : ℕ) :
    ∃ A : GaussianInt,
      ljunggrenGaussToC A =
        (8 * ljunggrenM) ^ r *
          Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r) := by
  have hterm : ∀ j ∈ Finset.range (r + 1), ∃ t : GaussianInt,
      ljunggrenGaussToC t =
        (8 * ljunggrenM) ^ r *
          ((((((r + j).choose r : ℚ) *
            (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
            ((r - j).factorial : ℚ) : ℚ) : ℂ) *
            Complex.ljunggrenBaseZ ^ (r - j) * (1 - Complex.ljunggrenBaseZ) ^ j)) := by
    intro j hj
    have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨c, hc⟩ := Rat.exists_int_eight_pow_mul_choose_quarter r (r - j) (Nat.sub_le r j)
    refine ⟨(((r + j).choose r : ℤ) * c : ℤ) *
      (⟨1, -1⟩ : GaussianInt) ^ (r - j) * (⟨119, 120⟩ : GaussianInt) ^ j, ?_⟩
    rw [ljunggrenGaussToC_mul, ljunggrenGaussToC_mul, ljunggrenGaussToC_intCast,
      ljunggrenGaussToC_pow, ljunggrenGaussToC_pow]
    have h1 : ljunggrenGaussToC ⟨1, -1⟩ = ljunggrenM * Complex.ljunggrenBaseZ := by
      rw [ljunggrenM_mul_baseZ]
      simp [ljunggrenGaussToC, sub_eq_add_neg]
    have h2 : ljunggrenGaussToC ⟨119, 120⟩ = ljunggrenM * (1 - Complex.ljunggrenBaseZ) := by
      rw [ljunggrenM_mul_one_sub_baseZ]
      simp [ljunggrenGaussToC]
    rw [h1, h2, mul_pow, mul_pow, mul_pow]
    have hcC : (c : ℂ) =
        (8 : ℂ) ^ r *
          ((∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ)) : ℚ) : ℂ) /
          (((r - j).factorial : ℚ) : ℂ) := by
      have hc' := congrArg (Rat.cast (K := ℂ)) hc
      simpa using hc'
    have hMsplit : ljunggrenM ^ r = ljunggrenM ^ (r - j) * ljunggrenM ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    rw [hMsplit, Int.cast_mul, hcC]
    push_cast
    ring
  choose f hf using hterm
  refine ⟨(((-1 : ℤ) ^ r : ℤ) : GaussianInt) * ∑ j ∈ (Finset.range (r +
      1)).attach, f j.val j.property, ?_⟩
  rw [ljunggrenGaussToC_mul, ljunggrenGaussToC_intCast, ljunggrenGaussToC_sum]
  rw [Complex.quarticPadeP_def, map_smul, map_sum, Algebra.smul_def, eq_ratCast]
  have hsum :
      ∑ j ∈ (Finset.range (r + 1)).attach, ljunggrenGaussToC (f j.val j.property) =
      ∑ j ∈ Finset.range (r + 1),
        (8 * ljunggrenM) ^ r *
          Polynomial.aeval Complex.ljunggrenBaseZ
            (Polynomial.C (((r + j).choose r : ℚ) *
              (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
              ((r - j).factorial : ℚ)) *
              Polynomial.X ^ (r - j) * (1 - Polynomial.X) ^ j) := by
    rw [← Finset.sum_attach (s := Finset.range (r + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf j.val j.property]
    simp [map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [hsum, ← Finset.mul_sum]
  push_cast
  ring

private lemma exists_gaussianInt_scaled_padeQ (r : ℕ) :
    ∃ B : GaussianInt,
      ljunggrenGaussToC B =
        (8 * ljunggrenM) ^ r *
          Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ r) := by
  have hterm : ∀ j ∈ Finset.range (r + 1), ∃ t : GaussianInt,
      ljunggrenGaussToC t =
        (8 * ljunggrenM) ^ r *
          (((((-1 : ℚ) ^ j * ((r + j).choose r : ℚ) *
            (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
            ((r - j).factorial : ℚ) : ℚ) : ℂ) *
            Complex.ljunggrenBaseZ ^ (r - j))) := by
    intro j hj
    have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨c, hc⟩ := Rat.exists_int_eight_pow_mul_choose_quarter r (r - j) (Nat.sub_le r j)
    refine ⟨((-1 : ℤ) ^ j * ((r + j).choose r : ℤ) * c : ℤ) *
      (⟨1, -1⟩ : GaussianInt) ^ (r - j) * (⟨120, 119⟩ : GaussianInt) ^ j, ?_⟩
    rw [ljunggrenGaussToC_mul, ljunggrenGaussToC_mul, ljunggrenGaussToC_intCast,
      ljunggrenGaussToC_pow, ljunggrenGaussToC_pow]
    have h1 : ljunggrenGaussToC ⟨1, -1⟩ = ljunggrenM * Complex.ljunggrenBaseZ := by
      rw [ljunggrenM_mul_baseZ]
      simp [ljunggrenGaussToC, sub_eq_add_neg]
    have h2 : ljunggrenGaussToC ⟨120, 119⟩ = ljunggrenM := by
      simp [ljunggrenGaussToC, ljunggrenM]
    rw [h1, h2, mul_pow, mul_pow]
    have hcC : (c : ℂ) =
        (8 : ℂ) ^ r *
          ((∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ)) : ℚ) : ℂ) /
          (((r - j).factorial : ℚ) : ℂ) := by
      have hc' := congrArg (Rat.cast (K := ℂ)) hc
      simpa using hc'
    have hMsplit : ljunggrenM ^ r = ljunggrenM ^ (r - j) * ljunggrenM ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    rw [hMsplit, Int.cast_mul, Int.cast_mul, hcC]
    push_cast
    ring
  choose f hf using hterm
  refine ⟨∑ j ∈ (Finset.range (r + 1)).attach, f j.val j.property, ?_⟩
  rw [ljunggrenGaussToC_sum, Complex.quarticPadeQ_def, map_sum, Finset.mul_sum]
  rw [← Finset.sum_attach (s := Finset.range (r + 1))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hf j.val j.property]
  simp [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]

private lemma norm_scaled_padeP_le (r : ℕ) :
    ‖(8 * ljunggrenM) ^ r *
        Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r)‖ ≤
      (341 / 338 : ℝ) * (5456 : ℝ) ^ r := by
  have h8 : (8 * ljunggrenM) ^ r *
        Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r) =
      (8 : ℂ) ^ r *
        (ljunggrenM ^ r * Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r)) := by
    rw [mul_pow, mul_assoc]
  rw [h8, norm_mul, norm_pow, show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num]
  have hP := Complex.norm_mul_pow_quarticPadeP_le r ljunggrenM Complex.ljunggrenBaseZ
  rw [norm_ljunggrenM_mul_baseZ, norm_ljunggrenM_mul_one_sub_baseZ] at hP
  have hsqrt2_le : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsum_le :
      (∑ j ∈ Finset.range (r + 1),
        ((r + 1).choose (r - j) : ℝ) * Real.sqrt 2 ^ (r - j) * (169 : ℝ) ^ j) ≤
      (341 / 2 : ℝ) ^ (r + 1) / 169 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 169)]
    rw [Finset.sum_mul]
    have hstep1 :
        ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose (r - j) : ℝ) * Real.sqrt 2 ^ (r - j) * (169 : ℝ) ^ j * 169 ≤
        ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose (r - j) : ℝ) * (3 / 2 : ℝ) ^ (r - j) * (169 : ℝ) ^ (j + 1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hpow_le : Real.sqrt 2 ^ (r - j) ≤ (3 / 2 : ℝ) ^ (r - j) :=
        pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsqrt2_le (r - j)
      rw [pow_succ (169 : ℝ) j, ← mul_assoc]
      gcongr
    have hreflect :
        ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose (r - j) : ℝ) * (3 / 2 : ℝ) ^ (r - j) * (169 : ℝ) ^ (j + 1) =
        ∑ k ∈ Finset.range (r + 1),
          ((r + 1).choose k : ℝ) * (3 / 2 : ℝ) ^ k * (169 : ℝ) ^ (r + 1 - k) := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ ((r + 1).choose k : ℝ) * (3 / 2 : ℝ) ^ k * (169 : ℝ) ^ (r + 1 - k)) (r + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : r + 1 - 1 - j = r - j := by omega
      have h2 : r + 1 - (r - j) = j + 1 := by omega
      rw [h1, h2]
    have hbinom :
        ∑ k ∈ Finset.range (r + 1),
          ((r + 1).choose k : ℝ) * (3 / 2 : ℝ) ^ k * (169 : ℝ) ^ (r + 1 - k) ≤
        (341 / 2 : ℝ) ^ (r + 1) := by
      have hfull : (341 / 2 : ℝ) ^ (r + 1) =
          ∑ k ∈ Finset.range (r + 2),
            (3 / 2 : ℝ) ^ k * (169 : ℝ) ^ (r + 1 - k) * ((r + 1).choose k : ℝ) := by
        rw [show (341 / 2 : ℝ) = 3 / 2 + 169 by norm_num]
        exact add_pow (3 / 2 : ℝ) (169 : ℝ) (r + 1)
      rw [Finset.sum_range_succ] at hfull
      have hlast_nn : 0 ≤ (3 / 2 : ℝ) ^ (r + 1) * (169 : ℝ) ^ (r + 1 - (r + 1)) *
          ((r + 1).choose (r + 1) : ℝ) := by positivity
      have heq :
          ∑ k ∈ Finset.range (r + 1),
            ((r + 1).choose k : ℝ) * (3 / 2 : ℝ) ^ k * (169 : ℝ) ^ (r + 1 - k) =
          ∑ k ∈ Finset.range (r + 1),
            (3 / 2 : ℝ) ^ k * (169 : ℝ) ^ (r + 1 - k) * ((r + 1).choose k : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    linarith [hstep1, hreflect, hbinom]
  have h1 :
      (8 : ℝ) ^ r * ‖ljunggrenM ^ r *
        Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r)‖ ≤
      (8 : ℝ) ^ r * ((4 : ℝ) ^ r * ((341 / 2 : ℝ) ^ (r + 1) / 169)) := by
    gcongr
    exact hP.trans (by gcongr)
  have h2 :
      (8 : ℝ) ^ r * ((4 : ℝ) ^ r * ((341 / 2 : ℝ) ^ (r + 1) / 169)) =
      (341 / 338 : ℝ) * (5456 : ℝ) ^ r := by
    rw [pow_succ]
    have hpow : (8 : ℝ) ^ r * (4 : ℝ) ^ r * (341 / 2 : ℝ) ^ r = (5456 : ℝ) ^ r := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    linear_combination (341 / 338 : ℝ) * hpow
  linarith

private lemma norm_scaled_pade_remainder_le (r : ℕ) :
    ‖(8 * ljunggrenM) ^ r *
        (Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r) *
          Complex.ljunggrenBaseRoot -
          Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ r))‖ ≤
      ((r : ℝ) + 1) / 400 * (8 / 335 : ℝ) ^ r := by
  rw [norm_mul, norm_pow, norm_mul, show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num, norm_ljunggrenM]
  rw [Complex.ljunggrenBaseRoot_def]
  have hrem := Complex.norm_quarticPade_remainder_le r norm_ljunggrenBaseZ_lt_one
  rw [norm_ljunggrenBaseZ] at hrem
  have hsqrt2_le : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hden_ge : (335 / 2 : ℝ) ≤ 169 - Real.sqrt 2 := by linarith
  have hden_pos : (0 : ℝ) < 169 - Real.sqrt 2 := by linarith
  have h1m : (1 : ℝ) - Real.sqrt 2 / 169 = (169 - Real.sqrt 2) / 169 := by ring
  have hrew :
      ((8 : ℝ) * 169) ^ r *
        (((r : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ r * (Real.sqrt 2 / 169) ^ (2 * r + 1) /
          (1 - Real.sqrt 2 / 169) ^ (r + 1)) =
      ((r : ℝ) + 1) / 4 * (Real.sqrt 2 / (169 - Real.sqrt 2)) *
        (4 / (169 - Real.sqrt 2)) ^ r := by
    rw [h1m, pow_succ, pow_succ, pow_mul, div_pow, div_pow, mul_pow]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsq2]
    have h169_ne : (169 : ℝ) ≠ 0 := by norm_num
    have hden_ne : (169 - Real.sqrt 2 : ℝ) ≠ 0 := hden_pos.ne'
    field_simp [h169_ne, hden_ne]
    simp only [← mul_pow]
    congr 1
    field_simp [h169_ne, hden_ne]
    ring
  have hfrac1 : Real.sqrt 2 / (169 - Real.sqrt 2) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hfrac2 : 4 / (169 - Real.sqrt 2) ≤ 8 / 335 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 335)]
    linarith
  have hpow_le : (4 / (169 - Real.sqrt 2)) ^ r ≤ (8 / 335 : ℝ) ^ r :=
    pow_le_pow_left₀ (by positivity) hfrac2 r
  calc
    ((8 : ℝ) * 169) ^ r *
        ‖Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r) *
          (1 - Complex.ljunggrenBaseZ) ^ (1 / 4 : ℂ) -
          Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ r)‖
      ≤ ((8 : ℝ) * 169) ^ r *
          (((r : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ r * (Real.sqrt 2 / 169) ^ (2 * r + 1) /
            (1 - Real.sqrt 2 / 169) ^ (r + 1)) := by gcongr
    _ = ((r : ℝ) + 1) / 4 * (Real.sqrt 2 / (169 - Real.sqrt 2)) *
          (4 / (169 - Real.sqrt 2)) ^ r := hrew
    _ ≤ ((r : ℝ) + 1) / 4 * (1 / 100) * (8 / 335 : ℝ) ^ r := by gcongr
    _ = ((r : ℝ) + 1) / 400 * (8 / 335 : ℝ) ^ r := by ring

private lemma pade_overlap_nat {m : ℕ} (hm : 7 ≤ m) :
    500 * (m + 1) ^ 6 * 5456 ^ (2 * (m + 2)) < 3000 ^ 3 * 1750 ^ (3 * m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep_m : 8 * (m + 2) ≤ 9 * (m + 1) := by omega
    have hpow6 : 8 ^ 6 * (m + 2) ^ 6 ≤ 9 ^ 6 * (m + 1) ^ 6 := by
      simpa [mul_pow] using Nat.pow_le_pow_left hstep_m 6
    have hconst : 9 ^ 6 * 5456 ^ 2 ≤ 8 ^ 6 * 1750 ^ 3 := by norm_num
    have h1 :
        8 ^ 6 * (500 * (m + 2) ^ 6 * 5456 ^ (2 * (m + 3))) ≤
        (9 ^ 6 * 5456 ^ 2) * (500 * (m + 1) ^ 6 * 5456 ^ (2 * (m + 2))) := by
      calc 8 ^ 6 * (500 * (m + 2) ^ 6 * 5456 ^ (2 * (m + 3)))
          = 500 * (8 ^ 6 * (m + 2) ^ 6) * (5456 ^ 2 * 5456 ^ (2 * (m + 2))) := by
            rw [show 2 * (m + 3) = 2 + 2 * (m + 2) by omega, pow_add]; ring
        _ ≤ 500 * (9 ^ 6 * (m + 1) ^ 6) * (5456 ^ 2 * 5456 ^ (2 * (m + 2))) := by gcongr
        _ = (9 ^ 6 * 5456 ^ 2) * (500 * (m + 1) ^ 6 * 5456 ^ (2 * (m + 2))) := by ring
    have h2 :
        (9 ^ 6 * 5456 ^ 2) * (500 * (m + 1) ^ 6 * 5456 ^ (2 * (m + 2))) <
        (8 ^ 6 * 1750 ^ 3) * (3000 ^ 3 * 1750 ^ (3 * m)) := by
      have hpos : 0 < 9 ^ 6 * 5456 ^ 2 := by norm_num
      exact (Nat.mul_lt_mul_of_pos_left ih hpos).trans_le
        (Nat.mul_le_mul_right _ hconst)
    have h3 :
        (8 ^ 6 * 1750 ^ 3) * (3000 ^ 3 * 1750 ^ (3 * m)) =
        8 ^ 6 * (3000 ^ 3 * 1750 ^ (3 * (m + 1))) := by
      rw [show 3 * (m + 1) = 3 + 3 * m by omega, pow_add]; ring
    have hlt :
        8 ^ 6 * (500 * (m + 2) ^ 6 * 5456 ^ (2 * (m + 3))) <
        8 ^ 6 * (3000 ^ 3 * 1750 ^ (3 * (m + 1))) := h1.trans_lt (h3 ▸ h2)
    exact Nat.lt_of_mul_lt_mul_left hlt

private lemma exists_pade_index {z : ℕ} (hz : 2 * 10 ^ 21 < z) :
    ∃ r : ℕ, 7 ≤ r ∧
      500 * 5456 ^ (2 * (r + 1)) < z ^ 3 ∧
      z * (r + 1) ^ 2 < 3000 * 1750 ^ r := by
  have hex : ∃ n : ℕ, 7 ≤ n ∧ z * (n + 1) ^ 2 < 3000 * 1750 ^ n := by
    refine ⟨z + 7, by omega, ?_⟩
    have hsq_le : ∀ k : ℕ, (k + 1) ^ 2 ≤ 10 ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ 10 k]
        have hstep : (k + 1 + 1) ^ 2 ≤ (k + 1) ^ 2 * 10 := by
          have h1 : (k + 1 + 1) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
          have h2 : (k + 1) ^ 2 * 10 = 10 * k ^ 2 + 20 * k + 10 := by ring
          omega
        exact hstep.trans (Nat.mul_le_mul_right 10 ih)
    have hlin_le : ∀ k : ℕ, k < 175 ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ 175 k]
        nlinarith
    have h1 : z < 175 ^ (z + 7) := (by omega : z < z + 7).trans (hlin_le (z + 7))
    have h2 : (z + 7 + 1) ^ 2 ≤ 10 ^ (z + 7) := hsq_le (z + 7)
    have hprod : z * (z + 7 + 1) ^ 2 < 175 ^ (z + 7) * 10 ^ (z + 7) :=
      (Nat.mul_lt_mul_of_pos_right h1 (by positivity)).trans_le (Nat.mul_le_mul_left _ h2)
    have h1750 : 175 ^ (z + 7) * 10 ^ (z + 7) = 1750 ^ (z + 7) := by
      rw [← mul_pow]; norm_num
    have hpos : 0 < 1750 ^ (z + 7) := by positivity
    omega
  classical
  let r := Nat.find hex
  have hr_spec : 7 ≤ r ∧ z * (r + 1) ^ 2 < 3000 * 1750 ^ r := Nat.find_spec hex
  refine ⟨r, hr_spec.1, ?_, hr_spec.2⟩
  rcases eq_or_lt_of_le hr_spec.1 with hr7 | hrgt
  · rw [← hr7]
    have hbase : 500 * 5456 ^ (2 * (7 + 1)) < (2 * 10 ^ 21) ^ 3 := by norm_num
    have hpow : (2 * 10 ^ 21) ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hz (by decide)
    exact hbase.trans hpow
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hm7 : 7 ≤ m := by omega
    have hnot : ¬ (7 ≤ m ∧ z * (m + 1) ^ 2 < 3000 * 1750 ^ m) :=
      Nat.find_min hex (by omega : m < r)
    have hmin : 3000 * 1750 ^ m ≤ z * (m + 1) ^ 2 := by
      by_contra hlt
      exact hnot ⟨hm7, by omega⟩
    have hcube : 3000 ^ 3 * 1750 ^ (3 * m) ≤ z ^ 3 * (m + 1) ^ 6 := by
      have h := Nat.pow_le_pow_left hmin 3
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m 3] at h
      simpa [show 2 * 3 = 6 by decide] using h
    have hov := pade_overlap_nat hm7
    rw [hm_eq]
    have hlt : 500 * 5456 ^ (2 * (m + 1 + 1)) * (m + 1) ^ 6 < z ^ 3 * (m + 1) ^ 6 := by
      calc 500 * 5456 ^ (2 * (m + 1 + 1)) * (m + 1) ^ 6
          = 500 * (m + 1) ^ 6 * 5456 ^ (2 * (m + 2)) := by ring
        _ < 3000 ^ 3 * 1750 ^ (3 * m) := hov
        _ ≤ z ^ 3 * (m + 1) ^ 6 := hcube
    exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Ljunggren's quartic Pell theorem (1942)**: the only natural-number solutions to
`2 * z ^ 4 = y ^ 2 + 1` are `(y, z) = (1, 1)` and `(y, z) = (239, 13)`.

Proved unconditionally under standard Lean axioms by combining the negative Pell recurrence
classification for `z ≤ 2 * 10 ^ 21` with diagonal Padé approximants to `(1 - z) ^ (1 / 4)` at
`z₀ = (1 - i) / (120 + 119 * i)` for `z > 2 * 10 ^ 21`.

References: W. Ljunggren, *Zur Theorie der Gleichung $x^2 + 1 = D y^4$*, Avh. Norske Vid. Akad.
Oslo I, Mat.-Naturv. Kl. 1942, No. 5, 1–27; R. Steiner and N. Tzanakis, *Simplifying the solution
of Ljunggren's equation $X^2 + 1 = 2 Y^4$*, J. Number Theory **37**(2) (1991), 123–132. -/
theorem ljunggren_two_mul_pow_four_eq_sq_add_one {y z : ℕ}
    (heq : 2 * z ^ 4 = y ^ 2 + 1) : (y = 1 ∧ z = 1) ∨ (y = 239 ∧ z = 13) := by
  by_cases hz_le : z ≤ 2 * 10 ^ 21
  · exact two_mul_pow_four_eq_sq_add_one_of_le heq hz_le
  · exfalso
    have hz_gt : 2 * 10 ^ 21 < z := by omega
    obtain ⟨p, q, hp_sq, hpq_bd⟩ :=
      exists_gaussianInt_approx_ljunggrenBaseRoot heq (by omega : 10 ≤ z)
    have hp_sq' : ‖ljunggrenGaussToC p‖ ^ 2 = 13 * (z : ℝ) := hp_sq
    obtain ⟨r, _, hboundA, hboundR⟩ := exists_pade_index hz_gt
    obtain ⟨Ar, hAr⟩ := exists_gaussianInt_scaled_padeP r
    obtain ⟨Br, hBr⟩ := exists_gaussianInt_scaled_padeQ r
    obtain ⟨Ar1, hAr1⟩ := exists_gaussianInt_scaled_padeP (r + 1)
    obtain ⟨Br1, hBr1⟩ := exists_gaussianInt_scaled_padeQ (r + 1)
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hp_ne : ljunggrenGaussToC p ≠ 0 := by
      intro h0
      have hsq := hp_sq'
      rw [h0, norm_zero] at hsq
      nlinarith
    have hdet_ne :
        ljunggrenGaussToC Ar * ljunggrenGaussToC Br1 -
          ljunggrenGaussToC Ar1 * ljunggrenGaussToC Br ≠ 0 := by
      rw [hAr, hBr, hAr1, hBr1]
      have hfac :
          (8 * ljunggrenM) ^ r *
            Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r) *
            ((8 * ljunggrenM) ^ (r + 1) *
              Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ (r + 1))) -
          (8 * ljunggrenM) ^ (r + 1) *
            Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP (r + 1)) *
            ((8 * ljunggrenM) ^ r *
              Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ r)) =
          (8 * ljunggrenM) ^ r * (8 * ljunggrenM) ^ (r + 1) *
            (Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP r) *
              Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ (r + 1)) -
            Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP (r + 1)) *
              Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ r)) := by ring
      rw [hfac]
      have h8M : (8 : ℂ) * ljunggrenM ≠ 0 := mul_ne_zero (by norm_num) ljunggrenM_ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero r h8M) (pow_ne_zero (r + 1) h8M))
        (Complex.quarticPade_det_ne_zero r ljunggrenBaseZ_ne_zero)
    have hnonzero :
        ljunggrenGaussToC (Ar * q - Br * p) ≠ 0 ∨
          ljunggrenGaussToC (Ar1 * q - Br1 * p) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h0, h1⟩
      rw [ljunggrenGaussToC_sub, ljunggrenGaussToC_mul, ljunggrenGaussToC_mul] at h0 h1
      have hprod :
          (ljunggrenGaussToC Ar * ljunggrenGaussToC Br1 -
            ljunggrenGaussToC Ar1 * ljunggrenGaussToC Br) * ljunggrenGaussToC p = 0 := by
        linear_combination ljunggrenGaussToC Ar1 * h0 - ljunggrenGaussToC Ar * h1
      exact mul_ne_zero hdet_ne hp_ne hprod
    have hsmall : ∀ k : ℕ, (k = r ∨ k = r + 1) →
        ∀ A B : GaussianInt,
          ljunggrenGaussToC A =
            (8 * ljunggrenM) ^ k *
              Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP k) →
          ljunggrenGaussToC B =
            (8 * ljunggrenM) ^ k *
              Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ k) →
          ‖ljunggrenGaussToC (A * q - B * p)‖ < 1 := by
      intro k hk A B hA hB
      have hsplit :
          ljunggrenGaussToC (A * q - B * p) =
            ljunggrenGaussToC A *
              (ljunggrenGaussToC q - ljunggrenGaussToC p * Complex.ljunggrenBaseRoot) +
            ljunggrenGaussToC p *
              (ljunggrenGaussToC A * Complex.ljunggrenBaseRoot - ljunggrenGaussToC B) := by
        rw [ljunggrenGaussToC_sub, ljunggrenGaussToC_mul, ljunggrenGaussToC_mul]
        ring
      have hterm1 :
          ‖ljunggrenGaussToC A‖ *
            ‖ljunggrenGaussToC q - ljunggrenGaussToC p * Complex.ljunggrenBaseRoot‖ < 1 / 2 := by
        have hA_bd : ‖ljunggrenGaussToC A‖ ≤ (341 / 338 : ℝ) * (5456 : ℝ) ^ (r + 1) := by
          rw [hA]
          have h1 := norm_scaled_padeP_le k
          have hk_le : k ≤ r + 1 := by rcases hk with rfl | rfl <;> omega
          have hpow : (5456 : ℝ) ^ k ≤ (5456 : ℝ) ^ (r + 1) :=
            pow_le_pow_right₀ (by norm_num) hk_le
          exact h1.trans (by gcongr)
        have hq_bd :
            ‖ljunggrenGaussToC q - ljunggrenGaussToC p * Complex.ljunggrenBaseRoot‖ ≤
              11 / ((z : ℝ) * Real.sqrt (z : ℝ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (z : ℝ) * Real.sqrt (z : ℝ))]
          have hpq' :
              ‖ljunggrenGaussToC q - ljunggrenGaussToC p * Complex.ljunggrenBaseRoot‖ *
                (z : ℝ) * Real.sqrt (z : ℝ) ≤ 11 := hpq_bd
          linarith
        have hprod_le :
            ‖ljunggrenGaussToC A‖ *
              ‖ljunggrenGaussToC q - ljunggrenGaussToC p * Complex.ljunggrenBaseRoot‖ ≤
            ((341 / 338 : ℝ) * 11) * (5456 : ℝ) ^ (r + 1) / ((z : ℝ) * Real.sqrt (z : ℝ)) := by
          calc
            ‖ljunggrenGaussToC A‖ *
                ‖ljunggrenGaussToC q - ljunggrenGaussToC p * Complex.ljunggrenBaseRoot‖
              ≤ ((341 / 338 : ℝ) * (5456 : ℝ) ^ (r + 1)) *
                  (11 / ((z : ℝ) * Real.sqrt (z : ℝ))) :=
                mul_le_mul hA_bd hq_bd (norm_nonneg _) (by positivity)
            _ = ((341 / 338 : ℝ) * 11) * (5456 : ℝ) ^ (r + 1) /
                  ((z : ℝ) * Real.sqrt (z : ℝ)) := by ring
        have hsq_lt :
            (((341 / 338 : ℝ) * 11) * (5456 : ℝ) ^ (r + 1) /
              ((z : ℝ) * Real.sqrt (z : ℝ))) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hz_pos.le,
            show ((z : ℝ) ^ 2 * (z : ℝ)) = (z : ℝ) ^ 3 by ring,
            show ((5456 : ℝ) ^ (r + 1)) ^ 2 = (5456 : ℝ) ^ (2 * (r + 1)) by
              rw [← pow_mul, mul_comm (r + 1) 2]]
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (z : ℝ) ^ 3)]
          have hbR : (500 : ℝ) * (5456 : ℝ) ^ (2 * (r + 1)) < (z : ℝ) ^ 3 := by
            exact_mod_cast hboundA
          have hconst : ((341 / 338 : ℝ) * 11) ^ 2 < (1 / 2 : ℝ) ^ 2 * 500 := by norm_num
          have hpow_pos : (0 : ℝ) < (5456 : ℝ) ^ (2 * (r + 1)) := by positivity
          nlinarith
        have hnn :
            0 ≤ ((341 / 338 : ℝ) * 11) * (5456 : ℝ) ^ (r + 1) /
              ((z : ℝ) * Real.sqrt (z : ℝ)) := by positivity
        have hlt_half :
            ((341 / 338 : ℝ) * 11) * (5456 : ℝ) ^ (r + 1) /
              ((z : ℝ) * Real.sqrt (z : ℝ)) < 1 / 2 := by nlinarith
        exact hprod_le.trans_lt hlt_half
      have hterm2 :
          ‖ljunggrenGaussToC p‖ *
            ‖ljunggrenGaussToC A * Complex.ljunggrenBaseRoot - ljunggrenGaussToC B‖ < 1 / 2 := by
        have hrem_k :
            ‖ljunggrenGaussToC A * Complex.ljunggrenBaseRoot - ljunggrenGaussToC B‖ ≤
              ((r : ℝ) + 1) / 400 * (8 / 335 : ℝ) ^ r := by
          have hfactor :
              ljunggrenGaussToC A * Complex.ljunggrenBaseRoot - ljunggrenGaussToC B =
                (8 * ljunggrenM) ^ k *
                  (Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeP k) *
                    Complex.ljunggrenBaseRoot -
                    Polynomial.aeval Complex.ljunggrenBaseZ (Complex.quarticPadeQ k)) := by
            rw [hA, hB]; ring
          rw [hfactor]
          have hrem := norm_scaled_pade_remainder_le k
          rcases hk with rfl | rfl
          · exact hrem
          · refine hrem.trans ?_
            rw [pow_succ]
            push_cast
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by positivity
            have hpow_nn : (0 : ℝ) ≤ (8 / 335 : ℝ) ^ r := by positivity
            have hstep : (((r : ℝ) + 1 + 1) / 400) * (8 / 335 : ℝ) ≤ ((r : ℝ) + 1) / 400 := by
              nlinarith
            nlinarith
        have hsq_lt :
            (‖ljunggrenGaussToC p‖ * (((r : ℝ) + 1) / 400 * (8 / 335 : ℝ) ^ r)) ^ 2 <
              (1 / 2 : ℝ) ^ 2 := by
          rw [mul_pow, hp_sq', mul_pow, div_pow,
            show ((8 / 335 : ℝ) ^ r) ^ 2 = ((64 / 112225 : ℝ)) ^ r by
              rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num]
          have h1750 : (64 / 112225 : ℝ) ≤ (1 / 1750 : ℝ) := by norm_num
          have hpow_le : (64 / 112225 : ℝ) ^ r ≤ (1 / 1750 : ℝ) ^ r :=
            pow_le_pow_left₀ (by norm_num) h1750 r
          have hbR : (z : ℝ) * ((r : ℝ) + 1) ^ 2 < 3000 * (1750 : ℝ) ^ r := by
            exact_mod_cast hboundR
          have h1750_pos : (0 : ℝ) < (1750 : ℝ) ^ r := by positivity
          have hinv : (1 / 1750 : ℝ) ^ r = ((1750 : ℝ) ^ r)⁻¹ := by
            rw [one_div, inv_pow]
          have h1 :
              13 * (z : ℝ) * (((r : ℝ) + 1) ^ 2 / 400 ^ 2 * (64 / 112225 : ℝ) ^ r) ≤
              (13 / 400 ^ 2 : ℝ) * ((z : ℝ) * ((r : ℝ) + 1) ^ 2) * ((1750 : ℝ) ^ r)⁻¹ := by
            rw [← hinv]
            have : 13 * (z : ℝ) * (((r : ℝ) + 1) ^ 2 / 400 ^ 2 * (64 / 112225 : ℝ) ^ r) =
                (13 / 400 ^ 2 : ℝ) * ((z : ℝ) * ((r : ℝ) + 1) ^ 2) * (64 / 112225 : ℝ) ^ r := by
              ring
            rw [this]
            gcongr
          have h2 :
              (13 / 400 ^ 2 : ℝ) * ((z : ℝ) * ((r : ℝ) + 1) ^ 2) * ((1750 : ℝ) ^ r)⁻¹ <
              (13 / 400 ^ 2 : ℝ) * (3000 * (1750 : ℝ) ^ r) * ((1750 : ℝ) ^ r)⁻¹ := by
            gcongr
          have h3 :
              (13 / 400 ^ 2 : ℝ) * (3000 * (1750 : ℝ) ^ r) * ((1750 : ℝ) ^ r)⁻¹ =
              (13 * 3000 / 400 ^ 2 : ℝ) := by
            field_simp [h1750_pos.ne']
          linarith [h1, h2, h3, show (13 * 3000 / 400 ^ 2 : ℝ) < (1 / 2 : ℝ) ^ 2 by norm_num]
        have hnn : 0 ≤ ‖ljunggrenGaussToC p‖ * (((r : ℝ) + 1) / 400 * (8 / 335 : ℝ) ^ r) := by
          positivity
        have hprod_le :
            ‖ljunggrenGaussToC p‖ *
              ‖ljunggrenGaussToC A * Complex.ljunggrenBaseRoot - ljunggrenGaussToC B‖ ≤
            ‖ljunggrenGaussToC p‖ * (((r : ℝ) + 1) / 400 * (8 / 335 : ℝ) ^ r) := by gcongr
        nlinarith
      have htri :
          ‖ljunggrenGaussToC (A * q - B * p)‖ ≤
            ‖ljunggrenGaussToC A‖ *
              ‖ljunggrenGaussToC q - ljunggrenGaussToC p * Complex.ljunggrenBaseRoot‖ +
            ‖ljunggrenGaussToC p‖ *
              ‖ljunggrenGaussToC A * Complex.ljunggrenBaseRoot - ljunggrenGaussToC B‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      linarith
    rcases hnonzero with hne0 | hne1
    · exact absurd (hsmall r (Or.inl rfl) Ar Br hAr hBr)
        (not_lt_of_ge (one_le_norm_ljunggrenGaussToC hne0))
    · exact absurd (hsmall (r + 1) (Or.inr rfl) Ar1 Br1 hAr1 hBr1)
        (not_lt_of_ge (one_le_norm_ljunggrenGaussToC hne1))

/-- Bidirectional form of Ljunggren's quartic Pell theorem: for all `y, z : ℕ`,
`2 * z ^ 4 = y ^ 2 + 1` if and only if `(y, z) = (1, 1)` or `(y, z) = (239, 13)`. -/
theorem ljunggren_two_mul_pow_four_eq_sq_add_one_iff {y z : ℕ} :
    2 * z ^ 4 = y ^ 2 + 1 ↔ (y = 1 ∧ z = 1) ∨ (y = 239 ∧ z = 13) :=
  ⟨ljunggren_two_mul_pow_four_eq_sq_add_one, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩

/-! ### 3. Cohn's Perfect Pell Powers Theorem and Zhu–Le–Togbé Corollaries -/

/-- Lehmer-pair and Bilu–Hanrot–Voutier primitive-divisor reduction for Zhu–Le–Togbé at prime
exponent `q ≥ 7`: if `z > 1` is odd and coprime `X, Y : ℤ` satisfy `X ^ 2 + Y ^ 2 = z ^ q`, then
Mordell's Gaussian parametrization produces `z = c ^ 2 + d ^ 2`, `(u, v) = (c ∓ d, c ± d)`, the
Lehmer companion value `v_q = lehmerCompanionInt (2 * u ^ 2) z q` satisfying
`|u * v_q| = |X - Y|`, and a prime `ℓ ∣ v_q` with `ℓ ∤ 2 * u * v`. -/
@[megatheorem_corollary]
private lemma exists_lehmer_primitive_prime_of_sq_add_sq_eq_prime_pow
    {q : ℕ} {X Y z : ℤ} (hq : q.Prime) (hq7 : 7 ≤ q) (hz1 : 1 < z) (hz_odd : Odd z)
    (hcop : IsCoprime X Y) (heq : X ^ 2 + Y ^ 2 = z ^ q) :
    ∃ c d u v vq : ℤ, ∃ ℓ : ℕ,
      z = c ^ 2 + d ^ 2 ∧
      ((u = c - d ∧ v = c + d) ∨ (u = c + d ∧ v = c - d)) ∧
      (u * vq).natAbs = (X - Y).natAbs ∧
      ℓ.Prime ∧
      (ℓ : ℤ) ∣ vq ∧
      ¬ (ℓ : ℤ) ∣ 2 * u * v := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨c, d, hz_cd, hcd_cop, hpow⟩ :=
    Int.exists_gaussianInt_odd_pow_of_sq_add_sq_eq_pow (by omega) hz_odd hq_odd hcop heq
  obtain ⟨hsub_odd, hadd_odd, hsub_add_cop⟩ :=
    odd_sub_and_add_and_isCoprime_of_odd_sq_add_sq hz_odd hz_cd hcd_cop
  let u : ℤ := if q % 4 = 1 then c - d else c + d
  let v : ℤ := if q % 4 = 1 then c + d else c - d
  have hu_or : (u = c - d ∧ v = c + d) ∨ (u = c + d ∧ v = c - d) := by
    dsimp [u, v]; split_ifs <;> simp
  have huv_sq : u ^ 2 + v ^ 2 = 2 * z := by
    rcases hu_or with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv, hz_cd] <;> ring
  have hu_odd : Odd u := by
    rcases hu_or with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact hu ▸ hsub_odd
    · exact hu ▸ hadd_odd
  have huv_cop : IsCoprime u v := by
    rcases hu_or with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hu ▸ hv ▸ hsub_add_cop
    · exact hu ▸ hv ▸ hsub_add_cop.symm
  have hu_ne : u ≠ 0 := by rintro h0; rcases hu_odd with ⟨k, hk⟩; omega
  have hcop_uz : Nat.Coprime u.natAbs z.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpu hpz ↦ ?_
    have hpu_z : (p : ℤ) ∣ u := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpu)
    have hpz_z : (p : ℤ) ∣ z := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpz)
    have hpv2 : (p : ℤ) ∣ v ^ 2 := by
      have hv2_eq : v ^ 2 = 2 * z - u ^ 2 := by linarith
      rw [hv2_eq]
      exact _root_.dvd_sub (dvd_mul_of_dvd_right hpz_z 2) (_root_.dvd_pow hpu_z two_ne_zero)
    have hpv_z : (p : ℤ) ∣ v := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpv2
    rcases huv_cop with ⟨ru, rv, hruv⟩
    have hp1 : (p : ℤ) ∣ 1 := hruv ▸ dvd_add (dvd_mul_of_dvd_right hpu_z ru)
      (dvd_mul_of_dvd_right hpv_z rv)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hp1))
  have hcop_2z : Nat.Coprime 2 z.natAbs := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h2z
    have h2z_int : (2 : ℤ) ∣ z := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2z)
    rcases hz_odd with ⟨k, hk⟩; rcases h2z_int with ⟨t, ht⟩; omega
  have hcop_c1_c2 : Nat.Coprime (2 * u ^ 2).natAbs z.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by decide]
    exact hcop_2z.mul_left (hcop_uz.pow_left 2)
  set r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hr2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2_ne : r2 ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  have hr2_sq : r2 ^ 2 = 2 := by
    dsimp [r2]
    rw [← Complex.ofReal_pow]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  let ζ : ℂ := ((u : ℂ) + (v : ℂ) * Complex.I) / r2
  let η : ℂ := ((u : ℂ) - (v : ℂ) * Complex.I) / r2
  have hadd : ζ + η = 2 * (u : ℂ) / r2 := by dsimp [ζ, η]; ring
  have hadd_sq : (ζ + η) ^ 2 = ((2 * u ^ 2 : ℤ) : ℂ) := by
    rw [hadd, div_pow, show (2 * (u : ℂ)) ^ 2 = 4 * (u : ℂ) ^ 2 by ring, hr2_sq]
    push_cast; ring
  have hmul : ζ * η = (z : ℂ) := by
    have huv_c : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 2 * (z : ℂ) := by exact_mod_cast huv_sq
    calc ζ * η = ((u : ℂ) ^ 2 - (v : ℂ) ^ 2 * Complex.I ^ 2) / r2 ^ 2 := by
          dsimp [ζ, η]; ring
      _ = ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) / 2 := by rw [Complex.I_sq, hr2_sq]; ring
      _ = (z : ℂ) := by rw [huv_c]; ring
  have hconj_ζ : starRingEnd ℂ ζ = η := by
    dsimp [ζ, η, r2]
    simp [sub_eq_add_neg]
  have hnorm_eq : ‖η‖ = ‖ζ‖ := by rw [← hconj_ζ, Complex.norm_conj]
  have hz_c_ne : (z : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hζ_ne : ζ ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hz_c_ne)
  have hη_ne : η ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hz_c_ne)
  have hLP : IsLehmerPair ζ η (2 * u ^ 2) z := by
    refine ⟨hadd_sq, hmul, mul_ne_zero two_ne_zero (pow_ne_zero 2 hu_ne), by omega,
      hcop_c1_c2, hnorm_eq.le, fun {m} hm hpow_m ↦ ?_⟩
    set θ : ℂ := ζ / η
    have hθ_int : IsIntegral ℤ θ :=
      ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hpow_m]⟩
    have hθ_inv : θ⁻¹ = θ ^ (m - 1) :=
      (eq_inv_of_mul_eq_one_right
        (by rw [← _root_.pow_succ', Nat.sub_add_cancel hm, hpow_m])).symm
    have hsum : θ + θ⁻¹ = ((((2 * u ^ 2 : ℤ) : ℚ) / (z : ℚ) - 2 : ℚ) : ℂ) := by
      rw [inv_div]
      dsimp [θ]
      push_cast
      have h1 : ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) := by ring
      field_simp [hζ_ne, hη_ne, hz_c_ne]
      rw [h1, hadd_sq, hmul]
      push_cast
      ring
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp <| (isIntegral_algebraMap_iff
      (A := ℚ) (B := ℂ)).mp (hsum ▸ hθ_int.add (hθ_inv ▸ hθ_int.pow (m - 1)))
    have hmul_int : (n + 2) * z = 2 * u ^ 2 := by
      have hz_q : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      exact_mod_cast (by
        have hn' : (n : ℚ) = ((2 * u ^ 2 : ℤ) : ℚ) / (z : ℚ) - 2 := hn
        push_cast at hn' ⊢
        field_simp [hz_q] at hn' ⊢
        linarith : ((n + 2 : ℤ) : ℚ) * (z : ℚ) = ((2 * u ^ 2 : ℤ) : ℚ))
    have hdvd_nat : z.natAbs ∣ (2 * u ^ 2).natAbs :=
      Int.natAbs_dvd_natAbs.mpr ⟨n + 2, by linarith⟩
    have hdvd1 : z.natAbs ∣ 1 := hcop_c1_c2.gcd_eq_one ▸ Nat.dvd_gcd hdvd_nat dvd_rfl
    have hle1 : z.natAbs ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
    omega
  let vq : ℤ := lehmerCompanionInt (2 * u ^ 2) z q
  have hvq_cast : ((u * vq : ℤ) : ℂ) = r2 * (ζ ^ q + η ^ q) / 2 := by
    have hu_c_ne : (u : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
    push_cast
    rw [IsLehmerPair.cast_lehmerCompanionInt_of_odd ζ η (2 * u ^ 2) z hq_odd, hadd]
    field_simp [hu_c_ne, hr2_ne]
  let ω : ℂ := (1 + Complex.I) / r2
  have hω_sq : ω ^ 2 = Complex.I := by
    calc ω ^ 2 = (1 + 2 * Complex.I + Complex.I ^ 2) / r2 ^ 2 := by dsimp [ω]; ring
      _ = Complex.I := by rw [Complex.I_sq, hr2_sq]; ring
  have hω_four : ω ^ 4 = -1 := by
    calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      _ = -1 := by rw [hω_sq, Complex.I_sq]
  have habs_eq : (u * vq).natAbs = (X - Y).natAbs := by
    let s : ℕ := q / 4
    by_cases hmod1 : q % 4 = 1
    · have hq_eq : q = 4 * s + 1 := by omega
      have hu_eq : u = c - d := by dsimp [u]; simp [hmod1]
      have hv_eq : v = c + d := by dsimp [v]; simp [hmod1]
      have hζ_fac : ζ = ω * ((c : ℂ) + (d : ℂ) * Complex.I) := by
        dsimp [ζ, ω]; rw [hu_eq, hv_eq]; push_cast
        have hmul_cd : (1 + Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I) =
            (c : ℂ) - (d : ℂ) + ((c : ℂ) + (d : ℂ)) * Complex.I := by
          calc (1 + Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I)
              = (c : ℂ) + (d : ℂ) * Complex.I ^ 2 + ((c : ℂ) + (d : ℂ)) * Complex.I := by ring
            _ = (c : ℂ) - (d : ℂ) + ((c : ℂ) + (d : ℂ)) * Complex.I := by rw [Complex.I_sq]; ring
        calc ((c : ℂ) - (d : ℂ) + ((c : ℂ) + (d : ℂ)) * Complex.I) / r2
            = (1 + Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I) / r2 := by rw [hmul_cd]
          _ = (1 + Complex.I) / r2 * ((c : ℂ) + (d : ℂ) * Complex.I) := by ring
      have hω_pow : ω ^ q = (-1 : ℂ) ^ s * ω := by
        rw [hq_eq, pow_add, pow_mul, hω_four, pow_one]
      have hζ_pow : ζ ^ q =
          (-1 : ℂ) ^ s * (((X : ℂ) - (Y : ℂ) + ((X : ℂ) + (Y : ℂ)) * Complex.I) / r2) := by
        rw [hζ_fac, mul_pow, hω_pow, ← hpow]
        dsimp [ω]
        have hmul_XY : (1 + Complex.I) * ((X : ℂ) + (Y : ℂ) * Complex.I) =
            (X : ℂ) - (Y : ℂ) + ((X : ℂ) + (Y : ℂ)) * Complex.I := by
          calc (1 + Complex.I) * ((X : ℂ) + (Y : ℂ) * Complex.I)
              = (X : ℂ) + (Y : ℂ) * Complex.I ^ 2 + ((X : ℂ) + (Y : ℂ)) * Complex.I := by ring
            _ = (X : ℂ) - (Y : ℂ) + ((X : ℂ) + (Y : ℂ)) * Complex.I := by rw [Complex.I_sq]; ring
        calc (-1 : ℂ) ^ s * ((1 + Complex.I) / r2) * ((X : ℂ) + (Y : ℂ) * Complex.I)
            = (-1 : ℂ) ^ s * ((1 + Complex.I) * ((X : ℂ) + (Y : ℂ) * Complex.I) / r2) := by ring
          _ = (-1 : ℂ) ^ s *
              (((X : ℂ) - (Y : ℂ) + ((X : ℂ) + (Y : ℂ)) * Complex.I) / r2) := by rw [hmul_XY]
      have hη_pow : η ^ q =
          (-1 : ℂ) ^ s * (((X : ℂ) - (Y : ℂ) - ((X : ℂ) + (Y : ℂ)) * Complex.I) / r2) := by
        rw [← hconj_ζ, ← map_pow, hζ_pow]
        dsimp [r2]
        simp [sub_eq_add_neg]
      have huvq_c : ((u * vq : ℤ) : ℂ) = (((-1) ^ s * (X - Y) : ℤ) : ℂ) := by
        rw [hvq_cast, hζ_pow, hη_pow]
        push_cast
        field_simp [hr2_ne]
        ring
      have huvq_z : u * vq = (-1) ^ s * (X - Y) := Int.cast_injective huvq_c
      rw [huvq_z, Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by decide,
        one_pow, one_mul]
    · have hmod3 : q % 4 = 3 := by rcases hq_odd with ⟨k, hk⟩; omega
      have hq_eq : q = 4 * s + 3 := by omega
      have hu_eq : u = c + d := by dsimp [u]; simp [hmod1]
      have hv_eq : v = c - d := by dsimp [v]; simp [hmod1]
      have hpow_conj : (X : ℂ) - (Y : ℂ) * Complex.I = ((c : ℂ) - (d : ℂ) * Complex.I) ^ q := by
        have hc := congrArg (starRingEnd ℂ) hpow
        simpa [sub_eq_add_neg] using hc
      have hζ_fac : ζ = ω * ((c : ℂ) - (d : ℂ) * Complex.I) := by
        dsimp [ζ, ω]; rw [hu_eq, hv_eq]; push_cast
        have hmul_cd : (1 + Complex.I) * ((c : ℂ) - (d : ℂ) * Complex.I) =
            (c : ℂ) + (d : ℂ) + ((c : ℂ) - (d : ℂ)) * Complex.I := by
          calc (1 + Complex.I) * ((c : ℂ) - (d : ℂ) * Complex.I)
              = (c : ℂ) - (d : ℂ) * Complex.I ^ 2 + ((c : ℂ) - (d : ℂ)) * Complex.I := by ring
            _ = (c : ℂ) + (d : ℂ) + ((c : ℂ) - (d : ℂ)) * Complex.I := by rw [Complex.I_sq]; ring
        calc ((c : ℂ) + (d : ℂ) + ((c : ℂ) - (d : ℂ)) * Complex.I) / r2
            = (1 + Complex.I) * ((c : ℂ) - (d : ℂ) * Complex.I) / r2 := by rw [hmul_cd]
          _ = (1 + Complex.I) / r2 * ((c : ℂ) - (d : ℂ) * Complex.I) := by ring
      have hω_pow : ω ^ q = (-1 : ℂ) ^ s * ((-1 + Complex.I) / r2) := by
        have hω3 : ω ^ 3 = (-1 + Complex.I) / r2 := by
          calc ω ^ 3 = ω ^ 2 * ω := by ring
            _ = Complex.I * ((1 + Complex.I) / r2) := by rw [hω_sq]
            _ = (Complex.I + Complex.I ^ 2) / r2 := by ring
            _ = (-1 + Complex.I) / r2 := by rw [Complex.I_sq]; ring
        rw [hq_eq, pow_add, pow_mul, hω_four, hω3]
      have hζ_pow : ζ ^ q =
          (-1 : ℂ) ^ s * ((-((X : ℂ) - (Y : ℂ)) + ((X : ℂ) + (Y : ℂ)) * Complex.I) / r2) := by
        rw [hζ_fac, mul_pow, hω_pow, ← hpow_conj]
        have hmul_XY : (-1 + Complex.I) * ((X : ℂ) - (Y : ℂ) * Complex.I) =
            -((X : ℂ) - (Y : ℂ)) + ((X : ℂ) + (Y : ℂ)) * Complex.I := by
          calc (-1 + Complex.I) * ((X : ℂ) - (Y : ℂ) * Complex.I)
              = -(X : ℂ) - (Y : ℂ) * Complex.I ^ 2 + ((X : ℂ) + (Y : ℂ)) * Complex.I := by ring
            _ = -((X : ℂ) - (Y : ℂ)) + ((X : ℂ) + (Y : ℂ)) * Complex.I := by
                rw [Complex.I_sq]; ring
        calc (-1 : ℂ) ^ s * ((-1 + Complex.I) / r2) * ((X : ℂ) - (Y : ℂ) * Complex.I)
            = (-1 : ℂ) ^ s * ((-1 + Complex.I) * ((X : ℂ) - (Y : ℂ) * Complex.I) / r2) := by ring
          _ = (-1 : ℂ) ^ s *
              ((-((X : ℂ) - (Y : ℂ)) + ((X : ℂ) + (Y : ℂ)) * Complex.I) / r2) := by rw [hmul_XY]
      have hη_pow : η ^ q =
          (-1 : ℂ) ^ s * ((-((X : ℂ) - (Y : ℂ)) - ((X : ℂ) + (Y : ℂ)) * Complex.I) / r2) := by
        rw [← hconj_ζ, ← map_pow, hζ_pow]
        dsimp [r2]
        simp [sub_eq_add_neg]
      have huvq_c : ((u * vq : ℤ) : ℂ) = (((-1) ^ (s + 1) * (X - Y) : ℤ) : ℂ) := by
        rw [hvq_cast, hζ_pow, hη_pow, pow_succ]
        push_cast
        field_simp [hr2_ne]
        ring
      have huvq_z : u * vq = (-1) ^ (s + 1) * (X - Y) := Int.cast_injective huvq_c
      rw [huvq_z, Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by decide,
        one_pow, one_mul]
  obtain ⟨ℓ, hprim⟩ :=
    hLP.exists_isLehmerPrimitiveDivisor_two_mul_prime_of_two_mul_sq hq hq7
  rw [LehmerSequence.isLehmerPrimitiveDivisor_iff] at hprim
  obtain ⟨hℓ, hdvd_2q, hndvd_disc, hlt⟩ := hprim
  rw [IsLehmerPair.lehmerSeqInt_two_mul ζ η q] at hdvd_2q
  have hndvd_uq : ¬ (ℓ : ℤ) ∣ lehmerSeqInt (2 * u ^ 2) z q := hlt q (by omega) (by omega)
  have hdvd_vq : (ℓ : ℤ) ∣ vq :=
    ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hdvd_2q).resolve_left hndvd_uq
  have hndvd_2uv : ¬ (ℓ : ℤ) ∣ 2 * u * v := by
    intro hdvd
    have hdisc_eq : (2 * u ^ 2) * (2 * u ^ 2 - 4 * z) = -(2 * u * v) ^ 2 := by
      have h4z : 4 * z = 2 * u ^ 2 + 2 * v ^ 2 := by linarith
      rw [h4z]; ring
    exact hndvd_disc (hdisc_eq ▸ dvd_neg.mpr (_root_.dvd_pow hdvd two_ne_zero))
  exact ⟨c, d, u, v, vq, ℓ, hz_cd, hu_or, habs_eq, hℓ, hdvd_vq, hndvd_2uv⟩

/-- Every natural number `k > 2` not divisible by `4` admits an odd prime divisor `q`. -/
private lemma exists_odd_prime_dvd_of_gt_two_of_not_four_dvd {k : ℕ} (hk : 2 < k) (h4 : ¬ 4 ∣ k) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ k := by
  rcases Nat.even_or_odd k with hk_ev | hk_odd
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hk_ev
    have hm_gt1 : 1 < m := by omega
    have hm_odd : Odd m := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      rintro ⟨t, rfl⟩
      exact h4 ⟨t, by ring⟩
    refine ⟨m.minFac, Nat.minFac_prime hm_gt1.ne', ?_, (Nat.minFac_dvd m).trans (dvd_mul_left m 2)⟩
    exact (Nat.minFac_prime hm_gt1.ne').odd_of_ne_two fun h2 ↦ by
      rcases hm_odd with ⟨t, ht⟩
      rcases h2 ▸ Nat.minFac_dvd m with ⟨s, hs⟩
      omega
  · refine ⟨k.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd k⟩
    exact (Nat.minFac_prime (by omega)).odd_of_ne_two fun h2 ↦ by
      rcases hk_odd with ⟨t, ht⟩
      rcases h2 ▸ Nat.minFac_dvd k with ⟨s, hs⟩
      omega

/-- **Cohn's perfect Pell powers theorem (1996)**: for natural numbers `y, z, k` with `k > 2`,
`2 * z ^ k = y ^ 2 + 1` if and only if `(y, z) = (1, 1)` or `(k, y, z) = (4, 239, 13)`.

Reference: J. H. E. Cohn, *Perfect Pell powers*, Glasgow Math. J. **38**(1) (1996), 19–20. -/
theorem two_mul_pow_eq_sq_add_one_iff {y z k : ℕ} (hk : 2 < k) :
    2 * z ^ k = y ^ 2 + 1 ↔ (y = 1 ∧ z = 1) ∨ (k = 4 ∧ y = 239 ∧ z = 13) := by
  constructor
  · intro heq
    rcases le_or_gt z 1 with hz_le | hz1
    · rcases eq_or_ne z 0 with rfl | hz0
      · rw [zero_pow (by omega), mul_zero] at heq
        omega
      · obtain rfl : z = 1 := by omega
        rw [one_pow, mul_one] at heq
        exact Or.inl ⟨by nlinarith, rfl⟩
    · by_cases h4 : 4 ∣ k
      · obtain ⟨r, rfl⟩ := h4
        have hr_pos : 0 < r := by omega
        have heq4 : 2 * (z ^ r) ^ 4 = y ^ 2 + 1 := by
          rwa [← pow_mul, mul_comm r 4]
        rcases ljunggren_two_mul_pow_four_eq_sq_add_one heq4 with ⟨_, hzr1⟩ | ⟨rfl, hzr13⟩
        · exact absurd hzr1 (Nat.one_lt_pow hr_pos.ne' hz1).ne'
        · have hz_dvd : z ∣ 13 :=
            ⟨z ^ (r - 1), by rw [← _root_.pow_succ', Nat.sub_add_cancel hr_pos, hzr13]⟩
          have hz13 : z = 13 :=
            ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hz_dvd).resolve_left (by omega)
          subst hz13
          have hr1 : r = 1 := by
            by_contra hr_ne
            have hr2 : 2 ≤ r := by omega
            have h169 : 13 ^ 2 ≤ 13 ^ r := Nat.pow_le_pow_right (by decide) hr2
            omega
          subst hr1
          exact Or.inr ⟨rfl, rfl, rfl⟩
      · exfalso
        obtain ⟨q, hq, hq_odd, hqk⟩ := exists_odd_prime_dvd_of_gt_two_of_not_four_dvd hk h4
        obtain ⟨r, rfl⟩ := hqk
        have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at hk
        let z₁ : ℕ := z ^ r
        have hz₁_gt1 : 1 < z₁ := Nat.one_lt_pow hr_pos.ne' hz1
        have heq_q : 2 * z₁ ^ q = y ^ 2 + 1 := by
          dsimp [z₁]; rwa [← pow_mul, mul_comm r q]
        exact hz₁_gt1.ne' (sq_add_one_eq_two_mul_pow_odd_prime hq hq_odd heq_q.symm).2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · simp
    · decide

/-- **Odd perfect powers are never positive sums of two consecutive squares**: for every odd
exponent `q ≥ 3` and all positive integers `y, a > 0`, `y ^ q ≠ a ^ 2 + (a + 1) ^ 2`. -/
theorem pow_ne_sq_add_succ_sq_of_odd {y a q : ℕ} (hq_odd : Odd q) (hq : 3 ≤ q)
    (hy : 0 < y) (ha : 0 < a) :
    y ^ q ≠ a ^ 2 + (a + 1) ^ 2 := by
  intro heq
  rcases eq_or_lt_of_le (show 1 ≤ y by omega) with rfl | hy1
  · rw [one_pow] at heq
    have hge : 5 ≤ a ^ 2 + (a + 1) ^ 2 := by nlinarith [ha]
    omega
  · have h2 : 2 * y ^ q = (2 * a + 1) ^ 2 + 1 := by linear_combination 2 * heq
    rcases (two_mul_pow_eq_sq_add_one_iff (by omega : 2 < q)).mp h2 with ⟨_, rfl⟩ | ⟨rfl, _, _⟩
    · exact (lt_irrefl 1) hy1
    · exact absurd hq_odd (by decide)

/-- **Zhu–Le–Togbé theorem on `x ^ 2 + p ^ (2 * m) = 2 * y ^ n`** (H. Zhu, M. Le, and A. Togbé,
*Bull. Aust. Math. Soc.* **86**, 2012, 303–314): for every prime `p`, every prime `n > 3`, and all
positive integers `x, y, m > 0` with `Nat.Coprime x y` such that `y` is not a sum of two
consecutive squares, `x ^ 2 + p ^ (2 * m) ≠ 2 * y ^ n`. -/
@[megatheorem_corollary]
theorem sq_add_prime_even_pow_ne_two_mul_pow {p n x y m : ℕ} (hp : p.Prime) (hn : n.Prime)
    (hn3 : 3 < n) (hx : 0 < x) (hy : 0 < y) (hm : 0 < m) (hcop : x.Coprime y)
    (hns : ¬ Nat.IsSumOfConsecutiveSquares y) :
    x ^ 2 + p ^ (2 * m) ≠ 2 * y ^ n := by
  have hn4 : n ≠ 4 := by rintro rfl; exact absurd hn (by decide)
  have hn6 : n ≠ 6 := by rintro rfl; exact absurd hn (by decide)
  by_cases hn5 : n = 5
  · subst hn5
    exact sq_add_prime_even_pow_ne_two_mul_pow_five hp hx hy hm hcop hns
  · have hn7 : 7 ≤ n := by omega
    intro heq
    have hy_ne1 : y ≠ 1 := fun hy1 ↦ hns (hy1 ▸ isSumOfConsecutiveSquares_one)
    have hy1 : 1 < y := by omega
    have hp_odd : Odd p := by
      rcases hp.eq_two_or_odd' with rfl | hodd
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        have h4p : 4 ∣ 2 ^ (2 * (m' + 1)) := ⟨2 ^ (2 * m'), by
          rw [show 2 * (m' + 1) = 2 + 2 * m' by omega, pow_add]; rfl⟩
        have h2x2 : 2 ∣ x ^ 2 := by
          rcases h4p with ⟨t, ht⟩
          rw [ht] at heq
          exact ⟨y ^ n - 2 * t, by omega⟩
        have h2x : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow h2x2
        have h4sum : 4 ∣ 2 * y ^ n := by
          rw [← heq]; rcases h2x with ⟨k, rfl⟩; exact dvd_add ⟨k ^ 2, by ring⟩ h4p
        have h2yn : 2 ∣ y ^ n := by rcases h4sum with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have h2y : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow h2yn
        have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2x h2y
        omega
      · exact hodd
    have hpm_odd : Odd (p ^ m) := hp_odd.pow
    have hx_odd : Odd x := by
      by_contra hx_ev
      rw [Nat.not_odd_iff_even] at hx_ev
      rcases hx_ev with ⟨k, rfl⟩; rcases hp_odd.pow (n := 2 * m) with ⟨t, ht⟩
      have : (k + k) ^ 2 + p ^ (2 * m) = 2 * (2 * k ^ 2 + t) + 1 := by rw [ht]; ring
      omega
    have hy_odd : Odd y := by
      rcases hx_odd with ⟨kx, hkx⟩; rcases hpm_odd with ⟨kp, hkp⟩
      have hmod4 : (2 * y ^ n) % 4 = 2 := by
        rw [← heq, show p ^ (2 * m) = (p ^ m) ^ 2 by ring, hkx, hkp,
          show (2 * kx + 1) ^ 2 + (2 * kp + 1) ^ 2 =
            4 * (kx ^ 2 + kx + kp ^ 2 + kp) + 2 by ring]
        omega
      by_contra hy_ev
      rw [Nat.not_odd_iff_even] at hy_ev
      rcases hy_ev with ⟨ky, rfl⟩
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have h4 : 4 ∣ 2 * (ky + ky) ^ (n' + 1) :=
        ⟨ky * (ky + ky) ^ n', by rw [pow_succ']; ring⟩
      rcases h4 with ⟨t, ht⟩
      rw [ht] at hmod4
      omega
    have hcop_xp : x.Coprime (p ^ m) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hpx
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hp2 : p ^ 2 ∣ 2 * y ^ n := by
        rw [← heq]
        rcases hpx with ⟨kx, rfl⟩
        exact dvd_add ⟨kx ^ 2, by ring⟩
          ⟨p ^ (2 * m'), by rw [show 2 * (m' + 1) = 2 + 2 * m' by omega, pow_add]⟩
      have hp_dvd_2yn : p ∣ 2 * y ^ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
      have hpyn : p ∣ y ^ n := by
        rcases hp.dvd_mul.mp hp_dvd_2yn with hp2' | hpyn
        · exfalso
          have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hp2'
          have hp_ge : 2 ≤ p := hp.two_le
          rcases hp_odd with ⟨t, ht⟩
          omega
        · exact hpyn
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx (hp.dvd_of_dvd_pow hpyn))
    let X : ℤ := ((x : ℤ) + (p : ℤ) ^ m) / 2
    let Y : ℤ := ((x : ℤ) - (p : ℤ) ^ m) / 2
    have hX_mul : 2 * X = (x : ℤ) + (p : ℤ) ^ m := by
      apply Int.mul_ediv_cancel'
      rcases hx_odd with ⟨kx, hkx⟩; rcases hpm_odd with ⟨kp, hkp⟩
      have hkpz : (p : ℤ) ^ m = 2 * (kp : ℤ) + 1 := by exact_mod_cast hkp
      exact ⟨(kx : ℤ) + (kp : ℤ) + 1, by rw [hkx, hkpz]; push_cast; ring⟩
    have hY_mul : 2 * Y = (x : ℤ) - (p : ℤ) ^ m := by
      apply Int.mul_ediv_cancel'
      rcases hx_odd with ⟨kx, hkx⟩; rcases hpm_odd with ⟨kp, hkp⟩
      have hkpz : (p : ℤ) ^ m = 2 * (kp : ℤ) + 1 := by exact_mod_cast hkp
      exact ⟨(kx : ℤ) - (kp : ℤ), by rw [hkx, hkpz]; push_cast; ring⟩
    have hXY_sq : X ^ 2 + Y ^ 2 = (y : ℤ) ^ n := by
      have heqz : (x : ℤ) ^ 2 + ((p : ℤ) ^ m) ^ 2 = 2 * (y : ℤ) ^ n := by
        exact_mod_cast (show x ^ 2 + (p ^ m) ^ 2 = 2 * y ^ n by
          simpa [show p ^ (2 * m) = (p ^ m) ^ 2 by ring] using heq)
      have h4 : 4 * (X ^ 2 + Y ^ 2 - (y : ℤ) ^ n) = 0 := by
        calc 4 * (X ^ 2 + Y ^ 2 - (y : ℤ) ^ n)
            = (2 * X) ^ 2 + (2 * Y) ^ 2 - 4 * (y : ℤ) ^ n := by ring
          _ = 2 * ((x : ℤ) ^ 2 + ((p : ℤ) ^ m) ^ 2 - 2 * (y : ℤ) ^ n) := by
              rw [hX_mul, hY_mul]; ring
          _ = 0 := by rw [heqz]; ring
      linarith
    have hXY_sub : X - Y = (p : ℤ) ^ m := by linarith
    have hXY_cop : IsCoprime X Y := by
      have hcop_z : IsCoprime (x : ℤ) ((p : ℤ) ^ m) := by
        simpa only [Int.natCast_pow] using hcop_xp.isCoprime
      rcases hcop_z with ⟨rx, rp, hrxp⟩
      have hsum : X + Y = (x : ℤ) := by linarith
      exact ⟨rx + rp, rx - rp, by linear_combination hrxp + rx * hsum + rp * hXY_sub⟩
    have hy_odd_z : Odd (y : ℤ) := by rcases hy_odd with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
    obtain ⟨c, d, u, v, vq, ℓ, hy_cd, hu_or, habs, hℓ, hdvd_vq, hndvd_2uv⟩ :=
      exists_lehmer_primitive_prime_of_sq_add_sq_eq_prime_pow hn hn7
        (by exact_mod_cast hy1) hy_odd_z hXY_cop hXY_sq
    have habs_pm : u.natAbs * vq.natAbs = p ^ m := by
      simpa [hXY_sub, Int.natAbs_mul, Int.natAbs_pow] using habs
    have hℓ_vq_nat : ℓ ∣ vq.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_vq)
    have hℓ_eq_p : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp
      (hℓ.dvd_of_dvd_pow (habs_pm ▸ dvd_mul_of_dvd_right hℓ_vq_nat u.natAbs))
    have hu_abs_one : u.natAbs = 1 := by
      by_contra hne1
      have hpos : 0 < u.natAbs * vq.natAbs := habs_pm ▸ pow_pos hp.pos m
      have hu0 : u.natAbs ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hpos; omega
      have hgt1 : 1 < u.natAbs := by omega
      have hr : u.natAbs.minFac.Prime := Nat.minFac_prime hgt1.ne'
      have hr_eq_p : u.natAbs.minFac = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp
        (hr.dvd_of_dvd_pow (habs_pm ▸ dvd_mul_of_dvd_left (Nat.minFac_dvd u.natAbs) vq.natAbs))
      have hℓ_u_nat : ℓ ∣ u.natAbs := by
        rw [hℓ_eq_p, ← hr_eq_p]
        exact Nat.minFac_dvd u.natAbs
      have hℓ_u : (ℓ : ℤ) ∣ u := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hℓ_u_nat)
      exact hndvd_2uv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_u 2) v)
    have hu_abs_int : |u| = 1 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hu_abs_one
    apply hns
    rw [isSumOfConsecutiveSquares_iff_exists_int_sq_add_sq]
    refine ⟨c, d, hy_cd, ?_⟩
    rcases hu_or with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩
    · exact Or.inl (hu_eq ▸ hu_abs_int)
    · exact Or.inr (hu_eq ▸ hu_abs_int)

end Nat
