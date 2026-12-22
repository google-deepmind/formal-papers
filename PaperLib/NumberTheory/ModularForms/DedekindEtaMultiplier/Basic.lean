module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Knopp's Explicit Multiplier System for the Dedekind Eta Function: Basic Definitions

This module defines Knopp's modified sign, extended Jacobi symbols, and explicit $24$-th root
of unity multiplier $\nu_\eta(M)$ for $M \in \mathrm{SL}_2(\mathbb{Z})$, and proves basic
evaluations, unit-modulus and $24$-th root of unity properties, the left-multiplication cocycle
law under $T$, and the negation law for $-M$.

## Main declarations

- `ModularForm.knoppSign`: Knopp's modified sign $\mathrm{sgn}(x) \in \{1, -1\}$ with
  $\mathrm{sgn}(0) = 1$.
- `ModularForm.jacobiStar`, `ModularForm.jacobiSub`, `ModularForm.jacobiSub_eq_knopp_pow`:
  extended Jacobi symbols $\left(\frac{d}{c}\right)^*$ and $\left(\frac{c}{d}\right)_*$.
- `ModularForm.etaMultiplier`: Knopp's explicit $24$-th root of unity multiplier $\nu_\eta(M)$ for
  $M \in \mathrm{SL}_2(\mathbb{Z})$.
- `ModularForm.etaMultiplier_one`, `ModularForm.etaMultiplier_T`,
  `ModularForm.etaMultiplier_S`, `ModularForm.etaMultiplier_neg_one`,
  `ModularForm.etaMultiplier_neg`: explicit evaluations at $1$, $T$, $S$, $-1$, and $-M$.
- `ModularForm.norm_etaMultiplier`, `ModularForm.etaMultiplier_pow_24`: unit-modulus and $24$-th
  root of unity properties.
- `ModularForm.etaMultiplier_T_mul`: left-multiplication cocycle law under $T$.

## References

- M. I. Knopp, *Modular Functions in Analytic Number Theory*, Markham, 1970, Chapter 3.
* Kazuhide Matsuda, *Analogue of the theta group $Γ_θ$*, arXiv:2602.22471 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open UpperHalfPlane hiding I
open Complex
open scoped MatrixGroups ModularForm Real

namespace ModularForm

/-! ### 1. Knopp's Sign and Extended Jacobi Symbols -/

/-- Knopp's modified sign function on integers, returning `-1` for `x < 0` and `1` for `0 ≤ x`. -/
def knoppSign (x : ℤ) : ℤ :=
  if x < 0 then -1 else 1

/-- Explicit defining formula for `ModularForm.knoppSign`. -/
theorem knoppSign_def (x : ℤ) : knoppSign x = if x < 0 then -1 else 1 := by
  rw [knoppSign]

/-- Evaluation of `knoppSign` at `0`. -/
@[simp, grind =]
theorem knoppSign_zero : knoppSign 0 = 1 := by
  simp [knoppSign]

/-- Evaluation of `knoppSign` at `1`. -/
@[simp, grind =]
theorem knoppSign_one : knoppSign 1 = 1 := by
  simp [knoppSign]

/-- Evaluation of `knoppSign` at `-1`. -/
@[simp, grind =]
theorem knoppSign_neg_one : knoppSign (-1) = -1 := by
  simp [knoppSign]

/-- The square of `knoppSign x` is always `1`. -/
@[simp, grind =]
theorem knoppSign_sq (x : ℤ) : knoppSign x ^ 2 = 1 := by
  unfold knoppSign
  split_ifs <;> norm_num

/-- For nonzero integers, `knoppSign (-x) = -knoppSign x`. -/
theorem knoppSign_neg_of_ne_zero {x : ℤ} (hx : x ≠ 0) : knoppSign (-x) = -knoppSign x := by
  unfold knoppSign
  split_ifs <;> omega

/-- Knopp's `jacobiStar d c` symbol, defined as `jacobiSym d c.natAbs` for odd `c`. -/
def jacobiStar (d c : ℤ) : ℤ :=
  jacobiSym d c.natAbs

/-- Explicit defining formula for `ModularForm.jacobiStar`. -/
theorem jacobiStar_def (d c : ℤ) : jacobiStar d c = jacobiSym d c.natAbs := by
  rw [jacobiStar]

/-- Evaluation of `jacobiStar d 0`. -/
@[simp, grind =]
theorem jacobiStar_zero_right (d : ℤ) : jacobiStar d 0 = 1 := by
  simp [jacobiStar]

/-- Evaluation of `jacobiStar d 1`. -/
@[simp, grind =]
theorem jacobiStar_one_right (d : ℤ) : jacobiStar d 1 = 1 := by
  simp [jacobiStar]

/-- Evaluation of `jacobiStar d (-1)`. -/
theorem jacobiStar_neg_one_right (d : ℤ) : jacobiStar d (-1) = 1 := by
  simp [jacobiStar]

/-- Evaluation of `jacobiStar 1 c`. -/
@[simp, grind =]
theorem jacobiStar_one_left (c : ℤ) : jacobiStar 1 c = 1 := by
  simp [jacobiStar]

/-- Invariance of `jacobiStar d c` under negating `c`. -/
@[simp, grind =]
theorem jacobiStar_neg_right (d c : ℤ) : jacobiStar d (-c) = jacobiStar d c := by
  simp [jacobiStar]

/-- Knopp's `jacobiSub c d` symbol, defined as `jacobiSym c d.natAbs` multiplied by `-1` when
both `c < 0` and `d < 0`. -/
def jacobiSub (c d : ℤ) : ℤ :=
  jacobiSym c d.natAbs * if c < 0 ∧ d < 0 then -1 else 1

/-- Explicit defining formula for `ModularForm.jacobiSub`. -/
theorem jacobiSub_def (c d : ℤ) :
    jacobiSub c d = jacobiSym c d.natAbs * if c < 0 ∧ d < 0 then -1 else 1 := by
  rw [jacobiSub]

/-- Evaluation of `jacobiSub c 0`. -/
@[simp, grind =]
theorem jacobiSub_zero_right (c : ℤ) : jacobiSub c 0 = 1 := by
  simp [jacobiSub]

/-- Evaluation of `jacobiSub c 1`. -/
@[simp, grind =]
theorem jacobiSub_one_right (c : ℤ) : jacobiSub c 1 = 1 := by
  simp [jacobiSub]

/-- Evaluation of `jacobiSub c (-1)`. -/
@[simp, grind =]
theorem jacobiSub_neg_one_right (c : ℤ) : jacobiSub c (-1) = if c < 0 then -1 else 1 := by
  simp [jacobiSub]

/-- Knopp's power formula for `jacobiSub c d` in terms of `knoppSign`:
`jacobiSub c d =`
`jacobiSym c d.natAbs * (-1) ^ (((knoppSign c - 1) / 2 * ((knoppSign d - 1) / 2)).natAbs)`. -/
theorem jacobiSub_eq_knopp_pow (c d : ℤ) :
    jacobiSub c d =
      jacobiSym c d.natAbs *
        (-1 : ℤ) ^ (((knoppSign c - 1) / 2 * ((knoppSign d - 1) / 2)).natAbs) := by
  rw [jacobiSub_def, knoppSign_def, knoppSign_def]
  by_cases hc : c < 0 <;> by_cases hd : d < 0 <;> simp [hc, hd]

/-! ### 2. Knopp's Explicit Eta Multiplier -/

/-- Knopp's explicit $24$-th root of unity multiplier $\nu_\eta(M)$ for
$M \in \mathrm{SL}_2(\mathbb{Z})$, satisfying
$\eta(M \cdot \tau) = \nu_\eta(M)\sqrt{c\tau + d}\,\eta(\tau)$. -/
noncomputable def etaMultiplier (M : SL(2, ℤ)) : ℂ :=
  if Odd (M 1 0) then
    (jacobiStar (M 1 1) (M 1 0) : ℂ) *
      Complex.exp (π * I / 12 *
        (((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) - 3 * M 1 0 : ℤ) : ℂ))
  else
    (jacobiSub (M 1 0) (M 1 1) : ℂ) *
      Complex.exp (π * I / 12 *
        (((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) +
          3 * M 1 1 - 3 - 3 * M 1 0 * M 1 1 : ℤ) : ℂ))

/-- Explicit defining formula for `ModularForm.etaMultiplier`. -/
theorem etaMultiplier_def (M : SL(2, ℤ)) :
    etaMultiplier M =
      if Odd (M 1 0) then
        (jacobiStar (M 1 1) (M 1 0) : ℂ) *
          Complex.exp (π * I / 12 *
            (((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) - 3 * M 1 0 : ℤ) : ℂ))
      else
        (jacobiSub (M 1 0) (M 1 1) : ℂ) *
          Complex.exp (π * I / 12 *
            (((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) +
              3 * M 1 1 - 3 - 3 * M 1 0 * M 1 1 : ℤ) : ℂ)) := by
  rw [etaMultiplier]

private lemma SL_det_entries (M : SL(2, ℤ)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.det_coe
  rwa [Matrix.det_fin_two] at h

private lemma gcd_natAbs_eq_one_of_det {x y : ℤ} (h : IsCoprime x y) :
    x.gcd y.natAbs = 1 := by
  have h1 : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp h
  change x.natAbs.gcd (y.natAbs : ℤ).natAbs = 1
  rwa [Int.natAbs_natCast]

private lemma isCoprime_d_c (M : SL(2, ℤ)) : IsCoprime (M 1 1) (M 1 0) :=
  ⟨M 0 0, -M 0 1, by have := SL_det_entries M; linarith⟩

private lemma isCoprime_c_d (M : SL(2, ℤ)) : IsCoprime (M 1 0) (M 1 1) :=
  (isCoprime_d_c M).symm

private lemma jacobiStar_sq_eq_one (M : SL(2, ℤ)) :
    jacobiStar (M 1 1) (M 1 0) ^ 2 = 1 :=
  jacobiSym.sq_one (gcd_natAbs_eq_one_of_det (isCoprime_d_c M))

private lemma jacobiSub_sq_eq_one (M : SL(2, ℤ)) :
    jacobiSub (M 1 0) (M 1 1) ^ 2 = 1 := by
  rw [jacobiSub_def, mul_pow]
  have hj : jacobiSym (M 1 0) (M 1 1).natAbs ^ 2 = 1 :=
    jacobiSym.sq_one (gcd_natAbs_eq_one_of_det (isCoprime_c_d M))
  have hs : (if M 1 0 < 0 ∧ M 1 1 < 0 then (-1 : ℤ) else 1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  rw [hj, hs, mul_one]

private lemma exp_pi_I_div_12_mul_int_dvd_24 {k : ℤ} (hk : (24 : ℤ) ∣ k) :
    Complex.exp (π * I / 12 * (k : ℂ)) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have harg : (π : ℂ) * I / 12 * ((24 * m : ℤ) : ℂ) = (m : ℤ) * (2 * (π : ℂ) * I) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp_pi_I_div_12_mul_int_eq {k l : ℤ} (hkl : (24 : ℤ) ∣ k - l) :
    Complex.exp (π * I / 12 * (k : ℂ)) = Complex.exp (π * I / 12 * (l : ℂ)) := by
  have hdiff : Complex.exp (π * I / 12 * ((k - l : ℤ) : ℂ)) = 1 :=
    exp_pi_I_div_12_mul_int_dvd_24 hkl
  have hsum : (π : ℂ) * I / 12 * (k : ℂ) =
      π * I / 12 * ((k - l : ℤ) : ℂ) + π * I / 12 * (l : ℂ) := by
    push_cast
    ring
  rw [hsum, Complex.exp_add, hdiff, one_mul]

private lemma exp_pi_I_div_12_mul_int_eq_I_mul {k l : ℤ} (hkl : (k - l) % 24 = 6) :
    Complex.exp (π * I / 12 * (k : ℂ)) = I * Complex.exp (π * I / 12 * (l : ℂ)) := by
  have hdvd : (24 : ℤ) ∣ k - (l + 6) := by omega
  have h1 := exp_pi_I_div_12_mul_int_eq hdvd
  have hadd : (π : ℂ) * I / 12 * ((l + 6 : ℤ) : ℂ) =
      π / 2 * I + π * I / 12 * (l : ℂ) := by
    push_cast
    ring
  rw [h1, hadd, Complex.exp_add, Complex.exp_pi_div_two_mul_I]

private lemma exp_pi_I_div_12_mul_int_eq_neg_I_mul {k l : ℤ} (hkl : (k - l) % 24 = 18) :
    Complex.exp (π * I / 12 * (k : ℂ)) = -I * Complex.exp (π * I / 12 * (l : ℂ)) := by
  have hdvd : (24 : ℤ) ∣ k - (l - 6) := by omega
  have h1 := exp_pi_I_div_12_mul_int_eq hdvd
  have hadd : (π : ℂ) * I / 12 * ((l - 6 : ℤ) : ℂ) =
      -π / 2 * I + π * I / 12 * (l : ℂ) := by
    push_cast
    ring
  rw [h1, hadd, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]

/-- Evaluation of `etaMultiplier` at the identity matrix `1`. -/
@[simp]
theorem etaMultiplier_one : etaMultiplier 1 = 1 := by
  rw [etaMultiplier_def]
  have h10 : (1 : SL(2, ℤ)) 1 0 = 0 := rfl
  have h00 : (1 : SL(2, ℤ)) 0 0 = 1 := rfl
  have h01 : (1 : SL(2, ℤ)) 0 1 = 0 := rfl
  have h11 : (1 : SL(2, ℤ)) 1 1 = 1 := rfl
  simp [h10, h00, h01, h11]

/-- Evaluation of `etaMultiplier` at `ModularGroup.T`. -/
@[simp]
theorem etaMultiplier_T : etaMultiplier ModularGroup.T = Complex.exp (π * I / 12) := by
  rw [etaMultiplier_def]
  have h10 : ModularGroup.T 1 0 = 0 := rfl
  have h00 : ModularGroup.T 0 0 = 1 := rfl
  have h01 : ModularGroup.T 0 1 = 1 := rfl
  have h11 : ModularGroup.T 1 1 = 1 := rfl
  simp [h10, h00, h01, h11]

/-- Evaluation of `etaMultiplier` at `ModularGroup.S`. -/
@[simp]
theorem etaMultiplier_S : etaMultiplier ModularGroup.S = Complex.exp (-π * I / 4) := by
  rw [etaMultiplier_def]
  have h10 : ModularGroup.S 1 0 = 1 := rfl
  have h00 : ModularGroup.S 0 0 = 0 := rfl
  have h01 : ModularGroup.S 0 1 = -1 := rfl
  have h11 : ModularGroup.S 1 1 = 0 := rfl
  simp only [h10, odd_one, ↓reduceIte, h00, h01, h11, jacobiStar_one_right, Int.cast_one,
    one_mul]
  congr 1
  push_cast
  ring

/-- Evaluation of `etaMultiplier` at `-1`. -/
@[simp]
theorem etaMultiplier_neg_one : etaMultiplier (-1) = -I := by
  rw [etaMultiplier_def]
  have h10 : (-1 : SL(2, ℤ)) 1 0 = 0 := rfl
  have h00 : (-1 : SL(2, ℤ)) 0 0 = -1 := rfl
  have h01 : (-1 : SL(2, ℤ)) 0 1 = 0 := rfl
  have h11 : (-1 : SL(2, ℤ)) 1 1 = -1 := rfl
  simp only [h10, Int.not_odd_zero, ↓reduceIte, h00, h01, h11, jacobiSub_neg_one_right,
    lt_self_iff_false, Int.cast_one, one_mul]
  have harg : (π : ℂ) * I / 12 *
      (((-1 + -1) * 0 - 0 * -1 * (0 ^ 2 - 1) + 3 * -1 - 3 - 3 * 0 * -1 : ℤ) : ℂ) =
      -π / 2 * I := by
    push_cast
    ring
  rw [harg, Complex.exp_neg_pi_div_two_mul_I]

/-- Every `etaMultiplier M` has complex norm `1`. -/
@[simp]
theorem norm_etaMultiplier (M : SL(2, ℤ)) : ‖etaMultiplier M‖ = 1 := by
  rw [etaMultiplier_def]
  have hnorm_exp : ∀ k : ℤ, ‖Complex.exp (π * I / 12 * (k : ℂ))‖ = 1 := by
    intro k
    have hre : (π * I / 12 * (k : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  split_ifs
  · have hj : ‖(jacobiStar (M 1 1) (M 1 0) : ℂ)‖ = 1 := by
      have hsq : jacobiStar (M 1 1) (M 1 0) ^ 2 = 1 := jacobiStar_sq_eq_one M
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    rw [norm_mul, hj, hnorm_exp, mul_one]
  · have hj : ‖(jacobiSub (M 1 0) (M 1 1) : ℂ)‖ = 1 := by
      have hsq : jacobiSub (M 1 0) (M 1 1) ^ 2 = 1 := jacobiSub_sq_eq_one M
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    rw [norm_mul, hj, hnorm_exp, mul_one]

/-- Every `etaMultiplier M` is a $24$-th root of unity. -/
@[simp]
theorem etaMultiplier_pow_24 (M : SL(2, ℤ)) : etaMultiplier M ^ 24 = 1 := by
  rw [etaMultiplier_def]
  have hexp24 : ∀ k : ℤ, Complex.exp (π * I / 12 * (k : ℂ)) ^ 24 = 1 := by
    intro k
    rw [← exp_natCast_mul]
    have harg : (24 : ℕ) * (π * I / 12 * (k : ℂ)) = (k : ℤ) * (2 * π * I) := by
      push_cast
      ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs
  · have h24 : (jacobiStar (M 1 1) (M 1 0) : ℂ) ^ 24 = 1 := by
      rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, ← Int.cast_pow, jacobiStar_sq_eq_one M]
      simp
    rw [mul_pow, h24, hexp24, one_mul]
  · have h24 : (jacobiSub (M 1 0) (M 1 1) : ℂ) ^ 24 = 1 := by
      rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, ← Int.cast_pow, jacobiSub_sq_eq_one M]
      simp
    rw [mul_pow, h24, hexp24, one_mul]

private lemma dvd_24_one_sub_sq_mul_sq_sub_one {x y : ℤ} (hcop : IsCoprime x y) :
    (24 : ℤ) ∣ (1 - x ^ 2) * (y ^ 2 - 1) := by
  have h8 : (8 : ℤ) ∣ (1 - x ^ 2) * (y ^ 2 - 1) := by
    by_cases hx : Even x
    · have hy : Odd y := by
        obtain ⟨u, v, huv⟩ := hcop
        rcases Int.even_or_odd y with hy' | hy'
        · obtain ⟨kx, rfl⟩ := hx
          obtain ⟨ky, rfl⟩ := hy'
          have h2 : (2 : ℤ) ∣ 1 := ⟨u * kx + v * ky, by linarith⟩
          omega
        · exact hy'
      obtain ⟨k, rfl⟩ := hy
      have hy8 : (8 : ℤ) ∣ (2 * k + 1) ^ 2 - 1 := by
        have : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
        rw [this]
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (2 * m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      exact dvd_mul_of_dvd_right hy8 _
    · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hx
      have hx8 : (8 : ℤ) ∣ 1 - (2 * k + 1) ^ 2 := by
        have : 1 - (2 * k + 1) ^ 2 = -4 * (k * (k + 1)) := by ring
        rw [this]
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨-(m * (2 * m + 1)), by ring⟩
        · exact ⟨-((2 * m + 1) * (m + 1)), by ring⟩
      exact dvd_mul_of_dvd_left hx8 _
  have h3 : (3 : ℤ) ∣ (1 - x ^ 2) * (y ^ 2 - 1) := by
    by_cases hx3 : (3 : ℤ) ∣ x
    · have hy3 : ¬ (3 : ℤ) ∣ y := by
        intro hy3
        obtain ⟨u, v, huv⟩ := hcop
        obtain ⟨kx, rfl⟩ := hx3
        obtain ⟨ky, rfl⟩ := hy3
        have h31 : (3 : ℤ) ∣ 1 := ⟨u * kx + v * ky, by linarith⟩
        omega
      have hy_mod : y % 3 = 1 ∨ y % 3 = 2 := by omega
      have h3y : (3 : ℤ) ∣ y ^ 2 - 1 := by
        rcases hy_mod with h | h
        · have hy : y = 3 * (y / 3) + 1 := by omega
          exact ⟨(y / 3) * (3 * (y / 3) + 2), by nth_rw 1 [hy]; ring⟩
        · have hy : y = 3 * (y / 3) + 2 := by omega
          exact ⟨(y / 3 + 1) * (3 * (y / 3) + 1), by nth_rw 1 [hy]; ring⟩
      exact dvd_mul_of_dvd_right h3y _
    · have hx_mod : x % 3 = 1 ∨ x % 3 = 2 := by omega
      have h3x : (3 : ℤ) ∣ 1 - x ^ 2 := by
        rcases hx_mod with h | h
        · have hx : x = 3 * (x / 3) + 1 := by omega
          exact ⟨-(x / 3) * (3 * (x / 3) + 2), by nth_rw 1 [hx]; ring⟩
        · have hx : x = 3 * (x / 3) + 2 := by omega
          exact ⟨-(x / 3 + 1) * (3 * (x / 3) + 1), by nth_rw 1 [hx]; ring⟩
      exact dvd_mul_of_dvd_left h3x _
  obtain ⟨a, ha⟩ := h8
  obtain ⟨b, hb⟩ := h3
  exact ⟨3 * a - b, by linarith⟩

/-- Left-multiplication cocycle law for `etaMultiplier` under `ModularGroup.T`. -/
theorem etaMultiplier_T_mul (M : SL(2, ℤ)) :
    etaMultiplier (ModularGroup.T * M) = Complex.exp (π * I / 12) * etaMultiplier M := by
  have h00 : (ModularGroup.T * M) 0 0 = M 0 0 + M 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]
  have h01 : (ModularGroup.T * M) 0 1 = M 0 1 + M 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]
  have h10 : (ModularGroup.T * M) 1 0 = M 1 0 := by
    simp
  have h11 : (ModularGroup.T * M) 1 1 = M 1 1 := by
    simp
  have hdvd : (24 : ℤ) ∣ (1 - M 1 1 ^ 2) * (M 1 0 ^ 2 - 1) :=
    dvd_24_one_sub_sq_mul_sq_sub_one (isCoprime_d_c M)
  rw [etaMultiplier_def, etaMultiplier_def, h10, h11, h00, h01]
  by_cases hc : Odd (M 1 0)
  · simp only [hc, ↓reduceIte]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 1
    have hdiff : ((M 0 0 + M 1 0 + M 1 1) * M 1 0 - (M 0 1 + M 1 1) * M 1 1 * (M 1 0 ^ 2 - 1) -
        3 * M 1 0) - (1 + ((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) -
        3 * M 1 0)) = (1 - M 1 1 ^ 2) * (M 1 0 ^ 2 - 1) := by
      ring
    have hexp := exp_pi_I_div_12_mul_int_eq (hdiff ▸ hdvd)
    convert hexp using 2
    push_cast
    ring
  · simp only [hc, ↓reduceIte]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 1
    have hdiff : ((M 0 0 + M 1 0 + M 1 1) * M 1 0 - (M 0 1 + M 1 1) * M 1 1 * (M 1 0 ^ 2 - 1) +
        3 * M 1 1 - 3 - 3 * M 1 0 * M 1 1) -
        (1 + ((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) +
          3 * M 1 1 - 3 - 3 * M 1 0 * M 1 1)) = (1 - M 1 1 ^ 2) * (M 1 0 ^ 2 - 1) := by
      ring
    have hexp := exp_pi_I_div_12_mul_int_eq (hdiff ▸ hdvd)
    convert hexp using 2
    push_cast
    ring

/-- Behavior of `etaMultiplier` under negation `-M`. -/
theorem etaMultiplier_neg (M : SL(2, ℤ)) :
    etaMultiplier (-M) =
      (if 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0) then I else -I) * etaMultiplier M := by
  have h00 : (-M) 0 0 = -M 0 0 := rfl
  have h01 : (-M) 0 1 = -M 0 1 := rfl
  have h10 : (-M) 1 0 = -M 1 0 := rfl
  have h11 : (-M) 1 1 = -M 1 1 := rfl
  have hodd : Odd (-M 1 0) ↔ Odd (M 1 0) := by
    simp only [Int.odd_iff]
    omega
  rw [etaMultiplier_def, etaMultiplier_def, h00, h01, h10, h11]
  by_cases hc : Odd (M 1 0)
  · have hc_ne : M 1 0 ≠ 0 := by
      intro h0
      rw [h0] at hc
      exact (by decide : ¬Odd (0 : ℤ)) hc
    have hodd' : Odd (-M 1 0) := hodd.mpr hc
    simp only [hc, hodd', ↓reduceIte, jacobiStar_neg_right]
    have hc_nat_odd : Odd (M 1 0).natAbs := Int.natAbs_odd.mpr hc
    have hj_neg :
        jacobiStar (-M 1 1) (M 1 0) =
          ZMod.χ₄ (M 1 0).natAbs * jacobiStar (M 1 1) (M 1 0) := by
      simp only [jacobiStar_def]
      exact jacobiSym.neg (M 1 1) hc_nat_odd
    have hE_diff :
        ((-M 0 0 + -M 1 1) * -M 1 0 - -M 0 1 * -M 1 1 * ((-M 1 0) ^ 2 - 1) - 3 * -M 1 0) -
          ((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) - 3 * M 1 0) =
          6 * M 1 0 := by
      ring
    have hexp_eq :
        Complex.exp (π * I / 12 * (((-M 0 0 + -M 1 1) * -M 1 0 -
          -M 0 1 * -M 1 1 * ((-M 1 0) ^ 2 - 1) - 3 * -M 1 0 : ℤ) : ℂ)) =
          (if M 1 0 % 4 = 1 then I else -I) *
            Complex.exp (π * I / 12 * (((M 0 0 + M 1 1) * M 1 0 -
              M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) - 3 * M 1 0 : ℤ) : ℂ)) := by
      have hc4 : M 1 0 % 4 = 1 ∨ M 1 0 % 4 = 3 := by
        obtain ⟨k, hk⟩ := hc
        omega
      rcases hc4 with h4 | h4
      · rw [ite_eq_left h4]
        refine exp_pi_I_div_12_mul_int_eq_I_mul ?_
        rw [hE_diff]
        omega
      · rw [ite_eq_right (by omega : M 1 0 % 4 ≠ 1)]
        refine exp_pi_I_div_12_mul_int_eq_neg_I_mul ?_
        rw [hE_diff]
        omega
    rw [hj_neg, Int.cast_mul, hexp_eq]
    have hchi_eq :
        ((ZMod.χ₄ (M 1 0).natAbs : ℤ) : ℂ) * (if M 1 0 % 4 = 1 then I else -I) =
          if 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0) then I else -I := by
      have hc4 : M 1 0 % 4 = 1 ∨ M 1 0 % 4 = 3 := by
        obtain ⟨k, hk⟩ := hc
        omega
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have hnot : ¬ (0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0)) := by omega
        rw [ite_eq_right hnot]
        rcases hc4 with h4 | h4
        · have h3 : (M 1 0).natAbs % 4 = 3 := by omega
          rw [ite_eq_left h4, ZMod.χ₄_nat_three_mod_four h3]
          simp
        · have h1 : (M 1 0).natAbs % 4 = 1 := by omega
          rw [ite_eq_right (by omega : M 1 0 % 4 ≠ 1), ZMod.χ₄_nat_one_mod_four h1]
          simp
      · have hcond : 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0) := Or.inl hc_pos
        rw [ite_eq_left hcond]
        rcases hc4 with h4 | h4
        · have h1 : (M 1 0).natAbs % 4 = 1 := by omega
          rw [ite_eq_left h4, ZMod.χ₄_nat_one_mod_four h1]
          simp
        · have h3 : (M 1 0).natAbs % 4 = 3 := by omega
          rw [ite_eq_right (by omega : M 1 0 % 4 ≠ 1), ZMod.χ₄_nat_three_mod_four h3]
          simp
    rw [mul_assoc, mul_left_comm (jacobiStar (M 1 1) (M 1 0) : ℂ), ← mul_assoc, hchi_eq,
      mul_assoc]
  · have hnot_odd : ¬Odd (-M 1 0) := by rwa [hodd]
    simp only [hc, hnot_odd, ↓reduceIte]
    have hc_even : Even (M 1 0) := Int.not_odd_iff_even.mp hc
    have hd_odd : Odd (M 1 1) := by
      have hdet := SL_det_entries M
      obtain ⟨k, hk⟩ := hc_even
      rcases Int.even_or_odd (M 1 1) with ⟨l, hl⟩ | hd
      · have h2 : (2 : ℤ) ∣ 1 := ⟨M 0 0 * l - M 0 1 * k, by
          linear_combination -hdet + M 0 0 * hl - M 0 1 * hk⟩
        omega
      · exact hd
    have hd_ne : M 1 1 ≠ 0 := by
      intro hd0
      rw [hd0] at hd_odd
      exact (by decide : ¬Odd (0 : ℤ)) hd_odd
    have hd_nat_odd : Odd (M 1 1).natAbs := Int.natAbs_odd.mpr hd_odd
    have hj_neg :
        jacobiSub (-M 1 0) (-M 1 1) =
          ZMod.χ₄ (M 1 1).natAbs *
            (if M 1 0 = 0 then 1 else if M 1 0 < 0 ↔ M 1 1 < 0 then -1 else 1) *
            jacobiSub (M 1 0) (M 1 1) := by
      simp only [jacobiSub_def, Int.natAbs_neg, jacobiSym.neg (M 1 0) hd_nat_odd]
      by_cases hc0 : M 1 0 = 0
      · simp only [hc0, neg_zero, lt_self_iff_false, false_and, ↓reduceIte, mul_one]
      · by_cases hc_neg : M 1 0 < 0 <;> by_cases hd_neg : M 1 1 < 0
        · have hc_npos : ¬0 < M 1 0 := by omega
          have hd_npos : ¬0 < M 1 1 := by omega
          simp [hc0, hc_neg, hd_neg, hc_npos, hd_npos]
        · have hc_npos : ¬0 < M 1 0 := by omega
          have hd_pos : 0 < M 1 1 := by omega
          simp [hc0, hc_neg, hd_neg, hc_npos, hd_pos]
        · have hc_pos : 0 < M 1 0 := by omega
          have hd_npos : ¬0 < M 1 1 := by omega
          simp [hc0, hc_neg, hd_neg, hc_pos, hd_npos]
        · have hc_pos : 0 < M 1 0 := by omega
          have hd_pos : 0 < M 1 1 := by omega
          simp [hc0, hc_neg, hd_neg, hc_pos, hd_pos]
    have hE_diff :
        ((-M 0 0 + -M 1 1) * -M 1 0 - -M 0 1 * -M 1 1 * ((-M 1 0) ^ 2 - 1) +
          3 * -M 1 1 - 3 - 3 * -M 1 0 * -M 1 1) -
          ((M 0 0 + M 1 1) * M 1 0 - M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) +
            3 * M 1 1 - 3 - 3 * M 1 0 * M 1 1) =
          -6 * M 1 1 := by
      ring
    have hexp_eq :
        Complex.exp (π * I / 12 * (((-M 0 0 + -M 1 1) * -M 1 0 -
          -M 0 1 * -M 1 1 * ((-M 1 0) ^ 2 - 1) + 3 * -M 1 1 - 3 -
          3 * -M 1 0 * -M 1 1 : ℤ) : ℂ)) =
          (if (-M 1 1) % 4 = 1 then I else -I) *
            Complex.exp (π * I / 12 * (((M 0 0 + M 1 1) * M 1 0 -
              M 0 1 * M 1 1 * (M 1 0 ^ 2 - 1) + 3 * M 1 1 - 3 -
              3 * M 1 0 * M 1 1 : ℤ) : ℂ)) := by
      have hmod_cases : (-M 1 1) % 4 = 1 ∨ (-M 1 1) % 4 = 3 := by
        obtain ⟨l, hl⟩ := hd_odd
        omega
      rcases hmod_cases with h4 | h4
      · rw [ite_eq_left h4]
        refine exp_pi_I_div_12_mul_int_eq_I_mul ?_
        rw [hE_diff]
        omega
      · rw [ite_eq_right (by omega : (-M 1 1) % 4 ≠ 1)]
        refine exp_pi_I_div_12_mul_int_eq_neg_I_mul ?_
        rw [hE_diff]
        omega
    rw [hj_neg, Int.cast_mul, Int.cast_mul, hexp_eq]
    have hchi_eq :
        ((ZMod.χ₄ (M 1 1).natAbs : ℤ) : ℂ) *
            ((if M 1 0 = 0 then (1 : ℤ) else if M 1 0 < 0 ↔ M 1 1 < 0 then -1 else 1 : ℤ) : ℂ) *
            (if (-M 1 1) % 4 = 1 then I else -I) =
          if 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0) then I else -I := by
      have hdet := SL_det_entries M
      by_cases hc0 : M 1 0 = 0
      · have hd_cases : M 1 1 = 1 ∨ M 1 1 = -1 := by
          rw [hc0, mul_zero, sub_zero] at hdet
          exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet |>.elim (fun h ↦ Or.inl h.2)
            (fun h ↦ Or.inr h.2)
        rcases hd_cases with hd1 | hd1 <;> simp [hc0, hd1]
      · have hd4 : M 1 1 % 4 = 1 ∨ M 1 1 % 4 = 3 := by
          obtain ⟨l, hl⟩ := hd_odd
          omega
        rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos <;>
          rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos <;>
          rcases hd4 with h4 | h4
        · have h1 : (M 1 1).natAbs % 4 = 3 := by omega
          rw [ZMod.χ₄_nat_three_mod_four h1, ite_eq_right hc0,
            ite_eq_left (by omega : M 1 0 < 0 ↔ M 1 1 < 0),
            ite_eq_right (by omega : (-M 1 1) % 4 ≠ 1),
            ite_eq_right (by omega : ¬ (0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0)))]
          push_cast; ring
        · have h1 : (M 1 1).natAbs % 4 = 1 := by omega
          rw [ZMod.χ₄_nat_one_mod_four h1, ite_eq_right hc0,
            ite_eq_left (by omega : M 1 0 < 0 ↔ M 1 1 < 0),
            ite_eq_left (by omega : (-M 1 1) % 4 = 1),
            ite_eq_right (by omega : ¬ (0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0)))]
          push_cast; ring
        · have h1 : (M 1 1).natAbs % 4 = 1 := by omega
          rw [ZMod.χ₄_nat_one_mod_four h1, ite_eq_right hc0,
            ite_eq_right (by omega : ¬ (M 1 0 < 0 ↔ M 1 1 < 0)),
            ite_eq_right (by omega : (-M 1 1) % 4 ≠ 1),
            ite_eq_right (by omega : ¬ (0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0)))]
          push_cast; ring
        · have h1 : (M 1 1).natAbs % 4 = 3 := by omega
          rw [ZMod.χ₄_nat_three_mod_four h1, ite_eq_right hc0,
            ite_eq_right (by omega : ¬ (M 1 0 < 0 ↔ M 1 1 < 0)),
            ite_eq_left (by omega : (-M 1 1) % 4 = 1),
            ite_eq_right (by omega : ¬ (0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0)))]
          push_cast; ring
        · have h1 : (M 1 1).natAbs % 4 = 3 := by omega
          rw [ZMod.χ₄_nat_three_mod_four h1, ite_eq_right hc0,
            ite_eq_right (by omega : ¬ (M 1 0 < 0 ↔ M 1 1 < 0)),
            ite_eq_right (by omega : (-M 1 1) % 4 ≠ 1),
            ite_eq_left (by omega : 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0))]
          push_cast; ring
        · have h1 : (M 1 1).natAbs % 4 = 1 := by omega
          rw [ZMod.χ₄_nat_one_mod_four h1, ite_eq_right hc0,
            ite_eq_right (by omega : ¬ (M 1 0 < 0 ↔ M 1 1 < 0)),
            ite_eq_left (by omega : (-M 1 1) % 4 = 1),
            ite_eq_left (by omega : 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0))]
          push_cast; ring
        · have h1 : (M 1 1).natAbs % 4 = 1 := by omega
          rw [ZMod.χ₄_nat_one_mod_four h1, ite_eq_right hc0,
            ite_eq_left (by omega : M 1 0 < 0 ↔ M 1 1 < 0),
            ite_eq_right (by omega : (-M 1 1) % 4 ≠ 1),
            ite_eq_left (by omega : 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0))]
          push_cast; ring
        · have h1 : (M 1 1).natAbs % 4 = 3 := by omega
          rw [ZMod.χ₄_nat_three_mod_four h1, ite_eq_right hc0,
            ite_eq_left (by omega : M 1 0 < 0 ↔ M 1 1 < 0),
            ite_eq_left (by omega : (-M 1 1) % 4 = 1),
            ite_eq_left (by omega : 0 < M 1 0 ∨ (M 1 0 = 0 ∧ M 1 1 < 0))]
          push_cast; ring
    rw [mul_assoc, mul_left_comm (jacobiSub (M 1 0) (M 1 1) : ℂ), ← mul_assoc, hchi_eq,
      mul_assoc]

end ModularForm

end
