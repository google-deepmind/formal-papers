module

public import PaperLib.NumberTheory.Pell.GeneralizedPell.OrbitFiniteness

import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pell Orbit Reduction for the $m = 3$ Goormaghtigh Equation

This module develops the generalized Pell equation orbit reduction and congruence descent for the
odd-exponent quadratic family
\[
  (y - 1) X^2 + (3 y + 1) = 4 y^{2m + 1}
\]
arising from the $m = 3$ Goormaghtigh equation $1 + x + x^2 = (y^{2m+1} - 1)/(y - 1)$ with
$X = 2 x + 1$.

Writing $D = y(y - 1)$ and $N = -(y - 1)(3 y + 1)$, the equation becomes
$((y - 1) X)^2 - D (2 y^m)^2 = N$. Using the Stolt–Nagell–Robertson minimal-$Y$ representative
`PaperLib.NumberTheory.Pell.GenSolution.IsMinimalPosY` relative to the unit Pell solution
`PaperLib.Nat.goormaghtighPellUnit y = (2 y - 1, 2)`, every solution with $y \ge 3$ and odd $X$
lies in the orbit of the fundamental solution `PaperLib.Nat.goormaghtighPellBase y = (y - 1, 2)`
(up to sign). Modulo $y$ and modulo $8$ (when $y$ is even), this orbit structure forces a unique
sign choice $X' \in \{X, -X\}$ satisfying the strong divisibility congruence
$2 y^3 \mid X' - (2 y + 1)$ for $m \ge 3$.

## Main declarations

- `PaperLib.Nat.goormaghtighPellUnit`, `PaperLib.Nat.goormaghtighPellUnit_def`,
  `PaperLib.Nat.goormaghtighPellUnit_x`, `PaperLib.Nat.goormaghtighPellUnit_y`: canonical unit
  Pell solution $(2y - 1, 2)$ for $D = y(y - 1)$.
- `PaperLib.Nat.goormaghtighPellBase`, `PaperLib.Nat.goormaghtighPellBase_def`,
  `PaperLib.Nat.goormaghtighPellBase_x`, `PaperLib.Nat.goormaghtighPellBase_y`: fundamental base
  solution $(y - 1, 2)$ of norm $-(y - 1)(3 y + 1)$.
- `PaperLib.Nat.exists_goormaghtighPell_orbit`: orbit parametrization of all positive-$W$,
  odd-$X$ solutions for $y \ge 3$.
- `PaperLib.Nat.exists_sign_two_mul_pow_dvd_sub`: extraction of $X' \in \{X, -X\}$ with
  $2 y^3 \mid X' - (2y + 1)$ for $y \ge 3$ and $m \ge 3$.

## References

* Satvik Beri, Joshua Zelinsky, *On near superperfect numbers, the Goormaghtigh conjecture, and
  Mertens' theorem*, arXiv:2505.08160 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

open PaperLib.NumberTheory.Pell (GenSolution)

/-! ### 1. Canonical Pell Unit and Base Solution -/

/-- The unit Pell solution `(2 * y - 1, 2)` for `D = y * (y - 1)` governing the `m = 3`
Goormaghtigh quadratic family `(y - 1) * X ^ 2 + (3 * y + 1) = 4 * y ^ (2 * m + 1)`. -/
@[expose] def goormaghtighPellUnit (y : ℤ) : Pell.Solution₁ (y * (y - 1)) :=
  Pell.Solution₁.mk (2 * y - 1) 2 (by ring)

/-- Definitional equality for `PaperLib.Nat.goormaghtighPellUnit`. -/
theorem goormaghtighPellUnit_def (y : ℤ) :
    goormaghtighPellUnit y = Pell.Solution₁.mk (2 * y - 1) 2 (by ring) := rfl

/-- The `x`-coordinate of `PaperLib.Nat.goormaghtighPellUnit y` is `2 * y - 1`. -/
@[simp, grind =]
theorem goormaghtighPellUnit_x (y : ℤ) : (goormaghtighPellUnit y).x = 2 * y - 1 := rfl

/-- The `y`-coordinate of `PaperLib.Nat.goormaghtighPellUnit y` is `2`. -/
@[simp, grind =]
theorem goormaghtighPellUnit_y (y : ℤ) : (goormaghtighPellUnit y).y = 2 := rfl

/-- The fundamental generalized Pell solution `(y - 1, 2)` of norm `-(y - 1) * (3 * y + 1)` over
`ℤ√(y * (y - 1))`. -/
@[expose] def goormaghtighPellBase (y : ℤ) :
    GenSolution (y * (y - 1)) (-(y - 1) * (3 * y + 1)) :=
  GenSolution.mk (y - 1) 2 (by ring)

/-- Definitional equality for `PaperLib.Nat.goormaghtighPellBase`. -/
theorem goormaghtighPellBase_def (y : ℤ) :
    goormaghtighPellBase y = GenSolution.mk (y - 1) 2 (by ring) := rfl

/-- The `x`-coordinate of `PaperLib.Nat.goormaghtighPellBase y` is `y - 1`. -/
@[simp, grind =]
theorem goormaghtighPellBase_x (y : ℤ) : (goormaghtighPellBase y).x = y - 1 := rfl

/-- The `y`-coordinate of `PaperLib.Nat.goormaghtighPellBase y` is `2`. -/
@[simp, grind =]
theorem goormaghtighPellBase_y (y : ℤ) : (goormaghtighPellBase y).y = 2 := rfl

/-! ### 2. Orbit Invariance and Minimal-Box Reduction -/

private def ValidOrbitCoords (y : ℤ)
    (s : GenSolution (y * (y - 1)) (-(y - 1) * (3 * y + 1))) : Prop :=
  ∃ a b : ℤ, Odd a ∧ s.x = (y - 1) * a ∧ s.y = 2 * b

private lemma validOrbitCoords_base (y : ℤ) : ValidOrbitCoords y (goormaghtighPellBase y) :=
  ⟨1, 1, odd_one, by simp, by simp⟩

private lemma odd_two_mul_sub_one (y : ℤ) : Odd (2 * y - 1) :=
  ⟨y - 1, by ring⟩

private lemma validOrbitCoords_smul (y : ℤ)
    {s : GenSolution (y * (y - 1)) (-(y - 1) * (3 * y + 1))}
    (hs : ValidOrbitCoords y s) :
    ValidOrbitCoords y (goormaghtighPellUnit y • s) := by
  rcases hs with ⟨a, b, ha, hx, hy⟩
  refine ⟨(2 * y - 1) * a + 4 * y * b, (2 * y - 1) * b + (y - 1) * a, ?_, ?_, ?_⟩
  · have hodd : Odd ((2 * y - 1) * a) := (odd_two_mul_sub_one y).mul ha
    have hev : Even (4 * y * b) := ⟨2 * y * b, by ring⟩
    exact hodd.add_even hev
  · rw [GenSolution.x_smul, goormaghtighPellUnit_x, goormaghtighPellUnit_y, hx, hy]
    ring
  · rw [GenSolution.y_smul, goormaghtighPellUnit_x, goormaghtighPellUnit_y, hx, hy]
    ring

private lemma validOrbitCoords_inv_smul (y : ℤ)
    {s : GenSolution (y * (y - 1)) (-(y - 1) * (3 * y + 1))}
    (hs : ValidOrbitCoords y s) :
    ValidOrbitCoords y ((goormaghtighPellUnit y)⁻¹ • s) := by
  rcases hs with ⟨a, b, ha, hx, hy⟩
  refine ⟨(2 * y - 1) * a - 4 * y * b, (2 * y - 1) * b - (y - 1) * a, ?_, ?_, ?_⟩
  · have hodd : Odd ((2 * y - 1) * a) := (odd_two_mul_sub_one y).mul ha
    have hev : Even (4 * y * b) := ⟨2 * y * b, by ring⟩
    exact hodd.sub_even hev
  · rw [GenSolution.x_smul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv,
      goormaghtighPellUnit_x, goormaghtighPellUnit_y, hx, hy]
    ring
  · rw [GenSolution.y_smul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv,
      goormaghtighPellUnit_x, goormaghtighPellUnit_y, hx, hy]
    ring

private lemma validOrbitCoords_zpow_smul (y : ℤ)
    {s : GenSolution (y * (y - 1)) (-(y - 1) * (3 * y + 1))}
    (hs : ValidOrbitCoords y s) (k : ℤ) :
    ValidOrbitCoords y (goormaghtighPellUnit y ^ k • s) := by
  induction k using Int.induction_on with
  | zero => simpa using hs
  | succ i ih =>
    rw [show (i : ℤ) + 1 = 1 + (i : ℤ) by omega, zpow_add, zpow_one, mul_smul]
    exact validOrbitCoords_smul y ih
  | pred i ih =>
    rw [show -(i : ℤ) - 1 = (-1 : ℤ) + -(i : ℤ) by omega, zpow_add, zpow_neg_one, mul_smul]
    exact validOrbitCoords_inv_smul y ih

private lemma coe_inv_solution₁_eq_star {D : ℤ} (a : Pell.Solution₁ D) :
    ((a⁻¹ : Pell.Solution₁ D) : ℤ√D) = star (a : ℤ√D) := by
  ext
  · exact Pell.Solution₁.x_inv a
  · exact Pell.Solution₁.y_inv a

private lemma conj_zpow_smul {D N : ℤ} (a : Pell.Solution₁ D) (s : GenSolution D N)
    (n : ℤ) : (a ^ n • s).conj = a ^ (-n) • s.conj := by
  apply GenSolution.ext
  rw [GenSolution.coe_conj, GenSolution.coe_smul, star_mul, mul_comm,
    ← coe_inv_solution₁_eq_star (a ^ n), ← zpow_neg, ← GenSolution.coe_conj,
    ← GenSolution.coe_smul]

/-- Every solution `(X, W)` with `3 ≤ y`, `Odd X`, `1 ≤ W`, and
`(y - 1) * X ^ 2 + (3 * y + 1) = 4 * y * W ^ 2` lies in the
`PaperLib.Nat.goormaghtighPellUnit y`-orbit of `PaperLib.Nat.goormaghtighPellBase y` up to the
sign of `X`. -/
theorem exists_goormaghtighPell_orbit {y X W : ℤ} (hy : 3 ≤ y) (hX : Odd X) (hW : 1 ≤ W)
    (heq : (y - 1) * X ^ 2 + (3 * y + 1) = 4 * y * W ^ 2) :
    ∃ k : ℤ, ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
      (goormaghtighPellUnit y ^ k • goormaghtighPellBase y).x = (y - 1) * (η * X) ∧
      (goormaghtighPellUnit y ^ k • goormaghtighPellBase y).y = 2 * W := by
  let ε := goormaghtighPellUnit y
  let s₀ : GenSolution (y * (y - 1)) (-(y - 1) * (3 * y + 1)) :=
    GenSolution.mk ((y - 1) * X) (2 * W) (by linear_combination (y - 1) * heq)
  have hN : -(y - 1) * (3 * y + 1) < 0 := by nlinarith
  have hεx : 0 < ε.x := by simp only [ε, goormaghtighPellUnit_x]; omega
  have hεy : 0 ≤ ε.y := by simp only [ε, goormaghtighPellUnit_y]; omega
  have hs₀y : 0 < s₀.y := by simp only [s₀, GenSolution.y_mk]; omega
  obtain ⟨r, hr⟩ := GenSolution.exists_isMinimalPosY_of_pos_y hN hεx hεy hs₀y
  have hs₀_valid : ValidOrbitCoords y s₀ := ⟨X, W, hX, rfl, rfl⟩
  obtain ⟨a, b, ha_odd, htx, hty⟩ := validOrbitCoords_zpow_smul y hs₀_valid r
  have h1b : 1 ≤ b := by
    have hsy := hr.1
    rw [hty] at hsy
    omega
  have habs_le : |a| ≤ 2 * b := by
    have hmin := hr.2
    rw [htx, hty, abs_mul, abs_of_pos (by omega : 0 < y - 1)] at hmin
    have hxε : ε.x - 1 = 2 * (y - 1) := by simp only [ε, goormaghtighPellUnit_x]; ring
    have hyε : ε.y = 2 := by simp only [ε, goormaghtighPellUnit_y]
    rw [hxε, hyε] at hmin
    have hmul : 2 * (y - 1) * |a| ≤ 2 * (y - 1) * (2 * b) := by linarith
    exact le_of_mul_le_mul_left hmul (by omega)
  have ha_abs_one : |a| = 1 := by
    by_contra hne
    have ha_odd_abs : Odd |a| := by
      rcases abs_choice a with h | h
      · rw [h]; exact ha_odd
      · rw [h]; exact ha_odd.neg
    obtain ⟨t, ht⟩ := ha_odd_abs
    have ha3 : 3 ≤ |a| := by
      have ha_nonneg : 0 ≤ |a| := abs_nonneg a
      omega
    have hle1 : |a| + 1 ≤ 2 * b := by omega
    have hsq : (|a| + 1) ^ 2 ≤ (2 * b) ^ 2 := by nlinarith [abs_nonneg a]
    have ha2_eq : |a| ^ 2 = a ^ 2 := sq_abs a
    have hprop := (ε ^ r • s₀).prop
    rw [htx, hty] at hprop
    have hred : y * (4 * b ^ 2 - a ^ 2 - 3) = 1 - a ^ 2 := by
      have hfac : (y - 1) * (y * (4 * b ^ 2 - a ^ 2 - 3)) = (y - 1) * (1 - a ^ 2) := by
        linear_combination -hprop
      exact mul_left_cancel₀ (by omega : y - 1 ≠ 0) hfac
    have hlhs : 0 < y * (4 * b ^ 2 - a ^ 2 - 3) := by nlinarith
    have hrhs : 1 - a ^ 2 < 0 := by nlinarith
    omega
  have hb1 : b = 1 := by
    have hprop := (ε ^ r • s₀).prop
    rw [htx, hty] at hprop
    have ha2 : a ^ 2 = 1 := by
      rw [← sq_abs, ha_abs_one]
      norm_num
    have hred : y * (4 * b ^ 2 - a ^ 2 - 3) = 1 - a ^ 2 := by
      have hfac : (y - 1) * (y * (4 * b ^ 2 - a ^ 2 - 3)) = (y - 1) * (1 - a ^ 2) := by
        linear_combination -hprop
      exact mul_left_cancel₀ (by omega : y - 1 ≠ 0) hfac
    rw [ha2, sub_self] at hred
    have hb2 : 4 * b ^ 2 - 4 = 0 := by nlinarith
    nlinarith
  rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp ha_abs_one with ha1 | ha_neg1
  · have ht_eq : ε ^ r • s₀ = goormaghtighPellBase y :=
      GenSolution.ext_coords (by rw [htx, ha1, mul_one, goormaghtighPellBase_x])
        (by rw [hty, hb1, mul_one, goormaghtighPellBase_y])
    refine ⟨-r, 1, Or.inl rfl, ?_, ?_⟩
    · have hs_eq : ε ^ (-r) • goormaghtighPellBase y = s₀ := by
        rw [← ht_eq, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
      rw [hs_eq]
      simp [s₀]
    · have hs_eq : ε ^ (-r) • goormaghtighPellBase y = s₀ := by
        rw [← ht_eq, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
      rw [hs_eq]
      simp [s₀]
  · have ht_eq : (-(ε ^ r • s₀)).conj = goormaghtighPellBase y :=
      GenSolution.ext_coords
        (by rw [GenSolution.x_conj, GenSolution.x_neg, htx, ha_neg1,
          goormaghtighPellBase_x]; ring)
        (by rw [GenSolution.y_conj, GenSolution.y_neg, hty, hb1,
          goormaghtighPellBase_y]; ring)
    have hstep : ε ^ r • goormaghtighPellBase y = -s₀.conj := by
      rw [← ht_eq, GenSolution.neg_conj, conj_zpow_smul, GenSolution.smul_neg,
        ← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
    refine ⟨r, -1, Or.inr rfl, ?_, ?_⟩
    · rw [hstep]
      simp [s₀, mul_comm]
    · rw [hstep]
      simp [s₀]

/-- Active non-vacuity witness for `PaperLib.Nat.exists_goormaghtighPell_orbit`: at `y = 3`,
`(X, W) = (7, 3)` solves `(3 - 1) * 7 ^ 2 + (3 * 3 + 1) = 4 * 3 * 3 ^ 2` (`108 = 108`),
realized at `k = -1`, `η = -1`. -/
private theorem exists_goormaghtighPell_orbit_witness :
    ∃ y X W : ℤ, 3 ≤ y ∧ Odd X ∧ 1 ≤ W ∧
      (y - 1) * X ^ 2 + (3 * y + 1) = 4 * y * W ^ 2 ∧
      (goormaghtighPellUnit y ^ (-1 : ℤ) • goormaghtighPellBase y).x = (y - 1) * (-X) ∧
      (goormaghtighPellUnit y ^ (-1 : ℤ) • goormaghtighPellBase y).y = 2 * W := by
  refine ⟨3, 7, 3, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [zpow_neg_one, GenSolution.x_smul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]
    simp [goormaghtighPellUnit_x, goormaghtighPellUnit_y, goormaghtighPellBase_x,
      goormaghtighPellBase_y]
  · rw [zpow_neg_one, GenSolution.y_smul, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]
    simp [goormaghtighPellUnit_x, goormaghtighPellUnit_y, goormaghtighPellBase_x,
      goormaghtighPellBase_y]

/-! ### 3. Congruence Descent Along the Orbit -/

private noncomputable def orbSeqX (y k : ℤ) : ℤ :=
  (goormaghtighPellUnit y ^ k • goormaghtighPellBase y).x / (y - 1)

private lemma orbSeqX_mul (y : ℤ) (k : ℤ) :
    (y - 1) * orbSeqX y k = (goormaghtighPellUnit y ^ k • goormaghtighPellBase y).x := by
  obtain ⟨a, _, -, ha, -⟩ := validOrbitCoords_zpow_smul y (validOrbitCoords_base y) k
  exact Int.mul_ediv_cancel' ⟨a, ha⟩

private lemma orbSeqX_zero (y : ℤ) (hy : 3 ≤ y) : orbSeqX y 0 = 1 := by
  apply mul_left_cancel₀ (by omega : y - 1 ≠ 0)
  rw [orbSeqX_mul y 0, zpow_zero, one_smul, goormaghtighPellBase_x, mul_one]

private lemma orbSeqX_one (y : ℤ) (hy : 3 ≤ y) : orbSeqX y 1 = 6 * y - 1 := by
  apply mul_left_cancel₀ (by omega : y - 1 ≠ 0)
  rw [orbSeqX_mul y 1, zpow_one, GenSolution.x_smul, goormaghtighPellUnit_x,
    goormaghtighPellUnit_y, goormaghtighPellBase_x, goormaghtighPellBase_y]
  ring

private lemma orbSeqX_add_two (y : ℤ) (hy : 3 ≤ y) (k : ℤ) :
    orbSeqX y (k + 2) = (4 * y - 2) * orbSeqX y (k + 1) - orbSeqX y k := by
  apply mul_left_cancel₀ (by omega : y - 1 ≠ 0)
  have hrec := GenSolution.x_add_two_smul (goormaghtighPellUnit y) (goormaghtighPellBase y) k
  rw [goormaghtighPellUnit_x] at hrec
  calc (y - 1) * orbSeqX y (k + 2)
      = (goormaghtighPellUnit y ^ (k + 2) • goormaghtighPellBase y).x := orbSeqX_mul y (k + 2)
    _ = 2 * (2 * y - 1) * (goormaghtighPellUnit y ^ (k + 1) • goormaghtighPellBase y).x -
          (goormaghtighPellUnit y ^ k • goormaghtighPellBase y).x := hrec
    _ = 2 * (2 * y - 1) * ((y - 1) * orbSeqX y (k + 1)) - (y - 1) * orbSeqX y k := by
        rw [orbSeqX_mul y (k + 1), orbSeqX_mul y k]
    _ = (y - 1) * ((4 * y - 2) * orbSeqX y (k + 1) - orbSeqX y k) := by ring

private def sgnInt (k : ℤ) : ℤ := if Even k then 1 else -1

private lemma sgnInt_add_one (k : ℤ) : sgnInt (k + 1) = -sgnInt k := by
  simp only [sgnInt]
  have hev : Even (k + 1) ↔ ¬ Even k := Int.even_add_one
  by_cases hk : Even k
  · simp [hk, hev]
  · simp [hk, hev]

private lemma sgnInt_add_two (k : ℤ) : sgnInt (k + 2) = sgnInt k := by
  rw [show k + 2 = (k + 1) + 1 by omega, sgnInt_add_one, sgnInt_add_one, neg_neg]

private lemma sgnInt_sq (k : ℤ) : sgnInt k ^ 2 = 1 := by
  simp only [sgnInt]
  split_ifs <;> norm_num

private lemma sgnInt_cases (k : ℤ) : sgnInt k = 1 ∨ sgnInt k = -1 := by
  simp only [sgnInt]
  split_ifs <;> simp

private lemma orbSeqX_modEq_y_of_nat (y : ℤ) (hy : 3 ≤ y) :
    ∀ n : ℕ, orbSeqX y n ≡ sgnInt n [ZMOD y] ∧ orbSeqX y (n + 1) ≡ sgnInt (n + 1) [ZMOD y]
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, orbSeqX_zero y hy]
      rfl
    · rw [Nat.cast_zero, zero_add, orbSeqX_one y hy]
      have h1 : 6 * y - 1 ≡ -1 [ZMOD y] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-6, by ring⟩
      simpa [sgnInt_add_one, sgnInt] using h1
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := orbSeqX_modEq_y_of_nat y hy n
    refine ⟨by push_cast; exact ih1, ?_⟩
    have hstep : orbSeqX y ((n + 1 : ℕ) + 1) =
        (4 * y - 2) * orbSeqX y ((n : ℤ) + 1) - orbSeqX y (n : ℤ) := by
      have h := orbSeqX_add_two y hy (n : ℤ)
      rw [show (n : ℤ) + 2 = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at h
      exact h
    have hmod_4y : (4 * y - 2 : ℤ) ≡ -2 [ZMOD y] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-4, by ring⟩
    have hrhs := (hmod_4y.mul ih1).sub ih0
    have hval : (-2) * sgnInt ((n : ℤ) + 1) - sgnInt (n : ℤ) =
        sgnInt (((n + 1 : ℕ) : ℤ) + 1) := by
      rw [sgnInt_add_one, show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; ring,
        sgnInt_add_two]
      ring
    push_cast at hstep hrhs hval ⊢
    rw [hstep, ← hval]
    exact hrhs

private lemma orbSeqX_modEq_y_neg_of_nat (y : ℤ) (hy : 3 ≤ y) :
    ∀ n : ℕ, orbSeqX y (-(n : ℤ)) ≡ sgnInt (-(n : ℤ)) [ZMOD y] ∧
      orbSeqX y (1 - (n : ℤ)) ≡ sgnInt (1 - (n : ℤ)) [ZMOD y]
  | 0 => by simpa using orbSeqX_modEq_y_of_nat y hy 0
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := orbSeqX_modEq_y_neg_of_nat y hy n
    refine ⟨?_, by push_cast; simpa [sub_eq_add_neg, add_assoc] using ih0⟩
    have hstep : orbSeqX y (-((n + 1 : ℕ) : ℤ)) =
        (4 * y - 2) * orbSeqX y (-(n : ℤ)) - orbSeqX y (1 - (n : ℤ)) := by
      have h := orbSeqX_add_two y hy (-((n + 1 : ℕ) : ℤ))
      have h1 : (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) := by push_cast; ring
      have h2 : (-((n + 1 : ℕ) : ℤ)) + 2 = 1 - (n : ℤ) := by push_cast; ring
      rw [h1, h2] at h
      linarith
    have hmod_4y : (4 * y - 2 : ℤ) ≡ -2 [ZMOD y] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-4, by ring⟩
    have hrhs := (hmod_4y.mul ih0).sub ih1
    have hval : (-2) * sgnInt (-(n : ℤ)) - sgnInt (1 - (n : ℤ)) =
        sgnInt (-((n + 1 : ℕ) : ℤ)) := by
      have h1 : (-(n : ℤ)) = (-((n + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
      have h2 : (1 - (n : ℤ)) = (-((n + 1 : ℕ) : ℤ)) + 2 := by push_cast; ring
      rw [h1, h2, sgnInt_add_one, sgnInt_add_two]
      ring
    rw [hstep, ← hval]
    exact hrhs

private lemma orbSeqX_modEq_y (y : ℤ) (hy : 3 ≤ y) (k : ℤ) :
    orbSeqX y k ≡ sgnInt k [ZMOD y] := by
  cases k with
  | ofNat n => exact (orbSeqX_modEq_y_of_nat y hy n).1
  | negSucc n =>
    rw [Int.negSucc_eq]
    exact (orbSeqX_modEq_y_neg_of_nat y hy (n + 1)).1

private lemma orbSeqX_modEq_four_of_nat {y : ℤ} (hy : 3 ≤ y) (hy_even : Even y) :
    ∀ n : ℕ, orbSeqX y n ≡ sgnInt n [ZMOD 4] ∧ orbSeqX y (n + 1) ≡ sgnInt (n + 1) [ZMOD 4]
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, orbSeqX_zero y hy]
      rfl
    · rw [Nat.cast_zero, zero_add, orbSeqX_one y hy]
      obtain ⟨r, rfl⟩ := hy_even
      have h1 : 6 * (r + r) - 1 ≡ -1 [ZMOD 4] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(3 * r), by ring⟩
      simpa [sgnInt_add_one, sgnInt] using h1
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := orbSeqX_modEq_four_of_nat hy hy_even n
    refine ⟨by push_cast; exact ih1, ?_⟩
    have hstep : orbSeqX y ((n + 1 : ℕ) + 1) =
        (4 * y - 2) * orbSeqX y ((n : ℤ) + 1) - orbSeqX y (n : ℤ) := by
      have h := orbSeqX_add_two y hy (n : ℤ)
      rw [show (n : ℤ) + 2 = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at h
      exact h
    have hmod_4y : (4 * y - 2 : ℤ) ≡ -2 [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-y, by ring⟩
    have hrhs := (hmod_4y.mul ih1).sub ih0
    have hval : (-2) * sgnInt ((n : ℤ) + 1) - sgnInt (n : ℤ) =
        sgnInt (((n + 1 : ℕ) : ℤ) + 1) := by
      rw [sgnInt_add_one, show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; ring,
        sgnInt_add_two]
      ring
    push_cast at hstep hrhs hval ⊢
    rw [hstep, ← hval]
    exact hrhs

private lemma orbSeqX_modEq_four_neg_of_nat {y : ℤ} (hy : 3 ≤ y) (hy_even : Even y) :
    ∀ n : ℕ, orbSeqX y (-(n : ℤ)) ≡ sgnInt (-(n : ℤ)) [ZMOD 4] ∧
      orbSeqX y (1 - (n : ℤ)) ≡ sgnInt (1 - (n : ℤ)) [ZMOD 4]
  | 0 => by simpa using orbSeqX_modEq_four_of_nat hy hy_even 0
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := orbSeqX_modEq_four_neg_of_nat hy hy_even n
    refine ⟨?_, by push_cast; simpa [sub_eq_add_neg, add_assoc] using ih0⟩
    have hstep : orbSeqX y (-((n + 1 : ℕ) : ℤ)) =
        (4 * y - 2) * orbSeqX y (-(n : ℤ)) - orbSeqX y (1 - (n : ℤ)) := by
      have h := orbSeqX_add_two y hy (-((n + 1 : ℕ) : ℤ))
      have h1 : (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) := by push_cast; ring
      have h2 : (-((n + 1 : ℕ) : ℤ)) + 2 = 1 - (n : ℤ) := by push_cast; ring
      rw [h1, h2] at h
      linarith
    have hmod_4y : (4 * y - 2 : ℤ) ≡ -2 [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-y, by ring⟩
    have hrhs := (hmod_4y.mul ih0).sub ih1
    have hval : (-2) * sgnInt (-(n : ℤ)) - sgnInt (1 - (n : ℤ)) =
        sgnInt (-((n + 1 : ℕ) : ℤ)) := by
      have h1 : (-(n : ℤ)) = (-((n + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
      have h2 : (1 - (n : ℤ)) = (-((n + 1 : ℕ) : ℤ)) + 2 := by push_cast; ring
      rw [h1, h2, sgnInt_add_one, sgnInt_add_two]
      ring
    rw [hstep, ← hval]
    exact hrhs

private lemma orbSeqX_modEq_four {y : ℤ} (hy : 3 ≤ y) (hy_even : Even y) (k : ℤ) :
    orbSeqX y k ≡ sgnInt k [ZMOD 4] := by
  cases k with
  | ofNat n => exact (orbSeqX_modEq_four_of_nat hy hy_even n).1
  | negSucc n =>
    rw [Int.negSucc_eq]
    exact (orbSeqX_modEq_four_neg_of_nat hy hy_even (n + 1)).1

private lemma sixteen_dvd_of_even_y {y : ℤ} {m : ℕ} (hy : 3 ≤ y) (hm : 3 ≤ m)
    (hy_even : Even y) {k : ℤ}
    (heq : (y - 1) * orbSeqX y k ^ 2 + (3 * y + 1) = 4 * y ^ (2 * m + 1)) :
    (16 : ℤ) ∣ sgnInt k * orbSeqX y k - (2 * y + 1) := by
  set X' := sgnInt k * orbSeqX y k
  have hsq : X' ^ 2 = orbSeqX y k ^ 2 := by
    simp only [X', mul_pow, sgnInt_sq, one_mul]
  have hpow : y ^ (2 * m + 1) = y ^ 3 * y ^ (2 * m - 2) := by
    rw [← pow_add, show 3 + (2 * m - 2) = 2 * m + 1 by omega]
  have hid : (y - 1) * (X' ^ 2 - (2 * y + 1) ^ 2) = 4 * y ^ 3 * (y ^ (2 * m - 2) - 1) := by
    rw [hpow] at heq
    rw [hsq]
    linear_combination heq
  have hmod4_y : X' ≡ 1 [ZMOD 4] :=
    ((orbSeqX_modEq_four hy hy_even k).mul_left (sgnInt k)).trans
      (by rw [← sq, sgnInt_sq])
  obtain ⟨r, rfl⟩ := hy_even
  have hdvd32 : (32 : ℤ) ∣ (r + r - 1) * (X' ^ 2 - (2 * (r + r) + 1) ^ 2) := by
    rw [hid]
    refine ⟨r ^ 3 * ((r + r) ^ (2 * m - 2) - 1), ?_⟩
    ring
  have hcop32 : IsCoprime (r + r - 1) (32 : ℤ) := by
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    have hp2_eq : p = 2 := by
      have hdvd_p : p ∣ 2 ^ 5 := hp2
      exact (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd_p) |>.resolve_left hp.ne_one
    subst hp2_eq
    have hd2 : (2 : ℤ) ∣ r + r - 1 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp1)
    omega
  have hdvd32' : (32 : ℤ) ∣ (X' - (2 * (r + r) + 1)) * (X' + (2 * (r + r) + 1)) := by
    have hd := hcop32.symm.dvd_of_dvd_mul_left hdvd32
    rwa [show X' ^ 2 - (2 * (r + r) + 1) ^ 2 =
        (X' - (2 * (r + r) + 1)) * (X' + (2 * (r + r) + 1)) by ring] at hd
  have h4A : (4 : ℤ) ∣ X' - (2 * (r + r) + 1) := by
    have hmod_r : (2 * (r + r) + 1 : ℤ) ≡ 1 [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-r, by ring⟩
    exact (Int.modEq_zero_iff_dvd.mp (by simpa using hmod4_y.sub hmod_r))
  obtain ⟨q, hq⟩ := h4A
  have hB : X' + (2 * (r + r) + 1) = 2 * (2 * q + 4 * r + 1) := by linarith
  rw [hq, hB] at hdvd32'
  have hdvd16 : (16 : ℤ) ∣ (4 * q) * (2 * q + 4 * r + 1) := by
    obtain ⟨t, ht⟩ := hdvd32'
    exact ⟨t, by linarith⟩
  have hcop_odd : IsCoprime (2 * q + 4 * r + 1) (16 : ℤ) := by
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    have hp2_eq : p = 2 := by
      have hdvd_p : p ∣ 2 ^ 4 := hp2
      exact (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd_p) |>.resolve_left hp.ne_one
    subst hp2_eq
    have hd2 : (2 : ℤ) ∣ 2 * q + 4 * r + 1 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hp1)
    omega
  rw [← hq] at hdvd16
  exact hcop_odd.symm.dvd_of_dvd_mul_right hdvd16

/-- Congruence descent for the `m = 3` Goormaghtigh equation: given integers `3 ≤ y`, `3 ≤ m`,
and odd `X` solving `((y : ℤ) - 1) * X ^ 2 + (3 * (y : ℤ) + 1) = 4 * (y : ℤ) ^ (2 * m + 1)`,
there exists `X' ∈ {X, -X}` (odd) solving the same equation and satisfying
`2 * (y : ℤ) ^ 3 ∣ X' - (2 * (y : ℤ) + 1)`. -/
theorem exists_sign_two_mul_pow_dvd_sub {y m : ℕ} {X : ℤ} (hy : 3 ≤ y) (hm : 3 ≤ m)
    (hX : Odd X)
    (heq : ((y : ℤ) - 1) * X ^ 2 + (3 * (y : ℤ) + 1) = 4 * (y : ℤ) ^ (2 * m + 1)) :
    ∃ X' : ℤ, (X' = X ∨ X' = -X) ∧ Odd X' ∧
      ((y : ℤ) - 1) * X' ^ 2 + (3 * (y : ℤ) + 1) = 4 * (y : ℤ) ^ (2 * m + 1) ∧
      2 * (y : ℤ) ^ 3 ∣ X' - (2 * (y : ℤ) + 1) := by
  have hy_z : (3 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
  have hm_z : 1 ≤ (y : ℤ) ^ m := one_le_pow₀ (by omega)
  have heq_w : ((y : ℤ) - 1) * X ^ 2 + (3 * (y : ℤ) + 1) = 4 * (y : ℤ) * ((y : ℤ) ^ m) ^ 2 := by
    have hpow : (y : ℤ) ^ (2 * m + 1) = (y : ℤ) * ((y : ℤ) ^ m) ^ 2 := by
      rw [pow_add, pow_one, mul_comm (2 : ℕ) m, pow_mul, mul_comm]
    rw [heq, hpow, mul_assoc]
  obtain ⟨k, η, hη, hkx, _hky⟩ := exists_goormaghtighPell_orbit hy_z hX hm_z heq_w
  have hXk_eq : orbSeqX (y : ℤ) k = η * X := by
    apply mul_left_cancel₀ (by omega : (y : ℤ) - 1 ≠ 0)
    rw [orbSeqX_mul (y : ℤ) k, hkx]
  let X' : ℤ := sgnInt k * orbSeqX (y : ℤ) k
  have hX'_sgn : X' = sgnInt k * η * X := by
    dsimp [X']
    rw [hXk_eq]
    ring
  have hX'_cases : X' = X ∨ X' = -X := by
    rcases sgnInt_cases k with hk1 | hk1 <;> rcases hη with rfl | rfl <;>
      simp [hX'_sgn, hk1]
  have hX'_odd : Odd X' := by
    rcases hX'_cases with hX1 | hX1
    · rw [hX1]; exact hX
    · rw [hX1]; exact hX.neg
  have hX'_sq : X' ^ 2 = X ^ 2 := by
    rcases hX'_cases with hX1 | hX1
    · rw [hX1]
    · rw [hX1]; ring
  have hX'_eq : ((y : ℤ) - 1) * X' ^ 2 + (3 * (y : ℤ) + 1) = 4 * (y : ℤ) ^ (2 * m + 1) := by
    rw [hX'_sq, heq]
  have hX'_mod_y : X' ≡ 1 [ZMOD (y : ℤ)] :=
    ((orbSeqX_modEq_y (y : ℤ) hy_z k).mul_left (sgnInt k)).trans
      (by rw [← sq, sgnInt_sq])
  obtain ⟨u, hu⟩ : (2 : ℤ) ∣ X' - (2 * (y : ℤ) + 1) := by
    obtain ⟨t, ht⟩ := hX'_odd
    exact ⟨t - y, by rw [ht]; ring⟩
  let v : ℤ := u + 2 * (y : ℤ) + 1
  have hv_eq : 2 * v = X' + (2 * (y : ℤ) + 1) := by linarith
  have hid : ((y : ℤ) - 1) * u * v = (y : ℤ) ^ 3 * ((y : ℤ) ^ (2 * m - 2) - 1) := by
    have hpow : (y : ℤ) ^ (2 * m + 1) = (y : ℤ) ^ 3 * (y : ℤ) ^ (2 * m - 2) := by
      rw [← pow_add, show 3 + (2 * m - 2) = 2 * m + 1 by omega]
    have h4 : 4 * (((y : ℤ) - 1) * u * v) = 4 * ((y : ℤ) ^ 3 * ((y : ℤ) ^ (2 * m - 2) - 1)) := by
      calc 4 * (((y : ℤ) - 1) * u * v)
          = ((y : ℤ) - 1) * (2 * u) * (2 * v) := by ring
        _ = ((y : ℤ) - 1) * (X' - (2 * (y : ℤ) + 1)) * (X' + (2 * (y : ℤ) + 1)) := by
            rw [← hu, hv_eq]
        _ = ((y : ℤ) - 1) * X' ^ 2 + (3 * (y : ℤ) + 1) - 4 * (y : ℤ) ^ 3 := by ring
        _ = 4 * (y : ℤ) ^ (2 * m + 1) - 4 * (y : ℤ) ^ 3 := by rw [hX'_eq]
        _ = 4 * ((y : ℤ) ^ 3 * ((y : ℤ) ^ (2 * m - 2) - 1)) := by rw [hpow]; ring
    linarith
  have hcop_y_sub : IsCoprime ((y : ℤ) - 1) (y : ℤ) := ⟨-1, 1, by ring⟩
  have hcop_v_y : IsCoprime v (y : ℤ) := by
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    refine Nat.coprime_of_dvd fun p hp hpv hpy ↦ ?_
    have hpv_int : (p : ℤ) ∣ v := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpv)
    have hpy_int : (p : ℤ) ∣ (y : ℤ) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpy)
    rcases hp.eq_two_or_odd with rfl | hp_odd
    · have hy_even : Even (y : ℤ) := even_iff_two_dvd.mpr hpy_int
      have h16 : (16 : ℤ) ∣ X' - (2 * (y : ℤ) + 1) := by
        refine sixteen_dvd_of_even_y hy_z hm hy_even ?_
        have hsq' : orbSeqX (y : ℤ) k ^ 2 = X' ^ 2 := by
          simp only [X', mul_pow, sgnInt_sq, one_mul]
        rw [hsq', hX'_eq]
      rw [hu] at h16
      have h8u : (8 : ℤ) ∣ u := by
        obtain ⟨t, ht⟩ := h16
        exact ⟨t, by linarith⟩
      have hu_even : Even u := even_iff_two_dvd.mpr (dvd_trans (by decide : (2 : ℤ) ∣ 8) h8u)
      have hv_odd : Odd v := by
        obtain ⟨t, ht⟩ := hu_even
        exact ⟨t + y, by dsimp [v]; linarith⟩
      have _h2v : (2 : ℤ) ∣ v := hpv_int
      obtain ⟨_s, _hs⟩ := hv_odd
      omega
    · have hmod_2v : 2 * (v - 1) ≡ 0 [ZMOD (y : ℤ)] := by
        have hsum : 2 * (v - 1) = (X' - 1) + 2 * (y : ℤ) := by linarith
        rw [hsum]
        have h1 : X' - 1 ≡ 0 [ZMOD (y : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp hX'_mod_y.symm)
        have h2 : 2 * (y : ℤ) ≡ 0 [ZMOD (y : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr ⟨2, by ring⟩
        simpa using h1.add h2
      have hpdvd_2v : (p : ℤ) ∣ 2 * (v - 1) := dvd_trans hpy_int (Int.modEq_zero_iff_dvd.mp hmod_2v)
      have hcop_2p : IsCoprime (2 : ℤ) (p : ℤ) := by
        refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
        exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)
      have hpdvd_v1 : (p : ℤ) ∣ v - 1 := hcop_2p.symm.dvd_of_dvd_mul_left hpdvd_2v
      have hp_dvd_one : (p : ℤ) ∣ 1 := by
        obtain ⟨k₁, hk₁⟩ := hpv_int
        obtain ⟨k₂, hk₂⟩ := hpdvd_v1
        exact ⟨k₁ - k₂, by linarith⟩
      have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      have := Int.le_of_dvd (by decide) hp_dvd_one
      omega
  have hy3_dvd_u : (y : ℤ) ^ 3 ∣ u := by
    have hcop_prod : IsCoprime (((y : ℤ) - 1) * v) ((y : ℤ) ^ 3) :=
      (hcop_y_sub.mul_left hcop_v_y).pow_right
    have hdvd_prod : (y : ℤ) ^ 3 ∣ ((y : ℤ) - 1) * v * u := by
      refine ⟨(y : ℤ) ^ (2 * m - 2) - 1, ?_⟩
      linarith [hid]
    exact hcop_prod.symm.dvd_of_dvd_mul_left hdvd_prod
  refine ⟨X', hX'_cases, hX'_odd, hX'_eq, ?_⟩
  rw [hu]
  exact mul_dvd_mul_left 2 hy3_dvd_u

/-- Concrete boundary witness for `PaperLib.Nat.exists_sign_two_mul_pow_dvd_sub` at `y = 2`:
for the sporadic Goormaghtigh solution `(x, y, m, n) = (5, 2, 3, 5)` (`X = 11`, `m = 2`),
taking `X' = -11` gives `(2 - 1) * X' ^ 2 + (3 * 2 + 1) = 4 * 2 ^ 5` and
`2 * 2 ^ 3 ∣ (-11) - (2 * 2 + 1)` (`-16 = -16`). -/
private theorem goormaghtighPell_sporadic_five_witness :
    ∃ X' : ℤ, (X' = 11 ∨ X' = -11) ∧ Odd X' ∧
      ((2 : ℤ) - 1) * X' ^ 2 + (3 * (2 : ℤ) + 1) = 4 * (2 : ℤ) ^ (2 * 2 + 1) ∧
      2 * (2 : ℤ) ^ 3 ∣ X' - (2 * (2 : ℤ) + 1) :=
  ⟨-11, Or.inr rfl, by decide, by decide, by decide⟩

end PaperLib.Nat
