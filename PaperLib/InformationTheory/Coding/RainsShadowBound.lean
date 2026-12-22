module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Binary.TypeII
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.BinaryHamming
import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.Binary.WeightEnumerator
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Rains' Shadow Bound for Binary Self-Dual Codes

This module formalizes Rains' shadow upper bound on the minimum Hamming distance of binary
Euclidean self-dual linear codes, together with the Mallows–Sloane Type II corollary, an elementary
Singleton-bound proof for lengths $n \le 8$, a tightness witness at $n = 8$ (the extended binary
Hamming code), and a hypothesis-sharpness witness at $n = 5$ (the binary repetition code).

1. **Rains' shadow bound function (`def:coding-rains-upper-bound`)**: `Coding.rainsUpperBound n`
   returns $4\lfloor n / 24\rfloor + 6$ when $n \equiv 22 \pmod{24}$ and
   $4\lfloor n / 24\rfloor + 4$ otherwise, with `Coding.rainsUpperBound_def`,
   `Coding.rainsUpperBound_of_mod_eq`, `Coding.rainsUpperBound_of_mod_ne`,
   `Coding.rainsUpperBound_of_eight_dvd`, and `@[simp]` evaluations at $n = 56, 70, 72$.
2. **Rains' shadow bound and Type II corollary (`thm:rains-shadow-bound`,
   `cor:rains-shadow-type-ii`)**: `Coding.hammingMinDist_le_rainsUpperBound` and
   `Coding.hammingMinDist_le_rainsUpperBound_of_isTypeII`, proved via the MacWilliams shadow weight
   enumerator identity, univariate Gleason decomposition over $\mathbb{Q}[X]$, and formal
   power-series biorthogonality and coefficient positivity.
3. **Short-length bound, tightness, and sharpness (`prop:rains-shadow-base-eight`,
   `prop:rains-shadow-tight-eight`, `prop:rains-shadow-non-self-dual`)**:
   `Coding.hammingMinDist_le_rainsUpperBound_of_card_le_eight`,
   `Coding.exists_isSelfDual_eq_rainsUpperBound_eight`, and
   `Coding.exists_not_isSelfDual_rainsUpperBound_lt_hammingMinDist`.

## Main declarations

- `Coding.rainsUpperBound`, `Coding.rainsUpperBound_def`, `Coding.rainsUpperBound_of_mod_eq`,
  `Coding.rainsUpperBound_of_mod_ne`, `Coding.rainsUpperBound_of_eight_dvd`,
  `Coding.rainsUpperBound_56`, `Coding.rainsUpperBound_70`, `Coding.rainsUpperBound_72`
- `Coding.hammingMinDist_le_rainsUpperBound`, `Coding.hammingMinDist_le_rainsUpperBound_of_isTypeII`
- `Coding.hammingMinDist_le_rainsUpperBound_of_card_le_eight`,
  `Coding.exists_isSelfDual_eq_rainsUpperBound_eight`,
  `Coding.exists_not_isSelfDual_rainsUpperBound_lt_hammingMinDist`

## References

* Carolin Hannusch, Roland S. Major, *The search of Type I codes*, arXiv:2110.09244 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Coding

open TauCeti (LinearCode)

/-! ### 1. Rains' Upper Bound Function and Elementary Properties -/

section BoundDefinition

/-- Rains' shadow upper bound on the minimum Hamming distance of a binary Euclidean self-dual
code of length `n`: `4 * (n / 24) + 6` when `n ≡ 22 [MOD 24]`, and `4 * (n / 24) + 4`
otherwise. -/
def rainsUpperBound (n : ℕ) : ℕ :=
  if n % 24 = 22 then 4 * (n / 24) + 6 else 4 * (n / 24) + 4

/-- Definitional unfolding of `Coding.rainsUpperBound`. -/
theorem rainsUpperBound_def (n : ℕ) :
    rainsUpperBound n = if n % 24 = 22 then 4 * (n / 24) + 6 else 4 * (n / 24) + 4 :=
  (rfl)

/-- Specialization of `Coding.rainsUpperBound` when `n % 24 = 22`. -/
theorem rainsUpperBound_of_mod_eq {n : ℕ} (h : n % 24 = 22) :
    rainsUpperBound n = 4 * (n / 24) + 6 := by
  rw [rainsUpperBound_def]; exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)

/-- Specialization of `Coding.rainsUpperBound` when `n % 24 ≠ 22`. -/
theorem rainsUpperBound_of_mod_ne {n : ℕ} (h : n % 24 ≠ 22) :
    rainsUpperBound n = 4 * (n / 24) + 4 := by
  rw [rainsUpperBound_def]; exact ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq)

/-- Whenever `8 ∣ n`, we have `n % 24 ≠ 22`, so `Coding.rainsUpperBound n = 4 * (n / 24) + 4`. -/
theorem rainsUpperBound_of_eight_dvd {n : ℕ} (h8 : 8 ∣ n) :
    rainsUpperBound n = 4 * (n / 24) + 4 := by
  obtain ⟨k, rfl⟩ := h8; exact rainsUpperBound_of_mod_ne (by omega)

/-- Exact evaluation of `Coding.rainsUpperBound` at length `56`. -/
@[simp]
theorem rainsUpperBound_56 : rainsUpperBound 56 = 12 := by decide

/-- Exact evaluation of `Coding.rainsUpperBound` at length `70`. -/
@[simp]
theorem rainsUpperBound_70 : rainsUpperBound 70 = 14 := by decide

/-- Exact evaluation of `Coding.rainsUpperBound` at length `72`. -/
@[simp]
theorem rainsUpperBound_72 : rainsUpperBound 72 = 16 := by decide

private theorem four_le_rainsUpperBound (n : ℕ) : 4 ≤ rainsUpperBound n := by
  rw [rainsUpperBound_def]; split_ifs <;> omega

end BoundDefinition

/-! ### 2. Formal Power-Series Biorthogonality, Gleason Decomposition, and Rains' Shadow Bound -/

section ShadowEngine
open scoped PowerSeries.WithPiTopology
open PowerSeries
private theorem le_sum_of_mem_of_nonneg {α : Type*} (s : Finset α) (f : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) {a : α} (ha : a ∈ s) : f a ≤ ∑ x ∈ s, f x := Finset.single_le_sum hf ha

private noncomputable def unitOneAdd : ℚ⟦X⟧ˣ :=
  Units.mkOfMulEqOne (1 + X) (mk fun n ↦ (-1 : ℚ) ^ n) <| by
    rw [mul_comm]; exact mk_neg_one_pow_mul_one_add_eq_one ℚ

private noncomputable def unitOneSub : ℚ⟦X⟧ˣ := Units.mkOfMulEqOne (1 - X) (mk 1) <| by
    rw [mul_comm]; exact mk_one_mul_one_sub_eq_one ℚ

private theorem val_unitOneAdd : (unitOneAdd : ℚ⟦X⟧) = 1 + X := rfl

private theorem val_unitOneSub : (unitOneSub : ℚ⟦X⟧) = 1 - X := rfl

private theorem val_inv_unitOneSub : (↑unitOneSub⁻¹ : ℚ⟦X⟧) = mk 1 := rfl

private theorem unit_zpow_neg_nat (u : ℚ⟦X⟧ˣ) (n : ℕ) :
    ((u ^ (-(n : ℤ)) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = (↑u⁻¹ : ℚ⟦X⟧) ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

private theorem derivative_unitOneAdd : d⁄dX (unitOneAdd : ℚ⟦X⟧) = 1 := by
  rw [val_unitOneAdd, map_add, derivative_one, derivative_X, zero_add]

private theorem derivative_unitOneSub : d⁄dX (unitOneSub : ℚ⟦X⟧) = -1 := by
  rw [val_unitOneSub, map_sub, derivative_one, derivative_X, zero_sub]

private theorem derivative_unit_zpow (u : ℚ⟦X⟧ˣ) (z : ℤ) : d⁄dX ((u ^ z : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
      C (z : ℚ) * ((u ^ (z - 1) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * d⁄dX (u : ℚ⟦X⟧) := by
  cases z with
  | ofNat n => cases n with
    | zero => simp
    | succ n =>
      rw [Int.ofNat_eq_natCast]; have hz1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [zpow_natCast, Units.val_pow_eq_pow_val, derivative_pow, Nat.add_sub_cancel,
        hz1, zpow_natCast, Units.val_pow_eq_pow_val]
      have hC : C ((((n + 1 : ℕ) : ℤ) : ℚ)) = ((n + 1 : ℕ) : ℚ⟦X⟧) := by simp
      rw [hC]
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    have hz1 : Int.negSucc n - 1 = -((n + 2 : ℕ) : ℤ) := by omega
    rw [hz1, hneg, unit_zpow_neg_nat, unit_zpow_neg_nat, derivative_pow,
      Nat.add_sub_cancel, derivative_inv]
    have hC : C (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)) = -((n + 1 : ℕ) : ℚ⟦X⟧) := by
      push_cast; simp [map_neg, map_add, map_natCast]
    rw [hC]; push_cast; ring

private theorem unit_zpow_eq_sub_one_mul (u : ℚ⟦X⟧ˣ) (z : ℤ) :
    ((u ^ z : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = ((u ^ (z - 1) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (u : ℚ⟦X⟧) := by
  rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]

private theorem master_derivative_identity (a : ℤ) (r : ℕ) :
    let K : ℚ⟦X⟧ := (↑(unitOneAdd ^ a) : ℚ⟦X⟧) * (↑(unitOneSub ^ (-2 * (r : ℤ))) : ℚ⟦X⟧)
    X * d⁄dX K - C (r : ℚ) * K =
      -C (r : ℚ) * ((1 - 6 * X + X ^ 2) * (↑(unitOneAdd ^ (a - 1)) : ℚ⟦X⟧) *
          (↑(unitOneSub ^ (-(2 * (r : ℤ) + 1))) : ℚ⟦X⟧)) +
        C ((a : ℚ) - 4 * (r : ℚ)) * (X * (↑(unitOneAdd ^ (a - 1)) : ℚ⟦X⟧) *
          (↑(unitOneSub ^ (-2 * (r : ℤ))) : ℚ⟦X⟧)) := by
  intro K; have hderiv : d⁄dX K =
      (↑(unitOneAdd ^ a) : ℚ⟦X⟧) * d⁄dX (↑(unitOneSub ^ (-2 * (r : ℤ))) : ℚ⟦X⟧) +
        (↑(unitOneSub ^ (-2 * (r : ℤ))) : ℚ⟦X⟧) *
          d⁄dX (↑(unitOneAdd ^ a) : ℚ⟦X⟧) := by simp [K, smul_eq_mul]
  have hsub1 : (-2 * (r : ℤ)) - 1 = -(2 * (r : ℤ) + 1) := by omega
  rw [hderiv, derivative_unit_zpow, derivative_unit_zpow, derivative_unitOneAdd,
    derivative_unitOneSub, hsub1]
  dsimp only [K]
  rw [unit_zpow_eq_sub_one_mul unitOneAdd a, unit_zpow_eq_sub_one_mul unitOneSub (-2 * (r : ℤ)),
    hsub1, val_unitOneAdd, val_unitOneSub]
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast,
    map_sub, map_mul, map_neg, map_ofNat]; ring

private theorem coeff_X_mul_derivative_sub_eq_zero (f : ℚ⟦X⟧) {r : ℕ} (hr : 1 ≤ r) :
    coeff r (X * d⁄dX f - C (r : ℚ) * f) = 0 := by
  rcases r with _ | k
  · omega
  · rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul]; push_cast; ring

private noncomputable def dualSeriesA (m d : ℕ) : ℚ⟦X⟧ :=
  (1 - 6 * X + X ^ 2) * (↑(unitOneAdd ^ (4 * (d : ℤ) - (m : ℤ) - 1)) : ℚ⟦X⟧) *
    (↑(unitOneSub ^ (-(2 * (d : ℤ) + 1))) : ℚ⟦X⟧)

private theorem coeff_self_lagrange_eq_zero {r : ℕ} (hr : 1 ≤ r) :
    coeff r ((1 - 6 * X + X ^ 2) * (↑(unitOneAdd ^ (4 * (r : ℤ) - 1)) : ℚ⟦X⟧) *
      (↑(unitOneSub ^ (-(2 * (r : ℤ) + 1))) : ℚ⟦X⟧)) = 0 := by
  have hm := congrArg (coeff r) (master_derivative_identity (4 * (r : ℤ)) r)
  rw [coeff_X_mul_derivative_sub_eq_zero _ hr] at hm
  have hzero : ((4 * (r : ℤ) : ℤ) : ℚ) - 4 * (r : ℚ) = 0 := by push_cast; ring
  rw [hzero, map_zero, zero_mul, add_zero, neg_mul, map_neg, coeff_C_mul] at hm
  have hm' : (r : ℚ) * coeff r ((1 - 6 * X + X ^ 2) * (↑(unitOneAdd ^ (4 * (r : ℤ) - 1)) : ℚ⟦X⟧) *
      (↑(unitOneSub ^ (-(2 * (r : ℤ) + 1))) : ℚ⟦X⟧)) = 0 := by linarith
  exact (mul_eq_zero.mp hm').resolve_left (Nat.cast_ne_zero.mpr (by omega))

private noncomputable def gleasonTermPoly (m i : ℕ) : Polynomial ℚ :=
  (1 + Polynomial.X) ^ (m - 4 * i) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ i

private theorem coe_gleasonTermPoly (m i : ℕ) (hi : 4 * i ≤ m) :
    ((gleasonTermPoly m i : Polynomial ℚ) : ℚ⟦X⟧) =
      X ^ i * (↑(unitOneAdd ^ ((m : ℤ) - 4 * (i : ℤ))) : ℚ⟦X⟧) *
        (↑(unitOneSub ^ (2 * (i : ℤ))) : ℚ⟦X⟧) := by
  have hsub : (m : ℤ) - 4 * (i : ℤ) = ((m - 4 * i : ℕ) : ℤ) := by omega
  have h2i : (2 * (i : ℤ)) = ((2 * i : ℕ) : ℤ) := by omega
  rw [hsub, h2i, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, val_unitOneAdd, val_unitOneSub]
  have hgt : gleasonTermPoly m i =
      Polynomial.X ^ i * (1 + Polynomial.X) ^ (m - 4 * i) * (1 - Polynomial.X) ^ (2 * i) := by
    rw [gleasonTermPoly, mul_pow, ← pow_mul]; ring
  rw [hgt]; simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]

private theorem coeff_dualSeriesA_mul_gleasonTermPoly {m d i : ℕ} (hi : 4 * i ≤ m) :
    coeff d (dualSeriesA m d * (gleasonTermPoly m i : ℚ⟦X⟧)) = if i = d then 1 else 0 := by
  rw [coe_gleasonTermPoly m i hi]
  have hprod : dualSeriesA m d * (X ^ i * (↑(unitOneAdd ^ ((m : ℤ) - 4 * (i : ℤ))) : ℚ⟦X⟧) *
        (↑(unitOneSub ^ (2 * (i : ℤ))) : ℚ⟦X⟧)) = X ^ i * ((1 - 6 * X + X ^ 2) *
        (↑(unitOneAdd ^ (4 * ((d : ℤ) - (i : ℤ)) - 1)) : ℚ⟦X⟧) *
        (↑(unitOneSub ^ (-(2 * ((d : ℤ) - (i : ℤ)) + 1))) : ℚ⟦X⟧)) := by
    have he1 : (4 * (d : ℤ) - (m : ℤ) - 1) + ((m : ℤ) - 4 * (i : ℤ)) =
        4 * ((d : ℤ) - (i : ℤ)) - 1 := by ring
    have he2 : (-(2 * (d : ℤ) + 1)) + (2 * (i : ℤ)) = -(2 * ((d : ℤ) - (i : ℤ)) + 1) := by ring
    calc dualSeriesA m d * _ = X ^ i * ((1 - 6 * X + X ^ 2) *
          ((↑(unitOneAdd ^ (4 * (d : ℤ) - (m : ℤ) - 1)) : ℚ⟦X⟧) *
            (↑(unitOneAdd ^ ((m : ℤ) - 4 * (i : ℤ))) : ℚ⟦X⟧)) *
          ((↑(unitOneSub ^ (-(2 * (d : ℤ) + 1))) : ℚ⟦X⟧) *
            (↑(unitOneSub ^ (2 * (i : ℤ))) : ℚ⟦X⟧))) := by dsimp only [dualSeriesA]; ring
      _ = _ := by rw [← Units.val_mul, ← zpow_add, he1, ← Units.val_mul, ← zpow_add, he2]
  rw [hprod, coeff_X_pow_mul']
  rcases lt_trichotomy i d with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)]
    have hsub : (d : ℤ) - (i : ℤ) = ((d - i : ℕ) : ℤ) := by omega
    rw [hsub]; exact coeff_self_lagrange_eq_zero (by omega)
  · simp only [le_refl, ↓reduceIte, Nat.sub_self, sub_self, mul_zero, zero_sub, zero_add,
      coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_sub, map_pow,
      constantCoeff_one, constantCoeff_X]
    have hc1 : constantCoeff ((↑(unitOneAdd ^ (-1 : ℤ)) : ℚ⟦X⟧)) = 1 := by
      rw [zpow_neg_one]; rfl
    have hc2 : constantCoeff ((↑(unitOneSub ^ (-1 : ℤ)) : ℚ⟦X⟧)) = 1 := by
      rw [zpow_neg_one]; rfl
    rw [hc1, hc2]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ i ≤ d)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')]

private theorem neg_coeff_dualSeriesA_eq (m d : ℕ) (hd : 1 ≤ d) :
    -coeff d (dualSeriesA m d) = ((m : ℚ) / (d : ℚ)) * coeff (d - 1)
      ((↑(unitOneAdd ^ (4 * (d : ℤ) - (m : ℤ) - 1)) : ℚ⟦X⟧) *
        (↑(unitOneSub ^ (-2 * (d : ℤ))) : ℚ⟦X⟧)) := by
  have hm := congrArg (coeff d) (master_derivative_identity (4 * (d : ℤ) - (m : ℤ)) d)
  rw [coeff_X_mul_derivative_sub_eq_zero _ hd] at hm
  have hsub : ((4 * (d : ℤ) - (m : ℤ) : ℤ) : ℚ) - 4 * (d : ℚ) = -(m : ℚ) := by push_cast; ring
  rw [hsub, map_add, neg_mul, map_neg, coeff_C_mul, map_neg, neg_mul, map_neg, coeff_C_mul] at hm
  have hX : coeff d (X * (↑(unitOneAdd ^ (4 * (d : ℤ) - (m : ℤ) - 1)) : ℚ⟦X⟧) *
      (↑(unitOneSub ^ (-2 * (d : ℤ))) : ℚ⟦X⟧)) =
      coeff (d - 1) ((↑(unitOneAdd ^ (4 * (d : ℤ) - (m : ℤ) - 1)) : ℚ⟦X⟧) *
        (↑(unitOneSub ^ (-2 * (d : ℤ))) : ℚ⟦X⟧)) := by
    rcases d with _ | k
    · omega
    · rw [mul_assoc, coeff_succ_X_mul]; rfl
  rw [hX] at hm; have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [dualSeriesA]; rw [div_mul_eq_mul_div, eq_div_iff hd0]; linarith

private noncomputable def evenGeom : ℚ⟦X⟧ := mk fun n ↦ if Even n then 1 else 0

private theorem evenGeom_eq_inv_mul_inv :
    evenGeom = (↑unitOneAdd⁻¹ : ℚ⟦X⟧) * (↑unitOneSub⁻¹ : ℚ⟦X⟧) := by
  have hmul : evenGeom * ((unitOneAdd : ℚ⟦X⟧) * (unitOneSub : ℚ⟦X⟧)) = 1 := by
    have hsq : (unitOneAdd : ℚ⟦X⟧) * (unitOneSub : ℚ⟦X⟧) = 1 - X ^ 2 := by
      rw [val_unitOneAdd, val_unitOneSub]; ring
    rw [hsq, PowerSeries.ext_iff]; intro n
    rcases n with _ | _ | n
    · simp [evenGeom]
    · simp [evenGeom, mul_sub, sq, ← mul_assoc]
    · change coeff (n + 2) (evenGeom * (1 - X ^ 2)) = coeff (n + 2) 1
      rw [mul_sub, map_sub, mul_one, coeff_mul_X_pow]
      simp only [evenGeom, coeff_mk, coeff_one, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        and_false, ↓reduceIte]
      have hev : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
      by_cases hn : Even n <;> simp [hn, hev]
  have h1 : (unitOneAdd : ℚ⟦X⟧) * (↑unitOneAdd⁻¹ : ℚ⟦X⟧) = 1 := unitOneAdd.val_inv
  have h2 : (unitOneSub : ℚ⟦X⟧) * (↑unitOneSub⁻¹ : ℚ⟦X⟧) = 1 := unitOneSub.val_inv
  calc evenGeom = (evenGeom * 1) * 1 := by ring
    _ = (evenGeom * ((unitOneAdd : ℚ⟦X⟧) * (↑unitOneAdd⁻¹ : ℚ⟦X⟧))) *
        ((unitOneSub : ℚ⟦X⟧) * (↑unitOneSub⁻¹ : ℚ⟦X⟧)) :=
      congrArg₂ (· * ·) (congrArg (evenGeom * ·) h1.symm) h2.symm
    _ = (evenGeom * ((unitOneAdd : ℚ⟦X⟧) * (unitOneSub : ℚ⟦X⟧))) *
        ((↑unitOneAdd⁻¹ : ℚ⟦X⟧) * (↑unitOneSub⁻¹ : ℚ⟦X⟧)) := by ring
    _ = (↑unitOneAdd⁻¹ : ℚ⟦X⟧) * (↑unitOneSub⁻¹ : ℚ⟦X⟧) := by rw [hmul, one_mul]

private theorem coeff_evenGeom_pow_props (k : ℕ) :
    (∀ n, 0 ≤ coeff n (evenGeom ^ k)) ∧ (∀ n, Odd n → coeff n (evenGeom ^ k) = 0) ∧
      (1 ≤ k → ∀ r, 1 ≤ coeff (2 * r) (evenGeom ^ k)) := by
  induction k with
  | zero =>
    refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, fun hk ↦ absurd hk (by omega)⟩
    · rw [pow_zero, coeff_one]; split_ifs <;> norm_num
    · rw [pow_zero, coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.pos.ne')]
  | succ k ih =>
    obtain ⟨hnn, hodd, hpos⟩ := ih; have hev_nn : ∀ n, 0 ≤ coeff n evenGeom := fun n ↦ by
      simp only [evenGeom, coeff_mk]; split_ifs <;> norm_num
    refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, fun _ r ↦ ?_⟩
    · rw [pow_succ, coeff_mul]
      exact Finset.sum_nonneg fun (p : ℕ × ℕ) _ ↦ mul_nonneg (hnn p.1) (hev_nn p.2)
    · rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun (p : ℕ × ℕ) hp ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hp
      rcases Nat.even_or_odd p.2 with hp2 | hp2
      · obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hp2
        rw [hodd p.1 ⟨a - b, by omega⟩, zero_mul]
      · simp [evenGeom, Nat.not_even_iff_odd.mpr hp2]
    · cases k with
      | zero => rw [zero_add, pow_one]; simp [evenGeom]
      | succ k =>
        rw [pow_succ, coeff_mul]; have hmem : (2 * r, 0) ∈ Finset.antidiagonal (2 * r) := by simp
        have h2 : coeff 0 evenGeom = 1 := by simp [evenGeom]
        have hle := le_sum_of_mem_of_nonneg (Finset.antidiagonal (2 * r))
          (fun p ↦ coeff p.1 (evenGeom ^ (k + 1)) * coeff p.2 evenGeom)
          (fun p _ ↦ mul_nonneg (hnn p.1) (hev_nn p.2)) hmem
        dsimp only at hle; rw [h2, mul_one] at hle; exact (hpos (by omega) r).trans hle

private theorem coeff_one_add_X_pow_props (Δ : ℕ) :
    (∀ n, 0 ≤ coeff n ((1 + X : ℚ⟦X⟧) ^ Δ)) ∧ coeff 0 ((1 + X : ℚ⟦X⟧) ^ Δ) = 1 ∧
      (1 ≤ Δ → 1 ≤ coeff 1 ((1 + X : ℚ⟦X⟧) ^ Δ)) := by
  induction Δ with
  | zero =>
    refine ⟨fun n ↦ ?_, by simp, fun h ↦ absurd h (by omega)⟩
    rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ Δ ih =>
    obtain ⟨hnn, h0, _⟩ := ih; have h1X_nn : ∀ n, 0 ≤ coeff n (1 + X : ℚ⟦X⟧) := fun n ↦ by
      rw [map_add, coeff_one, coeff_X]; split_ifs <;> norm_num
    refine ⟨fun n ↦ ?_, ?_, fun _ ↦ ?_⟩
    · rw [pow_succ, coeff_mul]
      exact Finset.sum_nonneg fun (p : ℕ × ℕ) _ ↦ mul_nonneg (hnn p.1) (h1X_nn p.2)
    · have ha0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
      rw [pow_succ, coeff_mul, ha0, Finset.sum_singleton, h0]; simp
    · rw [pow_succ, coeff_mul]
      have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [hanti, Finset.sum_pair (by decide), h0]
      have hc1 : coeff 1 (1 + X : ℚ⟦X⟧) = 1 := by simp
      have hc0 : coeff 0 (1 + X : ℚ⟦X⟧) = 1 := by simp
      rw [hc1, hc0]; have h1_nn := hnn 1; linarith

private theorem coeff_dualSeriesA_eq_zero_of_eq {m d : ℕ} (hd : 1 ≤ d) (heven : Even d)
    (hm : m = 6 * d - 1) : coeff d (dualSeriesA m d) = 0 := by
  have hneg := neg_coeff_dualSeriesA_eq m d hd
  have hexp : 4 * (d : ℤ) - (m : ℤ) - 1 = -((2 * d : ℕ) : ℤ) := by omega
  have hexp2 : (-2 * (d : ℤ)) = -((2 * d : ℕ) : ℤ) := by omega
  have hprod : ((↑(unitOneAdd ^ (4 * (d : ℤ) - (m : ℤ) - 1)) : ℚ⟦X⟧) *
      (↑(unitOneSub ^ (-2 * (d : ℤ))) : ℚ⟦X⟧)) = evenGeom ^ (2 * d) := by
    rw [hexp, hexp2, unit_zpow_neg_nat, unit_zpow_neg_nat, ← mul_pow, evenGeom_eq_inv_mul_inv]
  obtain ⟨k, rfl⟩ := heven
  rw [hprod, (coeff_evenGeom_pow_props (2 * (k + k))).2.1 (k + k - 1) ⟨k - 1, by omega⟩,
    mul_zero] at hneg; linarith

private theorem coeff_dualSeriesA_neg_of_lt {m d : ℕ} (hm_pos : 1 ≤ m) (hd : 2 ≤ d)
    (hlt : m < 6 * d - 1) : coeff d (dualSeriesA m d) < 0 := by
  have hneg := neg_coeff_dualSeriesA_eq m d (by omega)
  set Δ : ℕ := 6 * d - 1 - m; have hΔ : 1 ≤ Δ := by omega
  have hexp : 4 * (d : ℤ) - (m : ℤ) - 1 = (Δ : ℤ) + (-((2 * d : ℕ) : ℤ)) := by omega
  have hexp2 : (-2 * (d : ℤ)) = -((2 * d : ℕ) : ℤ) := by omega
  have hprod : ((↑(unitOneAdd ^ (4 * (d : ℤ) - (m : ℤ) - 1)) : ℚ⟦X⟧) *
      (↑(unitOneSub ^ (-2 * (d : ℤ))) : ℚ⟦X⟧)) = (1 + X) ^ Δ * evenGeom ^ (2 * d) := by
    rw [hexp, hexp2, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val,
      val_unitOneAdd, mul_assoc, unit_zpow_neg_nat, unit_zpow_neg_nat, ← mul_pow,
      evenGeom_eq_inv_mul_inv]
  obtain ⟨h1_nn, h1_0, h1_1⟩ := coeff_one_add_X_pow_props Δ
  obtain ⟨he_nn, _, he_pos⟩ := coeff_evenGeom_pow_props (2 * d)
  have hc_pos : 1 ≤ coeff (d - 1) ((1 + X) ^ Δ * evenGeom ^ (2 * d)) := by
    rw [coeff_mul]
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hmem : (1, 2 * (k - 1)) ∈ Finset.antidiagonal (k + k - 1) := by
        rw [Finset.mem_antidiagonal]; omega
      have hle := le_sum_of_mem_of_nonneg (Finset.antidiagonal (k + k - 1))
        (fun p ↦ coeff p.1 ((1 + X) ^ Δ) * coeff p.2 (evenGeom ^ (2 * (k + k))))
        (fun p _ ↦ mul_nonneg (h1_nn p.1) (he_nn p.2)) hmem
      dsimp only at hle
      exact (one_le_mul_of_one_le_of_one_le (h1_1 hΔ) (he_pos (by omega) (k - 1))).trans hle
    · have hmem : (0, 2 * k) ∈ Finset.antidiagonal (2 * k + 1 - 1) := by
        rw [Finset.mem_antidiagonal]; omega
      have hle := le_sum_of_mem_of_nonneg (Finset.antidiagonal (2 * k + 1 - 1))
        (fun p ↦ coeff p.1 ((1 + X) ^ Δ) * coeff p.2 (evenGeom ^ (2 * (2 * k + 1))))
        (fun p _ ↦ mul_nonneg (h1_nn p.1) (he_nn p.2)) hmem
      dsimp only at hle; rw [h1_0, one_mul] at hle; exact (he_pos (by omega) k).trans hle
  rw [hprod] at hneg; have hprod_pos : (0 : ℚ) < ((m : ℚ) / (d : ℚ)) *
      coeff (d - 1) ((1 + X) ^ Δ * evenGeom ^ (2 * d)) :=
    mul_pos (div_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr (by omega)))
      (lt_of_lt_of_le zero_lt_one hc_pos)
  linarith

private noncomputable def dualSeriesB (m d : ℕ) : ℚ⟦X⟧ :=
  C ((-1 : ℚ) ^ d * (2 : ℚ) ^ (6 * (d : ℤ) - 2 * (m : ℤ))) *
    (1 + X) * (↑(unitOneSub ^ (-(2 * (d : ℤ) + 1))) : ℚ⟦X⟧)

private noncomputable def shadowTermPoly (m i : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 6 * i)) *
    Polynomial.X ^ (m / 4 - i) * (1 - Polynomial.X) ^ (2 * i)

private theorem poly_coeff_one_add_mul_one_sub_pow_eq_zero {r : ℕ} (hr : 1 ≤ r) :
    ((1 + Polynomial.X : Polynomial ℚ) * (1 - Polynomial.X) ^ (2 * r - 1)).coeff r = 0 := by
  have hsub : (1 - Polynomial.X : Polynomial ℚ) = (-Polynomial.X) + 1 := by ring
  have hexp : ∀ k : ℕ, ((1 - Polynomial.X : Polynomial ℚ) ^ (2 * r - 1)).coeff k =
      (-1 : ℚ) ^ k * ((2 * r - 1).choose k : ℚ) := by
    intro k; have hterm_b : ∀ b : ℕ, ((-Polynomial.X : Polynomial ℚ) ^ b * 1 ^ (2 * r - 1 - b) *
        ((2 * r - 1).choose b : Polynomial ℚ)).coeff k =
        if b = k then (-1 : ℚ) ^ b * ((2 * r - 1).choose b : ℚ) else 0 := by
      intro b
      have hneg : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X := by
        rw [map_neg, map_one, neg_one_mul]
      have hnat : ((2 * r - 1).choose b : Polynomial ℚ) =
          Polynomial.C (((2 * r - 1).choose b : ℚ)) := by rw [← Polynomial.C_eq_natCast]
      have heq : (-Polynomial.X : Polynomial ℚ) ^ b * 1 ^ (2 * r - 1 - b) *
          ((2 * r - 1).choose b : Polynomial ℚ) =
          Polynomial.C ((-1 : ℚ) ^ b * ((2 * r - 1).choose b : ℚ)) * Polynomial.X ^ b := by
        rw [one_pow, mul_one, hneg, mul_pow, ← map_pow, hnat]
        calc Polynomial.C ((-1 : ℚ) ^ b) * Polynomial.X ^ b *
              Polynomial.C (((2 * r - 1).choose b : ℚ)) =
              (Polynomial.C ((-1 : ℚ) ^ b) * Polynomial.C (((2 * r - 1).choose b : ℚ))) *
                Polynomial.X ^ b := by ring
          _ = _ := by rw [← map_mul]
      rw [heq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hbk : b = k
      · subst hbk; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hbk),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hbk)]
    rw [hsub, Commute.add_pow (Commute.one_right _), Polynomial.finsetSum_coeff]; simp_rw [hterm_b]
    by_cases hk : k ≤ 2 * r - 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hne; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      exact Finset.sum_eq_zero fun b hb ↦
        ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hb; omega)
  rcases r with _ | k
  · omega
  · have hmul : ((1 + Polynomial.X : Polynomial ℚ) *
        (1 - Polynomial.X) ^ (2 * (k + 1) - 1)).coeff (k + 1) =
        ((1 - Polynomial.X : Polynomial ℚ) ^ (2 * (k + 1) - 1)).coeff (k + 1) +
          ((1 - Polynomial.X : Polynomial ℚ) ^ (2 * (k + 1) - 1)).coeff k := by
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]
    have h1 : 2 * (k + 1) - 1 - k = k + 1 := by omega
    have hsymm : (2 * (k + 1) - 1).choose (k + 1) = (2 * (k + 1) - 1).choose k := by
      simpa [h1] using (Nat.choose_symm (by omega : k ≤ 2 * (k + 1) - 1))
    rw [hmul, hexp (k + 1), hexp k, hsymm, pow_succ]; ring

private theorem coeff_dualSeriesB_mul_shadowTermPoly {m d i : ℕ} (hd : d ≤ m / 4)
    (hi : i ≤ m / 4) :
    coeff (m / 4 - d) (dualSeriesB m d * (shadowTermPoly m i : ℚ⟦X⟧)) =
      if i = d then 1 else 0 := by
  have hpow2 : (2 : ℚ) ^ (6 * (d : ℤ) - 2 * (m : ℤ)) * (2 : ℚ) ^ (2 * m - 6 * i) =
      (2 : ℚ) ^ (6 * ((d : ℤ) - (i : ℤ))) := by
    rw [← zpow_natCast (2 : ℚ) (2 * m - 6 * i), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 1; omega
  have hcoe : (shadowTermPoly m i : ℚ⟦X⟧) = C ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 6 * i)) *
      X ^ (m / 4 - i) * (↑(unitOneSub ^ (2 * (i : ℤ))) : ℚ⟦X⟧) := by
    rw [show (2 * (i : ℤ)) = ((2 * i : ℕ) : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val,
      val_unitOneSub]
    simp only [shadowTermPoly, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
  rw [hcoe]; have hprod : dualSeriesB m d * (C ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 6 * i)) *
        X ^ (m / 4 - i) * (↑(unitOneSub ^ (2 * (i : ℤ))) : ℚ⟦X⟧)) =
      C ((-1 : ℚ) ^ (d + i) * (2 : ℚ) ^ (6 * ((d : ℤ) - (i : ℤ)))) * (X ^ (m / 4 - i) * ((1 + X) *
          (↑(unitOneSub ^ (2 * (i : ℤ) - (2 * (d : ℤ) + 1))) : ℚ⟦X⟧))) := by
    have hsc : C ((-1 : ℚ) ^ d * (2 : ℚ) ^ (6 * (d : ℤ) - 2 * (m : ℤ))) *
        C ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 6 * i)) =
        C ((-1 : ℚ) ^ (d + i) * (2 : ℚ) ^ (6 * ((d : ℤ) - (i : ℤ)))) := by
      rw [← map_mul]; congr 1; rw [pow_add]
      linear_combination ((-1 : ℚ) ^ d * (-1 : ℚ) ^ i) * hpow2
    have he : -(2 * (d : ℤ) + 1) + 2 * (i : ℤ) = 2 * (i : ℤ) - (2 * (d : ℤ) + 1) := by ring
    calc dualSeriesB m d * _ = (C ((-1 : ℚ) ^ d * (2 : ℚ) ^ (6 * (d : ℤ) - 2 * (m : ℤ))) *
          C ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 6 * i))) * (X ^ (m / 4 - i) * ((1 + X) *
          ((↑(unitOneSub ^ (-(2 * (d : ℤ) + 1))) : ℚ⟦X⟧) *
            (↑(unitOneSub ^ (2 * (i : ℤ))) : ℚ⟦X⟧)))) := by dsimp only [dualSeriesB]; ring
      _ = _ := by rw [hsc, ← Units.val_mul, ← zpow_add, he]
  rw [hprod, coeff_C_mul, coeff_X_pow_mul']
  rcases lt_trichotomy i d with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ m / 4 - i ≤ m / 4 - d)),
      mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)]
  · simp only [le_refl, ↓reduceIte, Nat.sub_self, sub_self, mul_zero]
    have hexp : 2 * (i : ℤ) - (2 * (i : ℤ) + 1) = -1 := by omega
    have hc : coeff 0 ((1 + X) * (↑(unitOneSub ^ (-1 : ℤ)) : ℚ⟦X⟧)) = 1 := by
      rw [zpow_neg_one, val_inv_unitOneSub, coeff_zero_eq_constantCoeff_apply, map_mul,
        map_add, constantCoeff_one, constantCoeff_X, add_zero, one_mul, constantCoeff_mk]; rfl
    have hsign : (-1 : ℚ) ^ (i + i) * (2 : ℚ) ^ (0 : ℤ) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, zpow_zero, mul_one]
    rw [hexp, hc, hsign, mul_one]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m / 4 - i ≤ m / 4 - d) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne')]
    have hsub1 : m / 4 - d - (m / 4 - i) = i - d := by omega
    have hsub2 : 2 * (i : ℤ) - (2 * (d : ℤ) + 1) = ((2 * (i - d) - 1 : ℕ) : ℤ) := by omega
    rw [hsub1, hsub2, zpow_natCast, Units.val_pow_eq_pow_val, val_unitOneSub]
    have hpoly : ((1 + X : ℚ⟦X⟧) * (1 - X) ^ (2 * (i - d) - 1)) =
        (((1 + Polynomial.X : Polynomial ℚ) *
          (1 - Polynomial.X) ^ (2 * (i - d) - 1) : Polynomial ℚ) : ℚ⟦X⟧) := by simp
    rw [hpoly, Polynomial.coeff_coe, poly_coeff_one_add_mul_one_sub_pow_eq_zero (by omega),
      mul_zero]

private theorem coeff_mk_one_pow_pos (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    1 ≤ coeff n ((mk 1 : ℚ⟦X⟧) ^ k) := by
  induction k generalizing n with
  | zero => exact absurd hk (by omega)
  | succ k ih => cases k with
    | zero => simp
    | succ k =>
      have hnn : ∀ j, 0 ≤ coeff j ((mk 1 : ℚ⟦X⟧) ^ (k + 1)) := fun j ↦ by
        have := ih (by omega) j; linarith
      rw [pow_succ, coeff_mul]; have hmem : (n, 0) ∈ Finset.antidiagonal n := by simp
      have h0 : coeff 0 (mk 1 : ℚ⟦X⟧) = 1 := by simp
      have hle := le_sum_of_mem_of_nonneg (Finset.antidiagonal n)
        (fun p ↦ coeff p.1 ((mk 1 : ℚ⟦X⟧) ^ (k + 1)) * coeff p.2 (mk 1 : ℚ⟦X⟧))
        (fun p _ ↦ mul_nonneg (hnn p.1) (by simp)) hmem
      dsimp only at hle; rw [h0, mul_one] at hle; exact (ih (by omega) n).trans hle

private theorem coeff_dualSeriesB_pos_of_even {m d : ℕ} (heven : Even d) (n : ℕ) :
    0 < coeff n (dualSeriesB m d) := by
  have hunit : ((↑(unitOneSub ^ (-(2 * (d : ℤ) + 1))) : ℚ⟦X⟧)) = (mk 1 : ℚ⟦X⟧) ^ (2 * d + 1) := by
    rw [show -(2 * (d : ℤ) + 1) = -((2 * d + 1 : ℕ) : ℤ) by omega,
      unit_zpow_neg_nat, val_inv_unitOneSub]
  dsimp only [dualSeriesB]; rw [heven.neg_one_pow, one_mul, mul_assoc, coeff_C_mul, hunit]
  refine mul_pos (zpow_pos (by norm_num : (0 : ℚ) < 2) _) ?_
  cases n with
  | zero =>
    have h0 := coeff_mk_one_pow_pos (2 * d + 1) (by omega) 0
    have ha0 : Finset.antidiagonal 0 = {(0, 0)} := rfl; rw [coeff_mul, ha0, Finset.sum_singleton]
    have hc0 : coeff 0 (1 + X : ℚ⟦X⟧) = 1 := by simp
    rw [hc0, one_mul]; linarith
  | succ n =>
    rw [add_mul, one_mul, map_add, coeff_succ_X_mul]
    have h1 := coeff_mk_one_pow_pos (2 * d + 1) (by omega) (n + 1)
    have h2 := coeff_mk_one_pow_pos (2 * d + 1) (by omega) n; linarith

private theorem coeff_mul_coe_eq_sum_range (f : ℚ⟦X⟧) (P : Polynomial ℚ) (d : ℕ) :
    coeff d (f * (P : ℚ⟦X⟧)) = ∑ w ∈ Finset.range (d + 1), coeff (d - w) f * P.coeff w := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a f * coeff b ↑P)]
  refine (Finset.sum_flip (n := d) (fun w ↦ coeff w f * coeff (d - w) (P : ℚ⟦X⟧))).symm.trans ?_
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)), Polynomial.coeff_coe]

private theorem coe_finset_sum_poly {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) :
    ((∑ i ∈ s, f i : Polynomial ℚ) : ℚ⟦X⟧) = ∑ i ∈ s, ((f i : Polynomial ℚ) : ℚ⟦X⟧) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s
end ShadowEngine

section GleasonPolyEngine
open Polynomial (C X)
private theorem eval_zero_eq_coeff_zero (p : Polynomial ℚ) : p.eval 0 = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.eval_add, Polynomial.coeff_add, ihp, ihq]
  | monomial n a =>
    rcases n with _ | n
    · simp
    · simp [zero_pow (Nat.succ_ne_zero n)]

private theorem eval_finset_sum_poly {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (x : ℚ) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private noncomputable def homogEval (U V : Polynomial ℚ) (m : ℕ) (P : Polynomial ℚ) :
    Polynomial ℚ := ∑ w ∈ Finset.range (m + 1), C (P.coeff w) * U ^ (m - w) * V ^ w

private theorem homogEval_add (U V : Polynomial ℚ) (m : ℕ) (P Q : Polynomial ℚ) :
    homogEval U V m (P + Q) = homogEval U V m P + homogEval U V m Q := by
  simp only [homogEval, Polynomial.coeff_add, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem homogEval_sub (U V : Polynomial ℚ) (m : ℕ) (P Q : Polynomial ℚ) :
    homogEval U V m (P - Q) = homogEval U V m P - homogEval U V m Q := by
  simp only [homogEval, Polynomial.coeff_sub, map_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem homogEval_C_mul (U V : Polynomial ℚ) (m : ℕ) (a : ℚ) (P : Polynomial ℚ) :
    homogEval U V m (C a * P) = C a * homogEval U V m P := by
  simp only [homogEval, Polynomial.coeff_C_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem homogEval_sum {α : Type*} (s : Finset α) (U V : Polynomial ℚ) (m : ℕ)
    (f : α → Polynomial ℚ) :
    homogEval U V m (∑ i ∈ s, f i) = ∑ i ∈ s, homogEval U V m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogEval]
  | insert a s ha ih => rw [Finset.sum_insert ha, homogEval_add, ih, Finset.sum_insert ha]

private theorem coeff_mul_eq_zero_of_gt {P Q : Polynomial ℚ} {m₁ m₂ : ℕ}
    (hP : ∀ w, m₁ < w → P.coeff w = 0) (hQ : ∀ w, m₂ < w → Q.coeff w = 0) :
    ∀ w, m₁ + m₂ < w → (P * Q).coeff w = 0 := by
  intro w hw; rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun (ab : ℕ × ℕ) hab ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases h1 : m₁ < ab.1
  · rw [hP ab.1 h1, zero_mul]
  · rw [hQ ab.2 (by omega), mul_zero]

private theorem coeff_pow_eq_zero_of_gt {P : Polynomial ℚ} {m : ℕ}
    (hP : ∀ w, m < w → P.coeff w = 0) (k : ℕ) : ∀ w, m * k < w → (P ^ k).coeff w = 0 := by
  induction k with
  | zero => intro w hw; rw [pow_zero, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
  | succ k ih =>
    intro w hw; rw [pow_succ]
    exact coeff_mul_eq_zero_of_gt ih hP w (by rw [Nat.mul_succ] at hw; exact hw)

private theorem homogEval_mul (U V : Polynomial ℚ) {m₁ m₂ : ℕ} {P Q : Polynomial ℚ}
    (hP : ∀ w, m₁ < w → P.coeff w = 0) (hQ : ∀ w, m₂ < w → Q.coeff w = 0) :
    homogEval U V (m₁ + m₂) (P * Q) = homogEval U V m₁ P * homogEval U V m₂ Q := by
  symm
  rw [homogEval, homogEval, Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ ab ∈ Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1),
      (C (P.coeff ab.1) * U ^ (m₁ - ab.1) * V ^ ab.1) *
        (C (Q.coeff ab.2) * U ^ (m₂ - ab.2) * V ^ ab.2) =
      C (P.coeff ab.1 * Q.coeff ab.2) * U ^ (m₁ + m₂ - (ab.1 + ab.2)) * V ^ (ab.1 + ab.2) := by
    intro ab hab; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
    have hle1 : ab.1 ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
    have hle2 : ab.2 ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
    have hexp : (m₁ - ab.1) + (m₂ - ab.2) = m₁ + m₂ - (ab.1 + ab.2) := by omega
    rw [map_mul]
    calc _ = C (P.coeff ab.1) * C (Q.coeff ab.2) *
          (U ^ (m₁ - ab.1) * U ^ (m₂ - ab.2)) * (V ^ ab.1 * V ^ ab.2) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, hexp]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_fiberwise_of_maps_to (g := fun ab : ℕ × ℕ ↦ ab.1 + ab.2)
      (t := Finset.range (m₁ + m₂ + 1)) (fun ab hab ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
        rw [Finset.mem_range] at h1 h2 ⊢; omega), homogEval]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hfib : ∑ x ∈ (Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)).filter
        (fun ab : ℕ × ℕ ↦ ab.1 + ab.2 = w),
        C (P.coeff x.1 * Q.coeff x.2) * U ^ (m₁ + m₂ - (x.1 + x.2)) * V ^ (x.1 + x.2) =
      (∑ x ∈ (Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)).filter
        (fun ab : ℕ × ℕ ↦ ab.1 + ab.2 = w),
        C (P.coeff x.1 * Q.coeff x.2)) * U ^ (m₁ + m₂ - w) * V ^ w := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  have hsum_eq : (∑ x ∈ (Finset.range (m₁ + 1) ×ˢ Finset.range (m₂ + 1)).filter
        (fun ab : ℕ × ℕ ↦ ab.1 + ab.2 = w), P.coeff x.1 * Q.coeff x.2) = (P * Q).coeff w := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_subset (fun ab hab ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hab).2)
      fun ab hab hnot ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
    by_cases h1 : ab.1 < m₁ + 1
    · rw [hQ ab.2 (by omega), mul_zero]
    · rw [hP ab.1 (by omega), zero_mul]
  rw [hfib, ← map_sum, hsum_eq]

private theorem homogEval_pow (U V : Polynomial ℚ) {m : ℕ} {P : Polynomial ℚ}
    (hP : ∀ w, m < w → P.coeff w = 0) (k : ℕ) :
    homogEval U V (m * k) (P ^ k) = (homogEval U V m P) ^ k := by
  induction k with
  | zero => simp [homogEval]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ, pow_succ, homogEval_mul U V (coeff_pow_eq_zero_of_gt hP k) hP, ih]

private theorem coeff_one_add_X_gt :
    ∀ w, 1 < w → (1 + X : Polynomial ℚ).coeff w = 0 := fun w hw ↦ by
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

private theorem coeff_xi_gt3 : ∀ w, 3 < w → (X * (1 - X) ^ 2 : Polynomial ℚ).coeff w = 0 := by
  intro w hw; rw [show (X * (1 - X) ^ 2 : Polynomial ℚ) = X - 2 * X ^ 2 + X ^ 3 by ring]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega)]; norm_num

private theorem coeff_xi_gt : ∀ w, 4 < w → (X * (1 - X) ^ 2 : Polynomial ℚ).coeff w = 0 :=
  fun w hw ↦ coeff_xi_gt3 w (by omega)

private theorem homogEval_mw_one_add_X : homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) 1 (1 + X) =
      2 * (1 + X ^ 2) := by
  simp only [homogEval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]; norm_num; ring

private theorem homogEval_mw_xi : homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) 4 (X * (1 - X) ^ 2) =
      16 * (X ^ 2 * (1 - X ^ 2) ^ 2) := by
  rw [show (X * (1 - X) ^ 2 : Polynomial ℚ) = X - 2 * X ^ 2 + X ^ 3 by ring]
  simp only [homogEval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num; simp only [map_ofNat]; ring

private theorem homogEval_shadow_one_add_X : homogEval ((1 + X) ^ 2) (-(1 - X) ^ 2) 1 (1 + X) =
      4 * X := by
  simp only [homogEval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]; norm_num; ring

private theorem homogEval_shadow_xi : homogEval ((1 + X) ^ 2) (-(1 - X) ^ 2) 4 (X * (1 - X) ^ 2) =
      -4 * (1 - X ^ 4) ^ 2 := by
  rw [show (X * (1 - X) ^ 2 : Polynomial ℚ) = X - 2 * X ^ 2 + X ^ 3 by ring]
  simp only [homogEval, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num; simp only [map_ofNat]; ring

private theorem gleason_decomposition (m : ℕ) : ∀ P : Polynomial ℚ, (∀ w, m < w → P.coeff w = 0) →
      homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) m P = (2 : Polynomial ℚ) ^ m * P.comp (X ^ 2) →
      ∃ c : ℕ → ℚ, P = ∑ i ∈ Finset.range (m / 4 + 1), C (c i) * gleasonTermPoly m i := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro P hP hmw
    by_cases hm0 : m = 0
    · subst hm0; refine ⟨fun _ ↦ P.coeff 0, ?_⟩
      simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton,
        gleasonTermPoly, mul_zero, Nat.sub_zero, pow_zero, mul_one]
      ext w; rcases w with _ | w
      · simp
      · rw [hP (w + 1) (by omega), Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero w)]
    · set c₀ : ℚ := P.coeff 0
      set Q : Polynomial ℚ := P - C c₀ * (1 + X) ^ m
      have h1m_deg : ∀ w, m < w → ((1 + X : Polynomial ℚ) ^ m).coeff w = 0 := by
        simpa using coeff_pow_eq_zero_of_gt coeff_one_add_X_gt m
      have hQ_deg : ∀ w, m < w → Q.coeff w = 0 := fun w hw ↦ by simp [Q, hP w hw, h1m_deg w hw]
      have h1m_mw : homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) m ((1 + X) ^ m) =
          (2 : Polynomial ℚ) ^ m * ((1 + X) ^ m).comp (X ^ 2) := by
        have hp := homogEval_pow ((1 + X) ^ 2) ((1 - X) ^ 2) coeff_one_add_X_gt m
        rw [one_mul, homogEval_mw_one_add_X, mul_pow] at hp
        rw [hp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
      have hQ_mw : homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) m Q =
          (2 : Polynomial ℚ) ^ m * Q.comp (X ^ 2) := by
        rw [homogEval_sub, homogEval_C_mul, hmw, h1m_mw, Polynomial.sub_comp,
          Polynomial.C_mul_comp]; ring
      have hQ0 : Q.coeff 0 = 0 := by
        rw [← eval_zero_eq_coeff_zero]; simp [Q, c₀, eval_zero_eq_coeff_zero]
      have hdvd_mw : (1 - X : Polynomial ℚ) ^ 2 ∣ homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) m Q := by
        rw [homogEval]; refine Finset.dvd_sum fun w _ ↦ ?_
        rcases w with _ | w
        · simp [hQ0]
        · refine ⟨C (Q.coeff (w + 1)) * ((1 + X) ^ 2) ^ (m - (w + 1)) *
            ((1 - X) ^ 2) ^ w, ?_⟩; rw [pow_succ]; ring
      rw [hQ_mw] at hdvd_mw; obtain ⟨R₀, hR₀⟩ := hdvd_mw
      set R : Polynomial ℚ := C (((2 : ℚ) ^ m)⁻¹) * R₀
      have hQ_comp_sq : Q.comp (X ^ 2) = (1 - X) ^ 2 * R := by
        have h2 : (C (((2 : ℚ) ^ m)⁻¹) : Polynomial ℚ) * (2 : Polynomial ℚ) ^ m = 1 := by
          rw [show (2 : Polynomial ℚ) ^ m = C ((2 : ℚ) ^ m) by rw [map_pow, map_ofNat],
            ← map_mul, inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), map_one]
        have hmul : C (((2 : ℚ) ^ m)⁻¹) * ((2 : Polynomial ℚ) ^ m * Q.comp (X ^ 2)) =
            Q.comp (X ^ 2) := by rw [← mul_assoc, h2, one_mul]
        rw [← hmul, hR₀]; dsimp only [R]; ring
      have hQ_eval1 : Q.eval 1 = 0 := by
        simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval 1) hQ_comp_sq
      obtain ⟨Q₁', hQ₁'⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_eval1; set Q₁ : Polynomial ℚ := -Q₁'
      have hQ₁ : Q = (1 - X) * Q₁ := by dsimp only [Q₁]; rw [hQ₁', map_one]; ring
      have h1X_ne : (1 - X : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h0; norm_num at hc
      have hQ₁_rel : (1 + X) * Q₁.comp (X ^ 2) = (1 - X) * R := by
        apply mul_left_cancel₀ h1X_ne
        calc (1 - X) * ((1 + X) * Q₁.comp (X ^ 2)) = (1 - X ^ 2) * Q₁.comp (X ^ 2) := by ring
          _ = Q.comp (X ^ 2) := by
            rw [hQ₁, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
              Polynomial.X_comp]
          _ = (1 - X) * ((1 - X) * R) := by rw [hQ_comp_sq]; ring
      have hQ₁_eval1 : Q₁.eval 1 = 0 := by
        have hev := congrArg (Polynomial.eval 1) hQ₁_rel
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
          one_pow, sub_self, zero_mul] at hev; linarith
      obtain ⟨Q₂', hQ₂'⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁_eval1; set Q₂ : Polynomial ℚ := -Q₂'
      have hQ₂ : Q = (1 - X) ^ 2 * Q₂ := by
        rw [hQ₁]; dsimp only [Q₂]; rw [hQ₂', map_one]; ring
      have hQ₂0 : Q₂.coeff 0 = 0 := by
        have hev := congrArg (Polynomial.eval 0) hQ₂
        rw [eval_zero_eq_coeff_zero, hQ0, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow,
          one_mul, eval_zero_eq_coeff_zero] at hev; exact hev.symm
      obtain ⟨H, hH⟩ := Polynomial.X_dvd_iff.mpr hQ₂0
      have hQH : Q = X * (1 - X) ^ 2 * H := by rw [hQ₂, hH]; ring
      have hQm : Q.coeff m = 0 := by
        have hev := congrArg (Polynomial.eval (-1)) hQ_mw
        have hrhs : Polynomial.eval (-1) ((2 : Polynomial ℚ) ^ m * Q.comp (X ^ 2)) = 0 := by
          rw [hQH, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
          simp [Polynomial.eval_comp]
        have hlhs : Polynomial.eval (-1) (homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) m Q) =
            Q.coeff m * (4 : ℚ) ^ m := by
          rw [homogEval, eval_finset_sum_poly, Finset.sum_eq_single m]
          · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
            norm_num
          · intro w hw _
            have hpos : m - w ≠ 0 := by have := Finset.mem_range.mp hw; omega
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
            norm_num [zero_pow hpos]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hlhs, hrhs] at hev
        exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero m (by norm_num))
      have hQ_deg1 : ∀ w, m - 1 < w → Q.coeff w = 0 := fun w hw ↦ by
        by_cases hwm : w = m
        · subst hwm; exact hQm
        · exact hQ_deg w (by omega)
      have hxi_monic : (X * (1 - X) ^ 2 : Polynomial ℚ).Monic := by
        rw [show (X * (1 - X) ^ 2 : Polynomial ℚ) = X * (X - C 1) ^ 2 by rw [map_one]; ring]
        exact Polynomial.monic_X.mul ((Polynomial.monic_X_sub_C 1).pow 2)
      have hxi_ndeg : (X * (1 - X) ^ 2 : Polynomial ℚ).natDegree = 3 := by
        apply le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr coeff_xi_gt3)
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [show (X * (1 - X) ^ 2 : Polynomial ℚ) = X - 2 * X ^ 2 + X ^ 3 by ring]
        simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
      by_cases hm4 : m < 4
      · have hH0 : H = 0 := by
          by_contra hH0
          have hnd : Q.natDegree = 3 + H.natDegree := by
            rw [hQH, hxi_monic.natDegree_mul' hH0, hxi_ndeg]
          have hlc : Q.coeff (3 + H.natDegree) ≠ 0 := by
            rw [← hnd]; exact Polynomial.leadingCoeff_ne_zero.mpr
              (by rw [hQH]; exact mul_ne_zero hxi_monic.ne_zero hH0)
          exact hlc (hQ_deg1 (3 + H.natDegree) (by omega))
        refine ⟨fun _ ↦ c₀, ?_⟩
        have hP_eq : P = C c₀ * (1 + X) ^ m :=
          sub_eq_zero.mp (show Q = 0 by rw [hQH, hH0, mul_zero])
        rw [show m / 4 = 0 by omega, zero_add, Finset.range_one, Finset.sum_singleton,
          gleasonTermPoly]; simpa using hP_eq
      · push Not at hm4
        have hH_deg : ∀ w, m - 4 < w → H.coeff w = 0 := by
          intro w hw; by_contra hne; have hH0 : H ≠ 0 := fun h0 ↦ hne (by simp [h0])
          have hle : w ≤ H.natDegree := Polynomial.le_natDegree_of_ne_zero hne
          have hnd : Q.natDegree = 3 + H.natDegree := by
            rw [hQH, hxi_monic.natDegree_mul' hH0, hxi_ndeg]
          have hlc : Q.coeff (3 + H.natDegree) ≠ 0 := by
            rw [← hnd]; exact Polynomial.leadingCoeff_ne_zero.mpr
              (by rw [hQH]; exact mul_ne_zero hxi_monic.ne_zero hH0)
          exact hlc (hQ_deg1 (3 + H.natDegree) (by omega))
        have hH_mw : homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) (m - 4) H =
            (2 : Polynomial ℚ) ^ (m - 4) * H.comp (X ^ 2) := by
          have hsplit : m = 4 + (m - 4) := by omega
          have hmul_mw := homogEval_mul ((1 + X) ^ 2) ((1 - X) ^ 2) coeff_xi_gt hH_deg
          rw [← hsplit, ← hQH, hQ_mw, homogEval_mw_xi] at hmul_mw; have hcomp : Q.comp (X ^ 2) =
              (X ^ 2 * (1 - X ^ 2) ^ 2) * H.comp (X ^ 2) := by
            rw [hQH, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp,
              Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
          have h2pow : (2 : Polynomial ℚ) ^ m = 16 * (2 : Polynomial ℚ) ^ (m - 4) := by
            conv_lhs => rw [hsplit, pow_add]
            norm_num
          rw [hcomp, h2pow] at hmul_mw; have hfactor_ne : (16 * (X ^ 2 * (1 - X ^ 2) ^ 2) :
              Polynomial ℚ) ≠ 0 := fun h0 ↦ by
            have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h0
            rw [show (16 * (X ^ 2 * (1 - X ^ 2) ^ 2) : Polynomial ℚ) =
              16 * X ^ 2 - 32 * X ^ 4 + 16 * X ^ 6 by ring] at hc
            simp [Polynomial.coeff_X_pow] at hc
          apply mul_left_cancel₀ hfactor_ne; linear_combination -hmul_mw
        obtain ⟨c', hc'⟩ := ih (m - 4) (by omega) H hH_deg hH_mw
        let c : ℕ → ℚ := fun i ↦ if i = 0 then c₀ else c' (i - 1)
        refine ⟨c, ?_⟩
        have hP_eq : P = Q + C c₀ * (1 + X) ^ m := by simp [Q]
        have hc0_eq : C (c 0) * gleasonTermPoly m 0 =
            C c₀ * (1 + X) ^ m := by simp [c, gleasonTermPoly]
        have hsum_eq : ∑ j ∈ Finset.range ((m - 4) / 4 + 1),
              C (c (j + 1)) * gleasonTermPoly m (j + 1) =
            X * (1 - X) ^ 2 * ∑ j ∈ Finset.range ((m - 4) / 4 + 1),
                C (c' j) * gleasonTermPoly (m - 4) j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcj : c (j + 1) = c' j :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j))
          rw [hcj, gleasonTermPoly, gleasonTermPoly, show m - 4 - 4 * j = m - 4 * (j + 1) by omega,
            pow_succ]; ring
        rw [show m / 4 = (m - 4) / 4 + 1 by omega,
          Finset.sum_range_succ' (fun i ↦ C (c i) * gleasonTermPoly m i),
          hsum_eq, hc0_eq, hP_eq, hQH, hc']
end GleasonPolyEngine
section CodeShadowPolyEngine
open Polynomial (X)
private theorem sum_range_two_mul_add_one_of_odd_eq_zero {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : ℕ → M) (hodd : ∀ j, Odd j → f j = 0) :
    ∑ j ∈ Finset.range (2 * m + 1), f j = ∑ w ∈ Finset.range (m + 1), f (2 * w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hodd (2 * m + 1) ⟨m, rfl⟩, add_zero,
      Finset.sum_range_succ (n := m + 1), Nat.mul_succ]

private theorem aeval_weightEnumerator_of_even {ι : Type*} [Fintype ι]
    {D : Set (ι → ZMod 2)} {m : ℕ} (hm : Fintype.card ι = 2 * m)
    (hD : ∀ x ∈ D, Even (hammingNorm x)) (x y : Polynomial ℚ) :
    MvPolynomial.aeval ![x, y] D.weightEnumerator = ∑ w ∈ Finset.range (m + 1),
        Polynomial.C (D.weightDistribution (2 * w) : ℚ) * (x ^ 2) ^ (m - w) * (y ^ 2) ^ w := by
  rw [Set.weightEnumerator_def, hm, map_sum]
  have hodd : ∀ j, Odd j → MvPolynomial.aeval ![x, y] (MvPolynomial.C (D.weightDistribution j : ℤ) *
      MvPolynomial.X 0 ^ (2 * m - j) * MvPolynomial.X 1 ^ j) = 0 := by
    intro j hj; have h0 : D.weightDistribution j = 0 := by
      by_contra hne
      obtain ⟨c, hc, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite D)).mp hne
      exact (Nat.not_odd_iff_even.mpr (hD c hc)) (hwt ▸ hj)
    simp [h0]
  rw [sum_range_two_mul_add_one_of_odd_eq_zero m _ hodd]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, show 2 * m - 2 * w = 2 * (m - w) by omega, pow_mul]; congr 2

private noncomputable def halfWeightPoly {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) : Polynomial ℚ := ∑ w ∈ Finset.range (Fintype.card ι / 2 + 1),
    Polynomial.C (((C : Set (ι → ZMod 2)).weightDistribution (2 * w) : ℕ) : ℚ) * X ^ w

private theorem coeff_halfWeightPoly {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (w : ℕ) :
    (halfWeightPoly C).coeff w = ((C : Set (ι → ZMod 2)).weightDistribution (2 * w) : ℚ) := by
  have hdim := hC.two_mul_finrank_eq_card; rw [halfWeightPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hw : w ≤ Fintype.card ι / 2
  · rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Set.weightDistribution_eq_zero_of_card_lt (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun b hb ↦
      ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hb; omega)

private noncomputable def halfWtLinearMap {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (hSO : C.IsSelfOrthogonal) : C →ₗ[ZMod 2] ZMod 2 where
  toFun x := ((hammingNorm x.val / 2 : ℕ) : ZMod 2)
  map_add' x y := by
    have hev := TauCeti.BinaryCode.isEven_iff.mp (TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hSO)
    obtain ⟨kx, hkx⟩ := hev x.val x.property; obtain ⟨ky, hky⟩ := hev y.val y.property
    obtain ⟨kxy, hkxy⟩ := hev (x.val + y.val) (C.add_mem x.property y.property)
    have hdot := Submodule.isSelfOrthogonal_iff.mp hSO x.val x.property y.val y.property
    rw [TauCeti.dotProduct_eq_card_support_inter, ZMod.natCast_eq_zero_iff_even] at hdot
    obtain ⟨ki, hki⟩ := hdot
    have hsum := TauCeti.hammingNorm_add_add_two_mul_card_support_inter x.val y.val
    have hdiv : hammingNorm (x.val + y.val) / 2 + 2 * ki =
        hammingNorm x.val / 2 + hammingNorm y.val / 2 := by omega
    have hcast := congrArg (Nat.cast : ℕ → ZMod 2) hdiv; push_cast at hcast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero] at hcast; exact hcast
  map_smul' a x := by
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl
    · rw [Submodule.coe_smul_of_tower, zero_smul, hammingNorm_zero]; simp
    · rw [Submodule.coe_smul_of_tower, one_smul]; simp

private noncomputable def doublyEvenSub {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (hSO : C.IsSelfOrthogonal) : LinearCode (ZMod 2) ι :=
  (LinearMap.ker (halfWtLinearMap C hSO)).map C.subtype

private theorem mem_doublyEvenSub {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}
    (hSO : C.IsSelfOrthogonal) {x : ι → ZMod 2} :
    x ∈ doublyEvenSub C hSO ↔ x ∈ C ∧ 4 ∣ hammingNorm x := by
  rw [doublyEvenSub, Submodule.mem_map]; constructor
  · rintro ⟨⟨y, hy⟩, hker, rfl⟩
    rw [LinearMap.mem_ker, halfWtLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      ZMod.natCast_eq_zero_iff_even] at hker
    simp only [Submodule.coe_subtype] at hker ⊢; obtain ⟨m, hm⟩ := TauCeti.BinaryCode.isEven_iff.mp
      (TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hSO) y hy
    obtain ⟨q, hq⟩ := hker; exact ⟨hy, ⟨q, by omega⟩⟩
  · rintro ⟨hx, q, hq⟩; refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker, halfWtLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      ZMod.natCast_eq_zero_iff_even]
    change Even (hammingNorm x / 2); exact ⟨q, by omega⟩

private noncomputable def shadowSet {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    (hC : C.IsSelfDual) : Set (ι → ZMod 2) :=
  by classical exact if TauCeti.BinaryCode.IsDoublyEven C then (C : Set (ι → ZMod 2))
    else ((doublyEvenSub C hC.isSelfOrthogonal).euclideanDual : Set (ι → ZMod 2)) \
      (C : Set (ι → ZMod 2))

private theorem aeval_one_X_eq_map_weightPolynomial {ι : Type*} [Fintype ι]
    (D : Set (ι → ZMod 2)) :
    MvPolynomial.aeval ![1, X] D.weightEnumerator =
      Polynomial.map (Int.castRingHom ℚ) D.weightPolynomial := by
  rw [Set.weightEnumerator_def, Set.weightPolynomial_def, map_sum, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [← Polynomial.C_mul_X_pow_eq_monomial]

private theorem eval_macWilliams_poly {p p' : MvPolynomial (Fin 2) ℤ} {m : ℕ}
    (h : (m : MvPolynomial (Fin 2) ℤ) * p' = MvPolynomial.aeval
        ![MvPolynomial.X 0 + (Nat.card (ZMod 2) - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1] p) :
    (m : Polynomial ℚ) * MvPolynomial.aeval ![1, X] p' = MvPolynomial.aeval ![1 + X, 1 - X] p := by
  have hvec : (fun i ↦ MvPolynomial.aeval (![1, X] : Fin 2 → Polynomial ℚ)
      (![MvPolynomial.X 0 + (Nat.card (ZMod 2) - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] i)) = ![1 + X, 1 - X] := by
    funext i; rw [Nat.card_zmod]; norm_num; fin_cases i <;> simp
  have heval := congrArg (MvPolynomial.aeval (![1, X] : Fin 2 → Polynomial ℚ)) h
  simpa only [map_mul, map_natCast, MvPolynomial.comp_aeval_apply, hvec] using heval

private theorem code_and_shadow_identities {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) :
    let m := Fintype.card ι / 2
    let P := halfWeightPoly C
    homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) m P = (2 : Polynomial ℚ) ^ m * P.comp (X ^ 2) ∧
      (2 : Polynomial ℚ) ^ m *
          Polynomial.map (Int.castRingHom ℚ) (shadowSet C hC).weightPolynomial =
        homogEval ((1 + X) ^ 2) (-(1 - X) ^ 2) m P := by
  classical
  intro m P; have hdim := hC.two_mul_finrank_eq_card; have hm : Fintype.card ι = 2 * m := by omega
  have hrank : Module.finrank (ZMod 2) C = m := by omega
  have hC_even : ∀ x ∈ (C : Set (ι → ZMod 2)), Even (hammingNorm x) :=
    fun x hx ↦ TauCeti.BinaryCode.isEven_iff.mp
      (TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hC.isSelfOrthogonal) x hx
  have hcardC : (Nat.card C : Polynomial ℚ) = (2 : Polynomial ℚ) ^ m := by
    rw [hC.natCard_eq, Nat.card_zmod, Nat.cast_pow, Nat.cast_ofNat]
  have haeval_comp : MvPolynomial.aeval ![1, X]
      (C : Set (ι → ZMod 2)).weightEnumerator = P.comp (X ^ 2) := by
    rw [aeval_weightEnumerator_of_even hm hC_even]; dsimp only [P, halfWeightPoly]
    rw [Polynomial.sum_comp]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [Polynomial.mul_comp, Polynomial.pow_comp]
  have haeval_mw : MvPolynomial.aeval ![1 + X, 1 - X] (C : Set (ι → ZMod 2)).weightEnumerator =
      homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) m P := by
    rw [aeval_weightEnumerator_of_even hm hC_even, homogEval]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [coeff_halfWeightPoly hC w]
  have hmwC := eval_macWilliams_poly (Submodule.natCard_mul_weightEnumerator_of_isSelfDual C hC)
  rw [hcardC, haeval_comp, haeval_mw] at hmwC; refine ⟨hmwC.symm, ?_⟩
  dsimp only [shadowSet]; split_ifs with hDE
  · rw [← aeval_one_X_eq_map_weightPolynomial, haeval_comp, hmwC, homogEval, homogEval]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rcases Nat.even_or_odd w with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show (-(1 - X : Polynomial ℚ) ^ 2) ^ (q + q) =
        ((1 - X) ^ 2) ^ (q + q) by rw [← two_mul, pow_mul, neg_sq, ← pow_mul]]
    · have h0 : (C : Set (ι → ZMod 2)).weightDistribution (2 * (2 * q + 1)) = 0 := by
        by_contra hne
        obtain ⟨x, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
        have h4 := TauCeti.BinaryCode.isDoublyEven_iff.mp hDE x hx; rw [hwt] at h4; omega
      dsimp only [P]; rw [coeff_halfWeightPoly hC, h0]; simp
  · set C₀ := doublyEvenSub C hC.isSelfOrthogonal
    have hC₀_le : C₀ ≤ C := fun x hx ↦ ((mem_doublyEvenSub hC.isSelfOrthogonal).mp hx).1
    have hC_le_dual : C ≤ C₀.euclideanDual :=
      hC.euclideanDual_eq.symm.trans_le (Submodule.euclideanDual_antitone hC₀_le)
    have hsurj : Function.Surjective (halfWtLinearMap C hC.isSelfOrthogonal) := by
      rw [TauCeti.BinaryCode.isDoublyEven_iff] at hDE; push Not at hDE; obtain ⟨x, hx, hx4⟩ := hDE
      have h1 : halfWtLinearMap C hC.isSelfOrthogonal ⟨x, hx⟩ = 1 :=
        ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _) fun hz ↦
          hx4 (((mem_doublyEvenSub hC.isSelfOrthogonal).mp
            (Submodule.mem_map.mpr ⟨⟨x, hx⟩, LinearMap.mem_ker.mpr hz, rfl⟩)).2)
      intro a; rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl
      · exact ⟨0, map_zero _⟩
      · exact ⟨⟨x, hx⟩, h1⟩
    have hrn := (halfWtLinearMap C hC.isSelfOrthogonal).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hrank] at hrn
    have hrank0 : Module.finrank (ZMod 2) C₀ + 1 = m := by
      have hmap : Module.finrank (ZMod 2) C₀ =
          Module.finrank (ZMod 2) (LinearMap.ker (halfWtLinearMap C hC.isSelfOrthogonal)) :=
        Submodule.finrank_map_subtype_eq C (LinearMap.ker (halfWtLinearMap C hC.isSelfOrthogonal))
      omega
    have hcard0 : 2 * (Nat.card C₀ : Polynomial ℚ) = (2 : Polynomial ℚ) ^ m := by
      rw [show Nat.card C₀ = 2 ^ Module.finrank (ZMod 2) C₀ by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod],
        Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', hrank0]
    have hsplit_wt : ∀ j : ℕ, (C₀.euclideanDual : Set (ι → ZMod 2)).weightDistribution j =
        (C : Set (ι → ZMod 2)).weightDistribution j + (((C₀.euclideanDual : Set (ι → ZMod 2)) \
            (C : Set (ι → ZMod 2))).weightDistribution j) := by
      intro j; rw [Set.weightDistribution_eq_card_filter (Set.toFinite _),
        Set.weightDistribution_eq_card_filter (Set.toFinite _),
        Set.weightDistribution_eq_card_filter (Set.toFinite _), ← Finset.card_union_of_disjoint]
      · congr 1; ext y
        simp only [Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset,
          Set.mem_sdiff, SetLike.mem_coe]
        by_cases hyC : y ∈ C
        · exact ⟨fun ⟨_, hwt⟩ ↦ Or.inl ⟨hyC, hwt⟩,
            fun h ↦ h.elim (fun ⟨_, hwt⟩ ↦ ⟨hC_le_dual hyC, hwt⟩)
              (fun ⟨⟨_, hnot⟩, _⟩ ↦ absurd hyC hnot)⟩
        · exact ⟨fun ⟨hyD, hwt⟩ ↦ Or.inr ⟨⟨hyD, hyC⟩, hwt⟩,
            fun h ↦ h.elim (fun ⟨hC', _⟩ ↦ absurd hC' hyC) (fun ⟨⟨hyD, _⟩, hwt⟩ ↦ ⟨hyD, hwt⟩)⟩
      · refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sdiff,
          SetLike.mem_coe] at hy1 hy2; exact hy2.1.2 hy1.1
    have hpoly_sum : MvPolynomial.aeval ![1, X]
        (C₀.euclideanDual : Set (ι → ZMod 2)).weightEnumerator =
        P.comp (X ^ 2) + Polynomial.map (Int.castRingHom ℚ)
          (((C₀.euclideanDual : Set (ι → ZMod 2)) \ (C : Set (ι → ZMod 2))).weightPolynomial) := by
      rw [aeval_one_X_eq_map_weightPolynomial, ← haeval_comp, aeval_one_X_eq_map_weightPolynomial]
      ext j; simp only [Polynomial.coeff_add, Polynomial.coeff_map, Set.coeff_weightPolynomial,
        hsplit_wt j, Nat.cast_add, map_add]
    have h2_C₀ : 2 * MvPolynomial.aeval ![1 + X, 1 - X] (C₀ : Set (ι → ZMod 2)).weightEnumerator =
        homogEval ((1 + X) ^ 2) ((1 - X) ^ 2) m P +
          homogEval ((1 + X) ^ 2) (-(1 - X) ^ 2) m P := by
      rw [aeval_weightEnumerator_of_even hm (fun x hx ↦ hC_even x (hC₀_le hx)), Finset.mul_sum,
        homogEval, homogEval, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [coeff_halfWeightPoly hC w]
      rcases Nat.even_or_odd w with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hwt_eq : (C₀ : Set (ι → ZMod 2)).weightDistribution (2 * (q + q)) =
            (C : Set (ι → ZMod 2)).weightDistribution (2 * (q + q)) := by
          rw [Set.weightDistribution_eq_card_filter (Set.toFinite _),
            Set.weightDistribution_eq_card_filter (Set.toFinite _)]; congr 1; ext x
          have hmemC₀ : x ∈ C₀ ↔ x ∈ C ∧ 4 ∣ hammingNorm x := mem_doublyEvenSub hC.isSelfOrthogonal
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe, hmemC₀]
          exact ⟨fun ⟨⟨hx, _⟩, hwt⟩ ↦ ⟨hx, hwt⟩, fun ⟨hx, hwt⟩ ↦ ⟨⟨hx, ⟨q, by omega⟩⟩, hwt⟩⟩
        rw [hwt_eq, show (-(1 - X : Polynomial ℚ) ^ 2) ^ (q + q) =
          ((1 - X) ^ 2) ^ (q + q) by rw [← two_mul, pow_mul, neg_sq, ← pow_mul]]; ring
      · have hwt0 : (C₀ : Set (ι → ZMod 2)).weightDistribution (2 * (2 * q + 1)) = 0 := by
          by_contra hne
          obtain ⟨x, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
          have h4 := ((mem_doublyEvenSub hC.isSelfOrthogonal).mp hx).2; rw [hwt] at h4; omega
        rw [hwt0, Nat.cast_zero, map_zero, Odd.neg_pow ⟨q, rfl⟩ ((1 - X) ^ 2)]; ring
    have hmw0_2 := congrArg (2 * ·)
      (eval_macWilliams_poly (Submodule.natCard_mul_weightEnumerator_euclideanDual C₀))
    rw [← mul_assoc, hcard0, hpoly_sum, mul_add, h2_C₀, hmwC] at hmw0_2
    exact add_left_cancel hmw0_2

private theorem coeff_X_pow_mul_comp_X_pow_four (Q : Polynomial ℚ) (r l : ℕ) :
    (X ^ r * Q.comp (X ^ 4)).coeff (4 * l + r) = Q.coeff l := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, mul_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
      show Polynomial.C a * (X ^ 4) ^ k = Polynomial.C a * X ^ (4 * k) by rw [← pow_mul]]
    have hmul : (X : Polynomial ℚ) ^ r * (Polynomial.C a * X ^ (4 * k)) =
        Polynomial.C a * X ^ (4 * k + r) :=
      (by ring : X ^ r * (Polynomial.C a * X ^ (4 * k)) =
        Polynomial.C a * (X ^ (4 * k) * X ^ r)).trans (by rw [← pow_add])
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, mul_ite, mul_one, mul_zero]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkl]

private theorem hammingMinDist_le_rainsUpperBound_le_eight {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) (hn : Fintype.card ι ≤ 8) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ rainsUpperBound (Fintype.card ι) := by
  by_cases hbot : C = ⊥
  · rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]; exact Nat.zero_le _
  · have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hbot
    have hdim := hC.two_mul_finrank_eq_card
    have hsub : C.toAddSubgroup ≠ ⊥ := fun h ↦ hbot <| Submodule.ext fun y ↦ by
      rw [Submodule.mem_bot]
      exact ⟨fun hy ↦ AddSubgroup.mem_bot.mp (h ▸ hy), fun hy ↦ hy ▸ C.zero_mem⟩
    obtain ⟨x, hx, _, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hsub
    change hammingNorm x = (C : Set (ι → ZMod 2)).hammingMinDist at hwt
    obtain ⟨m, hm⟩ : Even (C : Set (ι → ZMod 2)).hammingMinDist :=
      hwt ▸ TauCeti.BinaryCode.isEven_iff.mp
        (TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hC.isSelfOrthogonal) x hx
    exact (by omega : (C : Set (ι → ZMod 2)).hammingMinDist ≤ 4).trans (four_le_rainsUpperBound _)
end CodeShadowPolyEngine
section MainShadowEngine
open scoped PowerSeries.WithPiTopology
open PowerSeries
private theorem hammingMinDist_le_rainsUpperBound_gt_eight
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual)
    (hn8 : 8 < Fintype.card ι) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ rainsUpperBound (Fintype.card ι) := by
  classical
  by_contra hgt; push Not at hgt
  set n := Fintype.card ι; set m := n / 2
  have hdim := hC.two_mul_finrank_eq_card; have hm_ge : 5 ≤ m := by omega
  obtain ⟨hmwP, hshadowP⟩ := code_and_shadow_identities hC
  have hP_deg : ∀ w, m < w → (halfWeightPoly C).coeff w = 0 := fun w hw ↦ by
    rw [coeff_halfWeightPoly hC w, Set.weightDistribution_eq_zero_of_card_lt (by omega),
      Nat.cast_zero]
  obtain ⟨c, hc⟩ := gleason_decomposition m (halfWeightPoly C) hP_deg hmwP
  set S_poly := ∑ i ∈ Finset.range (m / 4 + 1), Polynomial.C (c i) * shadowTermPoly m i
  have hS_rel : (2 : Polynomial ℚ) ^ m *
      Polynomial.map (Int.castRingHom ℚ) (shadowSet C hC).weightPolynomial =
      Polynomial.X ^ (m % 4) * S_poly.comp (Polynomial.X ^ 4) := by
    rw [hshadowP, hc, homogEval_sum]; simp only [S_poly, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m / 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hterm : homogEval ((1 + Polynomial.X) ^ 2) (-(1 - Polynomial.X) ^ 2) m
        (Polynomial.C (c i) * gleasonTermPoly m i) =
        Polynomial.C (c i) * ((4 * Polynomial.X) ^ (m - 4 * i) *
          (-4 * (1 - Polynomial.X ^ 4) ^ 2) ^ i) := by
      rw [homogEval_C_mul]; congr 1
      have hd1 := coeff_pow_eq_zero_of_gt coeff_one_add_X_gt (m - 4 * i); rw [one_mul] at hd1
      have hmul := homogEval_mul ((1 + Polynomial.X) ^ 2) (-(1 - Polynomial.X) ^ 2) hd1
        (coeff_pow_eq_zero_of_gt coeff_xi_gt i)
      have hp1 := homogEval_pow ((1 + Polynomial.X) ^ 2) (-(1 - Polynomial.X) ^ 2)
        coeff_one_add_X_gt (m - 4 * i)
      have hp2 := homogEval_pow ((1 + Polynomial.X) ^ 2) (-(1 - Polynomial.X) ^ 2) coeff_xi_gt i
      rw [one_mul, homogEval_shadow_one_add_X] at hp1; rw [homogEval_shadow_xi] at hp2
      rw [show (m - 4 * i) + 4 * i = m by omega] at hmul; rw [gleasonTermPoly, hmul, hp1, hp2]
    rw [hterm, show shadowTermPoly m i = Polynomial.C ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 6 * i)) *
      Polynomial.X ^ (m / 4 - i) * ((1 - Polynomial.X) ^ 2) ^ i by rw [shadowTermPoly, ← pow_mul]]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.X_comp, Polynomial.C_comp]
    have h4pow : (4 : Polynomial ℚ) ^ (m - 4 * i) * (-4 : Polynomial ℚ) ^ i =
        Polynomial.C ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 6 * i)) := by
      have h4a : (4 : Polynomial ℚ) = Polynomial.C ((2 : ℚ) ^ 2) := by
        rw [map_pow, map_ofNat]; norm_num
      have h4b : (-Polynomial.C ((2 : ℚ) ^ 2) : Polynomial ℚ) =
          Polynomial.C ((-1 : ℚ) * (2 : ℚ) ^ 2) := by rw [← map_neg]; congr 1; ring
      rw [h4a, h4b, ← map_pow, ← map_pow, ← map_mul]; congr 1; rw [mul_pow, ← pow_mul, ← pow_mul]
      calc (2 : ℚ) ^ (2 * (m - 4 * i)) * ((-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * i)) =
            (-1 : ℚ) ^ i * ((2 : ℚ) ^ (2 * (m - 4 * i)) * (2 : ℚ) ^ (2 * i)) := by ring
        _ = (-1 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 6 * i) := by
          rw [← pow_add, show 2 * (m - 4 * i) + 2 * i = 2 * m - 6 * i by omega]
    have hxpow : (Polynomial.X : Polynomial ℚ) ^ (m - 4 * i) =
        Polynomial.X ^ (m % 4) * (Polynomial.X ^ 4) ^ (m / 4 - i) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hstep : Polynomial.C (c i) * ((4 * Polynomial.X) ^ (m - 4 * i) *
          (-4 * (1 - Polynomial.X ^ 4) ^ 2) ^ i) =
        Polynomial.C (c i) * ((4 : Polynomial ℚ) ^ (m - 4 * i) * (-4 : Polynomial ℚ) ^ i) *
          Polynomial.X ^ (m - 4 * i) * ((1 - Polynomial.X ^ 4) ^ 2) ^ i := by
      rw [mul_pow, mul_pow]; ring
    rw [hstep, h4pow, hxpow]; ring
  have hS_nonneg : ∀ l : ℕ, 0 ≤ S_poly.coeff l := fun l ↦ by
    rw [← coeff_X_pow_mul_comp_X_pow_four S_poly (m % 4) l, ← hS_rel,
      show (2 : Polynomial ℚ) ^ m = Polynomial.C ((2 : ℚ) ^ m) by rw [map_pow, map_ofNat],
      Polynomial.coeff_C_mul, Polynomial.coeff_map, Set.coeff_weightPolynomial]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
    exact mul_nonneg (pow_nonneg (by norm_num) m) (Nat.cast_nonneg _)
  have hA_zero : ∀ w : ℕ, 1 ≤ w → 2 * w < (C : Set (ι → ZMod 2)).hammingMinDist →
      (halfWeightPoly C).coeff w = 0 := fun w hw1 hwlt ↦ by
    rw [coeff_halfWeightPoly hC w]
    suffices h0 : (C : Set (ι → ZMod 2)).weightDistribution (2 * w) = 0 by simp [h0]
    by_contra hne
    obtain ⟨x, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega
    have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0; omega
  have hA0 : (halfWeightPoly C).coeff 0 = 1 := by
    rw [coeff_halfWeightPoly hC 0, mul_zero, Set.weightDistribution_zero C.zero_mem, Nat.cast_one]
  have hkey_A : ∀ d : ℕ, (∀ w, 1 ≤ w → w ≤ d → (halfWeightPoly C).coeff w = 0) →
      coeff d (dualSeriesA m d) = if d ≤ m / 4 then c d else 0 := fun d hvanish ↦ by
    have hlhs : coeff d (dualSeriesA m d * ((halfWeightPoly C : Polynomial ℚ) : ℚ⟦X⟧)) =
        coeff d (dualSeriesA m d) := by
      rw [coeff_mul_coe_eq_sum_range, Finset.sum_eq_single 0]
      · rw [Nat.sub_zero, hA0, mul_one]
      · intro w hw _
        rw [hvanish w (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hrhs : coeff d (dualSeriesA m d * ((halfWeightPoly C : Polynomial ℚ) : ℚ⟦X⟧)) =
        if d ≤ m / 4 then c d else 0 := by
      rw [hc, coe_finset_sum_poly, Finset.mul_sum, map_sum]
      have hterm : ∀ i ∈ Finset.range (m / 4 + 1), coeff d (dualSeriesA m d *
            ((Polynomial.C (c i) * gleasonTermPoly m i : Polynomial ℚ) : ℚ⟦X⟧)) =
          if i = d then c i else 0 := fun i hi ↦ by
        have hi_le : 4 * i ≤ m := by have := Finset.mem_range.mp hi; omega
        rw [Polynomial.coe_mul, Polynomial.coe_C,
          show dualSeriesA m d * (PowerSeries.C (c i) * (gleasonTermPoly m i : ℚ⟦X⟧)) =
            PowerSeries.C (c i) * (dualSeriesA m d * (gleasonTermPoly m i : ℚ⟦X⟧)) by ring,
          coeff_C_mul, coeff_dualSeriesA_mul_gleasonTermPoly hi_le, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hd_le : d ≤ m / 4
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd_le h), Finset.sum_ite_eq']
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd_le)]
        exact Finset.sum_eq_zero fun i hi ↦
          ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hi; omega)
    exact hlhs.symm.trans hrhs
  have hkey_B : ∀ d : ℕ, d ≤ m / 4 → ∑ l ∈ Finset.range (m / 4 - d + 1),
        coeff (m / 4 - d - l) (dualSeriesB m d) * S_poly.coeff l = c d := fun d hd_le ↦ by
    rw [← coeff_mul_coe_eq_sum_range]; dsimp only [S_poly]
    rw [coe_finset_sum_poly, Finset.mul_sum, map_sum]
    have hterm : ∀ i ∈ Finset.range (m / 4 + 1), coeff (m / 4 - d) (dualSeriesB m d *
          ((Polynomial.C (c i) * shadowTermPoly m i : Polynomial ℚ) : ℚ⟦X⟧)) =
        if i = d then c i else 0 := fun i hi ↦ by
      have hi_le : i ≤ m / 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Polynomial.coe_mul, Polynomial.coe_C,
        show dualSeriesB m d * (PowerSeries.C (c i) * (shadowTermPoly m i : ℚ⟦X⟧)) =
          PowerSeries.C (c i) * (dualSeriesB m d * (shadowTermPoly m i : ℚ⟦X⟧)) by ring,
        coeff_C_mul, coeff_dualSeriesB_mul_shadowTermPoly hd_le hi_le, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  set k := n / 24
  by_cases hmod22 : n % 24 = 22
  · rw [rainsUpperBound_of_mod_eq hmod22] at hgt
    set d₁ := 2 * k + 2; have hd₁_le : d₁ ≤ m / 4 := by omega
    have hA_d₁ : coeff d₁ (dualSeriesA m d₁) = c d₁ := by
      rw [hkey_A d₁ (fun w hw1 hwd ↦ hA_zero w hw1 (by omega)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hd₁_le h)]
    have hc_d₁ : c d₁ = 0 :=
      hA_d₁.symm.trans (coeff_dualSeriesA_eq_zero_of_eq (by omega) ⟨k + 1, by omega⟩ (by omega))
    have hsum_d₁ := (hkey_B d₁ hd₁_le).trans hc_d₁
    have hS_zero : ∀ l ∈ Finset.range (m / 4 - d₁ + 1), S_poly.coeff l = 0 := fun l hl ↦ by
      by_contra hne
      have hterm_pos := mul_pos (coeff_dualSeriesB_pos_of_even (m := m) (d := d₁) ⟨k + 1, by omega⟩
        (m / 4 - d₁ - l)) (lt_of_le_of_ne (hS_nonneg l) (Ne.symm hne))
      have hle_sum := le_sum_of_mem_of_nonneg (Finset.range (m / 4 - d₁ + 1))
        (fun j ↦ coeff (m / 4 - d₁ - j) (dualSeriesB m d₁) * S_poly.coeff j)
        (fun j _ ↦ mul_nonneg (le_of_lt (coeff_dualSeriesB_pos_of_even ⟨k + 1, by omega⟩ _))
          (hS_nonneg j)) hl
      linarith
    set d₂ := 2 * k + 3
    have hA_d₂_neg : coeff d₂ (dualSeriesA m d₂) < 0 :=
      coeff_dualSeriesA_neg_of_lt (by omega) (by omega) (by omega)
    have hA_d₂ := hkey_A d₂ (fun w hw1 hwd ↦ hA_zero w hw1 (by omega))
    by_cases hd₂_le : d₂ ≤ m / 4
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd₂_le h), ← hkey_B d₂ hd₂_le] at hA_d₂
      have hsum_zero : ∑ l ∈ Finset.range (m / 4 - d₂ + 1),
          coeff (m / 4 - d₂ - l) (dualSeriesB m d₂) * S_poly.coeff l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          rw [hS_zero l (Finset.mem_range.mpr (by have := Finset.mem_range.mp hl; omega)), mul_zero]
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd₂_le)] at hA_d₂; linarith
  · rw [rainsUpperBound_of_mod_ne hmod22] at hgt; set d := 2 * k + 2
    have hA_neg := coeff_dualSeriesA_neg_of_lt (m := m) (d := d) (by omega) (by omega) (by omega)
    have hA_d := hkey_A d (fun w hw1 hwd ↦ hA_zero w hw1 (by omega))
    by_cases hd_le : d ≤ m / 4
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd_le h), ← hkey_B d hd_le] at hA_d
      have hsum_nn := Finset.sum_nonneg (s := Finset.range (m / 4 - d + 1)) fun l _ ↦ mul_nonneg
        (le_of_lt (coeff_dualSeriesB_pos_of_even (m := m) (d := d) ⟨k + 1, by omega⟩
          (m / 4 - d - l))) (hS_nonneg l)
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd_le)] at hA_d; linarith
end MainShadowEngine

section ShadowBound

/-- **Rains' Shadow Bound**: every binary Euclidean self-dual linear code
`C : LinearCode (ZMod 2) ι` has minimum Hamming distance at most
`rainsUpperBound (Fintype.card ι)`, i.e. `4 * (n / 24) + 6` when `n ≡ 22 [MOD 24]` and
`4 * (n / 24) + 4` otherwise.

Reference: Eric M. Rains (1998), "Shadow bounds for self-dual codes", IEEE Trans. Inform. Theory
44(1), 134–139, Theorem 9. -/
theorem hammingMinDist_le_rainsUpperBound
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ rainsUpperBound (Fintype.card ι) := by
  rcases le_or_gt (Fintype.card ι) 8 with hn8 | hn8
  · exact hammingMinDist_le_rainsUpperBound_le_eight hC hn8
  · exact hammingMinDist_le_rainsUpperBound_gt_eight hC hn8

/-- **Mallows–Sloane Type II Bound**: every Type II (doubly-even Euclidean self-dual) binary
linear code `C : LinearCode (ZMod 2) ι` satisfies
`(C : Set (ι → ZMod 2)).hammingMinDist ≤ 4 * (Fintype.card ι / 24) + 4`. -/
theorem hammingMinDist_le_rainsUpperBound_of_isTypeII
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι} (hC : TauCeti.BinaryCode.IsTypeII C) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ 4 * (Fintype.card ι / 24) + 4 := by
  calc
    (C : Set (ι → ZMod 2)).hammingMinDist
        ≤ rainsUpperBound (Fintype.card ι) := hammingMinDist_le_rainsUpperBound hC.isSelfDual
    _ = 4 * (Fintype.card ι / 24) + 4 := rainsUpperBound_of_eight_dvd hC.eight_dvd_card

end ShadowBound

/-! ### 3. Short-Length Bound, Tightness, and Sharpness -/

section ShortLengthAndSharpness

/-- **Elementary base case (`n ≤ 8`)**: every binary Euclidean self-dual code of length at most
`8` has minimum Hamming distance at most `rainsUpperBound (Fintype.card ι)`, proved directly from
the Singleton bound and weight parity. -/
theorem hammingMinDist_le_rainsUpperBound_of_card_le_eight
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hn : Fintype.card ι ≤ 8) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ rainsUpperBound (Fintype.card ι) :=
  hammingMinDist_le_rainsUpperBound_le_eight hC hn

private theorem affine_bool_sum_smul_eq_zero (a : Fin 3 → ZMod 2) (c : ZMod 2) :
    ∑ v : Fin 3 → ZMod 2, (dotProduct a v + c) • v = 0 := by
  ext j; fin_cases j <;>
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    revert a c; decide

private theorem affine_bool_sum_eq_zero (a : Fin 3 → ZMod 2) (c : ZMod 2) :
    ∑ v : Fin 3 → ZMod 2, (dotProduct a v + c) = 0 := by
  revert a c; decide

private theorem isSelfDual_extendedBinaryHammingCode_three :
    (TauCeti.extendedBinaryHammingCode 3).IsSelfDual := by
  set C := TauCeti.extendedBinaryHammingCode 3
  have hdle : Submodule.euclideanDual C ≤ C := fun u hu ↦ by
    obtain ⟨a, c, rfl⟩ := TauCeti.mem_euclideanDual_extendedBinaryHammingCode_iff.mp hu
    exact TauCeti.mem_extendedBinaryHammingCode_iff.mpr
      ⟨affine_bool_sum_smul_eq_zero a c, affine_bool_sum_eq_zero a c⟩
  have hfin : Module.finrank (ZMod 2) C = 4 :=
    (TauCeti.finrank_extendedBinaryHammingCode 3).trans (by decide)
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  have hcard : Fintype.card (Fin 3 → ZMod 2) = 8 := by decide
  rw [hfin, hcard] at hsum
  exact Submodule.isSelfDual_iff.mpr (Submodule.eq_of_le_of_finrank_le hdle (by omega)).symm

/-- **Tightness at length `8`**: the `[8, 4, 4]` extended binary Hamming code
`TauCeti.extendedBinaryHammingCode 3` is Euclidean self-dual and attains equality in Rains' shadow
bound `rainsUpperBound 8 = 4`. -/
theorem exists_isSelfDual_eq_rainsUpperBound_eight :
    ∃ C : LinearCode (ZMod 2) (Fin 3 → ZMod 2),
      C.IsSelfDual ∧
        (C : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist =
          rainsUpperBound (Fintype.card (Fin 3 → ZMod 2)) := by
  refine ⟨TauCeti.extendedBinaryHammingCode 3, isSelfDual_extendedBinaryHammingCode_three, ?_⟩
  rw [TauCeti.hammingMinDist_extendedBinaryHammingCode (by decide : 2 ≤ 3)]; decide

/-- **Hypothesis sharpness (`IsSelfDual` cannot be dropped)**: the binary repetition code of
length `5` is not Euclidean self-dual and has minimum distance `5`, strictly exceeding
`rainsUpperBound 5 = 4`. -/
theorem exists_not_isSelfDual_rainsUpperBound_lt_hammingMinDist :
    ∃ C : LinearCode (ZMod 2) (Fin 5),
      ¬ C.IsSelfDual ∧
        rainsUpperBound (Fintype.card (Fin 5)) <
          (C : Set (Fin 5 → ZMod 2)).hammingMinDist := by
  refine ⟨TauCeti.repetitionCode (ZMod 2) (Fin 5), ?_, ?_⟩
  · intro hC
    have hdim := hC.two_mul_finrank_eq_card; rw [Fintype.card_fin] at hdim; omega
  · rw [TauCeti.hammingMinDist_repetitionCode, Fintype.card_fin]; decide

end ShortLengthAndSharpness

end Coding
