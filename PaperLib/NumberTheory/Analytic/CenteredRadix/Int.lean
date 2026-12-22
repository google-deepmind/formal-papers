/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integer Centered Base-b Digits and Digit Weight

This module defines centered base-$b$ division and remainder for integers (`Int.centeredMod`,
`Int.centeredDiv`) with centered digits in $(-b/2, b/2]$ for $b \ge 1$, together with the
integer centered digit weight $d_b(x)$ (`Int.centeredDigitWeight`) and the finite digit-sum
evaluation formula (`Int.centeredDigitWeight_sum_fin`). All definitions and theorems in this
module are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Int.centeredMod`, `Int.centeredDiv`: centered remainder in $(-b/2, b/2]$ and quotient.
- `Int.centeredDigitWeight`: number of nonzero centered base-$b$ digits of $x \in \mathbb{Z}$.
- `Int.centeredDigitWeight_sum_fin`: exact digit-weight formula for $\sum_j d_j b^j$.
- `Int.centeredDigitWeight_three_one`: non-vacuity witness $d_3(1) = 1$.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
- J. Maynard, *Primes with restricted digits*, Invent. Math. **217** (2019), 127--218,
  `doi:10.1007/s00222-019-00865-6`.
-/

public section

namespace Int

/-! ### Integer centered base-$b$ digits and digit weight -/

/-- Centered remainder of `x : ℤ` modulo `b : ℕ`, lying in `(-b / 2, b / 2]` when `1 ≤ b`. -/
@[expose] def centeredMod (b : ℕ) (x : ℤ) : ℤ :=
  let r := x % (b : ℤ); if 2 * r ≤ (b : ℤ) then r else r - (b : ℤ)

/-- Definitional equality for `Int.centeredMod`. -/
theorem centeredMod_def (b : ℕ) (x : ℤ) :
    centeredMod b x = let r := x % (b : ℤ); if 2 * r ≤ (b : ℤ) then r else r - (b : ℤ) := rfl

@[simp, grind =] theorem centeredMod_zero (b : ℕ) : centeredMod b 0 = 0 := by simp [centeredMod]

/-- `Int.centeredMod b x` is congruent to `x` modulo `b`. -/
theorem centeredMod_mod (b : ℕ) (x : ℤ) : centeredMod b x % (b : ℤ) = x % (b : ℤ) := by
  rw [centeredMod_def]; dsimp only; split_ifs <;> simp

@[simp, grind =]
theorem centeredMod_eq_zero_iff {b : ℕ} {x : ℤ} : centeredMod b x = 0 ↔ (b : ℤ) ∣ x := by
  rw [centeredMod_def, Int.dvd_iff_emod_eq_zero]; dsimp only
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [Nat.cast_zero, Int.emod_zero]; split_ifs <;> omega
  · have := Int.emod_nonneg x (by omega : (b : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < b); split_ifs <;> omega

@[simp, grind =]
theorem centeredMod_mul_self (b : ℕ) (x : ℤ) : centeredMod b ((b : ℤ) * x) = 0 :=
  centeredMod_eq_zero_iff.mpr (dvd_mul_right _ _)

/-- Strict lower bound `-(b : ℤ) < 2 * Int.centeredMod b x` for `1 ≤ b`. -/
theorem two_mul_centeredMod_gt_neg {b : ℕ} (hb : 1 ≤ b) (x : ℤ) :
    -(b : ℤ) < 2 * centeredMod b x := by
  rw [centeredMod_def]; dsimp only; have := Int.emod_nonneg x (by omega : (b : ℤ) ≠ 0)
  split_ifs <;> omega

/-- Upper bound `2 * Int.centeredMod b x ≤ (b : ℤ)` for `1 ≤ b`. -/
theorem two_mul_centeredMod_le {b : ℕ} (hb : 1 ≤ b) (x : ℤ) : 2 * centeredMod b x ≤ (b : ℤ) := by
  rw [centeredMod_def]; dsimp only; have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < b)
  split_ifs <;> omega

/-- Absolute-value bound `|Int.centeredMod b x| ≤ (b : ℤ) / 2` for `1 ≤ b`. -/
theorem abs_centeredMod_le {b : ℕ} (hb : 1 ≤ b) (x : ℤ) : |centeredMod b x| ≤ (b : ℤ) / 2 := by
  have := two_mul_centeredMod_gt_neg hb x; have := two_mul_centeredMod_le hb x
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Uniqueness of the centered residue modulo `b`: any representative congruent to `x` modulo `b`
in `(-b / 2, b / 2]` equals `Int.centeredMod b x`. -/
theorem centeredMod_eq_of_modeq {b : ℕ} {x r : ℤ} (hmod : x ≡ r [ZMOD (b : ℤ)])
    (hlo : -(b : ℤ) < 2 * r) (hhi : 2 * r ≤ (b : ℤ)) : centeredMod b x = r := by
  have hdvd : (b : ℤ) ∣ centeredMod b x - r := by
    rw [← Int.modEq_iff_dvd, Int.ModEq]; rw [Int.ModEq] at hmod
    exact hmod.symm.trans (centeredMod_mod b x).symm
  have := two_mul_centeredMod_gt_neg (by omega : 1 ≤ b) x
  have := two_mul_centeredMod_le (by omega : 1 ≤ b) x
  rcases hdvd with ⟨k, hk⟩; have : k = 0 := by nlinarith
  subst this; omega

/-- Any integer `r` in `(-b / 2, b / 2]` is fixed by `Int.centeredMod b`. -/
theorem centeredMod_eq_self {b : ℕ} {r : ℤ} (hlo : -(b : ℤ) < 2 * r) (hhi : 2 * r ≤ (b : ℤ)) :
    centeredMod b r = r := centeredMod_eq_of_modeq Int.ModEq.rfl hlo hhi

/-- Centered quotient `(x - Int.centeredMod b x) / b` for base `b : ℕ`. -/
@[expose] def centeredDiv (b : ℕ) (x : ℤ) : ℤ := (x - centeredMod b x) / (b : ℤ)

/-- Definitional equality for `Int.centeredDiv`. -/
theorem centeredDiv_def (b : ℕ) (x : ℤ) :
    centeredDiv b x = (x - centeredMod b x) / (b : ℤ) := rfl

@[simp, grind =] theorem centeredDiv_zero (b : ℕ) : centeredDiv b 0 = 0 := by simp [centeredDiv]

/-- Centered Euclidean division identity `Int.centeredMod b x + b * Int.centeredDiv b x = x`. -/
theorem centeredMod_add_mul_centeredDiv (b : ℕ) (x : ℤ) :
    centeredMod b x + (b : ℤ) * centeredDiv b x = x := by
  rw [centeredDiv_def]; rcases eq_or_ne b 0 with rfl | hb0
  · simp [centeredMod_def]
  · have hdvd : (b : ℤ) ∣ x - centeredMod b x := by
      rw [← Int.modEq_iff_dvd, Int.ModEq]; exact centeredMod_mod b x
    rw [Int.mul_ediv_cancel' hdvd]; ring

@[simp, grind =]
theorem centeredDiv_mul_self {b : ℕ} (hb : 1 ≤ b) (x : ℤ) : centeredDiv b ((b : ℤ) * x) = x := by
  rw [centeredDiv_def, centeredMod_mul_self, sub_zero]; exact Int.mul_ediv_cancel_left x (by omega)

/-- Strict descent of `natAbs` under `Int.centeredDiv b` for `3 ≤ b` and `x ≠ 0`. -/
theorem natAbs_centeredDiv_lt {b : ℕ} (hb : 3 ≤ b) {x : ℤ} (hx : x ≠ 0) :
    (centeredDiv b x).natAbs < x.natAbs := by
  set q := centeredDiv b x; set r := centeredMod b x
  have hdecomp : r + (b : ℤ) * q = x := centeredMod_add_mul_centeredDiv b x
  have := two_mul_centeredMod_gt_neg (by omega : 1 ≤ b) x
  have := two_mul_centeredMod_le (by omega : 1 ≤ b) x
  rcases eq_or_ne q 0 with hq0 | hq0
  · change q.natAbs < x.natAbs; simp [hq0]; omega
  · have h2r : 2 * |r| ≤ (b : ℤ) := by rcases abs_choice r with hr | hr <;> rw [hr] <;> omega
    have hq_abs : 1 ≤ |q| := Int.one_le_abs hq0
    have htri : (b : ℤ) * |q| ≤ |x| + |r| := by
      rw [← abs_of_nonneg (by omega : (0 : ℤ) ≤ b), ← abs_mul, show (b : ℤ) * q = x - r by omega]
      exact abs_sub _ _
    have h3 : 3 * (2 * |q| - 1) ≤ (b : ℤ) * (2 * |q| - 1) := by nlinarith
    exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using (by linarith : |q| < |x|))

/-- Number of nonzero digits in the centered base-`b` expansion of `x : ℤ` (defined for `3 ≤ b`,
and `0` otherwise). -/
@[expose] def centeredDigitWeight (b : ℕ) (x : ℤ) : ℕ :=
  if hb : 3 ≤ b then
    if hx : x = 0 then 0
    else (if centeredMod b x = 0 then 0 else 1) + centeredDigitWeight b (centeredDiv b x)
  else 0
termination_by x.natAbs
decreasing_by exact natAbs_centeredDiv_lt hb hx

@[simp, grind =] theorem centeredDigitWeight_zero (b : ℕ) : centeredDigitWeight b 0 = 0 := by
  unfold centeredDigitWeight; simp

/-- `Int.centeredDigitWeight b x` vanishes when `b < 3`. -/
theorem centeredDigitWeight_of_lt {b : ℕ} (hb : b < 3) (x : ℤ) :
    centeredDigitWeight b x = 0 := by unfold centeredDigitWeight; simp [show ¬ 3 ≤ b by omega]

/-- One-step recurrence for `Int.centeredDigitWeight b x` when `3 ≤ b` and `x ≠ 0`. -/
theorem centeredDigitWeight_eq {b : ℕ} (hb : 3 ≤ b) {x : ℤ} (hx : x ≠ 0) :
    centeredDigitWeight b x =
      (if centeredMod b x = 0 then 0 else 1) + centeredDigitWeight b (centeredDiv b x) := by
  conv_lhs => rw [centeredDigitWeight]; simp only [hb, ↓reduceDIte, hx]

/-- Unconditional one-step recurrence for `Int.centeredDigitWeight b x` when `3 ≤ b`. -/
theorem centeredDigitWeight_eq_add_centeredDiv {b : ℕ} (hb : 3 ≤ b) (x : ℤ) :
    centeredDigitWeight b x =
      (if centeredMod b x = 0 then 0 else 1) + centeredDigitWeight b (centeredDiv b x) := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  exact centeredDigitWeight_eq hb hx

@[simp, grind =]
theorem centeredDigitWeight_mul_base (b : ℕ) (x : ℤ) :
    centeredDigitWeight b ((b : ℤ) * x) = centeredDigitWeight b x := by
  by_cases hb : 3 ≤ b
  · rcases eq_or_ne x 0 with rfl | hx; · simp
    rw [centeredDigitWeight_eq hb (mul_ne_zero (by omega) hx), centeredMod_mul_self,
      centeredDiv_mul_self (by omega : 1 ≤ b)]; simp
  · simp [centeredDigitWeight_of_lt (by omega : b < 3)]

@[simp, grind =]
theorem centeredDigitWeight_eq_zero_iff {b : ℕ} (hb : 3 ≤ b) {x : ℤ} :
    centeredDigitWeight b x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ centeredDigitWeight_zero b⟩
  suffices ∀ n : ℕ, ∀ y : ℤ, y.natAbs = n → centeredDigitWeight b y = 0 → y = 0 from
    this x.natAbs x rfl h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy hwy; by_contra hy0; rw [centeredDigitWeight_eq hb hy0] at hwy
    have hr0 : centeredMod b y = 0 := by by_contra hne; simp [hne] at hwy
    have hq0 := ih _ (hy ▸ natAbs_centeredDiv_lt hb hy0) (centeredDiv b y) rfl
      (by simpa [hr0] using hwy)
    have hdecomp := centeredMod_add_mul_centeredDiv b y; rw [hr0, hq0] at hdecomp; omega

/-- Exact centered base-`b` digit-weight formula for a finite linear combination
`∑ j : Fin n, d j * b ^ j` with centered digits `d j ∈ (-b / 2, b / 2]`. -/
theorem centeredDigitWeight_sum_fin {b n : ℕ} (hb : 3 ≤ b) {d : Fin n → ℤ}
    (hd : ∀ j, -(b : ℤ) < 2 * d j ∧ 2 * d j ≤ (b : ℤ)) :
    centeredDigitWeight b (∑ j : Fin n, d j * (b : ℤ) ^ j.val) =
      (Finset.univ.filter fun j : Fin n ↦ d j ≠ 0).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    set S : ℤ := ∑ i : Fin n, d i.succ * (b : ℤ) ^ i.val
    have hsum_eq : (∑ i : Fin n, d i.succ * ((b : ℤ) ^ i.val * (b : ℤ))) = (b : ℤ) * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcm : centeredMod b (d 0 + (b : ℤ) * S) = d 0 :=
      centeredMod_eq_of_modeq (Int.modEq_iff_dvd.mpr ⟨-S, by ring⟩) (hd 0).1 (hd 0).2
    have hcd : centeredDiv b (d 0 + (b : ℤ) * S) = S := by
      rw [centeredDiv_def, hcm, add_sub_cancel_left]; exact Int.mul_ediv_cancel_left S (by omega)
    rw [hsum_eq, centeredDigitWeight_eq_add_centeredDiv hb, hcm, hcd, ih (fun j ↦ hd j.succ)]
    simp only [Finset.card_filter, Fin.sum_univ_succ, ite_not]

/-- Non-vacuity witness: `1` has centered base-`3` digit weight `1`. -/
theorem centeredDigitWeight_three_one : centeredDigitWeight 3 1 = 1 := by
  have h1 : centeredMod 3 1 = 1 := centeredMod_eq_self (by omega) (by omega)
  have h2 : centeredDiv 3 1 = 0 := by rw [centeredDiv_def, h1]; norm_num
  rw [centeredDigitWeight_eq (by omega) one_ne_zero, h1, h2]; simp

end Int
