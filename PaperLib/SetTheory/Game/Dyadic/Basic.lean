module

public import PaperLib.SetTheory.Game.Dyadic.Int
public import Mathlib.Data.Dyadic.Basic

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-!
# Canonical Dyadic Pre-Games: Order and Additive Structure

This module defines `SetTheory.PGame.dyadicToPGame`, proves strict agreement with `intToPGame` on
integers, establishes shortness (`instIsShortDyadicToPGame`) and numericity
(`instIsNumericDyadicToPGame`), proves the order embedding (`dyadicToPGame_le_iff`,
`dyadicToPGame_lt_iff`, `dyadicToPGame_equiv_iff`), constructs structural negation relabellings
(`dyadicToPGameNegRelabelling`), and proves additivity (`dyadicToPGame_add_equiv`,
`dyadicToPGame_sub_equiv`).

## Main declarations

- `SetTheory.PGame.dyadicMeasure`, `SetTheory.PGame.dyadicToPGame`,
  `SetTheory.PGame.dyadicToPGame_zero`, `SetTheory.PGame.dyadicToPGame_ofOdd_nonpos`,
  `SetTheory.PGame.dyadicToPGame_ofOdd_pos`, `SetTheory.PGame.dyadicToPGame_intCast`,
  `SetTheory.PGame.dyadicToPGame_one`: canonical dyadic pre-game construction and move API.
- `SetTheory.PGame.instIsShortDyadicToPGame`, `SetTheory.PGame.instIsNumericDyadicToPGame`,
  `SetTheory.PGame.dyadicToPGame_le_iff`, `SetTheory.PGame.dyadicToPGame_lt_iff`,
  `SetTheory.PGame.dyadicToPGame_equiv_iff`: shortness, numericity, and order isomorphism.
- `SetTheory.PGame.dyadicToPGameNegRelabelling`,
  `SetTheory.PGame.dyadicToPGameNegRelabelling_moveLeft_equiv`,
  `SetTheory.PGame.dyadicToPGameNegRelabelling_moveRight_equiv`,
  `SetTheory.PGame.dyadicToPGame_neg_equiv`, `SetTheory.PGame.dyadicToPGame_add_equiv`,
  `SetTheory.PGame.dyadicToPGame_sub_equiv`: negation relabelling and additive equivalence.

## References

* Alexander Clow, Neil McKay, *Ordinal Sums of Numbers*, arXiv:2305.16516 (2023) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

universe u

namespace SetTheory.PGame

/-- The nonnegative precision rank `max 0 k` of a dyadic rational, used for termination and
inductive arguments on dyadic trees. -/
@[expose] def dyadicMeasure : Dyadic → ℕ
  | Dyadic.zero => 0
  | Dyadic.ofOdd _ k _ => k.toNat

/-- `dyadicMeasure 0` equals `0`. -/
@[simp, grind =]
theorem dyadicMeasure_zero : dyadicMeasure 0 = 0 := rfl

/-- `dyadicMeasure (Dyadic.ofOdd n k hn)` equals `k.toNat`. -/
@[simp, grind =]
theorem dyadicMeasure_ofOdd (n k : ℤ) (hn : n % 2 = 1) :
    dyadicMeasure (Dyadic.ofOdd n k hn) = k.toNat := rfl

/-- Upper bound `dyadicMeasure (Dyadic.ofIntWithPrec i p) ≤ p`. -/
theorem dyadicMeasure_ofIntWithPrec_le (i : ℤ) (p : ℕ) :
    dyadicMeasure (Dyadic.ofIntWithPrec i p) ≤ p := by
  by_cases hi : i = 0
  · rw [Dyadic.ofIntWithPrec]
    split_ifs
    exact Nat.zero_le p
  · rw [Dyadic.ofIntWithPrec]
    split_ifs
    rw [dyadicMeasure_ofOdd]
    omega

private theorem precision_ofIntWithPrec_lt (i : ℤ) (p : ℕ) :
    dyadicMeasure (Dyadic.ofIntWithPrec i p) < p + 1 :=
  Nat.lt_succ_of_le (dyadicMeasure_ofIntWithPrec_le i p)

/-- The canonical pre-game representative `dyadicToPGame d` of a dyadic rational `d`, defined
recursively by `0 ↦ 0`, `(n * 2^(-k)) ↦ intToPGame (n * 2^(-k))` when `k ≤ 0`, and
`(n * 2^(-(p + 1))) ↦ {dyadicToPGame (((n - 1) / 2) * 2^(-p)) | dyadicToPGame (((n + 1) / 2) *
2^(-p))}` when `k = p + 1 > 0`. -/
@[expose] def dyadicToPGame (d : Dyadic) : PGame.{u} :=
  match d with
  | Dyadic.zero => 0
  | Dyadic.ofOdd n k _ =>
    if hk : k ≤ 0 then intToPGame (n * 2 ^ (-k).toNat)
    else
      let p : ℕ := (k - 1).toNat
      mk PUnit PUnit
        (fun _ ↦ dyadicToPGame (Dyadic.ofIntWithPrec ((n - 1) / 2) p))
        (fun _ ↦ dyadicToPGame (Dyadic.ofIntWithPrec ((n + 1) / 2) p))
termination_by dyadicMeasure d
decreasing_by
  · exact (precision_ofIntWithPrec_lt ((n - 1) / 2) (k - 1).toNat).trans_le
      (by simp only [dyadicMeasure]; omega)
  · exact (precision_ofIntWithPrec_lt ((n + 1) / 2) (k - 1).toNat).trans_le
      (by simp only [dyadicMeasure]; omega)

/-- `dyadicToPGame 0` is the zero pre-game `0`. -/
@[simp, grind =]
theorem dyadicToPGame_zero : (dyadicToPGame 0 : PGame.{u}) = 0 := by
  change dyadicToPGame Dyadic.zero = 0
  rw [dyadicToPGame]

/-- Unfolding of `dyadicToPGame` at `Dyadic.ofOdd n k hn` with `k ≤ 0`. -/
theorem dyadicToPGame_ofOdd_nonpos (n k : ℤ) (hn : n % 2 = 1) (hk : k ≤ 0) :
    (dyadicToPGame (Dyadic.ofOdd n k hn) : PGame.{u}) = intToPGame (n * 2 ^ (-k).toNat) := by
  conv_lhs => rw [dyadicToPGame]
  split_ifs
  rfl

/-- Unfolding of `dyadicToPGame` at `Dyadic.ofOdd n (p + 1 : ℕ) hn` with positive precision
`p + 1`. -/
theorem dyadicToPGame_ofOdd_pos (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}) =
      mk PUnit PUnit
        (fun _ ↦ dyadicToPGame (Dyadic.ofIntWithPrec ((n - 1) / 2) p))
        (fun _ ↦ dyadicToPGame (Dyadic.ofIntWithPrec ((n + 1) / 2) p)) := by
  conv_lhs => rw [dyadicToPGame]
  split_ifs with hk
  · omega
  · have hp : ((p + 1 : ℕ) - 1 : ℤ).toNat = p := by omega
    simp only [hp]

/-- For an integer `z : ℤ` cast to `Dyadic`, `dyadicToPGame (z : Dyadic)` equals `intToPGame z`.
-/
@[simp, grind =]
theorem dyadicToPGame_intCast (z : ℤ) :
    (dyadicToPGame (z : Dyadic) : PGame.{u}) = intToPGame z := by
  change dyadicToPGame (Dyadic.ofInt z) = intToPGame z
  rw [Dyadic.ofInt, Dyadic.ofIntWithPrec]
  split_ifs with hz
  · subst hz; simp
  · have hle : (0 - z.trailingZeros : ℤ) ≤ 0 := by omega
    rw [dyadicToPGame_ofOdd_nonpos _ _ _ hle]
    have htz : (-(0 - z.trailingZeros : ℤ)).toNat = z.trailingZeros := by omega
    have hpow : (z >>> z.trailingZeros) * 2 ^ (-(0 - z.trailingZeros : ℤ)).toNat = z := by
      rw [htz, ← Int.shiftLeft_eq]
      exact Int.shiftRight_shiftLeft_cancel (Int.two_pow_trailingZeros_dvd hz)
    rw [hpow]

/-- `dyadicToPGame 1` is the unit pre-game `1`. -/
@[simp, grind =]
theorem dyadicToPGame_one : (dyadicToPGame 1 : PGame.{u}) = 1 := by
  have h1 : (1 : Dyadic) = ((1 : ℤ) : Dyadic) := rfl
  rw [h1, dyadicToPGame_intCast, intToPGame_one]

/-- Left has a unique move from `dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn)`. -/
@[grind =]
theorem leftMoves_dyadicToPGame_ofOdd_pos (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).LeftMoves = PUnit := by
  rw [dyadicToPGame_ofOdd_pos]
  rfl

/-- Right has a unique move from `dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn)`. -/
@[grind =]
theorem rightMoves_dyadicToPGame_ofOdd_pos (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).RightMoves = PUnit := by
  rw [dyadicToPGame_ofOdd_pos]
  rfl

/-- Left has a unique move from `dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn)`. -/
instance instUniqueLeftMovesDyadicToPGameOfOddPos (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    Unique (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).LeftMoves :=
  Equiv.unique (Equiv.cast (leftMoves_dyadicToPGame_ofOdd_pos n p hn))

/-- Right has a unique move from `dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn)`. -/
instance instUniqueRightMovesDyadicToPGameOfOddPos (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    Unique (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).RightMoves :=
  Equiv.unique (Equiv.cast (rightMoves_dyadicToPGame_ofOdd_pos n p hn))

/-- Every Left move from `dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn)` leads to
`dyadicToPGame (Dyadic.ofIntWithPrec ((n - 1) / 2) p)`. -/
@[grind =]
theorem dyadicToPGame_ofOdd_pos_moveLeft (n : ℤ) (p : ℕ) (hn : n % 2 = 1)
    (i : (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).LeftMoves) :
    (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).moveLeft i =
      dyadicToPGame (Dyadic.ofIntWithPrec ((n - 1) / 2) p) :=
  moveLeft_of_eq_mk (dyadicToPGame_ofOdd_pos n p hn)
    (leftMoves_dyadicToPGame_ofOdd_pos n p hn) i

/-- Every Right move from `dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn)` leads to
`dyadicToPGame (Dyadic.ofIntWithPrec ((n + 1) / 2) p)`. -/
@[grind =]
theorem dyadicToPGame_ofOdd_pos_moveRight (n : ℤ) (p : ℕ) (hn : n % 2 = 1)
    (j : (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).RightMoves) :
    (dyadicToPGame (Dyadic.ofOdd n (p + 1 : ℕ) hn) : PGame.{u}).moveRight j =
      dyadicToPGame (Dyadic.ofIntWithPrec ((n + 1) / 2) p) :=
  moveRight_of_eq_mk (dyadicToPGame_ofOdd_pos n p hn)
    (rightMoves_dyadicToPGame_ofOdd_pos n p hn) j

/-- Every canonical dyadic pre-game `dyadicToPGame d` is short. -/
instance instIsShortDyadicToPGame (d : Dyadic) : IsShort (dyadicToPGame d : PGame.{u}) := by
  suffices ∀ m : ℕ, ∀ d : Dyadic, dyadicMeasure d ≤ m → IsShort (dyadicToPGame d : PGame.{u}) from
    this (dyadicMeasure d) d le_rfl
  intro m
  induction m with
  | zero =>
    intro d hd
    cases d with
    | zero => rw [Dyadic.zero_eq, dyadicToPGame_zero]; exact instIsShortZero
    | ofOdd n k hn =>
      have hk : k ≤ 0 := by simp only [dyadicMeasure] at hd; omega
      rw [dyadicToPGame_ofOdd_nonpos n k hn hk]
      exact instIsShortIntToPGame _
  | succ m ih =>
    intro d hd
    cases d with
    | zero => rw [Dyadic.zero_eq, dyadicToPGame_zero]; exact instIsShortZero
    | ofOdd n k hn =>
      by_cases hk : k ≤ 0
      · rw [dyadicToPGame_ofOdd_nonpos n k hn hk]
        exact instIsShortIntToPGame _
      · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
        have hpm : p ≤ m := by simp only [dyadicMeasure] at hd; omega
        rw [dyadicToPGame_ofOdd_pos n p hn]
        refine isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun _ ↦ ?_, fun _ ↦ ?_⟩
        · exact ih _ ((dyadicMeasure_ofIntWithPrec_le ((n - 1) / 2) p).trans hpm)
        · exact ih _ ((dyadicMeasure_ofIntWithPrec_le ((n + 1) / 2) p).trans hpm)

private theorem zpow_two_neg_pos (k : ℤ) : (0 : ℚ) < (2 : ℚ) ^ k :=
  zpow_pos (by norm_num) k

private theorem dyadic_toRat_ofIntWithPrec_div_two_lt (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    (Dyadic.ofIntWithPrec ((n - 1) / 2) p).toRat < (Dyadic.ofOdd n (p + 1 : ℕ) hn).toRat ∧
      (Dyadic.ofOdd n (p + 1 : ℕ) hn).toRat < (Dyadic.ofIntWithPrec ((n + 1) / 2) p).toRat := by
  have h1 : 2 * ((n - 1) / 2) = n - 1 := by omega
  have h2 : 2 * ((n + 1) / 2) = n + 1 := by omega
  have hpow : ((2 : ℚ) ^ (-(p : ℤ))) = 2 * ((2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ))) := by
    have hexp : (-(p : ℤ)) = 1 + (-((p + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_one]
  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_ofOdd_eq_mul_two_pow,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, hpow]
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := zpow_two_neg_pos _
  have hL : (((n - 1) / 2 : ℤ) : ℚ) * (2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ))) =
      ((n : ℚ) - 1) * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
    have hq : ((2 : ℚ) * (((n - 1) / 2 : ℤ) : ℚ)) = (n : ℚ) - 1 := by exact_mod_cast h1
    rw [← mul_assoc, mul_comm (((n - 1) / 2 : ℤ) : ℚ) 2, hq]
  have hR : (((n + 1) / 2 : ℤ) : ℚ) * (2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ))) =
      ((n : ℚ) + 1) * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
    have hq : ((2 : ℚ) * (((n + 1) / 2 : ℤ) : ℚ)) = (n : ℚ) + 1 := by exact_mod_cast h2
    rw [← mul_assoc, mul_comm (((n + 1) / 2 : ℤ) : ℚ) 2, hq]
  rw [hL, hR]
  exact ⟨mul_lt_mul_of_pos_right (by linarith) hpos, mul_lt_mul_of_pos_right (by linarith) hpos⟩

private theorem dyadic_toRat_ofOdd_pos_option_lt (n : ℤ) (p : ℕ) (hn : n % 2 = 1) :
    (Dyadic.ofIntWithPrec ((n - 1) / 2) p).toRat <
      (Dyadic.ofIntWithPrec ((n + 1) / 2) p).toRat :=
  (dyadic_toRat_ofIntWithPrec_div_two_lt n p hn).1.trans
    (dyadic_toRat_ofIntWithPrec_div_two_lt n p hn).2

private theorem dyadic_toRat_eq_int_mul_zpow (x : Dyadic) (p : ℕ)
    (hx : dyadicMeasure x ≤ p + 1) :
    ∃ a : ℤ, x.toRat = a * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
  cases x with
  | zero => exact ⟨0, by simp⟩
  | ofOdd nx kx hnx =>
    have hkx : kx ≤ p + 1 := by simp only [dyadicMeasure] at hx; omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (p + 1 : ℤ) - kx = d := ⟨((p + 1 : ℤ) - kx).toNat, by omega⟩
    refine ⟨nx * 2 ^ d, ?_⟩
    rw [Dyadic.toRat_ofOdd_eq_mul_two_pow]
    have hpow : (2 : ℚ) ^ (-kx) = (2 : ℚ) ^ (d : ℤ) * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [hpow]; push_cast; rw [zpow_natCast, mul_assoc]

private theorem dyadic_between_exists_prec_le (x y : Dyadic) (hxy : x < y) (p : ℕ)
    (hx : dyadicMeasure x ≤ p + 1) (hy : dyadicMeasure y ≤ p + 1)
    (hmax : max (dyadicMeasure x) (dyadicMeasure y) = p + 1) :
    (dyadicMeasure x = p + 1 ∧ ∃ n : ℤ, ∃ hn : n % 2 = 1,
      x = Dyadic.ofOdd n (p + 1 : ℕ) hn ∧
        Dyadic.ofIntWithPrec ((n + 1) / 2) p ≤ y) ∨
    (dyadicMeasure y = p + 1 ∧ ∃ n : ℤ, ∃ hn : n % 2 = 1,
      y = Dyadic.ofOdd n (p + 1 : ℕ) hn ∧
        x ≤ Dyadic.ofIntWithPrec ((n - 1) / 2) p) := by
  obtain ⟨a, ha⟩ := dyadic_toRat_eq_int_mul_zpow x p hx
  obtain ⟨b, hb⟩ := dyadic_toRat_eq_int_mul_zpow y p hy
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := zpow_two_neg_pos _
  have hab : a < b := by
    have hlt := Dyadic.toRat_lt_toRat_iff.mpr hxy; rw [ha, hb] at hlt
    exact_mod_cast lt_of_mul_lt_mul_right hlt hpos.le
  rcases eq_or_lt_of_le hx with hxm | hxlt
  · rcases x with _ | ⟨nx, kx, hnx⟩
    · simp [dyadicMeasure] at hxm
    · have hkx : kx = (p + 1 : ℕ) := by simp only [dyadicMeasure] at hxm; omega
      subst hkx
      refine Or.inl ⟨hxm, nx, hnx, rfl, ?_⟩
      rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
      have hax : a = nx := by
        rw [Dyadic.toRat_ofOdd_eq_mul_two_pow] at ha
        exact_mod_cast mul_right_cancel₀ hpos.ne' ha.symm
      have hpow : (2 : ℚ) ^ (-(p : ℤ)) = 2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
        rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
      have hdiv : 2 * ((nx + 1) / 2) = nx + 1 := by omega
      rw [hb, hpow]
      have hq : (((nx + 1) / 2 : ℤ) : ℚ) * (2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ))) =
          ((nx + 1 : ℤ) : ℚ) * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
        have hq' : (2 : ℚ) * (((nx + 1) / 2 : ℤ) : ℚ) = ((nx + 1 : ℤ) : ℚ) := by
          exact_mod_cast hdiv
        rw [← mul_assoc, mul_comm (((nx + 1) / 2 : ℤ) : ℚ) 2, hq']
      rw [hq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast show nx + 1 ≤ b by omega) hpos.le
  · have hym : dyadicMeasure y = p + 1 := by omega
    rcases y with _ | ⟨ny, ky, hny⟩
    · simp [dyadicMeasure] at hym
    · have hky : ky = (p + 1 : ℕ) := by simp only [dyadicMeasure] at hym; omega
      subst hky
      refine Or.inr ⟨hym, ny, hny, rfl, ?_⟩
      rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
      have hby : b = ny := by
        rw [Dyadic.toRat_ofOdd_eq_mul_two_pow] at hb
        exact_mod_cast mul_right_cancel₀ hpos.ne' hb.symm
      have hpow : (2 : ℚ) ^ (-(p : ℤ)) = 2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
        rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
      have hdiv : 2 * ((ny - 1) / 2) = ny - 1 := by omega
      rw [ha, hpow]
      have hq : (((ny - 1) / 2 : ℤ) : ℚ) * (2 * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ))) =
          ((ny - 1 : ℤ) : ℚ) * (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) := by
        have hq' : (2 : ℚ) * (((ny - 1) / 2 : ℤ) : ℚ) = ((ny - 1 : ℤ) : ℚ) := by
          exact_mod_cast hdiv
        rw [← mul_assoc, mul_comm (((ny - 1) / 2 : ℤ) : ℚ) 2, hq']
      rw [hq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast show a ≤ ny - 1 by omega) hpos.le

private theorem dyadicToPGame_numeric_and_order_aux (m : ℕ) :
    (∀ d : Dyadic, dyadicMeasure d ≤ m → IsNumeric (dyadicToPGame d : PGame.{u})) ∧
      (∀ d₁ d₂ : Dyadic, dyadicMeasure d₁ ≤ m → dyadicMeasure d₂ ≤ m →
        ((dyadicToPGame d₁ : PGame.{u}) ≤ dyadicToPGame d₂ ↔ d₁ ≤ d₂)) := by
  induction m with
  | zero =>
    have hnum : ∀ d : Dyadic, dyadicMeasure d ≤ 0 → IsNumeric (dyadicToPGame d : PGame.{u}) := by
      intro d hd
      cases d with
      | zero => rw [Dyadic.zero_eq, dyadicToPGame_zero]; exact instIsNumericZero
      | ofOdd n k hn =>
        have hk : k ≤ 0 := by simp only [dyadicMeasure] at hd; omega
        rw [dyadicToPGame_ofOdd_nonpos n k hn hk]
        exact instIsNumericIntToPGame _
    refine ⟨hnum, fun d₁ d₂ hd₁ hd₂ ↦ ?_⟩
    have toIntVal : ∀ d : Dyadic, dyadicMeasure d ≤ 0 →
        ∃ z : ℤ, (dyadicToPGame d : PGame.{u}) = intToPGame z ∧ d = (z : Dyadic) := by
      intro d hd
      cases d with
      | zero => exact ⟨0, by simp, rfl⟩
      | ofOdd n k hn =>
        have hk : k ≤ 0 := by simp only [dyadicMeasure] at hd; omega
        refine ⟨n * 2 ^ (-k).toNat, dyadicToPGame_ofOdd_nonpos n k hn hk, ?_⟩
        rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast, Dyadic.toRat_ofOdd_eq_mul_two_pow]
        have hexp : (-k) = ((-k).toNat : ℤ) := by omega
        rw [hexp, zpow_natCast]; push_cast; rfl
    obtain ⟨z₁, hz₁_pg, hz₁_dy⟩ := toIntVal d₁ hd₁
    obtain ⟨z₂, hz₂_pg, hz₂_dy⟩ := toIntVal d₂ hd₂
    rw [hz₁_pg, hz₂_pg, intToPGame_le_iff, hz₁_dy, hz₂_dy, ← Dyadic.toRat_le_toRat_iff,
      Dyadic.toRat_intCast, Dyadic.toRat_intCast, Rat.intCast_le_intCast]
  | succ m ih =>
    have hnum : ∀ d : Dyadic, dyadicMeasure d ≤ m + 1 →
        IsNumeric (dyadicToPGame d : PGame.{u}) := by
      intro d hd
      cases d with
      | zero => rw [Dyadic.zero_eq, dyadicToPGame_zero]; exact instIsNumericZero
      | ofOdd n k hn =>
        by_cases hk : k ≤ 0
        · rw [dyadicToPGame_ofOdd_nonpos n k hn hk]; exact instIsNumericIntToPGame _
        · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
          have hpm : p ≤ m := by simp only [dyadicMeasure] at hd; omega
          have hdL : dyadicMeasure (Dyadic.ofIntWithPrec ((n - 1) / 2) p) ≤ m :=
            (dyadicMeasure_ofIntWithPrec_le ((n - 1) / 2) p).trans hpm
          have hdR : dyadicMeasure (Dyadic.ofIntWithPrec ((n + 1) / 2) p) ≤ m :=
            (dyadicMeasure_ofIntWithPrec_le ((n + 1) / 2) p).trans hpm
          have hnL := ih.1 _ hdL
          have hnR := ih.1 _ hdR
          have hlt_dy : Dyadic.ofIntWithPrec ((n - 1) / 2) p <
              Dyadic.ofIntWithPrec ((n + 1) / 2) p :=
            Dyadic.toRat_lt_toRat_iff.mp (dyadic_toRat_ofOdd_pos_option_lt n p hn)
          have hlt_pg : (dyadicToPGame (Dyadic.ofIntWithPrec ((n - 1) / 2) p) : PGame.{u}) <
              dyadicToPGame (Dyadic.ofIntWithPrec ((n + 1) / 2) p) := by
            rw [← @IsNumeric.not_le_iff_lt _ _ hnR hnL, ih.2 _ _ hdR hdL]
            exact not_le_of_gt hlt_dy
          rw [dyadicToPGame_ofOdd_pos n p hn]
          exact isNumeric_mk_iff.mpr ⟨fun _ _ ↦ hlt_pg, fun _ ↦ hnL, fun _ ↦ hnR⟩
    have hlt_dy : ∀ x y : Dyadic, dyadicMeasure x ≤ m + 1 → dyadicMeasure y ≤ m + 1 →
        x < y → (dyadicToPGame x : PGame.{u}) < dyadicToPGame y := by
      intro x y hx hy hxy
      rcases le_or_gt (max (dyadicMeasure x) (dyadicMeasure y)) m with hle_m | hgt_m
      · have hxm : dyadicMeasure x ≤ m := (le_max_left _ _).trans hle_m
        have hym : dyadicMeasure y ≤ m := (le_max_right _ _).trans hle_m
        have hx_num := ih.1 x hxm; have hy_num := ih.1 y hym
        rw [← @IsNumeric.not_le_iff_lt _ _ hy_num hx_num, ih.2 y x hym hxm]
        exact not_le_of_gt hxy
      · have hmax : max (dyadicMeasure x) (dyadicMeasure y) = m + 1 := by omega
        rcases dyadic_between_exists_prec_le x y hxy m hx hy hmax with
          ⟨_, nx, hnx, rfl, hRx⟩ | ⟨_, ny, hny, rfl, hxL⟩
        · have hx_num := hnum _ hx
          have hltR : (dyadicToPGame (Dyadic.ofOdd nx (m + 1 : ℕ) hnx) : PGame.{u}) <
              dyadicToPGame (Dyadic.ofIntWithPrec ((nx + 1) / 2) m) := by
            simpa only [dyadicToPGame_ofOdd_pos_moveRight] using
              @IsNumeric.lt_moveRight (dyadicToPGame (Dyadic.ofOdd nx (m + 1 : ℕ) hnx)) hx_num
                default
          have hRm := dyadicMeasure_ofIntWithPrec_le ((nx + 1) / 2) m
          rcases eq_or_lt_of_le hRx with heq | hlt
          · rw [← heq]; exact hltR
          · by_cases hym : dyadicMeasure y ≤ m
            · have hy_num := ih.1 y hym; have hR_num := ih.1 _ hRm
              exact hltR.trans_le ((ih.2 _ y hRm hym).mpr hlt.le)
            · have hym' : dyadicMeasure y = m + 1 := by omega
              rcases y with _ | ⟨ny, ky, hny⟩
              · simp [dyadicMeasure] at hym'
              · have hky : ky = (m + 1 : ℕ) := by simp only [dyadicMeasure] at hym'; omega
                subst hky
                have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ)) := zpow_two_neg_pos _
                have hq : (nx + 1 : ℤ) ≤ ny := by
                  have hr := Dyadic.toRat_le_toRat_iff.mpr hRx
                  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
                    Dyadic.toRat_ofOdd_eq_mul_two_pow] at hr
                  have hpow : (2 : ℚ) ^ (-(m : ℤ)) = 2 * (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ)) := by
                    rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
                  have hq'' : (2 : ℚ) * (((nx + 1) / 2 : ℤ) : ℚ) = ((nx + 1 : ℤ) : ℚ) := by
                    exact_mod_cast show 2 * ((nx + 1) / 2) = nx + 1 by omega
                  rw [hpow, ← mul_assoc, mul_comm (((nx + 1) / 2 : ℤ) : ℚ) 2, hq''] at hr
                  exact_mod_cast le_of_mul_le_mul_right hr hpos
                have hy_num := hnum _ hy
                have hL_lt_y : (dyadicToPGame (Dyadic.ofIntWithPrec ((ny - 1) / 2) m) :
                    PGame.{u}) < dyadicToPGame (Dyadic.ofOdd ny (m + 1 : ℕ) hny) := by
                  simpa only [dyadicToPGame_ofOdd_pos_moveLeft] using
                    @IsNumeric.moveLeft_lt (dyadicToPGame (Dyadic.ofOdd ny (m + 1 : ℕ) hny)) hy_num
                      default
                have hLm := dyadicMeasure_ofIntWithPrec_le ((ny - 1) / 2) m
                have hR_le_L : Dyadic.ofIntWithPrec ((nx + 1) / 2) m ≤
                    Dyadic.ofIntWithPrec ((ny - 1) / 2) m := by
                  rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
                    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
                  exact mul_le_mul_of_nonneg_right
                    (by exact_mod_cast show (nx + 1) / 2 ≤ (ny - 1) / 2 by omega)
                    (zpow_two_neg_pos _).le
                exact hltR.trans (((ih.2 _ _ hRm hLm).mpr hR_le_L).trans_lt hL_lt_y)
        · have hy_num := hnum _ hy
          have hltL : (dyadicToPGame (Dyadic.ofIntWithPrec ((ny - 1) / 2) m) : PGame.{u}) <
              dyadicToPGame (Dyadic.ofOdd ny (m + 1 : ℕ) hny) := by
            simpa only [dyadicToPGame_ofOdd_pos_moveLeft] using
              @IsNumeric.moveLeft_lt (dyadicToPGame (Dyadic.ofOdd ny (m + 1 : ℕ) hny)) hy_num
                default
          have hLm := dyadicMeasure_ofIntWithPrec_le ((ny - 1) / 2) m
          rcases eq_or_lt_of_le hxL with heq | hlt
          · rw [heq]; exact hltL
          · by_cases hxm : dyadicMeasure x ≤ m
            · exact ((ih.2 x _ hxm hLm).mpr hlt.le).trans_lt hltL
            · have hxm' : dyadicMeasure x = m + 1 := by omega
              rcases x with _ | ⟨nx, kx, hnx⟩
              · simp [dyadicMeasure] at hxm'
              · have hkx : kx = (m + 1 : ℕ) := by simp only [dyadicMeasure] at hxm'; omega
                subst hkx
                have hx_num := hnum _ hx
                have hx_lt_R : (dyadicToPGame (Dyadic.ofOdd nx (m + 1 : ℕ) hnx) : PGame.{u}) <
                    dyadicToPGame (Dyadic.ofIntWithPrec ((nx + 1) / 2) m) := by
                  simpa only [dyadicToPGame_ofOdd_pos_moveRight] using
                    @IsNumeric.lt_moveRight (dyadicToPGame (Dyadic.ofOdd nx (m + 1 : ℕ) hnx))
                      hx_num default
                have hRm := dyadicMeasure_ofIntWithPrec_le ((nx + 1) / 2) m
                have hpos : (0 : ℚ) < (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ)) := zpow_two_neg_pos _
                have hq : nx ≤ (ny - 1 : ℤ) := by
                  have hr := Dyadic.toRat_le_toRat_iff.mpr hxL
                  rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
                    Dyadic.toRat_ofOdd_eq_mul_two_pow] at hr
                  have hpow : (2 : ℚ) ^ (-(m : ℤ)) = 2 * (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ)) := by
                    rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
                  have hq'' : (2 : ℚ) * (((ny - 1) / 2 : ℤ) : ℚ) = ((ny - 1 : ℤ) : ℚ) := by
                    exact_mod_cast show 2 * ((ny - 1) / 2) = ny - 1 by omega
                  rw [hpow, ← mul_assoc, mul_comm (((ny - 1) / 2 : ℤ) : ℚ) 2, hq''] at hr
                  exact_mod_cast le_of_mul_le_mul_right hr hpos
                have hR_le_L : Dyadic.ofIntWithPrec ((nx + 1) / 2) m ≤
                    Dyadic.ofIntWithPrec ((ny - 1) / 2) m := by
                  rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
                    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
                  exact mul_le_mul_of_nonneg_right
                    (by exact_mod_cast show (nx + 1) / 2 ≤ (ny - 1) / 2 by omega)
                    (zpow_two_neg_pos _).le
                exact hx_lt_R.trans_le (((ih.2 _ _ hRm hLm).mpr hR_le_L).trans hltL.le)
    refine ⟨hnum, fun d₁ d₂ hd₁ hd₂ ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩⟩
    · by_contra hlt; rw [Dyadic.not_le] at hlt
      exact (hlt_dy d₂ d₁ hd₂ hd₁ hlt).not_ge hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hlt_dy d₁ d₂ hd₁ hd₂ hlt).le

/-- Every canonical dyadic pre-game `dyadicToPGame d` is numeric. -/
instance instIsNumericDyadicToPGame (d : Dyadic) : IsNumeric (dyadicToPGame d : PGame.{u}) :=
  (dyadicToPGame_numeric_and_order_aux (dyadicMeasure d)).1 d le_rfl

/-- `dyadicToPGame` preserves and reflects `≤`: `dyadicToPGame d₁ ≤ dyadicToPGame d₂ ↔ d₁ ≤ d₂`. -/
@[simp, grind =]
theorem dyadicToPGame_le_iff {d₁ d₂ : Dyadic} :
    (dyadicToPGame d₁ : PGame.{u}) ≤ dyadicToPGame d₂ ↔ d₁ ≤ d₂ :=
  (dyadicToPGame_numeric_and_order_aux (max (dyadicMeasure d₁) (dyadicMeasure d₂))).2 d₁ d₂
    (le_max_left _ _) (le_max_right _ _)

/-- `dyadicToPGame` preserves and reflects `<`. -/
@[simp, grind =]
theorem dyadicToPGame_lt_iff {d₁ d₂ : Dyadic} :
    (dyadicToPGame d₁ : PGame.{u}) < dyadicToPGame d₂ ↔ d₁ < d₂ := by
  rw [← IsNumeric.not_le_iff_lt, dyadicToPGame_le_iff, Dyadic.not_le]

/-- Two canonical dyadic pre-games are Conway-equivalent if and only if the dyadic rationals are
equal. -/
@[simp, grind =]
theorem dyadicToPGame_equiv_iff {d₁ d₂ : Dyadic} :
    (dyadicToPGame d₁ : PGame.{u}).Equiv (dyadicToPGame d₂) ↔ d₁ = d₂ := by
  rw [equiv_iff_le_and_ge, dyadicToPGame_le_iff, dyadicToPGame_le_iff, ← le_antisymm_iff]

private theorem dyadic_neg_zero : -(0 : Dyadic) = 0 := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_zero]
  exact _root_.neg_zero

private def dyadicToPGameNegRelabelling_aux :
    ∀ (m : ℕ) (d : Dyadic), dyadicMeasure d ≤ m →
      (dyadicToPGame (-d) : PGame.{u}).Relabelling (-(dyadicToPGame d))
  | 0, Dyadic.zero, _ => by
    change (dyadicToPGame (-(0 : Dyadic)) : PGame.{u}).Relabelling (-(dyadicToPGame 0))
    rw [dyadic_neg_zero, dyadicToPGame_zero, neg_zero]; exact Relabelling.refl _
  | 0, Dyadic.ofOdd n k hn, hd => by
    have hk : k ≤ 0 := by simp only [dyadicMeasure] at hd; omega
    have hneg_eq : -(Dyadic.ofOdd n k hn) = Dyadic.ofOdd (-n) k (by omega) := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_ofOdd_eq_mul_two_pow,
        Dyadic.toRat_ofOdd_eq_mul_two_pow]; push_cast; rw [neg_mul]
    rw [hneg_eq, dyadicToPGame_ofOdd_nonpos (-n) k _ hk, dyadicToPGame_ofOdd_nonpos n k hn hk,
      ← intToPGame_neg, neg_mul]
    exact Relabelling.refl _
  | m + 1, Dyadic.zero, _ => by
    change (dyadicToPGame (-(0 : Dyadic)) : PGame.{u}).Relabelling (-(dyadicToPGame 0))
    rw [dyadic_neg_zero, dyadicToPGame_zero, neg_zero]; exact Relabelling.refl _
  | m + 1, Dyadic.ofOdd n k hn, hd =>
    if hk : k ≤ 0 then by
      have hneg_eq : -(Dyadic.ofOdd n k hn) = Dyadic.ofOdd (-n) k (by omega) := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_ofOdd_eq_mul_two_pow,
          Dyadic.toRat_ofOdd_eq_mul_two_pow]; push_cast; rw [neg_mul]
      rw [hneg_eq, dyadicToPGame_ofOdd_nonpos (-n) k _ hk, dyadicToPGame_ofOdd_nonpos n k hn hk,
        ← intToPGame_neg, neg_mul]
      exact Relabelling.refl _
    else
      let p : ℕ := (k - 1).toNat
      have hk_eq : k = (p + 1 : ℕ) := by omega
      have hpm : p ≤ m := by simp only [dyadicMeasure] at hd; omega
      have hneg_eq : -(Dyadic.ofOdd n k hn) = Dyadic.ofOdd (-n) (p + 1 : ℕ) (by omega) := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_ofOdd_eq_mul_two_pow,
          Dyadic.toRat_ofOdd_eq_mul_two_pow, hk_eq]; push_cast; rw [neg_mul]
      have hpos_eq : Dyadic.ofOdd n k hn = Dyadic.ofOdd n (p + 1 : ℕ) hn := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_ofOdd_eq_mul_two_pow,
          Dyadic.toRat_ofOdd_eq_mul_two_pow, hk_eq]
      have hL_eq : Dyadic.ofIntWithPrec ((-n - 1) / 2) p =
          -(Dyadic.ofIntWithPrec ((n + 1) / 2) p) := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
          Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, show (-n - 1) / 2 = -((n + 1) / 2) by omega]
        push_cast; rw [neg_mul]
      have hR_eq : Dyadic.ofIntWithPrec ((-n + 1) / 2) p =
          -(Dyadic.ofIntWithPrec ((n - 1) / 2) p) := by
        rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
          Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, show (-n + 1) / 2 = -((n - 1) / 2) by omega]
        push_cast; rw [neg_mul]
      by
        rw [hneg_eq, hpos_eq, dyadicToPGame_ofOdd_pos (-n) p _, dyadicToPGame_ofOdd_pos n p hn]
        refine ⟨_root_.Equiv.refl PUnit.{u + 1}, _root_.Equiv.refl PUnit.{u + 1},
          fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [hL_eq]
          exact dyadicToPGameNegRelabelling_aux m _
            ((dyadicMeasure_ofIntWithPrec_le ((n + 1) / 2) p).trans hpm)
        · rw [hR_eq]
          exact dyadicToPGameNegRelabelling_aux m _
            ((dyadicMeasure_ofIntWithPrec_le ((n - 1) / 2) p).trans hpm)

/-- Negating a dyadic rational swaps Left and Right options of `dyadicToPGame` via a structural
`Relabelling`: `(dyadicToPGame (-d)).Relabelling (-(dyadicToPGame d))`. -/
def dyadicToPGameNegRelabelling (d : Dyadic) :
    (dyadicToPGame (-d) : PGame.{u}).Relabelling (-(dyadicToPGame d)) :=
  dyadicToPGameNegRelabelling_aux (dyadicMeasure d) d le_rfl

/-- Under `dyadicToPGameNegRelabelling d`, each Left option of `dyadicToPGame (-d)` is
Conway-equivalent to the negated corresponding Right option of `dyadicToPGame d`. -/
theorem dyadicToPGameNegRelabelling_moveLeft_equiv (d : Dyadic)
    (i : (dyadicToPGame (-d) : PGame.{u}).LeftMoves) :
    ((dyadicToPGame (-d) : PGame.{u}).moveLeft i).Equiv
      (-((dyadicToPGame d : PGame.{u}).moveRight
        (toLeftMovesNeg ((dyadicToPGameNegRelabelling d).equivLeft i)))) := by
  simpa only [moveLeft_neg'] using ((dyadicToPGameNegRelabelling d).moveLeft i).equiv

/-- Under `dyadicToPGameNegRelabelling d`, each Right option of `dyadicToPGame (-d)` is
Conway-equivalent to the negated corresponding Left option of `dyadicToPGame d`. -/
theorem dyadicToPGameNegRelabelling_moveRight_equiv (d : Dyadic)
    (j : (dyadicToPGame (-d) : PGame.{u}).RightMoves) :
    ((dyadicToPGame (-d) : PGame.{u}).moveRight j).Equiv
      (-((dyadicToPGame d : PGame.{u}).moveLeft
        (toRightMovesNeg ((dyadicToPGameNegRelabelling d).equivRight j)))) := by
  simpa only [moveRight_neg'] using ((dyadicToPGameNegRelabelling d).moveRightSymm j).equiv

/-- Negating a dyadic rational yields a Conway-equivalent negated canonical pre-game. -/
theorem dyadicToPGame_neg_equiv (d : Dyadic) :
    (dyadicToPGame (-d) : PGame.{u}).Equiv (-(dyadicToPGame d)) :=
  (dyadicToPGameNegRelabelling d).equiv

private theorem dyadicMeasure_neg (x : Dyadic) : dyadicMeasure (-x) = dyadicMeasure x := by
  cases x with
  | zero =>
    change dyadicMeasure (-(0 : Dyadic)) = dyadicMeasure (0 : Dyadic); rw [dyadic_neg_zero]
  | ofOdd nx kx hnx =>
    have hnegx : -(Dyadic.ofOdd nx kx hnx) = Dyadic.ofOdd (-nx) kx (by omega) := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_ofOdd_eq_mul_two_pow,
        Dyadic.toRat_ofOdd_eq_mul_two_pow]; push_cast; rw [neg_mul]
    rw [hnegx]; rfl

/-- When `k ≤ 0`, `Dyadic.ofOdd n k hn` equals the integer cast
`((n * 2 ^ (-k).toNat : ℤ) : Dyadic)`. -/
theorem dyadic_ofOdd_nonpos_eq_intCast (n k : ℤ) (hn : n % 2 = 1) (hk : k ≤ 0) :
    Dyadic.ofOdd n k hn = ((n * 2 ^ (-k).toNat : ℤ) : Dyadic) := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_intCast, Dyadic.toRat_ofOdd_eq_mul_two_pow]
  have hexp : (-k) = ((-k).toNat : ℤ) := by omega
  rw [hexp, zpow_natCast]; push_cast; rfl

/-- Any integer cast into `Dyadic` has `dyadicMeasure` equal to `0`. -/
@[simp, grind =]
theorem dyadicMeasure_intCast (z : ℤ) : dyadicMeasure (z : Dyadic) = 0 := by
  change dyadicMeasure (Dyadic.ofInt z) = 0
  rw [Dyadic.ofInt, Dyadic.ofIntWithPrec]; split_ifs <;> simp [dyadicMeasure]

private theorem dyadicMeasure_add_le (d₁ d₂ : Dyadic) :
    dyadicMeasure (d₁ + d₂) ≤ max (dyadicMeasure d₁) (dyadicMeasure d₂) := by
  let m : ℕ := max (dyadicMeasure d₁) (dyadicMeasure d₂)
  change dyadicMeasure (d₁ + d₂) ≤ m
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have toInt : ∀ d : Dyadic, dyadicMeasure d = 0 → ∃ z : ℤ, d = (z : Dyadic) := by
      intro d hd
      cases d with
      | zero => exact ⟨0, rfl⟩
      | ofOdd n k hn =>
        exact ⟨n * 2 ^ (-k).toNat, dyadic_ofOdd_nonpos_eq_intCast n k hn
          (by simp only [dyadicMeasure] at hd; omega)⟩
    obtain ⟨z₁, rfl⟩ := toInt d₁ (by omega)
    obtain ⟨z₂, rfl⟩ := toInt d₂ (by omega)
    have hcast : ((z₁ : Dyadic) + (z₂ : Dyadic)) = ((z₁ + z₂ : ℤ) : Dyadic) := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_intCast, Dyadic.toRat_intCast,
        Dyadic.toRat_intCast]; push_cast; rfl
    rw [hcast, hm, dyadicMeasure_intCast]
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, m = p + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a, ha⟩ := dyadic_toRat_eq_int_mul_zpow d₁ p (by omega)
    obtain ⟨b, hb⟩ := dyadic_toRat_eq_int_mul_zpow d₂ p (by omega)
    have hsum : d₁ + d₂ = Dyadic.ofIntWithPrec (a + b) (p + 1) := by
      rw [← Dyadic.toRat_inj, Dyadic.toRat_add, ha, hb,
        Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ← add_mul]; push_cast; rfl
    rw [hsum, hp]; exact dyadicMeasure_ofIntWithPrec_le (a + b) (p + 1)

private def dyadicIntAbs (d : Dyadic) : ℕ :=
  match d with
  | Dyadic.zero => 0
  | Dyadic.ofOdd n k _ => if k ≤ 0 then (n * 2 ^ (-k).toNat).natAbs else 0

private theorem dyadicIntAbs_intCast (z : ℤ) : dyadicIntAbs (z : Dyadic) = z.natAbs := by
  have h0 : (z : Dyadic).toRat = (z : ℚ) := Dyadic.toRat_intCast z
  cases hd : (z : Dyadic) with
  | zero =>
    have hz : z = 0 := by exact_mod_cast (show (z : ℚ) = 0 by rw [← h0, hd]; rfl)
    subst hz; rfl
  | ofOdd n k hn =>
    have hq : ((n : ℚ) * (2 : ℚ) ^ (-k)) = (z : ℚ) := by
      rw [← h0, hd, Dyadic.toRat_ofOdd_eq_mul_two_pow]
    have hk : k ≤ 0 := by
      by_contra hgt; push Not at hgt
      obtain ⟨p, hp⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨k.toNat - 1, by omega⟩
      rw [hp] at hq
      have hpow : (2 : ℚ) ^ (-((p + 1 : ℕ) : ℤ)) = ((2 : ℚ) ^ (p + 1))⁻¹ := by
        rw [zpow_neg, zpow_natCast]
      rw [hpow, mul_inv_eq_iff_eq_mul₀ (by positivity)] at hq
      have hz_eq : n = z * 2 ^ (p + 1) := by exact_mod_cast hq
      have hdvd : (2 : ℤ) ∣ n := by
        rw [hz_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.succ_ne_zero p)) z
      omega
    have heq : n * 2 ^ (-k).toNat = z := by
      have hexp : (-k) = ((-k).toNat : ℤ) := by omega
      rw [hexp, zpow_natCast] at hq; exact_mod_cast hq
    simp only [dyadicIntAbs, hk, ↓reduceIte, heq]

private theorem moveLeft_mem_of_eq {x y : PGame.{u}} (h : x = y) (i : x.LeftMoves) :
    ∃ j : y.LeftMoves, x.moveLeft i = y.moveLeft j := by subst h; exact ⟨i, rfl⟩

private theorem moveRight_mem_of_eq {x y : PGame.{u}} (h : x = y) (i : x.RightMoves) :
    ∃ j : y.RightMoves, x.moveRight i = y.moveRight j := by subst h; exact ⟨i, rfl⟩

private theorem dyadicToPGame_moveLeft_lt_dyadic (d : Dyadic) (m : ℕ) (hd : dyadicMeasure d ≤ m)
    (i : (dyadicToPGame d : PGame.{u}).LeftMoves) :
    ∃ d' : Dyadic, (dyadicToPGame d : PGame.{u}).moveLeft i = dyadicToPGame d' ∧ d' < d ∧
      ((m = 0 ∧ dyadicMeasure d' = 0 ∧ dyadicIntAbs d' < dyadicIntAbs d) ∨
        (0 < m ∧ dyadicMeasure d' ≤ m - 1)) := by
  cases d with
  | zero =>
    exact (show IsEmpty (dyadicToPGame Dyadic.zero : PGame.{u}).LeftMoves by
      change IsEmpty (dyadicToPGame 0 : PGame.{u}).LeftMoves
      rw [dyadicToPGame_zero]; exact instIsEmptyLeftMovesZero).false i |>.elim
  | ofOdd n k hn =>
    by_cases hk : k ≤ 0
    · let z : ℤ := n * 2 ^ (-k).toNat
      have hz_dy : Dyadic.ofOdd n k hn = (z : Dyadic) := dyadic_ofOdd_nonpos_eq_intCast n k hn hk
      obtain ⟨i', hi'⟩ := moveLeft_mem_of_eq (dyadicToPGame_ofOdd_nonpos n k hn hk) i
      have hzp : 0 < z := by
        by_contra hle; push Not at hle
        rcases Int.eq_nat_or_neg z with ⟨a, _ | ha⟩
        · exact (show IsEmpty (intToPGame z : PGame.{u}).LeftMoves by
            rw [show z = 0 by omega, intToPGame_zero]; exact instIsEmptyLeftMovesZero).false i'
        · rcases a with _ | a
          · exact (show IsEmpty (intToPGame z : PGame.{u}).LeftMoves by
              rw [show z = 0 by omega, intToPGame_zero]; exact instIsEmptyLeftMovesZero).false i'
          · exact (show IsEmpty (intToPGame z : PGame.{u}).LeftMoves by
              rw [ha, show -((a + 1 : ℕ) : ℤ) = -((a : ℤ) + 1) by omega,
                leftMoves_intToPGame_neg_natCast_succ]; infer_instance).false i'
      obtain ⟨a, ha⟩ : ∃ a : ℕ, z = ((a : ℤ) + 1) := ⟨z.toNat - 1, by omega⟩
      obtain ⟨i'', hi''⟩ := moveLeft_mem_of_eq (congrArg intToPGame ha) i'
      refine ⟨((a : ℤ) : Dyadic),
        by rw [hi', hi'', intToPGame_natCast_succ_moveLeft, dyadicToPGame_intCast],
        by rw [hz_dy, ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_intCast, Dyadic.toRat_intCast]
           exact_mod_cast show (a : ℤ) < z by omega, ?_⟩
      rcases m with _ | m
      · refine Or.inl ⟨rfl, dyadicMeasure_intCast a, ?_⟩
        rw [dyadicIntAbs_intCast, show dyadicIntAbs (Dyadic.ofOdd n k hn) = z.natAbs by
          simp [dyadicIntAbs, hk, z]]; omega
      · exact Or.inr ⟨Nat.succ_pos m, by rw [dyadicMeasure_intCast]; exact Nat.zero_le _⟩
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
      refine ⟨Dyadic.ofIntWithPrec ((n - 1) / 2) p, dyadicToPGame_ofOdd_pos_moveLeft n p hn i,
        Dyadic.toRat_lt_toRat_iff.mp (dyadic_toRat_ofIntWithPrec_div_two_lt n p hn).1,
        Or.inr ⟨by simp only [dyadicMeasure] at hd; omega,
          (dyadicMeasure_ofIntWithPrec_le ((n - 1) / 2) p).trans
            (by simp only [dyadicMeasure] at hd; omega)⟩⟩

private theorem dyadicToPGame_moveRight_gt_dyadic (d : Dyadic) (m : ℕ) (hd : dyadicMeasure d ≤ m)
    (j : (dyadicToPGame d : PGame.{u}).RightMoves) :
    ∃ d' : Dyadic, (dyadicToPGame d : PGame.{u}).moveRight j = dyadicToPGame d' ∧ d < d' ∧
      ((m = 0 ∧ dyadicMeasure d' = 0 ∧ dyadicIntAbs d' < dyadicIntAbs d) ∨
        (0 < m ∧ dyadicMeasure d' ≤ m - 1)) := by
  cases d with
  | zero =>
    exact (show IsEmpty (dyadicToPGame Dyadic.zero : PGame.{u}).RightMoves by
      change IsEmpty (dyadicToPGame 0 : PGame.{u}).RightMoves
      rw [dyadicToPGame_zero]; exact instIsEmptyRightMovesZero).false j |>.elim
  | ofOdd n k hn =>
    by_cases hk : k ≤ 0
    · let z : ℤ := n * 2 ^ (-k).toNat
      have hz_dy : Dyadic.ofOdd n k hn = (z : Dyadic) := dyadic_ofOdd_nonpos_eq_intCast n k hn hk
      obtain ⟨j', hj'⟩ := moveRight_mem_of_eq (dyadicToPGame_ofOdd_nonpos n k hn hk) j
      have hzn : z < 0 := by
        by_contra hge; push Not at hge
        obtain ⟨a, ha⟩ : ∃ a : ℕ, z = (a : ℤ) := ⟨z.toNat, by omega⟩
        exact (show IsEmpty (intToPGame z : PGame.{u}).RightMoves by
          rw [ha, intToPGame_ofNat, rightMoves_natToPGame]; infer_instance).false j'
      obtain ⟨a, ha⟩ : ∃ a : ℕ, z = -((a : ℤ) + 1) := ⟨(-z).toNat - 1, by omega⟩
      obtain ⟨j'', hj''⟩ := moveRight_mem_of_eq (congrArg intToPGame ha) j'
      refine ⟨((-(a : ℤ) : ℤ) : Dyadic),
        by rw [hj', hj'', intToPGame_neg_natCast_succ_moveRight, dyadicToPGame_intCast],
        by rw [hz_dy, ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_intCast, Dyadic.toRat_intCast]
           exact_mod_cast show z < -(a : ℤ) by omega, ?_⟩
      rcases m with _ | m
      · refine Or.inl ⟨rfl, dyadicMeasure_intCast (-(a : ℤ)), ?_⟩
        rw [dyadicIntAbs_intCast, show dyadicIntAbs (Dyadic.ofOdd n k hn) = z.natAbs by
          simp [dyadicIntAbs, hk, z]]; omega
      · exact Or.inr ⟨Nat.succ_pos m, by rw [dyadicMeasure_intCast]; exact Nat.zero_le _⟩
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
      refine ⟨Dyadic.ofIntWithPrec ((n + 1) / 2) p, dyadicToPGame_ofOdd_pos_moveRight n p hn j,
        Dyadic.toRat_lt_toRat_iff.mp (dyadic_toRat_ofIntWithPrec_div_two_lt n p hn).2,
        Or.inr ⟨by simp only [dyadicMeasure] at hd; omega,
          (dyadicMeasure_ofIntWithPrec_le ((n + 1) / 2) p).trans
            (by simp only [dyadicMeasure] at hd; omega)⟩⟩

private theorem dyadic_add_lt_add_left {a b : Dyadic} (h : a < b) (c : Dyadic) : a + c < b + c := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add, Dyadic.toRat_add]
  exact add_lt_add_left (Dyadic.toRat_lt_toRat_iff.mpr h) c.toRat

private theorem dyadic_add_lt_add_right {a b : Dyadic} (h : a < b) (c : Dyadic) :
    c + a < c + b := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_add, Dyadic.toRat_add]
  exact add_lt_add_right (Dyadic.toRat_lt_toRat_iff.mpr h) c.toRat

private theorem dyadic_neg_add (a b : Dyadic) : -(a + b) = -a + -b := by
  rw [← Dyadic.toRat_inj, Dyadic.toRat_neg, Dyadic.toRat_add, Dyadic.toRat_add,
    Dyadic.toRat_neg, Dyadic.toRat_neg]
  exact _root_.neg_add a.toRat b.toRat

private theorem dyadic_neg_lt_neg {a b : Dyadic} (h : a < b) : -b < -a := by
  rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg, Dyadic.toRat_neg]
  exact _root_.neg_lt_neg (Dyadic.toRat_lt_toRat_iff.mpr h)

private theorem dyadic_add_left_option_le_step (d₁ d₂ d' : Dyadic) (n₂ : ℤ) (hn₂ : n₂ % 2 = 1)
    (p₂ : ℕ) (hd₂ : d₂ = Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂) (hd' : d' < d₁ + d₂)
    (hm_d' : dyadicMeasure d' ≤ p₂) (hd1_le : dyadicMeasure d₁ ≤ p₂) :
    d' ≤ d₁ + Dyadic.ofIntWithPrec ((n₂ - 1) / 2) p₂ := by
  subst hd₂
  have hlt_L : d' - d₁ < Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂ := by
    rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_sub]
    have := Dyadic.toRat_lt_toRat_iff.mpr hd'; rw [Dyadic.toRat_add] at this; linarith
  have hd'm : dyadicMeasure (d' - d₁) ≤ p₂ := by
    change dyadicMeasure (d' + -d₁) ≤ p₂
    have hadd := dyadicMeasure_add_le d' (-d₁); rw [dyadicMeasure_neg] at hadd
    exact hadd.trans (max_le hm_d' hd1_le)
  have hL_le : d' - d₁ ≤ Dyadic.ofIntWithPrec ((n₂ - 1) / 2) p₂ := by
    have hmax : max (dyadicMeasure (d' - d₁))
        (dyadicMeasure (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂)) = p₂ + 1 := by
      have h2m : dyadicMeasure (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂) = p₂ + 1 := by
        simp [dyadicMeasure]
      omega
    rcases dyadic_between_exists_prec_le (d' - d₁)
        (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂) hlt_L p₂ (hd'm.trans (Nat.le_succ p₂))
        (by simp [dyadicMeasure]) hmax with ⟨_, _⟩ | ⟨_, ny, _, heq, hle⟩
    · exfalso; omega
    · have : ny = n₂ := by cases heq; rfl
      subst this; exact hle
  rw [← Dyadic.toRat_le_toRat_iff, Dyadic.toRat_add]
  have := Dyadic.toRat_le_toRat_iff.mpr hL_le; rw [Dyadic.toRat_sub] at this; linarith

private theorem dyadic_add_left_option_le (d₁ d₂ d' : Dyadic) (hd' : d' < d₁ + d₂)
    (hm_d' : dyadicMeasure d' ≤ max (dyadicMeasure d₁) (dyadicMeasure d₂) - 1)
    (hpos : 0 < dyadicMeasure d₁ + dyadicMeasure d₂) :
    (∃ d₁' : Dyadic, dyadicMeasure d₁' < dyadicMeasure d₁ ∧ d' ≤ d₁' + d₂ ∧
      (dyadicToPGame d₁' : PGame.{u}) < dyadicToPGame d₁) ∨
    (∃ d₂' : Dyadic, dyadicMeasure d₂' < dyadicMeasure d₂ ∧ d' ≤ d₁ + d₂' ∧
      (dyadicToPGame d₂' : PGame.{u}) < dyadicToPGame d₂) := by
  rcases lt_or_ge (dyadicMeasure d₁) (dyadicMeasure d₂) with h12 | h21
  · have hd2_pos : 0 < dyadicMeasure d₂ := by omega
    rcases d₂ with _ | ⟨n₂, k₂, hn₂⟩
    · simp [dyadicMeasure] at hd2_pos
    · have hk₂ : ¬ k₂ ≤ 0 := by simp [dyadicMeasure] at hd2_pos; omega
      obtain ⟨p₂, rfl⟩ : ∃ p₂ : ℕ, k₂ = (p₂ + 1 : ℕ) := ⟨(k₂ - 1).toNat, by omega⟩
      have hmax_p : max (dyadicMeasure d₁) (dyadicMeasure (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂)) =
          p₂ + 1 := by simp only [dyadicMeasure] at h12 ⊢; omega
      have hd1_le : dyadicMeasure d₁ ≤ p₂ := by
        have h2m : dyadicMeasure (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂) = p₂ + 1 := by
          simp [dyadicMeasure]
        omega
      refine Or.inr ⟨Dyadic.ofIntWithPrec ((n₂ - 1) / 2) p₂, ?_,
        dyadic_add_left_option_le_step d₁ (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂) d'
          n₂ hn₂ p₂ rfl hd' (by rw [hmax_p] at hm_d'; exact hm_d') hd1_le, ?_⟩
      · have h1 := dyadicMeasure_ofIntWithPrec_le ((n₂ - 1) / 2) p₂
        change dyadicMeasure (Dyadic.ofIntWithPrec ((n₂ - 1) / 2) p₂) <
          dyadicMeasure (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂)
        simp only [dyadicMeasure] at h1 ⊢; omega
      · simpa only [dyadicToPGame_ofOdd_pos_moveLeft] using
          IsNumeric.moveLeft_lt (dyadicToPGame (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂))
            (default : (dyadicToPGame (Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂) : PGame.{u}).LeftMoves)
  · have hd1_pos : 0 < dyadicMeasure d₁ := by omega
    rcases d₁ with _ | ⟨n₁, k₁, hn₁⟩
    · simp [dyadicMeasure] at hd1_pos
    · have hk₁ : ¬ k₁ ≤ 0 := by simp [dyadicMeasure] at hd1_pos; omega
      obtain ⟨p₁, rfl⟩ : ∃ p₁ : ℕ, k₁ = (p₁ + 1 : ℕ) := ⟨(k₁ - 1).toNat, by omega⟩
      have hmax_p : max (dyadicMeasure (Dyadic.ofOdd n₁ (p₁ + 1 : ℕ) hn₁)) (dyadicMeasure d₂) =
          p₁ + 1 := by simp only [dyadicMeasure] at h21 ⊢; omega
      rcases eq_or_lt_of_le h21 with heq21 | hlt21
      · have hp1_meas : dyadicMeasure d₂ = p₁ + 1 := by
          simp only [dyadicMeasure] at heq21 ⊢; omega
        rcases d₂ with _ | ⟨n₂, k₂, hn₂⟩
        · simp [dyadicMeasure] at hp1_meas
        · have hk₂ : ¬ k₂ ≤ 0 := by simp [dyadicMeasure] at hp1_meas; omega
          obtain ⟨p₂, rfl⟩ : ∃ p₂ : ℕ, k₂ = (p₂ + 1 : ℕ) := ⟨(k₂ - 1).toNat, by omega⟩
          have hp_eq : p₂ = p₁ := by simp only [dyadicMeasure] at hp1_meas; omega
          subst hp_eq
          have hd'm_p2 : dyadicMeasure d' ≤ p₂ := by rw [hmax_p] at hm_d'; exact hm_d'
          have hL1 : d' ≤ Dyadic.ofIntWithPrec ((n₁ - 1) / 2) p₂ +
              Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂ := by
            obtain ⟨a, ha⟩ := dyadic_toRat_eq_int_mul_zpow d' p₂ (hd'm_p2.trans (Nat.le_succ p₂))
            have hsum_val : (Dyadic.ofOdd n₁ (p₂ + 1 : ℕ) hn₁ +
                Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂).toRat =
                ((n₁ + n₂ : ℤ) : ℚ) * (2 : ℚ) ^ (-((p₂ + 1 : ℕ) : ℤ)) := by
              rw [Dyadic.toRat_add, Dyadic.toRat_ofOdd_eq_mul_two_pow,
                Dyadic.toRat_ofOdd_eq_mul_two_pow, ← add_mul]; push_cast; rfl
            have hpos_q : (0 : ℚ) < (2 : ℚ) ^ (-((p₂ + 1 : ℕ) : ℤ)) := zpow_two_neg_pos _
            have hpow : (2 : ℚ) ^ (-(p₂ : ℤ)) = 2 * (2 : ℚ) ^ (-((p₂ + 1 : ℕ) : ℤ)) := by
              rw [← zpow_one_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; congr 1; omega
            have ha_even : 2 ∣ a := by
              obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, d'.toRat = a₀ * (2 : ℚ) ^ (-(p₂ : ℤ)) := by
                cases d' with
                | zero => exact ⟨0, by simp⟩
                | ofOdd nx kx hnx =>
                  have hkx : kx ≤ p₂ := by simp only [dyadicMeasure] at hd'm_p2; omega
                  obtain ⟨d, _⟩ : ∃ d : ℕ, (p₂ : ℤ) - kx = d := ⟨((p₂ : ℤ) - kx).toNat, by omega⟩
                  refine ⟨nx * 2 ^ d, ?_⟩
                  rw [Dyadic.toRat_ofOdd_eq_mul_two_pow,
                    show (2 : ℚ) ^ (-kx) = (2 : ℚ) ^ (d : ℤ) * (2 : ℚ) ^ (-(p₂ : ℤ)) by
                      rw [← zpow_add₀ (by norm_num)]; congr 1; omega]
                  push_cast; rw [zpow_natCast, mul_assoc]
              rw [ha₀, hpow, ← mul_assoc] at ha
              have hmul := mul_right_cancel₀ hpos_q.ne' ha.symm
              exact ⟨a₀, by exact_mod_cast (by push_cast; linarith : (a : ℚ) = ((2 * a₀ : ℤ) : ℚ))⟩
            obtain ⟨a₀, rfl⟩ := ha_even
            have hlt_int : 2 * a₀ < n₁ + n₂ := by
              have hlt_q := Dyadic.toRat_lt_toRat_iff.mpr hd'; rw [ha, hsum_val] at hlt_q
              exact_mod_cast lt_of_mul_lt_mul_right hlt_q hpos_q.le
            have h1_eq : (Dyadic.ofIntWithPrec ((n₁ - 1) / 2) p₂ +
                Dyadic.ofOdd n₂ (p₂ + 1 : ℕ) hn₂).toRat =
                ((n₁ - 1 + n₂ : ℤ) : ℚ) * (2 : ℚ) ^ (-((p₂ + 1 : ℕ) : ℤ)) := by
              rw [Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
                Dyadic.toRat_ofOdd_eq_mul_two_pow, hpow]
              have hq : (2 : ℚ) * (((n₁ - 1) / 2 : ℤ) : ℚ) = ((n₁ - 1 : ℤ) : ℚ) := by
                exact_mod_cast show 2 * ((n₁ - 1) / 2) = n₁ - 1 by omega
              rw [← mul_assoc (((n₁ - 1) / 2 : ℤ) : ℚ) 2,
                mul_comm (((n₁ - 1) / 2 : ℤ) : ℚ) 2, hq, ← add_mul]; push_cast; rfl
            rw [← Dyadic.toRat_le_toRat_iff, ha, h1_eq]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast show 2 * a₀ ≤ n₁ - 1 + n₂ by omega) hpos_q.le
          refine Or.inl ⟨Dyadic.ofIntWithPrec ((n₁ - 1) / 2) p₂, ?_, hL1, ?_⟩
          · have h1 := dyadicMeasure_ofIntWithPrec_le ((n₁ - 1) / 2) p₂
            change dyadicMeasure (Dyadic.ofIntWithPrec ((n₁ - 1) / 2) p₂) <
              dyadicMeasure (Dyadic.ofOdd n₁ (p₂ + 1 : ℕ) hn₁)
            simp only [dyadicMeasure] at h1 ⊢; omega
          · simpa only [dyadicToPGame_ofOdd_pos_moveLeft] using
              IsNumeric.moveLeft_lt (dyadicToPGame (Dyadic.ofOdd n₁ (p₂ + 1 : ℕ) hn₁))
                (default : (dyadicToPGame (Dyadic.ofOdd n₁ (p₂ + 1 : ℕ) hn₁) :
                  PGame.{u}).LeftMoves)
      · have hd2_le : dyadicMeasure d₂ ≤ p₁ := by
          have h1m : dyadicMeasure (Dyadic.ofOdd n₁ (p₁ + 1 : ℕ) hn₁) = p₁ + 1 := by
            simp [dyadicMeasure]
          omega
        have hsum_le := dyadic_add_left_option_le_step d₂ (Dyadic.ofOdd n₁ (p₁ + 1 : ℕ) hn₁) d'
          n₁ hn₁ p₁ rfl (by rw [add_comm]; exact hd') (by rw [hmax_p] at hm_d'; exact hm_d')
          hd2_le
        rw [add_comm] at hsum_le
        refine Or.inl ⟨Dyadic.ofIntWithPrec ((n₁ - 1) / 2) p₁, ?_, hsum_le, ?_⟩
        · have h1 := dyadicMeasure_ofIntWithPrec_le ((n₁ - 1) / 2) p₁
          change dyadicMeasure (Dyadic.ofIntWithPrec ((n₁ - 1) / 2) p₁) <
            dyadicMeasure (Dyadic.ofOdd n₁ (p₁ + 1 : ℕ) hn₁)
          simp only [dyadicMeasure] at h1 ⊢; omega
        · simpa only [dyadicToPGame_ofOdd_pos_moveLeft] using
            IsNumeric.moveLeft_lt (dyadicToPGame (Dyadic.ofOdd n₁ (p₁ + 1 : ℕ) hn₁))
              (default : (dyadicToPGame (Dyadic.ofOdd n₁ (p₁ + 1 : ℕ) hn₁) : PGame.{u}).LeftMoves)

private theorem dyadicToPGame_add_equiv_aux (M : ℕ) :
    ∀ K : ℕ, ∀ d₁ d₂ : Dyadic,
      dyadicMeasure d₁ + dyadicMeasure d₂ ≤ M → dyadicIntAbs d₁ + dyadicIntAbs d₂ ≤ K →
      (dyadicToPGame (d₁ + d₂) : PGame.{u}).Equiv (dyadicToPGame d₁ + dyadicToPGame d₂) := by
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ihK =>
      intro d₁ d₂ hM hK
      rcases Nat.eq_zero_or_pos (dyadicMeasure d₁ + dyadicMeasure d₂) with h0 | hpos
      · have toInt : ∀ d : Dyadic, dyadicMeasure d = 0 →
            ∃ z : ℤ, (dyadicToPGame d : PGame.{u}) = intToPGame z ∧ d = (z : Dyadic) := by
          intro d hd
          cases d with
          | zero => exact ⟨0, by simp, rfl⟩
          | ofOdd n k hn =>
            exact ⟨n * 2 ^ (-k).toNat, dyadicToPGame_ofOdd_nonpos n k hn
              (by simp only [dyadicMeasure] at hd; omega),
              dyadic_ofOdd_nonpos_eq_intCast n k hn (by simp only [dyadicMeasure] at hd; omega)⟩
        obtain ⟨z₁, hz₁_pg, hz₁_dy⟩ := toInt d₁ (by omega)
        obtain ⟨z₂, hz₂_pg, hz₂_dy⟩ := toInt d₂ (by omega)
        have hcast : ((z₁ : Dyadic) + (z₂ : Dyadic)) = ((z₁ + z₂ : ℤ) : Dyadic) := by
          rw [← Dyadic.toRat_inj, Dyadic.toRat_add, Dyadic.toRat_intCast, Dyadic.toRat_intCast,
            Dyadic.toRat_intCast]; push_cast; rfl
        rw [hz₁_pg, hz₂_pg, hz₁_dy, hz₂_dy, hcast, dyadicToPGame_intCast]
        exact intToPGame_add_equiv z₁ z₂
      · have hm_sum := dyadicMeasure_add_le d₁ d₂
        have hleft_bound : ∀ x₁ x₂ y' : Dyadic, dyadicMeasure x₁ + dyadicMeasure x₂ ≤ M →
            0 < dyadicMeasure x₁ + dyadicMeasure x₂ →
            y' < x₁ + x₂ → dyadicMeasure y' ≤ max (dyadicMeasure x₁) (dyadicMeasure x₂) - 1 →
            (dyadicToPGame y' : PGame.{u}) < dyadicToPGame x₁ + dyadicToPGame x₂ := by
          intro x₁ x₂ y' _ hxpos hy' hmy'
          rcases dyadic_add_left_option_le x₁ x₂ y' hy' hmy' hxpos with
            ⟨x₁', _, hle₁, hlt₁⟩ | ⟨x₂', _, hle₂, hlt₂⟩
          · have heq := ihM _ (by omega) (dyadicIntAbs x₁' + dyadicIntAbs x₂) x₁' x₂ le_rfl le_rfl
            exact (dyadicToPGame_le_iff.mpr hle₁).trans_lt
              ((heq.lt_congr (Equiv.refl _)).mpr ((add_lt_add_iff_right _).mpr hlt₁))
          · have heq := ihM _ (by omega) (dyadicIntAbs x₁ + dyadicIntAbs x₂') x₁ x₂' le_rfl le_rfl
            exact (dyadicToPGame_le_iff.mpr hle₂).trans_lt
              ((heq.lt_congr (Equiv.refl _)).mpr ((add_lt_add_iff_left _).mpr hlt₂))
        have ih_step : ∀ x₁ x₂ d₁' d₂' : Dyadic, dyadicMeasure x₁ + dyadicMeasure x₂ ≤ M →
            dyadicIntAbs x₁ + dyadicIntAbs x₂ ≤ K →
            (dyadicMeasure d₁' < dyadicMeasure x₁ ∧ d₂' = x₂) ∨
            (dyadicMeasure d₁' = dyadicMeasure x₁ ∧ dyadicIntAbs d₁' < dyadicIntAbs x₁ ∧
              d₂' = x₂) ∨
            (dyadicMeasure d₂' < dyadicMeasure x₂ ∧ d₁' = x₁) ∨
            (dyadicMeasure d₂' = dyadicMeasure x₂ ∧ dyadicIntAbs d₂' < dyadicIntAbs x₂ ∧
              d₁' = x₁) →
            (dyadicToPGame (d₁' + d₂') : PGame.{u}).Equiv
              (dyadicToPGame d₁' + dyadicToPGame d₂') := by
          intro x₁ x₂ d₁' d₂' hxM hxK hstep
          rcases hstep with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
          · exact ihM _ (by omega) _ d₁' d₂' le_rfl le_rfl
          · exact ihK _ (by omega) d₁' d₂' (by omega) le_rfl
          · exact ihM _ (by omega) _ d₁' d₂' le_rfl le_rfl
          · exact ihK _ (by omega) d₁' d₂' (by omega) le_rfl
        refine equiv_iff_le_and_ge.mpr
          ⟨IsNumeric.le_iff_forall_lt.mpr ⟨fun i ↦ ?_, forall_rightMoves_add.mpr ⟨fun j₁ ↦ ?_,
            fun j₂ ↦ ?_⟩⟩,
          IsNumeric.le_iff_forall_lt.mpr ⟨forall_leftMoves_add.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩,
            fun j ↦ ?_⟩⟩
        · obtain ⟨d', hd', hlt_d', hmeas_d'⟩ := dyadicToPGame_moveLeft_lt_dyadic (d₁ + d₂)
            (max (dyadicMeasure d₁) (dyadicMeasure d₂)) hm_sum i
          rw [hd']; rcases hmeas_d' with ⟨_, _⟩ | ⟨_, hle'⟩
          · exfalso; omega
          · exact hleft_bound d₁ d₂ d' hM hpos hlt_d' hle'
        · obtain ⟨d₁', hd₁', hgt₁, hmeas₁⟩ :=
            dyadicToPGame_moveRight_gt_dyadic d₁ (dyadicMeasure d₁) le_rfl j₁
          rw [add_moveRight_inl, hd₁']
          have heq := ih_step d₁ d₂ d₁' d₂ hM hK (by
            rcases hmeas₁ with ⟨_, _, ha⟩ | ⟨_, _⟩
            · exact Or.inr (Or.inl ⟨by omega, ha, rfl⟩)
            · exact Or.inl ⟨by omega, rfl⟩)
          exact ((Equiv.refl _).lt_congr heq.symm).mpr
            (dyadicToPGame_lt_iff.mpr (dyadic_add_lt_add_left hgt₁ d₂))
        · obtain ⟨d₂', hd₂', hgt₂, hmeas₂⟩ :=
            dyadicToPGame_moveRight_gt_dyadic d₂ (dyadicMeasure d₂) le_rfl j₂
          rw [add_moveRight_inr, hd₂']
          have heq := ih_step d₁ d₂ d₁ d₂' hM hK (by
            rcases hmeas₂ with ⟨_, _, ha⟩ | ⟨_, _⟩
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, ha, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
          exact ((Equiv.refl _).lt_congr heq.symm).mpr
            (dyadicToPGame_lt_iff.mpr (dyadic_add_lt_add_right hgt₂ d₁))
        · obtain ⟨d₁', hd₁', hlt₁, hmeas₁⟩ :=
            dyadicToPGame_moveLeft_lt_dyadic d₁ (dyadicMeasure d₁) le_rfl i
          rw [add_moveLeft_inl, hd₁']
          have heq := ih_step d₁ d₂ d₁' d₂ hM hK (by
            rcases hmeas₁ with ⟨_, _, ha⟩ | ⟨_, _⟩
            · exact Or.inr (Or.inl ⟨by omega, ha, rfl⟩)
            · exact Or.inl ⟨by omega, rfl⟩)
          exact (heq.symm.lt_congr (Equiv.refl _)).mpr
            (dyadicToPGame_lt_iff.mpr (dyadic_add_lt_add_left hlt₁ d₂))
        · obtain ⟨d₂', hd₂', hlt₂, hmeas₂⟩ :=
            dyadicToPGame_moveLeft_lt_dyadic d₂ (dyadicMeasure d₂) le_rfl i'
          rw [add_moveLeft_inr, hd₂']
          have heq := ih_step d₁ d₂ d₁ d₂' hM hK (by
            rcases hmeas₂ with ⟨_, _, ha⟩ | ⟨_, _⟩
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, ha, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
          exact (heq.symm.lt_congr (Equiv.refl _)).mpr
            (dyadicToPGame_lt_iff.mpr (dyadic_add_lt_add_right hlt₂ d₁))
        · obtain ⟨d', hd', hgt_d', hmeas_d'⟩ := dyadicToPGame_moveRight_gt_dyadic (d₁ + d₂)
            (max (dyadicMeasure d₁) (dyadicMeasure d₂)) hm_sum j
          rw [hd']; rcases hmeas_d' with ⟨_, _⟩ | ⟨_, hle'⟩
          · exfalso; omega
          · have hneg_lt : -d' < (-d₁) + (-d₂) := by
              rw [← dyadic_neg_add]; exact dyadic_neg_lt_neg hgt_d'
            have hneg_goal := hleft_bound (-d₁) (-d₂) (-d')
              (by rw [dyadicMeasure_neg, dyadicMeasure_neg]; exact hM)
              (by rw [dyadicMeasure_neg, dyadicMeasure_neg]; exact hpos) hneg_lt
              (by rw [dyadicMeasure_neg, dyadicMeasure_neg, dyadicMeasure_neg]; exact hle')
            have hneg_sum : (dyadicToPGame (-d₁) + dyadicToPGame (-d₂) : PGame.{u}).Equiv
                (-(dyadicToPGame d₁ + dyadicToPGame d₂)) := by
              rw [neg_add]
              exact (dyadicToPGame_neg_equiv d₁).add_congr (dyadicToPGame_neg_equiv d₂)
            exact neg_lt_neg_iff.mp (((dyadicToPGame_neg_equiv d').lt_congr hneg_sum).mp hneg_goal)

/-- Addition of dyadic rationals matches disjunctive sum of canonical dyadic pre-games up to
Conway equivalence. -/
theorem dyadicToPGame_add_equiv (d₁ d₂ : Dyadic) :
    (dyadicToPGame (d₁ + d₂) : PGame.{u}).Equiv (dyadicToPGame d₁ + dyadicToPGame d₂) :=
  dyadicToPGame_add_equiv_aux (dyadicMeasure d₁ + dyadicMeasure d₂)
    (dyadicIntAbs d₁ + dyadicIntAbs d₂) d₁ d₂ le_rfl le_rfl

/-- Subtraction of dyadic rationals matches disjunctive difference of canonical dyadic pre-games up
to Conway equivalence. -/
theorem dyadicToPGame_sub_equiv (d₁ d₂ : Dyadic) :
    (dyadicToPGame (d₁ - d₂) : PGame.{u}).Equiv (dyadicToPGame d₁ - dyadicToPGame d₂) :=
  (dyadicToPGame_add_equiv d₁ (-d₂)).trans ((Equiv.refl _).add_congr (dyadicToPGame_neg_equiv d₂))

end SetTheory.PGame

end
