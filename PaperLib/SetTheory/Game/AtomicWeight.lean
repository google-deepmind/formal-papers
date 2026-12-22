/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Game.RemoteStar

import Batteries.Data.Nat.Bitwise
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Abel
import PaperLib.Data.Nat.Popcount

/-!
# Integer Atomic Weights and the Atomic Weight Calculus

This module develops integer atomic weights (`SetTheory.Game.HasIntAtomicWeight`,
`SetTheory.Game.atomicWeight`) for Conway quotient games `SetTheory.Game.{u}` on top of
remote-star comparisons and far-star equivalence (`PaperLib.SetTheory.Game.RemoteStar`). It proves
uniqueness, negation and short-summand additivity, the Far-Star Criterion, Conway's Two Ahead Rule
with sharpness witnesses, Conway's Integer Simplicity Criterion for finite option lists, and the
integer-valued Atomic Weight Calculus. All proofs rely solely on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `SetTheory.Game.HasIntAtomicWeight`: predicate asserting `FarStarEquiv g (n • Game.up)` for an
  integer `n : ℤ`.
* `SetTheory.Game.atomicWeight`: chosen integer atomic weight of `g : Game.{u}`, returning `0`
  when no integer atomic weight exists.

## Main results

* `SetTheory.Game.hasIntAtomicWeight_zsmul_up`, `SetTheory.Game.hasIntAtomicWeight_up`,
  `SetTheory.Game.hasIntAtomicWeight_down`, `SetTheory.Game.hasIntAtomicWeight_zero`,
  `SetTheory.Game.hasIntAtomicWeight_nim`, `SetTheory.Game.hasIntAtomicWeight_star`: basic integer
  atomic weight evaluations.
* `SetTheory.Game.farStarGT_zsmul_up_iff`, `SetTheory.Game.farStarLT_zsmul_up_iff`,
  `SetTheory.Game.farStarFuzzy_zsmul_up_iff`: remote-star classification of `k • Game.up`.
* `SetTheory.Game.hasIntAtomicWeight_unique`,
  `SetTheory.Game.atomicWeight_eq_of_hasIntAtomicWeight`,
  `SetTheory.Game.hasIntAtomicWeight_of_exists`: uniqueness and characterization of `atomicWeight`.
* `SetTheory.Game.HasIntAtomicWeight.neg`, `SetTheory.Game.hasIntAtomicWeight_neg_iff`,
  `SetTheory.Game.HasIntAtomicWeight.add`, `SetTheory.Game.HasIntAtomicWeight.sub`,
  `SetTheory.Game.atomicWeight_neg`, `SetTheory.Game.atomicWeight_add`,
  `SetTheory.Game.atomicWeight_sub`: negation and short-summand linearity.
* `SetTheory.Game.HasIntAtomicWeight.farStarGT_iff`,
  `SetTheory.Game.HasIntAtomicWeight.farStarLT_iff`,
  `SetTheory.Game.HasIntAtomicWeight.farStarFuzzy_iff`: the Far-Star Criterion for short games.
* `SetTheory.Game.HasIntAtomicWeight.two_le_pos`,
  `SetTheory.Game.HasIntAtomicWeight.one_le_not_le_zero`,
  `SetTheory.Game.HasIntAtomicWeight.le_neg_one_not_zero_le`,
  `SetTheory.Game.HasIntAtomicWeight.le_neg_two_neg`,
  `SetTheory.Game.not_pos_up_add_star`, `SetTheory.Game.exists_no_hasIntAtomicWeight_one`,
  `SetTheory.Game.not_exists_hasIntAtomicWeight_half_up`: Conway's Two Ahead Rule, sharpness at
  `up + star`, and non-existence of integer atomic weights for `1` and `{2 • up | down}`.
* `SetTheory.Game.exists_lt_and_lt_iff_add_two_le`, `SetTheory.Game.exists_intCast_ofLists_iff`,
  `SetTheory.Game.not_exists_intCast_ofLists_zero_one`: Conway's Integer Simplicity Criterion for
  finite option lists.
* `SetTheory.Game.HasIntAtomicWeight.of_ofLists_farStarGT_bounds`,
  `SetTheory.Game.HasIntAtomicWeight.of_ofLists_farStarLT_bounds`,
  `SetTheory.Game.HasIntAtomicWeight.of_ofLists_farStarFuzzy`,
  `SetTheory.Game.HasIntAtomicWeight.of_ofLists_int_farStarGT`,
  `SetTheory.Game.HasIntAtomicWeight.of_ofLists_int_farStarLT`,
  `SetTheory.Game.HasIntAtomicWeight.of_ofLists_int_farStarFuzzy`,
  `SetTheory.Game.HasIntAtomicWeight.of_ofLists_int`: the integer-valued Atomic Weight Calculus.

## References

* J. H. Conway, *On Numbers and Games*, 2nd ed., A K Peters, Natick, MA, 2001,
  ISBN 1-56881-127-6.
* E. R. Berlekamp, J. H. Conway, and R. K. Guy, *Winning Ways for Your Mathematical Plays*,
  A K Peters/CRC Press, 2018, `doi:10.1201/9780429487330`.
* A. N. Siegel, *Combinatorial Game Theory*, Graduate Studies in Mathematics 146, American
  Mathematical Society, 2013, `doi:10.1090/gsm/146`.
* Nathan Shank, Devon Vukovich, *Partisan Combinatorial Game of Edge and Vertex Removal on
  Graphs*, arXiv:2101.01630 (2021) (source licensed under CC BY 4.0).

## Tags

combinatorial game theory, atomic weight, Conway games, two ahead rule, infinitesimal
-/

public section
universe u

namespace SetTheory.Game

/-! ### 1. Integer atomic weights, uniqueness, and `atomicWeight` -/

/-- A game `g` has integer atomic weight `n : ℤ` if `g` is far-star equivalent to `n • up`. -/
def HasIntAtomicWeight (g : Game.{u}) (n : ℤ) : Prop := FarStarEquiv g (n • (Game.up : Game.{u}))

/-- Characterization of `HasIntAtomicWeight g n` in terms of `FarStarEquiv`. -/
theorem hasIntAtomicWeight_iff {g : Game.{u}} {n : ℤ} :
    HasIntAtomicWeight g n ↔ FarStarEquiv g (n • (Game.up : Game.{u})) := Iff.rfl

/-- Propositional unfolding of `HasIntAtomicWeight`. -/
theorem hasIntAtomicWeight_def (g : Game.{u}) (n : ℤ) :
    HasIntAtomicWeight g n = FarStarEquiv g (n • (Game.up : Game.{u})) :=
  propext hasIntAtomicWeight_iff

/-- Every integer multiple `n • up` has integer atomic weight `n`. -/
@[simp] theorem hasIntAtomicWeight_zsmul_up (n : ℤ) :
    HasIntAtomicWeight (n • (Game.up : Game.{u})) n := FarStarEquiv.refl _

/-- `Game.up` has integer atomic weight `1`. -/
theorem hasIntAtomicWeight_up : HasIntAtomicWeight (Game.up : Game.{u}) 1 := by
  simpa only [one_zsmul] using hasIntAtomicWeight_zsmul_up.{u} 1

/-- `Game.down` has integer atomic weight `-1`. -/
theorem hasIntAtomicWeight_down : HasIntAtomicWeight (Game.down : Game.{u}) (-1) := by
  simpa only [neg_zsmul, one_zsmul, neg_up] using hasIntAtomicWeight_zsmul_up.{u} (-1)

/-- `0` has integer atomic weight `0`. -/
theorem hasIntAtomicWeight_zero : HasIntAtomicWeight (0 : Game.{u}) 0 := by
  simpa only [zero_zsmul] using hasIntAtomicWeight_zsmul_up.{u} 0

/-- Every finite Nim heap `nim (m : Ordinal.{u})` has integer atomic weight `0`. -/
theorem hasIntAtomicWeight_nim (m : ℕ) : HasIntAtomicWeight (Game.nim (m : Ordinal.{u})) 0 := by
  simpa only [hasIntAtomicWeight_iff, zero_zsmul] using farStarEquiv_nim_zero.{u} m

/-- `Game.star` has integer atomic weight `0`. -/
theorem hasIntAtomicWeight_star : HasIntAtomicWeight (Game.star : Game.{u}) 0 := by
  simpa only [Nat.cast_one, nim_one] using hasIntAtomicWeight_nim.{u} 1

private theorem farStarGT_nat_succ_zsmul_up :
    ∀ n : ℕ, FarStarGT (((n + 1 : ℕ) : ℤ) • (Game.up : Game.{u}))
  | 0 => by simpa only [Nat.zero_add, Nat.cast_one, one_zsmul] using farStarGT_up.{u}
  | t + 1 => by
    rw [Nat.cast_add, add_zsmul, Nat.cast_one, one_zsmul]
    exact (farStarGT_nat_succ_zsmul_up t).add farStarGT_up

/-- `FarStarGT (k • up)` holds iff `1 ≤ k`. -/
@[simp, grind =] theorem farStarGT_zsmul_up_iff {k : ℤ} :
    FarStarGT (k • (Game.up : Game.{u})) ↔ 1 ≤ k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · by_contra! hle
    rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hle) with hneg | hzero
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k - 1)
      exact hk.not_farStarLT (farStarGT_neg_iff.mp (by
        rw [← neg_zsmul, show -k = ((m + 1 : ℕ) : ℤ) by omega]
        exact farStarGT_nat_succ_zsmul_up m))
    · rw [show k = 0 by omega, zero_zsmul] at hk
      exact farStarFuzzy_zero.not_farStarGT hk
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
    rw [show k = ((m + 1 : ℕ) : ℤ) by omega]
    exact farStarGT_nat_succ_zsmul_up m

/-- `FarStarLT (k • up)` holds iff `k ≤ -1`. -/
@[simp, grind =] theorem farStarLT_zsmul_up_iff {k : ℤ} :
    FarStarLT (k • (Game.up : Game.{u})) ↔ k ≤ -1 := by
  rw [← farStarGT_neg_iff, ← neg_zsmul, farStarGT_zsmul_up_iff]
  omega

/-- `FarStarFuzzy (k • up)` holds iff `k = 0`. -/
@[simp, grind =] theorem farStarFuzzy_zsmul_up_iff {k : ℤ} :
    FarStarFuzzy (k • (Game.up : Game.{u})) ↔ k = 0 := by
  refine ⟨fun hf ↦ ?_, fun hk ↦ hk ▸ (zero_zsmul (Game.up : Game.{u})).symm ▸ farStarFuzzy_zero⟩
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ hf.not_farStarLT (farStarLT_zsmul_up_iff.mpr (by omega)))
    (fun hgt ↦ hf.not_farStarGT (farStarGT_zsmul_up_iff.mpr (by omega)))

/-- Uniqueness of integer atomic weights. -/
theorem hasIntAtomicWeight_unique {g : Game.{u}} {n m : ℤ}
    (hn : HasIntAtomicWeight g n) (hm : HasIntAtomicWeight g m) : n = m := by
  obtain ⟨h1, h2⟩ := farStarEquiv_iff_farStarGT.mp (hn.symm.trans hm)
  rw [show Game.up + (n • Game.up - m • Game.up) = (1 + n - m) • (Game.up : Game.{u}) by
    rw [sub_zsmul, add_zsmul, one_zsmul]; abel, farStarGT_zsmul_up_iff] at h1
  rw [show Game.up - (n • Game.up - m • Game.up) = (1 + m - n) • (Game.up : Game.{u}) by
    rw [sub_zsmul, add_zsmul, one_zsmul]; abel, farStarGT_zsmul_up_iff] at h2
  omega

/-- Chosen integer atomic weight of `g`, returning `0` when no integer atomic weight exists. -/
noncomputable def atomicWeight (g : Game.{u}) : ℤ :=
  @dite ℤ (∃ n : ℤ, HasIntAtomicWeight g n) (Classical.propDecidable _) (·.choose) (fun _ ↦ 0)

/-- If `HasIntAtomicWeight g n`, then `atomicWeight g = n`. -/
theorem atomicWeight_eq_of_hasIntAtomicWeight {g : Game.{u}} {n : ℤ}
    (h : HasIntAtomicWeight g n) : atomicWeight g = n := by
  have hex : ∃ m : ℤ, HasIntAtomicWeight g m := ⟨n, h⟩
  dsimp only [atomicWeight]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hasIntAtomicWeight_unique hex.choose_spec h

/-- If `g` admits an integer atomic weight, then `HasIntAtomicWeight g (atomicWeight g)`. -/
theorem hasIntAtomicWeight_of_exists {g : Game.{u}} (h : ∃ n : ℤ, HasIntAtomicWeight g n) :
    HasIntAtomicWeight g (atomicWeight g) :=
  let ⟨_, hn⟩ := h
  (atomicWeight_eq_of_hasIntAtomicWeight hn).symm ▸ hn

/-! ### 2. Additivity and linearity of integer atomic weights -/

/-- Negation negates integer atomic weights. -/
theorem HasIntAtomicWeight.neg {g : Game.{u}} {n : ℤ} (hg : HasIntAtomicWeight g n) :
    HasIntAtomicWeight (-g) (-n) := by
  rw [hasIntAtomicWeight_iff, neg_zsmul]
  exact hg.neg_congr

/-- Characterization of `HasIntAtomicWeight (-g) (-n)`. -/
@[simp, grind =] theorem hasIntAtomicWeight_neg_iff {g : Game.{u}} {n : ℤ} :
    HasIntAtomicWeight (-g) (-n) ↔ HasIntAtomicWeight g n :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasIntAtomicWeight.neg⟩

/-- Addition adds integer atomic weights when the right summand is short. -/
theorem HasIntAtomicWeight.add {g h : Game.{u}} {n m : ℤ} [IsShort h]
    (hg : HasIntAtomicWeight g n) (hh : HasIntAtomicWeight h m) :
    HasIntAtomicWeight (g + h) (n + m) := by
  rw [hasIntAtomicWeight_iff, add_zsmul]
  exact hg.add_congr hh

/-- Subtraction subtracts integer atomic weights when the subtrahend is short. -/
theorem HasIntAtomicWeight.sub {g h : Game.{u}} {n m : ℤ} [IsShort h]
    (hg : HasIntAtomicWeight g n) (hh : HasIntAtomicWeight h m) :
    HasIntAtomicWeight (g - h) (n - m) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hg.add hh.neg

/-- `atomicWeight` commutes with negation unconditionally. -/
@[simp, grind =] theorem atomicWeight_neg (g : Game.{u}) :
    atomicWeight (-g) = -atomicWeight g := by
  by_cases h : ∃ n : ℤ, HasIntAtomicWeight g n
  · obtain ⟨n, hn⟩ := h
    rw [atomicWeight_eq_of_hasIntAtomicWeight hn, atomicWeight_eq_of_hasIntAtomicWeight hn.neg]
  · have hneg : ¬ ∃ n : ℤ, HasIntAtomicWeight (-g) n :=
      fun ⟨n, hn⟩ ↦ h ⟨-n, by simpa only [neg_neg] using hn.neg⟩
    dsimp only [atomicWeight]
    rw [dite_eq_right_of_eq_false (eq_false hneg), dite_eq_right_of_eq_false (eq_false h),
      neg_zero]

/-- `atomicWeight` is additive on short summands admitting integer atomic weights. -/
theorem atomicWeight_add {g h : Game.{u}} [IsShort h]
    (hg : ∃ n : ℤ, HasIntAtomicWeight g n) (hh : ∃ m : ℤ, HasIntAtomicWeight h m) :
    atomicWeight (g + h) = atomicWeight g + atomicWeight h := by
  obtain ⟨n, hn⟩ := hg
  obtain ⟨m, hm⟩ := hh
  rw [atomicWeight_eq_of_hasIntAtomicWeight hn, atomicWeight_eq_of_hasIntAtomicWeight hm,
    atomicWeight_eq_of_hasIntAtomicWeight (hn.add hm)]

/-- `atomicWeight` is subtractive when `g` and `h` have integer atomic weights and `h` short. -/
theorem atomicWeight_sub {g h : Game.{u}} [IsShort h]
    (hg : ∃ n : ℤ, HasIntAtomicWeight g n) (hh : ∃ m : ℤ, HasIntAtomicWeight h m) :
    atomicWeight (g - h) = atomicWeight g - atomicWeight h := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← atomicWeight_neg h]
  exact atomicWeight_add hg (let ⟨m, hm⟩ := hh; ⟨-m, hm.neg⟩)

/-! ### 3. Far-Star Criterion, Two Ahead Rule, and sharpness counterexamples -/

private theorem farStarGT_not_add_nim_le_zero {g : Game.{u}} (hg : FarStarGT g) (k : ℕ) :
    ¬ g + Game.nim (k : Ordinal.{u}) ≤ 0 := fun hle ↦ by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (SetTheory.Game.farStarGT_iff.mp hg)
  have h0 := hM (max M (k + 1)) (le_max_left _ _)
  rw [← neg_nim, ← sub_eq_add_neg, sub_pos] at h0
  have hle' : g ≤ Game.nim (k : Ordinal.{u}) := by
    rwa [← sub_nonpos, sub_eq_add_neg, neg_nim]
  exact not_nim_le_nim_of_ne (Nat.cast_inj.not.mpr (by omega)) (h0.le.trans hle')

/-- **Far-Star Criterion (`GT`).** `FarStarGT g ↔ 1 ≤ n` for short `g` with weight `n`. -/
theorem HasIntAtomicWeight.farStarGT_iff {g : Game.{u}} {n : ℤ} [IsShort g]
    (hg : HasIntAtomicWeight g n) : FarStarGT g ↔ 1 ≤ n := by
  obtain ⟨hplus, hminus⟩ := farStarEquiv_iff_farStarGT.mp (hasIntAtomicWeight_iff.mp hg)
  refine ⟨fun hgt ↦ ?_, fun hn ↦ ?_⟩
  · simpa only [show g + (Game.up - (g - n • Game.up)) - Game.up = n • (Game.up : Game.{u})
      by abel, farStarGT_zsmul_up_iff] using hgt.add_sub_up hminus
  · simpa only [show n • (Game.up : Game.{u}) + (Game.up + (g - n • Game.up)) - Game.up = g
      by abel] using (farStarGT_zsmul_up_iff.mpr hn).add_sub_up hplus

/-- **Far-Star Criterion (`LT`).** `FarStarLT g ↔ n ≤ -1` for short `g` with weight `n`. -/
theorem HasIntAtomicWeight.farStarLT_iff {g : Game.{u}} {n : ℤ} [IsShort g]
    (hg : HasIntAtomicWeight g n) : FarStarLT g ↔ n ≤ -1 := by
  rw [← farStarGT_neg_iff, hg.neg.farStarGT_iff]
  omega

/-- **Far-Star Criterion (`Fuzzy`).** `FarStarFuzzy g ↔ n = 0` for short `g` with weight `n`. -/
theorem HasIntAtomicWeight.farStarFuzzy_iff {g : Game.{u}} {n : ℤ} [IsShort g]
    (hg : HasIntAtomicWeight g n) : FarStarFuzzy g ↔ n = 0 := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ hf.not_farStarLT (hg.farStarLT_iff.mpr (by omega)))
      (fun hgt ↦ hf.not_farStarGT (hg.farStarGT_iff.mpr (by omega)))
  · subst h
    rcases farStar_trichotomy g with hgt | hlt | hfuzzy
    · exact absurd (hg.farStarGT_iff.mp hgt) (by omega)
    · exact absurd (hg.farStarLT_iff.mp hlt) (by omega)
    · exact hfuzzy

/-- **Conway's Two Ahead Rule (`2 ≤ n`).** For short `g` with atomic weight `n ≥ 2`, `0 < g`. -/
theorem HasIntAtomicWeight.two_le_pos {g : Game.{u}} {n : ℤ} [IsShort g]
    (hg : HasIntAtomicWeight g n) (hn : 2 ≤ n) : (0 : Game.{u}) < g := by
  have hpos := (farStarEquiv_iff_farStarGT.mp (hasIntAtomicWeight_iff.mp hg)).1.add_nim_pos
    (farStarGT_zsmul_up_iff.mpr (by omega : 1 ≤ n - 1)) 0
  rwa [Nat.cast_zero, nim_zero, add_zero, show Game.up + (g - n • Game.up) +
    (n - 1) • (Game.up : Game.{u}) = g by rw [sub_zsmul, one_zsmul]; abel] at hpos

/-- **One Ahead Consequence (`1 ≤ n`).** For short `g` with atomic weight `n ≥ 1`, `¬ g ≤ 0`. -/
theorem HasIntAtomicWeight.one_le_not_le_zero {g : Game.{u}} {n : ℤ} [IsShort g]
    (hg : HasIntAtomicWeight g n) (hn : 1 ≤ n) : ¬ g ≤ 0 := by
  simpa only [Nat.cast_zero, nim_zero, add_zero] using
    farStarGT_not_add_nim_le_zero (hg.farStarGT_iff.mpr hn) 0

/-- **Dual One Ahead Consequence (`n ≤ -1`).** If short `g` has weight `n ≤ -1`, `¬ 0 ≤ g`. -/
theorem HasIntAtomicWeight.le_neg_one_not_zero_le {g : Game.{u}} {n : ℤ} [IsShort g]
    (hg : HasIntAtomicWeight g n) (hn : n ≤ -1) : ¬ (0 : Game.{u}) ≤ g := by
  simpa only [neg_nonpos] using hg.neg.one_le_not_le_zero (by omega)

/-- **Dual Two Ahead Rule (`n ≤ -2`).** For short `g` with atomic weight `n ≤ -2`, `g < 0`. -/
theorem HasIntAtomicWeight.le_neg_two_neg {g : Game.{u}} {n : ℤ} [IsShort g]
    (hg : HasIntAtomicWeight g n) (hn : n ≤ -2) : g < 0 := by
  simpa only [neg_pos] using hg.neg.two_le_pos (by omega)

/-- `up + star` has integer atomic weight `1`. -/
theorem hasIntAtomicWeight_up_add_star : HasIntAtomicWeight (Game.up + Game.star : Game.{u}) 1 :=
  hasIntAtomicWeight_up.add hasIntAtomicWeight_star

private noncomputable abbrev upPGame : PGame.{u} :=
  PGame.mk PUnit PUnit (fun _ ↦ 0) (fun _ ↦ PGame.star)

private theorem mk_upPGame : Game.mk (upPGame : PGame.{u}) = Game.up := by
  rw [← mk_up, PGame.up_def]

/-- Sharpness witness for the Two Ahead Rule: `up + star` has weight `1` yet `¬ 0 < up + star`. -/
theorem not_pos_up_add_star : ¬ (0 : Game.{u}) < Game.up + Game.star := fun hpos ↦ by
  let u0 : (upPGame.{u}).RightMoves := PUnit.unit
  let j0 : (upPGame.{u} + PGame.star : PGame.{u}).RightMoves :=
    PGame.toRightMovesAdd.symm (.inl u0)
  have hmr : Game.mk ((upPGame.{u} + PGame.star : PGame.{u}).moveRight j0) = 0 := by
    rw [show j0 = PGame.toRightMovesAdd.symm (.inl u0) from rfl, PGame.add_moveRight_inl,
      show (upPGame.{u}).moveRight u0 = PGame.star from rfl, mk_add, mk_star, star_add_star]
  exact (PGame.lf_iff_not_ge.mp (PGame.lf_moveRight_of_le
    (mk_le_mk.mp (by rw [mk_zero, mk_add, mk_upPGame, mk_star]; exact hpos.le)) j0))
    (mk_le_mk.mp (by rw [hmr, mk_zero]))

private theorem nsmul_up_nonneg : ∀ k : ℕ, (0 : Game.{u}) ≤ k • Game.up
  | 0 => by rw [zero_nsmul]
  | k + 1 => by
    rw [succ_nsmul]
    exact add_nonneg (nsmul_up_nonneg k) zero_lt_up.le

/-- No non-infinitesimal game such as `1` admits an integer atomic weight. -/
theorem exists_no_hasIntAtomicWeight_one : ¬ ∃ n : ℤ, HasIntAtomicWeight (1 : Game.{u}) n := by
  rintro ⟨n, hn⟩
  have hlt : (1 : Game.{u}) < (n + 2) • (Game.up : Game.{u}) :=
    sub_neg.mp ((hn.sub (hasIntAtomicWeight_zsmul_up (n + 2))).le_neg_two_neg (by omega))
  by_cases hnonneg : 0 ≤ n + 2
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnonneg
    rw [show n + 2 = (k : ℤ) by omega, natCast_zsmul] at hlt
    exact (hlt.trans (by simpa only [powHalf_zero] using nsmul_up_lt_powHalf.{u} k 0)).false
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(n + 2))
    rw [show n + 2 = -(k : ℤ) by omega, neg_zsmul, natCast_zsmul] at hlt
    have h01 : (0 : Game.{u}) < 1 := by
      simpa only [Nat.cast_zero, Nat.cast_one] using natCast_lt_natCast_iff.mpr Nat.zero_lt_one
    exact (h01.trans (hlt.trans_le (neg_nonpos.mpr (nsmul_up_nonneg k)))).false

private theorem exists_pgame_ofLists_of_isShort {L R : List Game.{u}}
    (hL : ∀ l ∈ L, IsShort l) (hR : ∀ r ∈ R, IsShort r) :
    ∃ x : PGame.{u}, PGame.IsShort x ∧ Game.mk x = Game.ofLists L R ∧
      (∀ i : x.LeftMoves, Game.mk (x.moveLeft i) ∈ L) ∧
      (∀ l ∈ L, ∃ i : x.LeftMoves, Game.mk (x.moveLeft i) = l) ∧
      (∀ j : x.RightMoves, Game.mk (x.moveRight j) ∈ R) ∧
      (∀ r ∈ R, ∃ j : x.RightMoves, Game.mk (x.moveRight j) = r) := by
  choose fL hfL hmkL using fun i : Fin L.length ↦ (hL L[i] (List.getElem_mem i.isLt)).out
  choose fR hfR hmkR using fun j : Fin R.length ↦ (hR R[j] (List.getElem_mem j.isLt)).out
  let x := PGame.mk (ULift.{u} (Fin L.length)) (ULift.{u} (Fin R.length)) (fL ·.down) (fR ·.down)
  have h1 (i : x.LeftMoves) : Game.mk (x.moveLeft i) ∈ L := hmkL i.down ▸ List.getElem_mem _
  have h2 (l) (hl : l ∈ L) : ∃ i : x.LeftMoves, Game.mk (x.moveLeft i) = l :=
    let ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hl
    ⟨⟨⟨k, hk⟩⟩, e ▸ hmkL _⟩
  have h3 (j : x.RightMoves) : Game.mk (x.moveRight j) ∈ R := hmkR j.down ▸ List.getElem_mem _
  have h4 (r) (hr : r ∈ R) : ∃ j : x.RightMoves, Game.mk (x.moveRight j) = r :=
    let ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hr
    ⟨⟨⟨k, hk⟩⟩, e ▸ hmkR _⟩
  exact ⟨x, PGame.isShort_mk_iff.mpr ⟨inferInstance, inferInstance, fun i ↦ hfL _, fun j ↦ hfR _⟩,
    mk_eq_ofLists h1 h2 h3 h4, h1, h2, h3, h4⟩

/-- The game `{2 • up | down}` has no integer atomic weight (its atomic weight is `1/2`). -/
theorem not_exists_hasIntAtomicWeight_half_up : ¬ ∃ n : ℤ,
    HasIntAtomicWeight (Game.ofLists [(2 : ℕ) • (Game.up : Game.{u})] [Game.down]) n := by
  rintro ⟨n, hn⟩
  have hS1 : ∀ l ∈ [(2 : ℕ) • (Game.up : Game.{u})], IsShort l := by
    simp only [List.mem_singleton, forall_eq]
    infer_instance
  have hS2 : ∀ r ∈ [Game.down], IsShort r := by
    simp only [List.mem_singleton, forall_eq]
    infer_instance
  have : IsShort (Game.ofLists [(2 : ℕ) • (Game.up : Game.{u})] [Game.down]) :=
    IsShort.ofLists hS1 hS2
  obtain ⟨x, _, hxg, _, hxL, _, hxR⟩ := exists_pgame_ofLists_of_isShort hS1 hS2
  -- Step 1: Rule out `n ≥ 1` using the Right option `down < ★`.
  have hn0 : n ≤ 0 := by
    by_contra! hgt
    have hg := hn.farStarGT_iff.mpr (by omega)
    rw [← hxg, farStarGT_mk_iff] at hg
    obtain ⟨j, hj⟩ := hxR Game.down (List.mem_singleton.mpr rfl)
    exact hg.2 j (hj ▸ farStarLT_down)
  -- Step 2: Rule out `n ≤ 0` using the Right option `up - 2 • up = down < ★` of `up - x`.
  have hgt_sub : FarStarGT (Game.mk (upPGame + (-x))) := by
    rw [mk_add, mk_upPGame, mk_neg, hxg, ← sub_eq_add_neg]
    exact (hasIntAtomicWeight_up.sub hn).farStarGT_iff.mpr (by omega)
  have : PGame.IsShort upPGame := PGame.instIsShortUp
  rw [farStarGT_mk_iff] at hgt_sub
  obtain ⟨i, hi⟩ := hxL ((2 : ℕ) • (Game.up : Game.{u})) (List.mem_singleton.mpr rfl)
  exact hgt_sub.2 (PGame.toRightMovesAdd.symm (.inr (PGame.toRightMovesNeg.symm i))) (by
    rw [PGame.add_moveRight_inr, PGame.moveRight_neg', Equiv.apply_symm_apply, mk_add, mk_upPGame,
      mk_neg, hi, two_nsmul, neg_add_rev, add_neg_cancel_left, neg_up]
    exact farStarLT_down)

/-! ### 4. Integer-valued Atomic Weight Calculus -/

private theorem exists_max_mem_list : ∀ {A : List ℤ}, A ≠ [] → ∃ a₀ ∈ A, ∀ a ∈ A, a ≤ a₀
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, fun a ha ↦ (List.mem_singleton.mp ha).le⟩
  | x :: y :: xs, _ =>
    let ⟨m, hm1, hm2⟩ := exists_max_mem_list (List.cons_ne_nil y xs)
    if hxm : x ≤ m then ⟨m, List.mem_cons_of_mem _ hm1,
      fun a ha ↦ (List.mem_cons.mp ha).elim (· ▸ hxm) (hm2 a)⟩
    else ⟨x, List.mem_cons_self,
      fun a ha ↦ (List.mem_cons.mp ha).elim (· ▸ le_rfl) fun h ↦ (hm2 a h).trans (by omega)⟩

private theorem exists_min_mem_list {B : List ℤ} (hB : B ≠ []) : ∃ b₀ ∈ B, ∀ b ∈ B, b₀ ≤ b := by
  obtain ⟨_, hm1, hm2⟩ := exists_max_mem_list (mt List.map_eq_nil_iff.mp hB : B.map (- ·) ≠ [])
  obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hm1
  exact ⟨b₀, hb₀, fun b hb ↦ by
    have hle := hm2 (-b) (List.mem_map_of_mem hb)
    omega⟩

/-- Separation criterion for integer lists: `∃ z, (∀ a ∈ A, a < z) ∧ ∀ b ∈ B, z < b` iff
`∀ a ∈ A, ∀ b ∈ B, a + 2 ≤ b`. -/
theorem exists_lt_and_lt_iff_add_two_le {A B : List ℤ} :
    (∃ z : ℤ, (∀ a ∈ A, a < z) ∧ (∀ b ∈ B, z < b)) ↔ ∀ a ∈ A, ∀ b ∈ B, a + 2 ≤ b := by
  refine ⟨fun ⟨z, hzL, hzR⟩ a ha b hb ↦ ?_, fun hAB ↦ ?_⟩
  · have hltL := hzL a ha
    have hltR := hzR b hb
    omega
  · by_cases hA : A = []
    · subst hA
      by_cases hB : B = []
      · subst hB
        exact ⟨0, fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ (List.not_mem_nil h).elim⟩
      · obtain ⟨b₀, _, hmin⟩ := exists_min_mem_list hB
        exact ⟨b₀ - 1, fun _ h ↦ (List.not_mem_nil h).elim, fun b hb ↦ by
          have hle := hmin b hb
          omega⟩
    · obtain ⟨a₀, ha₀, hmax⟩ := exists_max_mem_list hA
      exact ⟨a₀ + 1,
        fun a ha ↦ by
          have hle := hmax a ha
          omega,
        fun b hb ↦ by
          have hle := hAB a₀ ha₀ b hb
          omega⟩

private theorem ofLists_intCast_eq_add_one {A B : List ℤ} {a₀ : ℤ}
    (ha₀ : a₀ ∈ A) (ha₀_nn : 0 ≤ a₀) (hAmax : ∀ a ∈ A, a ≤ a₀) (hAB : ∀ b ∈ B, a₀ + 2 ≤ b) :
    Game.ofLists (A.map (Int.cast : ℤ → Game.{u})) (B.map (Int.cast : ℤ → Game.{u})) =
      ((a₀ + 1 : ℤ) : Game.{u}) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ha₀_nn
  rw [show ((a₀ + 1 : ℤ) : Game.{u}) = ((n + 1 : ℕ) : Game.{u}) by
    rw [show a₀ + 1 = ((n + 1 : ℕ) : ℤ) by omega, Int.cast_natCast], ← ofLists_natCast_nil.{u} n]
  refine le_antisymm
      (ofLists_le_ofLists_iff.mpr ⟨fun x hx ↦ ?_, fun _ h ↦ (List.not_mem_nil h).elim⟩)
      (ofLists_le_ofLists_iff.mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hle := hAmax a ha
    rw [ofLists_natCast_nil, ← Int.cast_natCast, intCast_le_intCast_iff]
    omega
  · rw [List.mem_singleton.mp hx, ← Int.cast_natCast, ← hn]
    exact not_ofLists_le_of_mem_left (List.mem_map_of_mem ha₀)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have hle := hAB b hb
    rw [ofLists_natCast_nil, ← Int.cast_natCast, intCast_le_intCast_iff]
    omega

/-- **Conway's Integer Simplicity Criterion for `ofLists`.** For nonempty integer lists `A` and
`B`, `{A | B}` equals an integer game `z` iff `a + 2 ≤ b` for all `a ∈ A` and `b ∈ B`. -/
theorem exists_intCast_ofLists_iff {A B : List ℤ} (hA : A ≠ []) (hB : B ≠ []) :
    (∃ z : ℤ, Game.ofLists (A.map (Int.cast : ℤ → Game.{u}))
        (B.map (Int.cast : ℤ → Game.{u})) = (z : Game.{u})) ↔
      ∀ a ∈ A, ∀ b ∈ B, a + 2 ≤ b := by
  refine ⟨fun ⟨z, hz⟩ a ha b hb ↦ ?_, fun hAB ↦ ?_⟩
  · have hL : ¬ (z : Game.{u}) ≤ a := hz ▸ not_ofLists_le_of_mem_left (List.mem_map_of_mem ha)
    have hR : ¬ (b : Game.{u}) ≤ z := hz ▸ not_le_ofLists_of_mem_right (List.mem_map_of_mem hb)
    rw [intCast_le_intCast_iff] at hL hR
    omega
  · obtain ⟨a₀, ha₀, hmax⟩ := exists_max_mem_list hA
    obtain ⟨b₀, hb₀, hmin⟩ := exists_min_mem_list hB
    by_cases ha₀_nn : 0 ≤ a₀
    · exact ⟨a₀ + 1, ofLists_intCast_eq_add_one ha₀ ha₀_nn hmax (fun b hb ↦ hAB a₀ ha₀ b hb)⟩
    · by_cases hb₀_np : b₀ ≤ 0
      · have hneg := congrArg (- ·) (ofLists_intCast_eq_add_one (A := B.map (- ·))
          (B := A.map (- ·)) (a₀ := -b₀) (List.mem_map_of_mem hb₀) (by omega)
          (fun _ hx ↦ by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
            have hle := hmin b hb
            omega)
          (fun _ hy ↦ by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
            have hle := hAB a ha b₀ hb₀
            omega))
        rw [neg_ofLists] at hneg
        simp only [List.map_map, Function.comp_def, Int.cast_neg, neg_neg] at hneg
        exact ⟨-(-b₀ + 1), by simpa only [Int.cast_neg] using hneg⟩
      · refine ⟨0, ?_⟩
        rw [Int.cast_zero, ← ofLists_nil_nil]
        refine le_antisymm
            (ofLists_le_ofLists_iff.mpr ⟨fun x hx ↦ ?_, fun _ h ↦ (List.not_mem_nil h).elim⟩)
            (ofLists_le_ofLists_iff.mpr ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun y hy ↦ ?_⟩)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          have hle := hmax a ha
          rw [ofLists_nil_nil, ← Int.cast_zero, intCast_le_intCast_iff]
          omega
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          have hle := hmin b hb
          rw [ofLists_nil_nil, ← Int.cast_zero, intCast_le_intCast_iff]
          omega

/-- `{0 | 1}` is not equal to any integer game. -/
theorem not_exists_intCast_ofLists_zero_one :
    ¬ ∃ z : ℤ, Game.ofLists [(0 : Game.{u})] [(1 : Game.{u})] = (z : Game.{u}) := by
  rw [show [(0 : Game.{u})] = ([0] : List ℤ).map (Int.cast : ℤ → Game.{u}) by
        simp only [List.map_cons, Int.cast_zero, List.map_nil],
    show [(1 : Game.{u})] = ([1] : List ℤ).map (Int.cast : ℤ → Game.{u}) by
        simp only [List.map_cons, Int.cast_one, List.map_nil],
    exists_intCast_ofLists_iff (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]
  simp only [List.mem_singleton, forall_eq]
  omega

private noncomputable def nsmulUpPGame : ℕ → PGame.{u}
  | 0 => 0
  | n + 1 => nsmulUpPGame n + upPGame

private theorem nsmulUpPGame_succ (n : ℕ) :
    (nsmulUpPGame (n + 1) : PGame.{u}) = nsmulUpPGame n + upPGame := rfl

private theorem nsmulUpPGame_isShort : ∀ n : ℕ, PGame.IsShort (nsmulUpPGame.{u} n)
  | 0 => PGame.instIsShortZero
  | n + 1 => @PGame.instIsShortAdd _ _ (nsmulUpPGame_isShort n) PGame.instIsShortUp

private theorem mk_nsmulUpPGame :
    ∀ n : ℕ, Game.mk (nsmulUpPGame n : PGame.{u}) = (n : ℤ) • (Game.up : Game.{u})
  | 0 => by simp only [nsmulUpPGame, mk_zero, Nat.cast_zero, zero_zsmul]
  | n + 1 => by
    rw [nsmulUpPGame_succ, mk_add, mk_nsmulUpPGame n, mk_upPGame, Nat.cast_add,
      add_zsmul, Nat.cast_one, one_zsmul]

private theorem nsmulUpPGame_moveLeft_mk :
    ∀ {n : ℕ} (i : (nsmulUpPGame (n + 1) : PGame.{u}).LeftMoves),
      Game.mk ((nsmulUpPGame (n + 1)).moveLeft i) = (n : ℤ) • (Game.up : Game.{u})
  | 0 => by
    rw [nsmulUpPGame_succ, show (nsmulUpPGame 0 : PGame.{u}) = 0 from rfl]
    exact PGame.forall_leftMoves_add.mpr ⟨isEmptyElim, fun _ ↦ by
      rw [PGame.add_moveLeft_inr, show upPGame.moveLeft _ = (0 : PGame.{u}) from rfl,
        mk_add, mk_zero, add_zero, Nat.cast_zero, zero_zsmul]⟩
  | k + 1 => by
    rw [nsmulUpPGame_succ]
    exact PGame.forall_leftMoves_add.mpr ⟨fun i ↦ by
      rw [PGame.add_moveLeft_inl, mk_add, nsmulUpPGame_moveLeft_mk i, mk_upPGame, Nat.cast_add,
        add_zsmul, Nat.cast_one, one_zsmul], fun _ ↦ by
      rw [PGame.add_moveLeft_inr, show upPGame.moveLeft _ = (0 : PGame.{u}) from rfl,
        mk_add, mk_nsmulUpPGame _, mk_zero, add_zero]⟩

private theorem nsmulUpPGame_moveRight_mk :
    ∀ {n : ℕ} (j : (nsmulUpPGame (n + 1) : PGame.{u}).RightMoves),
      Game.mk ((nsmulUpPGame (n + 1)).moveRight j) = (n : ℤ) • (Game.up : Game.{u}) + Game.star
  | 0 => by
    rw [nsmulUpPGame_succ, show (nsmulUpPGame 0 : PGame.{u}) = 0 from rfl]
    exact PGame.forall_rightMoves_add.mpr ⟨isEmptyElim, fun _ ↦ by
      rw [PGame.add_moveRight_inr, show upPGame.moveRight _ = (PGame.star : PGame.{u}) from rfl,
        mk_add, mk_zero, zero_add, Nat.cast_zero, zero_zsmul, zero_add, mk_star]⟩
  | k + 1 => by
    rw [nsmulUpPGame_succ]
    exact PGame.forall_rightMoves_add.mpr ⟨fun j ↦ by
      rw [PGame.add_moveRight_inl, mk_add, nsmulUpPGame_moveRight_mk j, mk_upPGame, Nat.cast_add,
        add_zsmul, Nat.cast_one, one_zsmul, add_right_comm], fun _ ↦ by
      rw [PGame.add_moveRight_inr, show upPGame.moveRight _ = (PGame.star : PGame.{u}) from rfl,
        mk_add, mk_nsmulUpPGame _, mk_star]⟩

private theorem not_le_nim_of_leftMove {a : PGame.{u}} {k : ℕ} (i : a.LeftMoves)
    (hi : Game.nim (k : Ordinal.{u}) ≤ Game.mk (a.moveLeft i)) :
    ¬ Game.mk a ≤ Game.nim (k : Ordinal.{u}) := fun h ↦ by
  rw [← mk_nim] at h hi
  exact (PGame.lf_iff_not_ge.mp (PGame.moveLeft_lf_of_le (mk_le_mk.mp h) i)) (mk_le_mk.mp hi)

private theorem hasIntAtomicWeight_neg_map {L : List Game.{u}} {f : Game.{u} → ℤ}
    (h : ∀ g ∈ L, IsShort g ∧ HasIntAtomicWeight g (f g)) :
    ∀ g ∈ L.map (- ·), IsShort g ∧ HasIntAtomicWeight g (-f (-g)) := fun _ hg ↦
  let ⟨x, hx, hxg⟩ := List.mem_map.mp hg
  ⟨hxg ▸ @instIsShortNeg _ (h x hx).1, by simpa only [← hxg, neg_neg] using (h x hx).2.neg⟩

private theorem not_up_add_le_nim {g : Game.{u}} (hg : ¬ FarStarLT g) (k : ℕ) :
    ¬ Game.up + g ≤ Game.nim (k : Ordinal.{u}) := fun hle ↦ by
  apply hg
  have h1 : g ≤ Game.down + Game.nim (k : Ordinal.{u}) := by
    rw [← neg_up, ← sub_nonpos, sub_eq_add_neg, neg_add_rev, neg_neg, neg_nim]
    rw [← sub_nonpos, sub_eq_add_neg, neg_nim] at hle
    simpa only [add_comm, add_assoc] using hle
  obtain ⟨M, hM⟩ :=
    Filter.eventually_atTop.mp (SetTheory.Game.farStarLT_iff.mp farStarLT_down.{u})
  refine SetTheory.Game.farStarLT_iff.mpr (Filter.eventually_atTop.mpr ⟨M + k, fun m hm ↦ ?_⟩)
  have hle' := add_le_add h1 (le_rfl : Game.nim (m : Ordinal.{u}) ≤ _)
  rw [add_assoc, nim_add_nim_natCast] at hle'
  have hlt : (m ^^^ k) ^^^ k ≤ (m ^^^ k) + k :=
    (Nat.xor_add_two_mul_land (m ^^^ k) k) ▸ Nat.le_add_right _ _
  rw [Nat.xor_xor_cancel_right, Nat.xor_comm m k] at hlt
  exact hle'.trans_lt (hM (k ^^^ m) (by omega))

private theorem exists_pgame_zsmul_up_sub_farStarGT {r₀ : Game.{u}} [IsShort r₀] {y z : ℤ}
    (hr₀ : HasIntAtomicWeight r₀ z) (hzy : z + 1 = y) :
    ∃ u : PGame.{u}, PGame.IsShort u ∧
      Game.mk u = (y + 1) • (Game.up : Game.{u}) ∧
      ∀ j : u.RightMoves, FarStarGT (Game.mk (u.moveRight j) - r₀) := by
  rcases lt_trichotomy (y + 1) 0 with hneg | hzero | hpos
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(y + 1) - 1)
    refine ⟨-(nsmulUpPGame (k + 1)), @PGame.instIsShortNeg _ (nsmulUpPGame_isShort _),
      by rw [mk_neg, mk_nsmulUpPGame, ← neg_zsmul]; congr 1; omega, fun j ↦ ?_⟩
    rw [PGame.moveRight_neg', mk_neg, nsmulUpPGame_moveLeft_mk, ← neg_zsmul,
      show -(k : ℤ) = y + 2 by omega]
    exact (((hasIntAtomicWeight_zsmul_up (y + 2)).sub hr₀).farStarGT_iff).mpr (by omega)
  · exact ⟨0, inferInstance, by rw [mk_zero, hzero, zero_zsmul], isEmptyElim⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (y + 1) - 1)
    refine ⟨nsmulUpPGame (k + 1), nsmulUpPGame_isShort _,
      by rw [mk_nsmulUpPGame]; congr 1; omega, fun j ↦ ?_⟩
    rw [nsmulUpPGame_moveRight_mk j, show (k : ℤ) = y by omega]
    exact (((hasIntAtomicWeight_zsmul_up y).add hasIntAtomicWeight_star).sub
      hr₀).farStarGT_iff.mpr (by omega)

private theorem farStarGT_succ_zsmul_up_sub_ofLists {L R : List Game.{u}} {fL fR : Game.{u} → ℤ}
    (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    {y : ℤ} (hRy_ex : ∃ r ∈ R, fR r + 1 = y) (hLy : ∀ l ∈ L, fL l ≤ y + 1) :
    FarStarGT ((y + 1) • (Game.up : Game.{u}) - Game.ofLists L R) := by
  -- Step 1: Pick short pre-game representatives for `{L | R}` and `(y + 1) • up`.
  obtain ⟨xG, hxG_S, hxg, hxG_L, _, _, hxG_R_mem⟩ :=
    exists_pgame_ofLists_of_isShort (fun l hl ↦ (hL l hl).1) (fun r hr ↦ (hR r hr).1)
  obtain ⟨r₀, hr₀, hfr₀⟩ := hRy_ex
  obtain ⟨j₀, hj₀⟩ := hxG_R_mem r₀ hr₀
  let i₀ : (-xG).LeftMoves := PGame.toLeftMovesNeg.symm j₀
  have hi₀ : Game.mk ((-xG).moveLeft i₀) = -r₀ := by
    rw [show i₀ = PGame.toLeftMovesNeg.symm j₀ from rfl, PGame.moveLeft_neg',
      Equiv.apply_symm_apply, mk_neg, hj₀]
  have : IsShort r₀ := (hR r₀ hr₀).1
  obtain ⟨u, hu_S, hu_mk, huR⟩ := exists_pgame_zsmul_up_sub_farStarGT (hR r₀ hr₀).2 hfr₀
  have : PGame.IsShort (u + (-xG)) :=
    @PGame.instIsShortAdd _ _ hu_S (@PGame.instIsShortNeg _ hxG_S)
  -- Step 2: Apply the option criterion `farStarGT_mk_iff` to `u + (-xG)`.
  rw [sub_eq_add_neg, ← hu_mk, ← hxg, ← mk_neg, ← mk_add, farStarGT_mk_iff]
  refine ⟨fun k ↦ not_le_nim_of_leftMove (PGame.toLeftMovesAdd.symm (.inr i₀)) ?_,
    PGame.forall_rightMoves_add.mpr ⟨fun j hlt ↦ ?_, fun j ↦ ?_⟩⟩
  · have hpos2 := (((hasIntAtomicWeight_zsmul_up (y + 1)).sub (hR r₀ hr₀).2).add
      (hasIntAtomicWeight_nim k)).two_le_pos (by omega)
    rw [← neg_nim, ← sub_eq_add_neg, sub_pos] at hpos2
    rw [PGame.add_moveLeft_inr, mk_add, hu_mk, hi₀, ← sub_eq_add_neg]
    exact hpos2.le
  · rw [PGame.add_moveRight_inl] at hlt
    obtain ⟨m, hm1, hm2⟩ := (((SetTheory.Game.farStarLT_iff.mp hlt).mono fun m hm ↦ by
        rwa [← neg_nim, ← sub_eq_add_neg, sub_neg] at hm).and
      ((SetTheory.Game.farStarGT_iff.mp (huR j)).mono fun m hm ↦ by
        rwa [← neg_nim, ← sub_eq_add_neg, sub_pos] at hm)).exists
    exact not_le_nim_of_leftMove (a := u.moveRight j + -xG) (PGame.toLeftMovesAdd.symm (.inr i₀))
      (by rw [PGame.add_moveLeft_inr, mk_add, hi₀, ← sub_eq_add_neg]; exact hm2.le) hm1.le
  · have : IsShort (Game.mk (xG.moveLeft (PGame.toRightMovesNeg j))) :=
      (hL _ (hxG_L (PGame.toRightMovesNeg j))).1
    rw [PGame.add_moveRight_inr, mk_add, hu_mk, PGame.moveRight_neg', mk_neg, ← sub_eq_add_neg]
    exact (((hasIntAtomicWeight_zsmul_up (y + 1)).sub
      (hL _ (hxG_L (PGame.toRightMovesNeg j))).2).farStarLT_iff).not.mpr
        (by
          have hle := hLy _ (hxG_L (PGame.toRightMovesNeg j))
          omega)

private theorem zero_le_ofLists_sub_nsmulUp_add_nim {L R : List Game.{u}} {fR : Game.{u} → ℤ}
    {xG : PGame.{u}} (hxg : Game.mk xG = Game.ofLists L R)
    (hxG_R : ∀ j : xG.RightMoves, Game.mk (xG.moveRight j) ∈ R)
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    {y : ℤ} (hRy : ∀ r ∈ R, y ≤ fR r + 1) {s : ℕ} (hs : (s : ℤ) + 2 ≤ y)
    (hprev : ∀ r : ℕ, r ≤ s → FarStarGT (Game.ofLists L R - (r : ℤ) • (Game.up : Game.{u})))
    (k : ℕ) :
    (0 : Game.{u}) ≤ Game.mk (xG + -(nsmulUpPGame s) + PGame.nim (k : Ordinal.{u})) := by
  rw [← mk_zero, mk_le_mk, PGame.le_iff_forall_lf]
  refine ⟨isEmptyElim, PGame.forall_rightMoves_add.mpr ⟨PGame.forall_rightMoves_add.mpr
    ⟨fun j ↦ PGame.lf_iff_not_ge.mpr fun h ↦ ?_, fun j ↦ ?_⟩,
    fun j ↦ PGame.lf_iff_not_ge.mpr fun h ↦ ?_⟩⟩
  · have : IsShort (Game.mk (xG.moveRight j)) := (hR _ (hxG_R j)).1
    have hle := mk_le_mk.mpr h
    rw [PGame.add_moveRight_inl, PGame.add_moveRight_inl, mk_add, mk_add, mk_neg,
      mk_nsmulUpPGame, mk_nim, mk_zero, ← sub_eq_add_neg] at hle
    exact (((hR _ (hxG_R j)).2.sub (hasIntAtomicWeight_zsmul_up s)).add
      (hasIntAtomicWeight_nim k)).one_le_not_le_zero
      (by
        have hleR := hRy _ (hxG_R j)
        omega) hle
  · cases s with
    | zero => exact isEmptyElim (PGame.toRightMovesNeg (x := (0 : PGame.{u})) j)
    | succ s' =>
      refine PGame.lf_iff_not_ge.mpr fun h ↦ ?_
      have hle := mk_le_mk.mpr h
      rw [PGame.add_moveRight_inl, PGame.add_moveRight_inr, mk_add, mk_add, hxg,
        PGame.moveRight_neg', mk_neg, nsmulUpPGame_moveLeft_mk, mk_nim, mk_zero,
        ← sub_eq_add_neg] at hle
      exact farStarGT_not_add_nim_le_zero (hprev s' (Nat.le_succ s')) k hle
  · obtain ⟨i, hi⟩ := Ordinal.eq_natCast_of_le_natCast
      (PGame.toRightMovesNim (k : Ordinal.{u}) j).property.le
    have hle := mk_le_mk.mpr h
    rw [PGame.add_moveRight_inr, mk_add, mk_add, hxg, mk_neg, mk_nsmulUpPGame,
      PGame.nim_moveRight', mk_zero, hi, ← sub_eq_add_neg] at hle
    exact farStarGT_not_add_nim_le_zero (hprev s le_rfl) i hle

private theorem farStarGT_ofLists_sub_pred_zsmul_up {L R : List Game.{u}} {fL fR : Game.{u} → ℤ}
    (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    {y : ℤ} (hRy : ∀ r ∈ R, y ≤ fR r + 1) (hgt : FarStarGT (Game.ofLists L R)) :
    FarStarGT (Game.ofLists L R - (y - 1) • (Game.up : Game.{u})) := by
  -- Step 1: Handle `y ≤ 0` directly by additivity of `FarStarGT`.
  by_cases hy0 : y ≤ 0
  · rw [show Game.ofLists L R - (y - 1) • (Game.up : Game.{u}) =
      Game.ofLists L R + (1 - y) • Game.up by rw [sub_eq_add_neg, ← neg_zsmul]; congr 2; omega]
    exact hgt.add (farStarGT_zsmul_up_iff.mpr (by omega))
  -- Step 2: For `y ≥ 1`, prove `FarStarGT ({L | R} - s • up)` by strong induction on `s ≤ y - 1`.
  obtain ⟨xG, hxG_S, hxg, _, _, hxG_R, _⟩ :=
    exists_pgame_ofLists_of_isShort (fun l hl ↦ (hL l hl).1) (fun r hr ↦ (hR r hr).1)
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ y - 1)
  have hind : ∀ s : ℕ, s ≤ t → FarStarGT (Game.ofLists L R - (s : ℤ) • (Game.up : Game.{u})) := by
    intro s
    induction s using Nat.strongRecOn with | ind s ih =>
    intro hs
    cases s with
    | zero => simpa only [Nat.cast_zero, zero_zsmul, sub_zero] using hgt
    | succ s =>
      have ih_s := ih s (Nat.lt_succ_self s) (Nat.le_of_succ_le hs)
      have hall_nonneg := zero_le_ofLists_sub_nsmulUp_add_nim hxg hxG_R hR hRy (by omega)
        (fun r hr ↦ ih r (Nat.lt_succ_of_le hr) (hr.trans (Nat.le_of_succ_le hs)))
      let u0 : (upPGame.{u}).RightMoves := PUnit.unit
      let j0 : (nsmulUpPGame (s + 1) : PGame.{u}).RightMoves :=
        PGame.toRightMovesAdd.symm (.inr u0)
      let i_neg : (-(nsmulUpPGame (s + 1) : PGame.{u})).LeftMoves := PGame.toLeftMovesNeg.symm j0
      have hi_neg : Game.mk ((-(nsmulUpPGame (s + 1) : PGame.{u})).moveLeft i_neg) =
          -((s : ℤ) • Game.up) + Game.star := by
        rw [show i_neg = PGame.toLeftMovesNeg.symm j0 from rfl, PGame.moveLeft_neg',
          Equiv.apply_symm_apply, mk_neg, nsmulUpPGame_moveRight_mk j0, neg_add_rev, neg_star,
          add_comm]
      have : PGame.IsShort (xG + -(nsmulUpPGame (s + 1))) :=
        @PGame.instIsShortAdd _ _ hxG_S (@PGame.instIsShortNeg _ (nsmulUpPGame_isShort (s + 1)))
      rw [sub_eq_add_neg, ← hxg, ← mk_nsmulUpPGame (s + 1), ← mk_neg, ← mk_add, farStarGT_mk_iff]
      refine ⟨fun k ↦ not_le_nim_of_leftMove (PGame.toLeftMovesAdd.symm (.inr i_neg)) ?_,
        PGame.forall_rightMoves_add.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
      · have hk := hall_nonneg (1 ^^^ k)
        rw [mk_add, mk_add, hxg, mk_neg, mk_nsmulUpPGame, mk_nim, ← nim_add_nim_natCast,
          Nat.cast_one, nim_one, ← neg_nim, ← sub_eq_add_neg] at hk
        rw [PGame.add_moveLeft_inr, mk_add, hxg, hi_neg, ← sub_nonneg, sub_eq_add_neg]
        simpa only [show Game.ofLists L R - (s : ℤ) • Game.up + (Game.star + -Game.nim _) =
          Game.ofLists L R + (-((s : ℤ) • Game.up) + Game.star) + -Game.nim _ by
            rw [sub_eq_add_neg]; abel] using hk
      · have : IsShort (Game.mk (xG.moveRight j)) := (hR _ (hxG_R j)).1
        rw [PGame.add_moveRight_inl, mk_add, mk_neg, mk_nsmulUpPGame, ← sub_eq_add_neg]
        exact (((hR _ (hxG_R j)).2.sub (hasIntAtomicWeight_zsmul_up _)).farStarLT_iff).not.mpr
          (by
            have hleR := hRy _ (hxG_R j)
            omega)
      · rw [PGame.add_moveRight_inr, mk_add, hxg, PGame.moveRight_neg', mk_neg,
          nsmulUpPGame_moveLeft_mk, ← sub_eq_add_neg]
        exact ih_s.not_farStarLT
  simpa only [ht] using hind t le_rfl

/-- **Far-Star-Greater Calculus Rule (`ofLists`, explicit bounds).** If `FarStarGT {L | R}`,
all options have integer atomic weights, `y = min_{r ∈ R} (fR r + 1)`, and `fL l ≤ y + 1` for
all `l ∈ L`, then `{L | R}` has integer atomic weight `y`. -/
theorem HasIntAtomicWeight.of_ofLists_farStarGT_bounds {L R : List Game.{u}}
    {fL fR : Game.{u} → ℤ} (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    {y : ℤ} (hRy_ex : ∃ r ∈ R, fR r + 1 = y) (hRy : ∀ r ∈ R, y ≤ fR r + 1)
    (hLy : ∀ l ∈ L, fL l ≤ y + 1) (hgt : FarStarGT (Game.ofLists L R)) :
    HasIntAtomicWeight (Game.ofLists L R) y := by
  have : IsShort (Game.ofLists L R) :=
    IsShort.ofLists (fun l hl ↦ (hL l hl).1) (fun r hr ↦ (hR r hr).1)
  rw [hasIntAtomicWeight_iff, farStarEquiv_iff_farStarGT]
  exact ⟨by simpa only [show Game.up + (Game.ofLists L R - y • Game.up) =
      Game.ofLists L R - (y - 1) • (Game.up : Game.{u}) by rw [sub_zsmul, one_zsmul]; abel]
      using farStarGT_ofLists_sub_pred_zsmul_up hL hR hRy hgt,
    by simpa only [show Game.up - (Game.ofLists L R - y • Game.up) =
      (y + 1) • (Game.up : Game.{u}) - Game.ofLists L R by rw [add_zsmul, one_zsmul]; abel]
      using farStarGT_succ_zsmul_up_sub_ofLists hL hR hRy_ex hLy⟩

/-- **Far-Star-Less Calculus Rule (`ofLists`, explicit bounds).** Dual of
`HasIntAtomicWeight.of_ofLists_farStarGT_bounds` for `FarStarLT {L | R}`. -/
theorem HasIntAtomicWeight.of_ofLists_farStarLT_bounds {L R : List Game.{u}}
    {fL fR : Game.{u} → ℤ} (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    {x : ℤ} (hLx_ex : ∃ l ∈ L, fL l - 1 = x) (hLx : ∀ l ∈ L, fL l - 1 ≤ x)
    (hRx : ∀ r ∈ R, x - 1 ≤ fR r) (hlt : FarStarLT (Game.ofLists L R)) :
    HasIntAtomicWeight (Game.ofLists L R) x := by
  refine hasIntAtomicWeight_neg_iff.mp ?_
  rw [neg_ofLists]
  exact HasIntAtomicWeight.of_ofLists_farStarGT_bounds
    (hasIntAtomicWeight_neg_map hR) (hasIntAtomicWeight_neg_map hL) (y := -x)
    (let ⟨l, hl, hfl⟩ := hLx_ex;
      ⟨-l, List.mem_map_of_mem hl, by simp only [neg_neg]; omega⟩)
    (fun g hg ↦ by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      have hle := hLx l hl
      simp only [neg_neg]
      omega)
    (fun g hg ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
      have hle := hRx r hr
      simp only [neg_neg]
      omega)
    (by rw [← neg_ofLists, farStarGT_neg_iff]; exact hlt)

private theorem neg_one_le_of_farStarFuzzy_ofLists {L R : List Game.{u}} {fL fR : Game.{u} → ℤ}
    {xG : PGame.{u}} (hxG_S : PGame.IsShort xG) (hxg : Game.mk xG = Game.ofLists L R)
    (hxG_L : ∀ i : xG.LeftMoves, Game.mk (xG.moveLeft i) ∈ L)
    (hxG_R_mem : ∀ r ∈ R, ∃ j : xG.RightMoves, Game.mk (xG.moveRight j) = r)
    (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    (hLR : ∀ l ∈ L, ∀ r ∈ R, fL l ≤ fR r + 2) (hfuzzy : FarStarFuzzy (Game.ofLists L R)) :
    ∀ r ∈ R, -1 ≤ fR r := fun r₀ hr₀ ↦ by
  by_contra! hlt
  obtain ⟨j₀, hj₀⟩ := hxG_R_mem r₀ hr₀
  have : IsShort (-r₀) := @instIsShortNeg _ (hR r₀ hr₀).1
  have : PGame.IsShort (-xG) := @PGame.instIsShortNeg _ hxG_S
  refine hfuzzy.not_farStarLT (farStarGT_neg_iff.mp (by
    rw [← hxg, ← mk_neg, farStarGT_mk_iff]
    refine ⟨fun k ↦ not_le_nim_of_leftMove (PGame.toLeftMovesNeg.symm j₀) ?_, fun j ↦ ?_⟩
    · have hk := ((hR r₀ hr₀).2.neg.add (hasIntAtomicWeight_nim k)).two_le_pos (by omega)
      rw [← neg_nim, ← sub_eq_add_neg, sub_pos] at hk
      rw [PGame.moveLeft_neg', Equiv.apply_symm_apply, mk_neg, hj₀]
      exact hk.le
    · have : IsShort (-Game.mk (xG.moveLeft (PGame.toRightMovesNeg j))) :=
        @instIsShortNeg _ (hL _ (hxG_L (PGame.toRightMovesNeg j))).1
      rw [PGame.moveRight_neg', mk_neg]
      exact (hL _ (hxG_L (PGame.toRightMovesNeg j))).2.neg.farStarLT_iff.not.mpr
        (by
          have hle := hLR _ (hxG_L (PGame.toRightMovesNeg j)) r₀ hr₀
          omega)))

private theorem farStarGT_up_add_of_farStarFuzzy_bounds {L R : List Game.{u}}
    {fL fR : Game.{u} → ℤ} (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    (hLR : ∀ l ∈ L, ∀ r ∈ R, fL l ≤ fR r + 2) (hfuzzy : FarStarFuzzy (Game.ofLists L R)) :
    FarStarGT (Game.up + Game.ofLists L R) := by
  -- Step 1: Obtain a short pre-game representative and lower-bound every Right option's weight.
  have : IsShort (Game.ofLists L R) :=
    IsShort.ofLists (fun l hl ↦ (hL l hl).1) (fun r hr ↦ (hR r hr).1)
  obtain ⟨xG, hxG_S, hxg, hxG_L, _, hxG_R, hxG_R_mem⟩ :=
    exists_pgame_ofLists_of_isShort (fun l hl ↦ (hL l hl).1) (fun r hr ↦ (hR r hr).1)
  have hR_ge := neg_one_le_of_farStarFuzzy_ofLists hxG_S hxg hxG_L hxG_R_mem hL hR hLR hfuzzy
  -- Step 2: Verify `FarStarGT (up + {L | R})` via the option criterion `farStarGT_mk_iff`.
  have : PGame.IsShort (upPGame + xG) := @PGame.instIsShortAdd _ _ PGame.instIsShortUp hxG_S
  rw [← mk_upPGame, ← hxg, ← mk_add, farStarGT_mk_iff]
  refine ⟨fun k hle ↦ not_up_add_le_nim hfuzzy.not_farStarLT k (by simpa only [mk_add, mk_upPGame,
      hxg] using hle), PGame.forall_rightMoves_add.mpr ⟨fun j hlt ↦ ?_, fun j ↦ ?_⟩⟩
  · have heq := farStarEquiv_iff.mp (farStarEquiv_star_zero.add_right (Game.ofLists L R)) 0
      instIsShortZero
    rw [PGame.add_moveRight_inl, mk_add,
      show upPGame.moveRight j = (PGame.star : PGame.{u}) from rfl, mk_star, hxg] at hlt
    obtain ⟨_, hltm, heqm, _, hnotle⟩ := ((SetTheory.Game.farStarLT_iff.mp hlt).and
      (heq.and (SetTheory.Game.farStarFuzzy_iff.mp hfuzzy))).exists
    rw [add_zero, zero_add, add_zero] at heqm
    exact hnotle ((sameOutcome_iff.mp heqm).2.mp hltm.le)
  · have : IsShort (Game.up + Game.mk (xG.moveRight j)) :=
      @instIsShortAdd _ _ instIsShortUp (hR _ (hxG_R j)).1
    rw [PGame.add_moveRight_inr, mk_add, mk_upPGame]
    exact (hasIntAtomicWeight_up.add (hR _ (hxG_R j)).2).farStarLT_iff.not.mpr
      (by
        have hge := hR_ge _ (hxG_R j)
        omega)

/-- **Far-Star-Fuzzy Calculus Rule (`ofLists`).** If `FarStarFuzzy {L | R}`, all options have
integer atomic weights, and `fL l ≤ fR r + 2` for all `l ∈ L, r ∈ R`, then `{L | R}` has
integer atomic weight `0`. -/
theorem HasIntAtomicWeight.of_ofLists_farStarFuzzy {L R : List Game.{u}}
    {fL fR : Game.{u} → ℤ} (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    (hLR : ∀ l ∈ L, ∀ r ∈ R, fL l ≤ fR r + 2) (hfuzzy : FarStarFuzzy (Game.ofLists L R)) :
    HasIntAtomicWeight (Game.ofLists L R) 0 := by
  have : IsShort (Game.ofLists L R) :=
    IsShort.ofLists (fun l hl ↦ (hL l hl).1) (fun r hr ↦ (hR r hr).1)
  have h1 := farStarGT_up_add_of_farStarFuzzy_bounds hL hR hLR hfuzzy
  have h2 : FarStarGT (Game.up - Game.ofLists L R) := by
    rw [sub_eq_add_neg, neg_ofLists]
    refine farStarGT_up_add_of_farStarFuzzy_bounds (hasIntAtomicWeight_neg_map hR)
      (hasIntAtomicWeight_neg_map hL) (fun _ hg₁ _ hg₂ ↦ ?_)
      (by rw [← neg_ofLists, farStarFuzzy_neg_iff]; exact hfuzzy)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg₁
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg₂
    have hle := hLR l hl r hr
    simp only [neg_neg]
    omega
  rw [hasIntAtomicWeight_iff, zero_zsmul, farStarEquiv_iff_farStarGT]
  simpa only [sub_zero] using ⟨h1, h2⟩

/-- **Integer Atomic Weight Calculus (`FarStarGT` branch).** If `x = max_{l ∈ L} (fL l - 1) ≤
y = min_{r ∈ R} (fR r + 1)` and `FarStarGT {L | R}`, then `{L | R}` has integer atomic
weight `y`. -/
theorem HasIntAtomicWeight.of_ofLists_int_farStarGT {L R : List Game.{u}}
    {fL fR : Game.{u} → ℤ} {x y : ℤ} (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    (hx : (∀ l ∈ L, fL l - 2 < x) ∧ (∃ l ∈ L, x = fL l - 1))
    (hy : (∀ r ∈ R, y < fR r + 2) ∧ (∃ r ∈ R, y = fR r + 1)) (hxy : x ≤ y)
    (hgt : FarStarGT (Game.ofLists L R)) : HasIntAtomicWeight (Game.ofLists L R) y :=
  HasIntAtomicWeight.of_ofLists_farStarGT_bounds hL hR (let ⟨r, hr, e⟩ := hy.2; ⟨r, hr, e.symm⟩)
    (fun r hr ↦ by have hlt := hy.1 r hr; omega)
    (fun l hl ↦ by have hlt := hx.1 l hl; omega) hgt

/-- **Integer Atomic Weight Calculus (`FarStarLT` branch).** If `x = max_{l ∈ L} (fL l - 1) ≤
y = min_{r ∈ R} (fR r + 1)` and `FarStarLT {L | R}`, then `{L | R}` has integer atomic
weight `x`. -/
theorem HasIntAtomicWeight.of_ofLists_int_farStarLT {L R : List Game.{u}}
    {fL fR : Game.{u} → ℤ} {x y : ℤ} (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    (hx : (∀ l ∈ L, fL l - 2 < x) ∧ (∃ l ∈ L, x = fL l - 1))
    (hy : (∀ r ∈ R, y < fR r + 2) ∧ (∃ r ∈ R, y = fR r + 1)) (hxy : x ≤ y)
    (hlt : FarStarLT (Game.ofLists L R)) : HasIntAtomicWeight (Game.ofLists L R) x :=
  HasIntAtomicWeight.of_ofLists_farStarLT_bounds hL hR (let ⟨l, hl, e⟩ := hx.2; ⟨l, hl, e.symm⟩)
    (fun l hl ↦ by have hlt' := hx.1 l hl; omega)
    (fun r hr ↦ by have hlt' := hy.1 r hr; omega) hlt

/-- **Integer Atomic Weight Calculus (`FarStarFuzzy` branch).** If `x = max_{l ∈ L} (fL l - 1) ≤
y = min_{r ∈ R} (fR r + 1)` and `FarStarFuzzy {L | R}`, then `{L | R}` has integer atomic
weight `0`. -/
theorem HasIntAtomicWeight.of_ofLists_int_farStarFuzzy {L R : List Game.{u}}
    {fL fR : Game.{u} → ℤ} {x y : ℤ} (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    (hx : (∀ l ∈ L, fL l - 2 < x) ∧ (∃ l ∈ L, x = fL l - 1))
    (hy : (∀ r ∈ R, y < fR r + 2) ∧ (∃ r ∈ R, y = fR r + 1)) (hxy : x ≤ y)
    (hfuzzy : FarStarFuzzy (Game.ofLists L R)) : HasIntAtomicWeight (Game.ofLists L R) 0 :=
  HasIntAtomicWeight.of_ofLists_farStarFuzzy hL hR
    (fun l hl r hr ↦ by
      have hltL := hx.1 l hl
      have hltR := hy.1 r hr
      omega) hfuzzy

/-- **Integer-Valued Atomic Weight Calculus.** If `{L | R}` has nonempty short option lists
with integer atomic weights `fL` and `fR` such that `S = {fL - 2 | fR + 2}` equals an integer,
then `{L | R}` has integer atomic weight `min_{r ∈ R} (fR r + 1)` under `FarStarGT`,
`max_{l ∈ L} (fL l - 1)` under `FarStarLT`, and `0` under `FarStarFuzzy`. -/
theorem HasIntAtomicWeight.of_ofLists_int {L R : List Game.{u}} (hLne : L ≠ []) (hRne : R ≠ [])
    {fL fR : Game.{u} → ℤ} (hL : ∀ l ∈ L, IsShort l ∧ HasIntAtomicWeight l (fL l))
    (hR : ∀ r ∈ R, IsShort r ∧ HasIntAtomicWeight r (fR r))
    (hz : ∃ z : ℤ, Game.ofLists (L.map fun l ↦ ((fL l - 2 : ℤ) : Game.{u}))
      (R.map fun r ↦ ((fR r + 2 : ℤ) : Game.{u})) = (z : Game.{u})) :
    ∃ n : ℤ, HasIntAtomicWeight (Game.ofLists L R) n ∧
      (FarStarGT (Game.ofLists L R) → (∀ r ∈ R, n ≤ fR r + 1) ∧ ∃ r ∈ R, n = fR r + 1) ∧
      (FarStarLT (Game.ofLists L R) → (∀ l ∈ L, fL l - 1 ≤ n) ∧ ∃ l ∈ L, n = fL l - 1) ∧
      (FarStarFuzzy (Game.ofLists L R) → n = 0) := by
  have hLR_int : ∀ a ∈ L.map (fun l ↦ fL l - 2), ∀ b ∈ R.map (fun r ↦ fR r + 2), a + 2 ≤ b := by
    rw [← exists_intCast_ofLists_iff (mt List.map_eq_nil_iff.mp hLne)
      (mt List.map_eq_nil_iff.mp hRne)]
    simpa only [List.map_map, Function.comp_def] using hz
  obtain ⟨_, hl₀, hlmax⟩ := exists_max_mem_list (mt List.map_eq_nil_iff.mp hLne : L.map fL ≠ [])
  obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hl₀
  obtain ⟨_, hr₀, hrmin⟩ := exists_min_mem_list (mt List.map_eq_nil_iff.mp hRne : R.map fR ≠ [])
  obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hr₀
  have hx : (∀ l ∈ L, fL l - 2 < fL l₁ - 1) ∧ (∃ l ∈ L, fL l₁ - 1 = fL l - 1) :=
    ⟨fun l hl ↦ by have hle := hlmax (fL l) (List.mem_map_of_mem hl); omega, ⟨l₁, hl₁, rfl⟩⟩
  have hy : (∀ r ∈ R, fR r₁ + 1 < fR r + 2) ∧ (∃ r ∈ R, fR r₁ + 1 = fR r + 1) :=
    ⟨fun r hr ↦ by have hle := hrmin (fR r) (List.mem_map_of_mem hr); omega, ⟨r₁, hr₁, rfl⟩⟩
  have hxy : fL l₁ - 1 ≤ fR r₁ + 1 := by
    have hle := hLR_int (fL l₁ - 2) (List.mem_map_of_mem hl₁) (fR r₁ + 2) (List.mem_map_of_mem hr₁)
    omega
  have : IsShort (Game.ofLists L R) :=
    IsShort.ofLists (fun l hl ↦ (hL l hl).1) (fun r hr ↦ (hR r hr).1)
  rcases farStar_trichotomy (Game.ofLists L R) with hgt | hlt | hfuzzy
  · exact ⟨fR r₁ + 1, HasIntAtomicWeight.of_ofLists_int_farStarGT hL hR hx hy hxy hgt,
      fun _ ↦ ⟨fun r hr ↦ by have hle := hy.1 r hr; omega, hy.2⟩,
      fun hlt' ↦ (hgt.not_farStarLT hlt').elim, fun hf ↦ (hgt.not_farStarFuzzy hf).elim⟩
  · exact ⟨fL l₁ - 1, HasIntAtomicWeight.of_ofLists_int_farStarLT hL hR hx hy hxy hlt,
      fun hgt' ↦ (hgt'.not_farStarLT hlt).elim,
      fun _ ↦ ⟨fun l hl ↦ by have hle := hx.1 l hl; omega, hx.2⟩,
      fun hf ↦ (hlt.not_farStarFuzzy hf).elim⟩
  · exact ⟨0, HasIntAtomicWeight.of_ofLists_int_farStarFuzzy hL hR hx hy hxy hfuzzy,
      fun hgt' ↦ (hfuzzy.not_farStarGT hgt').elim,
      fun hlt' ↦ (hfuzzy.not_farStarLT hlt').elim, fun _ ↦ rfl⟩

end SetTheory.Game
