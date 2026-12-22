/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Projective.TopologicalLineArrangements.BadRightSweep

import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringEvolution
import PaperLib.Geometry.Projective.TopologicalLineArrangements.InteriorApexTriangles
import PaperLib.Geometry.Projective.TopologicalLineArrangements.SemicircleBounds

/-!
# Left Half-Plane Sweep Extraction and Exclusion of Adjacent Bad Lines

This module constructs the left half-plane sweep `HL` (with reversed slope rank `sMax + 1 - s`)
from `BadLinePair` and combines it with `BadLinePair.buildRightSweep` and
`not_both_halfPlaneSweeps` to prove `PaperLib.LineArrangement.not_adjacent_bad_lines`: no two
distinct BAD lines ($t_2 = 2$, $a_2 = 0$) can meet at an ordinary vertex in a finite non-pencil,
non-near-pencil crossing pseudoline arrangement with at least $8$ lines.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.LineArrangement.BadLinePair.sL`: reversed `s`-rank on `P.D` (`P.sMax + 1 - P.s d`).
- `PaperLib.LineArrangement.BadLinePair.s1L`: reversed singleton `s`-rank
  (`P.sMax + 1 - P.s1`), satisfying the sentinel invariant that `s1L = P.sMax + 1` lies strictly
  outside `[1, P.sMax]` when `P.s1 = 0` (no singleton `s`-group).
- `PaperLib.LineArrangement.BadLinePair.buildLeftSweep`: constructs the left half-plane sweep
  `HL` from `BadLinePair`.

## Main results

- `PaperLib.LineArrangement.not_adjacent_bad_lines`: rules out two distinct BAD lines meeting at
  an ordinary vertex.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

open scoped unitInterval LinearAlgebra.Projectivization
open Set LineArrangement

namespace PaperLib.LineArrangement

section LeftHalfPlaneSweep

private lemma permAt_lt_of_parallel {n : ℕ} (W : WiringDiagram n) {i j : Fin n} (hij : i < j)
    (hpar : W.slope i = W.slope j) :
    ∀ k ≤ W.numEvents, W.permAt k i < W.permAt k j := by
  intro k hk
  induction k with
  | zero =>
    rw [W.permAt_zero, Equiv.Perm.one_apply, Equiv.Perm.one_apply]; exact hij
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    let t : Fin W.numEvents := ⟨k, hk⟩
    have hlt_i := W.lt_idx t
    have hnotboth : ¬ (W.inEvent t i ∧ W.inEvent t j) := fun ⟨hi, hj⟩ ↦
      hij.ne (W.parallel_disjoint t i j hpar hi hj)
    by_cases hi : W.inEvent t i
    · have hj : ¬ W.inEvent t j := fun h ↦ hnotboth ⟨hi, h⟩
      rw [permAt_succ_of_not_inEvent W hj]
      have hvi := W.permAt_succ_val_of_inEvent hi
      have hi1 := ((W.inEvent_iff t i).mp hi).1
      have hi2 := ((W.inEvent_iff t i).mp hi).2
      have hj_not := (W.inEvent_iff t j).not.mp hj
      have hlt' : (W.permAt t.val i).val < (W.permAt t.val j).val := hprev
      change (W.permAt (t.val + 1) i).val < (W.permAt t.val j).val
      rw [hvi]; omega
    · by_cases hj : W.inEvent t j
      · rw [permAt_succ_of_not_inEvent W hi]
        have hvj := W.permAt_succ_val_of_inEvent hj
        have hj1 := ((W.inEvent_iff t j).mp hj).1
        have hj2 := ((W.inEvent_iff t j).mp hj).2
        have hi_not := (W.inEvent_iff t i).not.mp hi
        have hlt' : (W.permAt t.val i).val < (W.permAt t.val j).val := hprev
        change (W.permAt t.val i).val < (W.permAt (t.val + 1) j).val
        rw [hvj]; omega
      · rw [permAt_succ_of_not_inEvent W hi, permAt_succ_of_not_inEvent W hj]
        exact hprev

namespace BadLinePair

variable {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₁ L₂ : Set (ℙ ℝ (Fin 3 → ℝ))}
variable {hL₂ : L₂ ∈ 𝒜}
variable (P : BadLinePair (𝒜 := 𝒜) (L₁ := L₁) hL₂)

private local instance instNonemptyD : Nonempty P.D :=
  ⟨⟨⟨3, by have := P.hn7; omega⟩, by dsimp; have := P.hn7; omega⟩⟩

/-- Reversed `s`-rank on `P.D` for the left half-plane sweep. -/
@[expose] public noncomputable def sL (d : P.D) : ℕ := P.sMax + 1 - P.s d

/-- Reversed singleton `s`-rank (`P.sMax + 1 - P.s1`) for the left half-plane sweep.
Sentinel invariant: since `P.s1 = 0` represents the absence of a singleton `s`-group in `P.D`
(lying strictly below `[1, P.sMax]`), `s1L = P.sMax + 1` lies strictly outside `[1, P.sMax]` in
that case, matching `G_s + 1 - s1` in `HalfPlaneSweep`. -/
@[expose] public noncomputable def s1L : ℕ := P.sMax + 1 - P.s1

/-- Embedding of left-half-plane strands (`topA ↦ 1`, `mid d ↦ d`, `botC ↦ n - 1`)
into `Fin P.n`. -/
private def wireL : SweepStrand P.D → Fin P.n
  | .topA => P.w1
  | .mid d => d.val
  | .botC => P.wn1

@[simp] private lemma wireL_topA : P.wireL .topA = P.w1 := by rfl

@[simp] private lemma wireL_mid (d : P.D) : P.wireL (.mid d) = d.val := by rfl

@[simp] private lemma wireL_botC : P.wireL .botC = P.wn1 := by rfl

private lemma wireL_ne_w0 (x : SweepStrand P.D) : P.wireL x ≠ P.w0 := fun h ↦ by
  have hv := congrArg Fin.val h; have hn7 := P.hn7
  cases x with
  | topA => simp only [wireL_topA, w1_val] at hv; omega
  | mid d => simp only [wireL_mid] at hv; have := d.property.1; omega
  | botC => simp only [wireL_botC, wn1_val] at hv; omega

private lemma wireL_ne_w2 (x : SweepStrand P.D) : P.wireL x ≠ P.w2 := fun h ↦ by
  have hv := congrArg Fin.val h; have hn7 := P.hn7
  cases x with
  | topA => simp only [wireL_topA, w1_val] at hv; omega
  | mid d => simp only [wireL_mid] at hv; have := d.property.1; omega
  | botC => simp only [wireL_botC, wn1_val] at hv; omega

private lemma wireL_ne_wn2 (x : SweepStrand P.D) : P.wireL x ≠ P.wn2 := fun h ↦ by
  have hv := congrArg Fin.val h; have hn7 := P.hn7
  cases x with
  | topA => simp only [wireL_topA, w1_val] at hv; omega
  | mid d => simp only [wireL_mid] at hv; have := d.property.2; omega
  | botC => simp only [wireL_botC, wn1_val] at hv; omega

private lemma wireL_injective : Function.Injective P.wireL := by
  intro x y h
  have hv := congrArg Fin.val h
  have hn7 := P.hn7
  cases x with
  | topA =>
    cases y with
    | topA => rfl
    | botC => simp only [wireL_topA, wireL_botC, w1_val, wn1_val] at hv; omega
    | mid d => simp only [wireL_topA, wireL_mid, w1_val] at hv; have := d.property; omega
  | botC =>
    cases y with
    | topA => simp only [wireL_topA, wireL_botC, w1_val, wn1_val] at hv; omega
    | botC => rfl
    | mid d => simp only [wireL_botC, wireL_mid, wn1_val] at hv; have := d.property; omega
  | mid d₁ =>
    cases y with
    | topA => simp only [wireL_topA, wireL_mid, w1_val] at hv; have := d₁.property; omega
    | botC => simp only [wireL_botC, wireL_mid, wn1_val] at hv; have := d₁.property; omega
    | mid d₂ => dsimp [wireL] at hv; exact congrArg SweepStrand.mid (Subtype.ext (Fin.ext hv))

/-- Crossing time on wire `0` of `wireL x`. -/
private def t0L (x : SweepStrand P.D) : Fin P.S.W.numEvents := P.t0 (P.wireL x) (P.wireL_ne_w0 x)

/-- Crosscut angle of `wireL x`. -/
private def angL (x : SweepStrand P.D) : ℝ := P.R.C.angle (P.S.eSort (P.wireL x))

private lemma t0L_topA : P.t0L .topA = P.tMin := P.ht_min_eq1.symm

private lemma t0L_botC : P.t0L .botC = P.tMax := P.ht_max_eqn1.symm

private lemma t0L_lt_iff {x₁ x₂ : SweepStrand P.D} :
    P.t0L x₁ < P.t0L x₂ ↔ strandY P.yMax P.y x₁ < strandY P.yMax P.y x₂ := by
  cases x₁ <;> cases x₂
  · simp
  · rename_i d; simp only [strandY_topA, strandY_mid, t0L_topA]
    exact ⟨fun _ ↦ (P.hy_bounds d).1, fun _ ↦ (P.ht_min_lt_D d.val d.property).1⟩
  · simp only [strandY_topA, strandY_botC, t0L_topA, t0L_botC]
    obtain ⟨d⟩ := (inferInstance : Nonempty P.D)
    exact ⟨fun _ ↦ Nat.zero_lt_succ _,
      fun _ ↦ (P.ht_min_lt_D d.val d.property).1.trans (P.ht_min_lt_D d.val d.property).2⟩
  · rename_i d; simp only [strandY_mid, strandY_topA, t0L_topA, Nat.not_lt_zero, iff_false, not_lt]
    exact (P.ht_min_lt_D d.val d.property).1.le
  · rename_i d₁ d₂
    simp only [strandY_mid]
    exact (P.hy_lt_iff (P.wireL_ne_w0 (.mid d₁)) (P.wireL_ne_w0 (.mid d₂))).symm
  · rename_i d; simp only [strandY_mid, strandY_botC, t0L_botC]
    exact ⟨fun _ ↦ Nat.lt_succ_of_le (P.hy_bounds d).2, fun _ ↦ (P.ht_min_lt_D d.val d.property).2⟩
  · simp only [strandY_botC, strandY_topA, t0L_topA, t0L_botC, Nat.not_lt_zero, iff_false, not_lt]
    obtain ⟨d⟩ := (inferInstance : Nonempty P.D)
    exact ((P.ht_min_lt_D d.val d.property).1.trans (P.ht_min_lt_D d.val d.property).2).le
  · rename_i d; simp only [strandY_botC, strandY_mid, t0L_botC]
    constructor
    · intro h; exact False.elim (not_lt.mpr (P.ht_min_lt_D d.val d.property).2.le h)
    · intro h; have := (P.hy_bounds d).2; omega
  · simp

private lemma t0L_eq_iff {x₁ x₂ : SweepStrand P.D} :
    P.t0L x₁ = P.t0L x₂ ↔ strandY P.yMax P.y x₁ = strandY P.yMax P.y x₂ := by
  constructor
  · intro h
    rcases lt_trichotomy (strandY P.yMax P.y x₁) (strandY P.yMax P.y x₂) with hlt | heq | hgt
    · exact False.elim ((P.t0L_lt_iff.mpr hlt).ne h)
    · exact heq
    · exact False.elim ((P.t0L_lt_iff.mpr hgt).ne' h)
  · intro h
    rcases lt_trichotomy (P.t0L x₁) (P.t0L x₂) with hlt | heq | hgt
    · exact False.elim ((P.t0L_lt_iff.mp hlt).ne h)
    · exact heq
    · exact False.elim ((P.t0L_lt_iff.mp hgt).ne' h)

private lemma hsL_bounds (d : P.D) : 1 ≤ P.sL d ∧ P.sL d ≤ P.sMax := by
  have := P.hs_bounds d; dsimp [sL]; omega

private lemma angL_gt_iff {x₁ x₂ : SweepStrand P.D} :
    P.angL x₂ < P.angL x₁ ↔ strandZ P.sMax P.sL x₁ < strandZ P.sMax P.sL x₂ := by
  have h1_D : ∀ d : P.D, P.R.C.angle (P.S.eSort P.w1) < P.R.C.angle (P.S.eSort d.val) := fun d ↦ by
    rw [P.h12_eq]; exact P.h2_lt_D d.val d.property.1
  have hD_n1 : ∀ d : P.D, P.R.C.angle (P.S.eSort d.val) < P.R.C.angle (P.S.eSort P.wn1) :=
      fun d ↦ by
    rw [← P.hn2_n1_eq]; exact P.hD_lt_n2 d.val d.property.2
  have h1_n1 : P.R.C.angle (P.S.eSort P.w1) < P.R.C.angle (P.S.eSort P.wn1) := by
    obtain ⟨d⟩ := (inferInstance : Nonempty P.D); exact (h1_D d).trans (hD_n1 d)
  cases x₁ <;> cases x₂
  · simp
  · rename_i d; simp only [strandZ_topA, strandZ_mid, angL, wireL]
    constructor
    · intro h; exact False.elim (not_lt.mpr (h1_D d).le h)
    · intro h; have := (P.hsL_bounds d).2; omega
  · simp only [strandZ_topA, strandZ_botC, angL, wireL, Nat.not_lt_zero, iff_false, not_lt]
    exact h1_n1.le
  · rename_i d; simp only [strandZ_mid, strandZ_topA, angL, wireL]
    exact ⟨fun _ ↦ Nat.lt_succ_of_le (P.hsL_bounds d).2, fun _ ↦ h1_D d⟩
  · rename_i d₁ d₂; simp only [strandZ_mid, angL, wireL]
    have hb1 := P.hs_bounds d₁; have hb2 := P.hs_bounds d₂
    have hiff := P.hs_lt_iff (d₁ := d₂) (d₂ := d₁)
    dsimp [sL]
    constructor
    · intro h; have := hiff.mpr h; omega
    · intro h; exact hiff.mp (by omega)
  · rename_i d; simp only [strandZ_mid, strandZ_botC, angL, wireL, Nat.not_lt_zero, iff_false,
      not_lt]
    exact (hD_n1 d).le
  · simp only [strandZ_botC, strandZ_topA, angL, wireL]
    exact ⟨fun _ ↦ Nat.zero_lt_succ _, fun _ ↦ h1_n1⟩
  · rename_i d; simp only [strandZ_botC, strandZ_mid, angL, wireL]
    exact ⟨fun _ ↦ (P.hsL_bounds d).1, fun _ ↦ hD_n1 d⟩
  · simp

private lemma angL_eq_iff {x₁ x₂ : SweepStrand P.D} :
    P.angL x₁ = P.angL x₂ ↔ strandZ P.sMax P.sL x₁ = strandZ P.sMax P.sL x₂ := by
  constructor
  · intro h
    rcases lt_trichotomy (strandZ P.sMax P.sL x₁) (strandZ P.sMax P.sL x₂) with hlt | heq | hgt
    · exact False.elim ((P.angL_gt_iff.mpr hlt).ne' h)
    · exact heq
    · exact False.elim ((P.angL_gt_iff.mpr hgt).ne h)
  · intro h
    rcases lt_trichotomy (P.angL x₁) (P.angL x₂) with hlt | heq | hgt
    · exact False.elim ((P.angL_gt_iff.mp hlt).ne' h)
    · exact heq
    · exact False.elim ((P.angL_gt_iff.mp hgt).ne h)

/-- An event of `P.S.W` lies in the left half-plane if its entire block sits strictly above
wire `0`. -/
private abbrev isLeftEvt (t : Fin P.S.W.numEvents) : Prop :=
  P.S.W.rightIdx t < (P.S.W.permAt t.val P.w0).val

private instance instDecidablePredIsLeftEvt : DecidablePred P.isLeftEvt :=
  fun _ ↦ Nat.decLt _ _

private lemma isLeftEvt_bounds {t : Fin P.S.W.numEvents} (hl : P.isLeftEvt t) :
    P.tMin < t ∧ 1 ≤ P.S.W.leftIdx t ∧ P.S.W.rightIdx t < P.n - 2 := by
  have hn7 := P.hn7
  have ht_gt : P.tMin < t := by
    by_contra hle
    have h0 := P.slot_0_le_tmin (le_of_not_gt hle)
    dsimp [isLeftEvt] at hl; omega
  have h1_le : 1 ≤ P.S.W.leftIdx t := by
    have hn2 := P.slot_wn2_gt_tmin ht_gt (le_of_lt t.isLt)
    have hnotn2 := P.not_inEvent_wn2_gt_tmin ht_gt
    rw [WiringDiagram.inEvent_iff, hn2] at hnotn2
    have hlt_i := P.S.W.lt_idx t; omega
  have hrt_lt : P.S.W.rightIdx t < P.n - 2 := by
    rcases lt_trichotomy t P.tMax with hlt | rfl | hgt
    · have h02 : P.w2 ≠ P.w0 := fun h ↦ by
        have hv := congrArg Fin.val h; change 2 = 0 at hv; omega
      have h0_lt_2 : P.S.W.permAt t.val P.w0 < P.S.W.permAt t.val P.w2 :=
        permAt_lt_before_of_crossing P.S.W (P.w0_lt P.w2 h02) (P.slope_0_ne P.w2 h02)
          (P.ht0_in0 P.w2 h02) (P.ht0_ink P.w2 h02) (by rw [← P.ht_max_eq2]; exact hlt.le)
      have hn1 := P.slot_wn1_le_tmax hlt.le
      have h2_ne_n1 : P.w2 ≠ P.wn1 := fun h ↦ by
        have hv := congrArg Fin.val h; change 2 = P.n - 1 at hv; omega
      have h2_lt_n1 : (P.S.W.permAt t.val P.w2).val < P.n - 1 := by
        have hlt_n := (P.S.W.permAt t.val P.w2).isLt
        have hne : (P.S.W.permAt t.val P.w2).val ≠ P.n - 1 := fun h ↦
          h2_ne_n1 ((P.S.W.permAt t.val).injective (Fin.ext (by omega)))
        omega
      have h02' : (P.S.W.permAt t.val P.w0).val < (P.S.W.permAt t.val P.w2).val := h0_lt_2
      dsimp [isLeftEvt] at hl; omega
    · have h0 := P.ht0_in0 P.w2
        (by intro h; have hv := congrArg Fin.val h; rw [P.w2_val] at hv; change 2 = 0 at hv; omega)
      rw [← P.ht_max_eq2] at h0
      change P.S.W.inEvent P.tMax P.w0 at h0
      have h2 := ((P.S.W.inEvent_iff _ _).mp h0).2; dsimp [isLeftEvt] at hl; omega
    · have hw2 := P.slot_w2_gt_tmax hgt (le_of_lt t.isLt)
      have hnot2 := P.not_inEvent_w2_gt_tmax hgt
      rw [WiringDiagram.inEvent_iff, hw2] at hnot2
      have h0 := P.slot_0_gt_tmax hgt (le_of_lt t.isLt)
      have hlt_i := P.S.W.lt_idx t
      dsimp [isLeftEvt] at hl; omega
  exact ⟨ht_gt, h1_le, hrt_lt⟩

/-- Lower slot index (shifted by `-1`) for a left-half-plane event. -/
private def loL (t : Fin P.S.W.numEvents) : ℕ :=
  if P.isLeftEvt t then P.S.W.leftIdx t - 1 else 0

/-- Upper slot index (shifted by `-1`) for a left-half-plane event. -/
private def hiL (t : Fin P.S.W.numEvents) : ℕ :=
  if P.isLeftEvt t then P.S.W.rightIdx t - 1 else 0

private lemma hiL_lt (t : Fin P.S.W.numEvents) : P.hiL t < P.n - 3 := by
  have hn7 := P.hn7
  dsimp [hiL]
  by_cases hl : P.isLeftEvt t
  · simp only [hl, ite_true]; have := (P.isLeftEvt_bounds hl).2.2; omega
  · simp only [hl, ite_false]; omega

/-- End bijection `Fin (P.n - 3) ≃ SweepStrand P.D` matching `permAt numEvents (wireL x) - 1`. -/
private def permLEnd : Fin (P.n - 3) ≃ SweepStrand P.D where
  toFun i :=
    let w := (P.S.W.permAt P.S.W.numEvents).symm
      ⟨i.val + 1, by have := P.hn7; have := i.isLt; omega⟩
    if h1 : w = P.w1 then .topA
    else if hn1 : w = P.wn1 then .botC
    else .mid ⟨w, by
      have hn7 := P.hn7
      have hw_slot : (P.S.W.permAt P.S.W.numEvents w).val = i.val + 1 := by
        dsimp [w]; simp only [Equiv.apply_symm_apply]
      have hw0 : w.val ≠ 0 := fun h ↦ by
        have h0 := P.slot_0_gt_tmax P.tMax.isLt le_rfl
        have : w = P.w0 := Fin.ext h
        rw [this] at hw_slot; have := i.isLt; omega
      have hw1 : w.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
      have hw2 : w.val ≠ 2 := fun h ↦ by
        have h2 := P.slot_w2_gt_tmax P.tMax.isLt le_rfl
        have : w = P.w2 := Fin.ext h
        rw [this] at hw_slot; have := i.isLt; omega
      have hwn2 : w.val ≠ P.n - 2 := fun h ↦ by
        have hn2 := P.slot_wn2_gt_tmin P.tMin.isLt le_rfl
        have : w = P.wn2 := Fin.ext h
        rw [this] at hw_slot; omega
      have hwn1 : w.val ≠ P.n - 1 := fun h ↦ hn1 (Fin.ext h)
      have := w.isLt; omega⟩
  invFun x :=
    ⟨(P.S.W.permAt P.S.W.numEvents (P.wireL x)).val - 1, by
      have hn7 := P.hn7
      have hlt_n := (P.S.W.permAt P.S.W.numEvents (P.wireL x)).isLt
      have hne0 : (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val ≠ 0 := fun h ↦ by
        have hn2 := P.slot_wn2_gt_tmin P.tMin.isLt le_rfl
        exact P.wireL_ne_wn2 x ((P.S.W.permAt P.S.W.numEvents).injective (Fin.ext (by omega)))
      have hnen2 : (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val ≠ P.n - 2 := fun h ↦ by
        have h2 := P.slot_w2_gt_tmax P.tMax.isLt le_rfl
        exact P.wireL_ne_w2 x ((P.S.W.permAt P.S.W.numEvents).injective (Fin.ext (by omega)))
      have hnen1 : (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val ≠ P.n - 1 := fun h ↦ by
        have h0 := P.slot_0_gt_tmax P.tMax.isLt le_rfl
        exact P.wireL_ne_w0 x ((P.S.W.permAt P.S.W.numEvents).injective (Fin.ext (by omega)))
      omega⟩
  left_inv i := by
    dsimp only
    have hw_slot : (P.S.W.permAt P.S.W.numEvents
        ((P.S.W.permAt P.S.W.numEvents).symm
          ⟨i.val + 1, by have := P.hn7; have := i.isLt; omega⟩)).val = i.val + 1 := by
      simp only [Equiv.apply_symm_apply]
    split_ifs with h1 hn1
    · exact Fin.ext (by dsimp [wireL]; rw [← h1, hw_slot]; omega)
    · exact Fin.ext (by dsimp [wireL]; rw [← hn1, hw_slot]; omega)
    · exact Fin.ext (by dsimp [wireL]; rw [hw_slot]; omega)
  right_inv x := by
    dsimp only
    have hpos : 1 ≤ (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val := by
      by_contra hlt
      have h0 : (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val = 0 := by omega
      have hn2 := P.slot_wn2_gt_tmin P.tMin.isLt le_rfl
      exact P.wireL_ne_wn2 x ((P.S.W.permAt P.S.W.numEvents).injective (Fin.ext (by omega)))
    have hfin_eq : (⟨(P.S.W.permAt P.S.W.numEvents (P.wireL x)).val - 1 + 1,
        by
          have := P.hn7; have := (P.S.W.permAt P.S.W.numEvents (P.wireL x)).isLt; omega⟩ :
        Fin P.n) =
        P.S.W.permAt P.S.W.numEvents (P.wireL x) := Fin.ext (by dsimp; omega)
    have hw_eq : (P.S.W.permAt P.S.W.numEvents).symm
        ⟨(P.S.W.permAt P.S.W.numEvents (P.wireL x)).val - 1 + 1,
          by have := P.hn7; have := (P.S.W.permAt P.S.W.numEvents (P.wireL x)).isLt; omega⟩ =
        P.wireL x := by
      rw [hfin_eq, Equiv.symm_apply_apply]
    simp only [hw_eq]
    have hn7 := P.hn7
    cases x with
    | topA => simp only [wireL, ↓reduceDIte]
    | botC =>
      have hne : P.wn1 ≠ P.w1 := fun h ↦ by
        have hv := congrArg Fin.val h; change P.n - 1 = 1 at hv; omega
      simp only [wireL, hne, ↓reduceDIte]
    | mid d =>
      have hne1 : d.val ≠ P.w1 := fun h ↦ by
        have hv := congrArg Fin.val h; rw [P.w1_val] at hv; have := d.property.1; omega
      have hnen1 : d.val ≠ P.wn1 := fun h ↦ by
        have hv := congrArg Fin.val h; rw [P.wn1_val] at hv; have := d.property.2; omega
      simp only [wireL, hne1, hnen1, ↓reduceDIte]

private lemma permLEnd_symm_val (x : SweepStrand P.D) :
    ((P.permLEnd).symm x).val + 1 = (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val := by
  have hpos : 1 ≤ (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val := by
    by_contra hlt
    have h0 : (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val = 0 := by omega
    have hn2 := P.slot_wn2_gt_tmin P.tMin.isLt le_rfl
    exact P.wireL_ne_wn2 x ((P.S.W.permAt P.S.W.numEvents).injective (Fin.ext (by omega)))
  change (P.S.W.permAt P.S.W.numEvents (P.wireL x)).val - 1 + 1 = _
  omega

/-- Backward masked evolution starting from `permLEnd` at `numEvents`. -/
private def permLRev : Fin (P.S.W.numEvents + 1) → (Fin (P.n - 3) ≃ SweepStrand P.D) :=
  evolveMasked P.permLEnd (fun t ↦ P.isLeftEvt t.rev) (fun t ↦ P.loL t.rev)
    (fun t ↦ P.hiL t.rev) (fun t ↦ P.hiL_lt t.rev)

/-- Forward-indexed masked evolution of `SweepStrand P.D` for the left half-plane. -/
private def permLFull (k : Fin (P.S.W.numEvents + 1)) : Fin (P.n - 3) ≃ SweepStrand P.D :=
  P.permLRev k.rev

private lemma permLFull_eq_evolveMasked (k : Fin (P.S.W.numEvents + 1)) :
    P.permLFull k = evolveMasked (P.permLFull 0) P.isLeftEvt P.loL P.hiL P.hiL_lt k := by
  refine eq_evolveMasked P.isLeftEvt P.loL P.hiL P.hiL_lt P.permLFull (fun t ↦ ?_) k
  have hcast : t.castSucc.rev = t.rev.succ := Fin.ext (by
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)
  have hsucc : t.succ.rev = t.rev.castSucc := Fin.ext (by
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)
  have hrev_step : P.permLFull t.castSucc =
      if P.isLeftEvt t then
        (reverseIntervalPerm (P.loL t) (P.hiL t) (P.hiL_lt t)).trans (P.permLFull t.succ)
      else P.permLFull t.succ := by
    dsimp only [permLFull, permLRev]
    rw [hcast, hsucc, evolveMasked_succ]
    simp only [Fin.rev_rev]
  by_cases hl : P.isLeftEvt t
  · simp only [hl, ite_true] at hrev_step ⊢
    ext i
    rw [Equiv.trans_apply, hrev_step, Equiv.trans_apply, reverseIntervalPerm_involutive]
  · simp only [hl, ite_false] at hrev_step ⊢
    exact hrev_step.symm

/-- Core two-part backward invariant for `permLRev`:
- after crossing wire `0` (`t0L u < k`), `permLFull k` tracks `permAt k (wireL u) - 1` exactly;
- at or before crossing wire `0` (`k ≤ t0L x`), `permLFull k` stays frozen at
  `permAt (t0L x + 1) (wireL x) - 1` and lies at or above `permAt k w0 - 1`. -/
private lemma permLRev_inv (m : Fin (P.S.W.numEvents + 1)) :
    (∀ u : SweepStrand P.D, (P.t0L u).val < m.rev.val →
      ((P.permLRev m).symm u).val + 1 = (P.S.W.permAt m.rev.val (P.wireL u)).val) ∧
    (∀ x : SweepStrand P.D, m.rev.val ≤ (P.t0L x).val →
      ((P.permLRev m).symm x).val + 1 = (P.S.W.permAt ((P.t0L x).val + 1) (P.wireL x)).val ∧
      (P.S.W.permAt m.rev.val P.w0).val ≤ ((P.permLRev m).symm x).val + 1) := by
  refine Fin.induction ?_ ?_ m
  · constructor
    · intro u _
      have h0rev : (0 : Fin (P.S.W.numEvents + 1)).rev.val = P.S.W.numEvents := by
        simp only [Fin.val_rev, Fin.val_zero]; omega
      rw [h0rev]
      dsimp only [permLRev]
      rw [evolveMasked_zero]
      exact P.permLEnd_symm_val u
    · intro x hx
      have h0rev : (0 : Fin (P.S.W.numEvents + 1)).rev.val = P.S.W.numEvents := by
        simp only [Fin.val_rev, Fin.val_zero]; omega
      rw [h0rev] at hx
      exact False.elim (not_le_of_gt (P.t0L x).isLt hx)
  · intro m' ih
    obtain ⟨ihA, ihB⟩ := ih
    let t : Fin P.S.W.numEvents := m'.rev
    have hm_succ_rev : m'.succ.rev.val = t.val := by
      simp only [t, Fin.val_rev, Fin.val_succ]; omega
    have hm_cast_rev : m'.castSucc.rev.val = t.val + 1 := by
      simp only [t, Fin.val_rev, Fin.val_castSucc]; omega
    by_cases hl : P.isLeftEvt t
    · have hbd := P.isLeftEvt_bounds hl
      have h0_not : ¬ P.S.W.inEvent t P.w0 := fun h0 ↦ by
        have h2 := h0.2; dsimp [isLeftEvt] at hl; omega
      have h0_eq : P.S.W.permAt (t.val + 1) P.w0 = P.S.W.permAt t.val P.w0 :=
        permAt_succ_of_not_inEvent P.S.W h0_not
      constructor
      · intro u hu
        rw [hm_succ_rev] at hu ⊢
        have hprev := ihA u (by rw [hm_cast_rev]; omega)
        rw [hm_cast_rev] at hprev
        have hrew := evolveMasked_symm_succ_pos P.permLEnd (fun j ↦ P.isLeftEvt j.rev)
          (fun j ↦ P.loL j.rev) (fun j ↦ P.hiL j.rev) (fun j ↦ P.hiL_lt j.rev) hl u
        change (P.permLRev m'.succ).symm u =
          reverseIntervalPerm (P.loL t) (P.hiL t) (P.hiL_lt t)
            ((P.permLRev m'.castSucc).symm u) at hrew
        rw [hrew]
        have hstep := P.S.W.permAt_succ_of_lt t.isLt
        have hinv_w : P.S.W.permAt t.val (P.wireL u) =
            reverseIntervalPerm (P.S.W.leftIdx t) (P.S.W.rightIdx t) (P.S.W.rightIdx_lt t)
              (P.S.W.permAt (t.val + 1) (P.wireL u)) := by
          rw [hstep]; simp only [Equiv.trans_apply, reverseIntervalPerm_involutive]
        rw [hinv_w]
        dsimp only [loL, hiL]
        simp only [hl, ite_true]
        by_cases hmem : P.S.W.leftIdx t ≤ (P.S.W.permAt (t.val + 1) (P.wireL u)).val ∧
            (P.S.W.permAt (t.val + 1) (P.wireL u)).val ≤ P.S.W.rightIdx t
        · have hmem' : P.S.W.leftIdx t - 1 ≤ ((P.permLRev m'.castSucc).symm u).val ∧
              ((P.permLRev m'.castSucc).symm u).val ≤ P.S.W.rightIdx t - 1 := by omega
          rw [reverseIntervalPerm_apply_of_mem _ hmem'.1 hmem'.2,
            reverseIntervalPerm_apply_of_mem (P.S.W.rightIdx_lt t) hmem.1 hmem.2]
          omega
        · have hlt_i := P.S.W.lt_idx t
          have hmem' : ¬ (P.S.W.leftIdx t - 1 ≤ ((P.permLRev m'.castSucc).symm u).val ∧
              ((P.permLRev m'.castSucc).symm u).val ≤ P.S.W.rightIdx t - 1) := by omega
          rw [reverseIntervalPerm_apply_of_not_mem _ hmem',
            reverseIntervalPerm_apply_of_not_mem (P.S.W.rightIdx_lt t) hmem]
          exact hprev
      · intro x hx
        rw [hm_succ_rev] at hx ⊢
        have hx_gt : t.val + 1 ≤ (P.t0L x).val := by
          by_contra hlt
          have heq : P.t0L x = t := Fin.ext (by omega)
          exact h0_not (by rw [← heq]; exact P.ht0_in0 (P.wireL x) (P.wireL_ne_w0 x))
        obtain ⟨hprev1, hprev2⟩ := ihB x (by rw [hm_cast_rev]; exact hx_gt)
        rw [hm_cast_rev] at hprev2
        have hrew := evolveMasked_symm_succ_pos P.permLEnd (fun j ↦ P.isLeftEvt j.rev)
          (fun j ↦ P.loL j.rev) (fun j ↦ P.hiL j.rev) (fun j ↦ P.hiL_lt j.rev) hl x
        change (P.permLRev m'.succ).symm x =
          reverseIntervalPerm (P.loL t) (P.hiL t) (P.hiL_lt t)
            ((P.permLRev m'.castSucc).symm x) at hrew
        rw [hrew]
        have hnot_mem : ¬ (P.loL t ≤ ((P.permLRev m'.castSucc).symm x).val ∧
            ((P.permLRev m'.castSucc).symm x).val ≤ P.hiL t) := by
          have hlt_i := P.S.W.lt_idx t
          dsimp [loL, hiL]; simp only [hl, ite_true]
          rw [h0_eq] at hprev2; dsimp [isLeftEvt] at hl; omega
        rw [reverseIntervalPerm_apply_of_not_mem (P.hiL_lt t) hnot_mem]
        rw [h0_eq] at hprev2
        exact ⟨hprev1, hprev2⟩
    · have hperm_eq : ∀ z, (P.permLRev m'.succ).symm z = (P.permLRev m'.castSucc).symm z :=
        fun z ↦ evolveMasked_symm_succ_neg P.permLEnd (fun j ↦ P.isLeftEvt j.rev)
          (fun j ↦ P.loL j.rev) (fun j ↦ P.hiL j.rev) (fun j ↦ P.hiL_lt j.rev) hl z
      constructor
      · intro u hu
        rw [hm_succ_rev] at hu ⊢
        rw [hperm_eq u]
        have hu_not : ¬ P.S.W.inEvent t (P.wireL u) := by
          intro hu_in
          by_cases h0_in : P.S.W.inEvent t P.w0
          · have heq := P.ht0_uniq (P.wireL u) (P.wireL_ne_w0 u) t h0_in hu_in
            have hv := congrArg Fin.val heq; dsimp [t0L] at hu; omega
          · have hgt0 : P.S.W.permAt t.val (P.wireL u) < P.S.W.permAt t.val P.w0 :=
              permAt_gt_after_of_crossing P.S.W (P.w0_lt _ (P.wireL_ne_w0 u))
                (P.slope_0_ne _ (P.wireL_ne_w0 u))
                (P.ht0_in0 _ (P.wireL_ne_w0 u)) (P.ht0_ink _ (P.wireL_ne_w0 u))
                hu (le_of_lt t.isLt)
            have h1 : (P.S.W.permAt t.val (P.wireL u)).val < (P.S.W.permAt t.val P.w0).val := hgt0
            rw [WiringDiagram.inEvent_iff] at h0_in hu_in
            dsimp [isLeftEvt] at hl; omega
        have hprev := ihA u (by rw [hm_cast_rev]; omega)
        rw [hm_cast_rev, permAt_succ_of_not_inEvent P.S.W hu_not] at hprev
        exact hprev
      · intro x hx
        rw [hm_succ_rev] at hx ⊢
        rw [hperm_eq x]
        by_cases hx_gt : t.val + 1 ≤ (P.t0L x).val
        · obtain ⟨h1, h2⟩ := ihB x (by rw [hm_cast_rev]; exact hx_gt)
          rw [hm_cast_rev] at h2
          exact ⟨h1, le_trans (P.slot_0_mono (Nat.le_succ t.val) t.isLt) h2⟩
        · have heq : P.t0L x = t := Fin.ext (by omega)
          have h0_in : P.S.W.inEvent t P.w0 := by
            rw [← heq]; exact P.ht0_in0 (P.wireL x) (P.wireL_ne_w0 x)
          have hx_in : P.S.W.inEvent t (P.wireL x) := by
            rw [← heq]; exact P.ht0_ink (P.wireL x) (P.wireL_ne_w0 x)
          have hprev := ihA x (by rw [hm_cast_rev, heq]; omega)
          rw [hm_cast_rev] at hprev
          have h0_before := (P.slot_0_of_inEvent h0_in).1
          have hx_after : P.S.W.leftIdx t ≤ (P.S.W.permAt (t.val + 1) (P.wireL x)).val := by
            have hv := P.S.W.permAt_succ_val_of_inEvent hx_in
            have h1 := ((P.S.W.inEvent_iff _ _).mp hx_in).1
            have h2 := ((P.S.W.inEvent_iff _ _).mp hx_in).2; omega
          refine ⟨by rw [heq]; exact hprev, ?_⟩
          rw [hprev, h0_before]; exact hx_after

private lemma permLFull_inv (k : Fin (P.S.W.numEvents + 1)) :
    (∀ u : SweepStrand P.D, (P.t0L u).val < k.val →
      ((P.permLFull k).symm u).val + 1 = (P.S.W.permAt k.val (P.wireL u)).val) ∧
    (∀ x : SweepStrand P.D, k.val ≤ (P.t0L x).val →
      ((P.permLFull k).symm x).val + 1 = (P.S.W.permAt ((P.t0L x).val + 1) (P.wireL x)).val ∧
      (P.S.W.permAt k.val P.w0).val ≤ ((P.permLFull k).symm x).val + 1) := by
  have h := P.permLRev_inv k.rev
  rw [Fin.rev_rev] at h
  exact h

/-- Exact left-half-plane sweep `HL` on `SweepStrand P.D` (forward in time, reversed slope rank),
constructed by compressing `P.S.W` to left-half-plane events via `compressFwdPerm` and
`evolvePerm_compress_fwd`. -/
public noncomputable def buildLeftSweep (harr : IsLineArrangement 𝒜) :
    HalfPlaneSweep P.D P.yMax P.sMax P.y P.sL P.y1 P.s1L := by
  let HR := P.buildRightSweep harr
  let S := activeSteps P.isLeftEvt
  let emb := activeStepOrderIso P.isLeftEvt
  let loC : Fin S.card → ℕ := fun j ↦ P.loL (emb j).val
  let hiC : Fin S.card → ℕ := fun j ↦ P.hiL (emb j).val
  have hiC_lt : ∀ j : Fin S.card, hiC j < P.n - 3 := fun j ↦ P.hiL_lt (emb j).val
  let permC := compressFwdPerm (P.permLFull 0) P.isLeftEvt P.loL P.hiL P.hiL_lt
  have hpermC_eq : permC = evolvePerm (P.permLFull 0) loC hiC hiC_lt :=
    compressFwdPerm_eq_evolvePerm (P.permLFull 0) P.isLeftEvt P.loL P.hiL P.hiL_lt
  have hcomp := evolvePerm_compress_fwd (P.permLFull 0) P.isLeftEvt P.loL P.hiL P.hiL_lt
  have hmemL : ∀ j : Fin S.card, P.isLeftEvt (emb j).val :=
    activeStepOrderIso_mem P.isLeftEvt
  have hstep_full : ∀ j : Fin S.card,
      permC j.castSucc = P.permLFull (emb j).val.castSucc ∧
      permC j.succ = P.permLFull (emb j).val.succ := fun j ↦ by
    have h1 := hcomp.1 j
    exact ⟨h1.1.trans (P.permLFull_eq_evolveMasked _).symm,
      h1.2.trans (P.permLFull_eq_evolveMasked _).symm⟩
  have hlast_full : permC (Fin.last S.card) = P.permLEnd := by
    have h1 : permC (Fin.last S.card) = P.permLFull (Fin.last P.S.W.numEvents) :=
      hcomp.2.trans (P.permLFull_eq_evolveMasked _).symm
    rw [h1]
    dsimp [permLFull, permLRev]
    have hrev0 : (Fin.last P.S.W.numEvents).rev = 0 := Fin.ext (by simp)
    rw [hrev0, evolveMasked_zero]
  have hzero_slot : ∀ x : SweepStrand P.D,
      ((P.permLFull 0).symm x).val + 1 =
        (P.S.W.permAt ((P.t0L x).val + 1) (P.wireL x)).val :=
    fun x ↦ ((P.permLFull_inv 0).2 x (Nat.zero_le _)).1
  -- Strict monotonicity of `(permLFull 0).symm` in lex `(strandY, strandZ_L)`.
  have hstart_mono : ∀ {x₁ x₂ : SweepStrand P.D},
      (strandY P.yMax P.y x₁ < strandY P.yMax P.y x₂ ∨
        (strandY P.yMax P.y x₁ = strandY P.yMax P.y x₂ ∧
          strandZ P.sMax P.sL x₁ < strandZ P.sMax P.sL x₂)) →
      (P.permLFull 0).symm x₁ < (P.permLFull 0).symm x₂ := by
    intro x₁ x₂ h
    apply Fin.lt_def.mpr
    have h1 := hzero_slot x₁
    have h2 := hzero_slot x₂
    rcases h with hylt | ⟨hyeq, hzlt⟩
    · have htlt : P.t0L x₁ < P.t0L x₂ := P.t0L_lt_iff.mpr hylt
      have h0_in1 : P.S.W.inEvent (P.t0L x₁) P.w0 := P.ht0_in0 _ (P.wireL_ne_w0 x₁)
      have hx1_in : P.S.W.inEvent (P.t0L x₁) (P.wireL x₁) := P.ht0_ink _ (P.wireL_ne_w0 x₁)
      have h0_in2 : P.S.W.inEvent (P.t0L x₂) P.w0 := P.ht0_in0 _ (P.wireL_ne_w0 x₂)
      have hx2_in : P.S.W.inEvent (P.t0L x₂) (P.wireL x₂) := P.ht0_ink _ (P.wireL_ne_w0 x₂)
      have hlt1 : (P.S.W.permAt ((P.t0L x₁).val + 1) (P.wireL x₁)).val <
          (P.S.W.permAt ((P.t0L x₁).val + 1) P.w0).val := by
        have hgt := permAt_gt_after_of_crossing P.S.W (P.w0_lt _ (P.wireL_ne_w0 x₁))
          (P.slope_0_ne _ (P.wireL_ne_w0 x₁)) h0_in1 hx1_in (Nat.lt_succ_self _) (P.t0L x₁).isLt
        exact hgt
      have hle2 : (P.S.W.permAt ((P.t0L x₁).val + 1) P.w0).val ≤
          (P.S.W.permAt (P.t0L x₂).val P.w0).val :=
        P.slot_0_mono htlt (le_of_lt (P.t0L x₂).isLt)
      have hle3 : (P.S.W.permAt (P.t0L x₂).val P.w0).val ≤
          (P.S.W.permAt ((P.t0L x₂).val + 1) (P.wireL x₂)).val := by
        rw [(P.slot_0_of_inEvent h0_in2).1]
        have hv := P.S.W.permAt_succ_val_of_inEvent hx2_in
        have ha := ((P.S.W.inEvent_iff _ _).mp hx2_in).1
        have hb := ((P.S.W.inEvent_iff _ _).mp hx2_in).2; omega
      omega
    · have hteq : P.t0L x₁ = P.t0L x₂ := P.t0L_eq_iff.mpr hyeq
      have hang : P.angL x₂ < P.angL x₁ := P.angL_gt_iff.mpr hzlt
      have hne : x₁ ≠ x₂ := fun h ↦ hang.ne (by rw [h])
      have hin1 : P.S.W.inEvent (P.t0L x₁) (P.wireL x₁) := P.ht0_ink _ (P.wireL_ne_w0 x₁)
      have hin2 : P.S.W.inEvent (P.t0L x₁) (P.wireL x₂) := by
        rw [hteq]; exact P.ht0_ink _ (P.wireL_ne_w0 x₂)
      have hlt_slot : P.S.W.permAt (P.t0L x₁).val (P.wireL x₂) <
          P.S.W.permAt (P.t0L x₁).val (P.wireL x₁) := by
        by_contra hge
        have hgt : P.S.W.permAt (P.t0L x₁).val (P.wireL x₁) <
            P.S.W.permAt (P.t0L x₁).val (P.wireL x₂) :=
          lt_of_le_of_ne (le_of_not_gt hge)
            (fun heq ↦ hne (P.wireL_injective ((P.S.W.permAt _).injective heq)))
        exact lt_asymm hang (angle_lt_of_inEvent_lt P.S hin1 hin2 hgt)
      have hv1 := P.S.W.permAt_succ_val_of_inEvent hin1
      have hv2 := P.S.W.permAt_succ_val_of_inEvent hin2
      have hlt' : (P.S.W.permAt (P.t0L x₁).val (P.wireL x₂)).val <
          (P.S.W.permAt (P.t0L x₁).val (P.wireL x₁)).val := hlt_slot
      rw [hteq] at h1 hv1 hv2 hlt'
      omega
  -- Strict monotonicity of `permLEnd.symm` in lex `(strandZ_L, strandY)`.
  have hend_mono : ∀ {x₁ x₂ : SweepStrand P.D},
      (strandZ P.sMax P.sL x₁ < strandZ P.sMax P.sL x₂ ∨
        (strandZ P.sMax P.sL x₁ = strandZ P.sMax P.sL x₂ ∧
          strandY P.yMax P.y x₁ < strandY P.yMax P.y x₂)) →
      P.permLEnd.symm x₁ < P.permLEnd.symm x₂ := by
    intro x₁ x₂ h
    apply Fin.lt_def.mpr
    have h1 := P.permLEnd_symm_val x₁
    have h2 := P.permLEnd_symm_val x₂
    rcases h with hzlt | ⟨hzeq, hylt⟩
    · have hang : P.angL x₂ < P.angL x₁ := P.angL_gt_iff.mpr hzlt
      have hw_lt : P.wireL x₂ < P.wireL x₁ :=
        lt_of_not_ge fun hge ↦ not_le_of_gt hang (P.S.angle_mono hge)
      have hsl : P.S.W.slope (P.wireL x₂) ≠ P.S.W.slope (P.wireL x₁) :=
        fun h ↦ hang.ne ((P.S.slope_eq_iff _ _).mp h)
      obtain ⟨tc, ⟨h2c, h1c⟩, -⟩ := P.S.W.existsUnique_crossing _ _ hsl
      have hgt := permAt_gt_after_of_crossing P.S.W hw_lt hsl h2c h1c tc.isLt le_rfl
      have hgt' : (P.S.W.permAt P.S.W.numEvents (P.wireL x₁)).val <
          (P.S.W.permAt P.S.W.numEvents (P.wireL x₂)).val := hgt
      omega
    · have hangeq := P.angL_eq_iff.mpr hzeq
      have htlt := P.t0L_lt_iff.mpr hylt
      have hne : x₁ ≠ x₂ := fun heq ↦ htlt.ne (by rw [heq])
      have hw_lt : P.wireL x₁ < P.wireL x₂ := by
        by_contra hge
        have hgt : P.wireL x₂ < P.wireL x₁ :=
          lt_of_le_of_ne (le_of_not_gt hge) (P.wireL_injective.ne hne.symm)
        have hrev := crossing_lt_of_parallel P.S.W (P.w0_lt _ (P.wireL_ne_w0 x₂)) hgt
          (P.slope_0_ne _ (P.wireL_ne_w0 x₂)) ((P.S.slope_eq_iff _ _).mpr hangeq.symm)
          ⟨P.ht0_in0 _ (P.wireL_ne_w0 x₂), P.ht0_ink _ (P.wireL_ne_w0 x₂)⟩
          ⟨P.ht0_in0 _ (P.wireL_ne_w0 x₁), P.ht0_ink _ (P.wireL_ne_w0 x₁)⟩
        exact lt_asymm htlt hrev
      have hpar : P.S.W.slope (P.wireL x₁) = P.S.W.slope (P.wireL x₂) :=
        (P.S.slope_eq_iff _ _).mpr hangeq
      have hlt_end := permAt_lt_of_parallel P.S.W hw_lt hpar P.S.W.numEvents le_rfl
      have hlt' : (P.S.W.permAt P.S.W.numEvents (P.wireL x₁)).val <
          (P.S.W.permAt P.S.W.numEvents (P.wireL x₂)).val := hlt_end
      omega
  -- Helper: any slot inside `[loL t, hiL t]` at `permLFull t.castSucc` corresponds to a strand
  -- participating in `t` (with `t0L x < t`).
  have hslot_in_left : ∀ (t : Fin P.S.W.numEvents) (hl : P.isLeftEvt t) (i : Fin (P.n - 3)),
      P.loL t ≤ i.val → i.val ≤ P.hiL t →
      let x := P.permLFull t.castSucc i
      P.t0L x < t ∧ (P.S.W.permAt t.val (P.wireL x)).val = i.val + 1 ∧
        P.S.W.inEvent t (P.wireL x) := by
    intro t hl i hlo hhi
    dsimp only
    let x := P.permLFull t.castSucc i
    have hbd := P.isLeftEvt_bounds hl
    have hlo' : P.loL t = P.S.W.leftIdx t - 1 := by dsimp [loL]; simp only [hl, ite_true]
    have hhi' : P.hiL t = P.S.W.rightIdx t - 1 := by dsimp [hiL]; simp only [hl, ite_true]
    rw [hlo'] at hlo; rw [hhi'] at hhi
    have hix : ((P.permLFull t.castSucc).symm x).val = i.val := by simp [x]
    have hgt_t0 : P.t0L x < t := by
      by_contra hle
      have hB := ((P.permLFull_inv t.castSucc).2 x (le_of_not_gt hle)).2
      simp only [Fin.val_castSucc] at hB
      rw [hix] at hB
      have hlt_i := P.S.W.lt_idx t
      dsimp [isLeftEvt] at hl; omega
    have hslot := (P.permLFull_inv t.castSucc).1 x hgt_t0
    simp only [Fin.val_castSucc] at hslot
    rw [hix] at hslot
    have hin : P.S.W.inEvent t (P.wireL x) := by
      have hlt_i := P.S.W.lt_idx t
      rw [WiringDiagram.inEvent_iff]; omega
    exact ⟨hgt_t0, hslot.symm, hin⟩
  refine
    { hy_bounds := P.hy_bounds
      hs_bounds := P.hsL_bounds
      hpair_inj := fun d₁ d₂ hy hs ↦ HR.hpair_inj d₁ d₂ hy (by
        have := P.hs_bounds d₁; have := P.hs_bounds d₂; dsimp [sL] at hs; omega)
      hy1_uniq := HR.hy1_uniq
      hs1_uniq := fun d hc ↦ by
        have hfilt : (Finset.univ.filter fun d' : P.D ↦ P.s d' = P.s d) =
            (Finset.univ.filter fun d' : P.D ↦ P.sL d' = P.sL d) := by
          ext d'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 := P.hs_bounds d'; have h2 := P.hs_bounds d
          exact ⟨fun h ↦ by dsimp [sL]; rw [h], fun h ↦ by dsimp [sL] at h; omega⟩
        have heq := HR.hs1_uniq d (by rw [hfilt]; exact hc)
        dsimp [sL, s1L]; rw [heq]
      hy_dup := HR.hy_dup
      hs_dup := by
        obtain ⟨d₁, d₂, hne, heq⟩ := HR.hs_dup
        exact ⟨d₁, d₂, hne, by dsimp [sL]; rw [heq]⟩
      K := P.n - 3
      T := S.card
      lo := loC
      hi := hiC
      lt_idx := fun j ↦ by
        have hl := hmemL j
        have hbd := P.isLeftEvt_bounds hl
        have hlt := P.S.W.lt_idx (emb j).val
        dsimp [loC, hiC, loL, hiL]; simp only [hl, ite_true]; omega
      hi_lt := hiC_lt
      perm := permC
      perm_step := fun j i ↦
        compressFwdPerm_succ (P.permLFull 0) P.isLeftEvt P.loL P.hiL P.hiL_lt j i
      start_sorted := fun {i j} hij ↦ by
        dsimp only [permC]
        rw [compressFwdPerm_zero]
        let x₁ := P.permLFull 0 i; let x₂ := P.permLFull 0 j
        by_contra hnot; push Not at hnot
        have hne : x₁ ≠ x₂ := fun h ↦ hij.ne ((P.permLFull 0).injective h)
        have hrev : strandY P.yMax P.y x₂ < strandY P.yMax P.y x₁ ∨
            (strandY P.yMax P.y x₂ = strandY P.yMax P.y x₁ ∧
              strandZ P.sMax P.sL x₂ < strandZ P.sMax P.sL x₁) := by
          rcases lt_or_eq_of_le hnot.1 with hlt | heq
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, lt_of_le_of_ne (hnot.2 heq.symm) fun hzeq ↦ hne ?_⟩
            have hteq := P.t0L_eq_iff.mpr heq.symm
            have hangeq := P.angL_eq_iff.mpr hzeq.symm
            have hsl := (P.S.slope_eq_iff _ _).mpr hangeq
            exact P.wireL_injective (P.S.W.parallel_disjoint (P.t0L x₁) _ _ hsl
              (P.ht0_ink _ (P.wireL_ne_w0 x₁))
              (by rw [hteq]; exact P.ht0_ink _ (P.wireL_ne_w0 x₂)))
        have hji := hstart_mono hrev
        simp only [x₁, x₂, Equiv.symm_apply_apply] at hji
        exact lt_asymm hij hji
      end_sorted := fun {i j} hij ↦ by
        rw [hlast_full]
        let x₁ := P.permLEnd i; let x₂ := P.permLEnd j
        by_contra hnot; push Not at hnot
        have hne : x₁ ≠ x₂ := fun h ↦ hij.ne (P.permLEnd.injective h)
        have hrev : strandZ P.sMax P.sL x₂ < strandZ P.sMax P.sL x₁ ∨
            (strandZ P.sMax P.sL x₂ = strandZ P.sMax P.sL x₁ ∧
              strandY P.yMax P.y x₂ < strandY P.yMax P.y x₁) := by
          rcases lt_or_eq_of_le hnot.1 with hlt | heq
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, lt_of_le_of_ne (hnot.2 heq.symm) fun hyeq ↦ hne ?_⟩
            have hteq := P.t0L_eq_iff.mpr hyeq.symm
            have hangeq := P.angL_eq_iff.mpr heq.symm
            have hsl := (P.S.slope_eq_iff _ _).mpr hangeq
            exact P.wireL_injective (P.S.W.parallel_disjoint (P.t0L x₁) _ _ hsl
              (P.ht0_ink _ (P.wireL_ne_w0 x₁))
              (by rw [hteq]; exact P.ht0_ink _ (P.wireL_ne_w0 x₂)))
        have hji := hend_mono hrev
        simp only [x₁, x₂, Equiv.symm_apply_apply] at hji
        exact lt_asymm hij hji
      event_decreasing := fun j {i₁ i₂} hlo hlt hhi ↦ by
        let t := (emb j).val
        have hl : P.isLeftEvt t := hmemL j
        have hstep_eq : permC j.castSucc = P.permLFull t.castSucc := (hstep_full j).1
        change P.loL t ≤ i₁.val at hlo
        change i₂.val ≤ P.hiL t at hhi
        rw [hstep_eq]
        obtain ⟨-, hs1, hin1⟩ := hslot_in_left t hl i₁ hlo (le_trans hlt.le hhi)
        obtain ⟨-, hs2, hin2⟩ := hslot_in_left t hl i₂ (le_trans hlo hlt.le) hhi
        have hslot_lt : P.S.W.permAt t.val (P.wireL (P.permLFull t.castSucc i₁)) <
            P.S.W.permAt t.val (P.wireL (P.permLFull t.castSucc i₂)) := by
          apply Fin.lt_def.mpr
          have : i₁.val < i₂.val := hlt; omega
        exact P.angL_gt_iff.mp (angle_lt_of_inEvent_lt P.S hin1 hin2 hslot_lt)
      no_fresh_start_pair := fun j hsize ⟨hfresh_a, hfresh_b⟩ ↦ by
        let t := (emb j).val
        have hl : P.isLeftEvt t := hmemL j
        have hbd := P.isLeftEvt_bounds hl
        have hlo_eq : P.loL t = P.S.W.leftIdx t - 1 := by dsimp [loL]; simp only [hl, ite_true]
        have hhi_eq : P.hiL t = P.S.W.rightIdx t - 1 := by dsimp [hiL]; simp only [hl, ite_true]
        have hlr : P.loL t + 1 = P.hiL t := by change P.hiL t = P.loL t + 1 at hsize; omega
        have hszW : P.S.W.rightIdx t = P.S.W.leftIdx t + 1 := by omega
        let ilo : Fin (P.n - 3) := ⟨loC j, lt_trans (by omega : loC j < hiC j) (hiC_lt j)⟩
        let ihi : Fin (P.n - 3) := ⟨hiC j, hiC_lt j⟩
        have hilo_v : ilo.val = P.loL t := rfl
        have hihi_v : ihi.val = P.hiL t := rfl
        let a := permC j.castSucc ilo
        let b := permC j.castSucc ihi
        have hstep_j : permC j.castSucc = P.permLFull t.castSucc := (hstep_full j).1
        have ha_eq : a = P.permLFull t.castSucc ilo := by dsimp only [a]; rw [hstep_j]
        have hb_eq : b = P.permLFull t.castSucc ihi := by dsimp only [b]; rw [hstep_j]
        obtain ⟨hta, -, hin_a⟩ := hslot_in_left t hl ilo (by omega) (by omega)
        obtain ⟨htb, -, hin_b⟩ := hslot_in_left t hl ihi (by omega) (by omega)
        rw [← ha_eq] at hta hin_a
        rw [← hb_eq] at htb hin_b
        have hab_ne : a ≠ b := fun h ↦ by
          have heq := (permC j.castSucc).injective h
          have hv := congrArg Fin.val heq; omega
        have hwa_wb : P.wireL a ≠ P.wireL b := P.wireL_injective.ne hab_ne
        have ha_zero : (permC 0).symm a = ilo := by
          have hconst := evolvePerm_symm_const (P.permLFull 0)
            loC hiC hiC_lt a (Fin.zero_le j.castSucc) (fun j' _ hlt ↦ by
              simpa only [← hpermC_eq] using hfresh_a j' hlt)
          rw [← hpermC_eq] at hconst
          exact hconst.symm.trans (Equiv.symm_apply_apply (permC j.castSucc) ilo)
        have hb_zero : (permC 0).symm b = ihi := by
          have hconst := evolvePerm_symm_const (P.permLFull 0)
            loC hiC hiC_lt b (Fin.zero_le j.castSucc) (fun j' _ hlt ↦ by
              simpa only [← hpermC_eq] using hfresh_b j' hlt)
          rw [← hpermC_eq] at hconst
          exact hconst.symm.trans (Equiv.symm_apply_apply (permC j.castSucc) ihi)
        have hta_tb_ne : P.t0L a ≠ P.t0L b := by
          intro hEq
          have hsl : P.S.W.slope (P.wireL a) ≠ P.S.W.slope (P.wireL b) :=
            fun h ↦ hwa_wb (P.S.W.parallel_disjoint t _ _ h hin_a hin_b)
          obtain ⟨t₀, -, huniq⟩ := P.S.W.existsUnique_crossing (P.wireL a) (P.wireL b) hsl
          have h1 := huniq t ⟨hin_a, hin_b⟩
          have h2 := huniq (P.t0L a) ⟨P.ht0_ink _ (P.wireL_ne_w0 a),
            by rw [hEq]; exact P.ht0_ink _ (P.wireL_ne_w0 b)⟩
          exact hta.ne' (h1.trans h2.symm)
        have hpermC0 : permC 0 = P.permLFull 0 :=
          compressFwdPerm_zero (P.permLFull 0) P.isLeftEvt P.loL P.hiL P.hiL_lt
        have hta_lt_tb : P.t0L a < P.t0L b := by
          by_contra hge
          have hlt : P.t0L b < P.t0L a := lt_of_le_of_ne (le_of_not_gt hge) hta_tb_ne.symm
          have hba := hstart_mono (Or.inl (P.t0L_lt_iff.mp hlt))
          rw [← hpermC0, ha_zero, hb_zero] at hba
          have hv : ihi.val < ilo.val := hba
          omega
        have hno_between : ∀ (x : SweepStrand P.D),
            (∀ j' : Fin S.card, j' < j → ¬ (loC j' ≤ ((permC j'.castSucc).symm x).val ∧
              ((permC j'.castSucc).symm x).val ≤ hiC j')) →
            ∀ t' : Fin P.S.W.numEvents, P.t0L x < t' → t' < t → ¬ P.S.W.inEvent t' (P.wireL x) := by
          intro x hfr t' hxt' ht't hin'
          have hl' : P.isLeftEvt t' := by
            have hgt0 : P.S.W.permAt t'.val (P.wireL x) < P.S.W.permAt t'.val P.w0 :=
              permAt_gt_after_of_crossing P.S.W (P.w0_lt _ (P.wireL_ne_w0 x))
                (P.slope_0_ne _ (P.wireL_ne_w0 x))
                (P.ht0_in0 _ (P.wireL_ne_w0 x)) (P.ht0_ink _ (P.wireL_ne_w0 x))
                hxt' (le_of_lt t'.isLt)
            have h0_not' : ¬ P.S.W.inEvent t' P.w0 := fun h0' ↦
              hxt'.ne' (P.ht0_uniq _ (P.wireL_ne_w0 x) t' h0' hin')
            rw [WiringDiagram.inEvent_iff] at h0_not' hin'
            have hgt0' : (P.S.W.permAt t'.val (P.wireL x)).val < (P.S.W.permAt t'.val P.w0).val :=
              hgt0
            dsimp [isLeftEvt]; omega
          have ht'S : t' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t', hl'⟩
          let j' : Fin S.card := emb.symm ⟨t', ht'S⟩
          have hemb_j' : (emb j').val = t' := congrArg Subtype.val (emb.apply_symm_apply ⟨t', ht'S⟩)
          have hj'_lt : j' < j := by
            by_contra hge
            have hle : (emb j).val ≤ (emb j').val := emb.monotone (le_of_not_gt hge)
            rw [hemb_j'] at hle; exact not_lt.mpr hle ht't
          have hslot_x := (P.permLFull_inv t'.castSucc).1 x hxt'
          simp only [Fin.val_castSucc] at hslot_x
          have hperm_j' : permC j'.castSucc = P.permLFull t'.castSucc := by
            have h1 := (hstep_full j').1; rwa [hemb_j'] at h1
          have hmem_j' : loC j' ≤ ((permC j'.castSucc).symm x).val ∧
              ((permC j'.castSucc).symm x).val ≤ hiC j' := by
            rw [hperm_j']
            have hbd' := P.isLeftEvt_bounds hl'
            have hlo' : loC j' = P.S.W.leftIdx t' - 1 := by
              change P.loL (emb j').val = _; rw [hemb_j']; dsimp [loL]; simp only [hl', ite_true]
            have hhi' : hiC j' = P.S.W.rightIdx t' - 1 := by
              change P.hiL (emb j').val = _; rw [hemb_j']; dsimp [hiL]; simp only [hl', ite_true]
            have hx1 := ((P.S.W.inEvent_iff _ _).mp hin').1
            have hx2 := ((P.S.W.inEvent_iff _ _).mp hin').2
            omega
          exact hfr j' hj'_lt hmem_j'
        have hno_w0 : ∀ t' : Fin P.S.W.numEvents, P.t0L a < t' → t' < P.t0L b →
            ¬ P.S.W.inEvent t' P.w0 := by
          intro t' h1 h2 h0_in
          have hlt_i := P.S.W.lt_idx t'
          let sR : Fin P.n := ⟨P.S.W.rightIdx t', P.S.W.rightIdx_lt t'⟩
          let w := (P.S.W.permAt t'.val).symm sR
          have hw_slot : P.S.W.permAt t'.val w = sR := (P.S.W.permAt t'.val).apply_symm_apply sR
          have hw_in : P.S.W.inEvent t' w := by
            rw [WiringDiagram.inEvent_iff, hw_slot]; exact ⟨hlt_i.le, le_rfl⟩
          have hw_ne0 : w ≠ P.w0 := fun h ↦ by
            have h0s := (P.slot_0_of_inEvent h0_in).1
            rw [← h, hw_slot] at h0s; dsimp [sR] at h0s; omega
          have ht'_eq : t' = P.t0 w hw_ne0 := P.ht0_uniq w hw_ne0 t' h0_in hw_in
          have hmin_lt : P.tMin < t' := lt_of_le_of_lt (P.tmin_le_t0 _ (P.wireL_ne_w0 a)) h1
          have hlt_max : t' < P.tMax := lt_of_lt_of_le h2 (P.t0_le_tmax _ (P.wireL_ne_w0 b))
          have hwD : 3 ≤ w.val ∧ w.val ≤ P.n - 3 := by
            have hw0 : w.val ≠ 0 := fun h ↦ hw_ne0 (Fin.ext h)
            have hw1 : w.val ≠ 1 := fun h ↦ hmin_lt.ne (P.ht_min_eq1.trans
              ((P.ht0_uniq P.w1 _ t' h0_in ((Fin.ext h : w = P.w1) ▸ hw_in)).symm))
            have hw2 : w.val ≠ 2 := fun h ↦ hlt_max.ne
              ((P.ht0_uniq P.w2 _ t' h0_in ((Fin.ext h : w = P.w2) ▸ hw_in)).trans
                P.ht_max_eq2.symm)
            have hwn2 : w.val ≠ P.n - 2 := fun h ↦ hmin_lt.ne (P.ht_min_eqn2.trans
              ((P.ht0_uniq P.wn2 _ t' h0_in ((Fin.ext h : w = P.wn2) ▸ hw_in)).symm))
            have hwn1 : w.val ≠ P.n - 1 := fun h ↦ hlt_max.ne
              ((P.ht0_uniq P.wn1 _ t' h0_in ((Fin.ext h : w = P.wn1) ▸ hw_in)).trans
                P.ht_max_eqn1.symm)
            have := w.isLt; omega
          let d : P.D := ⟨w, hwD⟩
          have hd_eq : P.t0L (.mid d) = t' := ht'_eq.symm
          have hta_lt_d : P.t0L a < P.t0L (.mid d) := by rw [hd_eq]; exact h1
          have hd_lt_tb : P.t0L (.mid d) < P.t0L b := by rw [hd_eq]; exact h2
          have hlt1 := hstart_mono (Or.inl (P.t0L_lt_iff.mp hta_lt_d))
          have hlt2 := hstart_mono (Or.inl (P.t0L_lt_iff.mp hd_lt_tb))
          rw [← hpermC0, ha_zero] at hlt1
          rw [← hpermC0, hb_zero] at hlt2
          have hv1 : ilo.val < ((permC 0).symm (.mid d)).val := hlt1
          have hv2 : ((permC 0).symm (.mid d)).val < ihi.val := hlt2
          omega
        obtain ⟨F, hApex⟩ := exists_apexTriangle_interior P.R P.S
          hwa_wb (P.wireL_ne_w0 a) (P.wireL_ne_w0 b)
          hin_a hin_b (P.ht0_ink _ (P.wireL_ne_w0 a)) (P.ht0_in0 _ (P.wireL_ne_w0 a))
          (P.ht0_ink _ (P.wireL_ne_w0 b)) (P.ht0_in0 _ (P.wireL_ne_w0 b))
          hszW hta.ne htb.ne hta_tb_ne
          (fun t' h1 h2 ↦ by
            change min t (P.t0L a) < t' at h1; change t' < max t (P.t0L a) at h2
            rw [min_eq_right hta.le] at h1; rw [max_eq_left hta.le] at h2
            exact hno_between a hfresh_a t' h1 h2)
          (fun t' h1 h2 ↦ by
            change min t (P.t0L b) < t' at h1; change t' < max t (P.t0L b) at h2
            rw [min_eq_right htb.le] at h1; rw [max_eq_left htb.le] at h2
            exact hno_between b hfresh_b t' h1 h2)
          (fun t' h1 h2 ↦ by
            change min (P.t0L a) (P.t0L b) < t' at h1; change t' < max (P.t0L a) (P.t0L b) at h2
            rw [min_eq_left hta_lt_tb.le] at h1; rw [max_eq_right hta_lt_tb.le] at h2
            exact hno_w0 t' h1 h2)
        rw [P.hL1_wire] at hApex
        exact P.hno_apex_1 F _ hApex
      no_fresh_end_pair := fun j hsize ⟨hfresh_a, hfresh_b⟩ ↦ by
        let t := (emb j).val
        have hl : P.isLeftEvt t := hmemL j
        have hbd := P.isLeftEvt_bounds hl
        have hlo_eq : P.loL t = P.S.W.leftIdx t - 1 := by dsimp [loL]; simp only [hl, ite_true]
        have hhi_eq : P.hiL t = P.S.W.rightIdx t - 1 := by dsimp [hiL]; simp only [hl, ite_true]
        have hlr : P.loL t + 1 = P.hiL t := by change P.hiL t = P.loL t + 1 at hsize; omega
        have hszW : P.S.W.rightIdx t = P.S.W.leftIdx t + 1 := by omega
        let ilo : Fin (P.n - 3) := ⟨loC j, lt_trans (by omega : loC j < hiC j) (hiC_lt j)⟩
        let ihi : Fin (P.n - 3) := ⟨hiC j, hiC_lt j⟩
        have hilo_v : ilo.val = P.loL t := rfl
        have hihi_v : ihi.val = P.hiL t := rfl
        let a := permC j.castSucc ilo
        let b := permC j.castSucc ihi
        have hstep_j : permC j.castSucc = P.permLFull t.castSucc := (hstep_full j).1
        have ha_eq : a = P.permLFull t.castSucc ilo := by dsimp only [a]; rw [hstep_j]
        have hb_eq : b = P.permLFull t.castSucc ihi := by dsimp only [b]; rw [hstep_j]
        obtain ⟨hta, hsa, hin_a⟩ := hslot_in_left t hl ilo (by omega) (by omega)
        obtain ⟨htb, hsb, hin_b⟩ := hslot_in_left t hl ihi (by omega) (by omega)
        rw [← ha_eq] at hta hsa hin_a
        rw [← hb_eq] at htb hsb hin_b
        have hslot_lt : P.S.W.permAt t.val (P.wireL a) < P.S.W.permAt t.val (P.wireL b) :=
          Fin.lt_def.mpr (by omega)
        have hang_lt : P.R.C.angle (P.S.eSort (P.wireL a)) < P.R.C.angle (P.S.eSort (P.wireL b)) :=
          angle_lt_of_inEvent_lt P.S hin_a hin_b hslot_lt
        have hno_after : ∀ (x : SweepStrand P.D), P.t0L x < t →
            (∀ j' : Fin S.card, j < j' → ¬ (loC j' ≤ ((permC j'.castSucc).symm x).val ∧
              ((permC j'.castSucc).symm x).val ≤ hiC j')) →
            ∀ t' : Fin P.S.W.numEvents, t < t' → ¬ P.S.W.inEvent t' (P.wireL x) := by
          intro x hxt hfr t' htt' hin'
          have hxt' : P.t0L x < t' := lt_trans hxt htt'
          have hl' : P.isLeftEvt t' := by
            have hgt0 : P.S.W.permAt t'.val (P.wireL x) < P.S.W.permAt t'.val P.w0 :=
              permAt_gt_after_of_crossing P.S.W (P.w0_lt _ (P.wireL_ne_w0 x))
                (P.slope_0_ne _ (P.wireL_ne_w0 x))
                (P.ht0_in0 _ (P.wireL_ne_w0 x)) (P.ht0_ink _ (P.wireL_ne_w0 x))
                hxt' (le_of_lt t'.isLt)
            have h0_not' : ¬ P.S.W.inEvent t' P.w0 := fun h0' ↦
              hxt'.ne' (P.ht0_uniq _ (P.wireL_ne_w0 x) t' h0' hin')
            rw [WiringDiagram.inEvent_iff] at h0_not' hin'
            have hgt0' : (P.S.W.permAt t'.val (P.wireL x)).val < (P.S.W.permAt t'.val P.w0).val :=
              hgt0
            dsimp [isLeftEvt]; omega
          have ht'S : t' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t', hl'⟩
          let j' : Fin S.card := emb.symm ⟨t', ht'S⟩
          have hemb_j' : (emb j').val = t' := congrArg Subtype.val (emb.apply_symm_apply ⟨t', ht'S⟩)
          have hj_lt : j < j' := by
            by_contra hge
            have hle : (emb j').val ≤ (emb j).val := emb.monotone (le_of_not_gt hge)
            rw [hemb_j'] at hle; exact not_lt.mpr hle htt'
          have hslot_x := (P.permLFull_inv t'.castSucc).1 x hxt'
          simp only [Fin.val_castSucc] at hslot_x
          have hperm_j' : permC j'.castSucc = P.permLFull t'.castSucc := by
            have h1 := (hstep_full j').1; rwa [hemb_j'] at h1
          have hmem_j' : loC j' ≤ ((permC j'.castSucc).symm x).val ∧
              ((permC j'.castSucc).symm x).val ≤ hiC j' := by
            rw [hperm_j']
            have hbd' := P.isLeftEvt_bounds hl'
            have hlo' : loC j' = P.S.W.leftIdx t' - 1 := by
              change P.loL (emb j').val = _; rw [hemb_j']; dsimp [loL]; simp only [hl', ite_true]
            have hhi' : hiC j' = P.S.W.rightIdx t' - 1 := by
              change P.hiL (emb j').val = _; rw [hemb_j']; dsimp [hiL]; simp only [hl', ite_true]
            have hx1 := ((P.S.W.inEvent_iff _ _).mp hin').1
            have hx2 := ((P.S.W.inEvent_iff _ _).mp hin').2
            omega
          exact hfr j' hj_lt hmem_j'
        have hlast_a : ∀ t' : Fin P.S.W.numEvents, t < t' → ¬ P.S.W.inEvent t' (P.wireL a) :=
          hno_after a hta hfresh_a
        have hlast_b : ∀ t' : Fin P.S.W.numEvents, t < t' → ¬ P.S.W.inEvent t' (P.wireL b) :=
          hno_after b htb hfresh_b
        have hpa_end : (P.S.W.permAt P.S.W.numEvents (P.wireL a)).val = P.S.W.rightIdx t := by
          rw [permAt_eq_of_no_event P.S.W (P.wireL a) t.isLt le_rfl
            (fun t' h1 _ ↦ hlast_a t' (Fin.lt_def.mpr h1))]
          have hv := P.S.W.permAt_succ_val_of_inEvent hin_a
          rw [Nat.succ_eq_add_one, hv]; omega
        have hpb_end : (P.S.W.permAt P.S.W.numEvents (P.wireL b)).val = P.S.W.leftIdx t := by
          rw [permAt_eq_of_no_event P.S.W (P.wireL b) t.isLt le_rfl
            (fun t' h1 _ ↦ hlast_b t' (Fin.lt_def.mpr h1))]
          have hv := P.S.W.permAt_succ_val_of_inEvent hin_b
          rw [Nat.succ_eq_add_one, hv]; omega
        have hno_mid : ∀ k : Fin P.n, ¬ (P.R.C.angle (P.S.eSort (P.wireL a)) < P.R.C.angle k ∧
            P.R.C.angle k < P.R.C.angle (P.S.eSort (P.wireL b))) := by
          intro k ⟨h1, h2⟩
          let m := P.S.eSort.symm k
          have hm : P.S.eSort m = k := P.S.eSort.apply_symm_apply k
          rw [← hm] at h1 h2
          have ham : P.wireL a < m := lt_of_not_ge fun hge ↦ not_le_of_gt h1 (P.S.angle_mono hge)
          have hmb : m < P.wireL b := lt_of_not_ge fun hge ↦ not_le_of_gt h2 (P.S.angle_mono hge)
          have hsl1 : P.S.W.slope (P.wireL a) ≠ P.S.W.slope m :=
            fun h ↦ h1.ne ((P.S.slope_eq_iff _ _).mp h)
          have hsl2 : P.S.W.slope m ≠ P.S.W.slope (P.wireL b) :=
            fun h ↦ h2.ne ((P.S.slope_eq_iff _ _).mp h)
          obtain ⟨t1, ⟨h1a, h1m⟩, -⟩ := P.S.W.existsUnique_crossing _ _ hsl1
          obtain ⟨t2, ⟨h2m, h2b⟩, -⟩ := P.S.W.existsUnique_crossing _ _ hsl2
          have hlt1 := permAt_gt_after_of_crossing P.S.W ham hsl1 h1a h1m t1.isLt le_rfl
          have hlt2 := permAt_gt_after_of_crossing P.S.W hmb hsl2 h2m h2b t2.isLt le_rfl
          have hv1 : (P.S.W.permAt P.S.W.numEvents m).val <
              (P.S.W.permAt P.S.W.numEvents (P.wireL a)).val := hlt1
          have hv2 : (P.S.W.permAt P.S.W.numEvents (P.wireL b)).val <
              (P.S.W.permAt P.S.W.numEvents m).val := hlt2
          omega
        obtain ⟨T, -, hApex, -⟩ := exists_apexTriangle_boundary_bot harr P.R P.S
          hin_a hin_b hszW hang_lt hno_mid hlast_a hlast_b
        exact P.hno_apex_2 _ _ hApex }

end BadLinePair

/-- **Exclusion of adjacent BAD lines**: in any finite non-pencil, non-near-pencil crossing
pseudoline arrangement with at least `8` lines in $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^3)$, no two
distinct BAD lines (`ordinaryCountOn = 2` and `apexTriangleCount = 0`) can intersect at an ordinary
vertex. -/
public theorem not_adjacent_bad_lines
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))}
    (hfin : 𝒜.Finite) (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) (h8 : 8 ≤ 𝒜.ncard)
    (hnotnp : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p < 𝒜.ncard - 1)
    {L₁ L₂ : Set (ℙ ℝ (Fin 3 → ℝ))} (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hL_ne : L₁ ≠ L₂)
    {q : ℙ ℝ (Fin 3 → ℝ)} (hq_L₁ : q ∈ L₁) (hq_L₂ : q ∈ L₂)
    (hq_m2 : multiplicity 𝒜 q = 2)
    (ht2_1 : ordinaryCountOn 𝒜 L₁ = 2) (ha0_1 : apexTriangleCount 𝒜 L₁ = 0)
    (ht2_2 : ordinaryCountOn 𝒜 L₂ = 2) (ha0_2 : apexTriangleCount 𝒜 L₂ = 0) :
    False := by
  obtain ⟨P⟩ := exists_badLinePair hfin hcross hnotp h8 hnotnp hL₁ hL₂ hL_ne
    hq_L₁ hq_L₂ hq_m2 ht2_1 ha0_1 ht2_2 ha0_2
  exact not_both_halfPlaneSweeps P.hs1_ne P.hsG_ne P.hy1_ne P.hyG_ne
    (P.buildRightSweep hcross.isLineArrangement)
    (P.buildLeftSweep hcross.isLineArrangement)

end LeftHalfPlaneSweep

end PaperLib.LineArrangement
