/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Projective.TopologicalLineArrangements.BadLinePair
public import PaperLib.Geometry.Projective.TopologicalLineArrangements.HalfPlaneSweep

import PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringEvolution
import PaperLib.Geometry.Projective.TopologicalLineArrangements.InteriorApexTriangles
import PaperLib.Geometry.Projective.TopologicalLineArrangements.SemicircleBounds

/-!
# Right Half-Plane Sweep Extraction for a Bad-Line Pair

Given `P : BadLinePair hL₂` (normalized crosscut and wiring-diagram data for two distinct BAD
lines $L_1 \ne L_2$ with $t_2 = 2$ and $a_2 = 0$ meeting at an ordinary vertex $q$ in a finite
non-near-pencil crossing pseudoline arrangement of size $\ge 8$), this module defines the
1-based compressed ranks on the interior wires `P.D = {3, ..., n - 3}` and extracts the right
half-plane sweep witness `HR : HalfPlaneSweep P.D P.yMax P.sMax P.y P.s P.y1 P.s1`:

- `BadLinePair.D`: the subtype of interior wires `3 ≤ k ≤ n - 3` (`|P.D| = n - 5 ≥ 2`).
- `BadLinePair.yMax`, `BadLinePair.sMax`, `BadLinePair.y`, `BadLinePair.s`: counts of distinct
  crossing-time and crosscut-angle groups on `P.D` and the corresponding 1-based order-preserving
  rank functions (`1 ≤ y d ≤ yMax` and `1 ≤ s d ≤ sMax`).
- `BadLinePair.y1`, `BadLinePair.s1`: unique singleton `y`- and `s`-ranks on `P.D`, using `0`
  as an out-of-range sentinel strictly below `[1, P.yMax]` / `[1, P.sMax]` whenever no singleton
  fiber exists (in which case `HalfPlaneSweep.hy1_uniq` / `hs1_uniq` holds vacuously).
- `BadLinePair.slot_0_mono`, `BadLinePair.slot_0_of_inEvent`: monotonicity and crossing-step
  slot formulas for wire `0` ($L_1$).
- `BadLinePair.buildRightSweep`: constructs `HR` on the high-slot side of wire `0` by restricting
  `P.S.W` to right-half-plane events (strictly below wire `0`) and compressing them in reverse
  chronological order via `PaperLib.Geometry.HyperplaneArrangement.Pseudoline.WiringEvolution`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.LineArrangement.BadLinePair.D`: interior wires `3, ..., n - 3`.
- `PaperLib.LineArrangement.BadLinePair.yMax`, `PaperLib.LineArrangement.BadLinePair.sMax`:
  numbers of distinct `y`- and `s`-rank groups on `P.D`.
- `PaperLib.LineArrangement.BadLinePair.y`, `PaperLib.LineArrangement.BadLinePair.s`:
  1-based compressed `y`- and `s`-ranks on `P.D`.
- `PaperLib.LineArrangement.BadLinePair.y1`, `PaperLib.LineArrangement.BadLinePair.s1`:
  unique singleton `y`- and `s`-ranks (with `0`-sentinel when no singleton exists).
- `PaperLib.LineArrangement.BadLinePair.buildRightSweep`: constructs the right half-plane sweep
  `HR` from `BadLinePair`.

## Main results

- `PaperLib.LineArrangement.BadLinePair.hy_bounds`,
  `PaperLib.LineArrangement.BadLinePair.hs_bounds`: rank range bounds `[1, yMax]` / `[1, sMax]`.
- `PaperLib.LineArrangement.BadLinePair.hy_lt_iff`,
  `PaperLib.LineArrangement.BadLinePair.hs_lt_iff`: order preservation of `y` and `s`.
- `PaperLib.LineArrangement.BadLinePair.hy1_uniq`,
  `PaperLib.LineArrangement.BadLinePair.hs1_uniq`: uniqueness of singleton `y`- and `s`-ranks
  (`y1` and `s1`).
- `PaperLib.LineArrangement.BadLinePair.hy1_ne`, `PaperLib.LineArrangement.BadLinePair.hyG_ne`,
  `PaperLib.LineArrangement.BadLinePair.hs1_ne`, `PaperLib.LineArrangement.BadLinePair.hsG_ne`:
  attainment of the extremal ranks `1` and `yMax` / `sMax`.
- `PaperLib.LineArrangement.BadLinePair.slot_0_mono`,
  `PaperLib.LineArrangement.BadLinePair.slot_0_of_inEvent`: slot monotonicity and transitions
  of wire `0`.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

open scoped unitInterval LinearAlgebra.Projectivization
open Set LineArrangement

namespace PaperLib.LineArrangement

section BadPairRanks

namespace BadLinePair

variable {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₁ L₂ : Set (ℙ ℝ (Fin 3 → ℝ))}
variable {hL₂ : L₂ ∈ 𝒜}
variable (P : BadLinePair (𝒜 := 𝒜) (L₁ := L₁) hL₂)

/-- The interior wires `3, ..., n - 3` (with cardinality `n - 5 ≥ 2`). -/
public abbrev D : Type := {k : Fin P.n // 3 ≤ k.val ∧ k.val ≤ P.n - 3}

private lemma hd0 (d : P.D) : d.val ≠ P.w0 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [P.w0_val] at hv; have := d.property.1; omega

private local instance instNonemptyD : Nonempty P.D :=
  ⟨⟨⟨3, by have := P.hn7; omega⟩, by dsimp; have := P.hn7; omega⟩⟩

private def yRaw (d : P.D) : Fin P.S.W.numEvents := P.t0 d.val (P.hd0 d)

private def sRaw (d : P.D) : ℝ := P.R.C.angle (P.S.eSort d.val)

/-- Number of distinct `y`-groups in `P.D`. -/
public noncomputable def yMax : ℕ := (Finset.univ.image P.yRaw).card

/-- Number of distinct `s`-groups in `P.D`. -/
public noncomputable def sMax : ℕ := (Finset.univ.image P.sRaw).card

/-- 1-based compressed `y`-rank on `P.D`. -/
public noncomputable def y : P.D → ℕ := rankOf P.yRaw

/-- 1-based compressed `s`-rank on `P.D`. -/
public noncomputable def s : P.D → ℕ := rankOf P.sRaw

/-- Unique singleton `y`-rank among interior wires `P.D`, or `0` if no singleton fiber exists.
Since `1 ≤ P.y d ≤ P.yMax` for every `d : P.D`, `0` lies strictly outside `[1, P.yMax]` and is
returned if and only if no singleton fiber exists (when `HalfPlaneSweep.hy1_uniq` holds
vacuously). -/
public noncomputable def y1 : ℕ :=
  if h : ∃ d : P.D, (Finset.univ.filter fun d' : P.D ↦ P.y d' = P.y d).card = 1 then
    P.y h.choose
  else 0

/-- Unique singleton `s`-rank among interior wires `P.D`, or `0` if no singleton fiber exists.
Since `1 ≤ P.s d ≤ P.sMax` for every `d : P.D`, `0` lies strictly outside `[1, P.sMax]` and is
returned if and only if no singleton fiber exists (when `HalfPlaneSweep.hs1_uniq` holds
vacuously). -/
public noncomputable def s1 : ℕ :=
  if h : ∃ d : P.D, (Finset.univ.filter fun d' : P.D ↦ P.s d' = P.s d).card = 1 then
    P.s h.choose
  else 0

/-- Bounds `1 ≤ P.y d ≤ P.yMax` for every interior wire `d : P.D`. -/
public lemma hy_bounds (d : P.D) : 1 ≤ P.y d ∧ P.y d ≤ P.yMax := rankOf_bounds P.yRaw d

/-- Bounds `1 ≤ P.s d ≤ P.sMax` for every interior wire `d : P.D`. -/
public lemma hs_bounds (d : P.D) : 1 ≤ P.s d ∧ P.s d ≤ P.sMax := rankOf_bounds P.sRaw d

/-- Strict order on compressed `y`-ranks reflects and preserves crossing-time order on wire `0`. -/
public lemma hy_lt_iff {d₁ d₂ : P.D} (h₁ : d₁.val ≠ P.w0) (h₂ : d₂.val ≠ P.w0) :
    P.y d₁ < P.y d₂ ↔ P.t0 d₁.val h₁ < P.t0 d₂.val h₂ :=
  rankOf_lt_iff P.yRaw

private lemma hy_eq_iff {d₁ d₂ : P.D} : P.y d₁ = P.y d₂ ↔ P.yRaw d₁ = P.yRaw d₂ :=
  rankOf_eq_iff P.yRaw

/-- Strict order on compressed `s`-ranks reflects and preserves crosscut-angle order along `L₂`. -/
public lemma hs_lt_iff {d₁ d₂ : P.D} :
    P.s d₁ < P.s d₂ ↔ P.R.C.angle (P.S.eSort d₁.val) < P.R.C.angle (P.S.eSort d₂.val) :=
  rankOf_lt_iff P.sRaw

private lemma hs_eq_iff {d₁ d₂ : P.D} : P.s d₁ = P.s d₂ ↔ P.sRaw d₁ = P.sRaw d₂ :=
  rankOf_eq_iff P.sRaw

private lemma hpair_inj (d₁ d₂ : P.D) (hy : P.y d₁ = P.y d₂) (hs : P.s d₁ = P.s d₂) :
    d₁ = d₂ := by
  have hy' : P.yRaw d₁ = P.yRaw d₂ := P.hy_eq_iff.mp hy
  have hs' : P.sRaw d₁ = P.sRaw d₂ := P.hs_eq_iff.mp hs
  have hsl : P.S.W.slope d₁.val = P.S.W.slope d₂.val := (P.S.slope_eq_iff d₁.val d₂.val).mpr hs'
  have hin₁ : P.S.W.inEvent (P.yRaw d₁) d₁.val := P.ht0_ink d₁.val (P.hd0 d₁)
  have hin₂ : P.S.W.inEvent (P.yRaw d₁) d₂.val := hy' ▸ P.ht0_ink d₂.val (P.hd0 d₂)
  exact Subtype.ext (P.S.W.parallel_disjoint (P.yRaw d₁) d₁.val d₂.val hsl hin₁ hin₂)

/-- Any interior wire in a singleton `y`-rank fiber has `y`-rank equal to `P.y1`. -/
public lemma hy1_uniq (d : P.D)
    (hc : (Finset.univ.filter fun d' : P.D ↦ P.y d' = P.y d).card = 1) :
    P.y d = P.y1 := by
  have hex : ∃ d₀ : P.D, (Finset.univ.filter fun d' : P.D ↦ P.y d' = P.y d₀).card = 1 :=
    ⟨d, hc⟩
  dsimp [y1]
  simp only [hex, ↓reduceDIte]
  have hraw : ∀ d₀ : P.D,
      (Finset.univ.filter fun d' : P.D ↦ P.t0 d'.val (P.hd0 d') = P.t0 d₀.val (P.hd0 d₀)) =
        (Finset.univ.filter fun d' : P.D ↦ P.y d' = P.y d₀) := by
    intro d₀; ext d'; simp [P.hy_eq_iff, yRaw]
  exact P.hy_eq_iff.mpr (P.hy_uniq_single d hex.choose (by rw [hraw]; exact hc)
    (by rw [hraw]; exact hex.choose_spec))

/-- Any interior wire in a singleton `s`-rank fiber has `s`-rank equal to `P.s1`. -/
public lemma hs1_uniq (d : P.D)
    (hc : (Finset.univ.filter fun d' : P.D ↦ P.s d' = P.s d).card = 1) :
    P.s d = P.s1 := by
  have hex : ∃ d₀ : P.D, (Finset.univ.filter fun d' : P.D ↦ P.s d' = P.s d₀).card = 1 :=
    ⟨d, hc⟩
  dsimp [s1]
  simp only [hex, ↓reduceDIte]
  have hraw : ∀ d₀ : P.D,
      (Finset.univ.filter fun d' : P.D ↦
        P.R.C.angle (P.S.eSort d'.val) = P.R.C.angle (P.S.eSort d₀.val)) =
        (Finset.univ.filter fun d' : P.D ↦ P.s d' = P.s d₀) := by
    intro d₀; ext d'; simp [P.hs_eq_iff, sRaw]
  exact P.hs_eq_iff.mpr (P.hs_uniq_single d hex.choose (by rw [hraw]; exact hc)
    (by rw [hraw]; exact hex.choose_spec))

private lemma hy_dup : ∃ d₁ d₂ : P.D, d₁ ≠ d₂ ∧ P.y d₁ = P.y d₂ := by
  by_contra h
  push Not at h
  have hcard1 : ∀ d : P.D, (Finset.univ.filter fun d' : P.D ↦ P.yRaw d' = P.yRaw d).card = 1 := by
    intro d
    have heq : (Finset.univ.filter fun d' : P.D ↦ P.yRaw d' = P.yRaw d) = {d} := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hr ↦ by_contra fun hne ↦ h d' d hne (P.hy_eq_iff.mpr hr), fun hr ↦ hr ▸ rfl⟩
    rw [heq, Finset.card_singleton]
  let d₁ : P.D := ⟨⟨3, by have := P.hn7; omega⟩, by dsimp; have := P.hn7; omega⟩
  let d₂ : P.D := ⟨⟨4, by have := P.hn7; omega⟩, by dsimp; have := P.hn7; omega⟩
  have hne : d₁ ≠ d₂ := fun heq ↦ by
    have hv := congrArg (fun x : P.D ↦ x.val.val) heq; dsimp [d₁, d₂] at hv; omega
  exact h d₁ d₂ hne (P.hy_eq_iff.mpr (P.hy_uniq_single d₁ d₂ (hcard1 d₁) (hcard1 d₂)))

private lemma hs_dup : ∃ d₁ d₂ : P.D, d₁ ≠ d₂ ∧ P.s d₁ = P.s d₂ := by
  by_contra h
  push Not at h
  have hcard1 : ∀ d : P.D, (Finset.univ.filter fun d' : P.D ↦ P.sRaw d' = P.sRaw d).card = 1 := by
    intro d
    have heq : (Finset.univ.filter fun d' : P.D ↦ P.sRaw d' = P.sRaw d) = {d} := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hr ↦ by_contra fun hne ↦ h d' d hne (P.hs_eq_iff.mpr hr), fun hr ↦ hr ▸ rfl⟩
    rw [heq, Finset.card_singleton]
  let d₁ : P.D := ⟨⟨3, by have := P.hn7; omega⟩, by dsimp; have := P.hn7; omega⟩
  let d₂ : P.D := ⟨⟨4, by have := P.hn7; omega⟩, by dsimp; have := P.hn7; omega⟩
  have hne : d₁ ≠ d₂ := fun heq ↦ by
    have hv := congrArg (fun x : P.D ↦ x.val.val) heq; dsimp [d₁, d₂] at hv; omega
  exact h d₁ d₂ hne (P.hs_eq_iff.mpr (P.hs_uniq_single d₁ d₂ (hcard1 d₁) (hcard1 d₂)))

/-- At least one interior wire attains the minimal `y`-rank `1`. -/
public lemma hy1_ne : ∃ d : P.D, P.y d = 1 :=
  exists_rankOf_eq_one P.yRaw

/-- At least one interior wire attains the maximal `y`-rank `P.yMax`. -/
public lemma hyG_ne : ∃ d : P.D, P.y d = P.yMax :=
  exists_rankOf_eq_card P.yRaw

/-- At least one interior wire attains the minimal `s`-rank `1`. -/
public lemma hs1_ne : ∃ d : P.D, P.s d = 1 :=
  exists_rankOf_eq_one P.sRaw

/-- At least one interior wire attains the maximal `s`-rank `P.sMax`. -/
public lemma hsG_ne : ∃ d : P.D, P.s d = P.sMax :=
  exists_rankOf_eq_card P.sRaw

/-- Wire `0` moves monotonically to higher slots as time increases. -/
public lemma slot_0_mono {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ P.S.W.numEvents) :
    (P.S.W.permAt k₁ P.w0).val ≤ (P.S.W.permAt k₂ P.w0).val := by
  rw [P.slot_0_eq_card_crossed (le_trans h12 hk₂), P.slot_0_eq_card_crossed hk₂]
  refine Finset.card_le_card fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨hw0, hlt⟩ := hw
  exact ⟨hw0, lt_of_lt_of_le hlt h12⟩

/-- Whenever wire `0` participates in event `t`, it sits at `leftIdx t` before `t` and moves to
`rightIdx t` after `t`. -/
public lemma slot_0_of_inEvent {t : Fin P.S.W.numEvents} (h0 : P.S.W.inEvent t P.w0) :
    (P.S.W.permAt t.val P.w0).val = P.S.W.leftIdx t ∧
    (P.S.W.permAt (t.val + 1) P.w0).val = P.S.W.rightIdx t := by
  have hle : P.S.W.leftIdx t ≤ (P.S.W.permAt t.val P.w0).val := h0.1
  have h1 : (P.S.W.permAt t.val P.w0).val = P.S.W.leftIdx t := by
    by_contra hne
    have hlt : P.S.W.leftIdx t < (P.S.W.permAt t.val P.w0).val := by omega
    let sL : Fin P.n := ⟨P.S.W.leftIdx t, lt_trans (P.S.W.lt_idx t) (P.S.W.rightIdx_lt t)⟩
    let w := (P.S.W.permAt t.val).symm sL
    have hw_slot : P.S.W.permAt t.val w = sL := (P.S.W.permAt t.val).apply_symm_apply sL
    have hw_lt : P.S.W.permAt t.val w < P.S.W.permAt t.val P.w0 := by
      rw [hw_slot]; exact Fin.lt_def.mpr hlt
    obtain ⟨hw0, htw_lt⟩ := (P.permAt_lt_0_iff (le_of_lt t.isLt) w).mp hw_lt
    have hw_in : P.S.W.inEvent t w := by
      rw [WiringDiagram.inEvent_iff, hw_slot]
      exact ⟨le_rfl, (P.S.W.lt_idx t).le⟩
    have heq := P.ht0_uniq w hw0 t h0 hw_in
    rw [heq] at htw_lt; exact lt_irrefl _ htw_lt
  refine ⟨h1, ?_⟩
  have hval := P.S.W.permAt_succ_val_of_inEvent h0
  rw [h1] at hval; omega

private def wireR : SweepStrand P.D → Fin P.n
  | .topA => P.wn2
  | .mid d => d.val
  | .botC => P.w2

@[simp] private lemma wireR_topA : P.wireR .topA = P.wn2 := by rfl

@[simp] private lemma wireR_mid (d : P.D) : P.wireR (.mid d) = d.val := by rfl

@[simp] private lemma wireR_botC : P.wireR .botC = P.w2 := by rfl

private lemma wireR_bounds (x : SweepStrand P.D) :
    2 ≤ (P.wireR x).val ∧ (P.wireR x).val ≤ P.n - 2 := by
  have hn7 := P.hn7
  cases x with
  | topA => simp only [wireR_topA, wn2_val]; omega
  | mid d => dsimp [wireR]; have := d.property; omega
  | botC => simp only [wireR_botC, w2_val]; omega

private lemma wireR_ne_w0 (x : SweepStrand P.D) : P.wireR x ≠ P.w0 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [P.w0_val] at hv
  have hb := P.wireR_bounds x; omega

private lemma wireR_injective : Function.Injective P.wireR := by
  intro x y h
  have hv := congrArg Fin.val h
  have hn7 := P.hn7
  cases x with
  | topA =>
    cases y with
    | topA => rfl
    | botC => simp only [wireR_topA, wireR_botC, w2_val, wn2_val] at hv; omega
    | mid d => simp only [wireR_topA, wireR_mid, wn2_val] at hv; have := d.property; omega
  | botC =>
    cases y with
    | topA => simp only [wireR_topA, wireR_botC, w2_val, wn2_val] at hv; omega
    | botC => rfl
    | mid d => simp only [wireR_botC, wireR_mid, w2_val] at hv; have := d.property; omega
  | mid d₁ =>
    cases y with
    | topA => simp only [wireR_topA, wireR_mid, wn2_val] at hv; have := d₁.property; omega
    | botC => simp only [wireR_botC, wireR_mid, w2_val] at hv; have := d₁.property; omega
    | mid d₂ => dsimp [wireR] at hv; exact congrArg SweepStrand.mid (Subtype.ext (Fin.ext hv))

private def t0R (x : SweepStrand P.D) : Fin P.S.W.numEvents :=
  P.t0 (P.wireR x) (P.wireR_ne_w0 x)

private def angR (x : SweepStrand P.D) : ℝ := P.R.C.angle (P.S.eSort (P.wireR x))

private lemma t0R_topA : P.t0R .topA = P.tMin := P.ht_min_eqn2.symm

private lemma t0R_botC : P.t0R .botC = P.tMax := P.ht_max_eq2.symm

private lemma t0R_lt_iff {x₁ x₂ : SweepStrand P.D} :
    P.t0R x₁ < P.t0R x₂ ↔ strandY P.yMax P.y x₁ < strandY P.yMax P.y x₂ := by
  cases x₁ <;> cases x₂
  · simp
  · rename_i d; simp only [strandY_topA, strandY_mid, t0R_topA]
    exact ⟨fun _ ↦ (P.hy_bounds d).1, fun _ ↦ (P.ht_min_lt_D d.val d.property).1⟩
  · simp only [strandY_topA, strandY_botC, t0R_topA, t0R_botC]
    obtain ⟨d⟩ := (inferInstance : Nonempty P.D)
    exact ⟨fun _ ↦ Nat.zero_lt_succ _,
      fun _ ↦ (P.ht_min_lt_D d.val d.property).1.trans (P.ht_min_lt_D d.val d.property).2⟩
  · rename_i d
    simp only [strandY_mid, strandY_topA, t0R_topA, Nat.not_lt_zero, iff_false, not_lt]
    exact (P.ht_min_lt_D d.val d.property).1.le
  · rename_i d₁ d₂; simp only [strandY_mid]
    exact (P.hy_lt_iff (P.wireR_ne_w0 (.mid d₁)) (P.wireR_ne_w0 (.mid d₂))).symm
  · rename_i d; simp only [strandY_mid, strandY_botC, t0R_botC]
    exact ⟨fun _ ↦ Nat.lt_succ_of_le (P.hy_bounds d).2, fun _ ↦ (P.ht_min_lt_D d.val d.property).2⟩
  · simp only [strandY_botC, strandY_topA, t0R_topA, t0R_botC, Nat.not_lt_zero, iff_false, not_lt]
    obtain ⟨d⟩ := (inferInstance : Nonempty P.D)
    exact ((P.ht_min_lt_D d.val d.property).1.trans (P.ht_min_lt_D d.val d.property).2).le
  · rename_i d; simp only [strandY_botC, strandY_mid, t0R_botC]
    constructor
    · intro h; exact False.elim (not_lt.mpr (P.ht_min_lt_D d.val d.property).2.le h)
    · intro h; have := (P.hy_bounds d).2; omega
  · simp

private lemma t0R_eq_iff {x₁ x₂ : SweepStrand P.D} :
    P.t0R x₁ = P.t0R x₂ ↔ strandY P.yMax P.y x₁ = strandY P.yMax P.y x₂ := by
  constructor
  · intro h
    rcases lt_trichotomy (strandY P.yMax P.y x₁) (strandY P.yMax P.y x₂) with hlt | heq | hgt
    · exact False.elim ((P.t0R_lt_iff.mpr hlt).ne h)
    · exact heq
    · exact False.elim ((P.t0R_lt_iff.mpr hgt).ne' h)
  · intro h
    rcases lt_trichotomy (P.t0R x₁) (P.t0R x₂) with hlt | heq | hgt
    · exact False.elim ((P.t0R_lt_iff.mp hlt).ne h)
    · exact heq
    · exact False.elim ((P.t0R_lt_iff.mp hgt).ne' h)

private lemma angR_lt_iff {x₁ x₂ : SweepStrand P.D} :
    P.angR x₁ < P.angR x₂ ↔ strandZ P.sMax P.s x₁ < strandZ P.sMax P.s x₂ := by
  have h2_n2 : P.R.C.angle (P.S.eSort P.w2) < P.R.C.angle (P.S.eSort P.wn2) :=
    P.h2_lt_D P.wn2 (by have := P.hn7; rw [P.wn2_val]; omega)
  cases x₁ <;> cases x₂
  · simp
  · rename_i d; simp only [strandZ_topA, strandZ_mid, angR, wireR]
    constructor
    · intro h; exact False.elim (not_lt.mpr (P.hD_lt_n2 d.val d.property.2).le h)
    · intro h; have := (P.hs_bounds d).2; omega
  · simp only [strandZ_topA, strandZ_botC, angR, wireR, Nat.not_lt_zero, iff_false, not_lt]
    exact h2_n2.le
  · rename_i d; simp only [strandZ_mid, strandZ_topA, angR, wireR]
    exact ⟨fun _ ↦ Nat.lt_succ_of_le (P.hs_bounds d).2, fun _ ↦ P.hD_lt_n2 d.val d.property.2⟩
  · rename_i d₁ d₂; simp only [strandZ_mid, angR, wireR]; exact P.hs_lt_iff.symm
  · rename_i d; simp only [strandZ_mid, strandZ_botC, angR, wireR, Nat.not_lt_zero, iff_false,
      not_lt]
    exact (P.h2_lt_D d.val d.property.1).le
  · simp only [strandZ_botC, strandZ_topA, angR, wireR]
    exact ⟨fun _ ↦ Nat.zero_lt_succ _, fun _ ↦ h2_n2⟩
  · rename_i d; simp only [strandZ_botC, strandZ_mid, angR, wireR]
    exact ⟨fun _ ↦ (P.hs_bounds d).1, fun _ ↦ P.h2_lt_D d.val d.property.1⟩
  · simp

private lemma angR_eq_iff {x₁ x₂ : SweepStrand P.D} :
    P.angR x₁ = P.angR x₂ ↔ strandZ P.sMax P.s x₁ = strandZ P.sMax P.s x₂ := by
  constructor
  · intro h
    rcases lt_trichotomy (strandZ P.sMax P.s x₁) (strandZ P.sMax P.s x₂) with hlt | heq | hgt
    · exact False.elim ((P.angR_lt_iff.mpr hlt).ne h)
    · exact heq
    · exact False.elim ((P.angR_lt_iff.mpr hgt).ne' h)
  · intro h
    rcases lt_trichotomy (P.angR x₁) (P.angR x₂) with hlt | heq | hgt
    · exact False.elim ((P.angR_lt_iff.mp hlt).ne h)
    · exact heq
    · exact False.elim ((P.angR_lt_iff.mp hgt).ne' h)

private abbrev isRightEvt (t : Fin P.S.W.numEvents) : Prop :=
  (P.S.W.permAt t.val P.w0).val < P.S.W.leftIdx t

private instance instDecidablePredIsRightEvt : DecidablePred P.isRightEvt :=
  fun _ ↦ Nat.decLt _ _

private lemma isRightEvt_bounds {t : Fin P.S.W.numEvents} (hr : P.isRightEvt t) :
    t < P.tMax ∧ 2 ≤ P.S.W.leftIdx t ∧ P.S.W.rightIdx t < P.n - 1 := by
  have hn7 := P.hn7
  have ht_lt : t < P.tMax := by
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
    · have h0 := P.ht0_in0 P.w2
        (by intro h; have hv := congrArg Fin.val h; rw [P.w2_val] at hv; change 2 = 0 at hv; omega)
      rw [← P.ht_max_eq2] at h0
      change P.S.W.inEvent P.tMax P.w0 at h0
      have h1 := ((P.S.W.inEvent_iff _ _).mp h0).1; dsimp [isRightEvt] at hr; omega
    · have h0 := P.slot_0_gt_tmax hgt (le_of_lt t.isLt)
      have hlt := P.S.W.lt_idx t; have hrt := P.S.W.rightIdx_lt t
      dsimp [isRightEvt] at hr; omega
  have h2_le : 2 ≤ P.S.W.leftIdx t := by
    rcases lt_trichotomy t P.tMin with hlt | rfl | hgt
    · have h1 := P.slot_w1_le_tmin (le_of_lt hlt)
      have hnot1 := P.not_inEvent_w1_lt_tmin hlt
      rw [WiringDiagram.inEvent_iff, h1] at hnot1
      have h0 := P.slot_0_le_tmin (le_of_lt hlt)
      have hlt_i := P.S.W.lt_idx t
      dsimp [isRightEvt] at hr; omega
    · have h0 := P.ht0_in0 P.w1
        (by intro h; have hv := congrArg Fin.val h; rw [P.w1_val] at hv; change 1 = 0 at hv; omega)
      rw [← P.ht_min_eq1] at h0
      change P.S.W.inEvent P.tMin P.w0 at h0
      have h1 := ((P.S.W.inEvent_iff _ _).mp h0).1; dsimp [isRightEvt] at hr; omega
    · have h0_in : P.S.W.inEvent P.tMin P.w0 := by
        rw [P.ht_min_eq1]; exact P.ht0_in0 P.w1 _
      have h0_after := (P.slot_0_of_inEvent h0_in).2
      rw [P.ht_min_slots.2] at h0_after
      have hmono := P.slot_0_mono (show P.tMin.val + 1 ≤ t.val from hgt) (le_of_lt t.isLt)
      dsimp [isRightEvt] at hr; omega
  have hrt_lt : P.S.W.rightIdx t < P.n - 1 := by
    have hn1 := P.slot_wn1_le_tmax (le_of_lt ht_lt)
    have hnotn1 := P.not_inEvent_wn1_lt_tmax ht_lt
    rw [WiringDiagram.inEvent_iff, hn1] at hnotn1
    have hlt_i := P.S.W.lt_idx t; have hrt := P.S.W.rightIdx_lt t; omega
  exact ⟨ht_lt, h2_le, hrt_lt⟩

private def permR0 : Fin (P.n - 3) ≃ SweepStrand P.D where
  toFun i :=
    if h0 : i.val = 0 then .botC
    else if hlast : i.val = P.n - 4 then .topA
    else .mid ⟨⟨i.val + 2, by have := P.hn7; have := i.isLt; omega⟩,
      by dsimp; have := P.hn7; have := i.isLt; omega⟩
  invFun x := ⟨(P.wireR x).val - 2, by have := P.wireR_bounds x; have := P.hn7; omega⟩
  left_inv i := by
    have hn7 := P.hn7; have hi := i.isLt
    dsimp only
    split_ifs with h0 hlast
    · exact Fin.ext (by simp only [wireR_botC, w2_val]; omega)
    · exact Fin.ext (by simp only [wireR_topA, wn2_val]; omega)
    · exact Fin.ext (by dsimp [wireR]; omega)
  right_inv x := by
    have hn7 := P.hn7
    cases x with
    | topA =>
      dsimp only
      simp only [wireR_topA, wn2_val]
      have h2 : P.n - 2 - 2 = P.n - 4 := by omega
      have h1 : P.n - 4 ≠ 0 := by omega
      simp only [h2, h1, ↓reduceDIte]
    | botC =>
      dsimp only
      simp [wireR_botC, w2_val]
    | mid d =>
      have hd := d.property
      dsimp [wireR]
      have h1 : ¬ d.val.val - 2 = 0 := by omega
      have h2 : ¬ d.val.val - 2 = P.n - 4 := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg SweepStrand.mid (Subtype.ext (Fin.ext (by dsimp; omega)))

private def loR (t : Fin P.S.W.numEvents) : ℕ :=
  if P.isRightEvt t then P.S.W.leftIdx t - 2 else 0

private def hiR (t : Fin P.S.W.numEvents) : ℕ :=
  if P.isRightEvt t then P.S.W.rightIdx t - 2 else 0

private lemma hiR_lt (t : Fin P.S.W.numEvents) : P.hiR t < P.n - 3 := by
  have hn7 := P.hn7
  dsimp [hiR]
  by_cases hr : P.isRightEvt t
  · simp only [hr, ite_true]; have := (P.isRightEvt_bounds hr).2.2; omega
  · simp only [hr, ite_false]; omega

private def permRFull : Fin (P.S.W.numEvents + 1) → (Fin (P.n - 3) ≃ SweepStrand P.D) :=
  evolveMasked P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt

private lemma permRFull_inv (k : Fin (P.S.W.numEvents + 1)) :
    (∀ u : SweepStrand P.D, k.val ≤ (P.t0R u).val →
      ((P.permRFull k).symm u).val + 2 = (P.S.W.permAt k.val (P.wireR u)).val) ∧
    (∀ x : SweepStrand P.D, (P.t0R x).val < k.val →
      ((P.permRFull k).symm x).val + 2 = (P.S.W.permAt (P.t0R x).val (P.wireR x)).val ∧
      ((P.permRFull k).symm x).val + 2 ≤ (P.S.W.permAt k.val P.w0).val) := by
  refine Fin.induction ?_ ?_ k
  · constructor
    · intro u _
      have h0 : P.permRFull 0 = P.permR0 :=
        evolveMasked_zero P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt
      rw [h0, Fin.val_zero, P.S.W.permAt_zero]
      dsimp [permR0]
      have hb := P.wireR_bounds u; omega
    · intro x hx; exact False.elim (Nat.not_lt_zero _ hx)
  · intro t ih
    obtain ⟨ihA, ihB⟩ := ih
    by_cases hr : P.isRightEvt t
    · have hbd := P.isRightEvt_bounds hr
      have hlt_i := P.S.W.lt_idx t
      have h0_not : ¬ P.S.W.inEvent t P.w0 := fun h0 ↦ by
        have h1 := h0.1; dsimp [isRightEvt] at hr; omega
      have h0_eq : P.S.W.permAt (t.val + 1) P.w0 = P.S.W.permAt t.val P.w0 :=
        permAt_succ_of_not_inEvent P.S.W h0_not
      constructor
      · intro u hu
        have hku : t.val ≤ (P.t0R u).val := by dsimp at hu; omega
        have hprev := ihA u hku
        simp only [Fin.val_castSucc] at hprev
        have hrew := evolveMasked_symm_succ_pos P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt hr u
        change (P.permRFull t.succ).symm u =
          reverseIntervalPerm (P.loR t) (P.hiR t) (P.hiR_lt t)
            ((P.permRFull t.castSucc).symm u) at hrew
        simp only [Fin.val_succ]
        rw [hrew, P.S.W.permAt_succ_of_lt t.isLt]
        simp only [Equiv.trans_apply]
        dsimp only [loR, hiR]
        simp only [hr, ite_true]
        by_cases hmem : P.S.W.leftIdx t ≤ (P.S.W.permAt t.val (P.wireR u)).val ∧
            (P.S.W.permAt t.val (P.wireR u)).val ≤ P.S.W.rightIdx t
        · have hmem' : P.S.W.leftIdx t - 2 ≤ ((P.permRFull t.castSucc).symm u).val ∧
              ((P.permRFull t.castSucc).symm u).val ≤ P.S.W.rightIdx t - 2 := by omega
          rw [reverseIntervalPerm_apply_of_mem _ hmem'.1 hmem'.2,
            reverseIntervalPerm_apply_of_mem (P.S.W.rightIdx_lt t) hmem.1 hmem.2]
          omega
        · have hmem' : ¬ (P.S.W.leftIdx t - 2 ≤ ((P.permRFull t.castSucc).symm u).val ∧
              ((P.permRFull t.castSucc).symm u).val ≤ P.S.W.rightIdx t - 2) := by omega
          rw [reverseIntervalPerm_apply_of_not_mem _ hmem',
            reverseIntervalPerm_apply_of_not_mem (P.S.W.rightIdx_lt t) hmem]
          exact hprev
      · intro x hx
        have hx_lt : (P.t0R x).val < t.val := by
          by_contra hge
          have heq : P.t0R x = t := Fin.ext (by dsimp at hx; omega)
          exact h0_not (by rw [← heq]; exact P.ht0_in0 (P.wireR x) (P.wireR_ne_w0 x))
        obtain ⟨hprev1, hprev2⟩ := ihB x hx_lt
        simp only [Fin.val_castSucc] at hprev1 hprev2
        have hrew := evolveMasked_symm_succ_pos P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt hr x
        change (P.permRFull t.succ).symm x =
          reverseIntervalPerm (P.loR t) (P.hiR t) (P.hiR_lt t)
            ((P.permRFull t.castSucc).symm x) at hrew
        simp only [Fin.val_succ]
        rw [hrew]
        have hnot_mem : ¬ (P.loR t ≤ ((P.permRFull t.castSucc).symm x).val ∧
            ((P.permRFull t.castSucc).symm x).val ≤ P.hiR t) := by
          dsimp [loR, hiR]
          simp only [hr, ite_true]
          dsimp [isRightEvt] at hr; omega
        rw [reverseIntervalPerm_apply_of_not_mem (P.hiR_lt t) hnot_mem, h0_eq]
        exact ⟨hprev1, hprev2⟩
    · have hperm_eq : ∀ z, (P.permRFull t.succ).symm z = (P.permRFull t.castSucc).symm z :=
        fun z ↦ evolveMasked_symm_succ_neg P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt hr z
      constructor
      · intro u hu
        have hku : t.val ≤ (P.t0R u).val := by dsimp at hu; omega
        simp only [Fin.val_succ]
        rw [hperm_eq u]
        have hu_not : ¬ P.S.W.inEvent t (P.wireR u) := by
          intro hu_in
          by_cases h0_in : P.S.W.inEvent t P.w0
          · have heq := P.ht0_uniq (P.wireR u) (P.wireR_ne_w0 u) t h0_in hu_in
            have hv := congrArg Fin.val heq; dsimp [t0R] at hu; omega
          · have hlt0 : P.S.W.permAt t.val P.w0 < P.S.W.permAt t.val (P.wireR u) :=
              permAt_lt_before_of_crossing P.S.W (P.w0_lt _ (P.wireR_ne_w0 u))
                (P.slope_0_ne _ (P.wireR_ne_w0 u))
                (P.ht0_in0 _ (P.wireR_ne_w0 u)) (P.ht0_ink _ (P.wireR_ne_w0 u)) hku
            have h1 : (P.S.W.permAt t.val P.w0).val < (P.S.W.permAt t.val (P.wireR u)).val := hlt0
            rw [WiringDiagram.inEvent_iff] at h0_in hu_in
            dsimp [isRightEvt] at hr; omega
        rw [permAt_succ_of_not_inEvent P.S.W hu_not]
        exact ihA u hku
      · intro x hx
        simp only [Fin.val_succ]
        rw [hperm_eq x]
        by_cases hx_lt : (P.t0R x).val < t.val
        · obtain ⟨h1, h2⟩ := ihB x hx_lt
          simp only [Fin.val_castSucc] at h1 h2
          exact ⟨h1, le_trans h2 (P.slot_0_mono (Nat.le_succ t.val) t.isLt)⟩
        · have heq : P.t0R x = t := Fin.ext (by dsimp at hx; omega)
          have h0_in : P.S.W.inEvent t P.w0 := by
            rw [← heq]; exact P.ht0_in0 (P.wireR x) (P.wireR_ne_w0 x)
          have hx_in : P.S.W.inEvent t (P.wireR x) := by
            rw [← heq]; exact P.ht0_ink (P.wireR x) (P.wireR_ne_w0 x)
          have hprev := ihA x (by simp [heq])
          simp only [Fin.val_castSucc] at hprev
          have h0_after := (P.slot_0_of_inEvent h0_in).2
          have hx_le : (P.S.W.permAt t.val (P.wireR x)).val ≤ P.S.W.rightIdx t := hx_in.2
          refine ⟨by rw [heq]; exact hprev, ?_⟩
          rw [h0_after, hprev]; exact hx_le

/-- Exact right-half-plane sweep `HR` on `SweepStrand P.D` (time-reversed from `L₁` to `L₂`),
constructed by compressing `P.S.W` to right-half-plane events via `compressRevPerm` and
`evolvePerm_compress_rev`. -/
public noncomputable def buildRightSweep (harr : IsLineArrangement 𝒜) :
    HalfPlaneSweep P.D P.yMax P.sMax P.y P.s P.y1 P.s1 := by
  let S := activeSteps P.isRightEvt
  let emb := activeStepOrderIso P.isRightEvt
  let loC : Fin S.card → ℕ := fun j ↦ P.loR (emb j.rev).val
  let hiC : Fin S.card → ℕ := fun j ↦ P.hiR (emb j.rev).val
  have hiC_lt : ∀ j : Fin S.card, hiC j < P.n - 3 := fun j ↦ P.hiR_lt (emb j.rev).val
  let permC := compressRevPerm P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt
  have hpermC_eq :
      permC = evolvePerm (P.permRFull (Fin.last P.S.W.numEvents)) loC hiC hiC_lt :=
    compressRevPerm_eq_evolvePerm P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt
  have hcomp := evolvePerm_compress_rev P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt
  have hmemR : ∀ j : Fin S.card, P.isRightEvt (emb j).val :=
    activeStepOrderIso_mem P.isRightEvt
  have hlast_slot : ∀ x : SweepStrand P.D,
      ((P.permRFull (Fin.last P.S.W.numEvents)).symm x).val + 2 =
        (P.S.W.permAt (P.t0R x).val (P.wireR x)).val :=
    fun x ↦ ((P.permRFull_inv (Fin.last P.S.W.numEvents)).2 x (P.t0R x).isLt).1
  -- Strict monotonicity of `(permRFull last).symm` in lex `(strandY, strandZ)`.
  have hstart_mono : ∀ {x₁ x₂ : SweepStrand P.D},
      (strandY P.yMax P.y x₁ < strandY P.yMax P.y x₂ ∨
        (strandY P.yMax P.y x₁ = strandY P.yMax P.y x₂ ∧
          strandZ P.sMax P.s x₁ < strandZ P.sMax P.s x₂)) →
      (P.permRFull (Fin.last P.S.W.numEvents)).symm x₁ <
        (P.permRFull (Fin.last P.S.W.numEvents)).symm x₂ := by
    intro x₁ x₂ h
    apply Fin.lt_def.mpr
    have h1 := hlast_slot x₁
    have h2 := hlast_slot x₂
    rcases h with hylt | ⟨hyeq, hzlt⟩
    · have htlt : P.t0R x₁ < P.t0R x₂ := P.t0R_lt_iff.mpr hylt
      have h0_in1 : P.S.W.inEvent (P.t0R x₁) P.w0 := P.ht0_in0 _ (P.wireR_ne_w0 x₁)
      have hx1_in : P.S.W.inEvent (P.t0R x₁) (P.wireR x₁) := P.ht0_ink _ (P.wireR_ne_w0 x₁)
      have hle1 : (P.S.W.permAt (P.t0R x₁).val (P.wireR x₁)).val ≤
          (P.S.W.permAt ((P.t0R x₁).val + 1) P.w0).val := by
        rw [(P.slot_0_of_inEvent h0_in1).2]; exact hx1_in.2
      have hle2 : (P.S.W.permAt ((P.t0R x₁).val + 1) P.w0).val ≤
          (P.S.W.permAt (P.t0R x₂).val P.w0).val :=
        P.slot_0_mono htlt (le_of_lt (P.t0R x₂).isLt)
      have hlt3 : P.S.W.permAt (P.t0R x₂).val P.w0 <
          P.S.W.permAt (P.t0R x₂).val (P.wireR x₂) :=
        permAt_lt_before_of_crossing P.S.W (P.w0_lt _ (P.wireR_ne_w0 x₂))
          (P.slope_0_ne _ (P.wireR_ne_w0 x₂))
          (P.ht0_in0 _ (P.wireR_ne_w0 x₂)) (P.ht0_ink _ (P.wireR_ne_w0 x₂)) le_rfl
      have hlt3' : (P.S.W.permAt (P.t0R x₂).val P.w0).val <
          (P.S.W.permAt (P.t0R x₂).val (P.wireR x₂)).val := hlt3
      omega
    · have hteq : P.t0R x₁ = P.t0R x₂ := P.t0R_eq_iff.mpr hyeq
      have hang : P.angR x₁ < P.angR x₂ := P.angR_lt_iff.mpr hzlt
      have hne : x₁ ≠ x₂ := fun h ↦ hang.ne (by rw [h])
      have hin1 : P.S.W.inEvent (P.t0R x₁) (P.wireR x₁) := P.ht0_ink _ (P.wireR_ne_w0 x₁)
      have hin2 : P.S.W.inEvent (P.t0R x₁) (P.wireR x₂) := by
        rw [hteq]; exact P.ht0_ink _ (P.wireR_ne_w0 x₂)
      have hlt_slot : P.S.W.permAt (P.t0R x₁).val (P.wireR x₁) <
          P.S.W.permAt (P.t0R x₁).val (P.wireR x₂) := by
        by_contra hge
        have hgt : P.S.W.permAt (P.t0R x₁).val (P.wireR x₂) <
            P.S.W.permAt (P.t0R x₁).val (P.wireR x₁) :=
          lt_of_le_of_ne (le_of_not_gt hge)
            (fun heq ↦ hne (P.wireR_injective ((P.S.W.permAt _).injective heq.symm)))
        exact lt_asymm hang (angle_lt_of_inEvent_lt P.S hin2 hin1 hgt)
      rw [hteq] at hlt_slot h1
      have hlt' : (P.S.W.permAt (P.t0R x₂).val (P.wireR x₁)).val <
          (P.S.W.permAt (P.t0R x₂).val (P.wireR x₂)).val := hlt_slot
      omega
  -- Strict monotonicity of `permR0.symm` in lex `(strandZ, strandY)`.
  have hend_mono : ∀ {x₁ x₂ : SweepStrand P.D},
      (strandZ P.sMax P.s x₁ < strandZ P.sMax P.s x₂ ∨
        (strandZ P.sMax P.s x₁ = strandZ P.sMax P.s x₂ ∧
          strandY P.yMax P.y x₁ < strandY P.yMax P.y x₂)) →
      P.permR0.symm x₁ < P.permR0.symm x₂ := by
    intro x₁ x₂ h
    apply Fin.lt_def.mpr
    have hb1 := P.wireR_bounds x₁; have hb2 := P.wireR_bounds x₂
    have hw_lt : P.wireR x₁ < P.wireR x₂ := by
      rcases h with hzlt | ⟨hzeq, hylt⟩
      · have hang := P.angR_lt_iff.mpr hzlt
        exact lt_of_not_ge fun hge ↦ not_le_of_gt hang (P.S.angle_mono hge)
      · have hangeq := P.angR_eq_iff.mpr hzeq
        have htlt := P.t0R_lt_iff.mpr hylt
        have hne : x₁ ≠ x₂ := fun heq ↦ htlt.ne (by rw [heq])
        by_contra hge
        have hgt : P.wireR x₂ < P.wireR x₁ :=
          lt_of_le_of_ne (le_of_not_gt hge) (P.wireR_injective.ne hne.symm)
        have hrev := crossing_lt_of_parallel P.S.W (P.w0_lt _ (P.wireR_ne_w0 x₂)) hgt
          (P.slope_0_ne _ (P.wireR_ne_w0 x₂)) ((P.S.slope_eq_iff _ _).mpr hangeq.symm)
          ⟨P.ht0_in0 _ (P.wireR_ne_w0 x₂), P.ht0_ink _ (P.wireR_ne_w0 x₂)⟩
          ⟨P.ht0_in0 _ (P.wireR_ne_w0 x₁), P.ht0_ink _ (P.wireR_ne_w0 x₁)⟩
        exact lt_asymm htlt hrev
    have hw' : (P.wireR x₁).val < (P.wireR x₂).val := hw_lt
    dsimp [permR0]; omega
  -- Helper: any slot inside `[loR t, hiR t]` at `permRFull t.castSucc` corresponds to a strand
  -- participating in `t` (with `t < t0R x`).
  have hslot_in_right : ∀ (t : Fin P.S.W.numEvents) (hr : P.isRightEvt t) (i : Fin (P.n - 3)),
      P.loR t ≤ i.val → i.val ≤ P.hiR t →
      let x := P.permRFull t.castSucc i
      t < P.t0R x ∧ (P.S.W.permAt t.val (P.wireR x)).val = i.val + 2 ∧
        P.S.W.inEvent t (P.wireR x) := by
    intro t hr i hlo hhi
    dsimp only
    let x := P.permRFull t.castSucc i
    have hbd := P.isRightEvt_bounds hr
    have hlo' : P.loR t = P.S.W.leftIdx t - 2 := by dsimp [loR]; simp only [hr, ite_true]
    have hhi' : P.hiR t = P.S.W.rightIdx t - 2 := by dsimp [hiR]; simp only [hr, ite_true]
    rw [hlo'] at hlo; rw [hhi'] at hhi
    have hix : ((P.permRFull t.castSucc).symm x).val = i.val := by simp [x]
    have hlt_t0 : t < P.t0R x := by
      by_contra hge
      have hle : (P.t0R x).val ≤ t.val := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with heq | hlt
      · have h0_in : P.S.W.inEvent t P.w0 := by
          rw [← (Fin.ext heq : P.t0R x = t)]; exact P.ht0_in0 _ _
        have h1 := ((P.S.W.inEvent_iff _ _).mp h0_in).1; dsimp [isRightEvt] at hr; omega
      · have hB := ((P.permRFull_inv t.castSucc).2 x hlt).2
        simp only [Fin.val_castSucc] at hB
        dsimp [isRightEvt] at hr; omega
    have hslot := (P.permRFull_inv t.castSucc).1 x hlt_t0.le
    simp only [Fin.val_castSucc] at hslot
    rw [hix] at hslot
    have hin : P.S.W.inEvent t (P.wireR x) := by
      have hlt_i := P.S.W.lt_idx t
      rw [WiringDiagram.inEvent_iff]; omega
    exact ⟨hlt_t0, hslot.symm, hin⟩
  refine
    { hy_bounds := P.hy_bounds
      hs_bounds := P.hs_bounds
      hpair_inj := P.hpair_inj
      hy1_uniq := P.hy1_uniq
      hs1_uniq := P.hs1_uniq
      hy_dup := P.hy_dup
      hs_dup := P.hs_dup
      K := P.n - 3
      T := S.card
      lo := loC
      hi := hiC
      lt_idx := fun j ↦ by
        have hr := hmemR j.rev
        have hbd := P.isRightEvt_bounds hr
        have hlt := P.S.W.lt_idx (emb j.rev).val
        dsimp [loC, hiC, loR, hiR]; simp only [hr, ite_true]; omega
      hi_lt := hiC_lt
      perm := permC
      perm_step := fun j i ↦ compressRevPerm_succ P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt j i
      start_sorted := fun {i j} hij ↦ by
        dsimp only [permC]
        rw [compressRevPerm_zero]
        let x₁ := P.permRFull (Fin.last P.S.W.numEvents) i
        let x₂ := P.permRFull (Fin.last P.S.W.numEvents) j
        change strandY P.yMax P.y x₁ < strandY P.yMax P.y x₂ ∨
            (strandY P.yMax P.y x₁ = strandY P.yMax P.y x₂ ∧
              strandZ P.sMax P.s x₁ < strandZ P.sMax P.s x₂)
        by_contra hnot
        push Not at hnot
        have hne : x₁ ≠ x₂ := fun h ↦ hij.ne ((P.permRFull _).injective h)
        have hrev : strandY P.yMax P.y x₂ < strandY P.yMax P.y x₁ ∨
            (strandY P.yMax P.y x₂ = strandY P.yMax P.y x₁ ∧
              strandZ P.sMax P.s x₂ < strandZ P.sMax P.s x₁) := by
          rcases lt_or_eq_of_le hnot.1 with hlt | heq
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, lt_of_le_of_ne (hnot.2 heq.symm) fun hzeq ↦ hne ?_⟩
            have hteq := P.t0R_eq_iff.mpr heq.symm
            have hangeq := P.angR_eq_iff.mpr hzeq.symm
            have hsl := (P.S.slope_eq_iff _ _).mpr hangeq
            exact P.wireR_injective (P.S.W.parallel_disjoint (P.t0R x₁) _ _ hsl
              (P.ht0_ink _ (P.wireR_ne_w0 x₁))
              (by rw [hteq]; exact P.ht0_ink _ (P.wireR_ne_w0 x₂)))
        have hji := hstart_mono hrev
        simp only [x₁, x₂, Equiv.symm_apply_apply] at hji
        exact lt_asymm hij hji
      end_sorted := fun {i j} hij ↦ by
        have hlast : permC (Fin.last S.card) = P.permR0 := hcomp.2
        change strandZ P.sMax P.s (permC (Fin.last S.card) i) < _ ∨ _
        rw [hlast]
        let x₁ := P.permR0 i; let x₂ := P.permR0 j
        by_contra hnot
        push Not at hnot
        have hne : x₁ ≠ x₂ := fun h ↦ hij.ne (P.permR0.injective h)
        have hrev : strandZ P.sMax P.s x₂ < strandZ P.sMax P.s x₁ ∨
            (strandZ P.sMax P.s x₂ = strandZ P.sMax P.s x₁ ∧
              strandY P.yMax P.y x₂ < strandY P.yMax P.y x₁) := by
          rcases lt_or_eq_of_le hnot.1 with hlt | heq
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, lt_of_le_of_ne (hnot.2 heq.symm) fun hyeq ↦ hne ?_⟩
            have hteq := P.t0R_eq_iff.mpr hyeq.symm
            have hangeq := P.angR_eq_iff.mpr heq.symm
            have hsl := (P.S.slope_eq_iff _ _).mpr hangeq
            exact P.wireR_injective (P.S.W.parallel_disjoint (P.t0R x₁) _ _ hsl
              (P.ht0_ink _ (P.wireR_ne_w0 x₁))
              (by rw [hteq]; exact P.ht0_ink _ (P.wireR_ne_w0 x₂)))
        have hji := hend_mono hrev
        simp only [x₁, x₂, Equiv.symm_apply_apply] at hji
        exact lt_asymm hij hji
      event_decreasing := fun j {i₁ i₂} hlo hlt hhi ↦ by
        let t := (emb j.rev).val
        have hr : P.isRightEvt t := hmemR j.rev
        have hstep_eq : permC j.castSucc = P.permRFull t.succ := (hcomp.1 j).1
        change P.loR t ≤ i₁.val at hlo
        change i₂.val ≤ P.hiR t at hhi
        rw [hstep_eq]
        dsimp only [permRFull]
        rw [evolveMasked_succ]
        simp only [hr, ite_true, Equiv.trans_apply]
        let r1 := reverseIntervalPerm (P.loR t) (P.hiR t) (P.hiR_lt t) i₁
        let r2 := reverseIntervalPerm (P.loR t) (P.hiR t) (P.hiR_lt t) i₂
        have hr1_val : r1.val = P.loR t + P.hiR t - i₁.val :=
          reverseIntervalPerm_apply_of_mem (P.hiR_lt t) hlo (le_trans hlt.le hhi)
        have hr2_val : r2.val = P.loR t + P.hiR t - i₂.val :=
          reverseIntervalPerm_apply_of_mem (P.hiR_lt t) (le_trans hlo hlt.le) hhi
        have hr1_in : P.loR t ≤ r1.val ∧ r1.val ≤ P.hiR t := by
          have : i₁.val < i₂.val := hlt; omega
        have hr2_in : P.loR t ≤ r2.val ∧ r2.val ≤ P.hiR t := by
          have : i₁.val < i₂.val := hlt; omega
        obtain ⟨-, hs1, hin1⟩ := hslot_in_right t hr r1 hr1_in.1 hr1_in.2
        obtain ⟨-, hs2, hin2⟩ := hslot_in_right t hr r2 hr2_in.1 hr2_in.2
        have hslot_lt : P.S.W.permAt t.val (P.wireR (P.permRFull t.castSucc r2)) <
            P.S.W.permAt t.val (P.wireR (P.permRFull t.castSucc r1)) := by
          apply Fin.lt_def.mpr
          have : i₁.val < i₂.val := hlt; omega
        exact P.angR_lt_iff.mp (angle_lt_of_inEvent_lt P.S hin2 hin1 hslot_lt)
      no_fresh_start_pair := fun j hsize ⟨hfresh_a, hfresh_b⟩ ↦ by
        let t := (emb j.rev).val
        have hr : P.isRightEvt t := hmemR j.rev
        have hbd := P.isRightEvt_bounds hr
        have hlo_eq : P.loR t = P.S.W.leftIdx t - 2 := by dsimp [loR]; simp only [hr, ite_true]
        have hhi_eq : P.hiR t = P.S.W.rightIdx t - 2 := by dsimp [hiR]; simp only [hr, ite_true]
        have hlr : P.loR t + 1 = P.hiR t := by change P.hiR t = P.loR t + 1 at hsize; omega
        have hszW : P.S.W.rightIdx t = P.S.W.leftIdx t + 1 := by omega
        let ilo : Fin (P.n - 3) := ⟨loC j, lt_trans (by omega : loC j < hiC j) (hiC_lt j)⟩
        let ihi : Fin (P.n - 3) := ⟨hiC j, hiC_lt j⟩
        have hilo_v : ilo.val = P.loR t := rfl
        have hihi_v : ihi.val = P.hiR t := rfl
        let a := permC j.castSucc ilo
        let b := permC j.castSucc ihi
        have hstep_j : permC j.castSucc = P.permRFull t.succ := (hcomp.1 j).1
        have ha_eq : a = P.permRFull t.castSucc ihi := by
          dsimp only [a]; rw [hstep_j]; dsimp only [permRFull]
          rw [evolveMasked_succ]; simp only [hr, ite_true, Equiv.trans_apply]
          congr 1; apply Fin.ext
          rw [reverseIntervalPerm_apply_of_mem (P.hiR_lt t) (by omega) (by omega)]; omega
        have hb_eq : b = P.permRFull t.castSucc ilo := by
          dsimp only [b]; rw [hstep_j]; dsimp only [permRFull]
          rw [evolveMasked_succ]; simp only [hr, ite_true, Equiv.trans_apply]
          congr 1; apply Fin.ext
          rw [reverseIntervalPerm_apply_of_mem (P.hiR_lt t) (by omega) (by omega)]; omega
        obtain ⟨hta, -, hin_a⟩ := hslot_in_right t hr ihi (by omega) (by omega)
        obtain ⟨htb, -, hin_b⟩ := hslot_in_right t hr ilo (by omega) (by omega)
        rw [← ha_eq] at hta hin_a
        rw [← hb_eq] at htb hin_b
        have hab_ne : a ≠ b := fun h ↦ by
          have heq := (permC j.castSucc).injective h
          have hv := congrArg Fin.val heq; omega
        have hwa_wb : P.wireR a ≠ P.wireR b := P.wireR_injective.ne hab_ne
        -- Neither `a` nor `b` moves before `j`, so their slots at `0` are `loC j, hiC j`.
        have ha_zero : (permC 0).symm a = ilo := by
          have hconst := evolvePerm_symm_const (P.permRFull (Fin.last P.S.W.numEvents))
            loC hiC hiC_lt a (Fin.zero_le j.castSucc) (fun j' _ hlt ↦ by
              simpa only [← hpermC_eq] using hfresh_a j' hlt)
          rw [← hpermC_eq] at hconst
          exact hconst.symm.trans (Equiv.symm_apply_apply (permC j.castSucc) ilo)
        have hb_zero : (permC 0).symm b = ihi := by
          have hconst := evolvePerm_symm_const (P.permRFull (Fin.last P.S.W.numEvents))
            loC hiC hiC_lt b (Fin.zero_le j.castSucc) (fun j' _ hlt ↦ by
              simpa only [← hpermC_eq] using hfresh_b j' hlt)
          rw [← hpermC_eq] at hconst
          exact hconst.symm.trans (Equiv.symm_apply_apply (permC j.castSucc) ihi)
        -- `t0R a ≠ t0R b` because `wireR a` and `wireR b` already crossed at `t < t0R a, t0R b`.
        have hta_tb_ne : P.t0R a ≠ P.t0R b := by
          intro hEq
          have hsl : P.S.W.slope (P.wireR a) ≠ P.S.W.slope (P.wireR b) :=
            fun h ↦ hwa_wb (P.S.W.parallel_disjoint t _ _ h hin_a hin_b)
          obtain ⟨t₀, -, huniq⟩ := P.S.W.existsUnique_crossing (P.wireR a) (P.wireR b) hsl
          have h1 := huniq t ⟨hin_a, hin_b⟩
          have h2 := huniq (P.t0R a) ⟨P.ht0_ink _ (P.wireR_ne_w0 a),
            by rw [hEq]; exact P.ht0_ink _ (P.wireR_ne_w0 b)⟩
          exact hta.ne (h1.trans h2.symm)
        -- Since `(permRFull last).symm a < (permRFull last).symm b`, we get `t0R a < t0R b`.
        have hpermC0 : permC 0 = P.permRFull (Fin.last P.S.W.numEvents) :=
          compressRevPerm_zero P.permR0 P.isRightEvt P.loR P.hiR P.hiR_lt
        have hta_lt_tb : P.t0R a < P.t0R b := by
          by_contra hge
          have hlt : P.t0R b < P.t0R a := lt_of_le_of_ne (le_of_not_gt hge) hta_tb_ne.symm
          have hba := hstart_mono (Or.inl (P.t0R_lt_iff.mp hlt))
          rw [← hpermC0, ha_zero, hb_zero] at hba
          have hv : ihi.val < ilo.val := hba
          omega
        -- Helper: no event `t'` with `t < t' < t0R x` touches `wireR x` (for `x ∈ {a, b}`).
        have hno_after : ∀ (x : SweepStrand P.D),
            (∀ j' : Fin S.card, j' < j → ¬ (loC j' ≤ ((permC j'.castSucc).symm x).val ∧
              ((permC j'.castSucc).symm x).val ≤ hiC j')) →
            ∀ t' : Fin P.S.W.numEvents, t < t' → t' < P.t0R x →
              ¬ P.S.W.inEvent t' (P.wireR x) := by
          intro x hfr t' htt' ht'x hin'
          have hr' : P.isRightEvt t' := by
            have hlt0 : P.S.W.permAt t'.val P.w0 < P.S.W.permAt t'.val (P.wireR x) :=
              permAt_lt_before_of_crossing P.S.W (P.w0_lt _ (P.wireR_ne_w0 x))
                (P.slope_0_ne _ (P.wireR_ne_w0 x))
                (P.ht0_in0 _ (P.wireR_ne_w0 x)) (P.ht0_ink _ (P.wireR_ne_w0 x)) ht'x.le
            have h0_not' : ¬ P.S.W.inEvent t' P.w0 := fun h0' ↦
              ht'x.ne (P.ht0_uniq _ (P.wireR_ne_w0 x) t' h0' hin')
            rw [WiringDiagram.inEvent_iff] at h0_not' hin'
            have hlt0' : (P.S.W.permAt t'.val P.w0).val < (P.S.W.permAt t'.val (P.wireR x)).val :=
              hlt0
            dsimp [isRightEvt]; omega
          have ht'S : t' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t', hr'⟩
          let j' : Fin S.card := (emb.symm ⟨t', ht'S⟩).rev
          have hemb_j' : (emb j'.rev).val = t' := by
            simp only [j', Fin.rev_rev]
            exact congrArg Subtype.val (emb.apply_symm_apply ⟨t', ht'S⟩)
          have hj'_lt : j' < j := by
            have hlt_rev : j.rev < j'.rev := by
              by_contra hge
              have hle : (emb j'.rev).val ≤ (emb j.rev).val := emb.monotone (le_of_not_gt hge)
              rw [hemb_j'] at hle; exact not_lt.mpr hle htt'
            have hv : j.rev.val < j'.rev.val := hlt_rev
            simp only [Fin.val_rev] at hv
            exact Fin.lt_def.mpr (by omega)
          have hslot_x := (P.permRFull_inv t'.succ).1 x ht'x
          simp only [Fin.val_succ] at hslot_x
          have hperm_j' : permC j'.castSucc = P.permRFull t'.succ := by
            have h1 : permC j'.castSucc = P.permRFull (emb j'.rev).val.succ := (hcomp.1 j').1
            rw [h1, hemb_j']
          have hmem_j' : loC j' ≤ ((permC j'.castSucc).symm x).val ∧
              ((permC j'.castSucc).symm x).val ≤ hiC j' := by
            rw [hperm_j']
            have hbd' := P.isRightEvt_bounds hr'
            have hlo' : loC j' = P.S.W.leftIdx t' - 2 := by
              change P.loR (emb j'.rev).val = _; rw [hemb_j']
              dsimp [loR]; simp only [hr', ite_true]
            have hhi' : hiC j' = P.S.W.rightIdx t' - 2 := by
              change P.hiR (emb j'.rev).val = _; rw [hemb_j']
              dsimp [hiR]; simp only [hr', ite_true]
            have hx_succ : P.S.W.leftIdx t' ≤ (P.S.W.permAt (t'.val + 1) (P.wireR x)).val ∧
                (P.S.W.permAt (t'.val + 1) (P.wireR x)).val ≤ P.S.W.rightIdx t' := by
              have hv := P.S.W.permAt_succ_val_of_inEvent hin'
              have h1 := ((P.S.W.inEvent_iff _ _).mp hin').1
              have h2 := ((P.S.W.inEvent_iff _ _).mp hin').2; omega
            omega
          exact hfr j' hj'_lt hmem_j'
        -- No event `t'` with `t0R a < t' < t0R b` involves `w0`.
        have hno_w0 : ∀ t' : Fin P.S.W.numEvents, P.t0R a < t' → t' < P.t0R b →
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
          have hmin_lt : P.tMin < t' := lt_of_le_of_lt (P.tmin_le_t0 _ (P.wireR_ne_w0 a)) h1
          have hlt_max : t' < P.tMax := lt_of_lt_of_le h2 (P.t0_le_tmax _ (P.wireR_ne_w0 b))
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
          have hd_eq : P.t0R (.mid d) = t' := ht'_eq.symm
          have hta_lt_d : P.t0R a < P.t0R (.mid d) := by rw [hd_eq]; exact h1
          have hd_lt_tb : P.t0R (.mid d) < P.t0R b := by rw [hd_eq]; exact h2
          have hlt1 := hstart_mono (Or.inl (P.t0R_lt_iff.mp hta_lt_d))
          have hlt2 := hstart_mono (Or.inl (P.t0R_lt_iff.mp hd_lt_tb))
          rw [← hpermC0, ha_zero] at hlt1
          rw [← hpermC0, hb_zero] at hlt2
          have hv1 : ilo.val < ((permC 0).symm (.mid d)).val := hlt1
          have hv2 : ((permC 0).symm (.mid d)).val < ihi.val := hlt2
          omega
        obtain ⟨F, hApex⟩ := exists_apexTriangle_interior P.R P.S
          hwa_wb (P.wireR_ne_w0 a) (P.wireR_ne_w0 b)
          hin_a hin_b (P.ht0_ink _ (P.wireR_ne_w0 a)) (P.ht0_in0 _ (P.wireR_ne_w0 a))
          (P.ht0_ink _ (P.wireR_ne_w0 b)) (P.ht0_in0 _ (P.wireR_ne_w0 b))
          hszW hta.ne' htb.ne' hta_tb_ne
          (fun t' h1 h2 ↦ by
            change min t (P.t0R a) < t' at h1; change t' < max t (P.t0R a) at h2
            rw [min_eq_left hta.le] at h1; rw [max_eq_right hta.le] at h2
            exact hno_after a hfresh_a t' h1 h2)
          (fun t' h1 h2 ↦ by
            change min t (P.t0R b) < t' at h1; change t' < max t (P.t0R b) at h2
            rw [min_eq_left htb.le] at h1; rw [max_eq_right htb.le] at h2
            exact hno_after b hfresh_b t' h1 h2)
          (fun t' h1 h2 ↦ by
            change min (P.t0R a) (P.t0R b) < t' at h1; change t' < max (P.t0R a) (P.t0R b) at h2
            rw [min_eq_left hta_lt_tb.le] at h1; rw [max_eq_right hta_lt_tb.le] at h2
            exact hno_w0 t' h1 h2)
        rw [P.hL1_wire] at hApex
        exact P.hno_apex_1 F _ hApex
      no_fresh_end_pair := fun j hsize ⟨hfresh_a, hfresh_b⟩ ↦ by
        let t := (emb j.rev).val
        have hr : P.isRightEvt t := hmemR j.rev
        have hbd := P.isRightEvt_bounds hr
        have hlo_eq : P.loR t = P.S.W.leftIdx t - 2 := by dsimp [loR]; simp only [hr, ite_true]
        have hhi_eq : P.hiR t = P.S.W.rightIdx t - 2 := by dsimp [hiR]; simp only [hr, ite_true]
        have hlr : P.loR t + 1 = P.hiR t := by change P.hiR t = P.loR t + 1 at hsize; omega
        have hszW : P.S.W.rightIdx t = P.S.W.leftIdx t + 1 := by omega
        let ilo : Fin (P.n - 3) := ⟨loC j, lt_trans (by omega : loC j < hiC j) (hiC_lt j)⟩
        let ihi : Fin (P.n - 3) := ⟨hiC j, hiC_lt j⟩
        have hilo_v : ilo.val = P.loR t := rfl
        have hihi_v : ihi.val = P.hiR t := rfl
        let a := permC j.castSucc ilo
        let b := permC j.castSucc ihi
        have hstep_j : permC j.castSucc = P.permRFull t.succ := (hcomp.1 j).1
        have ha_eq : a = P.permRFull t.castSucc ihi := by
          dsimp only [a]; rw [hstep_j]; dsimp only [permRFull]
          rw [evolveMasked_succ]; simp only [hr, ite_true, Equiv.trans_apply]
          congr 1; apply Fin.ext
          rw [reverseIntervalPerm_apply_of_mem (P.hiR_lt t) (by omega) (by omega)]; omega
        have hb_eq : b = P.permRFull t.castSucc ilo := by
          dsimp only [b]; rw [hstep_j]; dsimp only [permRFull]
          rw [evolveMasked_succ]; simp only [hr, ite_true, Equiv.trans_apply]
          congr 1; apply Fin.ext
          rw [reverseIntervalPerm_apply_of_mem (P.hiR_lt t) (by omega) (by omega)]; omega
        obtain ⟨hta, hsa, hin_a⟩ := hslot_in_right t hr ihi (by omega) (by omega)
        obtain ⟨htb, hsb, hin_b⟩ := hslot_in_right t hr ilo (by omega) (by omega)
        rw [← ha_eq] at hta hsa hin_a
        rw [← hb_eq] at htb hsb hin_b
        have hslot_lt : P.S.W.permAt t.val (P.wireR b) < P.S.W.permAt t.val (P.wireR a) :=
          Fin.lt_def.mpr (by omega)
        have hang_lt :
            P.R.C.angle (P.S.eSort (P.wireR b)) < P.R.C.angle (P.S.eSort (P.wireR a)) :=
          angle_lt_of_inEvent_lt P.S hin_b hin_a hslot_lt
        have hno_before : ∀ (x : SweepStrand P.D), t < P.t0R x →
            (∀ j' : Fin S.card, j < j' → ¬ (loC j' ≤ ((permC j'.castSucc).symm x).val ∧
              ((permC j'.castSucc).symm x).val ≤ hiC j')) →
            ∀ t' : Fin P.S.W.numEvents, t' < t → ¬ P.S.W.inEvent t' (P.wireR x) := by
          intro x htx hfr t' ht't hin'
          have ht'x : t' < P.t0R x := lt_trans ht't htx
          have hr' : P.isRightEvt t' := by
            have hlt0 : P.S.W.permAt t'.val P.w0 < P.S.W.permAt t'.val (P.wireR x) :=
              permAt_lt_before_of_crossing P.S.W (P.w0_lt _ (P.wireR_ne_w0 x))
                (P.slope_0_ne _ (P.wireR_ne_w0 x))
                (P.ht0_in0 _ (P.wireR_ne_w0 x)) (P.ht0_ink _ (P.wireR_ne_w0 x)) ht'x.le
            have h0_not' : ¬ P.S.W.inEvent t' P.w0 := fun h0' ↦
              ht'x.ne (P.ht0_uniq _ (P.wireR_ne_w0 x) t' h0' hin')
            rw [WiringDiagram.inEvent_iff] at h0_not' hin'
            have hlt0' : (P.S.W.permAt t'.val P.w0).val < (P.S.W.permAt t'.val (P.wireR x)).val :=
              hlt0
            dsimp [isRightEvt]; omega
          have ht'S : t' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t', hr'⟩
          let j' : Fin S.card := (emb.symm ⟨t', ht'S⟩).rev
          have hemb_j' : (emb j'.rev).val = t' := by
            simp only [j', Fin.rev_rev]
            exact congrArg Subtype.val (emb.apply_symm_apply ⟨t', ht'S⟩)
          have hj_lt : j < j' := by
            have hlt_rev : j'.rev < j.rev := by
              by_contra hge
              have hle : (emb j.rev).val ≤ (emb j'.rev).val := emb.monotone (le_of_not_gt hge)
              rw [hemb_j'] at hle; exact not_lt.mpr hle ht't
            have hv : j'.rev.val < j.rev.val := hlt_rev
            simp only [Fin.val_rev] at hv
            exact Fin.lt_def.mpr (by omega)
          have hslot_x := (P.permRFull_inv t'.succ).1 x ht'x
          simp only [Fin.val_succ] at hslot_x
          have hperm_j' : permC j'.castSucc = P.permRFull t'.succ := by
            have h1 : permC j'.castSucc = P.permRFull (emb j'.rev).val.succ := (hcomp.1 j').1
            rw [h1, hemb_j']
          have hmem_j' : loC j' ≤ ((permC j'.castSucc).symm x).val ∧
              ((permC j'.castSucc).symm x).val ≤ hiC j' := by
            rw [hperm_j']
            have hbd' := P.isRightEvt_bounds hr'
            have hlo' : loC j' = P.S.W.leftIdx t' - 2 := by
              change P.loR (emb j'.rev).val = _; rw [hemb_j']
              dsimp [loR]; simp only [hr', ite_true]
            have hhi' : hiC j' = P.S.W.rightIdx t' - 2 := by
              change P.hiR (emb j'.rev).val = _; rw [hemb_j']
              dsimp [hiR]; simp only [hr', ite_true]
            have hx_succ : P.S.W.leftIdx t' ≤ (P.S.W.permAt (t'.val + 1) (P.wireR x)).val ∧
                (P.S.W.permAt (t'.val + 1) (P.wireR x)).val ≤ P.S.W.rightIdx t' := by
              have hv := P.S.W.permAt_succ_val_of_inEvent hin'
              have h1 := ((P.S.W.inEvent_iff _ _).mp hin').1
              have h2 := ((P.S.W.inEvent_iff _ _).mp hin').2; omega
            omega
          exact hfr j' hj_lt hmem_j'
        have hfirst_a : ∀ t' : Fin P.S.W.numEvents, t' < t → ¬ P.S.W.inEvent t' (P.wireR a) :=
          hno_before a hta hfresh_a
        have hfirst_b : ∀ t' : Fin P.S.W.numEvents, t' < t → ¬ P.S.W.inEvent t' (P.wireR b) :=
          hno_before b htb hfresh_b
        have hpa0 : P.S.W.permAt t.val (P.wireR a) = P.wireR a := by
          rw [permAt_eq_of_no_event P.S.W (P.wireR a) (Nat.zero_le _) (le_of_lt t.isLt)
            (fun t' _ hlt ↦ hfirst_a t' hlt), P.S.W.permAt_zero, Equiv.Perm.one_apply]
        have hpb0 : P.S.W.permAt t.val (P.wireR b) = P.wireR b := by
          rw [permAt_eq_of_no_event P.S.W (P.wireR b) (Nat.zero_le _) (le_of_lt t.isLt)
            (fun t' _ hlt ↦ hfirst_b t' hlt), P.S.W.permAt_zero, Equiv.Perm.one_apply]
        have hno_mid : ∀ k : Fin P.n, ¬ (P.R.C.angle (P.S.eSort (P.wireR b)) < P.R.C.angle k ∧
            P.R.C.angle k < P.R.C.angle (P.S.eSort (P.wireR a))) := by
          intro k ⟨h1, h2⟩
          let m := P.S.eSort.symm k
          have hm : P.S.eSort m = k := P.S.eSort.apply_symm_apply k
          rw [← hm] at h1 h2
          have hbm : P.wireR b < m := lt_of_not_ge fun hge ↦ not_le_of_gt h1 (P.S.angle_mono hge)
          have hma : m < P.wireR a := lt_of_not_ge fun hge ↦ not_le_of_gt h2 (P.S.angle_mono hge)
          have hv1 : (P.wireR b).val < m.val := hbm
          have hv2 : m.val < (P.wireR a).val := hma
          rw [hpa0] at hsa; rw [hpb0] at hsb
          omega
        obtain ⟨T, -, hApex, -⟩ := exists_apexTriangle_boundary_top harr P.R P.S
          hin_b hin_a hszW hang_lt hno_mid hfirst_b hfirst_a
        exact P.hno_apex_2 _ _ hApex }

end BadLinePair

end BadPairRanks

end PaperLib.LineArrangement

