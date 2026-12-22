/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Projective.TopologicalLineArrangements.ApexTriangles

import PaperLib.Geometry.Projective.TopologicalLineArrangements.BadLineStructure
import PaperLib.Geometry.Projective.TopologicalLineArrangements.SemicircleBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Crosscut and Wiring-Diagram Setup for Adjacent Bad Lines

This module packages the geometric and wiring-diagram setup when two BAD lines $L_1 \ne L_2$
($t_2 = 2$, $a_2 = 0$) in a non-near-pencil crossing pseudoline arrangement of size $n + 1 \ge 8$
meet at an ordinary vertex $q$.

Working in a crosscut realization $R$ at $L_2$ rotated immediately before $L_1$ (wire $0$), we
deduce from `PaperLib.LineArrangement.bad_line_adjacent_multiplicity_three` that:
- the extreme boundary vertices adjacent to $q$ along $L_2$ have multiplicity $3$, corresponding to
  the parallel wire pairs $\{1, 2\}$ and $\{n - 2, n - 1\}$;
- the first and last crossings $t_{\min}, t_{\max}$ on wire $0$ have exact wire sets
  $\{0, 1, n - 2\}$ and $\{0, 2, n - 1\}$ at slot blocks $[0, 2]$ and $[n - 3, n - 1]$;
- wires $1, n - 2, 2, n - 1$ remain frozen outside their active half-plane intervals, isolating the
  interior wires $D = \{3, \dots, n - 3\}$ (`|D| = n - 5 ≥ 2`).

We also provide elementary rank and wiring-diagram slot helpers used by
`PaperLib.Geometry.Projective.TopologicalLineArrangements.BadRightSweep` and
`PaperLib.Geometry.Projective.TopologicalLineArrangements.BadLeftSweep` to construct opposite
half-plane sweeps `HR` and `HL`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PaperLib.LineArrangement.rankOf`, `PaperLib.LineArrangement.rankOf_bounds`,
  `PaperLib.LineArrangement.rankOf_lt_iff`, `PaperLib.LineArrangement.rankOf_eq_iff`,
  `PaperLib.LineArrangement.exists_rankOf_eq_one`,
  `PaperLib.LineArrangement.exists_rankOf_eq_card`: 1-based strictly monotone rank compression on
  a finite type into `ℕ`.
- `PaperLib.LineArrangement.permAt_succ_of_not_inEvent`,
  `PaperLib.LineArrangement.permAt_eq_of_no_event`,
  `PaperLib.LineArrangement.permAt_lt_before_of_crossing`,
  `PaperLib.LineArrangement.permAt_gt_after_of_crossing`,
  `PaperLib.LineArrangement.crossing_lt_of_parallel`: slot-invariance and crossing-order helpers for
  `WiringDiagram`.
- `PaperLib.LineArrangement.BadLinePair`: packaged crosscut sweep data for two adjacent BAD lines.
- `PaperLib.LineArrangement.BadLinePair.w0`, `PaperLib.LineArrangement.BadLinePair.w1`,
  `PaperLib.LineArrangement.BadLinePair.w2`, `PaperLib.LineArrangement.BadLinePair.wn2`,
  `PaperLib.LineArrangement.BadLinePair.wn1`,
  `PaperLib.LineArrangement.BadLinePair.w0_val`, `PaperLib.LineArrangement.BadLinePair.w1_val`,
  `PaperLib.LineArrangement.BadLinePair.w2_val`, `PaperLib.LineArrangement.BadLinePair.wn2_val`,
  `PaperLib.LineArrangement.BadLinePair.wn1_val`,
  `PaperLib.LineArrangement.BadLinePair.w0_lt`, `PaperLib.LineArrangement.BadLinePair.slope_0_ne`:
  distinguished wire indices (`0`, `1`, `2`, `n - 2`, `n - 1`) and slope non-parallelism with `0`.
- `PaperLib.LineArrangement.BadLinePair.permAt_lt_0_iff`,
  `PaperLib.LineArrangement.BadLinePair.slot_0_eq_card_crossed`,
  `PaperLib.LineArrangement.BadLinePair.tmin_le_t0`,
  `PaperLib.LineArrangement.BadLinePair.t0_le_tmax`,
  `PaperLib.LineArrangement.BadLinePair.slot_0_le_tmin`,
  `PaperLib.LineArrangement.BadLinePair.slot_0_gt_tmax`: slot evolution of wire `0` and extremal
  bounds on `t0`.
- `PaperLib.LineArrangement.BadLinePair.not_inEvent_w1_lt_tmin`,
  `PaperLib.LineArrangement.BadLinePair.slot_w1_le_tmin`,
  `PaperLib.LineArrangement.BadLinePair.not_inEvent_wn2_gt_tmin`,
  `PaperLib.LineArrangement.BadLinePair.slot_wn2_gt_tmin`,
  `PaperLib.LineArrangement.BadLinePair.not_inEvent_wn1_lt_tmax`,
  `PaperLib.LineArrangement.BadLinePair.slot_wn1_le_tmax`,
  `PaperLib.LineArrangement.BadLinePair.not_inEvent_w2_gt_tmax`,
  `PaperLib.LineArrangement.BadLinePair.slot_w2_gt_tmax`: freezing lemmas for wires
  `1, n - 2, n - 1, 2`.
- `PaperLib.LineArrangement.exists_badLinePair`: constructs `BadLinePair` from two BAD lines
  meeting at an ordinary vertex.

## References

- J. Csima and E. T. Sawyer, *There exist $6n/13$ ordinary points*, Discrete Comput. Geom. **9**
  (1993), 187–202, DOI `10.1007/BF02189318`.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

open scoped unitInterval LinearAlgebra.Projectivization
open Set LineArrangement

namespace PaperLib.LineArrangement

section CombinatorialHelpers

/-- 1-based strictly monotone rank of `f d` inside the image of `f : D → α`. -/
public def rankOf {D α : Type*} [Fintype D] [LinearOrder α] (f : D → α) (d : D) : ℕ :=
  ((Finset.univ.image f).filter fun v ↦ v < f d).card + 1

/-- Range bounds `1 ≤ rankOf f d ≤ (Finset.univ.image f).card` for `rankOf`. -/
public lemma rankOf_bounds {D α : Type*} [Fintype D] [LinearOrder α] (f : D → α) (d : D) :
    1 ≤ rankOf f d ∧ rankOf f d ≤ (Finset.univ.image f).card := by
  refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  have hss : (Finset.univ.image f).filter (fun v ↦ v < f d) ⊂ Finset.univ.image f := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨f d, Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩,
      fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  exact Finset.card_lt_card hss

/-- `rankOf` strictly reflects and preserves the linear order of `f`. -/
public lemma rankOf_lt_iff {D α : Type*} [Fintype D] [LinearOrder α] (f : D → α) {d₁ d₂ : D} :
    rankOf f d₁ < rankOf f d₂ ↔ f d₁ < f d₂ := by
  constructor
  · intro h
    by_contra hle
    have hge : f d₂ ≤ f d₁ := le_of_not_gt hle
    have hsub : (Finset.univ.image f).filter (fun v ↦ v < f d₂) ⊆
        (Finset.univ.image f).filter (fun v ↦ v < f d₁) := fun v hv ↦ by
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, lt_of_lt_of_le hv.2 hge⟩
    have hc := Finset.card_le_card hsub
    dsimp [rankOf] at h; omega
  · intro h
    have hss : (Finset.univ.image f).filter (fun v ↦ v < f d₁) ⊂
        (Finset.univ.image f).filter (fun v ↦ v < f d₂) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f d₁, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨d₁, Finset.mem_univ d₁, rfl⟩, h⟩,
          fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2⟩
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.trans h⟩
    have hc := Finset.card_lt_card hss
    dsimp [rankOf]; omega

/-- Two elements have the same `rankOf` if and only if their images under `f` coincide. -/
public lemma rankOf_eq_iff {D α : Type*} [Fintype D] [LinearOrder α] (f : D → α) {d₁ d₂ : D} :
    rankOf f d₁ = rankOf f d₂ ↔ f d₁ = f d₂ := by
  constructor
  · intro h
    rcases lt_trichotomy (f d₁) (f d₂) with hlt | heq | hgt
    · exact False.elim ((rankOf_lt_iff f).mpr hlt |>.ne h)
    · exact heq
    · exact False.elim ((rankOf_lt_iff f).mpr hgt |>.ne' h)
  · intro h; simp [rankOf, h]

/-- On a nonempty finite type `D`, the minimum rank `1` is attained. -/
public lemma exists_rankOf_eq_one {D α : Type*} [Fintype D] [Nonempty D] [LinearOrder α]
    (f : D → α) : ∃ d : D, rankOf f d = 1 := by
  obtain ⟨d, -, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨d, ?_⟩
  have hemp : (Finset.univ.image f).filter (fun v ↦ v < f d) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v hv
    obtain ⟨d', -, rfl⟩ := Finset.mem_image.mp hv
    exact not_lt.mpr (hmin d' (Finset.mem_univ d'))
  simp [rankOf, hemp]

/-- On a nonempty finite type `D`, the maximum rank `(Finset.univ.image f).card` is attained. -/
public lemma exists_rankOf_eq_card {D α : Type*} [Fintype D] [Nonempty D] [LinearOrder α]
    (f : D → α) :
    ∃ d : D, rankOf f d = (Finset.univ.image f).card := by
  obtain ⟨d, -, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨d, ?_⟩
  have hmem : f d ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩
  have heq : (Finset.univ.image f).filter (fun v ↦ v < f d) =
      (Finset.univ.image f).erase (f d) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hlt⟩; exact ⟨hlt.ne, hv⟩
    · rintro ⟨hne, hv⟩
      obtain ⟨d', -, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨hv, lt_of_le_of_ne (hmax d' (Finset.mem_univ d')) hne⟩
  dsimp [rankOf]
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (Finset.univ.image f).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- If a wire `u` is not in event `t`, its slot is unchanged from `t` to `t + 1`. -/
public lemma permAt_succ_of_not_inEvent {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} {u : Fin n} (hu : ¬ W.inEvent t u) :
    W.permAt (t.val + 1) u = W.permAt t.val u := by
  rw [W.permAt_succ_of_lt t.isLt]
  exact reverseIntervalPerm_apply_of_not_mem (W.rightIdx_lt t) hu

/-- If wire `u` does not participate in any event `t` with `a ≤ t < b`, then
`W.permAt b u = W.permAt a u`. -/
public lemma permAt_eq_of_no_event {n : ℕ} (W : WiringDiagram n) (u : Fin n)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ W.numEvents)
    (hmiss : ∀ t : Fin W.numEvents, a ≤ t.val → t.val < b → ¬ W.inEvent t u) :
    W.permAt b u = W.permAt a u := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    rw [ha0]
  | succ b ih =>
    by_cases hle : a ≤ b
    · let t : Fin W.numEvents := ⟨b, by omega⟩
      rw [permAt_succ_of_not_inEvent W (hmiss t hle (by dsimp [t]; omega))]
      exact ih hle (by omega) (fun t' h1 h2 ↦ hmiss t' h1 (by omega))
    · have hae : a = b + 1 := by omega
      rw [hae]

/-- Before their unique crossing `t₀`, two non-parallel wires `i < j` satisfy
`permAt k i < permAt k j`. -/
public lemma permAt_lt_before_of_crossing {n : ℕ} (W : WiringDiagram n) {i j : Fin n}
    (hij : i < j) (hsl : W.slope i ≠ W.slope j) {t₀ : Fin W.numEvents}
    (hi : W.inEvent t₀ i) (hj : W.inEvent t₀ j) {k : ℕ} (hk : k ≤ t₀.val) :
    W.permAt k i < W.permAt k j := by
  have huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀ := by
    obtain ⟨t', ht', hu⟩ := W.existsUnique_crossing i j hsl
    have ht_eq : t₀ = t' := hu t₀ ⟨hi, hj⟩
    intro t
    exact ⟨fun h ↦ (hu t h).trans ht_eq.symm, fun h ↦ h ▸ ⟨hi, hj⟩⟩
  exact W.permAt_lt_before_crossing hij huniq k hk

/-- After their unique crossing `t₀`, two non-parallel wires `i < j` satisfy
`permAt k j < permAt k i`. -/
public lemma permAt_gt_after_of_crossing {n : ℕ} (W : WiringDiagram n) {i j : Fin n}
    (hij : i < j) (hsl : W.slope i ≠ W.slope j) {t₀ : Fin W.numEvents}
    (hi : W.inEvent t₀ i) (hj : W.inEvent t₀ j) {k : ℕ}
    (htk : t₀.val < k) (hk : k ≤ W.numEvents) :
    W.permAt k j < W.permAt k i := by
  have huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀ := by
    obtain ⟨t', ht', hu⟩ := W.existsUnique_crossing i j hsl
    have ht_eq : t₀ = t' := hu t₀ ⟨hi, hj⟩
    intro t
    exact ⟨fun h ↦ (hu t h).trans ht_eq.symm, fun h ↦ h ▸ ⟨hi, hj⟩⟩
  exact permAt_gt_after_crossing_of_W W hij huniq k htk hk

/-- If `i < j < k` with `j, k` parallel and `i` not parallel to `j`, then `i` crosses `j`
strictly before `i` crosses `k`. -/
public lemma crossing_lt_of_parallel {n : ℕ} (W : WiringDiagram n) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) (hsl_ij : W.slope i ≠ W.slope j)
    (hsl_jk : W.slope j = W.slope k)
    {t_ij t_ik : Fin W.numEvents}
    (ht_ij : W.inEvent t_ij i ∧ W.inEvent t_ij j)
    (ht_ik : W.inEvent t_ik i ∧ W.inEvent t_ik k) :
    t_ij < t_ik := by
  by_contra hge
  have hle : t_ik ≤ t_ij := le_of_not_gt hge
  have hlt_ij : W.permAt t_ik.val i < W.permAt t_ik.val j :=
    permAt_lt_before_of_crossing W hij hsl_ij ht_ij.1 ht_ij.2 hle
  have hlt_jk : W.permAt t_ik.val j < W.permAt t_ik.val k :=
    W.permAt_lt_of_parallel hjk hsl_jk t_ik.val (le_of_lt t_ik.isLt)
  have hj_in : W.inEvent t_ik j := by
    rw [WiringDiagram.inEvent_iff]
    have hi := (W.inEvent_iff t_ik i).mp ht_ik.1
    have hk := (W.inEvent_iff t_ik k).mp ht_ik.2
    have h1 : (W.permAt t_ik.val i).val < (W.permAt t_ik.val j).val := hlt_ij
    have h2 : (W.permAt t_ik.val j).val < (W.permAt t_ik.val k).val := hlt_jk
    omega
  exact hjk.ne (W.parallel_disjoint t_ik j k hsl_jk hj_in ht_ik.2)

end CombinatorialHelpers

section BadPairSetup

/-- Packaged crosscut realization, wiring-diagram sweep, and boundary/extremal-crossing data
for two BAD lines `L₁ ≠ L₂` meeting at an ordinary vertex. -/
public structure BadLinePair {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))}
    {L₁ L₂ : Set (ℙ ℝ (Fin 3 → ℝ))} (hL₂ : L₂ ∈ 𝒜) where
  /-- Number of affine wires (`|𝒜| - 1 ≥ 7`). -/
  n : ℕ
  /-- Lower bound `7 ≤ n` (corresponding to `8 ≤ |𝒜|`). -/
  hn7 : 7 ≤ n
  /-- Antipodal crosscut realization of `𝒜` based at `L₂`. -/
  R : AntipodalCrosscutRealization L₂ hL₂ n
  /-- Wiring-diagram sweep witness of `R.C`. -/
  S : R.C.SweepWitness
  /-- Sorted wire `0` corresponds to pseudoline `L₁`. -/
  hL1_wire : (R.eL (S.eSort ⟨0, by omega⟩).castSucc).val = L₁
  /-- Wire `0` has strictly smaller crosscut angle along `L₂` than every other wire. -/
  h0_min : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
    R.C.angle (S.eSort ⟨0, by omega⟩) < R.C.angle (S.eSort k)
  /-- Boundary wires `1` and `2` share the same crosscut angle along `L₂`. -/
  h12_eq : R.C.angle (S.eSort ⟨1, by omega⟩) = R.C.angle (S.eSort ⟨2, by omega⟩)
  /-- Wire `2` has strictly smaller crosscut angle than every wire `k ≥ 3`. -/
  h2_lt_D : ∀ k : Fin n, 3 ≤ k.val →
    R.C.angle (S.eSort ⟨2, by omega⟩) < R.C.angle (S.eSort k)
  /-- Every wire `k ≤ n - 3` has strictly smaller crosscut angle than wire `n - 2`. -/
  hD_lt_n2 : ∀ k : Fin n, k.val ≤ n - 3 →
    R.C.angle (S.eSort k) < R.C.angle (S.eSort ⟨n - 2, by omega⟩)
  /-- Boundary wires `n - 2` and `n - 1` share the same crosscut angle along `L₂`. -/
  hn2_n1_eq : R.C.angle (S.eSort ⟨n - 2, by omega⟩) = R.C.angle (S.eSort ⟨n - 1, by omega⟩)
  /-- Unique wiring-diagram event where wire `k ≠ 0` crosses wire `0`. -/
  t0 : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → Fin S.W.numEvents
  /-- Wire `0` participates in crossing event `t0 k hk`. -/
  ht0_in0 : ∀ (k : Fin n) (hk : k ≠ ⟨0, by omega⟩), S.W.inEvent (t0 k hk) ⟨0, by omega⟩
  /-- Wire `k` participates in crossing event `t0 k hk`. -/
  ht0_ink : ∀ (k : Fin n) (hk : k ≠ ⟨0, by omega⟩), S.W.inEvent (t0 k hk) k
  /-- `t0 k hk` is the unique event involving both wire `0` and wire `k`. -/
  ht0_uniq : ∀ (k : Fin n) (hk : k ≠ ⟨0, by omega⟩) (t : Fin S.W.numEvents),
    S.W.inEvent t ⟨0, by omega⟩ → S.W.inEvent t k → t = t0 k hk
  /-- Earliest crossing event along wire `0` (involving wires `{0, 1, n - 2}`). -/
  tMin : Fin S.W.numEvents
  /-- Latest crossing event along wire `0` (involving wires `{0, 2, n - 1}`). -/
  tMax : Fin S.W.numEvents
  /-- Wire `1` crosses wire `0` at `tMin`. -/
  ht_min_eq1 : tMin = t0 ⟨1, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  /-- Wire `n - 2` crosses wire `0` at `tMin`. -/
  ht_min_eqn2 : tMin = t0 ⟨n - 2, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  /-- Wire `2` crosses wire `0` at `tMax`. -/
  ht_max_eq2 : tMax = t0 ⟨2, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  /-- Wire `n - 1` crosses wire `0` at `tMax`. -/
  ht_max_eqn1 : tMax = t0 ⟨n - 1, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  /-- Every interior wire `3 ≤ k ≤ n - 3` crosses wire `0` strictly between `tMin` and
  `tMax`. -/
  ht_min_lt_D : ∀ (k : Fin n) (hk : 3 ≤ k.val ∧ k.val ≤ n - 3),
    tMin < t0 k (by intro h; have := congrArg Fin.val h; dsimp at this; omega) ∧
      t0 k (by intro h; have := congrArg Fin.val h; dsimp at this; omega) < tMax
  /-- Event `tMin` reverses the slot block `[0, 2]`. -/
  ht_min_slots : S.W.leftIdx tMin = 0 ∧ S.W.rightIdx tMin = 2
  /-- Event `tMax` reverses the slot block `[n - 3, n - 1]`. -/
  ht_max_slots : S.W.leftIdx tMax = n - 3 ∧ S.W.rightIdx tMax = n - 1
  /-- Pseudoline `L₁` carries no ordinary-apex triangles (`a₂(L₁) = 0`). -/
  hno_apex_1 : ∀ F v, ¬ IsApexTriangle 𝒜 F v L₁
  /-- Pseudoline `L₂` carries no ordinary-apex triangles (`a₂(L₂) = 0`). -/
  hno_apex_2 : ∀ F v, ¬ IsApexTriangle 𝒜 F v L₂
  /-- At most one wire-`0` crossing time has a singleton fiber among interior wires
  `3 ≤ k ≤ n - 3`. -/
  hy_uniq_single : ∀ (d₁ d₂ : {k : Fin n // 3 ≤ k.val ∧ k.val ≤ n - 3}),
    (Finset.univ.filter fun d : {k : Fin n // 3 ≤ k.val ∧ k.val ≤ n - 3} ↦
      t0 d.val (by intro h; have := congrArg Fin.val h; dsimp at this; have :=
          d.property.1; omega) =
      t0 d₁.val (by
        intro h; have := congrArg Fin.val h; dsimp at this; have :=
            d₁.property.1; omega)).card = 1 →
    (Finset.univ.filter fun d : {k : Fin n // 3 ≤ k.val ∧ k.val ≤ n - 3} ↦
      t0 d.val (by intro h; have := congrArg Fin.val h; dsimp at this; have :=
          d.property.1; omega) =
      t0 d₂.val (by
        intro h; have := congrArg Fin.val h; dsimp at this; have :=
            d₂.property.1; omega)).card = 1 →
    t0 d₁.val (by intro h; have := congrArg Fin.val h; dsimp at this; have :=
        d₁.property.1; omega) =
      t0 d₂.val (by intro h; have := congrArg Fin.val h; dsimp at this; have :=
          d₂.property.1; omega)
  /-- At most one crosscut angle along `L₂` has a singleton fiber among interior wires
  `3 ≤ k ≤ n - 3`. -/
  hs_uniq_single : ∀ (d₁ d₂ : {k : Fin n // 3 ≤ k.val ∧ k.val ≤ n - 3}),
    (Finset.univ.filter fun d : {k : Fin n // 3 ≤ k.val ∧ k.val ≤ n - 3} ↦
      R.C.angle (S.eSort d.val) = R.C.angle (S.eSort d₁.val)).card = 1 →
    (Finset.univ.filter fun d : {k : Fin n // 3 ≤ k.val ∧ k.val ≤ n - 3} ↦
      R.C.angle (S.eSort d.val) = R.C.angle (S.eSort d₂.val)).card = 1 →
    R.C.angle (S.eSort d₁.val) = R.C.angle (S.eSort d₂.val)

namespace BadLinePair

variable {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₁ L₂ : Set (ℙ ℝ (Fin 3 → ℝ))}
variable {hL₂ : L₂ ∈ 𝒜}
variable (P : BadLinePair (𝒜 := 𝒜) (L₁ := L₁) hL₂)

/-- Wire index `0` (representing `L₁`). -/
public abbrev w0 : Fin P.n := ⟨0, by have := P.hn7; omega⟩

/-- Wire index `1`. -/
public abbrev w1 : Fin P.n := ⟨1, by have := P.hn7; omega⟩

/-- Wire index `2`. -/
public abbrev w2 : Fin P.n := ⟨2, by have := P.hn7; omega⟩

/-- Wire index `n - 2`. -/
public abbrev wn2 : Fin P.n := ⟨P.n - 2, by have := P.hn7; omega⟩

/-- Wire index `n - 1`. -/
public abbrev wn1 : Fin P.n := ⟨P.n - 1, by have := P.hn7; omega⟩

/-- Numeric index `0` of wire `P.w0`. -/
@[simp] public lemma w0_val : P.w0.val = 0 := rfl

/-- Numeric index `1` of wire `P.w1`. -/
@[simp] public lemma w1_val : P.w1.val = 1 := rfl

/-- Numeric index `2` of wire `P.w2`. -/
@[simp] public lemma w2_val : P.w2.val = 2 := rfl

/-- Numeric index `P.n - 2` of wire `P.wn2`. -/
@[simp] public lemma wn2_val : P.wn2.val = P.n - 2 := rfl

/-- Numeric index `P.n - 1` of wire `P.wn1`. -/
@[simp] public lemma wn1_val : P.wn1.val = P.n - 1 := rfl

/-- Every wire `k ≠ P.w0` satisfies `P.w0 < k`. -/
public lemma w0_lt (k : Fin P.n) (hk : k ≠ P.w0) : P.w0 < k := by
  have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
  exact Fin.lt_def.mpr (by dsimp [w0]; omega)

/-- Wire `P.w0` is non-parallel to every other wire `k ≠ P.w0`. -/
public lemma slope_0_ne (k : Fin P.n) (hk : k ≠ P.w0) : P.S.W.slope P.w0 ≠ P.S.W.slope k :=
  fun h ↦ (P.h0_min k hk).ne ((P.S.slope_eq_iff P.w0 k).mp h)

/-- Wire `w` lies strictly below wire `0` at step `k` if and only if `w ≠ 0` and `w` crossed
wire `0` strictly before step `k`. -/
public lemma permAt_lt_0_iff {k : ℕ} (hk : k ≤ P.S.W.numEvents) (w : Fin P.n) :
    P.S.W.permAt k w < P.S.W.permAt k P.w0 ↔
      ∃ hw : w ≠ P.w0, (P.t0 w hw).val < k := by
  constructor
  · intro hlt
    have hw : w ≠ P.w0 := fun h ↦ lt_irrefl _ (h ▸ hlt)
    refine ⟨hw, ?_⟩
    by_contra hge
    have hle : k ≤ (P.t0 w hw).val := le_of_not_gt hge
    have h0w := permAt_lt_before_of_crossing P.S.W (P.w0_lt w hw) (P.slope_0_ne w hw)
      (P.ht0_in0 w hw) (P.ht0_ink w hw) hle
    exact lt_asymm hlt h0w
  · rintro ⟨hw, htk⟩
    exact permAt_gt_after_of_crossing P.S.W (P.w0_lt w hw) (P.slope_0_ne w hw)
      (P.ht0_in0 w hw) (P.ht0_ink w hw) htk hk

/-- At every step `k`, the slot of wire `0` equals the number of other wires that have already
crossed wire `0` before step `k`. -/
public lemma slot_0_eq_card_crossed {k : ℕ} (hk : k ≤ P.S.W.numEvents) :
    (P.S.W.permAt k P.w0).val =
      (Finset.univ.filter fun w : Fin P.n ↦ ∃ hw : w ≠ P.w0, (P.t0 w hw).val < k).card := by
  have hcard_lt : (Finset.univ.filter fun s : Fin P.n ↦ s < P.S.W.permAt k P.w0).card =
      (P.S.W.permAt k P.w0).val := by
    have : (Finset.univ.filter fun s : Fin P.n ↦ s < P.S.W.permAt k P.w0) =
        Finset.Iio (P.S.W.permAt k P.w0) := by ext s; simp
    rw [this, Fin.card_Iio]
  rw [← hcard_lt]
  refine Finset.card_bij (fun s _ ↦ (P.S.W.permAt k).symm s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [← P.permAt_lt_0_iff hk, Equiv.apply_symm_apply]
    exact hs
  · intro s₁ _ s₂ _ h; exact (P.S.W.permAt k).symm.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨P.S.W.permAt k w, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (P.permAt_lt_0_iff hk w).mpr hw, (P.S.W.permAt k).symm_apply_apply w⟩

/-- Every crossing on wire `0` occurs at or after `P.tMin`. -/
public lemma tmin_le_t0 (k : Fin P.n) (hk : k ≠ P.w0) : P.tMin ≤ P.t0 k hk := by
  have hval : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
  have hn := P.hn7
  by_cases h1 : k.val = 1
  · have : k = P.w1 := Fin.ext h1; subst this; exact P.ht_min_eq1.le
  · by_cases h2 : k.val = 2
    · have : k = P.w2 := Fin.ext h2; subst this
      have h10 : P.w1 ≠ P.w0 := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [w0, w1] at hv; omega
      have h12 : P.t0 P.w1 h10 < P.t0 P.w2 hk :=
        crossing_lt_of_parallel P.S.W
          (Fin.lt_def.mpr (by dsimp [w0, w1]; omega)) (Fin.lt_def.mpr (by dsimp [w1, w2]; omega))
          (P.slope_0_ne P.w1 h10) ((P.S.slope_eq_iff P.w1 P.w2).mpr P.h12_eq)
          ⟨P.ht0_in0 P.w1 h10, P.ht0_ink P.w1 h10⟩ ⟨P.ht0_in0 P.w2 hk, P.ht0_ink P.w2 hk⟩
      exact (P.ht_min_eq1.trans_lt h12).le
    · by_cases hn2 : k.val = P.n - 2
      · have : k = P.wn2 := Fin.ext hn2; subst this; exact P.ht_min_eqn2.le
      · by_cases hn1 : k.val = P.n - 1
        · have : k = P.wn1 := Fin.ext hn1; subst this
          have hn20 : P.wn2 ≠ P.w0 := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [w0, wn2] at hv; omega
          have hlt : P.t0 P.wn2 hn20 < P.t0 P.wn1 hk := crossing_lt_of_parallel P.S.W
            (Fin.lt_def.mpr (by dsimp [w0, wn2]; omega))
            (Fin.lt_def.mpr (by dsimp [wn2, wn1]; omega)) (P.slope_0_ne P.wn2 hn20)
            ((P.S.slope_eq_iff P.wn2 P.wn1).mpr P.hn2_n1_eq)
            ⟨P.ht0_in0 P.wn2 hn20, P.ht0_ink P.wn2 hn20⟩ ⟨P.ht0_in0 P.wn1 hk, P.ht0_ink P.wn1 hk⟩
          exact (P.ht_min_eqn2.trans_lt hlt).le
        · have hD : 3 ≤ k.val ∧ k.val ≤ P.n - 3 := by have := k.isLt; omega
          exact (P.ht_min_lt_D k hD).1.le

/-- Every crossing on wire `0` occurs at or before `P.tMax`. -/
public lemma t0_le_tmax (k : Fin P.n) (hk : k ≠ P.w0) : P.t0 k hk ≤ P.tMax := by
  have hval : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
  have hn := P.hn7
  by_cases h1 : k.val = 1
  · have : k = P.w1 := Fin.ext h1; subst this
    have h20 : P.w2 ≠ P.w0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [w0, w2] at hv; omega
    have hlt : P.t0 P.w1 hk < P.t0 P.w2 h20 := crossing_lt_of_parallel P.S.W
      (Fin.lt_def.mpr (by dsimp [w0, w1]; omega)) (Fin.lt_def.mpr (by dsimp [w1, w2]; omega))
      (P.slope_0_ne P.w1 hk) ((P.S.slope_eq_iff P.w1 P.w2).mpr P.h12_eq)
      ⟨P.ht0_in0 P.w1 hk, P.ht0_ink P.w1 hk⟩ ⟨P.ht0_in0 P.w2 h20, P.ht0_ink P.w2 h20⟩
    exact (hlt.trans_eq P.ht_max_eq2.symm).le
  · by_cases h2 : k.val = 2
    · have : k = P.w2 := Fin.ext h2; subst this; exact P.ht_max_eq2.symm.le
    · by_cases hn2 : k.val = P.n - 2
      · have : k = P.wn2 := Fin.ext hn2; subst this
        have hn10 : P.wn1 ≠ P.w0 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [w0, wn1] at hv; omega
        have hlt : P.t0 P.wn2 hk < P.t0 P.wn1 hn10 := crossing_lt_of_parallel P.S.W
          (Fin.lt_def.mpr (by dsimp [w0, wn2]; omega))
          (Fin.lt_def.mpr (by dsimp [wn2, wn1]; omega)) (P.slope_0_ne P.wn2 hk)
          ((P.S.slope_eq_iff P.wn2 P.wn1).mpr P.hn2_n1_eq)
          ⟨P.ht0_in0 P.wn2 hk, P.ht0_ink P.wn2 hk⟩ ⟨P.ht0_in0 P.wn1 hn10, P.ht0_ink P.wn1 hn10⟩
        exact (hlt.trans_eq P.ht_max_eqn1.symm).le
      · by_cases hn1 : k.val = P.n - 1
        · have : k = P.wn1 := Fin.ext hn1; subst this; exact P.ht_max_eqn1.symm.le
        · have hD : 3 ≤ k.val ∧ k.val ≤ P.n - 3 := by have := k.isLt; omega
          exact (P.ht_min_lt_D k hD).2.le

/-- Wire `0` sits at slot `0` at every step `k ≤ P.tMin`. -/
public lemma slot_0_le_tmin {k : ℕ} (hk : k ≤ P.tMin.val) :
    (P.S.W.permAt k P.w0).val = 0 := by
  rw [P.slot_0_eq_card_crossed (le_trans hk (le_of_lt P.tMin.isLt))]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro w - ⟨hw, hlt⟩
  have : P.tMin.val ≤ (P.t0 w hw).val := P.tmin_le_t0 w hw
  omega

/-- Wire `0` sits at slot `P.n - 1` at every step `k` strictly after `P.tMax`. -/
public lemma slot_0_gt_tmax {k : ℕ} (h1 : P.tMax.val < k) (h2 : k ≤ P.S.W.numEvents) :
    (P.S.W.permAt k P.w0).val = P.n - 1 := by
  rw [P.slot_0_eq_card_crossed h2]
  have heq : (Finset.univ.filter fun w : Fin P.n ↦ ∃ hw : w ≠ P.w0, (P.t0 w hw).val < k) =
      Finset.univ.erase P.w0 := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨hw, -⟩; exact hw
    · intro hw
      have hle : (P.t0 w hw).val ≤ P.tMax.val := P.t0_le_tmax w hw
      exact ⟨hw, by omega⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma exists_other_inEvent {t : Fin P.S.W.numEvents} {w : Fin P.n} :
    ∃ u : Fin P.n, P.S.W.inEvent t u ∧ u ≠ w := by
  have hlt_idx := P.S.W.lt_idx t
  by_cases heq : (P.S.W.permAt t.val w).val = P.S.W.leftIdx t
  · refine ⟨(P.S.W.permAt t.val).symm ⟨P.S.W.rightIdx t, P.S.W.rightIdx_lt t⟩, ?_, ?_⟩
    · rw [WiringDiagram.inEvent_iff, Equiv.apply_symm_apply]; dsimp; omega
    · intro h
      have := congrArg (fun x ↦ (P.S.W.permAt t.val x).val) h
      simp only [Equiv.apply_symm_apply] at this; omega
  · refine ⟨(P.S.W.permAt t.val).symm
        ⟨P.S.W.leftIdx t, lt_trans hlt_idx (P.S.W.rightIdx_lt t)⟩, ?_, ?_⟩
    · rw [WiringDiagram.inEvent_iff, Equiv.apply_symm_apply]; dsimp; omega
    · intro h
      have := congrArg (fun x ↦ (P.S.W.permAt t.val x).val) h
      simp only [Equiv.apply_symm_apply] at this; omega

private lemma tmin_exact_slots :
    (P.S.W.permAt P.tMin.val P.w0).val = 0 ∧
    (P.S.W.permAt P.tMin.val P.w1).val = 1 ∧
    (P.S.W.permAt P.tMin.val P.wn2).val = 2 := by
  have h0_in : P.S.W.inEvent P.tMin P.w0 := P.ht_min_eq1 ▸ P.ht0_in0 P.w1 _
  have h1_in : P.S.W.inEvent P.tMin P.w1 := P.ht_min_eq1 ▸ P.ht0_ink P.w1 _
  have hn2_in : P.S.W.inEvent P.tMin P.wn2 := P.ht_min_eqn2 ▸ P.ht0_ink P.wn2 _
  have h01 : P.w1 ≠ P.w0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [w0, w1] at hv; omega
  have h0_lt_1 : P.S.W.permAt P.tMin.val P.w0 < P.S.W.permAt P.tMin.val P.w1 := by
    by_contra hge
    have hlt := lt_of_le_of_ne (le_of_not_gt hge)
      (fun h ↦ h01 ((P.S.W.permAt P.tMin.val).injective h))
    exact lt_asymm (P.h0_min P.w1 h01) (angle_lt_of_inEvent_lt P.S h1_in h0_in hlt)
  have h1n2_ne : P.wn2 ≠ P.w1 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [w1, wn2] at hv; have := P.hn7; omega
  have h1_lt_n2 : P.S.W.permAt P.tMin.val P.w1 < P.S.W.permAt P.tMin.val P.wn2 := by
    by_contra hge
    have hlt := lt_of_le_of_ne (le_of_not_gt hge)
      (fun h ↦ h1n2_ne ((P.S.W.permAt P.tMin.val).injective h))
    have h1n2 : P.R.C.angle (P.S.eSort P.w1) < P.R.C.angle (P.S.eSort P.wn2) := by
      have := P.hn7; rw [P.h12_eq]; exact P.h2_lt_D P.wn2 (by dsimp [wn2]; omega)
    exact lt_asymm h1n2 (angle_lt_of_inEvent_lt P.S hn2_in h1_in hlt)
  have h0 := (P.S.W.inEvent_iff P.tMin P.w0).mp h0_in
  have h1 := (P.S.W.inEvent_iff P.tMin P.w1).mp h1_in
  have hn2 := (P.S.W.inEvent_iff P.tMin P.wn2).mp hn2_in
  have hs := P.ht_min_slots
  have : (P.S.W.permAt P.tMin.val P.w0).val < (P.S.W.permAt P.tMin.val P.w1).val := h0_lt_1
  have : (P.S.W.permAt P.tMin.val P.w1).val < (P.S.W.permAt P.tMin.val P.wn2).val := h1_lt_n2
  omega

private lemma tmax_exact_slots :
    (P.S.W.permAt P.tMax.val P.w0).val = P.n - 3 ∧
    (P.S.W.permAt P.tMax.val P.w2).val = P.n - 2 ∧
    (P.S.W.permAt P.tMax.val P.wn1).val = P.n - 1 := by
  have h0_in : P.S.W.inEvent P.tMax P.w0 := P.ht_max_eq2 ▸ P.ht0_in0 P.w2 _
  have h2_in : P.S.W.inEvent P.tMax P.w2 := P.ht_max_eq2 ▸ P.ht0_ink P.w2 _
  have hn1_in : P.S.W.inEvent P.tMax P.wn1 := P.ht_max_eqn1 ▸ P.ht0_ink P.wn1 _
  have h02 : P.w2 ≠ P.w0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [w0, w2] at hv; omega
  have h0_lt_2 : P.S.W.permAt P.tMax.val P.w0 < P.S.W.permAt P.tMax.val P.w2 := by
    by_contra hge
    have hlt := lt_of_le_of_ne (le_of_not_gt hge)
      (fun h ↦ h02 ((P.S.W.permAt P.tMax.val).injective h))
    exact lt_asymm (P.h0_min P.w2 h02) (angle_lt_of_inEvent_lt P.S h2_in h0_in hlt)
  have h2n1_ne : P.wn1 ≠ P.w2 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [w2, wn1] at hv; have := P.hn7; omega
  have h2_lt_n1 : P.S.W.permAt P.tMax.val P.w2 < P.S.W.permAt P.tMax.val P.wn1 := by
    by_contra hge
    have hlt := lt_of_le_of_ne (le_of_not_gt hge)
      (fun h ↦ h2n1_ne ((P.S.W.permAt P.tMax.val).injective h))
    have h2n1 : P.R.C.angle (P.S.eSort P.w2) < P.R.C.angle (P.S.eSort P.wn1) := by
      have := P.hn7; exact P.h2_lt_D P.wn1 (by dsimp [wn1]; omega)
    exact lt_asymm h2n1 (angle_lt_of_inEvent_lt P.S hn1_in h2_in hlt)
  have h0 := (P.S.W.inEvent_iff P.tMax P.w0).mp h0_in
  have h2 := (P.S.W.inEvent_iff P.tMax P.w2).mp h2_in
  have hn1 := (P.S.W.inEvent_iff P.tMax P.wn1).mp hn1_in
  have hs := P.ht_max_slots
  have : (P.S.W.permAt P.tMax.val P.w0).val < (P.S.W.permAt P.tMax.val P.w2).val := h0_lt_2
  have : (P.S.W.permAt P.tMax.val P.w2).val < (P.S.W.permAt P.tMax.val P.wn1).val := h2_lt_n1
  omega

/-- Wire `1` participates in no event strictly before `tMin`. -/
public lemma not_inEvent_w1_lt_tmin {t : Fin P.S.W.numEvents} (ht : t < P.tMin) :
    ¬ P.S.W.inEvent t P.w1 := by
  intro h1
  have h01 : P.w1 ≠ P.w0 := fun h ↦ by have := congrArg Fin.val h; dsimp [w0, w1] at this; omega
  have h0_not : ¬ P.S.W.inEvent t P.w0 := fun h0 ↦
    lt_irrefl _ (P.ht_min_eq1 ▸ (P.ht0_uniq P.w1 h01 t h0 h1) ▸ ht)
  obtain ⟨u, hu_in, hu_ne⟩ := P.exists_other_inEvent (t := t) (w := P.w1)
  have hu_ne0 : u ≠ P.w0 := fun h ↦ h0_not (h ▸ hu_in)
  have hu_gt1 : P.w1 < u := by
    have : u.val ≠ 0 := fun h ↦ hu_ne0 (Fin.ext h)
    have : u.val ≠ 1 := fun h ↦ hu_ne (Fin.ext h)
    exact Fin.lt_def.mpr (by dsimp [w1]; omega)
  have hsl : P.S.W.slope P.w1 ≠ P.S.W.slope u := fun h ↦
    hu_gt1.ne (P.S.W.parallel_disjoint t P.w1 u h h1 hu_in)
  have hu_lt_1 := permAt_gt_after_of_crossing P.S.W hu_gt1 hsl h1 hu_in ht (le_of_lt P.tMin.isLt)
  have h1_slot := P.tmin_exact_slots.2.1
  have h0_slot' := P.tmin_exact_slots.1
  have : (P.S.W.permAt P.tMin.val u).val < (P.S.W.permAt P.tMin.val P.w1).val := hu_lt_1
  have hu0 : P.S.W.permAt P.tMin.val u = P.S.W.permAt P.tMin.val P.w0 := Fin.ext (by omega)
  exact hu_ne0 ((P.S.W.permAt P.tMin.val).injective hu0)

/-- Wire `1` sits at slot `1` for all steps `k ≤ tMin`. -/
public lemma slot_w1_le_tmin {k : ℕ} (hk : k ≤ P.tMin.val) :
    (P.S.W.permAt k P.w1).val = 1 := by
  have heq := permAt_eq_of_no_event P.S.W P.w1 (Nat.zero_le k) (le_trans hk (le_of_lt P.tMin.isLt))
    (fun t _ h2 ↦ P.not_inEvent_w1_lt_tmin (Fin.lt_def.mpr (lt_of_lt_of_le h2 hk)))
  rw [heq, P.S.W.permAt_zero]; rfl

/-- Wire `n - 2` participates in no event strictly after `tMin`. -/
public lemma not_inEvent_wn2_gt_tmin {t : Fin P.S.W.numEvents} (ht : P.tMin < t) :
    ¬ P.S.W.inEvent t P.wn2 := by
  intro hn2
  have hn2_after : (P.S.W.permAt (P.tMin.val + 1) P.wn2).val = 0 := by
    have hin : P.S.W.inEvent P.tMin P.wn2 := P.ht_min_eqn2 ▸ P.ht0_ink P.wn2 _
    rw [P.S.W.permAt_succ_val_of_inEvent hin, P.tmin_exact_slots.2.2,
      P.ht_min_slots.1, P.ht_min_slots.2]
  obtain ⟨u, hu_in, hu_ne⟩ := P.exists_other_inEvent (t := t) (w := P.wn2)
  have hu_ne_n1 : u ≠ P.wn1 := fun h ↦ by
    have hpar : P.S.W.slope P.wn2 = P.S.W.slope P.wn1 :=
      (P.S.slope_eq_iff P.wn2 P.wn1).mpr P.hn2_n1_eq
    have hlt : P.wn2 < P.wn1 := Fin.lt_def.mpr (by have := P.hn7; dsimp [wn2, wn1]; omega)
    exact hlt.ne (P.S.W.parallel_disjoint t P.wn2 P.wn1 hpar hn2 (h ▸ hu_in))
  have hu_lt : u < P.wn2 := by
    have h1 : u.val ≠ P.n - 2 := fun h ↦ hu_ne (Fin.ext h)
    have h2 : u.val ≠ P.n - 1 := fun h ↦ hu_ne_n1 (Fin.ext h)
    have h3 := u.isLt
    exact Fin.lt_def.mpr (by dsimp [wn2]; omega)
  have hsl : P.S.W.slope u ≠ P.S.W.slope P.wn2 := fun h ↦
    hu_lt.ne (P.S.W.parallel_disjoint t u P.wn2 h hu_in hn2)
  have hlt_before := permAt_lt_before_of_crossing P.S.W hu_lt hsl hu_in hn2 (Nat.succ_le_of_lt ht)
  have : (P.S.W.permAt (P.tMin.val + 1) u).val <
      (P.S.W.permAt (P.tMin.val + 1) P.wn2).val := hlt_before
  omega

/-- Wire `n - 2` sits at slot `0` for all steps `tMin < k ≤ numEvents`. -/
public lemma slot_wn2_gt_tmin {k : ℕ} (h1 : P.tMin.val < k) (h2 : k ≤ P.S.W.numEvents) :
    (P.S.W.permAt k P.wn2).val = 0 := by
  have heq := permAt_eq_of_no_event P.S.W P.wn2 (Nat.succ_le_of_lt h1) h2
    (fun t ht1 _ ↦ P.not_inEvent_wn2_gt_tmin (Fin.lt_def.mpr (by omega)))
  rw [heq]
  have hin : P.S.W.inEvent P.tMin P.wn2 := P.ht_min_eqn2 ▸ P.ht0_ink P.wn2 _
  rw [P.S.W.permAt_succ_val_of_inEvent hin, P.tmin_exact_slots.2.2,
    P.ht_min_slots.1, P.ht_min_slots.2]

/-- Wire `n - 1` participates in no event strictly before `tMax`. -/
public lemma not_inEvent_wn1_lt_tmax {t : Fin P.S.W.numEvents} (ht : t < P.tMax) :
    ¬ P.S.W.inEvent t P.wn1 := by
  intro hn1
  obtain ⟨u, hu_in, hu_ne⟩ := P.exists_other_inEvent (t := t) (w := P.wn1)
  have hu_lt : u < P.wn1 := by
    have h1 : u.val ≠ P.n - 1 := fun h ↦ hu_ne (Fin.ext h)
    have h2 := u.isLt
    exact Fin.lt_def.mpr (by dsimp [wn1]; omega)
  have hsl : P.S.W.slope u ≠ P.S.W.slope P.wn1 := fun h ↦
    hu_lt.ne (P.S.W.parallel_disjoint t u P.wn1 h hu_in hn1)
  have hgt := permAt_gt_after_of_crossing P.S.W hu_lt hsl hu_in hn1 ht (le_of_lt P.tMax.isLt)
  have hn1_slot := P.tmax_exact_slots.2.2
  have hlt_u := (P.S.W.permAt P.tMax.val u).isLt
  have : (P.S.W.permAt P.tMax.val P.wn1).val < (P.S.W.permAt P.tMax.val u).val := hgt
  omega

/-- Wire `n - 1` sits at slot `n - 1` for all steps `k ≤ tMax`. -/
public lemma slot_wn1_le_tmax {k : ℕ} (hk : k ≤ P.tMax.val) :
    (P.S.W.permAt k P.wn1).val = P.n - 1 := by
  have heq := permAt_eq_of_no_event P.S.W P.wn1 (Nat.zero_le k)
    (le_trans hk (le_of_lt P.tMax.isLt))
    (fun t _ h2 ↦ P.not_inEvent_wn1_lt_tmax (Fin.lt_def.mpr (lt_of_lt_of_le h2 hk)))
  rw [heq, P.S.W.permAt_zero]; rfl

/-- Wire `2` participates in no event strictly after `tMax`. -/
public lemma not_inEvent_w2_gt_tmax {t : Fin P.S.W.numEvents} (ht : P.tMax < t) :
    ¬ P.S.W.inEvent t P.w2 := by
  intro h2
  have h2_after : (P.S.W.permAt (P.tMax.val + 1) P.w2).val = P.n - 2 := by
    have hin : P.S.W.inEvent P.tMax P.w2 := P.ht_max_eq2 ▸ P.ht0_ink P.w2 _
    rw [P.S.W.permAt_succ_val_of_inEvent hin, P.tmax_exact_slots.2.1,
      P.ht_max_slots.1, P.ht_max_slots.2]
    have := P.hn7; omega
  obtain ⟨u, hu_in, hu_ne⟩ := P.exists_other_inEvent (t := t) (w := P.w2)
  have h02 : P.w2 ≠ P.w0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [w0, w2] at hv; omega
  have hu_ne0 : u ≠ P.w0 := fun h ↦ by
    have h0_in : P.S.W.inEvent t P.w0 := h ▸ hu_in
    have heq : t = P.tMax := (P.ht0_uniq P.w2 h02 t h0_in h2).trans P.ht_max_eq2.symm
    exact ht.ne' heq
  have hu_ne1 : u ≠ P.w1 := fun h ↦ by
    have hpar : P.S.W.slope P.w1 = P.S.W.slope P.w2 :=
      (P.S.slope_eq_iff P.w1 P.w2).mpr P.h12_eq
    have hlt : P.w1 < P.w2 := Fin.lt_def.mpr (by dsimp [w1, w2]; omega)
    exact hlt.ne (P.S.W.parallel_disjoint t P.w1 P.w2 hpar (h ▸ hu_in) h2)
  have hu_gt2 : P.w2 < u := by
    have h0 : u.val ≠ 0 := fun h ↦ hu_ne0 (Fin.ext h)
    have h1 : u.val ≠ 1 := fun h ↦ hu_ne1 (Fin.ext h)
    have h2' : u.val ≠ 2 := fun h ↦ hu_ne (Fin.ext h)
    exact Fin.lt_def.mpr (by dsimp [w2]; omega)
  have hsl : P.S.W.slope P.w2 ≠ P.S.W.slope u := fun h ↦
    hu_gt2.ne (P.S.W.parallel_disjoint t P.w2 u h h2 hu_in)
  have hlt_before := permAt_lt_before_of_crossing P.S.W hu_gt2 hsl h2 hu_in
    (show P.tMax.val + 1 ≤ t.val from ht)
  have h0_after := P.slot_0_gt_tmax (show P.tMax.val < P.tMax.val + 1 by omega)
    (show P.tMax.val + 1 ≤ P.S.W.numEvents from P.tMax.isLt)
  have hu_lt_n := (P.S.W.permAt (P.tMax.val + 1) u).isLt
  have hlt_u : (P.S.W.permAt (P.tMax.val + 1) P.w2).val <
      (P.S.W.permAt (P.tMax.val + 1) u).val := hlt_before
  have hu0 : P.S.W.permAt (P.tMax.val + 1) u = P.S.W.permAt (P.tMax.val + 1) P.w0 :=
    Fin.ext (by have hn7 := P.hn7; omega)
  exact hu_ne0 ((P.S.W.permAt (P.tMax.val + 1)).injective hu0)

/-- Wire `2` sits at slot `n - 2` for all steps `tMax < k ≤ numEvents`. -/
public lemma slot_w2_gt_tmax {k : ℕ} (h1 : P.tMax.val < k) (h2 : k ≤ P.S.W.numEvents) :
    (P.S.W.permAt k P.w2).val = P.n - 2 := by
  have heq := permAt_eq_of_no_event P.S.W P.w2 (Nat.succ_le_of_lt h1) h2
    (fun t ht1 _ ↦ P.not_inEvent_w2_gt_tmax (Fin.lt_def.mpr (by omega)))
  rw [heq]
  have hin : P.S.W.inEvent P.tMax P.w2 := P.ht_max_eq2 ▸ P.ht0_ink P.w2 _
  rw [P.S.W.permAt_succ_val_of_inEvent hin, P.tmax_exact_slots.2.1,
    P.ht_max_slots.1, P.ht_max_slots.2]
  have := P.hn7; omega

end BadLinePair

/-- On a crosscut realization `R` at `L₀`, the number of wires sharing the angle of wire `j`
equals `multiplicity 𝒜 v - 1` for the boundary vertex `v = R.Φ (R.C.param (exp (angle j)))`. -/
private lemma card_angle_eq_of_boundary_mult
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))} {L₀ : Set (ℙ ℝ (Fin 3 → ℝ))}
    {hL₀ : L₀ ∈ 𝒜} {n : ℕ}
    (R : AntipodalCrosscutRealization L₀ hL₀ n) (S : R.C.SweepWitness)
    (j : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ R.C.angle (S.eSort k) = R.C.angle (S.eSort j)).card + 1 =
      multiplicity 𝒜 (R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort j))) : ℂ)) := by
  let θ := R.C.angle (S.eSort j)
  let v := R.Φ (R.C.param (Circle.exp θ) : ℂ)
  let F := Finset.univ.filter fun k : Fin n ↦ R.C.angle (S.eSort k) = θ
  let img : Finset (Set (ℙ ℝ (Fin 3 → ℝ))) :=
    F.image fun k ↦ (R.eL (S.eSort k).castSucc).val
  have hinj : Function.Injective (fun k : Fin n ↦ (R.eL (S.eSort k).castSucc).val) :=
    fun a b h ↦ S.eSort.injective (Fin.castSucc_injective _ (R.eL.injective (Subtype.ext h)))
  have hnotL₀ : L₀ ∉ img := by
    intro hmem
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hmem
    exact Fin.castSucc_ne_last (S.eSort k)
      (R.eL.injective (Subtype.ext (hk.trans (congrArg Subtype.val R.eL_last.symm))))
  have hset : {L ∈ 𝒜 | v ∈ L} = ↑(insert L₀ img) := by
    ext L
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_image, mem_insert_iff,
      mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, F, img]
    constructor
    · rintro ⟨hL, hvL⟩
      by_cases hEq : L = L₀
      · exact Or.inl hEq
      · right
        let a : Fin (n + 1) := R.eL.symm ⟨L, hL⟩
        have hMa : (R.eL a).val = L := congrArg Subtype.val (R.eL.apply_symm_apply ⟨L, hL⟩)
        have hne_last : a ≠ Fin.last n := fun h ↦ hEq (by rw [← hMa, h, R.eL_last])
        obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.mpr hne_last
        rw [← hm] at hMa
        refine ⟨S.eSort.symm m, ?_, by simpa using hMa⟩
        have hv_mem : R.C.MemVertex (.inr ⟨θ, S.eSort j, rfl⟩) m.castSucc :=
          (R.hinc _ _).mpr (by rw [R.Φ_eV_inr, hMa]; exact hvL)
        have hm_eq := (R.C.memVertex_inr_castSucc ⟨θ, S.eSort j, rfl⟩ m).mp hv_mem
        simpa [θ] using hm_eq
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨hL₀, R.Φ_param_mem _⟩
      · refine ⟨(R.eL _).property, ?_⟩
        have hm := (R.hinc (.inr ⟨θ, S.eSort j, rfl⟩) (S.eSort k).castSucc).mp
          ((R.C.memVertex_inr_castSucc _ _).mpr hk)
        rwa [R.Φ_eV_inr] at hm
  rw [multiplicity_def]
  change F.card + 1 = {L ∈ 𝒜 | v ∈ L}.ncard
  rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem hnotL₀,
    Finset.card_image_of_injective _ (fun a b h ↦ hinj h)]

/-- Construct `BadLinePair` for any two distinct BAD lines `L₁ ≠ L₂` meeting at an ordinary
vertex `q` in a non-near-pencil crossing pseudoline arrangement with `8 ≤ 𝒜.ncard`. -/
public theorem exists_badLinePair
    {𝒜 : Set (Set (ℙ ℝ (Fin 3 → ℝ)))}
    (hfin : 𝒜.Finite) (hcross : TopologicalSpace.IsCrossingPseudolineArrangement 𝒜)
    (hnotp : ¬ IsPencil 𝒜) (h8 : 8 ≤ 𝒜.ncard)
    (hnotnp : ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p < 𝒜.ncard - 1)
    {L₁ L₂ : Set (ℙ ℝ (Fin 3 → ℝ))} (hL₁ : L₁ ∈ 𝒜) (hL₂ : L₂ ∈ 𝒜) (hL_ne : L₁ ≠ L₂)
    {q : ℙ ℝ (Fin 3 → ℝ)} (hq_L₁ : q ∈ L₁) (hq_L₂ : q ∈ L₂)
    (hq_m2 : multiplicity 𝒜 q = 2)
    (ht2_1 : ordinaryCountOn 𝒜 L₁ = 2) (ha0_1 : apexTriangleCount 𝒜 L₁ = 0)
    (ht2_2 : ordinaryCountOn 𝒜 L₂ = 2) (ha0_2 : apexTriangleCount 𝒜 L₂ = 0) :
    Nonempty (BadLinePair (𝒜 := 𝒜) (L₁ := L₁) hL₂) := by
  have hq_vert : q ∈ vertices 𝒜 :=
    mem_vertices_iff.mpr ⟨L₁, hL₁, L₂, hL₂, hL_ne, hq_L₁, hq_L₂⟩
  have hq_ord1 : q ∈ ordinaryVerticesOn 𝒜 L₁ :=
    mem_ordinaryVerticesOn_iff.mpr ⟨hq_vert, hq_m2, hq_L₁⟩
  have hq_ord2 : q ∈ ordinaryVerticesOn 𝒜 L₂ :=
    mem_ordinaryVerticesOn_iff.mpr ⟨hq_vert, hq_m2, hq_L₂⟩
  have hno_apex_1 : ∀ F v, ¬ IsApexTriangle 𝒜 F v L₁ := fun F v hF ↦ by
    have hpos := (Set.ncard_pos (finite_apexTrianglesOn hfin hcross L₁)).mpr
      ⟨F, mem_apexTrianglesOn_iff.mpr ⟨v, hF⟩⟩
    rw [apexTriangleCount_def] at ha0_1; omega
  have hno_apex_2 : ∀ F v, ¬ IsApexTriangle 𝒜 F v L₂ := fun F v hF ↦ by
    have hpos := (Set.ncard_pos (finite_apexTrianglesOn hfin hcross L₂)).mpr
      ⟨F, mem_apexTrianglesOn_iff.mpr ⟨v, hF⟩⟩
    rw [apexTriangleCount_def] at ha0_2; omega
  -- Apply BAD-line structure theorem to `(L₂, q, L₁)` and `(L₁, q, L₂)`!
  obtain ⟨v_first, v_last, v_prev, v_next, a₁, a₃, c₁, c₃,
    hvf_ne_vl, _, _, hvf_L₁, hvl_L₁, hvf_m3, hvl_m3,
    hadj_L1_vf, hadj_L1_vl, _, hvp_ne_vn, hadj_L2_vp, hadj_L2_vn,
    ha1_A, ha3_A, hc1_A, hc3_A, ha1_ne2, ha1_ne1, ha3_ne2, ha3_ne1, ha13_ne,
    hc1_ne2, hc1_ne1, hc3_ne2, hc3_ne1, hc13_ne,
    hvf_a1, hvf_a3, hvl_c1, hvl_c3, hvp_a1, hvp_c1, hvn_a3, hvn_c3⟩ :=
    bad_line_adjacent_multiplicity_three hfin hcross hnotp hnotnp hL₂ ht2_2 ha0_2
      hq_ord2 hL₁ hL_ne hq_L₁
  obtain ⟨w_first, w_last, -, -, -, -, -, -,
    -, -, -, -, -, hwf_m3, hwl_m3, -, -, hadj_L2_exh, -⟩ :=
    bad_line_adjacent_multiplicity_three hfin hcross hnotp hnotnp hL₁ ht2_1 ha0_1
      hq_ord1 hL₂ hL_ne.symm hq_L₂
  have hvp_m3 : multiplicity 𝒜 v_prev = 3 := by
    rcases hadj_L2_exh v_prev hadj_L2_vp with rfl | rfl <;> assumption
  have hvn_m3 : multiplicity 𝒜 v_next = 3 := by
    rcases hadj_L2_exh v_next hadj_L2_vn with rfl | rfl <;> assumption
  -- Build crosscut realization `R₀` at `L₂`, locate wire `m₀` of `L₁`, rotate before `m₀`
  let n := 𝒜.ncard - 1
  have hn7 : 7 ≤ n := by dsimp [n]; omega
  obtain ⟨R₀⟩ := exists_antipodalCrosscutRealization_at hfin
    hcross.isTopologicalLineArrangement (by omega) hnotp L₂ hL₂
  have hex_m0 : ∃ m₀ : Fin n, (R₀.eL m₀.castSucc).val = L₁ := by
    let a : Fin (n + 1) := R₀.eL.symm ⟨L₁, hL₁⟩
    have hMa : (R₀.eL a).val = L₁ :=
      congrArg Subtype.val (R₀.eL.apply_symm_apply ⟨L₁, hL₁⟩)
    revert hMa
    refine Fin.lastCases (fun hMa ↦ False.elim (hL_ne (by rw [← hMa, R₀.eL_last])))
      (fun m hMa ↦ ⟨m, hMa⟩) a
  obtain ⟨m₀, hm₀_L1⟩ := hex_m0
  have hm₀_q : R₀.Φ (R₀.C.param (Circle.exp (R₀.C.angle m₀)) : ℂ) = q := by
    have hm := (R₀.hinc (.inr ⟨R₀.C.angle m₀, m₀, rfl⟩) m₀.castSucc).mp
      ((R₀.C.memVertex_inr_castSucc _ _).mpr rfl)
    rw [R₀.Φ_eV_inr, hm₀_L1] at hm
    obtain ⟨u, -, huniq⟩ :=
      isLineArrangement_iff.mp hcross.isLineArrangement L₁ hL₁ L₂ hL₂ hL_ne
    exact (huniq _ ⟨hm, R₀.Φ_param_mem _⟩).trans (huniq _ ⟨hq_L₁, hq_L₂⟩).symm
  have huniq_m0 : ∀ k, R₀.C.angle k = R₀.C.angle m₀ → k = m₀ :=
    (mem_ordinaryVerticesOn_iff_angle_unique R₀ m₀).mp (hm₀_q.symm ▸ hq_ord2)
  obtain ⟨φ, hφ_pi, hφ_av, hmin_m0'⟩ := R₀.exists_cut_before m₀
  have hmin_m0 : ∀ j : Fin n, j ≠ m₀ →
      (R₀.rotate φ hφ_pi hφ_av).C.angle m₀ < (R₀.rotate φ hφ_pi hφ_av).C.angle j :=
    fun j hj ↦ hmin_m0' j (fun h ↦ hj (huniq_m0 j h))
  let R := R₀.rotate φ hφ_pi hφ_av
  obtain ⟨S⟩ := R.C.exists_sweepWitness
  have hpos := numEvents_pos_of_not_isPencil_at hnotp (by omega : 2 ≤ n) R S
  -- Wire `0` = `m₀` (strictly smallest angle, line `L₁`, boundary point `q`)
  have h0_eq : S.eSort ⟨0, by omega⟩ = m₀ := by
    by_contra hne
    have hlt := hmin_m0 (S.eSort ⟨0, by omega⟩) hne
    have hle := S.angle_mono
      (show (⟨0, by omega⟩ : Fin n) ≤ S.eSort.symm m₀ from Nat.zero_le _)
    dsimp only at hle; rw [S.eSort.apply_symm_apply] at hle
    exact not_lt_of_ge hle hlt
  have hL1_wire : (R.eL (S.eSort ⟨0, by omega⟩).castSucc).val = L₁ := by
    rw [h0_eq, R₀.rotate_eL]; exact hm₀_L1
  have h0_min : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
      R.C.angle (S.eSort ⟨0, by omega⟩) < R.C.angle (S.eSort k) := fun k hk ↦
    h0_eq.symm ▸ hmin_m0 (S.eSort k) (fun h ↦ hk (S.eSort.injective (h.trans h0_eq.symm)))
  have hq_in_R :
      R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort ⟨0, by omega⟩))) : ℂ) = q := by
    have hm := (R.hinc
      (.inr ⟨R.C.angle (S.eSort ⟨0, by omega⟩), S.eSort ⟨0, by omega⟩, rfl⟩)
      (S.eSort ⟨0, by omega⟩).castSucc).mp ((R.C.memVertex_inr_castSucc _ _).mpr rfl)
    rw [R.Φ_eV_inr, hL1_wire] at hm
    obtain ⟨u, -, huniq⟩ :=
      isLineArrangement_iff.mp hcross.isLineArrangement L₁ hL₁ L₂ hL₂ hL_ne
    exact (huniq _ ⟨hm, R.Φ_param_mem _⟩).trans (huniq _ ⟨hq_L₁, hq_L₂⟩).symm
  -- Boundary vertices `v_prev, v_next` are the extreme angles `angle 1` and `angle (n - 1)`!
  let w0 : Fin n := ⟨0, by omega⟩
  let w1 : Fin n := ⟨1, by omega⟩
  let w2 : Fin n := ⟨2, by omega⟩
  let wn2 : Fin n := ⟨n - 2, by omega⟩
  let wn1 : Fin n := ⟨n - 1, by omega⟩
  have hbrack : ∀ k : Fin n, k = S.eSort w0 ∨
      R.C.angle k ∈ Icc (R.C.angle (S.eSort w1)) (R.C.angle (S.eSort wn1)) := by
    intro k
    let j := S.eSort.symm k
    by_cases hj : j = w0
    · left; rw [← hj]; simp [j]
    · right
      have h1 : w1 ≤ j := by
        have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        exact Fin.le_def.mpr (by dsimp [w1]; omega)
      have h2 : j ≤ wn1 := Fin.le_def.mpr (by have := j.isLt; dsimp [wn1]; omega)
      have hjk : R.C.angle (S.eSort j) = R.C.angle k := by simp [j]
      exact hjk ▸ ⟨S.angle_mono h1, S.angle_mono h2⟩
  have h01_lt : R.C.angle (S.eSort w0) < R.C.angle (S.eSort w1) :=
    h0_min w1 (by intro h; have := congrArg Fin.val h; dsimp [w0, w1] at this; omega)
  have hvp_pair :=
    mem_pair_of_isLineAdjacent_at_boundary R h01_lt hbrack (hq_in_R.symm ▸ hadj_L2_vp)
  have hvn_pair :=
    mem_pair_of_isLineAdjacent_at_boundary R h01_lt hbrack (hq_in_R.symm ▸ hadj_L2_vn)
  have h1_m3 :
      multiplicity 𝒜 (R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort w1))) : ℂ)) = 3 ∧
      multiplicity 𝒜 (R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort wn1))) : ℂ)) = 3 := by
    rcases hvp_pair with hp1 | hp2 <;> rcases hvn_pair with hn1 | hn2
    · exact False.elim (hvp_ne_vn (hp1.trans hn1.symm))
    · exact ⟨hp1 ▸ hvp_m3, hn2 ▸ hvn_m3⟩
    · exact ⟨hn1 ▸ hvn_m3, hp2 ▸ hvp_m3⟩
    · exact False.elim (hvp_ne_vn (hp2.trans hn2.symm))
  have hc1_eq2 : (Finset.univ.filter fun k : Fin n ↦
      R.C.angle (S.eSort k) = R.C.angle (S.eSort w1)).card = 2 := by
    have h : (Finset.univ.filter fun k : Fin n ↦
        R.C.angle (S.eSort k) = R.C.angle (S.eSort w1)).card + 1 =
        multiplicity 𝒜 (R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort w1))) : ℂ)) :=
      card_angle_eq_of_boundary_mult R S w1
    rw [h1_m3.1] at h; omega
  have hcn1_eq2 : (Finset.univ.filter fun k : Fin n ↦
      R.C.angle (S.eSort k) = R.C.angle (S.eSort wn1)).card = 2 := by
    have h : (Finset.univ.filter fun k : Fin n ↦
        R.C.angle (S.eSort k) = R.C.angle (S.eSort wn1)).card + 1 =
        multiplicity 𝒜 (R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort wn1))) : ℂ)) :=
      card_angle_eq_of_boundary_mult R S wn1
    rw [h1_m3.2] at h; omega
  -- Deduce `angle 1 = angle 2 < angle k < angle (n - 2) = angle (n - 1)` for `3 ≤ k ≤ n - 3`!
  have h12_eq : R.C.angle (S.eSort w1) = R.C.angle (S.eSort w2) := by
    have hgt1 : 1 < (Finset.univ.filter fun k : Fin n ↦
        R.C.angle (S.eSort k) = R.C.angle (S.eSort w1)).card := by omega
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hgt1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    obtain ⟨k, hk, hk_gt⟩ :
        ∃ k : Fin n, R.C.angle (S.eSort k) = R.C.angle (S.eSort w1) ∧ w2 ≤ k := by
      by_cases h1 : k₁ = w1
      · refine ⟨k₂, hk₂, ?_⟩
        have h0 : k₂ ≠ w0 := fun h ↦ h01_lt.ne (h ▸ hk₂)
        have h1' : k₂ ≠ w1 := fun h ↦ hne (h1.trans h.symm)
        have : k₂.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have : k₂.val ≠ 1 := fun h ↦ h1' (Fin.ext h)
        exact Fin.le_def.mpr (by dsimp [w2]; omega)
      · refine ⟨k₁, hk₁, ?_⟩
        have h0 : k₁ ≠ w0 := fun h ↦ h01_lt.ne (h ▸ hk₁)
        have : k₁.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have : k₁.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        exact Fin.le_def.mpr (by dsimp [w2]; omega)
    exact le_antisymm (S.angle_mono (Fin.le_def.mpr (by dsimp [w1, w2]; omega)))
      (hk ▸ S.angle_mono hk_gt)
  have h2_lt_D : ∀ k : Fin n, 3 ≤ k.val → R.C.angle (S.eSort w2) < R.C.angle (S.eSort k) := by
    intro k hk3
    refine lt_of_le_of_ne (S.angle_mono (Fin.le_def.mpr (by dsimp [w2]; omega))) fun hEq ↦ ?_
    have hsub : ({w1, w2, k} : Finset (Fin n)) ⊆
        Finset.univ.filter fun j : Fin n ↦ R.C.angle (S.eSort j) = R.C.angle (S.eSort w1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl | rfl
      · rfl
      · exact h12_eq.symm
      · exact hEq.symm.trans h12_eq.symm
    have hcard : ({w1, w2, k} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h; have := congrArg Fin.val h; dsimp [w2] at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [w1, w2] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp [w1] at this; omega⟩
    have := Finset.card_le_card hsub; omega
  have hn2_n1_eq : R.C.angle (S.eSort wn2) = R.C.angle (S.eSort wn1) := by
    have hgt1 : 1 < (Finset.univ.filter fun k : Fin n ↦
        R.C.angle (S.eSort k) = R.C.angle (S.eSort wn1)).card := by omega
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hgt1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    obtain ⟨k, hk, hk_le⟩ :
        ∃ k : Fin n, R.C.angle (S.eSort k) = R.C.angle (S.eSort wn1) ∧ k ≤ wn2 := by
      by_cases h1 : k₁ = wn1
      · refine ⟨k₂, hk₂, ?_⟩
        have h1' : k₂ ≠ wn1 := fun h ↦ hne (h1.trans h.symm)
        have : k₂.val ≠ n - 1 := fun h ↦ h1' (Fin.ext h)
        have := k₂.isLt
        exact Fin.le_def.mpr (by dsimp [wn2]; omega)
      · refine ⟨k₁, hk₁, ?_⟩
        have : k₁.val ≠ n - 1 := fun h ↦ h1 (Fin.ext h)
        have := k₁.isLt
        exact Fin.le_def.mpr (by dsimp [wn2]; omega)
    exact le_antisymm (S.angle_mono (Fin.le_def.mpr (by dsimp [wn2, wn1]; omega)))
      (hk ▸ S.angle_mono hk_le)
  have hD_lt_n2 : ∀ k : Fin n, k.val ≤ n - 3 →
      R.C.angle (S.eSort k) < R.C.angle (S.eSort wn2) := by
    intro k hk3
    refine lt_of_le_of_ne (S.angle_mono (Fin.le_def.mpr (by dsimp [wn2]; omega))) fun hEq ↦ ?_
    have hsub : ({k, wn2, wn1} : Finset (Fin n)) ⊆
        Finset.univ.filter fun j : Fin n ↦ R.C.angle (S.eSort j) = R.C.angle (S.eSort wn1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl | rfl
      · exact hEq.trans hn2_n1_eq
      · exact hn2_n1_eq
      · rfl
    have hcard : ({k, wn2, wn1} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h; have := congrArg Fin.val h; dsimp [wn2, wn1] at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [wn2] at this; omega,
          fun h ↦ by have := congrArg Fin.val h; dsimp [wn1] at this; omega⟩
    have := Finset.card_le_card hsub; omega
  -- Define crossing times `t0 k hk` with wire `0`
  have hcross0 : ∀ (k : Fin n) (hk : k ≠ w0),
      ∃! t : Fin S.W.numEvents, S.W.inEvent t w0 ∧ S.W.inEvent t k := fun k hk ↦
    S.W.existsUnique_crossing w0 k (fun h ↦ (h0_min k hk).ne ((S.slope_eq_iff w0 k).mp h))
  let t0 : ∀ (k : Fin n), k ≠ w0 → Fin S.W.numEvents := fun k hk ↦ (hcross0 k hk).choose
  have ht0_in0 : ∀ (k : Fin n) (hk : k ≠ w0), S.W.inEvent (t0 k hk) w0 :=
    fun k hk ↦ (hcross0 k hk).choose_spec.1.1
  have ht0_ink : ∀ (k : Fin n) (hk : k ≠ w0), S.W.inEvent (t0 k hk) k :=
    fun k hk ↦ (hcross0 k hk).choose_spec.1.2
  have ht0_uniq : ∀ (k : Fin n) (hk : k ≠ w0) (t : Fin S.W.numEvents),
      S.W.inEvent t w0 → S.W.inEvent t k → t = t0 k hk :=
    fun k hk t h0 hk' ↦ (hcross0 k hk).choose_spec.2 t ⟨h0, hk'⟩
  -- Min and max event on wire `0`
  let ev0 : Finset (Fin S.W.numEvents) := Finset.univ.filter fun t ↦
    S.W.leftIdx t ≤ (S.W.permAt t.val w0).val ∧ (S.W.permAt t.val w0).val ≤ S.W.rightIdx t
  have hmem_ev0 : ∀ t : Fin S.W.numEvents, t ∈ ev0 ↔ S.W.inEvent t w0 := fun t ↦ by
    simp only [ev0, Finset.mem_filter, Finset.mem_univ, true_and, WiringDiagram.inEvent_iff]
  have hw1_ne0' : w1 ≠ w0 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [w0, w1] at hv; omega
  have hev0_ne : ev0.Nonempty := ⟨t0 w1 hw1_ne0', (hmem_ev0 _).mpr (ht0_in0 w1 hw1_ne0')⟩
  let tMin : Fin S.W.numEvents := ev0.min' hev0_ne
  let tMax : Fin S.W.numEvents := ev0.max' hev0_ne
  have htmin_in0 : S.W.inEvent tMin w0 := (hmem_ev0 tMin).mp (Finset.min'_mem ev0 hev0_ne)
  have htmax_in0 : S.W.inEvent tMax w0 := (hmem_ev0 tMax).mp (Finset.max'_mem ev0 hev0_ne)
  have htmin_le : ∀ t : Fin S.W.numEvents, S.W.inEvent t w0 → tMin ≤ t := fun t ht ↦
    Finset.min'_le ev0 t ((hmem_ev0 t).mpr ht)
  have hle_tmax : ∀ t : Fin S.W.numEvents, S.W.inEvent t w0 → t ≤ tMax := fun t ht ↦
    Finset.le_max' ev0 t ((hmem_ev0 t).mpr ht)
  -- `{v_first, v_last} = {R.Φ (S.evtVert tMin), R.Φ (S.evtVert tMax)}`
  obtain ⟨smin, hsmin_Ioo, hsmin_eq⟩ := (S.inEvent_iff tMin w0).mp htmin_in0
  obtain ⟨smax, hsmax_Ioo, hsmax_eq⟩ := (S.inEvent_iff tMax w0).mp htmax_in0
  have hverts_w0 : ∀ s ∈ Ioo (0 : I) 1, R.Φ (R.C.arc (S.eSort w0) s) ∈ vertices 𝒜 →
      s ∈ Icc smin smax := by
    intro s hs hv
    let v : ↥(vertices 𝒜) := ⟨R.Φ (R.C.arc (S.eSort w0) s), hv⟩
    have haff : R.C.arc (S.eSort w0) s ∈ R.C.affineVertices := by
      rcases h : R.eV.symm v with z | θ
      · have hz_eq : R.Φ z.val = R.Φ (R.C.arc (S.eSort w0) s) := by
          rw [← R.Φ_eV_inl z, ← h]; exact congrArg Subtype.val (R.eV.apply_symm_apply v)
        exact (R.Φ_bij_inside.injOn (R.C.affineVertices_subset_jordanInside z.property)
          (R.C.arc_interior _ s hs) hz_eq) ▸ z.property
      · exfalso
        have hv_eq := congrArg Subtype.val (R.eV.apply_symm_apply v)
        rw [h, R.Φ_eV_inr] at hv_eq
        change R.Φ (R.C.param (Circle.exp θ.val) : ℂ) = R.Φ (R.C.arc (S.eSort w0) s) at hv_eq
        exact R.Φ_bij_inside.mapsTo (R.C.arc_interior _ s hs) (hv_eq ▸ R.Φ_param_mem _)
    obtain ⟨t', ht'⟩ := S.evtVert_surj _ haff
    have ht'_0 : S.W.inEvent t' w0 := (S.inEvent_iff t' w0).mpr (ht'.symm ▸ ⟨s, hs, rfl⟩)
    constructor
    · rcases eq_or_lt_of_le (htmin_le t' ht'_0) with rfl | hgt
      · exact (R.C.arc_injective _ (hsmin_eq.trans ht')).le
      · exact (S.param_lt_of_lt w0 hgt htmin_in0 ht'_0 hsmin_eq ht'.symm).le
    · rcases eq_or_lt_of_le (hle_tmax t' ht'_0) with rfl | hlt
      · exact (R.C.arc_injective _ (ht'.symm.trans hsmax_eq.symm)).le
      · exact (S.param_lt_of_lt w0 hlt ht'_0 htmax_in0 ht'.symm hsmax_eq).le
  have hvf_pair : v_first = R.Φ (S.evtVert tMin) ∨ v_first = R.Φ (S.evtVert tMax) := by
    have h := mem_pair_of_isLineAdjacent_at_arc hcross.isLineArrangement R (S.eSort w0)
      hsmin_Ioo hsmax_Ioo (hsmin_eq.symm ▸ mem_vertices_evtVert R S tMin)
      (hsmax_eq.symm ▸ mem_vertices_evtVert R S tMax) hverts_w0
      (by rw [hL1_wire, hq_in_R]; exact hadj_L1_vf)
    rwa [hsmin_eq, hsmax_eq] at h
  have hvl_pair : v_last = R.Φ (S.evtVert tMin) ∨ v_last = R.Φ (S.evtVert tMax) := by
    have h := mem_pair_of_isLineAdjacent_at_arc hcross.isLineArrangement R (S.eSort w0)
      hsmin_Ioo hsmax_Ioo (hsmin_eq.symm ▸ mem_vertices_evtVert R S tMin)
      (hsmax_eq.symm ▸ mem_vertices_evtVert R S tMax) hverts_w0
      (by rw [hL1_wire, hq_in_R]; exact hadj_L1_vl)
    rwa [hsmin_eq, hsmax_eq] at h
  -- Helpers mapping lines to wires and incidences to events / boundary angles
  have hwire_of_line : ∀ {L : Set (ℙ ℝ (Fin 3 → ℝ))}, L ∈ 𝒜 → L ≠ L₂ →
      ∃ k : Fin n, (R.eL (S.eSort k).castSucc).val = L := fun {L} hLA hLne ↦ by
    let a : Fin (n + 1) := R.eL.symm ⟨L, hLA⟩
    have hMa : (R.eL a).val = L := congrArg Subtype.val (R.eL.apply_symm_apply ⟨L, hLA⟩)
    have hne_last : a ≠ Fin.last n := fun h ↦ hLne (by rw [← hMa, h, R.eL_last])
    obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.mpr hne_last
    rw [← hm] at hMa
    exact ⟨S.eSort.symm m, by simpa using hMa⟩
  have hwire_in_evt : ∀ {k : Fin n} {t : Fin S.W.numEvents},
      R.Φ (S.evtVert t) ∈ (R.eL (S.eSort k).castSucc).val →
      S.W.inEvent t k := fun {k t} hmem ↦
    (S.inEvent_iff t k).mpr ((R.Φ_arc_char (S.eSort k) _).mpr
      ⟨R.C.affineVertices_subset_jordanInside (S.evtVert_mem t), hmem⟩)
  have hwire_angle_of_bnd : ∀ {k j : Fin n},
      R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort j))) : ℂ) ∈
        (R.eL (S.eSort k).castSucc).val →
      R.C.angle (S.eSort k) = R.C.angle (S.eSort j) := fun {k j} hmem ↦ by
    have hm := (R.hinc (.inr ⟨R.C.angle (S.eSort j), S.eSort j, rfl⟩) (S.eSort k).castSucc).mpr
      (by rwa [R.Φ_eV_inr])
    exact (R.C.memVertex_inr_castSucc _ _).mp hm
  -- Find wires of `a₁, c₁, a₃, c₃`
  obtain ⟨ka1, hka1⟩ := hwire_of_line ha1_A ha1_ne2
  obtain ⟨kc1, hkc1⟩ := hwire_of_line hc1_A hc1_ne2
  obtain ⟨ka3, hka3⟩ := hwire_of_line ha3_A ha3_ne2
  obtain ⟨kc3, hkc3⟩ := hwire_of_line hc3_A hc3_ne2
  have hka1_ne0 : ka1 ≠ w0 := fun h ↦ ha1_ne1 (by rw [← hka1, h, hL1_wire])
  have hkc1_ne0 : kc1 ≠ w0 := fun h ↦ hc1_ne1 (by rw [← hkc1, h, hL1_wire])
  have hka3_ne0 : ka3 ≠ w0 := fun h ↦ ha3_ne1 (by rw [← hka3, h, hL1_wire])
  have hkc3_ne0 : kc3 ≠ w0 := fun h ↦ hc3_ne1 (by rw [← hkc3, h, hL1_wire])
  have hk_ne_of_L : ∀ {i j : Fin n} {A B : Set (ℙ ℝ (Fin 3 → ℝ))},
      (R.eL (S.eSort i).castSucc).val = A → (R.eL (S.eSort j).castSucc).val = B →
      A ≠ B → i ≠ j :=
    fun hA hB hne h ↦ hne (by rw [← hA, ← hB, h])
  have hpair_eq_12 : ∀ {i j : Fin n}, i ≠ j →
      R.C.angle (S.eSort i) = R.C.angle (S.eSort w1) →
      R.C.angle (S.eSort j) = R.C.angle (S.eSort w1) →
      (i = w1 ∧ j = w2) ∨ (i = w2 ∧ j = w1) := by
    intro i j hne hi hj
    have hmem : ∀ u : Fin n,
        R.C.angle (S.eSort u) = R.C.angle (S.eSort w1) → u = w1 ∨ u = w2 := by
      intro u hu
      have h0 : u ≠ w0 := fun h ↦ h01_lt.ne (h ▸ hu)
      have hlt3 : u.val < 3 := by
        by_contra hge
        exact (h2_lt_D u (by omega)).ne' (hu.trans h12_eq)
      have : u.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have : u.val = 1 ∨ u.val = 2 := by omega
      rcases this with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
    rcases hmem i hi with rfl | rfl <;> rcases hmem j hj with rfl | rfl
    · exact False.elim (hne rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hne rfl)
  have hpair_eq_n2n1 : ∀ {i j : Fin n}, i ≠ j →
      R.C.angle (S.eSort i) = R.C.angle (S.eSort wn1) →
      R.C.angle (S.eSort j) = R.C.angle (S.eSort wn1) →
      (i = wn2 ∧ j = wn1) ∨ (i = wn1 ∧ j = wn2) := by
    intro i j hne hi hj
    have hmem : ∀ u : Fin n, R.C.angle (S.eSort u) = R.C.angle (S.eSort wn1) →
        u = wn2 ∨ u = wn1 := by
      intro u hu
      have hgt : n - 3 < u.val := by
        by_contra hle
        exact (hD_lt_n2 u (by omega)).ne (hu.trans hn2_n1_eq.symm)
      have := u.isLt
      have : u.val = n - 2 ∨ u.val = n - 1 := by omega
      rcases this with h1 | h2
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h2)
    rcases hmem i hi with rfl | rfl <;> rcases hmem j hj with rfl | rfl
    · exact False.elim (hne rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hne rfl)
  -- `a₁ ≠ c₁` and `a₃ ≠ c₃` since `v_first ≠ v_last` both lie on `L₁`.
  have hne_of_fl : ∀ {A C : Set (ℙ ℝ (Fin 3 → ℝ))}, A ∈ 𝒜 → A ≠ L₁ →
      v_first ∈ A → v_last ∈ C → A ≠ C := fun {A C} hAA hAne hv1 hv2 hEq ↦ by
    obtain ⟨u, -, huniq⟩ :=
      isLineArrangement_iff.mp hcross.isLineArrangement A hAA L₁ hL₁ hAne
    exact hvf_ne_vl ((huniq _ ⟨hv1, hvf_L₁⟩).trans (huniq _ ⟨hEq ▸ hv2, hvl_L₁⟩).symm)
  have ha1_ne_c1 : a₁ ≠ c₁ := hne_of_fl ha1_A ha1_ne1 hvf_a1 hvl_c1
  have ha3_ne_c3 : a₃ ≠ c₃ := hne_of_fl ha3_A ha3_ne1 hvf_a3 hvl_c3
  have hts_pair : ∀ {A C : Set (ℙ ℝ (Fin 3 → ℝ))} {kA kC : Fin n}
      (hkA0 : kA ≠ w0) (hkC0 : kC ≠ w0),
      (R.eL (S.eSort kA).castSucc).val = A → (R.eL (S.eSort kC).castSucc).val = C →
      v_first ∈ A → v_last ∈ C →
      (t0 kA hkA0 = tMin ∧ t0 kC hkC0 = tMax) ∨
        (t0 kA hkA0 = tMax ∧ t0 kC hkC0 = tMin) := by
    intro A C kA kC hkA0 hkC0 hkA hkC hv1 hv2
    rcases hvf_pair with hf1 | hf2 <;> rcases hvl_pair with hl1 | hl2
    · exact False.elim (hvf_ne_vl (hf1.trans hl1.symm))
    · exact Or.inl ⟨
        (ht0_uniq kA hkA0 tMin htmin_in0 (hwire_in_evt (hkA.symm ▸ hf1 ▸ hv1))).symm,
        (ht0_uniq kC hkC0 tMax htmax_in0 (hwire_in_evt (hkC.symm ▸ hl2 ▸ hv2))).symm⟩
    · exact Or.inr ⟨
        (ht0_uniq kA hkA0 tMax htmax_in0 (hwire_in_evt (hkA.symm ▸ hf2 ▸ hv1))).symm,
        (ht0_uniq kC hkC0 tMin htmin_in0 (hwire_in_evt (hkC.symm ▸ hl1 ▸ hv2))).symm⟩
    · exact False.elim (hvf_ne_vl (hf2.trans hl2.symm))
  have hts_a1c1 := hts_pair hka1_ne0 hkc1_ne0 hka1 hkc1 hvf_a1 hvl_c1
  have hts_a3c3 := hts_pair hka3_ne0 hkc3_ne0 hka3 hkc3 hvf_a3 hvl_c3
  have hw1_ne0 : w1 ≠ w0 := fun h ↦ by have := congrArg Fin.val h; dsimp [w0, w1] at this; omega
  have hw2_ne0 : w2 ≠ w0 := fun h ↦ by have := congrArg Fin.val h; dsimp [w0, w2] at this; omega
  have hwn2_ne0 : wn2 ≠ w0 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [w0, wn2] at this; omega
  have hwn1_ne0 : wn1 ≠ w0 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [w0, wn1] at this; omega
  have ht1_lt_t2 : t0 w1 hw1_ne0 < t0 w2 hw2_ne0 :=
    crossing_lt_of_parallel S.W
      (Fin.lt_def.mpr (by dsimp [w0, w1]; omega)) (Fin.lt_def.mpr (by dsimp [w1, w2]; omega))
      (fun h ↦ h01_lt.ne ((S.slope_eq_iff w0 w1).mp h))
      ((S.slope_eq_iff w1 w2).mpr h12_eq)
      ⟨ht0_in0 w1 hw1_ne0, ht0_ink w1 hw1_ne0⟩ ⟨ht0_in0 w2 hw2_ne0, ht0_ink w2 hw2_ne0⟩
  have htn2_lt_tn1 : t0 wn2 hwn2_ne0 < t0 wn1 hwn1_ne0 :=
    crossing_lt_of_parallel S.W
      (Fin.lt_def.mpr (by dsimp [w0, wn2]; omega)) (Fin.lt_def.mpr (by dsimp [wn2, wn1]; omega))
      (fun h ↦ (h0_min wn2 hwn2_ne0).ne ((S.slope_eq_iff w0 wn2).mp h))
      ((S.slope_eq_iff wn2 wn1).mpr hn2_n1_eq)
      ⟨ht0_in0 wn2 hwn2_ne0, ht0_ink wn2 hwn2_ne0⟩ ⟨ht0_in0 wn1 hwn1_ne0, ht0_ink wn1 hwn1_ne0⟩
  have hassign : (tMin = t0 w1 hw1_ne0 ∧ tMax = t0 w2 hw2_ne0) ∧
      (tMin = t0 wn2 hwn2_ne0 ∧ tMax = t0 wn1 hwn1_ne0) := by
    have hmatch : ∀ {a b i j : Fin n} (ha : a ≠ w0) (hb : b ≠ w0) (hi : i ≠ w0) (hj : j ≠ w0),
        t0 a ha < t0 b hb →
        ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) →
        ((t0 i hi = tMin ∧ t0 j hj = tMax) ∨ (t0 i hi = tMax ∧ t0 j hj = tMin)) →
        tMin = t0 a ha ∧ tMax = t0 b hb := by
      rintro a b i j ha hb hi hj hab (⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · subst hi_eq hj_eq; exact ⟨h1.symm, h2.symm⟩
      · subst hi_eq hj_eq
        exact False.elim (not_lt.mpr (htmin_le _ (ht0_in0 _ ha)) (h2 ▸ hab))
      · subst hi_eq hj_eq
        exact False.elim (not_lt.mpr (htmin_le _ (ht0_in0 _ ha)) (h1 ▸ hab))
      · subst hi_eq hj_eq; exact ⟨h2.symm, h1.symm⟩
    rcases hvp_pair with hp1 | hp2 <;> rcases hvn_pair with hn1 | hn2
    · exact False.elim (hvp_ne_vn (hp1.trans hn1.symm))
    · exact ⟨hmatch hw1_ne0 hw2_ne0 hka1_ne0 hkc1_ne0 ht1_lt_t2
          (hpair_eq_12 (hk_ne_of_L hka1 hkc1 ha1_ne_c1)
            (hwire_angle_of_bnd (hka1.symm ▸ hp1 ▸ hvp_a1))
            (hwire_angle_of_bnd (hkc1.symm ▸ hp1 ▸ hvp_c1))) hts_a1c1,
        hmatch hwn2_ne0 hwn1_ne0 hka3_ne0 hkc3_ne0 htn2_lt_tn1
          (hpair_eq_n2n1 (hk_ne_of_L hka3 hkc3 ha3_ne_c3)
            (hwire_angle_of_bnd (hka3.symm ▸ hn2 ▸ hvn_a3))
            (hwire_angle_of_bnd (hkc3.symm ▸ hn2 ▸ hvn_c3))) hts_a3c3⟩
    · exact ⟨hmatch hw1_ne0 hw2_ne0 hka3_ne0 hkc3_ne0 ht1_lt_t2
          (hpair_eq_12 (hk_ne_of_L hka3 hkc3 ha3_ne_c3)
            (hwire_angle_of_bnd (hka3.symm ▸ hn1 ▸ hvn_a3))
            (hwire_angle_of_bnd (hkc3.symm ▸ hn1 ▸ hvn_c3))) hts_a3c3,
        hmatch hwn2_ne0 hwn1_ne0 hka1_ne0 hkc1_ne0 htn2_lt_tn1
          (hpair_eq_n2n1 (hk_ne_of_L hka1 hkc1 ha1_ne_c1)
            (hwire_angle_of_bnd (hka1.symm ▸ hp2 ▸ hvp_a1))
            (hwire_angle_of_bnd (hkc1.symm ▸ hp2 ▸ hvp_c1))) hts_a1c1⟩
    · exact False.elim (hvp_ne_vn (hp2.trans hn2.symm))
  -- Event sizes of `tMin` and `tMax` are both 3
  have htmin_m3 : multiplicity 𝒜 (R.Φ (S.evtVert tMin)) = 3 ∧
      multiplicity 𝒜 (R.Φ (S.evtVert tMax)) = 3 := by
    rcases hvf_pair with hf1 | hf2 <;> rcases hvl_pair with hl1 | hl2
    · exact False.elim (hvf_ne_vl (hf1.trans hl1.symm))
    · exact ⟨hf1 ▸ hvf_m3, hl2 ▸ hvl_m3⟩
    · exact ⟨hl1 ▸ hvl_m3, hf2 ▸ hvf_m3⟩
    · exact False.elim (hvf_ne_vl (hf2.trans hl2.symm))
  have htmin_sz3 : S.W.rightIdx tMin = S.W.leftIdx tMin + 2 := by
    have := multiplicity_affine_eq_event_size R S tMin; rw [htmin_m3.1] at this; omega
  have htmax_sz3 : S.W.rightIdx tMax = S.W.leftIdx tMax + 2 := by
    have := multiplicity_affine_eq_event_size R S tMax; rw [htmin_m3.2] at this; omega
  have hnot4 : ∀ (t : Fin S.W.numEvents) (u₁ u₂ u₃ u₄ : Fin n),
      S.W.rightIdx t = S.W.leftIdx t + 2 →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₁ ≠ u₄ → u₂ ≠ u₃ → u₂ ≠ u₄ → u₃ ≠ u₄ →
      S.W.inEvent t u₁ → S.W.inEvent t u₂ →
      S.W.inEvent t u₃ → S.W.inEvent t u₄ → False := by
    intro t u₁ u₂ u₃ u₄ hsz h12 h13 h14 h23 h24 h34 hu1 hu2 hu3 hu4
    let S4 : Finset (Fin n) := {u₁, u₂, u₃, u₄}
    have hsub : S4.image (fun u ↦ (S.W.permAt t.val u).val) ⊆
        Finset.Icc (S.W.leftIdx t) (S.W.rightIdx t) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu
      refine Finset.mem_Icc.mpr ((S.W.inEvent_iff t u).mp ?_)
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hinj : Function.Injective (fun u : Fin n ↦ (S.W.permAt t.val u).val) :=
      fun a b h ↦ (S.W.permAt t.val).injective (Fin.ext h)
    have hc4 : S4.card = 4 := by
      simp only [S4]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h34]
      · simp [h23, h24]
      · simp [h12, h13, h14]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, hc4, Nat.card_Icc] at hle; omega
  have ht_min_lt_D : ∀ (k : Fin n) (hk : 3 ≤ k.val ∧ k.val ≤ n - 3),
      tMin < t0 k (by intro h; have := congrArg Fin.val h; dsimp [w0] at this; omega) ∧
        t0 k (by intro h; have := congrArg Fin.val h; dsimp [w0] at this; omega) < tMax := by
    intro k hk
    have hk0 : k ≠ w0 := fun h ↦ by have := congrArg Fin.val h; dsimp [w0] at this; omega
    refine ⟨lt_of_le_of_ne (htmin_le _ (ht0_in0 k hk0)) fun hEq ↦
        hnot4 tMin w0 w1 k wn2 htmin_sz3 hw1_ne0.symm hk0.symm hwn2_ne0.symm
          (by intro h; have := congrArg Fin.val h; dsimp [w1] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [w1, wn2] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [wn2] at this; omega)
          htmin_in0 (hassign.1.1 ▸ ht0_ink w1 hw1_ne0) (hEq ▸ ht0_ink k hk0)
          (hassign.2.1 ▸ ht0_ink wn2 hwn2_ne0),
      lt_of_le_of_ne (hle_tmax _ (ht0_in0 k hk0)) fun hEq ↦
        hnot4 tMax w0 w2 k wn1 htmax_sz3 hw2_ne0.symm hk0.symm hwn1_ne0.symm
          (by intro h; have := congrArg Fin.val h; dsimp [w2] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [w2, wn1] at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp [wn1] at this; omega)
          htmax_in0 (hassign.1.2 ▸ ht0_ink w2 hw2_ne0) (hEq ▸ ht0_ink k hk0)
          (hassign.2.2 ▸ ht0_ink wn1 hwn1_ne0)⟩
  -- Exact slots `[0, 2]` for `tMin` and `[n - 3, n - 1]` for `tMax`
  have ht_min_slots : S.W.leftIdx tMin = 0 ∧ S.W.rightIdx tMin = 2 := by
    have h0_slot : (S.W.permAt tMin.val w0).val = 0 := by
      by_contra hne
      let u := (S.W.permAt tMin.val).symm ⟨0, by omega⟩
      have hu_lt : S.W.permAt tMin.val u < S.W.permAt tMin.val w0 :=
        Fin.lt_def.mpr (by simp only [u, Equiv.apply_symm_apply]; omega)
      have hu0 : u ≠ w0 := fun h ↦ lt_irrefl _ (h ▸ hu_lt)
      have h0u := permAt_lt_before_of_crossing S.W
        (Fin.lt_def.mpr (by have : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h); dsimp [w0]; omega))
        (fun h ↦ (h0_min u hu0).ne ((S.slope_eq_iff w0 u).mp h))
        (ht0_in0 u hu0) (ht0_ink u hu0) (htmin_le _ (ht0_in0 u hu0))
      exact lt_asymm hu_lt h0u
    have h0 := (S.W.inEvent_iff tMin w0).mp htmin_in0
    omega
  have ht_max_slots : S.W.leftIdx tMax = n - 3 ∧ S.W.rightIdx tMax = n - 1 := by
    have h0_after : (S.W.permAt (tMax.val + 1) w0).val = n - 1 := by
      by_contra hne
      have hlt : (S.W.permAt (tMax.val + 1) w0).val < n - 1 := by
        have := (S.W.permAt (tMax.val + 1) w0).isLt; omega
      let u := (S.W.permAt (tMax.val + 1)).symm ⟨n - 1, by omega⟩
      have hu_gt : S.W.permAt (tMax.val + 1) w0 < S.W.permAt (tMax.val + 1) u :=
        Fin.lt_def.mpr (by simp only [u, Equiv.apply_symm_apply]; omega)
      have hu0 : u ≠ w0 := fun h ↦ lt_irrefl _ (h ▸ hu_gt)
      have hle : t0 u hu0 ≤ tMax := hle_tmax _ (ht0_in0 u hu0)
      have hu0_lt := permAt_gt_after_of_crossing S.W
        (Fin.lt_def.mpr (by have : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h); dsimp [w0]; omega))
        (fun h ↦ (h0_min u hu0).ne ((S.slope_eq_iff w0 u).mp h))
        (ht0_in0 u hu0) (ht0_ink u hu0) (Nat.lt_succ_of_le hle) (Nat.succ_le_of_lt tMax.isLt)
      exact lt_asymm hu_gt hu0_lt
    have h0_left : (S.W.permAt tMax.val w0).val = S.W.leftIdx tMax := by
      have h0 := (S.W.inEvent_iff tMax w0).mp htmax_in0
      by_contra hne
      have hgt : S.W.leftIdx tMax < (S.W.permAt tMax.val w0).val := by omega
      let u := (S.W.permAt tMax.val).symm
        ⟨S.W.leftIdx tMax, lt_trans (S.W.lt_idx tMax) (S.W.rightIdx_lt tMax)⟩
      have hu_in : S.W.inEvent tMax u := by
        rw [WiringDiagram.inEvent_iff, Equiv.apply_symm_apply]
        dsimp; have := S.W.lt_idx tMax; omega
      have hu_lt : S.W.permAt tMax.val u < S.W.permAt tMax.val w0 :=
        Fin.lt_def.mpr (by simp only [u, Equiv.apply_symm_apply]; exact hgt)
      have hu0 : u ≠ w0 := fun h ↦ lt_irrefl _ (h ▸ hu_lt)
      exact lt_asymm (h0_min u hu0) (angle_lt_of_inEvent_lt S hu_in htmax_in0 hu_lt)
    have hstep := S.W.permAt_succ_val_of_inEvent htmax_in0
    omega
  -- Helper: if `S` has card 2 and contains `q`, any two elements of `S \ {q}` are equal
  have huniq_other : ∀ {S₀ : Set (ℙ ℝ (Fin 3 → ℝ))} {x y : ℙ ℝ (Fin 3 → ℝ)},
      S₀.ncard = 2 → q ∈ S₀ → x ∈ S₀ \ {q} → y ∈ S₀ \ {q} → x = y := by
    intro S₀ x y hcard hqS hx hy
    obtain ⟨p₁, p₂, _, hp⟩ := Set.ncard_eq_two.mp hcard
    rw [hp] at hqS hx hy
    rcases hqS with rfl | rfl
    · rcases hx.1 with rfl | rfl
      · exact False.elim (hx.2 rfl)
      · rcases hy.1 with rfl | rfl
        · exact False.elim (hy.2 rfl)
        · rfl
    · rcases hx.1 with rfl | rfl
      · rcases hy.1 with rfl | rfl
        · rfl
        · exact False.elim (hy.2 rfl)
      · exact False.elim (hx.2 rfl)
  -- Unique singleton fiber for `t0` (`L₁`) and for `angle` (`L₂`)
  let D := {k : Fin n // 3 ≤ k.val ∧ k.val ≤ n - 3}
  let hd0 : ∀ d : D, d.val ≠ w0 := fun d h ↦ by
    have := congrArg Fin.val h; dsimp [w0] at this; have := d.property.1; omega
  have hy_uniq_single : ∀ d₁ d₂ : D,
      (Finset.univ.filter fun d : D ↦ t0 d.val (hd0 d) = t0 d₁.val (hd0 d₁)).card = 1 →
      (Finset.univ.filter fun d : D ↦ t0 d.val (hd0 d) = t0 d₂.val (hd0 d₂)).card = 1 →
      t0 d₁.val (hd0 d₁) = t0 d₂.val (hd0 d₂) := by
    have hord_of_card1 : ∀ d : D,
        (Finset.univ.filter fun d' : D ↦ t0 d'.val (hd0 d') = t0 d.val (hd0 d)).card = 1 →
        R.Φ (S.evtVert (t0 d.val (hd0 d))) ∈ ordinaryVerticesOn 𝒜 L₁ \ {q} := by
      intro d hc1
      let td := t0 d.val (hd0 d)
      have htd_D := ht_min_lt_D d.val d.property
      have hsz2 : S.W.rightIdx td = S.W.leftIdx td + 1 := by
        have hge : S.W.leftIdx td + 1 ≤ S.W.rightIdx td := S.W.lt_idx td
        by_contra hne
        have hgt : S.W.leftIdx td + 2 ≤ S.W.rightIdx td := by omega
        let B : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
          S.W.leftIdx td ≤ (S.W.permAt td.val u).val ∧
            (S.W.permAt td.val u).val ≤ S.W.rightIdx td
        have hBcard : 3 ≤ B.card := by
          let f : {y // y ∈ Finset.Icc (S.W.leftIdx td) (S.W.rightIdx td)} → Fin n :=
            fun x ↦ (S.W.permAt td.val).symm
              ⟨x.val, lt_of_le_of_lt (Finset.mem_Icc.mp x.property).2 (S.W.rightIdx_lt td)⟩
          have hsub : (Finset.Icc (S.W.leftIdx td) (S.W.rightIdx td)).attach.image f ⊆ B := by
            intro u hu
            obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hu
            simp only [B, f, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.apply_symm_apply]
            exact Finset.mem_Icc.mp x.property
          have hinj : Function.Injective f := fun a b h ↦
            Subtype.ext (congrArg Fin.val ((S.W.permAt td.val).symm.injective h))
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Nat.card_Icc] at hle
          omega
        have hsub2 : ¬ B ⊆ {w0, d.val} := fun h ↦ by
          have := Finset.card_le_card h
          have := Finset.card_le_two (a := w0) (b := d.val); omega
        obtain ⟨u, huB, hu_not⟩ := Finset.not_subset.mp hsub2
        have hu_in : S.W.inEvent td u :=
          (S.W.inEvent_iff td u).mpr (Finset.mem_filter.mp huB).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        have htu : t0 u hu_not.1 = td := (ht0_uniq u hu_not.1 td (ht0_in0 d.val (hd0 d)) hu_in).symm
        have huD : 3 ≤ u.val ∧ u.val ≤ n - 3 := by
          have h0 : u.val ≠ 0 := fun h ↦ hu_not.1 (Fin.ext h)
          have h1 : u.val ≠ 1 := fun h ↦ htd_D.1.ne (hassign.1.1.trans
            (ht0_uniq w1 hw1_ne0 td (ht0_in0 d.val (hd0 d))
              ((Fin.ext h : u = w1) ▸ hu_in)).symm)
          have h2 : u.val ≠ 2 := fun h ↦ htd_D.2.ne
            ((ht0_uniq w2 hw2_ne0 td (ht0_in0 d.val (hd0 d))
              ((Fin.ext h : u = w2) ▸ hu_in)).trans hassign.1.2.symm)
          have hn2 : u.val ≠ n - 2 := fun h ↦ htd_D.1.ne (hassign.2.1.trans
            (ht0_uniq wn2 hwn2_ne0 td (ht0_in0 d.val (hd0 d))
              ((Fin.ext h : u = wn2) ▸ hu_in)).symm)
          have hn1 : u.val ≠ n - 1 := fun h ↦ htd_D.2.ne
            ((ht0_uniq wn1 hwn1_ne0 td (ht0_in0 d.val (hd0 d))
              ((Fin.ext h : u = wn1) ▸ hu_in)).trans hassign.2.2.symm)
          have := u.isLt; omega
        have hmem_d : d ∈ Finset.univ.filter fun d' : D ↦ t0 d'.val (hd0 d') = td :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hmem_u : (⟨u, huD⟩ : D) ∈ Finset.univ.filter fun d' : D ↦ t0 d'.val (hd0 d') = td :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu⟩
        have hcard2 := Finset.one_lt_card.mpr ⟨d, hmem_d, ⟨u, huD⟩, hmem_u,
          fun h ↦ hu_not.2 (congrArg Subtype.val h).symm⟩
        dsimp only [td] at hcard2; omega
      refine ⟨mem_ordinaryVerticesOn_iff.mpr ⟨mem_vertices_evtVert R S td,
        by rw [multiplicity_affine_eq_event_size R S td, hsz2]; omega,
        hL1_wire ▸
          ((R.Φ_arc_char (S.eSort w0) _).mp ((S.inEvent_iff td w0).mp (ht0_in0 d.val (hd0 d)))).2⟩,
        fun hq_eq ↦ R.Φ_bij_inside.mapsTo
          (R.C.affineVertices_subset_jordanInside (S.evtVert_mem td))
          (by rw [mem_singleton_iff] at hq_eq; exact hq_eq.symm ▸ hq_L₂)⟩
    intro d₁ d₂ hc1 hc2
    rw [ordinaryCountOn_def] at ht2_1
    have hv_eq := huniq_other ht2_1 hq_ord1 (hord_of_card1 d₁ hc1) (hord_of_card1 d₂ hc2)
    exact S.evtVert_inj (R.Φ_bij_inside.injOn
      (R.C.affineVertices_subset_jordanInside (S.evtVert_mem _))
      (R.C.affineVertices_subset_jordanInside (S.evtVert_mem _)) hv_eq)
  have hs_uniq_single : ∀ d₁ d₂ : D,
      (Finset.univ.filter fun d : D ↦ R.C.angle (S.eSort d.val) =
          R.C.angle (S.eSort d₁.val)).card = 1 →
      (Finset.univ.filter fun d : D ↦ R.C.angle (S.eSort d.val) =
          R.C.angle (S.eSort d₂.val)).card = 1 →
      R.C.angle (S.eSort d₁.val) = R.C.angle (S.eSort d₂.val) := by
    have hord_of_card1 : ∀ d : D,
        (Finset.univ.filter fun d' : D ↦
          R.C.angle (S.eSort d'.val) = R.C.angle (S.eSort d.val)).card = 1 →
        R.Φ (R.C.param (Circle.exp (R.C.angle (S.eSort d.val))) : ℂ) ∈
          ordinaryVerticesOn 𝒜 L₂ \ {q} := by
      intro d hc1
      refine ⟨(mem_ordinaryVerticesOn_iff_angle_unique R (S.eSort d.val)).mpr fun k hk ↦ ?_,
        fun hq_eq ↦ ?_⟩
      · let j := S.eSort.symm k
        have hj_ang : R.C.angle (S.eSort j) = R.C.angle (S.eSort d.val) := by simpa [j] using hk
        have hjD : 3 ≤ j.val ∧ j.val ≤ n - 3 := by
          refine ⟨?_, ?_⟩
          · by_contra hlt
            have hle2 : j ≤ w2 := Fin.le_def.mpr (by dsimp [w2]; omega)
            have h1 := h2_lt_D d.val d.property.1; have h2 := S.angle_mono hle2; linarith
          · by_contra hgt
            have hge2 : wn2 ≤ j := Fin.le_def.mpr (by dsimp [wn2]; omega)
            have h1 := hD_lt_n2 d.val d.property.2; have h2 := S.angle_mono hge2; linarith
        have hmem_d : d ∈ Finset.univ.filter fun d' : D ↦
            R.C.angle (S.eSort d'.val) = R.C.angle (S.eSort d.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hmem_j : (⟨j, hjD⟩ : D) ∈ Finset.univ.filter fun d' : D ↦
            R.C.angle (S.eSort d'.val) = R.C.angle (S.eSort d.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ang⟩
        have hj_eq : j = d.val :=
          congrArg Subtype.val (Finset.card_le_one.mp hc1.le _ hmem_j _ hmem_d)
        simpa [j] using congrArg S.eSort hj_eq
      · rw [mem_singleton_iff] at hq_eq
        have hEq := hq_eq.trans hq_in_R.symm
        rw [R.Φ_param_eq_iff] at hEq
        rcases hEq with h1 | h2
        · have hang := circle_exp_eq_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h1
          exact (h0_min d.val (hd0 d)).ne' hang
        · exact circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h2
    intro d₁ d₂ hc1 hc2
    rw [ordinaryCountOn_def] at ht2_2
    have hv_eq := huniq_other ht2_2 hq_ord2 (hord_of_card1 d₁ hc1) (hord_of_card1 d₂ hc2)
    rw [R.Φ_param_eq_iff] at hv_eq
    rcases hv_eq with h1 | h2
    · exact circle_exp_eq_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h1
    · exact False.elim (circle_exp_ne_neg_of_mem_Ioo (R.C.angle_mem _) (R.C.angle_mem _) h2)
  exact ⟨⟨n, hn7, R, S, hL1_wire, h0_min, h12_eq, h2_lt_D, hD_lt_n2, hn2_n1_eq,
    t0, ht0_in0, ht0_ink, ht0_uniq, tMin, tMax,
    hassign.1.1, hassign.2.1, hassign.1.2, hassign.2.2,
    ht_min_lt_D, ht_min_slots, ht_max_slots, hno_apex_1, hno_apex_2,
    hy_uniq_single, hs_uniq_single⟩⟩

end BadPairSetup

end PaperLib.LineArrangement
