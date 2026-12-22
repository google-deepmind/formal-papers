/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Incidence.NeutralGeometry.Defs

import Mathlib.Tactic.Linarith

/-!
# Synthetic Hilbert--Tarski Betweenness, Segments, Ray Ordering, and Plane Separation

This module develops the synthetic order-theoretic foundations of plane geometry in the sense of
Hilbert's Group II axioms and Tarski's betweenness theory relative to an abstract incidence line
family `L : Set (Set P)` (`BirkhoffGeometry.IsIncidenceGeometry L`), all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.HilbertBetweenness.BetweennessAxioms`: synthetic strict betweenness axioms relative
  to `L`.
- `PaperLib.HilbertBetweenness.openSeg`, `PaperLib.HilbertBetweenness.seg`,
  `PaperLib.HilbertBetweenness.SegmentsOverlap`, `PaperLib.HilbertBetweenness.ray`,
  `PaperLib.HilbertBetweenness.OppositeRays`: open and closed segments, segment overlap, closed
  rays, and opposite rays.
- `PaperLib.HilbertBetweenness.IsHalfPlanePair`,
  `PaperLib.HilbertBetweenness.HasPlaneSeparation`, `PaperLib.HilbertBetweenness.SameSide`,
  `PaperLib.HilbertBetweenness.OppositeSide`: synthetic half-plane pairs, the plane separation
  axiom, and the same-side and opposite-side relations.

## Main results

- `PaperLib.HilbertBetweenness.BetweennessAxioms.between_or_between_of_between_same`,
  `PaperLib.HilbertBetweenness.BetweennessAxioms.seg_comm`,
  `PaperLib.HilbertBetweenness.BetweennessAxioms.openSeg_comm`,
  `PaperLib.HilbertBetweenness.BetweennessAxioms.seg_subset_lineThrough`,
  `PaperLib.HilbertBetweenness.BetweennessAxioms.ray_subset_lineThrough`,
  `PaperLib.HilbertBetweenness.BetweennessAxioms.segmentsOverlap_same_line`: order transitivity,
  segment symmetry, and line containment.
- `PaperLib.HilbertBetweenness.BetweennessAxioms.ray_eq_of_mem`,
  `PaperLib.HilbertBetweenness.BetweennessAxioms.ray_inter_opposite_eq_singleton`,
  `PaperLib.HilbertBetweenness.BetweennessAxioms.ray_union_opposite_eq_lineThrough`: ray
  well-definedness and opposite-ray line decomposition.
- `PaperLib.HilbertBetweenness.IsHalfPlanePair.symm`,
  `PaperLib.HilbertBetweenness.IsHalfPlanePair.sameSide_iff`,
  `PaperLib.HilbertBetweenness.SameSide.trans`,
  `PaperLib.HilbertBetweenness.OppositeSide.trans_oppositeSide`,
  `PaperLib.HilbertBetweenness.SameSide.trans_oppositeSide`,
  `PaperLib.HilbertBetweenness.SameSide.of_mem_openRay`,
  `PaperLib.HilbertBetweenness.oppositeSide_line_iff_between`: synthetic plane separation, ray
  preservation of side, and transversal line separation.
- `PaperLib.HilbertBetweenness.betweennessAxioms_of_isMetricGeometry`,
  `PaperLib.HilbertBetweenness.betweennessAxioms_euclideanPlane`,
  `PaperLib.HilbertBetweenness.not_betweennessAxioms_false`,
  `PaperLib.HilbertBetweenness.isHalfPlanePair_xAxis_euclideanPlane`,
  `PaperLib.HilbertBetweenness.not_isHalfPlanePair_empty_euclideanPlane`: realization from Birkhoff
  metric geometries and Euclidean plane non-vacuity and sharpness witnesses.

## References

- D. Hilbert, *Grundlagen der Geometrie*, B. G. Teubner, Leipzig, 1899 (14th ed., 1999,
  ISBN 978-3-519-00237-6).
- A. Tarski and S. Givant, "Tarski's system of geometry", *Bulletin of Symbolic Logic* **5**
  (1999), no. 2, 175–214, doi:10.2307/421089.
- R. Hartshorne, *Geometry: Euclid and Beyond*, Undergraduate Texts in Mathematics, Springer,
  New York, 2000, ISBN 978-0-387-98650-0, doi:10.1007/978-0-387-22676-7.
- M. Berger, *Geometry I*, Universitext, Springer, Berlin, 1987, ISBN 978-3-540-11658-5,
  doi:10.1007/978-3-540-93815-6.
* Peter M Johnson, *An analysis of Euclid's geometrical foundations*, arXiv:2501.17406 (2025)
  (source licensed under CC BY 4.0).

## Tags

betweenness, Hilbert axioms, Tarski geometry, segments, rays, plane separation, Birkhoff geometry
-/

public section

namespace PaperLib.HilbertBetweenness

open BirkhoffGeometry

section BetweennessAndSegments

variable {P : Type*}

/-- Axioms for strict betweenness `B a b c` ("point `b` lies strictly between `a` and `c`")
relative to an incidence line family `L`: strictness and collinearity, outer symmetry, asymmetry,
three-point linear trichotomy, inner and outer transitivity, existence of interior points on any
non-degenerate segment, and extendability of any segment beyond either endpoint. -/
structure BetweennessAxioms (L : Set (Set P)) (B : P → P → P → Prop) : Prop where
  /-- If `b` lies strictly between `a` and `c`, then `a, b, c` are pairwise distinct and
  collinear. -/
  strict : ∀ {a b c : P}, B a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ AreCollinear L a b c
  /-- Strict betweenness is invariant under reversing the outer endpoints. -/
  symm : ∀ {a b c : P}, B a b c → B c b a
  /-- If `b` lies strictly between `a` and `c`, then `a` does not lie between `b` and `c`. -/
  not_between_left : ∀ {a b c : P}, B a b c → ¬ B b a c
  /-- Any three pairwise distinct collinear points satisfy at least one betweenness order. -/
  trichotomy : ∀ {a b c : P}, a ≠ b → b ≠ c → a ≠ c → AreCollinear L a b c →
    B a b c ∨ B b a c ∨ B a c b
  /-- If `b` is between `a` and `c` and `c` is between `a` and `d`, then `c` is between `b` and
  `d`. -/
  trans_inner_right : ∀ {a b c d : P}, B a b c → B a c d → B b c d
  /-- If `b` is between `a` and `c` and `c` is between `b` and `d`, then `b` is between `a` and
  `d`. -/
  trans_of_between_left : ∀ {a b c d : P}, B a b c → B b c d → B a b d
  /-- Every pair of distinct points admits a point strictly between them. -/
  exists_between : ∀ {a b : P}, a ≠ b → ∃ c : P, B a c b
  /-- Every segment `a b` (`a ≠ b`) can be extended strictly beyond `b`. -/
  exists_extend : ∀ {a b : P}, a ≠ b → ∃ c : P, B a b c

/-- The open segment `(a, b)` of points strictly between `a` and `b`. -/
@[expose]
def openSeg (B : P → P → P → Prop) (a b : P) : Set P := {x : P | B a x b}

/-- Definitional unfolding of `PaperLib.HilbertBetweenness.openSeg`. -/
lemma openSeg_def (B : P → P → P → Prop) (a b : P) : openSeg B a b = {x : P | B a x b} := rfl

/-- Characterization of membership in `PaperLib.HilbertBetweenness.openSeg`. -/
@[simp, grind =] lemma mem_openSeg_iff {B : P → P → P → Prop} {a b x : P} :
    x ∈ openSeg B a b ↔ B a x b := Iff.rfl

/-- The closed segment `[a, b]` consisting of `a`, `b`, and all points strictly between them. -/
@[expose]
def seg (B : P → P → P → Prop) (a b : P) : Set P := {x : P | x = a ∨ x = b ∨ B a x b}

/-- Definitional unfolding of `PaperLib.HilbertBetweenness.seg`. -/
lemma seg_def (B : P → P → P → Prop) (a b : P) :
    seg B a b = {x : P | x = a ∨ x = b ∨ B a x b} := rfl

/-- Characterization of membership in `PaperLib.HilbertBetweenness.seg`. -/
@[simp, grind =] lemma mem_seg_iff {B : P → P → P → Prop} {a b x : P} :
    x ∈ seg B a b ↔ x = a ∨ x = b ∨ B a x b := Iff.rfl

/-- The left endpoint `a` belongs to the closed segment `seg B a b`. -/
lemma left_mem_seg (B : P → P → P → Prop) (a b : P) : a ∈ seg B a b := Or.inl rfl

/-- The right endpoint `b` belongs to the closed segment `seg B a b`. -/
lemma right_mem_seg (B : P → P → P → Prop) (a b : P) : b ∈ seg B a b := Or.inr (Or.inl rfl)

/-- Every open segment is contained in the corresponding closed segment. -/
lemma openSeg_subset_seg (B : P → P → P → Prop) (a b : P) : openSeg B a b ⊆ seg B a b :=
  fun _ hx ↦ Or.inr (Or.inr hx)

/-- Two segments `a b` and `c d` *overlap* if they have more than one point in common. -/
@[expose]
def SegmentsOverlap (B : P → P → P → Prop) (a b c d : P) : Prop :=
  ∃ x y : P, x ≠ y ∧ x ∈ seg B a b ∧ y ∈ seg B a b ∧ x ∈ seg B c d ∧ y ∈ seg B c d

/-- Definitional unfolding of `PaperLib.HilbertBetweenness.SegmentsOverlap`. -/
lemma segmentsOverlap_def (B : P → P → P → Prop) (a b c d : P) :
    SegmentsOverlap B a b c d =
      (∃ x y : P, x ≠ y ∧ x ∈ seg B a b ∧ y ∈ seg B a b ∧ x ∈ seg B c d ∧ y ∈ seg B c d) := rfl

/-- Characterization of `PaperLib.HilbertBetweenness.SegmentsOverlap`. -/
@[grind =] lemma segmentsOverlap_iff {B : P → P → P → Prop} {a b c d : P} :
    SegmentsOverlap B a b c d ↔
      ∃ x y : P, x ≠ y ∧ x ∈ seg B a b ∧ y ∈ seg B a b ∧ x ∈ seg B c d ∧ y ∈ seg B c d := Iff.rfl

/-- The closed ray (half-line) based at `o` passing through `a`. -/
@[expose]
def ray (B : P → P → P → Prop) (o a : P) : Set P := {x : P | x = o ∨ x = a ∨ B o x a ∨ B o a x}

/-- Definitional unfolding of `PaperLib.HilbertBetweenness.ray`. -/
lemma ray_def (B : P → P → P → Prop) (o a : P) :
    ray B o a = {x : P | x = o ∨ x = a ∨ B o x a ∨ B o a x} := rfl

/-- Characterization of membership in `PaperLib.HilbertBetweenness.ray`. -/
@[simp, grind =] lemma mem_ray_iff {B : P → P → P → Prop} {o a x : P} :
    x ∈ ray B o a ↔ x = o ∨ x = a ∨ B o x a ∨ B o a x := Iff.rfl

/-- The origin `o` belongs to `ray B o a`. -/
lemma origin_mem_ray (B : P → P → P → Prop) (o a : P) : o ∈ ray B o a := Or.inl rfl

/-- The directing point `a` belongs to `ray B o a`. -/
lemma target_mem_ray (B : P → P → P → Prop) (o a : P) : a ∈ ray B o a := Or.inr (Or.inl rfl)

/-- Two rays based at `o` through `a` and `b` are *opposite rays* when `o` lies strictly between
`a` and `b`. -/
@[expose]
def OppositeRays (B : P → P → P → Prop) (o a b : P) : Prop := B a o b

/-- Definitional unfolding of `PaperLib.HilbertBetweenness.OppositeRays`. -/
lemma oppositeRays_def (B : P → P → P → Prop) (o a b : P) : OppositeRays B o a b = B a o b := rfl

/-- Characterization of `PaperLib.HilbertBetweenness.OppositeRays`. -/
@[simp, grind =] lemma oppositeRays_iff {B : P → P → P → Prop} {o a b : P} :
    OppositeRays B o a b ↔ B a o b := Iff.rfl

namespace BetweennessAxioms

/-- If `B a b c`, then `a ≠ b`. -/
lemma ne₁₂ {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) {a b c : P}
    (h : B a b c) : a ≠ b := (hB.strict h).1

/-- If `B a b c`, then `b ≠ c`. -/
lemma ne₂₃ {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) {a b c : P}
    (h : B a b c) : b ≠ c := (hB.strict h).2.1

/-- If `B a b c`, then `a ≠ c`. -/
lemma ne₁₃ {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) {a b c : P}
    (h : B a b c) : a ≠ c := (hB.strict h).2.2.1

/-- If `B a b c`, then `a`, `b`, and `c` are collinear in `L`. -/
lemma areCollinear {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {a b c : P} (h : B a b c) : AreCollinear L a b c := (hB.strict h).2.2.2

/-- Strict betweenness is symmetric in its outer endpoints. -/
lemma comm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) {a b c : P} :
    B a b c ↔ B c b a := ⟨fun h ↦ hB.symm h, fun h ↦ hB.symm h⟩

/-- If `b` lies strictly between `a` and `c`, then `c` does not lie between `a` and `b`. -/
lemma not_between_right {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {a b c : P} (h : B a b c) : ¬ B a c b :=
  fun h' ↦ hB.not_between_left (hB.symm h) (hB.symm h')

/-- If `b` is between `a` and `c`, and `c` is between `a` and `d`, then `b` is between `a` and
`d`. -/
lemma trans_outer_left {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {a b c d : P} (habc : B a b c) (hacd : B a c d) : B a b d :=
  hB.trans_of_between_left habc (hB.trans_inner_right habc hacd)

/-- If `b` is between `a` and `c`, and `c` is between `b` and `d`, then `c` is between `a` and
`d`. -/
lemma trans_of_between_right {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {a b c d : P} (habc : B a b c) (hbcd : B b c d) : B a c d :=
  hB.symm (hB.trans_of_between_left (hB.symm hbcd) (hB.symm habc))

/-- If both `b` and `c` lie strictly between `a` and `d` and `b ≠ c`, then either `B a b c` or
`B a c b`. -/
lemma between_or_between_of_between_same {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a b c d : P}
    (habd : B a b d) (hacd : B a c d) (hbc : b ≠ c) : B a b c ∨ B a c b := by
  have had : a ≠ d := hB.ne₁₃ habd
  have hbl : b ∈ lineThrough L a d :=
    (areCollinear_iff_mem_lineThrough hL had b).mp (hB.areCollinear habd).perm₂₃
  have hcl : c ∈ lineThrough L a d :=
    (areCollinear_iff_mem_lineThrough hL had c).mp (hB.areCollinear hacd).perm₂₃
  have hcol : AreCollinear L a b c := ⟨lineThrough L a d, lineThrough_mem hL had,
    mem_lineThrough_left L a d, hbl, hcl⟩
  rcases hB.trichotomy (hB.ne₁₂ habd) hbc (hB.ne₁₂ hacd) hcol with h1 | h2 | h3
  · exact Or.inl h1
  · exact False.elim <|
      hB.not_between_left (hB.trans_of_between_left (hB.symm h2) habd) hacd
  · exact Or.inr h3

/-- Closed segments are symmetric in their endpoints. -/
lemma seg_comm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B) (a b : P) :
    seg B a b = seg B b a := by
  ext x; simp only [mem_seg_iff, hB.comm]; tauto

/-- Open segments are symmetric in their endpoints. -/
lemma openSeg_comm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    (a b : P) : openSeg B a b = openSeg B b a := by
  ext x; simp only [mem_openSeg_iff, hB.comm]

/-- For distinct `a` and `b`, the closed segment `seg B a b` lies on `lineThrough L a b`. -/
lemma seg_subset_lineThrough {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (a b : P) (hab : a ≠ b) :
    seg B a b ⊆ lineThrough L a b := by
  intro x hx
  rcases hx with hxa | hxb | haxb
  · rw [hxa]; exact mem_lineThrough_left L a b
  · rw [hxb]; exact mem_lineThrough_right L a b
  · exact (areCollinear_iff_mem_lineThrough hL hab x).mp (hB.areCollinear haxb).perm₂₃

/-- For distinct `o` and `a`, the ray `ray B o a` lies on `lineThrough L o a`. -/
lemma ray_subset_lineThrough {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) (o a : P) (hoa : o ≠ a) :
    ray B o a ⊆ lineThrough L o a := by
  intro x hx
  rcases hx with hxo | hxa | hoxa | hoax
  · rw [hxo]; exact mem_lineThrough_left L o a
  · rw [hxa]; exact mem_lineThrough_right L o a
  · exact (areCollinear_iff_mem_lineThrough hL hoa x).mp (hB.areCollinear hoxa).perm₂₃
  · exact (areCollinear_iff_mem_lineThrough hL hoa x).mp (hB.areCollinear hoax)

/-- Overlapping non-degenerate segments lie on the same line. -/
lemma segmentsOverlap_same_line {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {a b c d : P}
    (hab : a ≠ b) (hcd : c ≠ d) (hov : SegmentsOverlap B a b c d) :
    lineThrough L a b = lineThrough L c d := by
  obtain ⟨x, y, hxy, hx1, hy1, hx2, hy2⟩ := hov
  have h1 := eq_lineThrough_of_mem hL hxy (lineThrough_mem hL hab)
    (hB.seg_subset_lineThrough hL a b hab hx1) (hB.seg_subset_lineThrough hL a b hab hy1)
  have h2 := eq_lineThrough_of_mem hL hxy (lineThrough_mem hL hcd)
    (hB.seg_subset_lineThrough hL c d hcd hx2) (hB.seg_subset_lineThrough hL c d hcd hy2)
  exact h1.trans h2.symm

private lemma ray_subset_of_mem {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o u v : P}
    (hou : o ≠ u) (hv : v ∈ ray B o u \ {o}) : ray B o v ⊆ ray B o u := by
  rcases hv with ⟨hv_ray, hvo⟩
  have hov : o ≠ v := Ne.symm hvo
  intro x hx
  rcases hx with hxo | hxv | hoxv | hovx
  · rw [hxo]; exact origin_mem_ray B o u
  · rw [hxv]; exact hv_ray
  · -- Step 1: `B o x v` forces `x ∈ ray B o u` via transitivity or same-segment trichotomy.
    rcases hv_ray with h1 | h2 | hovu | houv
    · exact absurd h1 hvo
    · rw [h2] at hoxv; exact Or.inr (Or.inr (Or.inl hoxv))
    · exact Or.inr (Or.inr (Or.inl (hB.trans_outer_left hoxv hovu)))
    · rcases eq_or_ne x u with hxu | hxu
      · rw [hxu]; exact target_mem_ray B o u
      · rcases hB.between_or_between_of_between_same hL hoxv houv hxu with h1 | h2
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h2))
  · -- Step 2: `B o v x` forces `x ∈ ray B o u` via line trichotomy when `B o v u`.
    rcases hv_ray with h1 | h2 | hovu | houv
    · exact absurd h1 hvo
    · rw [h2] at hovx; exact Or.inr (Or.inr (Or.inr hovx))
    · rcases eq_or_ne x u with hxu | hxu
      · rw [hxu]; exact target_mem_ray B o u
      · have hline_ov : lineThrough L o v = lineThrough L o u :=
          (eq_lineThrough_of_mem hL hov (lineThrough_mem hL hou) (mem_lineThrough_left L o u)
            (hB.ray_subset_lineThrough hL o u hou (Or.inr (Or.inr (Or.inl hovu))))).symm
        have hxl_ou : x ∈ lineThrough L o u := hline_ov ▸
          hB.ray_subset_lineThrough hL o v hov (Or.inr (Or.inr (Or.inr hovx)))
        have hcol : AreCollinear L o u x := ⟨lineThrough L o u, lineThrough_mem hL hou,
          mem_lineThrough_left L o u, mem_lineThrough_right L o u, hxl_ou⟩
        rcases hB.trichotomy hou (Ne.symm hxu) (hB.ne₁₃ hovx) hcol with houx | huox | hoxu
        · exact Or.inr (Or.inr (Or.inr houx))
        · exact False.elim <|
            hB.not_between_left hovx (hB.trans_inner_right (hB.symm hovu) huox)
        · exact Or.inr (Or.inr (Or.inl hoxu))
    · exact Or.inr (Or.inr (Or.inr (hB.trans_outer_left houv hovx)))

/-- A ray is uniquely determined by its origin and any other point belonging to it. -/
theorem ray_eq_of_mem {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o a b : P}
    (hoa : o ≠ a) (hb : b ∈ ray B o a \ {o}) : ray B o b = ray B o a := by
  rcases hb with ⟨hb_ray, hbo⟩
  have ha_ray : a ∈ ray B o b := by
    rcases hb_ray with h1 | h2 | hoba | hoab
    · exact absurd h1 hbo
    · rw [← h2]; exact target_mem_ray B o b
    · exact Or.inr (Or.inr (Or.inr hoba))
    · exact Or.inr (Or.inr (Or.inl hoab))
  exact Set.Subset.antisymm
    (hB.ray_subset_of_mem hL hoa ⟨hb_ray, hbo⟩)
    (hB.ray_subset_of_mem hL (Ne.symm hbo) ⟨ha_ray, hoa.symm⟩)

/-- Two opposite rays intersect solely at their common origin. -/
theorem ray_inter_opposite_eq_singleton {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o a b : P}
    (hopp : B a o b) : ray B o a ∩ ray B o b = {o} := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxa, hxb⟩ ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hxo
    have hoa : o ≠ a := (hB.ne₁₂ hopp).symm
    have hob : o ≠ b := hB.ne₂₃ hopp
    have hra : ray B o x = ray B o a := hB.ray_eq_of_mem hL hoa ⟨hxa, hxo⟩
    have hrb : ray B o x = ray B o b := hB.ray_eq_of_mem hL hob ⟨hxb, hxo⟩
    have hb_in : b ∈ ray B o a := hra ▸ hrb ▸ target_mem_ray B o b
    rcases hb_in with h1 | h2 | hboa | hoab
    · exact hob h1.symm
    · exact hB.ne₁₃ hopp h2.symm
    · exact hB.not_between_left (hB.symm hopp) hboa
    · exact hB.not_between_left hopp hoab
  · rw [hx]; exact ⟨origin_mem_ray B o a, origin_mem_ray B o b⟩

private lemma not_between_of_between_of_between {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o a b x : P}
    (haob : B a o b) (haox : B a o x) (hxa : x ≠ a) (hxb : x ≠ b) : ¬ B b o x := by
  intro hbox
  have hoa : o ≠ a := (hB.ne₁₂ haob).symm
  have hbl : b ∈ lineThrough L o a :=
    (areCollinear_iff_mem_lineThrough hL hoa b).mp (hB.areCollinear haob).perm₁₂
  have hxl : x ∈ lineThrough L o a :=
    (areCollinear_iff_mem_lineThrough hL hoa x).mp (hB.areCollinear haox).perm₁₂
  have hcol_abx : AreCollinear L a b x := ⟨lineThrough L o a, lineThrough_mem hL hoa,
    mem_lineThrough_right L o a, hbl, hxl⟩
  rcases hB.trichotomy (hB.ne₁₃ haob) (Ne.symm hxb) (Ne.symm hxa) hcol_abx with
    habx | hbax | haxb
  · exact hB.not_between_left (hB.symm haob)
      (hB.trans_inner_right (hB.symm hbox) (hB.symm habx))
  · exact hB.not_between_left haob
      (hB.trans_inner_right (hB.symm haox) (hB.symm hbax))
  · exact hB.not_between_left (hB.symm haox)
      (hB.trans_inner_right hbox (hB.symm haxb))

/-- The union of two opposite rays based at `o` equals the entire line through `o` and `a`. -/
theorem ray_union_opposite_eq_lineThrough {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {o a b : P}
    (hopp : B a o b) : ray B o a ∪ ray B o b = lineThrough L o a := by
  have hoa : o ≠ a := (hB.ne₁₂ hopp).symm
  have hob : o ≠ b := hB.ne₂₃ hopp
  have hbl : b ∈ lineThrough L o a :=
    (areCollinear_iff_mem_lineThrough hL hoa b).mp (hB.areCollinear hopp).perm₁₂
  have hline : lineThrough L o b = lineThrough L o a :=
    (eq_lineThrough_of_mem hL hob (lineThrough_mem hL hoa) (mem_lineThrough_left L o a) hbl).symm
  ext x; simp only [Set.mem_union]
  refine ⟨fun hx ↦ hx.elim (fun h ↦ hB.ray_subset_lineThrough hL o a hoa h)
    (fun h ↦ hline ▸ hB.ray_subset_lineThrough hL o b hob h), fun hxl ↦ ?_⟩
  rcases eq_or_ne x o with hxo | hxo; · exact Or.inl (hxo ▸ origin_mem_ray B o a)
  rcases eq_or_ne x a with hxa | hxa; · exact Or.inl (hxa ▸ target_mem_ray B o a)
  have hcol : AreCollinear L o a x := (areCollinear_iff_mem_lineThrough hL hoa x).mpr hxl
  rcases hB.trichotomy hoa hxa.symm hxo.symm hcol with hoax | haox | hoxa
  · exact Or.inl (Or.inr (Or.inr (Or.inr hoax)))
  · refine Or.inr ?_
    rcases eq_or_ne x b with hxb | hxb
    · exact hxb ▸ target_mem_ray B o b
    · have hcol' : AreCollinear L o b x :=
        (areCollinear_iff_mem_lineThrough hL hob x).mpr (hline.symm ▸ hxl)
      rcases hB.trichotomy hob hxb.symm hxo.symm hcol' with hobx | hbox | hoxb
      · exact Or.inr (Or.inr (Or.inr hobx))
      · exact absurd hbox (hB.not_between_of_between_of_between hL hopp haox hxa hxb)
      · exact Or.inr (Or.inr (Or.inl hoxb))
  · exact Or.inl (Or.inr (Or.inr (Or.inl hoxa)))

end BetweennessAxioms

end BetweennessAndSegments

section PlaneSeparation

variable {P : Type*}

/-- A pair `(H₁, H₂)` of subsets of `P` is a *half-plane pair* (the two sides of `l`) if `H₁` and
`H₂` partition `P \ l` into two nonempty convex sets such that every open segment joining a point
of `H₁` to a point of `H₂` intersects `l`. -/
structure IsHalfPlanePair (L : Set (Set P)) (B : P → P → P → Prop)
    (l H₁ H₂ : Set P) : Prop where
  /-- The separating set `l` is a line in `L`. -/
  mem_lines : l ∈ L
  /-- The two half-planes are disjoint. -/
  disjoint : Disjoint H₁ H₂
  /-- The two half-planes partition the complement of `l`. -/
  union_eq : H₁ ∪ H₂ = {x : P | x ∉ l}
  /-- The first half-plane is nonempty. -/
  nonempty_left : H₁.Nonempty
  /-- The second half-plane is nonempty. -/
  nonempty_right : H₂.Nonempty
  /-- The first half-plane is convex with respect to `seg B`. -/
  convex_left : ∀ {x y : P}, x ∈ H₁ → y ∈ H₁ → seg B x y ⊆ H₁
  /-- The second half-plane is convex with respect to `seg B`. -/
  convex_right : ∀ {x y : P}, x ∈ H₂ → y ∈ H₂ → seg B x y ⊆ H₂
  /-- Every open segment from `H₁` to `H₂` crosses `l`. -/
  cross_line : ∀ {x y : P}, x ∈ H₁ → y ∈ H₂ → (openSeg B x y ∩ l).Nonempty

/-- The synthetic Plane Separation Axiom: every line `l ∈ L` partitions `P \ l` into two convex
half-planes (sides) separated by `l`. -/
@[expose]
def HasPlaneSeparation (L : Set (Set P)) (B : P → P → P → Prop) : Prop :=
  ∀ l ∈ L, ∃ H₁ H₂ : Set P, IsHalfPlanePair L B l H₁ H₂

/-- Definitional unfolding of `PaperLib.HilbertBetweenness.HasPlaneSeparation`. -/
lemma hasPlaneSeparation_def (L : Set (Set P)) (B : P → P → P → Prop) :
    HasPlaneSeparation L B = (∀ l ∈ L, ∃ H₁ H₂ : Set P, IsHalfPlanePair L B l H₁ H₂) := rfl

/-- Characterization of `PaperLib.HilbertBetweenness.HasPlaneSeparation`. -/
@[grind =] lemma hasPlaneSeparation_iff {L : Set (Set P)} {B : P → P → P → Prop} :
    HasPlaneSeparation L B ↔ ∀ l ∈ L, ∃ H₁ H₂ : Set P, IsHalfPlanePair L B l H₁ H₂ := Iff.rfl

/-- Two points `x, y ∉ l` lie on the *same side* of `l` if no point of `l` lies strictly between
`x` and `y`. -/
@[expose]
def SameSide (L : Set (Set P)) (B : P → P → P → Prop) (l : Set P) (x y : P) : Prop :=
  l ∈ L ∧ x ∉ l ∧ y ∉ l ∧ ¬ ∃ z ∈ l, B x z y

/-- Definitional unfolding of `PaperLib.HilbertBetweenness.SameSide`. -/
lemma sameSide_def (L : Set (Set P)) (B : P → P → P → Prop) (l : Set P) (x y : P) :
    SameSide L B l x y = (l ∈ L ∧ x ∉ l ∧ y ∉ l ∧ ¬ ∃ z ∈ l, B x z y) := rfl

/-- Characterization of `PaperLib.HilbertBetweenness.SameSide`. -/
@[grind =] lemma sameSide_iff {L : Set (Set P)} {B : P → P → P → Prop} {l : Set P} {x y : P} :
    SameSide L B l x y ↔ l ∈ L ∧ x ∉ l ∧ y ∉ l ∧ ¬ ∃ z ∈ l, B x z y := Iff.rfl

/-- Two points `x, y ∉ l` lie on *opposite sides* of `l` if some point of `l` lies strictly
between `x` and `y`. -/
@[expose]
def OppositeSide (L : Set (Set P)) (B : P → P → P → Prop) (l : Set P) (x y : P) : Prop :=
  l ∈ L ∧ x ∉ l ∧ y ∉ l ∧ ∃ z ∈ l, B x z y

/-- Definitional unfolding of `PaperLib.HilbertBetweenness.OppositeSide`. -/
lemma oppositeSide_def (L : Set (Set P)) (B : P → P → P → Prop) (l : Set P) (x y : P) :
    OppositeSide L B l x y = (l ∈ L ∧ x ∉ l ∧ y ∉ l ∧ ∃ z ∈ l, B x z y) := rfl

/-- Characterization of `PaperLib.HilbertBetweenness.OppositeSide`. -/
@[grind =] lemma oppositeSide_iff {L : Set (Set P)} {B : P → P → P → Prop} {l : Set P} {x y : P} :
    OppositeSide L B l x y ↔ l ∈ L ∧ x ∉ l ∧ y ∉ l ∧ ∃ z ∈ l, B x z y := Iff.rfl

/-- Swapping the two sides of a half-plane pair yields another half-plane pair. -/
lemma IsHalfPlanePair.symm {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) {l H₁ H₂ : Set P} (hp : IsHalfPlanePair L B l H₁ H₂) :
    IsHalfPlanePair L B l H₂ H₁ where
  mem_lines := hp.mem_lines
  disjoint := hp.disjoint.symm
  union_eq := Set.union_comm H₁ H₂ ▸ hp.union_eq
  nonempty_left := hp.nonempty_right
  nonempty_right := hp.nonempty_left
  convex_left := hp.convex_right
  convex_right := hp.convex_left
  cross_line hx hy := by
    obtain ⟨z, hz_seg, hzl⟩ := hp.cross_line hy hx
    exact ⟨z, hB.symm hz_seg, hzl⟩

/-- Two points outside `l` lie on the same side of `l` if and only if they belong to the same
half-plane of a half-plane pair `(H₁, H₂)` for `l`. -/
lemma IsHalfPlanePair.sameSide_iff {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) {l H₁ H₂ : Set P} (hp : IsHalfPlanePair L B l H₁ H₂)
    {x y : P} (hx : x ∉ l) (hy : y ∉ l) :
    SameSide L B l x y ↔ (x ∈ H₁ ∧ y ∈ H₁) ∨ (x ∈ H₂ ∧ y ∈ H₂) := by
  have hx' : x ∈ H₁ ∪ H₂ := by rw [hp.union_eq]; exact hx
  have hy' : y ∈ H₁ ∪ H₂ := by rw [hp.union_eq]; exact hy
  refine ⟨fun hss ↦ ?_, fun hsame ↦ ⟨hp.mem_lines, hx, hy, fun ⟨z, hzl, hxz⟩ ↦ ?_⟩⟩
  · obtain ⟨_, _, _, hno⟩ := hss
    rcases hx' with hx1 | hx2 <;> rcases hy' with hy1 | hy2
    · exact Or.inl ⟨hx1, hy1⟩
    · obtain ⟨z, hz⟩ := hp.cross_line hx1 hy2
      exact False.elim (hno ⟨z, hz.2, hz.1⟩)
    · obtain ⟨z, hz⟩ := hp.cross_line hy1 hx2
      exact False.elim (hno ⟨z, hz.2, hB.symm hz.1⟩)
    · exact Or.inr ⟨hx2, hy2⟩
  · rcases hsame with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
    · have hz1 : z ∈ H₁ := hp.convex_left hx1 hy1 (Or.inr (Or.inr hxz))
      have hzl' : z ∈ H₁ ∪ H₂ := Or.inl hz1
      rw [hp.union_eq] at hzl'; exact hzl' hzl
    · have hz2 : z ∈ H₂ := hp.convex_right hx2 hy2 (Or.inr (Or.inr hxz))
      have hzl' : z ∈ H₁ ∪ H₂ := Or.inr hz2
      rw [hp.union_eq] at hzl'; exact hzl' hzl

/-- Reflexivity of `SameSide` on points outside a line `l ∈ L`. -/
lemma SameSide.refl {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {l : Set P} (hl : l ∈ L) {x : P} (hx : x ∉ l) : SameSide L B l x x :=
  ⟨hl, hx, hx, fun ⟨_, _, hxx⟩ ↦ hB.ne₁₃ hxx rfl⟩

/-- Symmetry of `SameSide`. -/
lemma SameSide.symm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {l : Set P} {x y : P} (h : SameSide L B l x y) : SameSide L B l y x :=
  ⟨h.1, h.2.2.1, h.2.1, fun ⟨z, hzl, hyzx⟩ ↦ h.2.2.2 ⟨z, hzl, hB.symm hyzx⟩⟩

/-- Transitivity of `SameSide` under plane separation. -/
theorem SameSide.trans {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    (hPS : HasPlaneSeparation L B) {l : Set P} {x y z : P}
    (hxy : SameSide L B l x y) (hyz : SameSide L B l y z) : SameSide L B l x z := by
  obtain ⟨H₁, H₂, hp⟩ := hPS l hxy.1
  have h1 := (hp.sameSide_iff hB hxy.2.1 hxy.2.2.1).mp hxy
  have h2 := (hp.sameSide_iff hB hyz.2.1 hyz.2.2.1).mp hyz
  refine (hp.sameSide_iff hB hxy.2.1 hyz.2.2.1).mpr ?_
  rcases h1 with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩ <;> rcases h2 with ⟨hy1', hz1⟩ | ⟨hy2', hz2⟩
  · exact Or.inl ⟨hx1, hz1⟩
  · exact absurd hy2' (Set.disjoint_left.mp hp.disjoint hy1)
  · exact absurd hy2 (Set.disjoint_left.mp hp.disjoint hy1')
  · exact Or.inr ⟨hx2, hz2⟩

/-- For two points outside `l ∈ L`, lying on opposite sides is equivalent to not lying on the same
side. -/
lemma oppositeSide_iff_not_sameSide {L : Set (Set P)} {B : P → P → P → Prop}
    {l : Set P} {x y : P} (hl : l ∈ L) (hx : x ∉ l) (hy : y ∉ l) :
    OppositeSide L B l x y ↔ ¬ SameSide L B l x y :=
  ⟨fun ⟨_, _, _, h⟩ h' ↦ h'.2.2.2 h,
   fun h ↦ ⟨hl, hx, hy, Classical.not_not.mp fun hno ↦ h ⟨hl, hx, hy, hno⟩⟩⟩

/-- Symmetry of `OppositeSide`. -/
lemma OppositeSide.symm {L : Set (Set P)} {B : P → P → P → Prop} (hB : BetweennessAxioms L B)
    {l : Set P} {x y : P} (h : OppositeSide L B l x y) : OppositeSide L B l y x :=
  ⟨h.1, h.2.2.1, h.2.1, let ⟨z, hzl, hxyz⟩ := h.2.2.2; ⟨z, hzl, hB.symm hxyz⟩⟩

/-- If `x` and `y` lie on opposite sides of `l`, and `y` and `z` lie on opposite sides of `l`, then
`x` and `z` lie on the same side of `l`. -/
theorem OppositeSide.trans_oppositeSide {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B) {l : Set P} {x y z : P}
    (hxy : OppositeSide L B l x y) (hyz : OppositeSide L B l y z) : SameSide L B l x z := by
  obtain ⟨H₁, H₂, hp⟩ := hPS l hxy.1
  have hx' : x ∈ H₁ ∪ H₂ := by rw [hp.union_eq]; exact hxy.2.1
  have hy' : y ∈ H₁ ∪ H₂ := by rw [hp.union_eq]; exact hxy.2.2.1
  have hz' : z ∈ H₁ ∪ H₂ := by rw [hp.union_eq]; exact hyz.2.2.1
  have hnot1 : ¬ SameSide L B l x y :=
    (oppositeSide_iff_not_sameSide hxy.1 hxy.2.1 hxy.2.2.1).mp hxy
  have hnot2 : ¬ SameSide L B l y z :=
    (oppositeSide_iff_not_sameSide hyz.1 hyz.2.1 hyz.2.2.1).mp hyz
  rw [hp.sameSide_iff hB hxy.2.1 hxy.2.2.1] at hnot1
  rw [hp.sameSide_iff hB hyz.2.1 hyz.2.2.1] at hnot2
  refine (hp.sameSide_iff hB hxy.2.1 hyz.2.2.1).mpr ?_
  rcases hx' with hx1 | hx2 <;> rcases hy' with hy1 | hy2 <;> rcases hz' with hz1 | hz2
  · exact absurd (Or.inl ⟨hx1, hy1⟩) hnot1
  · exact absurd (Or.inl ⟨hx1, hy1⟩) hnot1
  · exact Or.inl ⟨hx1, hz1⟩
  · exact absurd (Or.inr ⟨hy2, hz2⟩) hnot2
  · exact absurd (Or.inl ⟨hy1, hz1⟩) hnot2
  · exact Or.inr ⟨hx2, hz2⟩
  · exact absurd (Or.inr ⟨hx2, hy2⟩) hnot1
  · exact absurd (Or.inr ⟨hx2, hy2⟩) hnot1

/-- If `x` and `y` lie on the same side of `l`, and `y` and `z` lie on opposite sides of `l`, then
`x` and `z` lie on opposite sides of `l`. -/
theorem SameSide.trans_oppositeSide {L : Set (Set P)} {B : P → P → P → Prop}
    (hB : BetweennessAxioms L B) (hPS : HasPlaneSeparation L B) {l : Set P} {x y z : P}
    (hxy : SameSide L B l x y) (hyz : OppositeSide L B l y z) : OppositeSide L B l x z := by
  rw [oppositeSide_iff_not_sameSide hxy.1 hxy.2.1 hyz.2.2.1]
  intro hxz
  exact (oppositeSide_iff_not_sameSide hyz.1 hyz.2.1 hyz.2.2.1).mp hyz
    ((hxy.symm hB).trans hB hPS hxz)

/-- Every open ray issuing from a point `o ∈ l` into a side of `l` remains entirely on that side
of `l`. -/
theorem SameSide.of_mem_openRay {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {l : Set P} (hl : l ∈ L)
    {o a b : P} (ho : o ∈ l) (ha : a ∉ l) (hb : b ∈ ray B o a \ {o}) :
    SameSide L B l a b := by
  have hoa : o ≠ a := fun h ↦ ha (h ▸ ho)
  have hbl : b ∉ l := by
    intro hbl
    have hline : lineThrough L o b = l :=
      (eq_lineThrough_of_mem hL (Ne.symm hb.2) hl ho hbl).symm
    have hreq : ray B o b = ray B o a := hB.ray_eq_of_mem hL hoa hb
    have ha_in : a ∈ ray B o b := hreq ▸ target_mem_ray B o a
    exact ha (hline ▸ hB.ray_subset_lineThrough hL o b (Ne.symm hb.2) ha_in)
  refine ⟨hl, ha, hbl, fun ⟨z, hzl, hazb⟩ ↦ ?_⟩
  rcases eq_or_ne z o with hzo | hzo
  · subst hzo
    rcases hb.1 with h1 | h2 | hoba | hoab
    · exact hb.2 h1
    · exact hB.ne₁₃ hazb h2.symm
    · exact hB.not_between_left (hB.symm hazb) hoba
    · exact hB.not_between_left hazb hoab
  · have hab : a ≠ b := hB.ne₁₃ hazb
    have hzl' : z ∈ lineThrough L a b :=
      hB.seg_subset_lineThrough hL a b hab (Or.inr (Or.inr hazb))
    have hline_ab : lineThrough L a b = l := by
      have ha_on : a ∈ lineThrough L o a := mem_lineThrough_right L o a
      have hb_on : b ∈ lineThrough L o a := hB.ray_subset_lineThrough hL o a hoa hb.1
      have hline_oa : lineThrough L o a = lineThrough L a b :=
        eq_lineThrough_of_mem hL hab (lineThrough_mem hL hoa) ha_on hb_on
      have ho_on_ab : o ∈ lineThrough L a b := hline_oa ▸ mem_lineThrough_left L o a
      exact (eq_lineThrough_of_mem hL hzo (lineThrough_mem hL hab) hzl' ho_on_ab).trans
        (eq_lineThrough_of_mem hL hzo hl hzl ho).symm
    exact ha (hline_ab ▸ mem_lineThrough_left L a b)

/-- **Transversal line separation**: if `l` and `m` are distinct lines intersecting at `o`, then
two points `a, b ∈ l \ {o}` lie on opposite sides of `m` if and only if `o` lies strictly between
`a` and `b`. -/
theorem oppositeSide_line_iff_between {L : Set (Set P)} {B : P → P → P → Prop}
    (hL : IsIncidenceGeometry L) (hB : BetweennessAxioms L B) {l m : Set P}
    (hl : l ∈ L) (hm : m ∈ L) (hlm : l ≠ m) {o a b : P}
    (hol : o ∈ l) (hom : o ∈ m) (hal : a ∈ l) (hao : a ≠ o) (hbl : b ∈ l) (hbo : b ≠ o) :
    OppositeSide L B m a b ↔ B a o b := by
  have ham : a ∉ m := fun ham ↦ hlm ((eq_lineThrough_of_mem hL hao hl hal hol).trans
    (eq_lineThrough_of_mem hL hao hm ham hom).symm)
  have hbm : b ∉ m := fun hbm ↦ hlm ((eq_lineThrough_of_mem hL hbo hl hbl hol).trans
    (eq_lineThrough_of_mem hL hbo hm hbm hom).symm)
  refine ⟨fun ⟨_, _, _, z, hzm, hazb⟩ ↦ ?_, fun haob ↦ ⟨hm, ham, hbm, o, hom, haob⟩⟩
  have hab : a ≠ b := hB.ne₁₃ hazb
  have hzl : z ∈ l := (eq_lineThrough_of_mem hL hab hl hal hbl) ▸
    (hB.seg_subset_lineThrough hL a b hab (Or.inr (Or.inr hazb)))
  have hzo : z = o := subsingleton_inter_of_mem_ne hL hl hm hlm ⟨hzl, hzm⟩ ⟨hol, hom⟩
  exact hzo ▸ hazb

end PlaneSeparation

section MetricRealization

variable {P : Type*}

private lemma metricBetween_trans_inner_right {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {a b c d' : P}
    (habc : MetricBetween L d a b c) (hacd : MetricBetween L d a c d') :
    MetricBetween L d b c d' := by
  have hL := hM.isIncidenceGeometry
  have hac : a ≠ c := habc.2.2.1
  set l := lineThrough L a c
  have hl : l ∈ L := lineThrough_mem hL hac
  have ha : a ∈ l := mem_lineThrough_left L a c
  have hc : c ∈ l := mem_lineThrough_right L a c
  have hb : b ∈ l := (areCollinear_iff_mem_lineThrough hL hac b).mp habc.2.2.2.1.perm₂₃
  have hd' : d' ∈ l := (areCollinear_iff_mem_lineThrough hL hac d').mp hacd.2.2.2.1
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate l hl
  have h1 := (metricBetween_iff_ruler hl ha hb hc hf).mp habc
  have h2 := (metricBetween_iff_ruler hl ha hc hd' hf).mp hacd
  exact (metricBetween_iff_ruler hl hb hc hd' hf).mpr <| by
    rcases h1 with ⟨_, h1b⟩ | ⟨h1a, _⟩ <;> rcases h2 with ⟨_, h2b⟩ | ⟨h2a, _⟩
    · exact Or.inl ⟨h1b, h2b⟩
    · linarith
    · linarith
    · exact Or.inr ⟨h2a, h1a⟩

private lemma metricBetween_trans_of_between_left {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {a b c d' : P}
    (habc : MetricBetween L d a b c) (hbcd : MetricBetween L d b c d') :
    MetricBetween L d a b d' := by
  have hL := hM.isIncidenceGeometry
  have hbc : b ≠ c := habc.2.1
  set l := lineThrough L b c
  have hl : l ∈ L := lineThrough_mem hL hbc
  have hb : b ∈ l := mem_lineThrough_left L b c
  have hc : c ∈ l := mem_lineThrough_right L b c
  have ha : a ∈ l := (areCollinear_iff_mem_lineThrough hL hbc a).mp habc.2.2.2.1.rot
  have hd' : d' ∈ l := (areCollinear_iff_mem_lineThrough hL hbc d').mp hbcd.2.2.2.1
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate l hl
  have h1 := (metricBetween_iff_ruler hl ha hb hc hf).mp habc
  have h2 := (metricBetween_iff_ruler hl hb hc hd' hf).mp hbcd
  exact (metricBetween_iff_ruler hl ha hb hd' hf).mpr <| by
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Or.inl ⟨h1a, lt_trans h1b h2b⟩
    · linarith
    · linarith
    · exact Or.inr ⟨lt_trans h2a h1a, h1b⟩

private lemma metricBetween_exists_between {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {a b : P} (hab : a ≠ b) : ∃ c : P, MetricBetween L d a c b := by
  have hL := hM.isIncidenceGeometry
  set l := lineThrough L a b
  have hl : l ∈ L := lineThrough_mem hL hab
  have ha : a ∈ l := mem_lineThrough_left L a b
  have hb : b ∈ l := mem_lineThrough_right L a b
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate l hl
  obtain ⟨c, hc_eq⟩ := hf.1.2 ((f ⟨a, ha⟩ + f ⟨b, hb⟩) / 2)
  refine ⟨c.val, (metricBetween_iff_ruler hl ha c.property hb hf).mpr ?_⟩
  have hne : f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val (hf.1.1 h))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private lemma metricBetween_exists_extend {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) {a b : P} (hab : a ≠ b) : ∃ c : P, MetricBetween L d a b c := by
  have hL := hM.isIncidenceGeometry
  set l := lineThrough L a b
  have hl : l ∈ L := lineThrough_mem hL hab
  have ha : a ∈ l := mem_lineThrough_left L a b
  have hb : b ∈ l := mem_lineThrough_right L a b
  obtain ⟨f, hf⟩ := hM.hasRulerPostulate l hl
  obtain ⟨c, hc_eq⟩ := hf.1.2 (2 * f ⟨b, hb⟩ - f ⟨a, ha⟩)
  refine ⟨c.val, (metricBetween_iff_ruler hl ha hb c.property hf).mpr ?_⟩
  have hne : f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val (hf.1.1 h))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨hlt, by linarith⟩
  · exact Or.inr ⟨by linarith, hgt⟩

/-- Every Birkhoff metric geometry `(L, d)` satisfies all eight synthetic strict betweenness
axioms `PaperLib.HilbertBetweenness.BetweennessAxioms` for its induced
`BirkhoffGeometry.MetricBetween` relation. -/
theorem betweennessAxioms_of_isMetricGeometry {L : Set (Set P)} {d : P → P → ℝ}
    (hM : IsMetricGeometry L d) : BetweennessAxioms L (MetricBetween L d) where
  strict h := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  symm h := h.symm hM.isDistanceFunction
  not_between_left h := h.not_left hM.isDistanceFunction
  trichotomy hab hbc hac hcol := by
    rcases hM.metricBetween_trichotomy hab hbc hac hcol with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  trans_inner_right habc hacd := metricBetween_trans_inner_right hM habc hacd
  trans_of_between_left habc hbcd := metricBetween_trans_of_between_left hM habc hbcd
  exists_between hab := metricBetween_exists_between hM hab
  exists_extend hab := metricBetween_exists_extend hM hab

/-- Non-vacuity witness: the Euclidean plane `(ℝ × ℝ, euclideanPlaneLines, euclideanPlaneDist)`
satisfies `PaperLib.HilbertBetweenness.BetweennessAxioms`. -/
theorem betweennessAxioms_euclideanPlane :
    BetweennessAxioms euclideanPlaneLines (MetricBetween euclideanPlaneLines euclideanPlaneDist) :=
  betweennessAxioms_of_isMetricGeometry isMetricGeometry_euclideanPlane

/-- Separating negative witness: the everywhere-false ternary relation does not satisfy
`PaperLib.HilbertBetweenness.BetweennessAxioms` on the Euclidean plane. -/
theorem not_betweennessAxioms_false :
    ¬ BetweennessAxioms euclideanPlaneLines (fun _ _ _ : ℝ × ℝ ↦ False) := by
  intro hB
  obtain ⟨_, hc⟩ := hB.exists_between (by simp : ((0, 0) : ℝ × ℝ) ≠ (1, 0))
  exact hc

/-- Non-vacuity witness: the upper and lower open half-planes form a half-plane pair for the
`x`-axis in the Euclidean plane. -/
theorem isHalfPlanePair_xAxis_euclideanPlane :
    IsHalfPlanePair euclideanPlaneLines (MetricBetween euclideanPlaneLines euclideanPlaneDist)
      {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | 0 < p.2} {p : ℝ × ℝ | p.2 < 0} where
  mem_lines := xAxis_mem_euclideanPlaneLines
  disjoint := Set.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (show (0 : ℝ) < p.2 from h1) (show p.2 < 0 from h2)
  union_eq := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  nonempty_left := ⟨(0, 1), show (0 : ℝ) < 1 from zero_lt_one⟩
  nonempty_right := ⟨(0, -1), show (-1 : ℝ) < 0 from neg_lt_zero.mpr zero_lt_one⟩
  convex_left {x y} hx hy p hp := by
    rcases hp with rfl | rfl | hbtw
    · exact hx
    · exact hy
    · obtain ⟨_, t, ⟨ht0, ht1⟩, rfl⟩ := metricBetween_euclideanPlane_iff.mp hbtw
      have hx' : 0 < x.2 := hx
      have hy' : 0 < y.2 := hy
      change 0 < x.2 + t * (y.2 - x.2)
      nlinarith
  convex_right {x y} hx hy p hp := by
    rcases hp with rfl | rfl | hbtw
    · exact hx
    · exact hy
    · obtain ⟨_, t, ⟨ht0, ht1⟩, rfl⟩ := metricBetween_euclideanPlane_iff.mp hbtw
      have hx' : x.2 < 0 := hx
      have hy' : y.2 < 0 := hy
      change x.2 + t * (y.2 - x.2) < 0
      nlinarith
  cross_line {x y} hx hy := by
    have hx' : 0 < x.2 := hx
    have hy' : y.2 < 0 := hy
    have hden : 0 < x.2 - y.2 := by linarith
    set t : ℝ := x.2 / (x.2 - y.2)
    have ht0 : 0 < t := div_pos hx' hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨x + t • (y - x), ?_, ?_⟩
    · rw [mem_openSeg_iff, metricBetween_euclideanPlane_iff]
      refine ⟨fun hxy ↦ ?_, t, ⟨ht0, ht1⟩, rfl⟩
      have : x.2 = y.2 := congrArg Prod.snd hxy
      linarith
    · change x.2 + t * (y.2 - x.2) = 0
      have hmul : t * (x.2 - y.2) = x.2 := div_mul_cancel₀ x.2 (ne_of_gt hden)
      linarith

/-- Separating negative witness: taking the empty set as one side fails `IsHalfPlanePair` for the
`x`-axis in the Euclidean plane. -/
theorem not_isHalfPlanePair_empty_euclideanPlane :
    ¬ IsHalfPlanePair euclideanPlaneLines (MetricBetween euclideanPlaneLines euclideanPlaneDist)
      {p : ℝ × ℝ | p.2 = 0} ∅ {p : ℝ × ℝ | p.2 ≠ 0} := by
  intro hp
  obtain ⟨_, h⟩ := hp.nonempty_left
  exact h

end MetricRealization

end PaperLib.HilbertBetweenness
