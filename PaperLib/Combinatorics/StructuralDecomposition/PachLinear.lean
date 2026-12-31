/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.Planarization

import PaperLib.Combinatorics.StructuralDecomposition.PlanarizationFaces

/-!
# The linear crossing inequality for 3-plane drawings

In this file we prove `PaperLib.SimpleGraph.Planarization.pach_linear`, the case of the
Pach–Radoičić–Tardos–Tóth inequality in which each edge has at most three crossings.
In `AckermanCrossing` we deduce the general case by deleting vertices of degree at most one
and edges with at least four crossings.

## Proof

Consider a reduced planarization with no monogons or digons. Write $n$, $m$ and $c$ for
the numbers of vertices, edges and crossings of the drawing.
We want to show that $6c + 103(n-2) - 24m ≥ 0$. To see what charge to put on a face, give
each face of length $d$ with $v$ original corners charge $ad + bv - 103$. The sum of the
face lengths is $2m + 4c$ and there are $2m$ original corners and at least $m+c+2-n$ faces.
Thus the total charge is at most
$$
  (2a + 2b - 103)m + (4a - 103)c + 103(n-2).
$$
Equating coefficients gives $a = 109/4$ and $b = 49/4$. We multiply through by four to
work over the integers. It remains to redistribute the charge $109d + 49v - 412$ so that
each face has nonnegative charge.

Only triangles with at most one original corner have negative charge. For instance, a
triangle whose corners are all crossings needs 85 units. Since two edges may cross more than
once, the face across one of its sides may be another such triangle. This cannot happen
across two of its sides, since extending the third side in both directions would give
four crossings on the same edge (see `terminal_end`).

## Implementation notes

We keep track of the charge at each corner using the dart leaving that corner. Reversing
a dart interchanges the two sides of a transfer across an edge. At a crossing, `strand`
interchanges opposite corners. Hence both kinds of transfer preserve the total charge
(`sum_scores`), even if the same face occurs on both sides of an edge.

## References

* J. Pach, R. Radoičić, G. Tardos and G. Tóth, *Improving the Crossing Lemma by Finding
  More Crossings in Sparse Graphs*, Discrete Comput. Geom. 36 (2006), 527–552,
  Corollary 4.1. [DOI](https://doi.org/10.1007/s00454-006-1264-9).
* For related counting arguments with cells and trails, see M. Goetze, M. Hoffmann,
  I. Rutter and T. Ueckerdt, *Crossing Number of Simple 3-Plane Drawings*, GD 2025,
  LIPIcs 357, article 15. [DOI](https://doi.org/10.4230/LIPIcs.GD.2025.15).
-/

public section

open Equiv Function

namespace PaperLib.SimpleGraph.Planarization

variable {V D : Type*} (P : Planarization V D)

-- F and B move forwards and backwards along the boundary of a face.
local notation "F" => P.face
local notation "B" => P.face.symm
local notation "R" => P.rev
local notation "S" => P.strand
local notation "O" => P.Original

/-- A planarization is *reduced* if every cut is a transverse crossing. -/
abbrev Reduced : Prop := ∀ d, ¬ P.Original d → P.strand d = P.rot (P.rot d)

/-- Reversing an inner segment gives an inner segment. -/
private lemma inner_reverse (d : D) : P.Inner (R d) ↔ P.Inner d := by
  rw [Inner, Inner, P.original_face, P.original_face, P.rev_rev, and_comm]

/-- Every cut of a reduced planarization is a transverse crossing. -/
private lemma transverse_of_reduced (hr : P.Reduced) {d : D} (h : ¬ O d) : P.Transverse d :=
  ⟨h, hr _ h⟩

/-- Both ends of an inner segment of a reduced planarization are transverse crossings. -/
private lemma transverseSide_of_reduced (hr : P.Reduced) {d : D} (hi : P.Inner d) :
    P.TransverseSide d :=
  ⟨P.transverse_of_reduced hr hi.left,
    P.transverse_of_reduced hr ((P.inner_reverse d).mpr hi).left⟩

/-- Extending an inner segment along its strand in both directions, we reach an original
vertex in one step in at least one direction. Otherwise the strand has at least four crossings. -/
private lemma terminal_end (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3) (d : D)
    (hi : P.Inner d) : O (B (R (B d))) ∨ O (F (F (R (F d)))) := by
  obtain ⟨hstart, hend⟩ := P.transverseSide_of_reduced hr hi
  rw [P.turn_twice hstart, P.forward_twice hend, P.original_face]
  by_contra! h
  have h₁ := P.depth_step (P.transverse_of_reduced hr h.left)
  have h₂ := P.depth_step hstart
  have h₃ := P.depth_step (P.transverse_of_reduced hr (P.not_original_strand _ hend.left))
  have h₄ := P.depth_step (P.transverse_of_reduced hr (P.not_original_strand _ h.right))
  rw [P.strand_strand, P.rev_rev] at h₃
  rw [P.strand_strand, P.rev_rev] at h₄
  have := hk (S (R (S (R d))))
  omega

/-!
### Discharging across sides

We only transfer charge across inner sides, i.e. sides joining two crossings. There are
three kinds of faces which can receive charge across such a side.

* An `apex` triangle has one original corner and needs 36 units across the opposite side.
* A `central` triangle has no original corners and needs 85 units in all.
* A `quad` is a quadrilateral with no original corners. It has 24 units to spare, which
  is less than the 36 it may have to give an adjacent `apex` triangle.
-/

private inductive Need
  | apex | central | quad | other
  deriving DecidableEq

open Need

private def cost : Need → ℤ
  | apex => 36
  | central => 29
  | quad => 24
  | other => 0

private lemma cost_bound (x : Need) : cost x + (if x = central then 4 else 0) ≤ 36 := by
  cases x <;> decide

open Classical in
private noncomputable def need (d : D) : Need :=
  if P.Inner d then
    if F (F (F d)) = d then
      if O (F (F d)) then apex else central
    else if F (F (F (F d))) = d ∧ ¬ O (F (F d)) ∧ ¬ O (F (F (F d))) then quad
    else other
  else other

private lemma apex_iff {d : D} : P.need d = apex ↔ P.Inner d ∧ F (F (F d)) = d ∧ O (F (F d)) := by
  unfold need
  split_ifs <;> grind only

private lemma central_iff {d : D} :
    P.need d = central ↔ P.Inner d ∧ F (F (F d)) = d ∧ ¬ O (F (F d)) := by
  unfold need
  split_ifs <;> grind only

private lemma quad_iff {d : D} :
    P.need d = quad ↔ P.Inner d ∧ F (F (F d)) ≠ d ∧ F (F (F (F d))) = d ∧
      ¬ O (F (F d)) ∧ ¬ O (F (F (F d))) := by
  unfold need
  split_ifs <;> grind only

private lemma quad_next {d : D} (h : P.need d = quad) : P.need (F d) = quad := by
  obtain ⟨hi, ht, hq, h₂, h₃⟩ := P.quad_iff.mp h
  refine P.quad_iff.mpr ⟨⟨hi.right, h₂⟩, fun e ↦ ht (P.face.injective e), congrArg F hq, h₃, ?_⟩
  rw [hq]
  exact hi.left

private lemma central_next {d : D} (h : P.need d = central) : P.need (F d) = central := by
  obtain ⟨hi, ht, h₂⟩ := P.central_iff.mp h
  refine P.central_iff.mpr ⟨⟨hi.right, h₂⟩, congrArg F ht, ?_⟩
  rw [ht]
  exact hi.left

private lemma apex_converges {d : D} (h : P.need d = apex) : P.Converge d := by
  obtain ⟨-, ht, ho⟩ := P.apex_iff.mp h
  exact P.converge_of_apex (P.face.symm_apply_eq.mpr ht.symm).symm ho

private lemma no_triangle (hr : P.Reduced) {d : D}
    (hc : P.Converge d) : P.need (R d) ≠ apex ∧ P.need (R d) ≠ central := by
  have h (hi : P.Inner (R d)) (ht : F (F (F (R d))) = R d) : False :=
    P.triangle_diverges (P.transverseSide_of_reduced hr hi) ht (P.transverse_of_reduced hr)
      (by rwa [P.rev_rev])
  rw [Ne, Ne, P.apex_iff, P.central_iff]
  exact ⟨fun ⟨hi, ht, _⟩ ↦ h hi ht, fun ⟨hi, ht, _⟩ ↦ h hi ht⟩

private lemma no_apex (hr : P.Reduced) {d : D}
    (hc : P.need d = central) : P.need (R d) ≠ apex := by
  intro h
  exact (P.no_triangle hr (P.apex_converges h)).right (by rwa [P.rev_rev])

private lemma central_back {d : D} (h : P.need d = central) :
    ¬ O (B d) ∧ P.need (B d) = central := by
  obtain ⟨-, ht, ho⟩ := P.central_iff.mp h
  have hb : B d = F (F d) := P.face.symm_apply_eq.mpr ht.symm
  rw [hb]
  exact ⟨ho, P.central_next (P.central_next h)⟩

private lemma outer_arm {d : D} (h : O (B d) ∨ O (F (F d))) :
    P.need d = apex ∨ P.need d = other := by
  cases he : P.need d with
  | central =>
    obtain ⟨-, -, h₂⟩ := P.central_iff.mp he
    exact (h.elim (P.central_back he).left h₂).elim
  | quad =>
    obtain ⟨-, -, hq, h₂, h₃⟩ := P.quad_iff.mp he
    have hb : B d = F (F (F d)) := P.face.symm_apply_eq.mpr hq.symm
    rw [hb] at h
    exact (h.elim h₃ h₂).elim
  | apex => exact Or.inl rfl
  | other => exact Or.inr rfl

/-- A side is *wide* if the preceding and following sides on its face both lead to
original vertices. -/
private def Wide (d : D) : Prop := O (B d) ∧ O (F (F d))

open Classical in
/-- The charge requested by the face of `d` from the face of `R d` across their common side.

A central triangle requests nothing from another central triangle and requests more across
a side which is wide on the other face. A quadrilateral of type `quad` requests charge from
another such quadrilateral only if it has an apex triangle across its opposite side. -/
private noncomputable def request (d : D) : ℤ :=
  match P.need d with
  | apex => 36
  | central =>
    if P.need (R d) = central then 0 else if P.Wide (R d) then 57 else 29
  | quad =>
    match P.need (R d) with
    | apex | central => 0
    | quad => if P.need (R (F (F d))) = apex then 24 else 0
    | other => 24
  | other => 0

private noncomputable def receipt (d : D) : ℤ := P.request d - P.request (R d)

open Classical in
private lemma request_bounds (d : D) : 0 ≤ P.request d ∧
    P.request d ≤ if P.Wide (R d) then 57 else cost (P.need d) := by
  rw [request]
  cases P.need d with
  | apex | other =>
    dsimp only [cost]
    split <;> decide
  | central =>
    dsimp only [cost]
    split_ifs <;> decide
  | quad => cases P.need (R d) <;> dsimp only [cost] <;> split_ifs <;> decide

open Classical in
private lemma receipt_lower (d : D) :
    -(if P.Wide d then 57 else cost (P.need (R d))) ≤ P.receipt d := by
  have hu := (P.request_bounds (R d)).right
  rw [P.rev_rev] at hu
  have hl := (P.request_bounds d).left
  rw [receipt]
  omega

private lemma narrow_side {d : D} (h : ¬ P.Wide d) :
    (if P.need (R d) = central then 4 else 0) ≤ P.receipt d + 36 := by
  have hr := P.receipt_lower d
  rw [ite_eq_right h] at hr
  have := cost_bound (P.need (R d))
  omega

private lemma receipt_outer {d : D} (h : ¬ P.Inner d) : P.receipt d = 0 := by
  have hn := mt (P.inner_reverse d).mp h
  simp [receipt, request, need, h, hn]

private lemma no_request_of_converge (hr : P.Reduced) {d : D}
    (hc : P.Converge d) (hd : P.need d ≠ other) :
    P.request (R d) = 0 := by
  obtain ⟨ha, hb⟩ := P.no_triangle hr hc
  rw [request, P.rev_rev]
  cases he : P.need (R d) with
  | apex => exact (ha he).elim
  | central => exact (hb he).elim
  | other => rfl
  | quad =>
    obtain ⟨hi, -, hq, -⟩ := P.quad_iff.mp he
    have hc' := P.quad_converges (P.transverseSide_of_reduced hr hi) hq (by rwa [P.rev_rev])
    have hn := (P.no_triangle hr hc').left
    cases hneed : P.need d with
    | other => exact (hd hneed).elim
    | _ => simp only [ite_eq_right hn]

private lemma receipt_apex (hr : P.Reduced) {d : D}
    (h : P.need d = apex) : P.receipt d = 36 := by
  rw [receipt, P.no_request_of_converge hr (P.apex_converges h) (by rw [h]; decide), request, h]
  rfl

open Classical in
private lemma receipt_central (hr : P.Reduced) {d : D}
    (h : P.need d = central) :
    P.receipt d = if P.need (R d) = central then 0 else if P.Wide (R d) then 57 else 29 := by
  have hn := P.no_apex hr h
  have hz : P.request (R d) = 0 := by
    rw [request, P.rev_rev, h]
    cases he : P.need (R d) with
    | apex => exact (hn he).elim
    | _ => rfl
  rw [receipt, hz, sub_zero, request, h]

private lemma quad_lower {d : D} (h : P.need d = quad) : -36 ≤ P.receipt d := by
  obtain ⟨-, -, -, h₂, -⟩ := P.quad_iff.mp h
  have hn : ¬ P.Wide d := fun hw ↦ h₂ hw.right
  have := P.narrow_side hn
  split_ifs at this <;> omega

private lemma quad_opposite (hr : P.Reduced) {d : D}
    (h : P.need d = quad) (ht : P.need (R (F (F d))) = apex) : P.receipt d = 24 := by
  obtain ⟨hi, -, hq, -⟩ := P.quad_iff.mp (P.quad_next (P.quad_next h))
  have hc := P.quad_converges (P.transverseSide_of_reduced hr hi) hq (P.apex_converges ht)
  obtain ⟨-, -, he, -⟩ := P.quad_iff.mp h
  rw [he] at hc
  have hn := P.no_triangle hr hc
  rw [receipt, P.no_request_of_converge hr hc (by rw [h]; decide), sub_zero, request, h]
  cases he : P.need (R d) with
  | apex => exact (hn.left he).elim
  | central => exact (hn.right he).elim
  | _ => simp only [ite_eq_left ht]

private lemma quad_other {d : D} (h : P.need d = quad) (ho : P.need (R d) = other) :
    P.receipt d = 24 := by
  simp [receipt, request, h, ho]

/-- A quadrilateral with no original corners loses at most 12 units across each pair of
opposite sides, hence at most 24 in all. -/
private lemma quad_pair (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3)
    {d : D} (h : P.need d = quad) : -12 ≤ P.receipt d + P.receipt (F (F d)) := by
  have h' := P.quad_next h
  have h'' := P.quad_next h'
  have lo := P.quad_lower h
  have lo' := P.quad_lower h''
  have he := P.terminal_end hr hk (F d) (P.quad_iff.mp h').left
  rw [P.face.symm_apply_apply] at he
  rcases he with he | he
  · rcases P.outer_arm (Or.inl he) with ht | ht
    · obtain ⟨-, -, hq, -⟩ := P.quad_iff.mp h
      rw [P.quad_opposite hr h'' (by rwa [hq])]
      omega
    · rw [P.quad_other h ht]
      omega
  · rcases P.outer_arm (Or.inr he) with ht | ht
    · rw [P.quad_opposite hr h ht]
      omega
    · rw [P.quad_other h'' ht]
      omega

/-!
### Discharging across corners

Call a segment *outer* if at least one endpoint is an original vertex.
At a crossing, a corner between two outer segments gives 13 units to the opposite corner.
A corner between an outer and an inner segment gives 4 units if there is a central triangle
across the inner segment. We use these transfers in the proof for pentagons below.
-/

open Classical in
private noncomputable def corner (d : D) : ℤ :=
  if O d then 0
  else if O (B d) then
    if O (F d) then 13 else if P.need (R d) = central then 4 else 0
  else if O (F d) ∧ P.need (R (B d)) = central then 4 else 0

open Classical in
private noncomputable def vertex (d : D) : ℤ := if O d then 1 else 0

/-- The charge at the corner of `d` after discharging. We still have to subtract 412
once per face. -/
private noncomputable def score (d : D) : ℤ :=
  109 + 49 * P.vertex d + P.receipt d - P.corner d + P.corner (S d)

private lemma corner_bounds (d : D) : 0 ≤ P.corner d ∧ P.corner d ≤ 13 := by
  unfold corner
  split_ifs <;> decide

private lemma vertex_bounds (d : D) : 0 ≤ P.vertex d ∧ P.vertex d ≤ 1 := by
  unfold vertex
  split <;> decide

private lemma vertex_eq_one {d : D} (h : O d) : P.vertex d = 1 := ite_eq_left h

private lemma vertex_eq_zero {d : D} (h : ¬ O d) : P.vertex d = 0 := ite_eq_right h

private lemma not_original_of_zero {d : D} (h : P.vertex d = 0) : ¬ O d := by
  intro ho
  rw [P.vertex_eq_one ho] at h
  contradiction

private lemma score_vertex {d : D} (h : O d) : P.score d = 158 := by
  have hi : ¬ P.Inner d := fun he ↦ he.left h
  rw [score, P.receipt_outer hi, show S d = d from h, vertex, ite_eq_left h]
  omega

private lemma score_before_vertex {d : D} (h : O (F d)) : 96 ≤ P.score d := by
  rw [score, P.receipt_outer (fun hi ↦ hi.right h)]
  have := P.corner_bounds d
  have := P.corner_bounds (S d)
  have := P.vertex_bounds d
  omega

/-- An original corner starts with 158 units. We can use 25 of these to bring the
following corner up to 73, even if it gives away $57 + 4$ of its 109 units. -/
private lemma score_lower (d : D) :
    73 + 85 * P.vertex d - 25 * P.vertex (B d) ≤ P.score d := by
  have := P.vertex_bounds (B d)
  by_cases ho : O d
  · rw [P.score_vertex ho, vertex, ite_eq_left ho]
    omega
  rw [vertex, ite_eq_right ho]
  by_cases hf : O (F d)
  · have := P.score_before_vertex hf
    omega
  have := (P.corner_bounds (S d)).left
  rw [score, P.vertex_eq_zero ho, corner, ite_eq_right ho]
  by_cases hb : O (B d)
  · rw [P.vertex_eq_one hb, ite_eq_left hb, ite_eq_right hf]
    have hpay := P.receipt_lower d
    have hc := cost_bound (P.need (R d))
    split_ifs at hpay hc ⊢ <;> omega
  · rw [ite_eq_right hb, ite_eq_right (show ¬ (O (F d) ∧ P.need (R (B d)) = central)
      from fun h ↦ hf h.left)]
    have := P.narrow_side (d := d) (fun h ↦ hb h.left)
    split_ifs at this <;> omega

private lemma score_base (d : D) : 109 + P.receipt d - P.corner d ≤ P.score d := by
  rw [score]
  have := (P.vertex_bounds d).left
  have := (P.corner_bounds (S d)).left
  omega

private lemma no_corner {d : D} (h : ¬ O (B d)) (h' : ¬ O (F d)) :
    109 + P.receipt d ≤ P.score d := by
  have hl := P.score_base d
  simp only [corner, h, h', false_and, ↓reduceIte, ite_self, sub_zero] at hl
  exact hl

/-! ### Triangles and quadrilaterals -/

private lemma apex_total (hr : P.Reduced) {d : D} (h : P.need d = apex) :
    412 ≤ P.score d + P.score (F d) + P.score (F (F d)) := by
  obtain ⟨hi, ht, ho⟩ := P.apex_iff.mp h
  have hb : B d = F (F d) := P.face.symm_apply_eq.mpr ht.symm
  have hn := (P.no_triangle hr (P.apex_converges h)).right
  have l := P.score_base d
  have l' := P.score_base (F d)
  rw [P.receipt_apex hr h, corner, hb] at l
  rw [P.receipt_outer (fun ha ↦ ha.right ho), corner, P.face.symm_apply_apply] at l'
  simp only [hi.left, hi.right, iff_true_intro ho, hn, ↓reduceIte, true_and] at l l'
  rw [P.score_vertex ho]
  omega

/-- Across a side of a central triangle we receive at least $57/2$ units for each
of the two adjacent sides on the neighboring face which leads to an original vertex. -/
private lemma central_payment (hr : P.Reduced) {d : D} (h : P.need d = central) :
    57 * (P.vertex (B (R d)) + P.vertex (F (F (R d)))) ≤ 2 * P.receipt d := by
  rw [P.receipt_central hr h]
  by_cases hc : P.need (R d) = central
  · obtain ⟨-, -, h₂⟩ := P.central_iff.mp hc
    rw [ite_eq_left hc, P.vertex_eq_zero (P.central_back hc).left, P.vertex_eq_zero h₂]
    decide
  rw [ite_eq_right hc]
  unfold Wide vertex
  split_ifs <;> first | decide | grind only

private lemma one_outer {a b : D} (h : O a ∨ O b) : 1 ≤ P.vertex a + P.vertex b := by
  rcases h with ha | hb
  · rw [P.vertex_eq_one ha]
    exact le_add_of_nonneg_right (P.vertex_bounds b).left
  · rw [P.vertex_eq_one hb]
    exact le_add_of_nonneg_left (P.vertex_bounds a).left

private lemma central_score (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3) {d : D}
    (h : P.need d = central) : 412 ≤ P.score d + P.score (F d) + P.score (F (F d)) := by
  obtain ⟨hi, ht, hn⟩ := P.central_iff.mp h
  have hb : B d = F (F d) := P.face.symm_apply_eq.mpr ht.symm
  have := P.no_corner (d := d) (by rwa [hb]) hi.right
  have := P.no_corner (d := F d) (by rw [P.face.symm_apply_apply]; exact hi.left) hn
  have := P.no_corner (d := F (F d)) (by rw [P.face.symm_apply_apply]; exact hi.right)
    (by rw [ht]; exact hi.left)
  -- Each side of the triangle has at least one continuation to an original vertex.
  -- Thus twice the charge received is at least 3 * 57 > 2 * 85.
  have h₁ := P.central_next h
  have h₂ := P.central_next h₁
  have e := P.one_outer (P.terminal_end hr hk d hi)
  have e₁ := P.one_outer (P.terminal_end hr hk (F d) (P.central_iff.mp h₁).left)
  have e₂ := P.one_outer (P.terminal_end hr hk (F (F d)) (P.central_iff.mp h₂).left)
  simp only [hb, P.face.symm_apply_apply, ht] at e e₁ e₂
  have := P.central_payment hr h
  have := P.central_payment hr h₁
  have := P.central_payment hr h₂
  omega

private lemma two_vertices {d : D} (h₁ : O (F d)) (h₂ : O (F (F d))) :
    412 ≤ P.score d + P.score (F d) + P.score (F (F d)) := by
  rw [P.score_vertex h₁, P.score_vertex h₂]
  have := P.score_before_vertex h₁
  omega

private lemma triangle_score (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3) {d : D}
    (ht : F (F (F d)) = d) : 412 ≤ P.score d + P.score (F d) + P.score (F (F d)) := by
  have cycle₁ := congrArg F ht
  have cycle₂ := congrArg F cycle₁
  by_cases h₀ : O d
  · have h₃ : O (F (F (F d))) := by rwa [ht]
    by_cases h₁ : O (F d)
    · have := P.two_vertices h₃ (by rwa [ht])
      simp only [ht] at this
      omega
    by_cases h₂ : O (F (F d))
    · have := P.two_vertices h₂ h₃
      rw [ht] at this
      omega
    have := P.apex_total hr (P.apex_iff.mpr ⟨⟨h₁, h₂⟩, cycle₁, h₃⟩)
    rw [ht] at this
    omega
  by_cases h₁ : O (F d)
  · by_cases h₂ : O (F (F d))
    · exact P.two_vertices h₁ h₂
    have h₃ : ¬ O (F (F (F d))) := by rwa [ht]
    have := P.apex_total hr (P.apex_iff.mpr ⟨⟨h₂, h₃⟩, cycle₂, by rwa [ht]⟩)
    simp only [ht] at this
    omega
  by_cases h₂ : O (F (F d))
  · exact P.apex_total hr (P.apex_iff.mpr ⟨⟨h₀, h₁⟩, ht, h₂⟩)
  · exact P.central_score hr hk (P.central_iff.mpr ⟨⟨h₀, h₁⟩, ht, h₂⟩)

private lemma empty_quad (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3) {d : D}
    (h : P.need d = quad) :
    412 ≤ P.score d + P.score (F d) + P.score (F (F d)) + P.score (F (F (F d))) := by
  obtain ⟨hi, -, hq, h₂, h₃⟩ := P.quad_iff.mp h
  have hb : B d = F (F (F d)) := P.face.symm_apply_eq.mpr hq.symm
  have := P.no_corner (d := d) (by rwa [hb]) hi.right
  have := P.no_corner (d := F d) (by rw [P.face.symm_apply_apply]; exact hi.left) h₂
  have := P.no_corner (d := F (F d)) (by rw [P.face.symm_apply_apply]; exact hi.right) h₃
  have := P.no_corner (d := F (F (F d))) (by rwa [P.face.symm_apply_apply])
    (by rw [hq]; exact hi.left)
  have := P.quad_pair hr hk h
  have := P.quad_pair hr hk (P.quad_next h)
  omega

private lemma one_vertex_quad {d : D} (hq : F (F (F (F d))) = d)
    (h₀ : O d) (h₁ : ¬ O (F d)) (h₂ : ¬ O (F (F d))) (h₃ : ¬ O (F (F (F d)))) :
    412 ≤ P.score d + P.score (F d) + P.score (F (F d)) + P.score (F (F (F d))) := by
  have p := P.narrow_side (d := F d) (fun hw ↦ h₃ hw.right)
  have p' := P.narrow_side (d := F (F d)) (fun hw ↦ h₁ (by
    simpa only [P.face.symm_apply_apply] using hw.left))
  have l := P.score_base (F d)
  have l' := P.no_corner (d := F (F d)) (by rwa [P.face.symm_apply_apply]) h₃
  have l'' := P.score_base (F (F (F d)))
  have hi : ¬ P.Inner (F (F (F d))) := fun hi ↦ hi.right (by rwa [hq])
  rw [P.receipt_outer hi] at l''
  simp only [corner, P.face.symm_apply_apply, hq, iff_true_intro h₀, h₁, h₂, h₃, ↓reduceIte,
    true_and] at l l''
  rw [P.score_vertex h₀]
  omega

private lemma vertex_quad {d : D} (hq : F (F (F (F d))) = d) (h₀ : O d)
    (hv : P.vertex d + P.vertex (F d) + P.vertex (F (F d)) + P.vertex (F (F (F d))) ≤ 1) :
    412 ≤ P.score d + P.score (F d) + P.score (F (F d)) + P.score (F (F (F d))) := by
  rw [P.vertex_eq_one h₀] at hv
  have h₁ := P.vertex_bounds (F d)
  have h₂ := P.vertex_bounds (F (F d))
  have h₃ := P.vertex_bounds (F (F (F d)))
  apply P.one_vertex_quad hq h₀ <;> apply P.not_original_of_zero <;> omega

private lemma quadrilateral_score (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3) {d : D}
    (hq : F (F (F (F d))) = d) (ht : F (F (F d)) ≠ d)
    (hv : P.vertex d + P.vertex (F d) + P.vertex (F (F d)) + P.vertex (F (F (F d))) ≤ 1) :
    412 ≤ P.score d + P.score (F d) + P.score (F (F d)) + P.score (F (F (F d))) := by
  by_cases h₀ : O d
  · exact P.vertex_quad hq h₀ hv
  by_cases h₁ : O (F d)
  · have := P.vertex_quad (congrArg F hq) h₁ (by simp only [hq]; omega)
    rw [hq] at this
    omega
  by_cases h₂ : O (F (F d))
  · have := P.vertex_quad (congrArg F (congrArg F hq)) h₂ (by simp only [hq]; omega)
    simp only [hq] at this
    omega
  by_cases h₃ : O (F (F (F d)))
  · have := P.vertex_quad (congrArg F (congrArg F (congrArg F hq))) h₃ (by simp only [hq]; omega)
    simp only [hq] at this
    omega
  exact P.empty_quad hr hk (P.quad_iff.mpr ⟨⟨h₀, h₁⟩, ht, hq, h₂, h₃⟩)

/-!
### Pentagons with no original corners

A pentagon with no original corners can give away $5 · 109 - 412 = 133$ units. We group
the requests across consecutive sides in pairs so as to take account of the charge received
at the common corner (`rebate`).

By `terminal_end`, of any two sides at distance two at least one has a light request
(`separated`). Hence some three consecutive requests are light. The two pairs they form
cost at most 46 each and the other three pairs cost at most 172 in total. As we have counted
each side and each rebate twice, the net cost is at most $(2 · 46 + 172)/2 = 132$.
-/

private def rebate (x y : Need) : ℤ :=
  if x = apex then if y = apex then 13 else if y = central then 4 else 0
  else if x = central ∧ y = apex then 4 else 0

open Classical in
private lemma opposite_corner (hr : P.Reduced) {d : D} (h : ¬ O d) :
    P.corner (S d) =
      if O (F (F (R d))) then
        if O (B (R (B d))) then 13 else if P.need (B (R (B d))) = central then 4 else 0
      else if O (B (R (B d))) ∧ P.need (F (R d)) = central then 4 else 0 := by
  have hb := P.prev_strand (P.transverse_of_reduced hr h)
  rw [corner, ite_eq_right (P.not_original_strand d h), hb, P.rev_rev,
    P.original_face (S d), ← P.original_face (F (R d)), P.turn_twice (P.transverse_of_reduced hr h)]

private lemma apex_back {d : D} (h : P.need d = apex) : O (B d) := by
  obtain ⟨-, ht, ho⟩ := P.apex_iff.mp h
  have hb : B d = F (F d) := P.face.symm_apply_eq.mpr ht.symm
  rwa [hb]

private lemma corner_rebate (hr : P.Reduced) {d : D} (h : ¬ O d) :
    rebate (P.need (R (B d))) (P.need (R d)) ≤ P.corner (S d) := by
  have hn := (P.corner_bounds (S d)).left
  rw [rebate]
  split_ifs with hl ht hc hh
  · obtain ⟨-, -, h₂⟩ := P.apex_iff.mp ht
    rw [P.opposite_corner hr h, ite_eq_left h₂, ite_eq_left (P.apex_back hl)]
  · obtain ⟨-, -, h₂⟩ := P.central_iff.mp hc
    rw [P.opposite_corner hr h, ite_eq_right h₂,
      ite_eq_left (And.intro (P.apex_back hl) (P.central_next hc))]
  · exact hn
  · obtain ⟨-, -, h₂⟩ := P.apex_iff.mp hh.right
    obtain ⟨hn, hc⟩ := P.central_back hh.left
    rw [P.opposite_corner hr h, ite_eq_left h₂, ite_eq_right hn, ite_eq_left hc]
  · exact hn

private lemma empty_side (hr : P.Reduced) {d : D}
    (hb : ¬ O (B d)) (h : ¬ O d) (hf : ¬ O (F d)) :
    109 - cost (P.need (R d)) + rebate (P.need (R (B d))) (P.need (R d)) ≤ P.score d := by
  have hu := P.receipt_lower d
  rw [ite_eq_right (show ¬ P.Wide d from fun hw ↦ hb hw.left)] at hu
  have := P.corner_rebate hr h
  rw [score, P.vertex_eq_zero h, corner]
  simp only [hb, h, hf, false_and, ↓reduceIte]
  omega

/-- A request is *light* if it is of type `apex` or `other`. This holds in particular
if either of the two neighboring sides on the requesting face leads to an original vertex. -/
private def Light (x : Need) : Prop := x = apex ∨ x = other

private lemma separated (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3) {d : D} (hi : P.Inner d) :
    Light (P.need (R (B d))) ∨ Light (P.need (R (F d))) := by
  rcases P.terminal_end hr hk d hi with h | h
  · exact Or.inl (P.outer_arm (Or.inl h))
  · exact Or.inr (P.outer_arm (Or.inr h))

-- Count both sides incident to the corner, so we also count the rebate twice.
private def pairCost (a b : Need) : ℤ := cost a + cost b - 2 * rebate a b

private lemma light_pair {a b : Need} (ha : Light a) (hb : Light b) : pairCost a b ≤ 46 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private lemma light_end {a : Need} (ha : Light a) (b : Need) :
    pairCost a b + cost b ≤ 86 ∧ cost b + pairCost b a ≤ 86 := by
  rcases ha with rfl | rfl <;> cases b <;> decide

-- Ignore the rebate at the middle corner and apply `light_end` at each end.
private lemma light_path {a d : Need} (ha : Light a) (hd : Light d) (b c : Need) :
    pairCost a b + pairCost b c + pairCost c d ≤ 172 := by
  have hl := (light_end ha b).left
  have hr := (light_end hd c).right
  have : 0 ≤ rebate b c := by
    unfold rebate
    split_ifs <;> decide
  unfold pairCost at hl hr ⊢
  omega

private lemma three_light {a b c : Need} (ha : Light a) (hb : Light b) (hc : Light c)
    (d e : Need) :
    pairCost a b + pairCost b c + pairCost c d + pairCost d e + pairCost e a ≤ 264 := by
  have := light_pair ha hb
  have := light_pair hb hc
  have := light_path hc ha d e
  omega

private lemma pentagon_cost {a b c d e : Need}
    (ha : Light e ∨ Light b) (hb : Light a ∨ Light c) (hc : Light b ∨ Light d)
    (hd : Light c ∨ Light e) (he : Light d ∨ Light a) :
    pairCost a b + pairCost b c + pairCost c d + pairCost d e + pairCost e a ≤ 264 := by
  have h : (Light a ∧ Light b ∧ Light c) ∨ (Light b ∧ Light c ∧ Light d) ∨
      (Light c ∧ Light d ∧ Light e) ∨ (Light d ∧ Light e ∧ Light a) ∨
      (Light e ∧ Light a ∧ Light b) := by grind only
  rcases h with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · exact three_light x y z d e
  · have := three_light x y z e a
    omega
  · have := three_light x y z a b
    omega
  · have := three_light x y z b c
    omega
  · have := three_light x y z c d
    omega

private lemma empty_pentagon (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3) {d : D}
    (hp : F (F (F (F (F d)))) = d) (h₀ : ¬ O d) (h₁ : ¬ O (F d)) (h₂ : ¬ O (F (F d)))
    (h₃ : ¬ O (F (F (F d)))) (h₄ : ¬ O (F (F (F (F d))))) :
    412 ≤ P.score d + P.score (F d) + P.score (F (F d)) + P.score (F (F (F d))) +
      P.score (F (F (F (F d)))) := by
  have hb : B d = F (F (F (F d))) := P.face.symm_apply_eq.mpr hp.symm
  have h₅ : ¬ O (F (F (F (F (F d))))) := by rwa [hp]
  have s₀ := P.separated hr hk (d := d) ⟨h₀, h₁⟩
  have s₁ := P.separated hr hk (d := F d) ⟨h₁, h₂⟩
  have s₂ := P.separated hr hk (d := F (F d)) ⟨h₂, h₃⟩
  have s₃ := P.separated hr hk (d := F (F (F d))) ⟨h₃, h₄⟩
  have s₄ := P.separated hr hk (d := F (F (F (F d)))) ⟨h₄, h₅⟩
  simp only [P.face.symm_apply_apply, hb, hp] at s₀ s₁ s₂ s₃ s₄
  have hcost := pentagon_cost s₀ s₁ s₂ s₃ s₄
  unfold pairCost at hcost
  have l₀ := P.empty_side hr (d := d) (by rwa [hb]) h₀ h₁
  have l₁ := P.empty_side hr (d := F d) (by rwa [P.face.symm_apply_apply]) h₁ h₂
  have l₂ := P.empty_side hr (d := F (F d)) (by rwa [P.face.symm_apply_apply]) h₂ h₃
  have l₃ := P.empty_side hr (d := F (F (F d))) (by rwa [P.face.symm_apply_apply]) h₃ h₄
  have l₄ := P.empty_side hr (d := F (F (F (F d)))) (by rwa [P.face.symm_apply_apply]) h₄ h₅
  simp only [P.face.symm_apply_apply, hb] at l₀ l₁ l₂ l₃ l₄
  omega

private lemma pentagon_score (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3) {d : D}
    (hp : F (F (F (F (F d)))) = d)
    (hv : P.vertex d + P.vertex (F d) + P.vertex (F (F d)) + P.vertex (F (F (F d))) +
      P.vertex (F (F (F (F d)))) ≤ 0) :
    412 ≤ P.score d + P.score (F d) + P.score (F (F d)) + P.score (F (F (F d))) +
      P.score (F (F (F (F d)))) := by
  have h₀ := P.vertex_bounds d
  have h₁ := P.vertex_bounds (F d)
  have h₂ := P.vertex_bounds (F (F d))
  have h₃ := P.vertex_bounds (F (F (F d)))
  have h₄ := P.vertex_bounds (F (F (F (F d))))
  apply P.empty_pentagon hr hk hp <;> apply P.not_original_of_zero <;> omega

/-! ### Total charge of a face -/

/-- A face of length $d$ with $v$ original corners has score at least $73d + 60v$.
This is at least 412 for $d ≥ 6$, for pentagons with an original corner and for quadrilaterals
with at least two original corners. -/
private lemma face_floor [Fintype D] (d : D) :
    73 * (minimalPeriod F d : ℤ) + 60 * P.total P.vertex d ≤ P.total P.score d := by
  have hb := total_shift_prev (P := P) P.vertex d
  have hs := Finset.sum_le_sum (s := P.boundary d) fun x _ ↦ P.score_lower x
  simp only [total, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, card_boundary, nsmul_eq_mul] at hb hs ⊢
  omega

private lemma face_score [Fintype D] (hr : P.Reduced) (hk : ∀ d, P.depth d ≤ 3)
    (hf : ∀ d, (F * F) d ≠ d) (d : D) :
    412 ≤ P.total P.score d := by
  have hv : 0 ≤ P.total P.vertex d := Finset.sum_nonneg fun _ _ ↦ (P.vertex_bounds _).left
  have hfloor := P.face_floor d
  by_contra hn
  simp only [total_range] at hn hfloor hv
  have hp := minimalPeriod_pos_of_mem_periodicPts (P.face.injective.mem_periodicPts d)
  have he : (F ^ minimalPeriod F d) d = d := by rw [Perm.coe_pow, iterate_minimalPeriod]
  have h₁ : F d ≠ d := fun hx ↦ hf d (by rw [Perm.mul_apply, hx, hx])
  have hs : minimalPeriod F d = 1 ∨ minimalPeriod F d = 2 ∨ minimalPeriod F d = 3 ∨
      minimalPeriod F d = 4 ∨ minimalPeriod F d = 5 := by omega
  rcases hs with hs | hs | hs | hs | hs <;> rw [hs] at he hfloor hn <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Perm.coe_pow,
      iterate_succ_apply', iterate_zero_apply] at he hfloor hn
  · exact h₁ he
  · exact hf d he
  · exact hn (P.triangle_score hr hk he)
  · exact hn (P.quadrilateral_score hr hk he (fun ht ↦ h₁ ((congrArg F ht).symm.trans he))
      (by omega))
  · exact hn (P.pentagon_score hr hk he (by omega))

private lemma sum_scores [Fintype D] :
    ∑ d, P.score d = 109 * (Nat.card D : ℤ) + 49 * (Nat.card {d // O d} : ℤ) := by
  classical
  have hv : ∑ d, P.vertex d = (Nat.card {d // O d} : ℤ) := by
    simp only [vertex, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [score, receipt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Equiv.sum_comp R P.request, Equiv.sum_comp S P.corner, hv, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  omega

/-- The linear crossing inequality $24m ≤ 6c + 103(n-2)$ for a reduced 3-plane map
with no monogons or digons. Here we count the $2m$ darts at original vertices and the
$4c$ darts at crossings, so the inequality is multiplied by two. -/
theorem pach_linear [Finite D] {n : ℕ} (he : P.HasEulerBound n) (hr : P.Reduced)
    (hk : ∀ d, P.depth d ≤ 3)
    (hf : ∀ d, (P.face * P.face) d ≠ d) :
    24 * Nat.card {d // P.Original d} + 412 ≤
      3 * Nat.card {d // P.Crossing d} + 206 * n := by
  let := Fintype.ofFinite D
  have hs := P.mul_orbitCount_le_sum (P.face_score hr hk hf)
  rw [P.sum_scores] at hs
  have hc := P.card_darts (fun d hd ↦ ⟨hd, fun h ↦ hd ((hr d hd).trans h)⟩)
  unfold HasEulerBound at he
  omega

end PaperLib.SimpleGraph.Planarization
