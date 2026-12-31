/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
Aaron Büngener, A Simplified Proof for the Edge-Density of 4-Planar Graphs,
https://arxiv.org/abs/2509.20999v3 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
We allocate charge along runs of triangles in a rotation system. -/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarizationFaces

/-!
# Discharging in a 4-plane drawing

We adapt the first part of Büngener's discharging argument to a planarization in which we
have marked some isolated triples of pairwise crossing edges. We call the unmarked edges
ordinary and assume that no three of them cross in pairs (`TriangleFreeOutside`).

A face bounded by ordinary edges starts with $18d + 12r$ units of charge, where $d$ is
its length and $r$ is the number of original corners. We want each face to end up with at
least $72$. Since a triangle with three crossing corners would give three pairwise crossing
edges (`triangle_apex`), only triangles with one original vertex start with too little charge.

Such a triangle needs $6$ units. It gets at least $2$ across the two sides incident to the
original vertex (`collected_bounds`) and the rest across the third side, called its base.
We record the net effect on each dart in `balance` and sum over all darts in `sum_balance`.

We count corners with multiplicity throughout, so the boundary walk of a face need not be
a cycle.

## References

* A. Büngener, [arXiv:2509.20999v3](https://arxiv.org/abs/2509.20999v3), §3, steps 1–3
  and Propositions 8–10, for the transfer through strips of quadrilaterals.
-/

public section

namespace PaperLib.SimpleGraph.Planarization

variable {V D : Type*} (P : Planarization V D)

/-- `IsolatedTriples P T` means that the `T i` are pairwise disjoint triples of pairwise
crossing edges of `P`, each with six distinct endpoints. Any edge crossing an edge of `T i`
itself belongs to `T i`. -/
structure IsolatedTriples {ι : Type*} (P : Planarization V D) (T : ι → Set (Sym2 V)) : Prop where
  unique : ∀ ⦃i j e⦄, e ∈ T i → e ∈ T j → i = j
  contact : ∀ i ⦃e f⦄, e ∈ T i → f ∈ T i → e ≠ f → P.Crosses e f
  closed : ∀ i d, ¬ P.Original d → (P.edge (P.rot d) ∈ T i ↔ P.edge d ∈ T i)
  ends : ∀ i ⦃d e⦄, P.edge d ∈ T i → P.edge e ∈ T i → P.Original d → P.Original e →
    P.tail d = P.tail e → d = e
  six : ∀ i, Nat.card {d // P.edge d ∈ T i ∧ P.Original d} = 6

/-- `InTriple T e` means that `e` belongs to one of the triples in `T`. -/
abbrev InTriple {ι : Type*} (T : ι → Set (Sym2 V)) (e : Sym2 V) : Prop := ∃ i, e ∈ T i

/-- The hypotheses on a planarization used in the discharging argument. In particular,
the crossing graph induced by the unmarked edges is triangle-free. We allow two marked
strands to meet tangentially. -/
structure TriangleFreeOutside (mark : Sym2 V → Prop) : Prop where
  /-- Every vertex of the planarization is either an original vertex or a crossing. -/
  crossing : ∀ d, ¬ P.Original d → P.Crossing d
  /-- A marked strand can meet an ordinary strand only at an original vertex. -/
  mark_rot : ∀ d, ¬ P.Original d → (mark (P.edge (P.rot d)) ↔ mark (P.edge d))
  /-- At an ordinary crossing the two strands alternate in the cyclic order. -/
  transverse : ∀ d, ¬ mark (P.edge d) → ¬ P.Original d → P.strand d = P.rot (P.rot d)
  /-- A face incident to an ordinary dart has length at least three. -/
  noDigon : ∀ d, ¬ mark (P.edge d) → P.face (P.face d) ≠ d
  /-- The depth of every dart is at most four. -/
  depth : ∀ d, P.depth d ≤ 4
  /-- No three pairwise crossing strands include an ordinary strand. -/
  free : ∀ a b c, ¬ mark a → P.Crosses a b → P.Crosses a c → P.Crosses b c → False

namespace TriangleFreeOutside

variable {P} {mark : Sym2 V → Prop}

/-- `Corner P mark d` means that `d` starts at an ordinary crossing. -/
abbrev Corner (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop :=
  ¬ P.Original d ∧ ¬ mark (P.edge d)

-- F and B follow the face in the two directions, R reverses a dart and S pairs the two
-- darts of a strand at a crossing. L and J move along the strand at transverse crossings.
local notation "F" => P.face
local notation "B" => P.face.symm
local notation "R" => P.rev
local notation "S" => P.strand
local notation "O" => P.Original
local notation "X" => Corner P mark
local notation "L " d:max => B (R (B d))
local notation "J " d:max => F (R (F d))

/-- `Triangle P mark d` means that `d` is the base of an ordinary triangular face with
one original vertex, oriented along the boundary of the face. -/
structure Triangle (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop where
  start : Corner P mark d
  finish : Corner P mark (P.face d)
  apex : P.Original (P.face.symm d)
  close : P.face (P.face d) = P.face.symm d

/-- `Square P mark d` means that the face of `d` is a quadrilateral all of whose corners
are ordinary crossings. -/
structure Square (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop where
  start : Corner P mark d
  first : Corner P mark (P.face d)
  second : Corner P mark (P.face (P.face d))
  third : Corner P mark (P.face.symm d)
  close : P.face (P.face (P.face d)) = P.face.symm d

local notation "T" => Triangle P mark
local notation "Q" => Square P mark

variable {d : D}

/-- The choice of starting dart in `Square` is immaterial. -/
theorem square_next (hq : Q d) : Q (F d) := by
  refine ⟨hq.first, hq.second, ?_, ?_, ?_⟩
  · rw [hq.close]
    exact hq.third
  · rw [P.face.symm_apply_apply]
    exact hq.start
  · rw [hq.close, P.face.apply_symm_apply, P.face.symm_apply_apply]

variable (P)

private theorem left_right (d : D) : L (J d) = d := by
  rw [P.face.symm_apply_apply, P.rev_rev, P.face.symm_apply_apply]

private theorem right_left (d : D) : J (L d) = d := by
  rw [P.face.apply_symm_apply, P.rev_rev, P.face.apply_symm_apply]

variable {P} (h : P.TriangleFreeOutside mark)

include h

theorem transverse_corner (hd : X d) : P.Transverse d := ⟨hd.left, h.transverse d hd.right hd.left⟩

/-- Turning at a crossing preserves the marking of the dart. -/
theorem corner_next (d : D) : X (F d) ↔ X (R d) := by
  unfold Corner
  rw [P.original_face]
  exact and_congr_right fun hn ↦ not_congr (h.mark_rot (R d) hn)

private theorem corner_prev (hd : X d) : X (R (B d)) :=
  (h.corner_next (B d)).mp (by rwa [P.face.apply_symm_apply])

theorem corner_turn (hd : X d) : X (F (R d)) :=
  (h.corner_next (R d)).mpr (by rwa [P.rev_rev])

private theorem corner_left (hd : X d) : X (F (L d)) := by
  rw [P.face.apply_symm_apply]
  exact h.corner_prev hd

private theorem corner_of_left (hd : X d) (hn : ¬ O (L d)) : X (L d) :=
  ⟨hn, by rw [← edge_rev P (L d)]; exact ((h.corner_next _).mp (h.corner_left hd)).right⟩

private theorem corner_of_right (hd : X (F d)) (hn : ¬ O (F (J d))) : X (F (J d)) := by
  refine (h.corner_next _).mpr ⟨mt (P.original_face _).mpr hn, ?_⟩
  rw [edge_rev]
  exact (h.corner_turn hd).right

private theorem transverse_side (hd : X d) (he : X (F d)) : P.TransverseSide d :=
  ⟨h.transverse_corner hd, h.transverse_corner ((h.corner_next d).mp he)⟩

private theorem depth_left (hd : X d) : P.depth (L d) < P.depth d := by
  rw [P.turn_twice (h.transverse_corner hd)]
  exact P.depth_step (h.transverse_corner hd)

private theorem depth_right (hd : X (F d)) : P.depth d < P.depth (J d) := by
  have ht := h.depth_left (h.corner_turn hd)
  rw [left_right] at ht
  exact ht

/-- Four successive crossings on a strand are preceded and followed by original vertices. -/
theorem four_crossings (ha : X (L d)) (hb : X d) (hc : X (F d)) (hd : X (F (J d))) :
    O (L (L d)) ∧ O (F (J (J d))) := by
  have h₁ := h.depth_left ha
  have h₂ := h.depth_left hb
  have h₃ := h.depth_right hc
  have h₄ := h.depth_right hd
  constructor
  · by_contra hn
    have := h.depth_left (h.corner_of_left ha hn)
    have := h.depth (J (J d))
    omega
  · by_contra hn
    have := h.depth_right (h.corner_of_right hd hn)
    have := h.depth (J (J (J d)))
    omega

private theorem crosses_next (hc : X (F d)) :
    P.Crosses (P.edge d) (P.edge (F d)) ∧ P.Crosses (P.edge (F d)) (P.edge d) := by
  have he := (h.corner_next d).mp hc
  have ht := h.transverse_corner he
  have hne : P.edge (R d) ≠ P.edge (F d) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with hEq | hEq
    · exact P.tail_ne_rot _ he.left hEq.left
    · have hs := P.tail_ne_rot _ (P.transverse_turn ht).left
      rw [← ht.right, P.tail_strand _ ht.left] at hs
      exact hs hEq.right.symm
  rw [edge_rev] at hne
  have hcy : P.rot.SameCycle (R d) (F d) := ⟨1, by rw [zpow_one]; rfl⟩
  exact ⟨⟨R d, F d, h.crossing _ he.left, hcy, edge_rev P d, rfl, hne⟩,
    ⟨F d, R d, h.crossing _ hc.left, hcy.symm, rfl, edge_rev P d, Ne.symm hne⟩⟩

/-- If two corners of a triangular face are ordinary crossings, the third is an original
vertex. Otherwise the three strands containing the sides would cross in pairs. -/
theorem triangle_apex (hd : X d) (he : X (F d)) (htri : F (F d) = B d) : O (B d) := by
  by_contra hn
  have hf : X (B d) := ⟨hn, by rw [← edge_rev P (B d)]; exact (h.corner_prev hd).right⟩
  have hx : X (F (B d)) := by rwa [P.face.apply_symm_apply]
  have hy : X (F (F d)) := by rwa [htri]
  have hz := (h.crosses_next hy).left
  rw [htri] at hz
  have hb := (h.crosses_next hx).right
  rw [P.face.apply_symm_apply] at hb
  exact h.free _ _ _ hd.right (h.crosses_next he).left hb hz

/-!
### Consecutive triangles on the same side of a strand

Suppose `d` is the base of a triangle. We say an end of `d` is terminal if the next segment
of the strand in that direction ends at an original vertex. The preceding and following
segments are `L d` and `J d`, respectively.

A run of $k$ consecutive bases requires $k + 1$ crossings, so $k ≤ 3$. For example, in a run
of three, both outer ends are terminal. Each end triangle gets three units and passes one to
the middle triangle, leaving two for each of the three triangles. Here the arrows indicate
the transfers across the sides incident to the common apex.

```
                   •
                 // \\
               / /   \ \
             /  /     \  \
       3 → /   /       \   \ ← 3
         / 1 →/         \← 1 \
   ────×─────×───────────×─────×────
         L d       d       J d
```
-/

omit h in
private theorem triangle_not_square (ht : T d) : ¬ Q d :=
  fun hq ↦ hq.third.left ht.apex

private theorem terminal_right (ha : T (L (L d))) (hb : T (L d)) (hc : T d) : O (F (J d)) := by
  have hc' : X (F (J (L d))) := by rw [right_left]; exact hc.finish
  have h₁ := (h.four_crossings ha.start hb.start hb.finish hc').right
  rwa [right_left] at h₁

private theorem terminal_left (ha : T d) (hb : T (J d)) (hc : T (J (J d))) : O (L d) := by
  have ha' : X (L (J d)) := by rw [left_right]; exact ha.start
  have h₁ := (h.four_crossings ha' hb.start hb.finish hc.finish).left
  rwa [left_right] at h₁

variable (P mark)

open Classical in
/-- The charge received across the side preceding the base `d`. At the left end of a run
this is three if the left end of `d` is terminal, zero if only the right end is terminal,
and two otherwise. -/
private noncomputable def fromLeft (d : D) : ℤ :=
  if T d ∧ ¬ T (L d) then
    if O (L d) then 3 else if O (F (J d)) then 0 else 2
  else 0

open Classical in
/-- The analogous charge received across the side following the base `d`. -/
private noncomputable def fromRight (d : D) : ℤ :=
  if T d ∧ ¬ T (J d) then
    if O (F (J d)) then 3 else if O (L d) then 0 else 2
  else 0

open Classical in
/-- The middle triangle of a run of three gets one unit from each neighbor. -/
private noncomputable def middle (d : D) : ℤ :=
  if T (L d) ∧ T d ∧ T (J d) then 1 else 0

/-- The net charge received by the triangle with base `d` across its other two sides. -/
noncomputable def collected (d : D) : ℤ :=
  fromLeft P mark d + fromRight P mark d + 2 * middle P mark d -
    middle P mark (L d) - middle P mark (J d)

/-- The charge sent across `d` to an end triangle of a run. -/
noncomputable def side (d : D) : ℤ :=
  fromLeft P mark (F (R d)) + fromRight P mark (B (R d))

variable {P mark}

omit h in
private theorem collected_zero (ht : ¬ T d) : collected P mark d = 0 := by
  simp only [collected, fromLeft, fromRight, middle, left_right, right_left, ht,
    false_and, and_false, ite_false, mul_zero, add_zero, sub_zero]

variable (P mark)

/-- Bounds on the charge received by the triangle with base `d`, depending on which ends
of `d` are terminal and whether the triangle belongs to a run of three. -/
structure TriangleCredit (d : D) : Prop where
  lower : 2 ≤ collected P mark d
  upper : collected P mark d ≤ 6
  both : O (L d) → O (F (J d)) → collected P mark d = 6
  left : O (L d) → ¬ T (J (J d)) → 3 ≤ collected P mark d
  right : O (F (J d)) → ¬ T (L (L d)) → 3 ≤ collected P mark d

variable {P mark}

/-- A triangle gets between two and six units across the sides incident to its apex.
If both ends of the base are terminal, it gets all six. -/
theorem collected_bounds (ht : T d) : TriangleCredit P mark d := by
  have h₁ : T (L d) → ¬ O (L d) := fun hc ↦ hc.start.left
  have h₂ : T (J d) → ¬ O (F (J d)) := fun hc ↦ hc.finish.left
  have h₃ : T (L (L d)) → T (L d) → O (F (J d)) :=
    fun ha hb ↦ h.terminal_right ha hb ht
  have h₄ : T (J d) → T (J (J d)) → O (L d) := h.terminal_left ht
  constructor <;> unfold collected middle fromLeft fromRight <;>
    rw [left_right, right_left] <;> grind only

omit h in
private theorem side_start (hd : O d) :
    side P mark d = fromRight P mark (B (R d)) := by
  have hn : ¬ T (F (R d)) := by
    intro ht
    have := ht.start.left
    rw [P.original_face, P.rev_rev] at this
    exact this hd
  rw [side, fromLeft, ite_eq_right (fun h ↦ hn h.left), zero_add]

omit h in
private theorem side_finish (hd : O (F d)) :
    side P mark d = fromLeft P mark (F (R d)) := by
  have hn : ¬ T (B (R d)) := by
    intro ht
    have := ht.finish.left
    rw [P.face.apply_symm_apply] at this
    exact this ((P.original_face d).mp hd)
  rw [side, fromRight, ite_eq_right (fun h ↦ hn h.left), add_zero]

omit h in
/-- A side joining two crossings contributes nothing to `side`. -/
theorem side_inner (hd : P.Inner d) : side P mark d = 0 := by
  have h₁ : ¬ T (F (R d)) := by
    intro ht
    have := ht.apex
    rw [P.face.symm_apply_apply] at this
    exact hd.right ((P.original_face d).mpr this)
  have h₂ : ¬ T (B (R d)) := by
    intro ht
    have hp := ht.apex
    rw [← ht.close, P.face.apply_symm_apply, P.original_face, P.rev_rev] at hp
    exact hd.left hp
  rw [side, fromLeft, fromRight, ite_eq_right (fun h ↦ h₁ h.left),
    ite_eq_right (fun h ↦ h₂ h.left), add_zero]

open Classical in
omit h in
/-- If `d` starts at an original vertex, only `fromRight` can contribute to `side`. -/
theorem side_start_formula (hd : O d) :
    side P mark d = if T (B (R d)) ∧ ¬ T (F d) then
      if O (F (F d)) then 3 else if O (L (B (R d))) then 0 else 2
      else 0 := by
  rw [side_start hd, fromRight, P.face.apply_symm_apply, P.rev_rev]

open Classical in
omit h in
/-- If `d` ends at an original vertex, only `fromLeft` can contribute to `side`. -/
theorem side_finish_formula (hd : O (F d)) :
    side P mark d = if T (F (R d)) ∧ ¬ T (B d) then
      if O (B d) then 3 else if O (F (J (F (R d)))) then 0 else 2
      else 0 := by
  rw [side_finish hd, fromLeft, P.face.symm_apply_apply, P.rev_rev]

omit h in
theorem side_bounds (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) :
    0 ≤ side P mark d ∧ side P mark d ≤ 3 := by
  by_cases ha : P.Original d
  · rw [side_start_formula ha]
    split_ifs <;> decide
  by_cases hb : P.Original (P.face d)
  · rw [side_finish_formula hb]
    split_ifs <;> decide
  rw [side_inner ⟨ha, hb⟩]
  decide

theorem side_marked (hd : mark (P.edge d)) : side P mark d = 0 := by
  have hn : ¬ T (F (R d)) := by
    intro ht
    have := (h.corner_next _).mp ht.start
    rw [P.rev_rev] at this
    exact this.right hd
  have hm : ¬ T (B (R d)) := by
    intro ht
    have := ht.finish.right
    rw [P.face.apply_symm_apply, edge_rev] at this
    exact this hd
  rw [side, fromLeft, fromRight, ite_eq_right (fun h ↦ hn h.left),
    ite_eq_right (fun h ↦ hm h.left), add_zero]

/-!
### Transferring charge across the base

If the face across the base of a triangle is a quadrilateral with four crossing corners,
we take the charge from the face across the opposite side, and so on. The resulting strip
of quadrilaterals lies between the two strands through the apex of the triangle. At each
step we pass a crossing on each of these strands. For the recursion in `demand` it suffices
to keep track of the depth on one of them.
-/

private theorem rail_lt (hd : X d) : P.depth (R (F (R d))) < P.depth (R (B d)) := by
  have hp := h.transverse_corner (h.corner_prev hd)
  have he := P.depth_step hp
  rw [← P.forward_twice hp, P.face.apply_symm_apply] at he
  exact he

private theorem square_decrease (hq : Q (R d)) :
    P.depth (R (B (F (F (R d))))) < P.depth (R (B d)) := by
  have hd := (h.corner_next _).mp hq.first
  rw [P.rev_rev] at hd
  rw [P.face.symm_apply_apply]
  exact h.rail_lt hd

open Classical in
/-- The charge to be sent across `d` to a triangle, possibly through a strip of
quadrilaterals. -/
noncomputable def demand (h : P.TriangleFreeOutside mark) (d : D) : ℤ :=
  if T (R d) then 6 - collected P mark (R d)
  else if _hq : Q (R d) then demand h (F (F (R d))) else 0
termination_by P.depth (P.rev (P.face.symm d))
decreasing_by exact h.square_decrease _hq

/-- A triangle gets the rest of its six units across the base. -/
theorem demand_triangle (ht : T (R d)) : h.demand d = 6 - collected P mark (R d) := by
  rw [demand, ite_eq_left ht]

/-- A quadrilateral with four crossing corners passes on the full amount it receives
across the opposite side. -/
theorem demand_square (hq : Q (R d)) : h.demand d = h.demand (F (F (R d))) := by
  rw [demand, ite_eq_right (fun ht ↦ triangle_not_square ht hq), dite_eq_left hq]

/-- Only a triangle with base `P.rev d` or a `Square` across `d` can give a nonzero demand. -/
theorem demand_zero (ht : ¬ T (R d)) (hq : ¬ Q (R d)) : h.demand d = 0 := by
  rw [demand, ite_eq_right ht, dite_eq_right hq]

/-- At most four units are needed across the base of a triangle, hence also across
any side of the intervening quadrilaterals. -/
theorem demand_bounds (d : D) : 0 ≤ h.demand d ∧ h.demand d ≤ 4 := by
  induction d using (measure fun d ↦ P.depth (R (B d))).wf.induction with
  | h d ih =>
    by_cases ht : T (R d)
    · rw [h.demand_triangle ht]
      obtain ⟨hl, hu, -, -, -⟩ := h.collected_bounds ht
      omega
    by_cases hq : Q (R d)
    · rw [h.demand_square hq]
      exact ih _ (h.square_decrease hq)
    rw [h.demand_zero ht hq]
    decide

private theorem demand_corners (hd : h.demand d ≠ 0) : X d ∧ X (F d) := by
  have ht : X (R d) ∧ X (F (R d)) := by
    by_cases he : T (R d)
    · exact ⟨he.start, he.finish⟩
    by_cases hq : Q (R d)
    · exact ⟨hq.start, hq.first⟩
    exact (hd (h.demand_zero he hq)).elim
  rw [h.corner_next (R d), P.rev_rev] at ht
  exact ⟨ht.right, (h.corner_next d).mpr ht.left⟩

omit h in
/-- The two strands through the ends of the base meet at the apex of the triangle. -/
theorem converges (ht : T d) : P.Converge d :=
  P.converge_of_apex ht.close (ht.close.symm ▸ ht.apex)

/-- The strands through the apex have distinct endpoints on the other side of the base. -/
theorem diverges (ht : T d) : ¬ P.Converge (R d) := by
  have ha : O (R (F d)) := (P.original_face _).mp (ht.close.symm ▸ ht.apex)
  exact P.triangle_diverges (h.transverse_side ht.start ht.finish)
    (by rw [ht.close, P.face.apply_symm_apply]) (fun hn ↦ (hn ha).elim)

/-- Convergence of the two strands is preserved on passing through a quadrilateral. -/
theorem propagate (hq : Q d) (hc : P.Converge (R d)) : P.Converge (F (F d)) :=
  P.quad_converges (h.transverse_side hq.start hq.first)
    (by rw [hq.close, P.face.apply_symm_apply]) hc

/-- If `d` has nonzero demand, the two strands through its endpoints meet at the apex
of the triangle requesting the charge. -/
private theorem demand_converges (hd : h.demand d ≠ 0) : P.Converge (R d) := by
  induction d using (measure fun d ↦ P.depth (R (B d))).wf.induction with
  | h d ih =>
    by_cases ht : T (R d)
    · exact converges ht
    by_cases hq : Q (R d)
    · rw [h.demand_square hq] at hd
      have hh := ih _ (h.square_decrease hq) hd
      have he := h.propagate (square_next (square_next hq)) hh
      rwa [hq.close, P.face.apply_symm_apply] at he
    exact (hd (h.demand_zero ht hq)).elim

private theorem triangle_demand_zero (ht : T d) : h.demand d = 0 := by
  by_contra hd
  exact h.diverges ht (h.demand_converges hd)

/-!
### Charge remaining after the transfers to triangles

We will also transfer charge between opposite corners at a crossing (`offer`) and across
certain quadrilaterals (`reserve`). We set aside the latter charge now. Whether a face
can make all its offers will depend on its remaining charge (`balance`).
-/

variable (P mark)

/-- `Flanked P mark d` means that `d` joins two ordinary crossings and that the preceding
and following corners are original vertices. We exclude triangles. -/
structure Flanked (d : D) : Prop where
  start : X d
  finish : X (F d)
  before : O (B d)
  after : O (F (F d))
  not_triangle : F (F d) ≠ B d

open Classical in
/-- Charge set aside for one of the two transfers through a quadrilateral at a flanked
side. We subtract twice this amount in `balance`. -/
noncomputable def reserve (d : D) : ℤ := if Flanked P mark d then 2 else 0

/-- A corner where we may send charge to the opposite face. Both neighbors of the
opposite corner must be crossings. Each side at the given corner must either lead to an
original vertex or have a `Square` across it. -/
structure Eligible (d : D) : Prop where
  start : X d
  oppositeNext : X (F (S d))
  oppositePrev : X (B (S d))
  next : O (F d) ∨ Q (R d)
  prev : O (B d) ∨ Q (R (B d))

open Classical in
/-- The charge offered to the opposite corner at a crossing. -/
noncomputable def offer (d : D) : ℤ := if Eligible P mark d then 2 else 0

variable {P mark}

/-- The charge at `d` after the transfers to triangles and after setting aside the two
reserves. This does not yet include transfers between opposite corners. -/
noncomputable def balance (h : P.TriangleFreeOutside mark) (w : D → ℤ) (d : D) : ℤ :=
  w d - h.demand d - side P mark d + h.demand (R d) + collected P mark d -
    2 * reserve P mark d

omit h in
theorem reserve_bounds (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) :
    0 ≤ reserve P mark d ∧ reserve P mark d ≤ 2 := by
  unfold reserve
  split <;> decide

omit h in
theorem reserve_eq (hf : Flanked P mark d) : reserve P mark d = 2 := ite_eq_left hf

omit h in
theorem reserve_zero (hf : ¬ Flanked P mark d) : reserve P mark d = 0 := ite_eq_right hf

omit h in
theorem offer_bounds (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) :
    0 ≤ offer P mark d ∧ offer P mark d ≤ 2 := by
  unfold offer
  split <;> decide

omit h in
theorem offer_eq (he : Eligible P mark d) : offer P mark d = 2 := ite_eq_left he

omit h in
theorem offer_zero (he : ¬ Eligible P mark d) : offer P mark d = 0 := ite_eq_right he

/-- A lower bound for `balance` obtained by dropping the incoming charge. -/
theorem balance_lower (w : D → ℤ) (d : D) :
    w d - h.demand d - side P mark d - 2 * reserve P mark d ≤ h.balance w d := by
  have hc : 0 ≤ collected P mark d := by
    by_cases ht : T d
    · exact le_trans (by decide : (0 : ℤ) ≤ 2) (h.collected_bounds ht).lower
    rw [collected_zero ht]
  have hr := (h.demand_bounds (R d)).left
  unfold balance
  omega

theorem demand_not_inner (hn : ¬ P.Inner d) : h.demand d = 0 := by
  by_contra he
  exact hn ⟨(h.demand_corners he).left.left, (h.demand_corners he).right.left⟩

/-- A marked dart retains its initial charge and makes no offer. -/
theorem balance_marked (w : D → ℤ) (hd : mark (P.edge d)) :
    h.balance w d = w d ∧ offer P mark d = 0 := by
  have hr : mark (P.edge (R d)) := by rwa [edge_rev]
  have hz : ∀ a, mark (P.edge a) → h.demand a = 0 :=
    fun _ ha ↦ Classical.byContradiction fun hn ↦ (h.demand_corners hn).left.right ha
  have hc := collected_zero (P := P) (mark := mark) (d := d) (fun ht ↦ ht.start.right hd)
  have he := reserve_zero (P := P) (mark := mark) (d := d) (fun ht ↦ ht.start.right hd)
  refine ⟨?_, offer_zero (fun ht ↦ ht.start.right hd)⟩
  rw [balance, h.side_marked hd, hz d hd, hz _ hr, he, hc]
  omega

theorem balance_inner (w : D → ℤ) (hd : X d) (he : X (F d)) (hn : ¬ Flanked P mark d) :
    w d - h.demand d ≤ h.balance w d := by
  have hp := h.balance_lower w d
  rwa [side_inner ⟨hd.left, he.left⟩, reserve_zero hn, mul_zero, sub_zero, sub_zero] at hp

/-- We add all six units received by a triangle to its base dart. -/
theorem balance_triangle (w : D → ℤ) (ht : T d) : h.balance w d = w d + 6 := by
  have hr : T (R (R d)) := by rwa [P.rev_rev]
  rw [balance, h.triangle_demand_zero ht, side_inner ⟨ht.start.left, ht.finish.left⟩,
    h.demand_triangle hr, P.rev_rev, reserve_zero (fun hf ↦ hf.not_triangle ht.close)]
  omega

omit h in
theorem side_triangle (ht : T d) : side P mark (B d) = 0 ∧ side P mark (F d) = 0 := by
  rw [side_start_formula ht.apex, P.face.apply_symm_apply,
    side_finish_formula (d := F d) (by rw [ht.close]; exact ht.apex), P.face.symm_apply_apply]
  exact ⟨ite_eq_right (fun hs ↦ hs.right ht), ite_eq_right (fun hs ↦ hs.right ht)⟩

theorem balance_original (w : D → ℤ) (hd : O d ∨ O (F d)) :
    w d - side P mark d ≤ h.balance w d := by
  have hn : ¬ P.Inner d := fun he ↦ hd.elim he.left he.right
  have hp := h.balance_lower w d
  rwa [h.demand_not_inner hn, reserve_zero (fun hf ↦ hn ⟨hf.start.left, hf.finish.left⟩),
    mul_zero, sub_zero, sub_zero] at hp

/-- The charge sent across a side of a `Square` is recovered at the opposite side. -/
theorem balance_square (w : D → ℤ) (hq : Q d) :
    h.balance w d = w d - h.demand d + h.demand (F (F d)) := by
  have hr : Q (R (R d)) := by rwa [P.rev_rev]
  rw [balance, side_inner ⟨hq.start.left, hq.first.left⟩, h.demand_square hr, P.rev_rev,
    collected_zero (fun ht ↦ triangle_not_square ht hq),
    reserve_zero (fun hf ↦ hq.third.left hf.before)]
  omega

variable [Fintype D]

/-- Summing `balance` over the darts, all transfers cancel and only the reserves have
been deducted. -/
theorem sum_balance (w : D → ℤ) :
    ∑ d, h.balance w d = ∑ d, w d - 2 * ∑ d, reserve P mark d := by
  have hs : ∑ d, side P mark d = ∑ d, collected P mark d := by
    have hl := (P.face.symm.trans (P.rev.trans P.face.symm)).sum_comp (middle P mark)
    have hr := (P.face.trans (P.rev.trans P.face)).sum_comp (middle P mark)
    have hp := (P.rev.trans P.face).sum_comp (fromLeft P mark)
    have hq := (P.rev.trans P.face.symm).sum_comp (fromRight P mark)
    simp only [Equiv.trans_apply] at hl hr hp hq
    simp only [side, collected, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hl, hr, hp, hq]
    omega
  have hr := Equiv.sum_comp P.rev h.demand
  simp only [balance, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hr, hs]
  omega

end TriangleFreeOutside

end PaperLib.SimpleGraph.Planarization
