/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
Aaron Büngener, A Simplified Proof for the Edge-Density of 4-Planar Graphs,
https://arxiv.org/abs/2509.20999v3 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
We use two permutations to account for the final corner transfers. -/

public import PaperLib.Combinatorics.StructuralDecomposition.AckermanTriangleFreeFaces

/-!
# Discharging to pentagons in a 4-plane drawing

In this file we finish the discharging argument for Ackerman's bound. We prove
`TriangleFreeOutside.charge_bound`, which says that the total initial charge is at least
$72$ times the number of faces.

By `pentagon_of_deficit` and `deficit_bounds` we need only find two units of charge for
each deficient pentagon. Each of its five sides has a request from a triangle. We show
that the triangle either shares the side with the pentagon or is separated from it by
a single quadrilateral (`deficit_side`). Call these requests immediate and delayed,
respectively.

If any face opposite a corner of the pentagon is funded, it gives us the two units.
Otherwise we show that four consecutive requests are delayed (`four_delays`). Of the three
corners between them, the last two are opposite quadrilaterals (`pair_of_squares`).
In this case we can use two units set aside earlier at a flanked side (`pair_square`).

## Implementation notes

The two possible sources of the reserve in `pair_square` are given by permutations of the
darts. This is why we set aside twice `reserve` in `balance`. We simply transfer both
reserves according to these permutations, whether or not the receiving face needs them.
The total charge is then unchanged by reindexing the sums (`income_exists`).

## References

* A. Büngener, [arXiv:2509.20999v3](https://arxiv.org/abs/2509.20999v3), Proposition 12,
  for the final transfers to deficient pentagons.
* E. Ackerman, *On topological graphs with at most four crossings per edge*,
  [arXiv:1509.01932v2](https://arxiv.org/abs/1509.01932v2), Proposition 2.24
  and Corollary 2.25, for related configurations of consecutive wedges.
-/

public section

open TauCeti

namespace PaperLib.SimpleGraph.Planarization.TriangleFreeOutside

variable {V D : Type*} {P : Planarization V D} {mark : Sym2 V → Prop} {d : D}

/-- A request across `d` is delayed if there is a quadrilateral across `d` and the
opposite side of the quadrilateral is the base of the requesting triangle. -/
private structure Delayed (P : Planarization V D) (mark : Sym2 V → Prop) (d : D) : Prop where
  square : Square P mark (P.rev d)
  triangle : Triangle P mark (P.rev (P.face (P.face (P.rev d))))

-- F and B follow the face in the two directions, R reverses a dart and S swaps opposite
-- corners at an ordinary crossing. T and W denote a triangle and a quadrilateral with one
-- original corner each. Q and Z denote a quadrilateral and a pentagon with none.
local notation "F" => P.face
local notation "B" => P.face.symm
local notation "R" => P.rev
local notation "S" => P.strand
local notation "O" => P.Original
local notation "X" => Corner P mark
local notation "L " d:max => B (R (B d))
local notation "J " d:max => F (R (F d))
local notation "T" => Triangle P mark
local notation "Q" => Square P mark
local notation "W" => OneSquare P mark
local notation "Z" => Pentagon P mark
-- The requesting triangle is adjacent to the given side (H) or one quadrilateral away (G).
local notation "H " d:max => T (R d)
local notation "G" => Delayed P mark

variable (h : P.TriangleFreeOutside mark)

private theorem square_prev (hq : Q d) : Q (B d) := by
  rw [← hq.close]
  exact square_next (square_next (square_next hq))

private theorem square_across (hq : Q d) : B (B d) = F (F d) := by
  rw [← hq.close, P.face.symm_apply_apply]

include h

private theorem demand_cases (hd : h.demand d ≠ 0) : H d ∨ Q (R d) :=
  or_iff_not_imp_left.mpr fun ht ↦ Classical.byContradiction fun hq ↦ hd (h.demand_zero ht hq)

/-! ### Corners opposite a triangle -/

private theorem corner_opposite (hd : X d) : X (S d) := by
  have ht := h.transverse_corner hd
  refine ⟨P.not_original_strand _ hd.left, ?_⟩
  rw [ht.right, h.mark_rot _ (P.transverse_turn ht).left, h.mark_rot _ hd.left]
  exact hd.right

private theorem opposite_prev (hd : X d) : B (S d) = R (F (R d)) :=
  P.prev_strand (h.transverse_corner hd)

private theorem opposite_next (hd : X d) : S d = J (R d) :=
  P.face.symm_apply_eq.mp (h.opposite_prev hd)

private theorem opposite_finish (hd : X d) : O (F (S d)) ↔ O (L d) := by
  rw [P.original_face, P.turn_twice (h.transverse_corner hd)]

private theorem opposite_start (hd : X d) : O (B (S d)) ↔ O (F (F (R d))) := by
  rw [h.opposite_prev hd, P.original_face (F (R d))]

private theorem opposite_start_base (hd : X d) : S d = R (L d) := by
  rw [P.turn_twice (h.transverse_corner hd), P.rev_rev]

private theorem propagate_delayed (hx : X d) (hy : X (F d)) (hq : Q (R d))
    (hc : P.Converge (B (S d))) : P.Converge (R (S (F d))) := by
  rw [h.opposite_prev hx] at hc
  rw [h.opposite_start_base hy, P.rev_rev, P.face.symm_apply_apply, ← hq.close]
  exact h.propagate (square_next hq) hc

/-- Suppose the segment preceding `d` is the base of a triangle. If the following
segment is also a base then the strand has four crossings. The far end of this second
base is therefore terminal, so the triangle gets nothing across `F d`. -/
private theorem side_zero_after (hd : X d) (he : X (F d)) (ht : T (S d))
    (ha : O (F (F d))) : side P mark (F d) = 0 := by
  have hl := ht.finish
  rw [h.opposite_start_base hd, h.corner_next, P.rev_rev] at hl
  rw [side_finish_formula ha]
  by_cases hj : T (J d)
  · have hr := (h.four_crossings hl hd he hj.finish).right
    rw [P.face.symm_apply_apply]
    rw [ite_eq_right hd.left, ite_eq_left hr]
    split <;> rfl
  · exact ite_eq_right (fun hs ↦ hj hs.left)

/-- The analogue of `side_zero_after` for the side preceding `d`. -/
private theorem side_zero_before (hd : X d) (he : X (F d)) (ht : T (R (J d)))
    (ha : O (B d)) : side P mark (B d) = 0 := by
  have hj : X (F (J d)) := (h.corner_next _).mpr ht.start
  rw [side_start_formula ha]
  by_cases hl : T (L d)
  · have hr := (h.four_crossings hl.start hd he hj).left
    rw [P.face.apply_symm_apply]
    rw [ite_eq_right he.left, ite_eq_left hr]
    split <;> rfl
  · exact ite_eq_right (fun hs ↦ hl hs.left)

/-! ### Requests from triangles to a deficient pentagon -/

private theorem left_terminal (he : X (F d)) : O (L (R d)) ↔ O (F (J d)) := by
  have ht := h.transverse_corner ((h.corner_next d).mp he)
  rw [P.turn_twice ht, P.forward_twice ht, P.original_face]

private theorem right_terminal (hd : X d) : O (F (J (R d))) ↔ O (L d) := by
  rw [← h.opposite_next hd, h.opposite_finish hd]

private theorem left_terminal_two (he : X (F d)) (hh : X (F (J d))) :
    O (L (L (R d))) ↔ O (F (J (J d))) := by
  have ht := h.transverse_corner ((h.corner_next d).mp he)
  rw [P.turn_twice ht, ← P.forward_twice ht, h.left_terminal hh]

private theorem right_terminal_two (hd : X d) (hh : X (L d)) :
    O (F (J (J (R d)))) ↔ O (L (L d)) := by
  rw [← h.opposite_next hd, h.opposite_start_base hd, h.right_terminal hh]

/-- If the sides before and after `d` both face quadrilaterals, the strand containing
`d` already has four crossings. Neither request can pass through a second quadrilateral. -/
private theorem delays_at_distance_two (hd : X d) (he : X (F d))
    (hl : Q (R (B d))) (hr : Q (R (F d))) (ha : h.demand (B d) ≠ 0)
    (hb : h.demand (F d) ≠ 0) : G (B d) ∧ G (F d) := by
  have hc := h.four_crossings hl.third hd he hr.second
  have ht := hc.left
  rw [square_across hl] at ht
  rw [h.demand_square hl] at ha
  rw [h.demand_square hr] at hb
  refine ⟨⟨hl, (h.demand_cases ha).resolve_right (fun hq ↦ hq.third.left ht)⟩,
    hr, (h.demand_cases hb).resolve_right (fun hq ↦ hq.second.left hc.right)⟩

private theorem left_stops (he : X (F d)) (hg : G (F d)) : O (L (L (R d))) := by
  rw [h.left_terminal_two he hg.square.second]
  exact hg.triangle.close.symm ▸ hg.triangle.apex

private theorem right_stops (hd : X d) (hg : G (B d)) : O (F (J (J (R d)))) := by
  rw [h.right_terminal_two hd hg.square.third, square_across hg.square]
  exact hg.triangle.apex

private theorem two_immediate (hp : Z d) (ht : H d) (hu : H (F d))
    (hb : 3 ≤ h.demand d) (ha : 3 ≤ h.demand (F d)) :
    ¬ H (B d) ∧ ¬ H (F (F d)) := by
  have hl : O (L (R d)) := (h.left_terminal hp.first).mpr (hu.close.symm ▸ hu.apex)
  have hr : O (F (J (R (F d)))) :=
    (h.right_terminal hp.first).mpr (by rw [P.face.symm_apply_apply]; exact ht.apex)
  rw [h.demand_triangle ht] at hb
  rw [h.demand_triangle hu] at ha
  constructor
  · intro hn
    have hh := (h.right_terminal hp.start).mpr hn.apex
    have := (h.collected_bounds ht).both hl hh
    omega
  · intro hn
    have hh := (h.left_terminal hp.second).mpr (hn.close.symm ▸ hn.apex)
    have := (h.collected_bounds hu).both hh hr
    omega

section

variable [Fintype D] {w : D → ℤ} (hw : ValidCharge P mark w)

local notation "A" => h.balance w
local notation "E" => offer P mark
local notation "Poor " d:max => total P A d < 72

omit h in
private theorem deficit_next (f : D → ℤ) (hl : total P f d < 72) : total P f (F d) < 72 := by
  rwa [total_same _ (mem_next (boundary_self _ _))]

omit h in
private theorem deficit_prev (f : D → ℤ) (hl : total P f d < 72) : total P f (B d) < 72 := by
  rwa [total_same _ (mem_prev (boundary_self _ _))]

include hw

private theorem request_of_deficit (hl : Poor d) : h.demand d ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℤ) < 3) (h.deficit_bounds hw hl).right.left)

/-- Two consecutive requests cannot both be immediate. The two triangles would each
get at least three units across their legs, leaving a total demand of at most six. -/
private theorem isolated_immediate (hl : Poor d) (ht : H d) : ¬ H (F d) := by
  intro hu
  have hp := h.pentagon_of_deficit hw hl
  obtain ⟨-, hb, hc⟩ := h.deficit_bounds hw hl
  obtain ⟨-, ha, -⟩ := h.deficit_bounds hw (deficit_next _ hl)
  obtain ⟨hf, hg⟩ := h.two_immediate hp ht hu hb ha
  have hm := h.request_of_deficit hw (deficit_prev _ hl)
  have hn := h.request_of_deficit hw (deficit_next _ (deficit_next _ hl))
  have hq := (h.demand_cases hm).resolve_left hf
  have hr := (h.demand_cases hn).resolve_left hg
  have hd : G (F (F d)) ∧ G (B d) := by
    have hs := (pentagon_prev (pentagon_prev hp))
    have hc : B (B (B d)) = F (F d) := by
      rw [← hp.close, P.face.symm_apply_apply]
    have h₁ := h.delays_at_distance_two hs.start hs.first
    rw [hc, P.face.apply_symm_apply] at h₁
    exact h₁ hr hq hn hm
  have hx := (h.left_terminal hp.first).mpr (hu.close.symm ▸ hu.apex)
  have hy := (h.right_terminal (d := F d) hp.first).mpr
    (by rw [P.face.symm_apply_apply]; exact ht.apex)
  have h₀ := (h.collected_bounds ht).left hx
    (fun h' ↦ h'.finish.left (h.right_stops hp.start hd.right))
  have h₁ := (h.collected_bounds hu).right hy
    (fun h' ↦ h'.start.left (h.left_stops hp.second hd.left))
  rw [h.demand_triangle ht, h.demand_triangle hu] at hc
  omega

/-- Each request to a deficient pentagon is immediate or delayed by just one
quadrilateral. -/
private theorem deficit_side (hl : Poor d) : H d ∨ G d := by
  have hp := h.pentagon_of_deficit hw hl
  have ha := h.request_of_deficit hw hl
  rcases h.demand_cases ha with ht | hq
  · exact Or.inl ht
  right
  have hb := h.request_of_deficit hw (deficit_next _ (deficit_next _ hl))
  have hc := h.request_of_deficit hw (deficit_prev _ (deficit_prev _ hl))
  rcases h.demand_cases hb with ht | hr
  · have hn := h.isolated_immediate hw (deficit_next _ (deficit_next _ hl)) ht
    rw [hp.close] at hn
    have hs := h.delays_at_distance_two hp.fourth
      (by rw [P.face.apply_symm_apply]; exact hp.start)
    rw [P.face.apply_symm_apply] at hs
    exact (hs ((h.demand_cases hc).resolve_left hn) hq hc ha).right
  have hs := h.delays_at_distance_two hp.first hp.second
  rw [P.face.symm_apply_apply] at hs
  exact (hs hq hr ha hb).left

/-! ### Corners opposite a deficient pentagon -/

omit hw [Fintype D] in
private theorem delayed_left (hd : X d) (hg : G (B d)) :
    X (F (S d)) ∧ T (S (F (S d))) := by
  have ha := hg.square.third
  rw [h.opposite_start_base hd, h.corner_next, P.rev_rev]
  refine ⟨ha, ?_⟩
  have he : S (F (R (L d))) = R (B (L d)) := by
    change S (P.rot (R (R (L d)))) = _
    rw [P.rev_rev, P.strand_turn (h.transverse_corner ha)]
  rw [he, square_across hg.square]
  exact hg.triangle

omit hw [Fintype D] in
private theorem delayed_right (hd : X d) (hg : G d) :
    X (B (S d)) ∧ T (B (S (B (S d)))) := by
  rw [h.opposite_prev hd]
  refine ⟨(h.corner_next _).mp hg.square.second, ?_⟩
  rw [h.opposite_prev ((h.corner_next _).mp hg.square.second), P.rev_rev]
  exact hg.triangle

omit hw [Fintype D] in
private theorem opposite_eligible (hl : H (B d) ∨ G (B d)) (hr : H d ∨ G d)
    (hp : Z d) : Eligible P mark (S d) := by
  refine ⟨h.corner_opposite hp.start, ?_, ?_, ?_, ?_⟩
  · rw [P.strand_strand]
    exact hp.first
  · rw [P.strand_strand]
    exact hp.fourth
  · rcases hl with ht | hg
    · exact Or.inl ((h.opposite_finish hp.start).mpr ht.apex)
    · right
      rw [h.opposite_start_base hp.start, P.rev_rev]
      exact square_prev hg.square
  · rcases hr with ht | hg
    · exact Or.inl ((h.opposite_start hp.start).mpr (ht.close.symm ▸ ht.apex))
    · right
      rw [h.opposite_prev hp.start, P.rev_rev]
      exact square_next hg.square

/-!
### An opposite quadrilateral with one original corner

Suppose a deficient pentagon is opposite a quadrilateral with one original corner.
A delayed request on the pentagon puts the requesting triangle opposite the next corner of
the quadrilateral. If the inner side beyond this corner has nonzero demand, it is the base
of a triangle. By `side_zero_after` or `side_zero_before` the adjacent side incident to
the original vertex then costs nothing.
-/

/-- If the middle crossing makes no offer, it suffices to find either an inner side
with zero demand or an outer side with both payment and offer zero. -/
private theorem funded_of_free_side (hq : W d) (he : E (F d) = 0)
    (hz : h.demand d = 0 ∨ h.demand (F d) = 0 ∨
      side P mark (B d) + E d = 0 ∨ side P mark (F (F d)) + E (F (F d)) = 0) :
    h.Funded w d := by
  have hc := oneSquare_costs hq
  have h₀ := h.demand_bounds d
  have h₁ := h.demand_bounds (F d)
  have ha := offer_bounds P mark d
  have hb := offer_bounds P mark (F (F d))
  apply h.oneSquare_funded hw hq
  omega

private theorem funded_first (hq : W d) (ht : T (S (F d))) : h.Funded w d := by
  have he : E (F d) = 0 := offer_zero (fun he ↦ he.oppositePrev.left ht.apex)
  apply h.funded_of_free_side hw hq he
  by_cases hn : h.demand (F d) = 0
  · exact .inr (.inl hn)
  have ho := (h.opposite_start hq.first).mp ht.apex
  have hu := (h.demand_cases hn).resolve_right (fun hs ↦ hs.second.left ho)
  have hs := h.side_zero_after hq.first hq.second ht (hq.close.symm ▸ hq.apex)
  have hp : O (F (S (F (F d)))) :=
    (h.opposite_finish hq.second).mpr (by rw [P.face.symm_apply_apply]; exact hu.apex)
  have hz : E (F (F d)) = 0 := offer_zero (fun he ↦ he.oppositeNext.left hp)
  omega

private theorem funded_last (hq : W d) (ht : T (B (S (F d)))) : h.Funded w d := by
  have ho : O (F (S (F d))) := by
    have hh : O (F (F (B (S (F d))))) := ht.close.symm ▸ ht.apex
    rwa [P.face.apply_symm_apply] at hh
  have he : E (F d) = 0 := offer_zero (fun he ↦ he.oppositeNext.left ho)
  apply h.funded_of_free_side hw hq he
  by_cases hn : h.demand d = 0
  · exact .inl hn
  have hv := (h.opposite_finish hq.first).mp ho
  rw [P.face.symm_apply_apply] at hv
  have hu := (h.demand_cases hn).resolve_right (fun hs ↦ hs.third.left hv)
  rw [h.opposite_prev hq.first] at ht
  have hs := h.side_zero_before hq.start hq.first ht hq.apex
  have hp := (h.opposite_start hq.start).mpr (hu.close.symm ▸ hu.apex)
  have hz : E d = 0 := offer_zero (fun he ↦ he.oppositePrev.left hp)
  omega

private theorem funded_middle (hq : W d) (ht : T (B (S d))) (hu : T (S (F (F d)))) :
    h.Funded w d := by
  have ho : O (F (S d)) := by
    have hh : O (F (F (B (S d)))) := ht.close.symm ▸ ht.apex
    rwa [P.face.apply_symm_apply] at hh
  have ha : E d = 0 := offer_zero (fun he ↦ he.oppositeNext.left ho)
  have hb : E (F (F d)) = 0 := offer_zero (fun he ↦ he.oppositePrev.left hu.apex)
  have hs : side P mark (B d) = 0 := by
    rw [side_start_formula hq.apex]
    exact ite_eq_right (fun hc ↦ hc.left.start.left ((h.opposite_finish hq.start).mp ho))
  have hr : side P mark (F (F d)) = 0 := by
    rw [side_finish_formula (d := F (F d)) (hq.close.symm ▸ hq.apex)]
    exact ite_eq_right (fun hc ↦ hc.left.finish.left ((h.opposite_start hq.second).mp hu.apex))
  have he := offer_bounds P mark (F d)
  have h₀ := h.demand_bounds d
  have h₁ := h.demand_bounds (F d)
  apply h.oneSquare_funded hw hq
  omega

private theorem exclude_oneSquare (hd : X d) (hf : ¬ h.Funded w d)
    (hl : ¬ O (B d) → T (B (S (B d)))) (hr : ¬ O (F d) → T (S (F d))) :
    ¬ (W d ∨ W (F d) ∨ W (F (F d)) ∨ W (B d)) := by
  have he := boundary_self P d
  rintro (hq | hq | hq | hq)
  · exact hf (h.funded_first hw hq (hr hq.first.left))
  · have ho := hq.apex
    rw [P.face.symm_apply_apply] at ho
    exact hd.left ho
  · have hc : F (F (F d)) = B d := by
      have hh := congrArg (fun x ↦ B (B x)) hq.close
      simp only [P.face.symm_apply_apply] at hh
      exact hh
    have ht := hq.first.left
    rw [hc] at ht
    have hb := h.funded_last hw hq (by rw [hc]; exact hl ht)
    rw [Funded, total_same _ (mem_next (mem_next he))] at hb
    exact hf hb
  · have ht := hq.second.left
    rw [P.face.apply_symm_apply] at ht
    have hb := h.funded_middle hw hq (hl hq.start.left)
      (by rw [P.face.apply_symm_apply]; exact hr ht)
    rw [Funded, total_same _ (mem_prev he)] at hb
    exact hf hb

/-! ### When none of the opposite faces is funded -/

private theorem deficit_eligible (hl : Poor d) : Eligible P mark (S d) :=
  h.opposite_eligible (h.deficit_side hw (deficit_prev _ hl)) (h.deficit_side hw hl)
    (h.pentagon_of_deficit hw hl)

private theorem short_opposite (hl : Poor d) (hf : ¬ h.Funded w (S d)) :
    F (F (S d)) = B (S d) ∨ Q (S d) ∨ Z (S d) := by
  have hp := h.pentagon_of_deficit hw hl
  have ha : ¬ O (B (S d)) → T (B (S (B (S d)))) := by
    intro hn
    rcases h.deficit_side hw hl with ht | hg
    · exact (hn ((h.opposite_start hp.start).mpr (ht.close.symm ▸ ht.apex))).elim
    exact (h.delayed_right hp.start hg).right
  have hb : ¬ O (F (S d)) → T (S (F (S d))) := by
    intro hn
    rcases h.deficit_side hw (deficit_prev _ hl) with ht | hg
    · exact (hn ((h.opposite_finish hp.start).mpr ht.apex)).elim
    exact (h.delayed_left hp.start hg).right
  have he := h.exclude_oneSquare hw (h.corner_opposite hp.start) hf ha hb
  rcases h.short_face hw hf with ht | hq | hs | hz
  · exact Or.inl ht
  · exact Or.inr (Or.inl hq)
  · exact (he hs).elim
  · exact Or.inr (Or.inr hz)

private theorem immediate_opposite_left (hl : Poor d) (hf : ¬ h.Funded w (S d))
    (ht : H (B d)) : T (B (S d)) := by
  have hp := h.pentagon_of_deficit hw hl
  have ho := (h.opposite_finish hp.start).mpr ht.apex
  have hn := h.isolated_immediate hw (deficit_prev _ hl) ht
  rw [P.face.apply_symm_apply] at hn
  have hg := (h.deficit_side hw hl).resolve_left hn
  rcases h.short_opposite hw hl hf with hc | hq | hz
  · have hb : B (B (S d)) = F (S d) := by rw [← hc, P.face.symm_apply_apply]
    refine ⟨(h.delayed_right hp.start hg).left, ?_, ?_, ?_⟩
    · rw [P.face.apply_symm_apply]
      exact h.corner_opposite hp.start
    · rwa [hb]
    · rw [hb, P.face.apply_symm_apply]
  · exact (hq.first.left ho).elim
  · exact (hz.first.left ho).elim

private theorem immediate_opposite_right (hl : Poor d) (hf : ¬ h.Funded w (S d))
    (ht : H d) : T (S d) := by
  have hp := h.pentagon_of_deficit hw hl
  have ho := (h.opposite_start hp.start).mpr (ht.close.symm ▸ ht.apex)
  have hg : G (B d) := by
    refine (h.deficit_side hw (deficit_prev _ hl)).resolve_left ?_
    intro hu
    exact h.isolated_immediate hw (deficit_prev _ hl) hu (by rwa [P.face.apply_symm_apply])
  rcases h.short_opposite hw hl hf with hc | hq | hz
  · exact ⟨h.corner_opposite hp.start, (h.delayed_left hp.start hg).left, ho, hc⟩
  · exact (hq.third.left ho).elim
  · exact (hz.fourth.left ho).elim

/-- If neither opposite face at the ends of `d` is funded, the requests on the two
neighboring sides cannot both be immediate. Otherwise there would be triangles on opposite
sides of the intervening quadrilateral with the same two strands through their apices. -/
private theorem separated_immediate (hl : Poor d) (hf : ¬ h.Funded w (S d))
    (he : ¬ h.Funded w (S (F d))) (ht : H (B d)) (hu : H (F d)) : False := by
  have hp := h.pentagon_of_deficit hw hl
  have hn := h.isolated_immediate hw (deficit_prev _ hl) ht
  rw [P.face.apply_symm_apply] at hn
  have hg := (h.deficit_side hw hl).resolve_left hn
  have ha := h.immediate_opposite_left hw hl hf ht
  have hb := h.immediate_opposite_right hw (deficit_next _ hl) he hu
  exact h.diverges hb (h.propagate_delayed hp.start hp.first hg.square (converges ha))

/-- At a corner between two delayed requests, an unfunded opposite face is either a
quadrilateral or a pentagon, in both cases with no original corners. -/
private theorem delayed_opposite (hl : Poor d) (hf : ¬ h.Funded w (S d))
    (ha : G (B d)) (hb : G d) : Q (S d) ∨ Z (S d) := by
  have hp := h.pentagon_of_deficit hw hl
  refine (h.short_opposite hw hl hf).resolve_left ?_
  intro hc
  exact (h.delayed_right hp.start hb).left.left
    (h.triangle_apex (h.corner_opposite hp.start) (h.delayed_left hp.start ha).left hc)

end

/-!
### Consecutive delayed requests

Consider three consecutive delayed requests to a pentagon. Look at the faces opposite
the two ends of the middle side. We will need two observations about these faces.

* If both are quadrilaterals, we can use the reserve at a flanked side (`pair_square`).
* If the first is a quadrilateral or a pentagon and the second is a pentagon, the second
  is funded (`pair_pentagon`).

Compare Ackerman, [arXiv:1509.01932v2](https://arxiv.org/abs/1509.01932v2),
Proposition 2.24 and Corollary 2.25, Figs. 17–18.
-/

/-!
#### The endpoints of the middle side

The opposite corners are `S d` and `S (F d)`. On each of the two opposite faces the next
corner along the quadrilateral is opposite the requesting triangle. We use the fact that
the apex of this triangle is an original vertex.
-/

private theorem delayed_prev (hx : X d) (hd : Delayed P mark d) :
    O (F (S (B (S d)))) ∧ O (B (R (B (B (S d))))) := by
  obtain ⟨hc, ht⟩ := h.delayed_right hx hd
  have ho := ht.apex
  rw [← ht.close, P.face.apply_symm_apply] at ho
  exact ⟨ho, (h.opposite_finish hc).mp ho⟩

private theorem delayed_next (hx : X d) (hd : Delayed P mark (B d)) :
    O (B (S (F (S d)))) ∧ O (F (F (R (F (S d))))) := by
  obtain ⟨hc, ht⟩ := h.delayed_left hx hd
  exact ⟨ht.apex, (h.opposite_start hc).mp ht.apex⟩

/-- The strand containing the opposite side of the quadrilateral has four crossings.
Continuing past them in either direction takes us to an original vertex. -/
private theorem transversal_ends (hx : X d) (hy : X (F d)) (hq : Q (R d))
    (hl : Q (S d)) (hr : X (F (F (S (F d))))) :
    O (B (R (F (S d)))) ∧ O (F (F (R (F (F (S (F d))))))) := by
  have h₁ : L (F (F (R d))) = B (B (S d)) := by
    rw [P.face.symm_apply_apply, h.opposite_prev hx]
  have h₂ : J (F (F (R d))) = F (S (F d)) := by
    rw [hq.close, h.opposite_start_base hy, P.face.symm_apply_apply]
  have ha : X (L (F (F (R d)))) := by rw [h₁, square_across hl]; exact hl.second
  have hb : X (F (F (F (R d)))) := by rw [hq.close]; exact hq.third
  rw [← h₂] at hr
  have he := h.four_crossings ha hq.second hb hr
  rwa [h₁, square_across hl, P.face.symm_apply_apply, h₂] at he

/-! #### Two opposite quadrilaterals -/

private theorem triangle_of_no_reserve (hq : Q d) (ha : O (B (R d)))
    (hb : O (F (F (R d)))) (hn : reserve P mark (R d) ≠ 2) : T (R d) := by
  have hx := (h.corner_next _).mp hq.first
  have hy := h.corner_turn hq.start
  exact ⟨hx, hy, ha, Classical.byContradiction fun he ↦ hn (reserve_eq ⟨hx, hy, ha, hb, he⟩)⟩

/-- If both opposite faces are quadrilaterals, at least one of the two indicated darts
is flanked. Otherwise we would have a triangle at each end of a strip of three
quadrilaterals, and the two strands bounding the strip would have the same endpoints. -/
private theorem pair_square :
    ∃ α β : Equiv.Perm D, ∀ {d : D}, Z d → Delayed P mark (B d) → Delayed P mark d →
      Delayed P mark (F d) → Q (S d) → Q (S (F d)) →
      reserve P mark (α d) = 2 ∨ reserve P mark (β d) = 2 := by
  refine ⟨P.strand.trans (P.face.trans R),
    P.face.trans (P.strand.trans (P.face.trans (P.face.trans R))), ?_⟩
  intro d hp ha hb hc hl hr
  obtain ⟨h₁, h₂⟩ := h.transversal_ends hp.start hp.first hb.square hl hr.second
  have h₃ := (h.delayed_next hp.start ha).right
  have h₄ := (h.delayed_prev hp.first hc).right
  rw [square_across hr] at h₄
  by_contra! hn
  have ht := h.triangle_of_no_reserve (square_next hl) h₁ h₃ hn.left
  have hu := h.triangle_of_no_reserve (square_next (square_next hr)) h₄ h₂ hn.right
  have he := h.propagate (square_next hl) (converges ht)
  rw [hl.close] at he
  have hf := h.propagate hr (h.propagate_delayed hp.start hp.first hb.square he)
  exact h.diverges hu (by rwa [P.rev_rev])

/-! #### An opposite pentagon following a quadrilateral or a pentagon -/

private theorem demand_opposite_pentagon (hp : Z (R d)) : h.demand d = 0 := by
  refine h.demand_zero (fun ht ↦ hp.fourth.left ht.apex) ?_
  intro hq
  have he := P.face.symm.injective (hp.close.symm.trans hq.close)
  have he' : F (R d) = R d := (congrArg F he.symm).trans (P.face.apply_symm_apply _)
  exact h.noDigon _ hp.start.right (by rw [he', he'])

private theorem pentagon_strip_free (hx : X d) (hy : X (F d)) (hq : Q (R d))
    (hp : Z (S d)) : h.demand (S (F d)) = 0 := by
  rw [h.opposite_start_base hy, P.face.symm_apply_apply]
  have hs : Q (R (R (B (R d)))) := by rw [P.rev_rev]; exact square_prev hq
  rw [h.demand_square hs, P.rev_rev, P.face.apply_symm_apply]
  apply h.demand_opposite_pentagon
  rw [← h.opposite_prev hx]
  exact pentagon_prev hp

/-- If all three outer sides had nonzero demand, each would be the base of a triangle.
Both ends of the middle base would then be terminal, so its demand would be zero. -/
private theorem outer_side_free (hp : Z d) (ha : O (F (F (R (F d)))))
    (hb : O (F (F (R (F (F d)))))) (hc : O (B (R (B (B d))))) :
    h.demand (F d) = 0 ∨ h.demand (F (F d)) = 0 ∨ h.demand (B (B d)) = 0 := by
  by_contra! hn
  obtain ⟨hn₁, hn₂, hn₃⟩ := hn
  have ht := (h.demand_cases hn₁).resolve_right (fun hq ↦ hq.second.left ha)
  have hu := (h.demand_cases hn₂).resolve_right (fun hq ↦ hq.second.left hb)
  have hv := (h.demand_cases hn₃).resolve_right (fun hq ↦ hq.third.left hc)
  have hl : O (F (J (F (F d)))) := by rw [hp.close, hv.close]; exact hv.apex
  have hr : O (L (F (F d))) := by rw [P.face.symm_apply_apply]; exact ht.apex
  have hx : X (F (F (F d))) := by rw [hp.close]; exact hp.third
  apply hn₂
  rw [h.demand_triangle hu, (h.collected_bounds hu).both
    ((h.left_terminal hx).mpr hl) ((h.right_terminal hp.second).mpr hr), sub_self]

/-- If the second opposite face is a pentagon, it has at most one eligible corner and
a side with zero demand. Hence it can make all its offers. -/
private theorem pair_pentagon [Fintype D] {w : D → ℤ} (hw : ValidCharge P mark w)
    (hp : Z d) (hb : Delayed P mark d)
    (hc : Delayed P mark (F d)) (hl : Q (S d) ∨ Z (S d)) (hr : Z (S (F d))) :
    h.Funded w (S (F d)) := by
  obtain ⟨h₁, h₂⟩ := h.delayed_next hp.first (by rw [P.face.symm_apply_apply]; exact hb)
  obtain ⟨h₃, h₄⟩ := h.delayed_prev hp.first hc
  apply h.pentagon_funded hw hr
  · exact fun he ↦ he.oppositePrev.left h₁
  · intro he
    have hu := he.prev
    rw [P.face.symm_apply_apply] at hu
    exact hu.elim hr.first.left (fun hq ↦ hq.second.left h₂)
  · intro he
    have hu := he.next
    rw [P.face.apply_symm_apply] at hu
    exact hu.elim hr.fourth.left (fun hq ↦ hq.third.left h₄)
  · exact fun he ↦ he.oppositeNext.left h₃
  · rcases hl with hq | hz
    · have h₅ := (h.transversal_ends hp.start hp.first hb.square hq hr.second).right
      rcases h.outer_side_free hr h₂ h₅ h₄ with hu | hu | hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr (Or.inl hu))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
    · exact Or.inl (h.pentagon_strip_free hp.start hp.first hb.square hz)

/-! ### The total charge -/

variable [Fintype D] {w : D → ℤ} (hw : ValidCharge P mark w)

local notation "A" => h.balance w
local notation "U" => reserve P mark
local notation "Poor " d:max => total P A d < 72

include hw

/-- If none of the opposite faces is funded, at most one request is immediate. Thus at
least four consecutive requests are delayed. -/
private theorem four_delays (hl : Poor d)
    (hf : ∀ x ∈ boundary P d, ¬ h.Funded w (S x)) :
    ∃ e ∈ boundary P d, G (B e) ∧ G e ∧ G (F e) ∧ G (F (F e)) := by
  have ha (x) (hx : x ∈ boundary P d) : Poor x := by rwa [total_same _ hx]
  have hb (x) (hx : x ∈ boundary P d) (hn : ¬ H x) : G x :=
    (h.deficit_side hw (ha x hx)).resolve_left hn
  by_cases hn : ∀ x ∈ boundary P d, ¬ H x
  · have hg (x) (hx : x ∈ boundary P d) := hb x hx (hn x hx)
    have hd := boundary_self P d
    exact ⟨d, hd, hg _ (mem_prev hd), hg _ hd, hg _ (mem_next hd),
      hg _ (mem_next (mem_next hd))⟩
  push Not at hn
  obtain ⟨x, hx, ht⟩ := hn
  have hp := h.pentagon_of_deficit hw (ha _ hx)
  refine ⟨F (F x), mem_next (mem_next hx), ?_, ?_, ?_, ?_⟩
  · rw [P.face.symm_apply_apply]
    exact hb _ (mem_next hx) (h.isolated_immediate hw (ha _ hx) ht)
  · apply hb _ (mem_next (mem_next hx))
    exact h.separated_immediate hw (ha _ (mem_next hx)) (hf _ (mem_next hx))
      (hf _ (mem_next (mem_next hx))) (by rwa [P.face.symm_apply_apply])
  · rw [hp.close]
    apply hb _ (mem_prev (mem_prev hx))
    intro hh
    exact h.separated_immediate hw (ha _ (mem_prev hx)) (hf _ (mem_prev hx))
      (hf _ (mem_next (mem_prev hx))) hh (by rwa [P.face.apply_symm_apply])
  · rw [hp.close, P.face.apply_symm_apply]
    apply hb _ (mem_prev hx)
    intro hh
    exact h.isolated_immediate hw (ha _ (mem_prev hx)) hh (by rwa [P.face.apply_symm_apply])

private theorem pair_of_squares (hl : Poor d)
    (hf : ∀ x ∈ boundary P d, ¬ h.Funded w (S x)) :
    ∃ e ∈ boundary P d, Z e ∧ G (B e) ∧ G e ∧ G (F e) ∧ Q (S e) ∧ Q (S (F e)) := by
  have ha (x) (hx : x ∈ boundary P d) : Poor x := by rwa [total_same _ hx]
  have hs {x} (hx : x ∈ boundary P d) (hg : G (B x)) (h₀ : G x) :
      Q (S x) ∨ Z (S x) :=
    h.delayed_opposite hw (ha _ hx) (hf _ hx) hg h₀
  have hq {x} (hx : x ∈ boundary P d) (hg : G (B x)) (h₀ : G x) (h₁ : G (F x)) :
      Q (S (F x)) := by
    refine (hs (mem_next hx) (by rwa [P.face.symm_apply_apply]) h₁).resolve_right ?_
    intro hp
    exact hf _ (mem_next hx)
      (h.pair_pentagon hw (h.pentagon_of_deficit hw (ha _ hx)) h₀ h₁ (hs hx hg h₀) hp)
  obtain ⟨x, hx, hg, h₀, h₁, h₂⟩ := h.four_delays hw hl hf
  have ht : G (B (F x)) := by rwa [P.face.symm_apply_apply]
  exact ⟨F x, mem_next hx, h.pentagon_of_deficit hw (ha _ (mem_next hx)), ht, h₁, h₂,
    hq hx hg h₀ h₁, hq (mem_next hx) ht h₁ h₂⟩

open Classical in
/-- A funded face pays all its offers and every other face pays none. -/
private noncomputable def gift (h : P.TriangleFreeOutside mark) (w : D → ℤ) (d : D) : ℤ :=
  if h.Funded w d then offer P mark d else 0

omit hw in
private theorem gift_bounds (w : D → ℤ) (x : D) :
    0 ≤ h.gift w x ∧ h.gift w x ≤ offer P mark x := by
  have hn := (offer_bounds P mark x).left
  unfold gift
  split <;> omega

private theorem income_exists :
    ∃ f : D → ℤ, (∀ x, 0 ≤ f x) ∧
      (∀ d, Poor d → 2 ≤ total P f d) ∧
      ∑ x, f x = (∑ x, h.gift w x) + 2 * ∑ x, U x := by
  obtain ⟨α, β, hα⟩ := h.pair_square
  let f : D → ℤ := fun x ↦ h.gift w (S x) + U (α x) + U (β x)
  have hn (x : D) : 0 ≤ f x :=
    add_nonneg (add_nonneg ((h.gift_bounds w _).left) (reserve_bounds _ _ _).left)
      (reserve_bounds _ _ _).left
  refine ⟨f, hn, ?_, ?_⟩
  · intro d hl
    by_contra! hsmall
    have hu (x) (hx : x ∈ boundary P d) : f x < 2 :=
      lt_of_le_of_lt (Finset.single_le_sum (f := f) (fun y _ ↦ hn y) hx) hsmall
    have hf (x) (hx : x ∈ boundary P d) : ¬ h.Funded w (S x) := by
      intro hfund
      have hh : Poor x := by rwa [total_same _ hx]
      have he : h.gift w (S x) = 2 := by
        rw [gift, ite_eq_left hfund, offer_eq (h.deficit_eligible hw hh)]
      have hr := hu x hx
      have h₀ := reserve_bounds P mark (α x)
      have h₁ := reserve_bounds P mark (β x)
      unfold f at hr
      omega
    obtain ⟨x, hx, hp, hg, h₀, h₁, hs, ht⟩ := h.pair_of_squares hw hl hf
    have he := hα hp hg h₀ h₁ hs ht
    have hr := hu x hx
    have hl := (h.gift_bounds w (S x)).left
    have ha := reserve_bounds P mark (α x)
    have hb := reserve_bounds P mark (β x)
    unfold f at hr
    omega
  · simp only [f, Finset.sum_add_distrib, Equiv.sum_comp S (h.gift w),
      Equiv.sum_comp α U, Equiv.sum_comp β U]
    omega

/-- The sum of any valid initial charges is at least $72$ times the number of faces. -/
theorem charge_bound : 72 * (orbitCount P.face : ℤ) ≤ ∑ d, w d := by
  obtain ⟨f, hn, hf, he⟩ := h.income_exists hw
  let g : D → ℤ := fun x ↦ A x - h.gift w x + f x
  have hg (x : D) : 72 ≤ total P g x := by
    by_cases hfund : h.Funded w x
    · refine hfund.trans (Finset.sum_le_sum (fun y _ ↦ ?_))
      have hc := (h.gift_bounds w y).right
      have hh := hn y
      unfold g
      omega
    have hz : ∀ y ∈ boundary P x, h.gift w y = 0 := by
      intro y hy
      unfold gift
      apply ite_eq_right
      rwa [Funded, total_same _ hy]
    have hb : 72 ≤ total P A x + total P f x := by
      by_cases hl : Poor x
      · have ha := (h.deficit_bounds hw hl).left
        have hc := hf x hl
        omega
      have hs : 0 ≤ total P f x := Finset.sum_nonneg fun y _ ↦ hn y
      omega
    rw [total, total, ← Finset.sum_add_distrib] at hb
    exact hb.trans (Finset.sum_le_sum fun y hy ↦ by simp only [g, hz _ hy, sub_zero, le_refl])
  have hs := P.mul_orbitCount_le_sum hg
  have hb := h.sum_balance w
  simp only [g, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  omega

end PaperLib.SimpleGraph.Planarization.TriangleFreeOutside
