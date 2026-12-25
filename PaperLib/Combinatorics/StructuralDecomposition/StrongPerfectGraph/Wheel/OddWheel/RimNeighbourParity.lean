/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.OppositeNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheelParity
import Mathlib.Tactic.TypeStar

/-!
# Neighbours of a vertex on the rim of an optimal odd wheel

Let `(C, Y)` be an odd wheel in a graph of the class `F₆`, chosen with `Y` maximal and then with as
few `Y`-complete rim edges as possible. Let `v` be a vertex off the wheel that is not `Y`-complete.
This file shows that two rim neighbours of `v` of opposite wheel parity are adjacent.

Suppose this fails for `v`. Then `C` has at least two `(Y ∪ {v})`-complete edges, by the theorem on
rim neighbours of opposite wheel parity. We compare the wheel parity for `Y` with the one for
`Y ∪ {v}`. A line is a rim path between two neighbours of `v` with no other neighbour of `v`. The
ends of a line change their parity for both hubs or for none of them. If a vertex `x` of the line is
not `Y`-complete and its parity for `Y` differs from that of the ends, then the hole formed by `v`
and the line is the rim of an odd wheel with hub `Y`. It has fewer `Y`-complete edges than `C`,
which is a contradiction. So for all rim vertices that are not `Y`-complete the two parities agree,
up to exchanging the two values. Since `(C, Y)` is an odd wheel, two such vertices have opposite
wheel parity for `Y`, hence also for `Y ∪ {v}`. Then `(C, Y ∪ {v})` is an odd wheel, and this
contradicts the choice of `Y`.

## Main results

* `adj_of_opposite_of_isOddWheel`: two rim neighbours of opposite wheel parity are adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (step (1) in the proof of 16.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {C P : List V} {Y : Set V} {π σ : V → ℕ}
  {v a b p q x : V}

/-- An odd wheel `(C, Y)` with as few `Y`-complete rim edges as possible, a vertex `v` off the wheel
that is not `Y`-complete, and parity colourings `π` of `C` for `Y` and `σ` of `C` for `Y ∪ {v}`. The
rim has a `(Y ∪ {v})`-complete edge, and so has every rim path between two neighbours of `v` of
opposite wheel parity. -/
private structure TwoParities (G : SimpleGraph V) (C : List V) (Y : Set V) (v : V) (π σ : V → ℕ) :
    Prop where
  isBerge : IsBerge G
  isOddWheel : IsOddWheel G C Y
  min : ∀ C', IsOddWheel G C' Y →
    (listCompleteEdges G Y C).ncard ≤ (listCompleteEdges G Y C').ncard
  notMem_rim : v ∉ C
  notMem_hub : v ∉ Y
  not_complete : ¬ VertexComplete G v Y
  left : IsParityColouring G C Y π
  right : IsParityColouring G C (Y ∪ {v}) σ
  exists_edge : ∃ x ∈ C, ∃ y ∈ C, EdgeComplete G (Y ∪ {v}) x y
  exists_edge_of_ne : ∀ {P p q}, IsPathFrom G P p q → (∀ x ∈ P, x ∈ C) → G.Adj v p → G.Adj v q →
    π p ≠ π q → ∃ x ∈ P, ∃ y ∈ P, EdgeComplete G (Y ∪ {v}) x y

namespace TwoParities

/-- Let `P` be a rim path between two nonadjacent neighbours `p` and `q` of `v` with the same colour
for `Y`, with no other neighbour of `v`. If some rim edge outside `P` is `Y`-complete, then all
vertices of `P` that are not `Y`-complete have the colour of `p`. Otherwise the hole formed by `v`
and `P` is the rim of an odd wheel with fewer `Y`-complete edges. -/
private theorem left_eq_of_line (h : TwoParities G C Y v π σ) (hP : IsPathFrom G P p q)
    (hPC : ∀ x ∈ P, x ∈ C) (hvp : G.Adj v p) (hvq : G.Adj v q)
    (hint : ∀ x ∈ interior P, ¬ G.Adj v x) (hne : p ≠ q) (hpq : ¬ G.Adj p q) (hsame : π p = π q)
    (hedge : ¬ listCompleteEdges G Y C ⊆ listCompleteEdges G Y P) (hx : x ∈ interior P)
    (hxY : ¬ VertexComplete G x Y) : π x = π p := by
  by_contra hopp
  have hw := h.isOddWheel.toIsWheel
  have hvP : v ∉ P := fun hv => h.notMem_rim (hPC v hv)
  -- the vertex `v` closes the path to a hole with the same complete edges
  have hH : IsHoleList G (v :: P) := hP.isHoleList_cons
    (by have := hP.three_le_length_of_not_adj hne hpq; rw [pathLength]; omega) hvp hvq hvP hint
  have hedges := fun T : List V => listCompleteEdges_cons (l := T) h.not_complete
  have hHeven : Even (listCompleteEdges G Y (v :: P)).ncard := by
    rw [hedges, ← Nat.not_odd_iff_even, ← h.left.ne_iff_odd hP hPC]
    exact not_not.mpr hsame
  -- the part of the path up to `x` has an odd number of complete edges
  obtain ⟨T, R, rfl, -, hR, hT, -⟩ := hP.exists_append_of_mem_interior hx
  have hTP : ∀ y ∈ T ++ [x], y ∈ T ++ x :: R := by grind
  have hTodd := (h.left.ne_iff_odd hT fun y hy => hPC y (hTP y hy)).mp (Ne.symm hopp)
  have hvT : IsPathFrom G (v :: (T ++ [x])) v x :=
    ⟨IsHoleList.isPathList_of_append (l' := R) (by simpa using hH) (List.cons_ne_nil _ _) hR, rfl,
      List.getLast?_concat (l := v :: T)⟩
  -- so `T` has two complete vertices, and the hole has length at least six
  have h6 : 6 ≤ (v :: (T ++ x :: R)).length := by
    obtain ⟨_, y, hy, z, hz, -, hyz⟩ := (Set.ncard_pos finite_listCompleteEdges).mp hTodd.pos
    have hTx : ∀ {w}, w ∈ T ++ [x] → VertexComplete G w Y → w ∈ T := fun hw hwY => by
      rcases List.mem_append.mp hw with hw | hw
      exacts [hw, (hxY (List.mem_singleton.mp hw ▸ hwY)).elim]
    have h2 := two_le_length_of_mem_ne (hTx hy hyz.2.1) (hTx hz hyz.2.2) hyz.1.ne
    have h3 := List.length_pos_iff.mpr hR
    have h4 := Nat.even_iff.mp (h.isBerge.even_of_isHoleList hH)
    simp only [List.length_cons, List.length_append] at h4 ⊢
    omega
  have hodd : IsOddWheel G (v :: (T ++ x :: R)) Y := hH.isOddWheel_of_opposite h6
    hw.anticonnected (List.forall_mem_cons.mpr ⟨h.notMem_hub, fun y hy => hw.notMem y (hPC y hy)⟩)
    hHeven ((hH.oppositeWheelParity_iff_odd hHeven hvT
      (List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun y hy =>
        List.mem_cons_of_mem _ (hTP y hy)⟩)).mpr ((hedges _).symm ▸ hTodd)) h.not_complete hxY
  -- it has fewer complete edges than `C`
  refine (h.min _ hodd).not_gt (Set.ncard_lt_ncard ?_ finite_listCompleteEdges)
  rw [hedges]
  exact ⟨listCompleteEdges_subset fun y hy _ _ _ => hPC y hy, hedge⟩

/-- On a rim path between two nonadjacent neighbours of `v` with no other neighbour of `v`, all
vertices have the same colour for `Y ∪ {v}`. All its vertices that are not `Y`-complete or are
neighbours of `v` have the same colour for `Y`. -/
private theorem eq_of_line (h : TwoParities G C Y v π σ) (hP : IsPathFrom G P p q)
    (hPC : ∀ x ∈ P, x ∈ C) (hvp : G.Adj v p) (hvq : G.Adj v q)
    (hint : ∀ x ∈ interior P, ¬ G.Adj v x) (hne : p ≠ q) (hpq : ¬ G.Adj p q) (hx : x ∈ P)
    (hxv : ¬ VertexComplete G x Y ∨ G.Adj v x) : π x = π p ∧ σ x = σ p := by
  -- the path has no `(Y ∪ {v})`-complete edge
  have hnone : ∀ y ∈ P, ∀ z ∈ P, ¬ EdgeComplete G (Y ∪ {v}) y z := fun y hy z hz hyz =>
    no_completeEdge_of_not_adj (fun w hw hwY => by_contra fun hwpq => hint w
      (hP.mem_interior_iff.mpr ⟨hw, not_or.mp hwpq⟩) (hwY v (Or.inr rfl)).symm) hpq
      ⟨y, hy, z, hz, hyz⟩
  have hsame : π p = π q := by_contra fun hpq =>
    have ⟨y, hy, z, hz, hyz⟩ := h.exists_edge_of_ne hP hPC hvp hvq hpq
    hnone y hy z hz hyz
  constructor
  · rcases hP.eq_or_eq_or_mem_interior hx with rfl | rfl | hx
    · rfl
    · exact hsame.symm
    refine h.left_eq_of_line hP hPC hvp hvq hint hne hpq hsame (fun hsub => ?_) hx
      (hxv.resolve_right (hint x hx))
    obtain ⟨c, hc, d, hd, hcd⟩ := h.exists_edge
    obtain ⟨y, hy, z, hz, he, -⟩ := hsub ⟨c, hc, d, hd, rfl, hcd.mono Set.subset_union_left⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hnone c hy d hz hcd, hnone d hy c hz hcd.symm]
  · obtain ⟨L, M, rfl⟩ := List.append_of_mem hx
    have hL : ∀ y ∈ L ++ [x], y ∈ L ++ x :: M := by grind
    by_contra hσ
    have := (h.right.ne_iff_odd hP.of_append_cons.1 fun y hy => hPC y (hL y hy)).mp (Ne.symm hσ)
    rw [listCompleteEdges_eq_empty fun y hy z hz => hnone y (hL y hy) z (hL z hz),
      Set.ncard_empty] at this
    exact absurd this (by decide)

/-- Walk along a rim path between two neighbours of `v`. The colours for `Y` and for `Y ∪ {v}` agree
at the vertices that are not `Y`-complete and at the neighbours of `v`, up to exchanging the two
colours. -/
private theorem eq_iff_eq (h : TwoParities G C Y v π σ) (hP : IsPathFrom G P p q)
    (hPC : ∀ x ∈ P, x ∈ C) (hvp : G.Adj v p) (hvq : G.Adj v q) (hx : x ∈ P)
    (hxv : ¬ VertexComplete G x Y ∨ G.Adj v x) : π x = π p ↔ σ x = σ p := by
  induction hn : P.length using Nat.strong_induction_on generalizing P p q x with
  | _ n ih =>
  subst hn
  by_cases hint : ∀ x ∈ interior P, ¬ G.Adj v x
  · by_cases hxp : x = p
    · simp [hxp]
    by_cases hpq : G.Adj p q
    · -- one edge
      obtain rfl := (hP.eq_or_eq_of_pathLength_one (hP.adj_ends_iff.mp hpq) x hx).resolve_left hxp
      obtain ⟨hpP, hxP⟩ := hP.ends_mem
      have h1 : EdgeComplete G Y p x ↔ EdgeComplete G (Y ∪ {v}) p x :=
        ⟨fun h => ⟨hpq, fun y hy => hy.elim (h.2.1 y) fun h => h ▸ hvp.symm,
          fun y hy => hy.elim (h.2.2 y) fun h => h ▸ hvq.symm⟩,
          fun h => h.mono Set.subset_union_left⟩
      rw [eq_comm, eq_comm (a := σ x)]
      exact not_iff_not.mp ((h.left.edge_iff p (hPC p hpP) x (hPC x hxP) hpq).trans
        (h1.trans (h.right.edge_iff p (hPC p hpP) x (hPC x hxP) hpq).symm))
    · have hne : p ≠ q := by
        rintro rfl
        rw [hP.eq_singleton_of_self] at hx
        exact hxp (List.mem_singleton.mp hx)
      exact iff_of_true (h.eq_of_line hP hPC hvp hvq hint hne hpq hx hxv).1
        (h.eq_of_line hP hPC hvp hvq hint hne hpq hx hxv).2
  · -- split the path at a neighbour `y` of `v`
    push Not at hint
    obtain ⟨y, hy, hvy⟩ := hint
    obtain ⟨L, M, rfl, hL, hM, hpy, hyq⟩ := hP.exists_append_of_mem_interior hy
    have hL := List.length_pos_iff.mpr hL
    have hM := List.length_pos_iff.mpr hM
    have h1 := fun {z} => ih (L ++ [y]).length (by
        simp only [List.length_append, List.length_cons, List.length_nil, zero_add,
          add_lt_add_iff_left, lt_add_iff_pos_left]
        omega) hpy
      (fun z hz => hPC z (by grind)) hvp hvy (x := z)
    by_cases hxL : x ∈ L ++ [y]
    · exact h1 hxL hxv rfl
    have h2 := ih (y :: M).length (by grind) hyq (fun z hz => hPC z (by grind)) hvy hvq
      (by grind) hxv rfl
    have h3 := h1 (z := y) (by simp) (Or.inr hvy) rfl
    have := h.left.lt_two x; have := h.left.lt_two p; have := h.left.lt_two y
    have := h.right.lt_two x; have := h.right.lt_two p; have := h.right.lt_two y
    omega

end TwoParities

/-- Let `(C, Y)` be an odd wheel in a graph of the class `F₆` such that no odd wheel has a larger
hub and no odd wheel with hub `Y` has fewer `Y`-complete rim edges. Let `v` be a vertex off the
wheel that is not `Y`-complete. Then two rim neighbours of `v` of opposite wheel parity are
adjacent. This is step (1) in the proof of statement 16.3 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem adj_of_opposite_of_isOddWheel [Finite V] (hG : InF6 G) (hodd : IsOddWheel G C Y)
    (hmax : ¬ ∃ (C' : List V) (Y' : Set V), IsOddWheel G C' Y' ∧ Y ⊂ Y')
    (hmin : ∀ C', IsOddWheel G C' Y →
      (listCompleteEdges G Y C).ncard ≤ (listCompleteEdges G Y C').ncard)
    (hv : SeesOppositeParity G C Y v a b) : G.Adj a b := by
  by_contra hnadj
  have hw := hodd.toIsWheel
  have hC := hw.isHoleList
  have hanti := hw.anticonnected.union_singleton hv.not_vertexComplete
  -- the two rim paths between `a` and `b` have `(Y ∪ {v})`-complete edges `cd` and `c'd'`
  obtain ⟨P, hP, hPC⟩ := hC.exists_path_of_mem hv.left_mem hv.right_mem
  obtain ⟨Q, hQ, hmem, hPQ, -⟩ := hC.exists_complementary_path hP hPC hv.ne hnadj
  have hQC : ∀ x ∈ Q, x ∈ C := fun x hx => (hmem x).mpr (Or.inr hx)
  obtain ⟨c, hc, d, hd, hcd⟩ := hw.exists_completeEdge_of_opposite hG hv hP hPC
  obtain ⟨c', hc', d', hd', hcd'⟩ := hw.exists_completeEdge_of_opposite hG hv hQ hQC
  -- one of `c'` and `d'` is not on `P`, so the number of these edges of `C` is even
  obtain ⟨w, hwC, hwP, hwY⟩ : ∃ w ∈ C, w ∉ P ∧ VertexComplete G w (Y ∪ {v}) := by
    by_contra! h
    have hc'P := by_contra fun hcP => h c' (hQC c' hc') hcP hcd'.2.1
    have hd'P := by_contra fun hdP => h d' (hQC d' hd') hdP hcd'.2.2
    rcases hPQ c' hc'P hc' with rfl | rfl <;> rcases hPQ d' hd'P hd' with rfl | rfl
    exacts [hcd'.1.ne rfl, hnadj hcd'.1, hnadj hcd'.1.symm, hcd'.1.ne rfl]
  have heven := even_completeEdges_of_three hG.isBerge hanti hC ⟨hPC c hc, hcd.2.1⟩
    ⟨hPC d hd, hcd.2.2⟩ ⟨hwC, hwY⟩ hcd.1.ne (fun h => hwP (h ▸ hc)) fun h => hwP (h ▸ hd)
  obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hG.isBerge
  obtain ⟨σ, hσ⟩ := hC.exists_parity_colouring heven
  have h : TwoParities G C Y v π σ := ⟨hG.isBerge, hodd, hmin, hv.notMem_rim, hv.notMem_hub,
    hv.not_vertexComplete, hπ, hσ, ⟨c, hPC c hc, d, hPC d hd, hcd⟩, fun hP hPC hvp hvq hne =>
      hw.exists_completeEdge_of_opposite hG
        { hv with
          toOppositeWheelParity := (hπ.opposite_iff hC (hPC _ hP.ends_mem.1)
            (hPC _ hP.ends_mem.2)).mpr hne
          adj_left := hvp
          adj_right := hvq } hP hPC⟩
  -- so two vertices that are not `Y`-complete have opposite parity for `Y ∪ {v}` as well
  have hall : ∀ x ∈ C, ¬ VertexComplete G x Y → (π x = π a ↔ σ x = σ a) := fun x hx hxY =>
    ((hmem x).mp hx).elim (fun hxP => h.eq_iff_eq hP hPC hv.adj_left hv.adj_right hxP (Or.inl hxY))
      fun hxQ => h.eq_iff_eq hQ hQC hv.adj_left hv.adj_right hxQ (Or.inl hxY)
  obtain ⟨x, y, hxy, hxY, hyY⟩ := hodd.exists_opposite hG.isBerge
  have h1 := hall x hxy.left_mem hxY
  have h2 := hall y hxy.right_mem hyY
  have h3 := (hπ.opposite_iff hC hxy.left_mem hxy.right_mem).mp hxy
  have := hπ.lt_two x; have := hπ.lt_two y; have := hπ.lt_two a
  refine hmax ⟨C, Y ∪ {v}, hC.isOddWheel_of_opposite hw.six_le_length hanti
    (fun x hx h => h.elim (hw.notMem x hx) fun h => hv.notMem_rim (h ▸ hx)) heven
    ((hσ.opposite_iff hC hxy.left_mem hxy.right_mem).mpr (by omega))
    (fun h => hxY (h.mono Set.subset_union_left)) (fun h => hyY (h.mono Set.subset_union_left)),
    Set.union_singleton ▸ Set.ssubset_insert hv.notMem_hub⟩

end PaperLib.PerfectGraph
