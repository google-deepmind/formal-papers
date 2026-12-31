/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Wheels

A wheel is a pair `(C, Y)`, where the rim `C` is a hole of length at least six and the hub `Y` is a
nonempty anticonnected set disjoint from `C`, such that `C` has two disjoint `Y`-complete edges. A
segment is a maximal subpath of the rim whose vertices are all `Y`-complete, and a wheel is odd if
some segment has odd length. Two rim vertices have the same wheel parity if some path of the rim
between them has an even number of `Y`-complete edges. A wheel is optimal if its hub is not properly
contained in the hub of another wheel. This file defines wheels, segments, odd wheels, wheel parity,
the two rim neighbours of a rim vertex and optimal wheels.

## Main definitions

* `IsWheel`: wheels
* `IsSegment`: maximal runs of complete vertices on a path or hole
* `IsOddWheel`: wheels with a segment of odd length
* `SameWheelParity`: rim vertices of the same wheel parity
* `OppositeWheelParity`: rim vertices of opposite wheel parity
* `IsRimNeighbours`: the two neighbours of a vertex on the rim
* `OptimalWheel`: wheels whose hub cannot be enlarged

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The pair `(C, Y)` is a wheel: `C` is a hole of length at least six, `Y` is nonempty,
anticonnected and disjoint from `C`, and `C` has two `Y`-complete edges with no common end. -/
structure IsWheel (G : SimpleGraph V) (C : List V) (Y : Set V) : Prop where
  /-- The rim `C` is a hole. -/
  isHoleList : IsHoleList G C
  /-- The rim has length at least six. -/
  six_le_length : 6 ≤ C.length
  /-- The hub `Y` is nonempty. -/
  nonempty : Y.Nonempty
  /-- The hub `Y` is anticonnected. -/
  anticonnected : AnticonnectedSet G Y
  /-- No rim vertex is in the hub. -/
  notMem : ∀ v ∈ C, v ∉ Y
  /-- The rim has two `Y`-complete edges `ab` and `cd` with no common end. -/
  exists_edges : ∃ a b c d : V,
    a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
    EdgeComplete G Y a b ∧ EdgeComplete G Y c d ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

/-- The list `S` is a `Y`-segment of the path or hole `H`: a maximal path in `H` whose vertices are
all `Y`-complete. Since `H` is an induced path or cycle, a path in `H` is a path of `G` with all its
vertices on `H`. -/
@[expose] def IsSegment (G : SimpleGraph V) (H : List V) (Y : Set V) (S : List V) : Prop :=
  MaximalFor (fun T : List V => IsPathList G T ∧ ∀ w ∈ T, w ∈ H ∧ VertexComplete G w Y)
    (fun T => {w | w ∈ T}) S

/-- The wheel `(C, Y)` is odd: some `Y`-segment of `C` has odd length. -/
structure IsOddWheel (G : SimpleGraph V) (C : List V) (Y : Set V) : Prop
    extends IsWheel G C Y where
  /-- Some `Y`-segment of `C` has odd length. -/
  exists_segment : ∃ S : List V, IsSegment G C Y S ∧ Odd (pathLength S)

/-- The distinct rim vertices `u` and `v` have the same wheel parity: some path of the rim between
them has an even number of `Y`-complete edges. -/
structure SameWheelParity (G : SimpleGraph V) (C : List V) (Y : Set V) (u v : V) : Prop where
  /-- The two vertices are distinct. -/
  ne : u ≠ v
  /-- The vertex `u` is on the rim. -/
  left_mem : u ∈ C
  /-- The vertex `v` is on the rim. -/
  right_mem : v ∈ C
  /-- Some path of the rim from `u` to `v` has an even number of `Y`-complete edges. -/
  exists_path : ∃ P : List V, IsPathFrom G P u v ∧ (∀ x ∈ P, x ∈ C) ∧
    Even (listCompleteEdges G Y P).ncard

/-- The distinct rim vertices `u` and `v` have opposite wheel parity: they do not have the same
wheel parity. -/
structure OppositeWheelParity (G : SimpleGraph V) (C : List V) (Y : Set V) (u v : V) : Prop where
  /-- The two vertices are distinct. -/
  ne : u ≠ v
  /-- The vertex `u` is on the rim. -/
  left_mem : u ∈ C
  /-- The vertex `v` is on the rim. -/
  right_mem : v ∈ C
  /-- The two vertices do not have the same wheel parity. -/
  not_same : ¬ SameWheelParity G C Y u v

/-- The vertices `x₀` and `x₁` are the two neighbours of the vertex `z` on the rim `C`. -/
structure IsRimNeighbours (G : SimpleGraph V) (C : List V) (z x₀ x₁ : V) : Prop where
  /-- The vertices `x₀` and `x₁` are distinct. -/
  ne : x₀ ≠ x₁
  /-- The vertex `x₀` is on the rim. -/
  left_mem : x₀ ∈ C
  /-- The vertex `x₁` is on the rim. -/
  right_mem : x₁ ∈ C
  /-- The vertex `x₀` is a neighbour of `z`. -/
  adj_left : G.Adj z x₀
  /-- The vertex `x₁` is a neighbour of `z`. -/
  adj_right : G.Adj z x₁
  /-- The vertex `z` has no other neighbour on the rim. -/
  eq_or_eq : ∀ w ∈ C, G.Adj z w → w = x₀ ∨ w = x₁
  /-- The vertex `z` is on the rim. -/
  mem : z ∈ C

/-- The wheel `(C, Y)` is optimal: no wheel `(C', Y')` has `Y` strictly inside `Y'`. -/
structure OptimalWheel (G : SimpleGraph V) (C : List V) (Y : Set V) : Prop
    extends IsWheel G C Y where
  /-- The hub `Y` is not strictly inside the hub of another wheel. -/
  maximal : ¬ ∃ (C' : List V) (Y' : Set V), IsWheel G C' Y' ∧ Y ⊂ Y'

/-- For every vertex `z`, a wheel has a complete rim edge that does not contain `z`, since it has
two complete rim edges with no common end. -/
theorem IsWheel.exists_edgeComplete_ne {G : SimpleGraph V} {C : List V} {Y : Set V}
    (h : IsWheel G C Y) (z : V) : ∃ u ∈ C, ∃ v ∈ C, u ≠ z ∧ v ≠ z ∧ EdgeComplete G Y u v := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hac, had, hbc, hbd⟩ := h.exists_edges
  by_cases hz : a = z ∨ b = z
  · refine ⟨c, hc, d, hd, ?_, ?_, hcd⟩ <;> rintro rfl <;> rcases hz with rfl | rfl <;> contradiction
  · exact ⟨a, ha, b, hb, fun he => hz (Or.inl he), fun he => hz (Or.inr he), hab⟩

/-- If `(C, Y)` is an optimal wheel and `y ∉ Y`, then no wheel has hub `Y ∪ {y}`. -/
theorem OptimalWheel.not_isWheel_union_singleton {G : SimpleGraph V} {C : List V} {Y : Set V}
    {y : V} (h : OptimalWheel G C Y) (hy : y ∉ Y) (C' : List V) : ¬ IsWheel G C' (Y ∪ {y}) :=
  fun hw => h.maximal ⟨C', _, hw, Set.union_singleton ▸ Set.ssubset_insert hy⟩

/-! ### Examples -/

section Examples

/-- The graph of the examples below: the hole `0, 1, 2, 3, 4, 5` together with the vertex `6`, which
is adjacent to `0`, `1`, `3` and `4`. -/
private def wheelWitness : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun a b =>
    (a.val < 6 ∧ b.val < 6 ∧ b.val = (a.val + 1) % 6) ∨ (a = 6 ∧ (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4))

private instance : DecidableRel wheelWitness.Adj := fun a b => by
  unfold wheelWitness; infer_instance

private theorem vertexComplete_wheelWitness {a : Fin 7} :
    VertexComplete wheelWitness a {6} ↔ a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 := by
  simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
  revert a
  decide

private theorem isWheel_wheelWitness : IsWheel wheelWitness [0, 1, 2, 3, 4, 5] {6} where
  isHoleList := by
    refine ⟨by decide, by decide, fun i j hi hj => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  six_le_length := by decide
  nonempty := Set.singleton_nonempty 6
  anticonnected := anticonnectedSet_singleton 6
  notMem := by decide
  exists_edges := by
    refine ⟨0, 1, 3, 4, ?_⟩
    simp only [EdgeComplete, vertexComplete_wheelWitness]
    decide

/-- A wheel: the rim is a hole of length six, the hub is one vertex, and the hub is complete to the
two rim edges `01` and `34`, which have no common end. -/
example : IsWheel wheelWitness [0, 1, 2, 3, 4, 5] {6} := isWheel_wheelWitness

private theorem isSegment_wheelWitness :
    IsSegment wheelWitness [0, 1, 2, 3, 4, 5] {6} [0, 1] := by
  simp only [IsSegment, vertexComplete_wheelWitness]
  refine ⟨⟨isPathList_pair (by decide), by decide⟩, fun T ⟨hT, hTC⟩ h v hv => ?_⟩
  by_contra hv'
  obtain ⟨a, -, ha', b, hb, hb', hab⟩ :=
    (hT.connectedSet_setOf_mem.reachableIn subset_rfl
      (h (show (0 : Fin 7) ∈ [0, 1] by decide)) hv).exists_adj_of_mem_of_notMem
      (C := {w | w ∈ [0, 1]}) (by decide) hv'
  have hbY := (hTC b hb).2
  clear hb
  revert a b
  decide

/-- The path `0-1` is a segment. A path of complete vertices through `0` and `1` contains no other
vertex, because no edge joins `0` or `1` to one of the other complete vertices `3` and `4`. -/
example : IsSegment wheelWitness [0, 1, 2, 3, 4, 5] {6} [0, 1] := isSegment_wheelWitness

/-- The segment `0-1` has one edge, so the wheel is odd. -/
example : IsOddWheel wheelWitness [0, 1, 2, 3, 4, 5] {6} :=
  ⟨isWheel_wheelWitness, [0, 1], isSegment_wheelWitness, by decide⟩

/-- The vertices `1` and `2` have the same wheel parity: the path `1-2` has no complete edge. -/
example : SameWheelParity wheelWitness [0, 1, 2, 3, 4, 5] {6} 1 2 where
  ne := by decide
  left_mem := by decide
  right_mem := by decide
  exists_path := ⟨[1, 2], isPathFrom_pair (by decide), by decide, by
    rw [listCompleteEdges_eq_empty_of_unique (a := 1) (by
      simp only [vertexComplete_wheelWitness]; decide), Set.ncard_empty]
    exact Even.zero⟩

/-- The vertices `0` and `1` have opposite wheel parity: the only path between two adjacent vertices
is the edge that joins them, and the edge `01` is complete. -/
example : OppositeWheelParity wheelWitness [0, 1, 2, 3, 4, 5] {6} 0 1 where
  ne := by decide
  left_mem := by decide
  right_mem := by decide
  not_same := by
    rintro ⟨-, -, -, P, hP, -, heven⟩
    have hlen := hP.isPathList.length_eq_pathLength_add_one
    rw [hP.adj_ends_iff.mp (by decide)] at hlen
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
    obtain rfl : a = 0 := by simpa using hP.head?_eq
    obtain rfl : b = 1 := by simpa using hP.getLast?_eq
    rw [hP.isPathList.even_ncard_listCompleteEdges_cons_cons,
      listCompleteEdges_eq_empty_of_unique (l := [1]) (a := 1) (by simp), Set.ncard_empty] at heven
    refine heven.mp Even.zero ?_
    simp only [EdgeComplete, vertexComplete_wheelWitness]
    decide

/-- The rim neighbours of `1` are `0` and `2`. -/
example : IsRimNeighbours wheelWitness [0, 1, 2, 3, 4, 5] 1 0 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The wheel is optimal: a wheel with a larger hub needs at least six rim vertices and two hub
vertices, but the graph has only seven vertices. -/
example : OptimalWheel wheelWitness [0, 1, 2, 3, 4, 5] {6} := by
  refine ⟨isWheel_wheelWitness, fun ⟨C, Y, hw, hY⟩ => ?_⟩
  have h2 := Set.ncard_lt_ncard hY
  have h6 := (ncard_setOf_mem hw.isHoleList.nodup).symm ▸ hw.six_le_length
  have h7 := Set.ncard_add_ncard_compl Y
  have hle := Set.ncard_le_ncard (show {v | v ∈ C} ⊆ Yᶜ from hw.notMem)
  rw [Set.ncard_singleton] at h2
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h7
  omega

end Examples

end PaperLib.PerfectGraph
