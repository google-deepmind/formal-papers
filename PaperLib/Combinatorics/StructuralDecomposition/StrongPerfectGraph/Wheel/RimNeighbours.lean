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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteTriple
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# The rim neighbours of a vertex of a wheel

Let `z` be a vertex of the rim `C` of a wheel, with rim neighbours `x₀` and `x₁`. The other vertices
of `C` are the vertices of a path, so they form a connected set `A₀` with no neighbour of `z`. This
file proves that `(z, A₀)` is a frame with the wheel system `x₀, x₁`, and that a vertex with at
least four neighbours on `C` has a neighbour in `A₀`.

## Main results

* `IsHoleList.isRimNeighbours_of_adj`, `IsHoleList.exists_isRimNeighbours`: finding the two rim
  neighbours
* `IsRimNeighbours.exists_path_avoiding`: the path of the other rim vertices
* `IsTriplePath.exists_hole`: replacing a rim vertex by a path between its two rim neighbours
* `IsCompleteTriple.isKite`: three consecutive complete rim vertices give a kite
* `IsRimNeighbours.isFrame_rim`: the rest of the rim gives a frame
* `IsRimNeighbours.exists_isWheelSystem_rim`: the two rim neighbours form a wheel system
* `IsWheel.exists_vertexComplete_ne`: a complete rim vertex other than three given vertices
* `IsWheel.exists_adj_rim`: every hub vertex has a neighbour in the rest of the rim

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {y z x₀ x₁ : V}

/-- The two rim neighbours of `z` may be listed in either order. -/
theorem IsRimNeighbours.symm (h : IsRimNeighbours G C z x₀ x₁) : IsRimNeighbours G C z x₁ x₀ :=
  ⟨h.ne.symm, h.right_mem, h.left_mem, h.adj_right, h.adj_left,
    fun w hw hadj => (h.eq_or_eq w hw hadj).symm, h.mem⟩

/-- Reversing the path over the consecutive rim vertices `p, q, r` gives a path over `r, q, p`. -/
theorem IsTriplePath.symm {F : Set V} {p q r : V} {P : List V} (h : IsTriplePath G C Y F p q r P) :
    IsTriplePath G C Y F r q p P.reverse where
  toIsRimNeighbours := h.toIsRimNeighbours.symm
  vertexComplete_left := h.vertexComplete_right
  vertexComplete_middle := h.vertexComplete_middle
  vertexComplete_right := h.vertexComplete_left
  isPathFrom := h.isPathFrom.reverse
  interior_mem v hv := h.interior_mem v (mem_interior_reverse.mp hv)
  eq_of_adj v hv u hu hvu := by
    have := h.eq_of_adj v (mem_interior_reverse.mp hv) u hu hvu
    tauto

/-- The two rim neighbours of a vertex are not adjacent, since a hole has no triangle. -/
theorem IsRimNeighbours.not_adj (h : IsRimNeighbours G C z x₀ x₁) (hC : IsHoleList G C) :
    ¬ G.Adj x₀ x₁ :=
  hC.no_triangle h.left_mem h.mem h.right_mem h.adj_left.symm h.adj_right

/-- Two distinct neighbours of `z` on a hole are its two rim neighbours. -/
theorem IsHoleList.isRimNeighbours_of_adj (hC : IsHoleList G C) (hz : z ∈ C)
    (h₀ : x₀ ∈ C) (h₁ : x₁ ∈ C) (hne : x₀ ≠ x₁) (hz₀ : G.Adj z x₀) (hz₁ : G.Adj z x₁) :
    IsRimNeighbours G C z x₀ x₁ := by
  obtain ⟨q, -, -, hmem, hadj⟩ :=
    hC.exists_path_minus_vertex_of_ne hz h₀ h₁ hne hz₀ hz₁
  exact ⟨hne, h₀, h₁, hz₀, hz₁, fun w hw h => (hadj w ((hmem w).mpr ⟨hw, h.ne'⟩)).mp h, hz⟩

/-- Let `x₀` be a neighbour of `z` on a hole. Then `z` has a second rim neighbour. -/
theorem IsHoleList.exists_isRimNeighbours_of_adj (hC : IsHoleList G C) (hz : z ∈ C)
    (h₀ : x₀ ∈ C) (hz₀ : G.Adj z x₀) : ∃ x₁, IsRimNeighbours G C z x₀ x₁ := by
  obtain ⟨q, a, hq, hqlen, hmem, hadj⟩ := hC.exists_path_minus_vertex_to hz h₀ hz₀
  have ha := hq.ends_mem.1
  have h4 := hC.four_le_length
  exact ⟨a, hC.isRimNeighbours_of_adj hz h₀ ((hmem a).mp ha).1
    (hq.ends_ne (by simp only [pathLength]; omega)).symm hz₀
    ((hadj a ha).mpr (Or.inl rfl))⟩

/-- Every vertex of a hole has two rim neighbours. -/
theorem IsHoleList.exists_isRimNeighbours (hC : IsHoleList G C) (hz : z ∈ C) :
    ∃ x₀ x₁, IsRimNeighbours G C z x₀ x₁ := by
  obtain ⟨q, a, b, hq, -, hmem, hadj⟩ := hC.exists_path_minus_vertex hz
  have ha := hq.ends_mem.1
  exact ⟨a, hC.exists_isRimNeighbours_of_adj hz ((hmem a).mp ha).1 ((hadj a ha).mpr (Or.inl rfl))⟩

/-- Deleting `z` from the hole leaves a path between the two rim neighbours of `z`. -/
theorem IsRimNeighbours.exists_path_avoiding (h : IsRimNeighbours G C z x₀ x₁)
    (hC : IsHoleList G C) :
    ∃ q, IsPathFrom G q x₀ x₁ ∧ q.length + 1 = C.length ∧ (∀ v, v ∈ q ↔ v ∈ C ∧ v ≠ z) ∧
      ∀ v ∈ q, G.Adj z v ↔ v = x₀ ∨ v = x₁ :=
  hC.exists_path_minus_vertex_of_ne h.mem h.left_mem h.right_mem h.ne h.adj_left h.adj_right

/-- A connected set of rim vertices that contains the two rim neighbours of `z` but not `z` itself
contains all other rim vertices. -/
theorem IsRimNeighbours.mem_of_connectedSet (h : IsRimNeighbours G C z x₀ x₁) (hC : IsHoleList G C)
    {S : Set V} (hS : ConnectedSet G S) (hSC : ∀ v ∈ S, v ∈ C ∧ v ≠ z) (h₀ : x₀ ∈ S) (h₁ : x₁ ∈ S)
    {v : V} (hv : v ∈ C) (hvz : v ≠ z) : v ∈ S := by
  obtain ⟨q, hq, -, hmem, -⟩ := h.exists_path_avoiding hC
  exact hq.subset_of_connectedSet (fun w hw => (hmem w).mpr (hSC w hw)) hS h₀ h₁
    ((hmem v).mpr ⟨hv, hvz⟩)

/-- The rest of the rim is the interior of a path between the two rim neighbours of `z`. -/
private theorem IsRimNeighbours.exists_path (h : IsRimNeighbours G C z x₀ x₁)
    (hC : IsHoleList G C) (hlen : 5 ≤ C.length) :
    ∃ q, IsPathFrom G q x₀ x₁ ∧ 4 ≤ q.length ∧
      {v | v ∈ C} \ {z, x₀, x₁} = {v | v ∈ interior q} := by
  obtain ⟨q, hq, hqlen, hmem, -⟩ := h.exists_path_avoiding hC
  refine ⟨q, hq, by omega, Set.ext fun v => ?_⟩
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    hq.mem_interior_iff, hmem v]
  tauto

/-- Let `P` be a path off the rim that joins the ends of three consecutive `Y`-complete vertices
`p, q, r` of a hole `C` of length at least six, and let `P` have no internal `Y`-complete vertex.
Then `C` without `q` and the interior of `P` form a hole of length at least six. Its `Y`-complete
edges are also `Y`-complete edges of `C`, and it has fewer of them. -/
theorem IsTriplePath.exists_hole {F : Set V} {p q r : V} {P : List V}
    (h : IsTriplePath G C Y F p q r P) (hC : IsHoleList G C) (h6 : 6 ≤ C.length)
    (hFC : ∀ v ∈ F, v ∉ C) (hFY : ∀ v ∈ F, ¬ VertexComplete G v Y) :
    ∃ C', IsHoleList G C' ∧ 6 ≤ C'.length ∧
      (∀ v, v ∈ C' ↔ (v ∈ C ∧ v ≠ q) ∨ v ∈ interior P) ∧
      listCompleteEdges G Y C' ⊂ listCompleteEdges G Y C := by
  obtain ⟨D, hD, hDlen, hDmem, -⟩ := h.exists_path_avoiding hC
  have h3 := h.isPathFrom.three_le_length_of_not_adj h.ne (h.not_adj hC)
  obtain ⟨hC', hlen'⟩ := hD.isHoleList_append_interior_reverse h.isPathFrom (by omega)
    (fun v hv hv' => hFC v (h.interior_mem v hv') ((hDmem v).mp (interior_subset hv)).1)
    fun v hv v' hv' hadj => by
      obtain ⟨hvD, hvp, hvr⟩ := hD.mem_interior_iff.mp hv
      obtain ⟨hvC, hvq⟩ := (hDmem v).mp hvD
      exact (h.eq_of_adj v' hv' v hvC hadj.symm).elim hvp fun h => h.elim hvq hvr
  have hmem : ∀ v, v ∈ D ++ (interior P).reverse ↔ (v ∈ C ∧ v ≠ q) ∨ v ∈ interior P := fun v => by
    rw [List.mem_append, List.mem_reverse, hDmem v]
  have hYmem : ∀ v ∈ D ++ (interior P).reverse, VertexComplete G v Y → v ∈ C ∧ v ≠ q :=
    fun v hv hvY => ((hmem v).mp hv).resolve_right fun hv => hFY v (h.interior_mem v hv) hvY
  refine ⟨_, hC', by rw [hlen']; simp only [pathLength]; omega, hmem,
    listCompleteEdges_subset fun u hu v _ huv => (hYmem u hu huv.2.1).1, fun hsup => ?_⟩
  obtain ⟨u, hu, v, hv, he, -⟩ := hsup ⟨p, h.left_mem, q, h.mem, rfl, h.adj_left.symm,
    h.vertexComplete_left, h.vertexComplete_middle⟩
  have hqC : q ∈ D ++ (interior P).reverse := by
    rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h ▸ hv, h ▸ hu]
  exact (hYmem q hqC h.vertexComplete_middle).2 rfl

/-- A vertex `y` off a wheel `(C, Y)` that is not `Y`-complete is a kite if it has at least four rim
neighbours and some three consecutive rim vertices are `(Y ∪ {y})`-complete. -/
theorem IsCompleteTriple.isKite {p q r : V} (h : IsCompleteTriple G C (Y ∪ {y}) p q r)
    (hw : IsWheel G C Y) (hyC : y ∉ C) (hyY : y ∉ Y) (hy : ¬ VertexComplete G y Y)
    (h4 : 4 ≤ {c | c ∈ C ∧ G.Adj y c}.ncard) : IsKite G C Y y := by
  obtain ⟨hp, hq, hr⟩ := h.adj (v := y) (Or.inr rfl)
  have h' := h.mono Set.subset_union_left
  refine ⟨hw, hyY, hyC, hy, h4, p, q, r, h.toIsRimNeighbours, ?_⟩
  rintro v (rfl | rfl | rfl)
  exacts [⟨hp, h'.vertexComplete_left⟩, ⟨hq, h'.vertexComplete_middle⟩,
    ⟨hr, h'.vertexComplete_right⟩]

/-- Let `x₀` and `x₁` be the rim neighbours of `z` on a hole `C` of length at least five. Then `z`
and `V(C) \ {z, x₀, x₁}` form a frame. -/
theorem IsRimNeighbours.isFrame_rim (h : IsRimNeighbours G C z x₀ x₁) (hC : IsHoleList G C)
    (hlen : 5 ≤ C.length) : IsFrame G z ({v | v ∈ C} \ {z, x₀, x₁}) where
  nonempty := by
    obtain ⟨q, hq, hq4, hset⟩ := h.exists_path hC hlen
    obtain ⟨v, hv, -⟩ := hq.exists_interior_adj_head (by omega)
    exact ⟨v, hset ▸ hv⟩
  connectedSet := by
    obtain ⟨q, hq, -, hset⟩ := h.exists_path hC hlen
    exact hset ▸ hq.isPathList.connectedSet_interior
  notMem hz := hz.2 (Or.inl rfl)
  not_adj v hv hadj := hv.2 (Or.inr (h.eq_or_eq v hv.1 hadj))

/-- Let `x₀` and `x₁` be the rim neighbours of `z` on a hole `C` of length at least five. Then
`x₀, x₁` is a wheel system for the frame of `z` and `V(C) \ {z, x₀, x₁}`. -/
theorem IsRimNeighbours.exists_isWheelSystem_rim (h : IsRimNeighbours G C z x₀ x₁)
    (hC : IsHoleList G C) (hlen : 5 ≤ C.length) :
    ∃ x : ℕ → V, x 0 = x₀ ∧ x 1 = x₁ ∧ IsWheelSystem G z ({v | v ∈ C} \ {z, x₀, x₁}) x 1 := by
  obtain ⟨x, rfl, rfl⟩ : ∃ x : ℕ → V, x 0 = x₀ ∧ x 1 = x₁ :=
    ⟨fun i => if i = 0 then x₀ else x₁, by simp, by simp⟩
  refine ⟨x, rfl, rfl, le_rfl, fun j hj k hk he => ?_, fun j hj => ?_, ?_,
    fun i hi hi' => absurd (hi.trans hi') (by decide), fun i hi hi' hc => ?_, fun j hj => ?_⟩
  · interval_cases j <;> interval_cases k
    exacts [rfl, (h.ne he).elim, (h.ne he.symm).elim, rfl]
  · interval_cases j
    exacts [⟨fun hm => hm.2 (by simp), h.adj_left.ne'⟩, ⟨fun hm => hm.2 (by simp), h.adj_right.ne'⟩]
  · obtain ⟨q, hq, hq4, hset⟩ := h.exists_path hC hlen
    rw [hset]
    exact ⟨hq.exists_interior_adj_head (by omega), hq.exists_interior_adj_last (by omega),
      fun a ha hc => hq.not_adj_both_ends hq4 (interior_subset ha)
        ⟨(hc _ (by simp)).symm, (hc _ (by simp)).symm⟩⟩
  · obtain rfl : i = 1 := le_antisymm hi' hi
    exact h.not_adj hC (hc _ (self_mem_wheelSystemX x le_rfl)).symm
  · interval_cases j
    exacts [h.adj_left, h.adj_right]

/-- A vertex with at least four neighbours on `C` has one outside any set of three vertices. -/
theorem exists_adj_rim_of_four_le (h : 4 ≤ {c | c ∈ C ∧ G.Adj y c}.ncard) (a b c : V) :
    ∃ v ∈ {v | v ∈ C} \ {a, b, c}, G.Adj y v := by
  obtain ⟨v, ⟨hvC, hadj⟩, hva, hvb, hvc⟩ := exists_mem_ne_triple h a b c
  exact ⟨v, ⟨hvC, by simp [hva, hvb, hvc]⟩, hadj⟩

/-- The rim of a wheel has a `Y`-complete vertex other than three given vertices, since the four
ends of two disjoint `Y`-complete rim edges are `Y`-complete. -/
theorem IsWheel.exists_vertexComplete_ne (hw : IsWheel G C Y) (a b c : V) :
    ∃ v ∈ C, VertexComplete G v Y ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c := by
  obtain ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hpr, hps, hqr, hqs⟩ := hw.exists_edges
  have h4 : 4 ≤ {v | v ∈ C ∧ VertexComplete G v Y}.ncard :=
    four_le_ncard ((List.finite_toSet C).subset fun _ hv => hv.1) ⟨hp, hpq.2.1⟩ ⟨hq, hpq.2.2⟩
      ⟨hr, hrs.2.1⟩ ⟨hs, hrs.2.2⟩ hpq.1.ne hpr hps hqr hqs hrs.1.ne
  obtain ⟨v, ⟨hv, hvY⟩, hne⟩ := exists_mem_ne_triple h4 a b c
  exact ⟨v, hv, hvY, hne⟩

/-- Every vertex of the hub of a wheel has a neighbour on the rim outside any set of three vertices,
since the rim has a `Y`-complete vertex outside this set. -/
theorem IsWheel.exists_adj_rim (hw : IsWheel G C Y) (hy : y ∈ Y) (a b c : V) :
    ∃ v ∈ {v | v ∈ C} \ {a, b, c}, G.Adj y v := by
  obtain ⟨v, hv, hvY, hva, hvb, hvc⟩ := hw.exists_vertexComplete_ne a b c
  exact ⟨v, ⟨hv, by simp [hva, hvb, hvc]⟩, (hvY y hy).symm⟩

end PaperLib.PerfectGraph
