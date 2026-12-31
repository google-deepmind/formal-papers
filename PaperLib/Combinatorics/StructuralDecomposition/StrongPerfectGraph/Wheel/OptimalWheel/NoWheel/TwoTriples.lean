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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.DisjointCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TriplePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import Mathlib.Tactic.TypeStar

/-!
# A rim with four complete edges

Suppose `G` has a wheel. Take an optimal wheel `(C, Y)` such that `C` has as few `Y`-complete edges
as possible for its hub. This file shows that `C` has exactly four `Y`-complete edges, and that they
are the edges at two rim vertices `z` and `c`.

The proof starts with a path over three consecutive `Y`-complete rim vertices `p, c, r`. It gives a
second hole, in which the path replaces `c`, and this hole has two `Y`-complete edges less than `C`.
So it is not the rim of a wheel with hub `Y`, and any two of its `Y`-complete edges have a common
end. The number of `Y`-complete edges of `C` is even, so there are exactly two edges besides `pc`
and `cr`, and `z` is their common end.

## Main definitions

* `IsTwoTriples`: the `Y`-complete rim edges are the edges at `z` and `c`

## Main results

* `exists_optimalWheel_isTwoTriples`: the optimal wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {z c : V}

/-- The distinct nonadjacent rim vertices `z` and `c` and their rim neighbours are `Y`-complete, and
every `Y`-complete rim edge has `z` or `c` as an end. -/
structure IsTwoTriples (G : SimpleGraph V) (C : List V) (Y : Set V) (z c : V) : Prop where
  /-- The vertex `z` is on the rim. -/
  left_mem : z ∈ C
  /-- The vertex `c` is on the rim. -/
  right_mem : c ∈ C
  /-- The vertices `z` and `c` are distinct. -/
  ne : z ≠ c
  /-- The vertices `z` and `c` are not adjacent. -/
  not_adj : ¬ G.Adj z c
  /-- The vertex `z` is `Y`-complete. -/
  vertexComplete_left : VertexComplete G z Y
  /-- The vertex `c` is `Y`-complete. -/
  vertexComplete_right : VertexComplete G c Y
  /-- The rim neighbours of `z` and `c` are `Y`-complete. -/
  vertexComplete_of_adj : ∀ v ∈ C, G.Adj z v ∨ G.Adj c v → VertexComplete G v Y
  /-- Every `Y`-complete rim edge has `z` or `c` as an end. -/
  eq_of_edgeComplete : ∀ a ∈ C, ∀ b ∈ C, EdgeComplete G Y a b → a = z ∨ a = c ∨ b = z ∨ b = c

/-- Let `G` be in `F₈` with no balanced skew partition. If `G` has a wheel, then it has an optimal
wheel `(C, Y)` whose `Y`-complete rim edges are the edges at two nonadjacent rim vertices. -/
theorem exists_optimalWheel_isTwoTriples [Finite V] (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) (hex : ∃ C Y, IsWheel G C Y) :
    ∃ C Y, OptimalWheel G C Y ∧ ∃ z c, IsTwoTriples G C Y z c := by
  obtain ⟨C, Y, hw, hmax, hmin⟩ := exists_max_hub_min_completeEdges G hex
  have hopt : OptimalWheel G C Y := ⟨hw, hmax⟩
  obtain ⟨p, c, r, P, h⟩ := exists_triple_path_of_optimalWheel hG hbsp hopt
  have hC := hw.isHoleList
  -- The hole `C'` in which `P` replaces `c` is not the rim of a wheel with hub `Y`.
  obtain ⟨C', hC', h6, hmem, hlt⟩ :=
    h.exists_hole hC hw.six_le_length (fun _ hv => hv.1) fun _ hv => hv.2.2
  have hnw : ¬ IsWheel G C' Y := fun hw' =>
    (Set.ncard_lt_ncard hlt finite_listCompleteEdges).not_ge (hmin C' hw')
  have hC'Y : ∀ v ∈ C', VertexComplete G v Y → v ∈ C ∧ v ≠ c := fun v hv hvY =>
    ((hmem v).mp hv).resolve_right fun hv => (h.interior_mem v hv).2.2 hvY
  have hCC' : ∀ v ∈ C, v ≠ c → v ∈ C' := fun v hv hvc => (hmem v).mpr (Or.inl ⟨hv, hvc⟩)
  -- Some `Y`-complete edge of `C'` avoids `c`. The number of these edges is even, so there are two.
  have hpos : 0 < (listCompleteEdges G Y C').ncard := by
    obtain ⟨a, ha, b, hb, hac, hbc, hab⟩ := hw.exists_edgeComplete_ne c
    exact (Set.ncard_pos finite_listCompleteEdges).mpr
      ⟨_, a, hCC' a ha hac, b, hCC' b hb hbc, rfl, hab⟩
  obtain ⟨m, hm⟩ := even_completeEdges_of_not_adj hG.isBerge hw.anticonnected hC'
    ⟨hCC' p h.left_mem h.adj_left.ne', h.vertexComplete_left⟩
    ⟨hCC' r h.right_mem h.adj_right.ne', h.vertexComplete_right⟩ h.ne (h.not_adj hC)
  -- So these edges have a common end `z`.
  obtain ⟨z, hz, x₀, hx₀, x₁, hx₁, hx, h₀, h₁, hall⟩ := (hC'.isWheel_or_exists_common_end h6
    hw.nonempty hw.anticonnected (fun v hv => ((hmem v).mp hv).elim (fun hv => hw.notMem v hv.1)
      fun hv => (h.interior_mem v hv).2.1) (by omega)).resolve_left hnw
  replace hz := hC'Y z hz h₀.2.1
  replace hx₀ := hC'Y x₀ hx₀ h₀.2.2
  replace hx₁ := hC'Y x₁ hx₁ h₁.2.2
  have hz' := hC.isRimNeighbours_of_adj hz.1 hx₀.1 hx₁.1 hx h₀.1 h₁.1
  refine ⟨C, Y, hopt, z, c, hz.1, h.mem, hz.2, fun hzc => ?_, h₀.2.1, h.vertexComplete_middle, ?_,
    fun u hu v hv huv => ?_⟩
  · exact (hz'.eq_or_eq c h.mem hzc).elim hx₀.2.symm hx₁.2.symm
  · rintro v hv (hzv | hcv)
    · rcases hz'.eq_or_eq v hv hzv with rfl | rfl
      exacts [h₀.2.2, h₁.2.2]
    · rcases h.eq_or_eq v hv hcv with rfl | rfl
      exacts [h.vertexComplete_left, h.vertexComplete_right]
  · by_contra! hne
    obtain ⟨huz, huc, hvz, hvc⟩ := hne
    exact (hall u (hCC' u hu huc) v (hCC' v hv hvc) huv).elim huz hvz

/-- The graph used in the witness below: the hole `0, 1, …, 7` together with the vertex `8`, which
is adjacent to all vertices of the hole except `2` and `6`. -/
private def twoTriplesWitnessGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun a b =>
    (a.val < 8 ∧ b.val < 8 ∧ b.val = (a.val + 1) % 8) ∨ (a = 8 ∧ b ≠ 2 ∧ b ≠ 6)

private instance : DecidableRel twoTriplesWitnessGraph.Adj := fun a b => by
  unfold twoTriplesWitnessGraph; infer_instance

/-- In the witness graph, the `{8}`-complete rim edges are the edges at `0` and at `4`. -/
example : IsTwoTriples twoTriplesWitnessGraph [0, 1, 2, 3, 4, 5, 6, 7] {8} 0 4 where
  left_mem := by decide
  right_mem := by decide
  ne := by decide
  not_adj := by decide
  vertexComplete_left := vertexComplete_singleton.mpr (by decide)
  vertexComplete_right := vertexComplete_singleton.mpr (by decide)
  vertexComplete_of_adj := by simp only [vertexComplete_singleton]; decide
  eq_of_edgeComplete := by simp only [EdgeComplete, vertexComplete_singleton]; decide

end PaperLib.PerfectGraph
