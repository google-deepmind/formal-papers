/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.MixedCliqueLink
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.StarTrackLink
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.TwoTrackCompletion
import Mathlib.Tactic.TypeStar

/-!
# Forbidden configurations in the branch-vertex and branch case

This file builds the configurations that rule out the bad subcases. When `c` is on the branch, it
builds two holes of different parity. When `c` is off the branch, it builds links onto triangles. A
Berge graph allows neither, since a vertex of a Berge graph that can be linked onto a triangle has
at least two neighbours in it.

## Main results

* `exists_holes_of_different_parity_of_branch_vertex_on_branch`: two holes of different parity
* `exists_link_of_last_end_unique_neighbour`: a link from a unique neighbour of `p₂`
* `exists_link_of_last_end_nonadjacent_neighbours`: a link from `p₂` with two nonadjacent neighbours
* `exists_link_of_mixed_clique`: a link from a neighbour of `p₁` onto the triangle at `p₂`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

/-- Suppose `c` is on `q`, `R` is the rung of `q`, and `r` is the vertex of `R` in the clique at
`c`. If `p₁` is adjacent to `s₁` but not to `s₂`, two other vertices of that clique, then there are
two holes of different parity. They come from two paths of the same parity, one completed through
`s₁` and the other through `s₁` and `s₂`. -/
theorem exists_holes_of_different_parity_of_branch_vertex_on_branch [Finite V]
    (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    (hcq : c ∈ q) (R : List V) (r t : V)
    (hR : IsPathFrom G R r t)
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    (hinter : N c ∩ {x : V | x ∈ R} = {r})
    (s₁ s₂ : V) (hs₁ : s₁ ∈ N c \ {r}) (hs₂ : s₂ ∈ N c \ {r})
    (ha : G.Adj p₁ s₁) (hna : ¬ G.Adj p₁ s₂) :
    ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧
      C.length % 2 ≠ D.length % 2 := by
  obtain ⟨S₁, S₂, Q, y₀, y₁, hT⟩ :=
    exists_twoTrackCompletion h hcq R r t hR hRset hinter s₁ s₂ hs₁ hs₂ ha hna
  exact holes_of_two_tracks hT

/-- Suppose `c` is not on `q`. If `p₂` has a unique neighbour `r` in the rung of `q`, then `r` can
be linked onto a triangle with two vertices that are not adjacent to `r`. -/
theorem exists_link_of_last_end_unique_neighbour [Finite V]
    (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q)
    (r : V) (hr : r ∈ edgeImage φ (trackEdges q)) (ha : G.Adj p₂ r)
    (hunique : ∀ x ∈ edgeImage φ (trackEdges q), G.Adj p₂ x → x = r) :
    ∃ a b d : V, VertexCanBeLinkedOntoTriangle G r a b d ∧
      ¬ G.Adj r a ∧ ¬ G.Adj r b := by
  obtain ⟨w, b, S, Rg, E, T, hL, h0, h1⟩ :=
    exists_starTrackLink_singleton h hcq r hr ha hunique
  exact ⟨apex hL 0, apex hL 1, apex hL 2, vertexCanBeLinkedOntoTriangle_apex hL, h0, h1⟩

/-- Suppose `c` is not on `q`. If `p₂` has two distinct nonadjacent neighbours in the rung of `q`,
then `p₂` can be linked onto a triangle with two vertices that are not adjacent to `p₂`. -/
theorem exists_link_of_last_end_nonadjacent_neighbours [Finite V]
    (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q)
    (r s : V) (hr : r ∈ edgeImage φ (trackEdges q))
    (hs : s ∈ edgeImage φ (trackEdges q)) (hrs : r ≠ s)
    (hnadj : ¬ G.Adj r s) (har : G.Adj p₂ r) (has : G.Adj p₂ s) :
    ∃ a b d : V, VertexCanBeLinkedOntoTriangle G p₂ a b d ∧
      ¬ G.Adj p₂ a ∧ ¬ G.Adj p₂ b := by
  obtain ⟨w, b, S, Rg, E, T, hL, hw⟩ :=
    exists_starTrackLink_separated h hcq r s hr hs hrs hnadj har has
  exact ⟨apex hL 0, apex hL 1, apex hL 2, vertexCanBeLinkedOntoTriangle_apex hL,
    last_not_adj_apex h hL hw 0, last_not_adj_apex h hL hw 1⟩

/-- Suppose `c` is not on `q`, the neighbours of `p₂` in the appearance are exactly the adjacent
pair `r, s` of the rung, and `p₁` is adjacent to some but not all of the clique at `c`. Then some
neighbour `a` of `p₁` in that clique can be linked onto the triangle `{p₂, r, s}`. -/
theorem exists_link_of_mixed_clique [Finite V]
    (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q) (hcq : c ∉ q)
    (r s : V) (hr : r ∈ edgeImage φ (trackEdges q))
    (hs : s ∈ edgeImage φ (trackEdges q)) (hrs : G.Adj r s)
    (hneighbors : ∀ x ∈ K, G.Adj p₂ x ↔ x = r ∨ x = s)
    (hA : ∃ a ∈ N c, G.Adj p₁ a) (hB : ∃ b ∈ N c, ¬ G.Adj p₁ b) :
    ∃ a ∈ N c, G.Adj p₁ a ∧ VertexCanBeLinkedOntoTriangle G a p₂ r s := by
  have hpr : G.Adj p₂ r := (hneighbors r (image_subset hr)).mpr (Or.inl rfl)
  have hps : G.Adj p₂ s := (hneighbors s (image_subset hs)).mpr (Or.inr rfl)
  obtain ⟨a, D₁, D₂, T₁, T₂, hM⟩ :=
    exists_mixedSectors h hcq r s hr hs hrs hneighbors hA hB
  exact ⟨a, hM.aStar, hM.aAdj, mixed_link_of_sectors h hcq hrs hpr hps hM⟩

end PaperLib.PerfectGraph
