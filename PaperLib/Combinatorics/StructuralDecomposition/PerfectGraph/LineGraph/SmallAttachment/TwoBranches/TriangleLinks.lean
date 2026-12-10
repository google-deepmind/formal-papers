/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoBranches.DistinctBranches
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoBranches.NoTriangleLinks
import Mathlib.Tactic.TypeStar

/-!
# The two triangle links in the two-branch case

This file states the two links onto a triangle used in the two-branch case. The paths come from a
cycle through the first branch that avoids one end of the second branch, together with the outside
path and part of the second branch. Both lemmas turn out to have contradictory hypotheses.

## Main results

* `exists_link_of_first_end_interior_unique_neighbour`: a link onto a triangle from a unique
  interior neighbour
* `exists_link_of_first_end_nonadjacent_neighbours`: a link onto a triangle from two nonadjacent
  neighbours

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
variable {H : SimpleGraph (Fin n)} {K : Set V}
variable {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
variable {F : Set V} {P : List V} {p₁ p₂ : V}

/-- If the attachments of `F \ {p₂}` lie in the branch `q₁` and those of `F \ {p₁}` lie in the
branch `q₂`, and `p₁` has a unique neighbour `r` in the appearance whose edge of `H` has no
branch-vertex end, then `r` can be linked onto a triangle with two vertices that are not adjacent to
`r`. The hypotheses are in fact contradictory. -/
theorem exists_link_of_first_end_interior_unique_neighbour [Finite V]
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    {r : V} (hrK : r ∈ K) (hpr : G.Adj p₁ r)
    (hunique : ∀ y ∈ K, G.Adj p₁ y → y = r)
    (hinternal : ∀ c ∈ branchVertices H, c ∉ (φ.symm ⟨r, hrK⟩).1) :
    ∃ a b c : V, VertexCanBeLinkedOntoTriangle G r a b c ∧
      ¬ G.Adj r a ∧ ¬ G.Adj r b := by
  exfalso
  exact interior_singleton_absurd h hq₁ hq₂ hX₁ hX₂ hrK hpr
    hunique hinternal

/-- If the attachments of `F \ {p₂}` lie in the branch `q₁` and those of `F \ {p₁}` lie in the
branch `q₂`, and `p₁` has two distinct nonadjacent neighbours in the appearance, then `p₁` can be
linked onto a triangle with two vertices that are not adjacent to `p₁`. The hypotheses are in fact
contradictory. -/
theorem exists_link_of_first_end_nonadjacent_neighbours [Finite V]
    (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
    {q₁ q₂ : List (Fin n)} (hq₁ : IsBranch H q₁) (hq₂ : IsBranch H q₂)
    (hX₁ : edgeAttachments φ (F \ {p₂}) ⊆ trackEdges q₁)
    (hX₂ : edgeAttachments φ (F \ {p₁}) ⊆ trackEdges q₂)
    {a b : V} (haK : a ∈ K) (hbK : b ∈ K)
    (hpa : G.Adj p₁ a) (hpb : G.Adj p₁ b) (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ∃ a b c : V, VertexCanBeLinkedOntoTriangle G p₁ a b c ∧
      ¬ G.Adj p₁ a ∧ ¬ G.Adj p₁ b := by
  exfalso
  exact nonadjacent_neighbors_absurd h hq₁ hq₂ hX₁ hX₂ haK hbK
    hpa hpb hab hnadj

end PaperLib.PerfectGraph
