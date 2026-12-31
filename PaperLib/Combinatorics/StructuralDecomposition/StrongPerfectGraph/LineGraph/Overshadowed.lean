/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.ExplicitSubdivision
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Tactic.TypeStar

/-!
# Overshadowed appearances

An appearance of `J` in `G` is given by a bipartite subdivision `H` of `J` and an isomorphism `φ`
from the line graph of `H` onto an induced subgraph of `G`. It is overshadowed if some branch of `H`
has odd length at least three and some vertex of `G` is adjacent to the images under `φ` of all but
at most one edge at each end of the branch. This file defines overshadowed appearances.

## Main definitions

* `Overshadows`: a vertex of `G` that is adjacent to almost all edges at the ends of a long odd
  branch
* `IsOvershadowedAppearance`: overshadowed appearances
* `HasOvershadowedAppearance`: graphs in which some appearance of `J` is overshadowed

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The list `B` is a branch of `H` of odd length at least three, with ends `b₁` and `b₂`. The
vertex `v` of `G` is adjacent to the images under `φ` of all but at most one edge of `H` at `b₁`,
and of all but at most one edge at `b₂`. -/
structure Overshadows {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (v : V) (B : List W) (b₁ b₂ : W) : Prop where
  /-- The list `B` is a branch of `H`. -/
  isBranch : IsBranch H B
  /-- The ends of `B` are `b₁` and `b₂`. -/
  isTrackFrom : IsTrackFrom H B b₁ b₂
  /-- The branch has odd length. -/
  odd_pathLength : Odd (pathLength B)
  /-- The branch has length at least three. -/
  three_le_pathLength : 3 ≤ pathLength B
  /-- At most one edge at `b₁` is not sent to a neighbour of `v`. -/
  subsingleton_left : (H.incidenceSet b₁ \ edgePreimage φ (G.neighborSet v)).Subsingleton
  /-- At most one edge at `b₂` is not sent to a neighbour of `v`. -/
  subsingleton_right : (H.incidenceSet b₂ \ edgePreimage φ (G.neighborSet v)).Subsingleton

/-- The appearance given by `φ` is overshadowed: some vertex of `G` overshadows some branch of `H`.
-/
@[expose] def IsOvershadowedAppearance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (K : Set V) (φ : H.lineGraph ≃g G.induce K) : Prop :=
  ∃ (B : List W) (b₁ b₂ : W) (v : V), Overshadows G H K φ v B b₁ b₂

/-- Some appearance of `J` in `G` is overshadowed. -/
@[expose] def HasOvershadowedAppearance {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) :
    Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V) (φ : H.lineGraph ≃g G.induce K),
    IsAppearance G J H K ∧ IsOvershadowedAppearance G H K φ


/-! ### Examples -/

section Examples

/-- A bipartite subdivision of `K₄` on the vertices `0, 1, 2, 3`. The edge `01` becomes the track
`0, 4, 5, 1`, the edges `02` and `13` become `0, 6, 2` and `1, 7, 3`, and the other three edges are
not subdivided. -/
private def overshadowedWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈
    [(0, 4), (4, 5), (5, 1), (0, 6), (6, 2), (1, 7), (7, 3), (0, 3), (1, 2), (2, 3)]

private instance : DecidableRel overshadowedWitness.Adj := fun x y => by
  unfold overshadowedWitness; infer_instance

/-- The tracks of the subdivision above. -/
private def overshadowedTracks (u v : Fin 4) : List (Fin 8) :=
  if (u, v) = (0, 1) then [0, 4, 5, 1] else if (u, v) = (1, 0) then [1, 5, 4, 0] else
  if (u, v) = (0, 2) then [0, 6, 2] else if (u, v) = (2, 0) then [2, 6, 0] else
  if (u, v) = (1, 3) then [1, 7, 3] else if (u, v) = (3, 1) then [3, 7, 1] else
  [u.castLE (by decide), v.castLE (by decide)]

private theorem isSubdivisionWith_witness : IsSubdivisionWith (⊤ : SimpleGraph (Fin 4))
    overshadowedWitness (Fin.castLE (by decide)) overshadowedTracks :=
  isSubdivisionWith_of_lists (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The graph `G` consists of the line graph of `overshadowedWitness` and one more vertex that is
adjacent to all other vertices. The branch `0, 4, 5, 1` has length three, so the new vertex
overshadows it. -/
example : ∃ G : SimpleGraph (overshadowedWitness.edgeSet ⊕ Unit),
    HasOvershadowedAppearance G (⊤ : SimpleGraph (Fin 4)) := by
  let G := (overshadowedWitness.lineGraph ⊕g (⊥ : SimpleGraph Unit)) ⊔ completeBipartiteGraph _ _
  let f : overshadowedWitness.lineGraph ↪g G := ⟨⟨Sum.inl, Sum.inl_injective⟩, by simp [G]⟩
  have hsee : ∀ b, (overshadowedWitness.incidenceSet b \
      edgePreimage f.isoInduceRange (G.neighborSet (Sum.inr ()))).Subsingleton :=
    fun b e he => absurd ⟨he.1.1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ he.2
  have hJ : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 := by norm_num
  exact ⟨G, 8, overshadowedWitness, Set.range f, f.isoInduceRange,
    ⟨⟨⟨_, _, isSubdivisionWith_witness⟩,
      ⟨SimpleGraph.Coloring.mk ![0, 1, 0, 1, 1, 0, 1, 0] (by decide)⟩⟩, ⟨f.isoInduceRange⟩⟩,
    _, _, _, Sum.inr (),
    isBranch_of_isSubdivisionWith hJ.three_le_ncard_neighborSet isSubdivisionWith_witness
      (u := 0) (v := 1) (by decide), isSubdivisionWith_witness.track 0 1 (by decide),
    by decide, by decide, hsee _, hsee _⟩

end Examples

end PaperLib.PerfectGraph
