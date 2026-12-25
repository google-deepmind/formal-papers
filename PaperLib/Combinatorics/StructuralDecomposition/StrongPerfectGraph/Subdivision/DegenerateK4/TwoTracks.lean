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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.SixTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# A degenerate subdivision of `K₄` is two tracks and four edges

Let `D` be a degenerate bipartite subdivision of `K₄`. Four of its six tracks are single edges and
form a four-cycle. This file shows that the other two tracks are disjoint and have at least three
vertices each. So `D` consists of two disjoint tracks and the four edges between their ends.

## Main definitions

* `EndsJoined`: two disjoint tracks whose ends are joined by four edges

## Main results

* `exists_endsJoined_of_degenerate_subgraph`: the two tracks in a graph with a degenerate
  subdivision of `K₄` as a subgraph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {P Q : List W} {p₁ p₂ q₁ q₂ : W}

/-- The lists `P` and `Q` are disjoint tracks of `H` with at least three vertices each, `P` from
`p₁` to `p₂` and `Q` from `q₁` to `q₂`, and both ends of `P` are adjacent to both ends of `Q`. -/
structure EndsJoined (H : SimpleGraph W) (P Q : List W) (p₁ p₂ q₁ q₂ : W) : Prop where
  /-- The list `P` is a track from `p₁` to `p₂`. -/
  left : IsTrackFrom H P p₁ p₂
  /-- The list `Q` is a track from `q₁` to `q₂`. -/
  right : IsTrackFrom H Q q₁ q₂
  /-- The track `P` has at least three vertices. -/
  left_len : 3 ≤ P.length
  /-- The track `Q` has at least three vertices. -/
  right_len : 3 ≤ Q.length
  /-- The two tracks have no common vertex. -/
  disjoint : P.Disjoint Q
  /-- The first vertices of the tracks are adjacent. -/
  adj₁₁ : H.Adj p₁ q₁
  /-- The first vertex of `P` is adjacent to the last vertex of `Q`. -/
  adj₁₂ : H.Adj p₁ q₂
  /-- The last vertex of `P` is adjacent to the first vertex of `Q`. -/
  adj₂₁ : H.Adj p₂ q₁
  /-- The last vertices of the tracks are adjacent. -/
  adj₂₂ : H.Adj p₂ q₂

/-- The two tracks may change places. -/
theorem EndsJoined.symm (h : EndsJoined H P Q p₁ p₂ q₁ q₂) : EndsJoined H Q P q₁ q₂ p₁ p₂ :=
  ⟨h.right, h.left, h.right_len, h.left_len, h.disjoint.symm, h.adj₁₁.symm, h.adj₂₁.symm,
    h.adj₁₂.symm, h.adj₂₂.symm⟩

/-- The first track may be read backwards. -/
theorem EndsJoined.reverse_left (h : EndsJoined H P Q p₁ p₂ q₁ q₂) :
    EndsJoined H P.reverse Q p₂ p₁ q₁ q₂ :=
  ⟨h.left.reverse, h.right, by simpa using h.left_len, h.right_len,
    fun _ hx => h.disjoint (List.mem_reverse.mp hx), h.adj₂₁, h.adj₂₂, h.adj₁₁, h.adj₁₂⟩

/-- The second track may be read backwards. -/
theorem EndsJoined.reverse_right (h : EndsJoined H P Q p₁ p₂ q₁ q₂) :
    EndsJoined H P Q.reverse p₁ p₂ q₂ q₁ :=
  h.symm.reverse_left.symm

/-- A degenerate bipartite subdivision `D` of `K₄` has two disjoint tracks with at least three
vertices each whose ends are joined by four edges. -/
private theorem exists_endsJoined_of_degenerate {D : SimpleGraph W} (hbip : D.IsBipartite)
    (hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) D) (hdeg : DegenerateK4Appearance D) :
    ∃ P Q p₁ p₂ q₁ q₂, EndsJoined D P Q p₁ p₂ q₁ q₂ := by
  obtain ⟨ι, T, hS⟩ := hsub
  have hS := hS.toSubdivWitness
  obtain ⟨e, he, hadj⟩ := hS.exists_four_cycle hdeg
  have hne : ∀ {i j}, i ≠ j → e i ≠ e j := he.1.ne
  -- the ends of each of the two tracks have a common neighbour, so they are not adjacent
  have hlen : ∀ i, 3 ≤ (T (e i) (e (i + 2))).length := by
    intro i
    have hii : e i ≠ e (i + 2) := hne (by revert i; decide)
    refine (hS.track _ _ hii).three_le_length_of_notMem (hS.inj.ne hii) fun h => ?_
    refine no_triangle_of_bipartite hbip
      ((hS.track _ _ hii).isTrackList.trackEdges_subset_edgeSet h) ?_ (hadj i)
    simpa [add_assoc] using (hadj (i + 1)).symm
  refine ⟨T (e 0) (e 2), T (e 1) (e 3), _, _, _, _, hS.track _ _ (hne (by decide)),
    hS.track _ _ (hne (by decide)), hlen 0, hlen 1, fun x hx hx' => ?_, hadj 0, (hadj 3).symm,
    (hadj 1).symm, hadj 2⟩
  -- a common vertex is an end of the first track, and this end is not on the second
  have h02 : e 0 ≠ e 2 := hne (by decide)
  have h13 : e 1 ≠ e 3 := hne (by decide)
  have hs : s(e 0, e 2) ≠ s(e 1, e 3) := by
    simp [he.1.eq_iff]
  rcases (hS.track _ _ h02).eq_or_eq_of_notMem_interior hx
    fun h => hS.disj _ _ _ _ h02 h13 hs _ h hx' with rfl | rfl <;>
  rcases hS.eq_or_eq_of_mem h13 hx' with h | h <;>
  exact absurd (he.1 h) (by decide)

/-- If a bipartite graph `H` has a degenerate subdivision of `K₄` as a subgraph, then `H` has two
disjoint tracks with at least three vertices each whose ends are joined by four edges. -/
theorem exists_endsJoined_of_degenerate_subgraph (hbip : H.IsBipartite) (S : H.Subgraph)
    (hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe) (hdeg : DegenerateK4Appearance S.coe) :
    ∃ P Q p₁ p₂ q₁ q₂, EndsJoined H P Q p₁ p₂ q₁ q₂ := by
  obtain ⟨P, Q, p₁, p₂, q₁, q₂, h⟩ :=
    exists_endsJoined_of_degenerate (hbip.of_hom S.hom) hsub hdeg
  have hmap : ∀ {R a b}, IsTrackFrom S.coe R a b → IsTrackFrom H (R.map Subtype.val) a b :=
    fun h => h.map Subtype.val_injective fun _ _ => S.adj_sub
  exact ⟨_, _, _, _, _, _, hmap h.left, hmap h.right, by simpa using h.left_len,
    by simpa using h.right_len, (List.disjoint_map Subtype.val_injective h.disjoint),
    S.adj_sub h.adj₁₁, S.adj_sub h.adj₁₂, S.adj_sub h.adj₂₁, S.adj_sub h.adj₂₂⟩

/-! ### Example -/

/-- In the complete graph on six vertices, `0, 1, 2` and `3, 4, 5` are disjoint tracks whose ends
are joined by four edges. -/
example : EndsJoined (⊤ : SimpleGraph (Fin 6)) [0, 1, 2] [3, 4, 5] 0 2 3 5 where
  left := isTrackFrom_triple (by simp) (by simp) (by simp)
  right := isTrackFrom_triple (by simp) (by simp) (by simp)
  left_len := le_rfl
  right_len := le_rfl
  disjoint := by simp
  adj₁₁ := by simp
  adj₁₂ := by simp
  adj₂₁ := by simp
  adj₂₂ := by simp

end PaperLib.PerfectGraph
