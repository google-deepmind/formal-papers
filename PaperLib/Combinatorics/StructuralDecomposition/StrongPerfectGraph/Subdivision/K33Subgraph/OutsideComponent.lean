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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.SixTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackThroughComponent
import Mathlib.Tactic.TypeStar

/-!
# A vertex outside a `K₃,₃` subgraph

Let `H` be a cyclically 3-connected graph with a `K₃,₃` subgraph that misses some vertex. The
component outside the subgraph has at least two attachments in it, and some track joins two of them
through the component. This track and the edges of `K₃,₃` contain six tracks that form a subdivision
of `K₄`. This file shows that it is nondegenerate. There are two cases, since the track may join two
vertices on the same side of `K₃,₃` or on different sides.

## Main results

* `CyclicallyThreeConnected.exists_nondegenerate_k4_of_k33`: the nondegenerate subdivision of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {a b : Fin 3 → W} {P : List W}

/-- A track between two vertices `a i, a j` on the same side of `K₃,₃`, with at least three vertices
and no internal vertex on `K₃,₃`, gives a nondegenerate subdivision of `K₄`. Its branch-vertices are
`a 0, a 1, a 2, b 1`. -/
private theorem exists_nondegenerate_k4_same_side (ha : Function.Injective a)
    (hb : Function.Injective b) (hadj : ∀ i j, H.Adj (a i) (b j)) {i j : Fin 3}
    (hP : IsTrackFrom H P (a i) (a j)) (hlen : 3 ≤ P.length) (hPa : ∀ k, a k ∉ interior P)
    (hPb : ∀ k, b k ∉ interior P) :
    ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe := by
  have hij : i ≠ j := ne_of_apply_ne a (hP.two_le_length_iff.mp (Nat.le_of_succ_le hlen))
  obtain ⟨k, hik, hjk⟩ := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
  have hne : ∀ i j, a i ≠ b j := fun i j => (hadj i j).ne
  have hnd := interior_nodup hP.nodup
  have hPb' : ∀ l, ∀ v ∈ interior P, v ≠ b l := fun l _ hv h => hPb l (h ▸ hv)
  refine exists_nondegenerate_k4_of_six_tracks hP
    (isTrackFrom_triple (hadj i 2) (hadj k 2).symm (ha.ne hik)) (isTrackFrom_pair (hadj i 1))
    (isTrackFrom_triple (hadj j 0) (hadj k 0).symm (ha.ne hjk)) (isTrackFrom_pair (hadj j 1))
    (isTrackFrom_pair (hadj k 1)) ?_ hlen le_rfl
  simp +contextual [interior_pair, interior_triple, List.nodup_append, ha.eq_iff, hb.eq_iff, *]

/-- A track between vertices `a i` and `b j` on different sides of `K₃,₃`, with at least three
vertices and no internal vertex on `K₃,₃`, gives a nondegenerate subdivision of `K₄`. Its other
branch-vertices are one more vertex from each side. -/
private theorem exists_nondegenerate_k4_opposite_sides (ha : Function.Injective a)
    (hb : Function.Injective b) (hadj : ∀ i j, H.Adj (a i) (b j)) {i j : Fin 3}
    (hP : IsTrackFrom H P (a i) (b j)) (hlen : 3 ≤ P.length)
    (hPa : ∀ k, a k ∉ interior P) (hPb : ∀ k, b k ∉ interior P) :
    ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe := by
  obtain ⟨i₁, i₂, hi₁, hi₂, hi⟩ := fin3_exists_others i
  obtain ⟨j₁, j₂, hj₁, hj₂, hj⟩ := fin3_exists_others j
  have hne : ∀ i j, a i ≠ b j := fun i j => (hadj i j).ne
  have hnd := interior_nodup hP.nodup
  have hPa' : ∀ k, ∀ v ∈ interior P, v ≠ a k := fun k _ hv h => hPa k (h ▸ hv)
  have hPb' : ∀ k, ∀ v ∈ interior P, v ≠ b k := fun k _ hv h => hPb k (h ▸ hv)
  refine exists_nondegenerate_k4_of_six_tracks hP
    (isTrackFrom_triple (hadj i j₁) (hadj i₂ j₁).symm (ha.ne hi₂)) (isTrackFrom_pair (hadj i j₂))
    (isTrackFrom_pair (hadj i₂ j).symm)
    (isTrackFrom_triple (hadj i₁ j).symm (hadj i₁ j₂) (hb.ne hj₂)) (isTrackFrom_pair (hadj i₂ j₂))
    ?_ hlen le_rfl
  simp +contextual [interior_pair, interior_triple, List.nodup_append, ha.eq_iff, hb.eq_iff,
    (hne _ _).symm, hi.symm, hj.symm, *]

/-- Let `H` be cyclically 3-connected, and let `a 0, a 1, a 2` and `b 0, b 1, b 2` be the sides of a
`K₃,₃` subgraph of `H` with some vertex of `H` outside it. Then `H` has a subgraph that is a
nondegenerate subdivision of `K₄`. -/
theorem CyclicallyThreeConnected.exists_nondegenerate_k4_of_k33 [Finite W]
    (hc3 : CyclicallyThreeConnected H) (ha : Function.Injective a) (hb : Function.Injective b)
    (hadj : ∀ i j, H.Adj (a i) (b j)) {v : W} (hv : v ∉ Set.range a ∪ Set.range b) :
    ∃ S : H.Subgraph, IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) S.coe := by
  obtain ⟨u₁, u₂, P, hu₁, hu₂, -, hP, hlen, hint⟩ := hc3.exists_two_attachments_track _
    ((Set.one_lt_ncard (Set.toFinite _)).mpr
      ⟨a 0, Or.inl ⟨0, rfl⟩, a 1, Or.inl ⟨1, rfl⟩, ha.ne (by decide)⟩) hv
  have hPa : ∀ k, a k ∉ interior P := fun k hk => hint _ hk (Or.inl ⟨k, rfl⟩)
  have hPb : ∀ k, b k ∉ interior P := fun k hk => hint _ hk (Or.inr ⟨k, rfl⟩)
  have h3 : 3 ≤ P.length := by
    rw [pathLength] at hlen
    omega
  rcases hu₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hu₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact exists_nondegenerate_k4_same_side ha hb hadj hP h3 hPa hPb
  · exact exists_nondegenerate_k4_opposite_sides ha hb hadj hP h3 hPa hPb
  · exact exists_nondegenerate_k4_opposite_sides hb ha (fun i j => (hadj j i).symm) hP h3 hPb hPa
  · exact exists_nondegenerate_k4_same_side hb ha (fun i j => (hadj j i).symm) hP h3 hPb hPa

end PaperLib.PerfectGraph
