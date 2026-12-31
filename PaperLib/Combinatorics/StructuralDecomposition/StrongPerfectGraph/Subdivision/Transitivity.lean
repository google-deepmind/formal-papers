/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackExpansion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# A subdivision of a subdivision

If `K` is a subdivision of `J` and `H` is a subdivision of `K`, then `H` is a subdivision of `J`.
The track of an edge `uv` of `J` is the track of `uv` in `K`, with each of its edges replaced by the
track of this edge in `H`.

## Main results

* `SubdivWitness.trans`: the statement for subdivisions inside larger graphs
* `IsSubdivisionWith.trans`: the statement for subdivisions

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U X W : Type*} {J : SimpleGraph U} {K : SimpleGraph X} {H : SimpleGraph W} {κ : U → X}
  {S : U → U → List X} {ι : X → W} {T : X → X → List W}

/-- A subdivision of `J` inside `K` and a subdivision of `K` inside `H` give a subdivision of `J`
inside `H`. -/
theorem SubdivWitness.trans (hS : SubdivWitness J K κ S) (hT : SubdivWitness K H ι T) :
    SubdivWitness J H (ι ∘ κ) (fun u v => expandTracks ι T (S u v)) := by
  have hch : ∀ {u v}, J.Adj u v → (S u v).IsChain K.Adj := fun huv =>
    (hS.track _ _ huv).isTrackList.isChain
  have htrack : ∀ u v, J.Adj u v →
      IsTrackFrom H (expandTracks ι T (S u v)) (ι (κ u)) (ι (κ v)) := fun u v huv =>
    hT.isTrackFrom_expandTracks (hS.track u v huv)
  -- an internal vertex of the new track comes from an internal vertex or an edge of `S u v`
  have hint : ∀ {u v w}, J.Adj u v → w ∈ interior (expandTracks ι T (S u v)) →
      (∃ x ∈ interior (S u v), w = ι x) ∨
        ∃ x y, s(x, y) ∈ trackEdges (S u v) ∧ K.Adj x y ∧ w ∈ interior (T x y) := by
    intro u v w huv hw
    have ht := htrack u v huv
    refine (hT.mem_expandTracks (hch huv) (interior_subset hw)).imp_left ?_
    rintro ⟨x, hx, rfl⟩
    obtain ⟨-, hw₁, hw₂⟩ := (mem_interior_iff_of_nodup ht.nodup ht.head?_eq ht.getLast?_eq).mp hw
    rcases (hS.track u v huv).eq_or_eq_or_mem_interior hx with rfl | rfl | hx
    exacts [(hw₁ rfl).elim, (hw₂ rfl).elim, ⟨x, hx, rfl⟩]
  refine ⟨hT.inj.comp hS.inj, htrack, fun u v huv => ?_, fun u v huv => ?_,
    fun u v u' v' huv huv' hne w hw hw' => ?_, fun u v huv w hw => ?_⟩
  · exact (htrack u v huv).one_le_pathLength_iff.mpr (hT.inj.ne (hS.inj.ne huv.ne))
  · rw [hS.rev u v huv, hT.expandTracks_reverse (hch huv)]
  · rcases hint huv hw with ⟨x, hx, rfl⟩ | ⟨x, y, he, hxy, hwT⟩ <;>
      rcases hT.mem_expandTracks (hch huv') hw' with ⟨x', hx', hw'⟩ | ⟨x', y', he', hxy', hwT'⟩
    · exact hS.disj u v u' v' huv huv' hne x hx (hT.inj hw' ▸ hx')
    · exact hT.new x' y' hxy' _ hwT' ⟨x, rfl⟩
    · exact hT.new x y hxy w hwT ⟨x', hw'.symm⟩
    · have hxy' : s(x, y) = s(x', y') := by
        by_contra h
        exact hT.disj x y x' y' hxy hxy' h w hwT (interior_subset hwT')
      exact hne (hS.trackEdges_disjoint u v u' v' huv huv' _ he (hxy' ▸ he'))
  · rintro ⟨z, rfl⟩
    rcases hint huv hw with ⟨x, hx, h⟩ | ⟨x, y, -, hxy, hwT⟩
    exacts [hS.new u v huv x hx ⟨z, hT.inj h⟩, hT.new x y hxy _ hwT ⟨κ z, rfl⟩]

/-- If `K` is a subdivision of `J` and `H` is a subdivision of `K`, then `H` is a subdivision
of `J`. -/
theorem IsSubdivisionWith.trans (hS : IsSubdivisionWith J K κ S) (hT : IsSubdivisionWith K H ι T) :
    IsSubdivisionWith J H (ι ∘ κ) (fun u v => expandTracks ι T (S u v)) := by
  have hch : ∀ {u v}, J.Adj u v → (S u v).IsChain K.Adj := fun huv =>
    (hS.track _ _ huv).isTrackList.isChain
  -- the track of an edge of `K` is part of the track of an edge of `J`
  have hedge : ∀ {x y}, K.Adj x y → ∃ u v, J.Adj u v ∧
      trackEdges (T x y) ⊆ trackEdges (expandTracks ι T (S u v)) := fun hxy =>
    have ⟨u, v, huv, he⟩ := hS.adj_iff.mp hxy
    ⟨u, v, huv, fun _ h =>
      (hT.toSubdivWitness.mem_trackEdges_expandTracks (hch huv)).mpr ⟨_, _, he, hxy, h⟩⟩
  refine (hS.toSubdivWitness.trans hT.toSubdivWitness).isSubdivisionWith (fun w => ?_)
    fun e he => ?_
  · rcases hT.cover w with ⟨x, rfl⟩ | ⟨x, y, hxy, hw⟩
    · rcases hS.cover x with ⟨u, rfl⟩ | ⟨u, v, huv, hx⟩
      exacts [Or.inl ⟨u, rfl⟩, Or.inr ⟨u, v, huv,
        hT.toSubdivWitness.map_mem_expandTracks (hch huv) (interior_subset hx)⟩]
    · obtain ⟨u, v, huv, h⟩ := hedge hxy
      exact Or.inr ⟨u, v, huv, mem_of_trackEdges_subset
        (hT.toSubdivWitness.two_le_track_length hxy) h (interior_subset hw)⟩
  · obtain ⟨x, y, hxy, he⟩ := hT.mem_edgeSet_iff.mp he
    obtain ⟨u, v, huv, h⟩ := hedge hxy
    exact ⟨u, v, huv, h he⟩

end PaperLib.PerfectGraph
