/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ExtendedRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EdgeClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks

/-!
# The two parities of the antipath of statement 6.1

The antipath `Q` of statement 6.1 closes to an antihole with short antipaths of `L(H)`, and
antiholes of a Berge graph are even. This file lists the short antipaths that are needed for odd `Q`
and for even `Q`. For even `Q` it also uses that an odd path of a Berge graph with ends complete to
an anticonnected set, and with no internal vertex complete to it, has an internal vertex adjacent to
each complete vertex.

## Main results

* `MajorAntipath.oddClasses`: the classes of edges for odd `Q`
* `MajorAntipath.evenClasses`: the classes of edges for even `Q`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U V W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
  {φ : H.lineGraph ≃g G.induce K} {ι : U → W} {T : U → U → List W} {Q : List V} {y₁ y₂ y : V}
  {Z : Set V} {e f : Sym2 W}

namespace MajorAntipath

/-- In the setting of `MajorAntipath`, if `Q` is odd, then the three classes of edges satisfy
`OddClasses`. A four-cycle with edges `h₁, h₂, h₃, h₄` that is not allowed gives the antipath
`h₂-h₄-f-h₃-h₁`, where `f` is a third edge at the common end of `h₁` and `h₂`. An edge `f` that
meets neither `h₁` nor `h₂` gives the antipath `h₂-f-h₁`. -/
theorem oddClasses [Finite U] (h : MajorAntipath J φ ι T Q y₁ y₂) (hQ : Odd (pathLength Q)) :
    OddClasses J H ι T (completeEdges φ {y | y ∈ Q}) (extraEdges φ {y | y ∈ Q} y₁)
      (extraEdges φ {y | y ∈ Q} y₂) where
  toEdgeClasses := h.edgeClasses
  no_four_cycle u x y z h₁ h₂ hxy hyz := by
    have := h.subdivision.finite
    have he := h.edgeClasses.subset
    have hux : H.Adj (ι u) x := he (Or.inl (Or.inr h₁))
    have huz : H.Adj (ι u) z := he (Or.inr h₂)
    have hxy' : H.Adj x y := he (Or.inl (Or.inl hxy))
    have hyz' : H.Adj y z := he (Or.inl (Or.inl hyz))
    -- take a third edge at `ι u`, to a vertex `t`. It is a complete edge
    obtain ⟨t, hut, htxz⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      ((ncard_pair_le_two x z).trans_lt
        (mem_branchVertices_iff.mp (h.edgeClasses.mem_branchVertices u)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htxz
    have hut' : H.Adj (ι u) t := hut
    obtain ⟨col⟩ := exists_boolColoring_of_isBipartite h.isBipartite
    have h₁₂ : s(ι u, x) ≠ s(ι u, z) := fun he =>
      Set.disjoint_left.mp h.edgeClasses.disjoint h₁ (he ▸ h₂)
    have huy : s(ι u, x) ≠ s(x, y) := fun he =>
      Set.disjoint_left.mp h.edgeClasses.disjoint₁ (he ▸ hxy) h₁
    have ht : s(ι u, t) ∈ completeEdges φ {y | y ∈ Q} := h.edgeClasses.mem_of_ne
      (h.edgeClasses.mem_branchVertices u) (e := s(ι u, x)) (f := s(ι u, z)) ⟨hux, by simp⟩
      ⟨huz, by simp⟩ h₁₂ h₁.2 h₂.2 ⟨hut, by simp⟩ (htxz.1 ∘ Sym2.congr_right.mp)
      (htxz.2 ∘ Sym2.congr_right.mp)
    -- the vertices `t` and `y` have different colours
    have hty : t ≠ y := by
      rintro rfl
      have key : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
      exact col.valid hut' (key _ _ _ (col.valid hux) (col.valid hxy'))
    -- this antipath of length four must have the parity of `Q`, which is odd
    have := h.even_add (e₁ := ⟨_, he (Or.inl (Or.inr h₁))⟩) (e₂ := ⟨_, he (Or.inr h₂)⟩)
      (R := [_, ⟨_, he (Or.inl (Or.inl hxy))⟩, ⟨_, he (Or.inl (Or.inl ht))⟩,
        ⟨_, he (Or.inl (Or.inl hyz))⟩, _])
      ⟨isPathList_five ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_, rfl, rfl⟩ h₁ h₂ (by simp [interior, hxy, hyz, ht])
    · exact Nat.not_even_iff_odd.mpr (hQ.add_even ⟨2, rfl⟩) this
    all_goals
      have := hut'.ne
      have := hux.ne
      have := huz.ne
      have := hxy'.ne
      have := hyz'.ne
      simp only [compl_lineGraph_adj_iff, disjointEdges_mk]; grind
  meets e₁ h₁ e₂ h₂ h₁₂ e he := by
    by_contra! hne
    have hE := h.edgeClasses.subset
    have h₁' := hE (Or.inl (Or.inr h₁))
    have h₂' := hE (Or.inr h₂)
    have he' := hE (Or.inl (Or.inl he))
    have hd₁ : DisjointEdges e₂ e := by simpa [MeetEdges, DisjointEdges, imp_not_comm] using hne.2
    have hd₂ : DisjointEdges e e₁ := by simpa [MeetEdges] using hne.1
    have h₂₁ : ¬ DisjointEdges e₂ e₁ := by simpa [MeetEdges, DisjointEdges, and_comm] using h₁₂
    have hne₂₁ : (⟨e₂, h₂'⟩ : H.edgeSet) ≠ ⟨e₁, h₁'⟩ := by
      rintro ⟨⟩
      exact Set.disjoint_left.mp h.edgeClasses.disjoint h₁ h₂
    -- the antipath `e₂-e-e₁` of length two must have the parity of `Q`, which is odd
    have := h.even_add (e₁ := ⟨e₁, h₁'⟩) (e₂ := ⟨e₂, h₂'⟩) (R := [⟨e₂, h₂'⟩, ⟨e, he'⟩, ⟨e₁, h₁'⟩])
      ⟨isPathList_of_two_edges hne₂₁ (compl_lineGraph_adj_iff.mpr hd₁)
        (compl_lineGraph_adj_iff.mpr hd₂) (mt compl_lineGraph_adj_iff.mp h₂₁), rfl, rfl⟩ h₁ h₂
      (by simpa [interior] using he)
    exact Nat.not_even_iff_odd.mpr (hQ.add_even (by simp [pathLength])) this

/-- In the setting of `MajorAntipath`, if `Q` is even, then the three classes of edges satisfy
`EvenClasses`. Two disjoint edges in `X₁` and `X₂` are an antipath with two vertices, and a track
with four edges that is not allowed gives an antipath with four vertices. An even track with the two
edges at its ends is an odd path of `L(H)`. -/
theorem evenClasses [Finite V] (h : MajorAntipath J φ ι T Q y₁ y₂) (hQ : Even (pathLength Q)) :
    EvenClasses J H ι T (completeEdges φ {y | y ∈ Q}) (extraEdges φ {y | y ∈ Q} y₁)
      (extraEdges φ {y | y ∈ Q} y₂) where
  toEdgeClasses := h.edgeClasses
  meets e₁ h₁ e₂ h₂ hd := by
    have hE := h.edgeClasses.subset
    have := h.even_add (e₁ := ⟨e₁, hE (Or.inl (Or.inr h₁))⟩) (e₂ := ⟨e₂, hE (Or.inr h₂)⟩)
      (isPathFrom_pair (compl_lineGraph_adj_iff.mpr fun w hw => hd w hw.symm)) h₁ h₂
      (by simp [interior])
    exact Nat.not_even_iff_odd.mpr (hQ.add_odd (by simp [pathLength])) this
  no_alternating a x z y c hnd hax hxz hzy hyc := by
    have hE := h.edgeClasses.subset
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have := h.even_add (e₁ := ⟨_, hE (Or.inl (Or.inr hxz))⟩) (e₂ := ⟨_, hE (Or.inr hzy)⟩)
      (R := [_, ⟨_, hE (Or.inl (Or.inl hax))⟩, ⟨_, hE (Or.inl (Or.inl hyc))⟩, _])
      ⟨isPathList_four_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩ hxz hzy
      (by simp [interior, hax, hyc])
    · exact Nat.not_even_iff_odd.mpr (hQ.add_odd ⟨1, rfl⟩) this
    all_goals simp only [compl_lineGraph_adj_iff, disjointEdges_mk]; grind
  hits S hS M x y a c hM f hf := by
    obtain ⟨Z, rfl, hZ⟩ : ∃ Z, S = completeEdges φ Z ∧ AnticonnectedSet G Z := by
      rw [completeEdges_union_extraEdges, completeEdges_union_extraEdges] at hS
      rcases hS with rfl | rfl | rfl
      exacts [⟨_, rfl, h.antipath.isAntipathList.anticonnectedSet_setOf_mem⟩,
        ⟨_, rfl, h.antipath.connectedSet_sdiff_first⟩, ⟨_, rfl, h.antipath.connectedSet_sdiff_last⟩]
    obtain ⟨ha, haZ⟩ := hM.first
    obtain ⟨hc, hcZ⟩ := hM.last
    obtain ⟨hf', hfZ⟩ := hf
    obtain ⟨P, hP, hlen, hint⟩ := exists_isPathFrom_of_track φ hM.track ha hc hM.first_notMem
      hM.last_notMem hM.ends_ne
    have h1 := hM.track.one_le_pathLength_iff.mpr hM.ne
    obtain ⟨w, hw, hfw⟩ := exists_interior_adj_of_odd_path h.isBerge hP (hlen ▸ hM.even.add_one)
      (by omega) hZ (fun w hw hwZ => by
        obtain ⟨e, he, heM, rfl⟩ := (hint w).mp hw
        exact Set.disjoint_left.mp hM.disjoint ⟨he, hwZ⟩ heM) haZ hcZ hfZ
    obtain ⟨e, he, heM, rfl⟩ := (hint w).mp hw
    obtain ⟨-, z, hzf, hze⟩ := (adj_iff_edges_meet φ).mp hfw
    exact ⟨z, ends_mem_of_mem_trackEdges heM hze, hzf⟩

end MajorAntipath

end PaperLib.PerfectGraph
