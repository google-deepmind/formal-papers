/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Rungs and branches for a given isomorphism

Let a choice of rungs `R` in a `J`-strip system form `L(H)`, where `J` is 3-connected, and fix an
isomorphism `φ` from `L(H)` to the subgraph induced on the vertices of the rungs. This file matches
the structure of `H` with `J` through this `φ`. The branch-vertices of `H` are the images of an
injective map `ι` from the vertices of `J`, by the file on rung ends. For every edge `uv` of `J`
there is a branch of `H` from `ι u` to `ι v` whose edges are sent onto the vertices of `R u v`, by
the file on the branch of a rung. This file adds that every branch of `H` has the same edges as one
of these. The isomorphism is fixed in advance because later steps apply other
results to the same `φ`.

## Main results

* `exists_branch_dictionary_of_iso`: rungs and branches

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ## A branch has at least two vertices -/

section Small

variable {W : Type*}

/-- If every vertex of `H` has a neighbour, then every branch of `H` has at least two vertices. -/
theorem two_le_length_of_isBranch_of_forall_exists_adj {H : SimpleGraph W} (hnbr : ∀ w : W, ∃ x :
    W, H.Adj w x)
    {q : List W} (hq : IsBranch H q) : 2 ≤ q.length := by
  obtain ⟨hqt, hqint, hqmax⟩ := hq
  have hne : q ≠ [] := hqt.1
  have h1 : 1 ≤ q.length := List.length_pos_of_ne_nil hne
  by_contra hcon
  have hlen1 : q.length = 1 := by omega
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hlen1
  obtain ⟨x, hadj⟩ := hnbr w
  have hq' : IsTrackList H [w, x] := by
    refine ⟨by simp, ?_, ?_⟩
    · simp [hadj.ne]
    · intro i hi
      have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst this
      exact hadj
  have hint' : ∀ v ∈ interior ([w, x] : List W), v ∉ branchVertices H := by
    intro v hv
    simp [interior] at hv
  have hsub : trackEdges ([w] : List W) ⊆ trackEdges ([w, x] : List W) := by
    rintro e ⟨i, hi, rfl⟩
    simp at hi
  have hverts : ∀ v ∈ ([w] : List W), v ∈ ([w, x] : List W) := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    simp [hv]
  have hmax := hqmax [w, x] hq' hint' hsub hverts
  have hmem : s(w, x) ∈ trackEdges ([w, x] : List W) := by
    refine ⟨0, by simp, ?_⟩
    simp
  rw [hmax] at hmem
  obtain ⟨i, hi, -⟩ := hmem
  simp at hi

/-- A branch of a subdivision of a 3-connected graph has two different ends. -/
theorem branch_ends_ne {U : Type*} [Finite U]
    {J : SimpleGraph U} (hJ : IsKConnected J 3) {H : SimpleGraph W} (hsub : IsSubdivision J H)
    {b1 b2 : W} {q : List W} (hq : IsBranch H q) (hqfrom : IsTrackFrom H q b1 b2) :
    b1 ≠ b2 := by
  classical
  obtain ⟨ι0, T, -, htrack, hlen, -, -, -, hcover, -⟩ := hsub
  have hdeg : ∀ a : U, 3 ≤ (J.neighborSet a).ncard := three_le_degree_of_three_connected J hJ
  have hnbr : ∀ w : W, ∃ z : W, H.Adj w z := by
    intro w
    rcases hcover w with ⟨a, rfl⟩ | ⟨a, b, hab, hw⟩
    · obtain ⟨z, hz⟩ : (J.neighborSet a).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have := hdeg a
        omega
      have hlen2 : 2 ≤ (T a z).length := by
        have := hlen a z hz; simp only [pathLength] at this; omega
      refine ⟨(T a z)[1]'(by omega), ?_⟩
      have hadj := (htrack a z hz).adj 0 (by omega)
      rwa [track_head (htrack a z hz) (by omega)] at hadj
    · rw [mem_interior_iff_exists_getElem_succ] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      exact ⟨(T a b)[j + 2]'(by omega), (htrack a b hab).adj (j + 1) (by omega)⟩
  have hq2 := two_le_length_of_isBranch_of_forall_exists_adj hnbr hq
  intro heq
  have hhead : q[0]'(by omega) = b1 := track_head hqfrom (by omega)
  have hlast : q[q.length - 1]'(by omega) = b2 := by
    have h := hqfrom.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
    exact Option.some_injective _ h
  have hi := hqfrom.nodup.getElem_inj_iff.mp (by rw [hhead, hlast, heq] :
    q[0]'(by omega) = q[q.length - 1]'(by omega))
  omega

end Small

/-! ## The branch half of the rung dictionary -/

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, let a choice of rungs `R` form `L(H)`,
and let `φ` be an isomorphism from `L(H)` to the subgraph induced on the vertices of the rungs. Then
there are an injective map `ι` from the vertices of `J` onto the branch-vertices of `H`, and for
every edge `uv` of `J` a branch `B u v` of `H` from `ι u` to `ι v`, such that `φ` sends the edges of
`B u v` onto the vertices of `R u v`. Also, every branch of `H` has the same edges as some `B u v`.
-/
theorem exists_branch_dictionary_of_iso {V : Type*} {U W : Type*}
    [Finite U] [Finite W] (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V) (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b})) :
    ∃ (ι : U → W) (B : U → U → List W),
      Function.Injective ι ∧ Set.range ι = branchVertices H ∧
      (∀ u v : U, J.Adj u v → IsBranch H (B u v) ∧ IsTrackFrom H (B u v) (ι u) (ι v)) ∧
      (∀ u v : U, J.Adj u v →
        {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
          e ∈ trackEdges (B u v) ∧ x = (↑(φ ⟨e, he⟩) : V)} = {x : V | x ∈ R u v}) ∧
      (∀ q : List W, IsBranch H q → ∃ u v : U, J.Adj u v ∧ trackEdges q = trackEdges (B u v)) := by
  classical
  obtain ⟨ι₀, T, hι₀, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ :=
      hForms.2.isBipartiteSubdivision.1
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
    fun u => three_le_degree_of_three_connected J hJ u
  obtain ⟨ι, E, hιinj, hrange, hEedge, hincid, hEinj, hEφ⟩ :=
    exists_rung_end_dictionary_of_iso G J hJ S N hSN H R hForms φ
  -- the branch family
  have hex : ∀ u v : U, J.Adj u v → ∃ Bq : List W, IsBranch H Bq ∧
      IsTrackFrom H Bq (ι u) (ι v) ∧ E u v ∈ trackEdges Bq ∧
      {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ trackEdges Bq ∧ x = (↑(φ ⟨e, he⟩) : V)} = {x : V | x ∈ R u v} := by
    intro u v huv
    obtain ⟨Bq, hBq, hBqfrom, hBqedge, hBqrung, -⟩ := exists_branch_of_rung_dictionary G J hJ S N
      hSN H R hForms φ ι E hιinj hrange hEedge hincid hEinj hEφ u v huv
    exact ⟨Bq, hBq, hBqfrom, hBqedge, hBqrung⟩
  choose! B hBbranch hBfrom hBedge hBrung using hex
  -- every vertex of `H` has a neighbour
  have hnbr : ∀ w : W, ∃ x : W, H.Adj w x := by
    intro w
    rcases hcover w with ⟨a, rfl⟩ | ⟨a, b, hab, hw⟩
    · have hb : ι₀ a ∈ branchVertices H :=
        range_subset_branchVertices hι₀ htrack hlen hdisjint hnew hdeg
          ⟨a, rfl⟩
      have h3 : 3 ≤ (H.neighborSet (ι₀ a)).ncard := mem_branchVertices_iff.mp hb
      obtain ⟨x, hx⟩ : (H.neighborSet (ι₀ a)).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]; omega
      exact ⟨x, hx⟩
    · rw [mem_interior_iff_exists_getElem_succ] at hw
      obtain ⟨j, hj, hjw⟩ := hw
      refine ⟨(T a b)[j + 2]'(by omega), ?_⟩
      rw [← hjw]
      exact (htrack a b hab).1.2.2 (j + 1) (by omega)
  -- surjectivity
  have hsurj : ∀ q : List W, IsBranch H q →
      ∃ u v : U, J.Adj u v ∧ trackEdges q = trackEdges (B u v) := by
    intro q hq
    have hq2 : 2 ≤ q.length := two_le_length_of_isBranch_of_forall_exists_adj hnbr hq
    obtain ⟨a, b, hab, hqT⟩ :=
      exists_trackEdges_eq_of_isBranch hι₀ htrack hlen hrev hdisjint
        hnew hcover hedges hdeg hq hq2
    -- the first edge of `T a b`
    have hTlen : 2 ≤ (T a b).length := by
      have := hlen a b hab
      simp only [pathLength] at this
      omega
    have hT0 : (T a b)[0]'(by omega) = ι₀ a :=
      track_head (htrack a b hab) (by omega)
    set f : Sym2 W := s((T a b)[0]'(by omega), (T a b)[1]'(by omega)) with hf
    have hfT : f ∈ trackEdges (T a b) := ⟨0, by omega, rfl⟩
    have hfE : f ∈ H.edgeSet := by
      have := (htrack a b hab).1.2.2 0 (by omega)
      exact this
    have hfmem : ι₀ a ∈ f := by
      rw [hf, ← hT0]
      exact Sym2.mem_mk_left _ _
    -- `ι₀ a` is a branch-vertex, hence `ι u` for some `u`
    have hbr : ι₀ a ∈ branchVertices H :=
      range_subset_branchVertices hι₀ htrack hlen hdisjint hnew hdeg
        ⟨a, rfl⟩
    obtain ⟨u, hu⟩ : ι₀ a ∈ Set.range ι := by rw [hrange]; exact hbr
    have hfincid : f ∈ H.incidenceSet (ι u) := ⟨hfE, by rw [hu]; exact hfmem⟩
    rw [hincid u] at hfincid
    obtain ⟨w, huw, hfw⟩ := hfincid
    -- the branch `B u w` also carries the edge `f`
    have hBw2 : 2 ≤ (B u w).length := two_le_length_of_isBranch_of_forall_exists_adj hnbr (hBbranch
        u w huw)
    obtain ⟨c, d, hcd, hBT⟩ :=
      exists_trackEdges_eq_of_isBranch hι₀ htrack hlen hrev hdisjint
        hnew hcover hedges hdeg (hBbranch u w huw) hBw2
    have hfBT : f ∈ trackEdges (T c d) := by
      rw [← hBT, hfw]
      exact hBedge u w huw
    have hsym : s(c, d) = s(a, b) :=
      trackEdges_disjoint hι₀ htrack hlen hdisjint c d a b hcd hab f
        hfBT hfT
    have hTT : trackEdges (T c d) = trackEdges (T a b) := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [hrev c d hcd, trackEdges_reverse]
    exact ⟨u, w, huw, by rw [hqT, ← hTT, hBT]⟩
  refine ⟨ι, B, hιinj, hrange, ?_, ?_, hsurj⟩
  · intro u v huv
    exact ⟨hBbranch u v huv, hBfrom u v huv⟩
  · intro u v huv
    exact hBrung u v huv

end PaperLib.PerfectGraph
