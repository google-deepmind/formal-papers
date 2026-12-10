/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominantVertices
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.ThreeTracksFromEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackExpansion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# A prism through a branch

This file shows that the rung of an odd branch of length at least three lies in many prisms of the
appearance. Any two vertices of the end clique at `c₁` other than the rung end start the other two
paths of such a prism.

## Main results

* `exists_prism_through_branch`: the rung of an odd branch lies in a prism with even paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The last step of `exists_prism_through_branch`. The tracks `P₁`, `P₂` and `B` from `c₁` to `c₂`
have odd length, at least three, and meet only at their ends. So their rungs form the required
prism. -/
private theorem prism_of_three_odd_tracks {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G} {B : List W}
    {hBtwo : 2 ≤ B.length} {c₁ c₂ : W} (hfrom : IsTrackFrom H B c₁ c₂) (hodd : Odd (trackLength B))
    (hlen : 3 ≤ trackLength B) (hcne : c₁ ≠ c₂) (hcnadj : ¬H.Adj c₁ c₂) {col : H.Coloring Bool}
    (hcolne : col c₁ ≠ col c₂) (r₁ : V) (hdef_r₁ : r₁ = firstRungVertex φ B hfrom.isTrackList hBtwo)
    (r₂ : V) (hdef_r₂ : r₂ = lastRungVertex φ B hfrom.isTrackList hBtwo)
    (hr₁ : r₁ ∈ NSet G H K φ c₁) (hr₂ : r₂ ∈ NSet G H K φ c₂) {a₁ a₂ : V} (ha₁r : a₁ ≠ r₁)
    (ha₂r : a₂ ≠ r₁) {P₁ : List W} {hP₁two : 2 ≤ P₁.length} {P₂ : List W} {hP₂two : 2 ≤ P₂.length}
    (hP₁ : IsTrackFrom H P₁ c₁ c₂) (hP₂ : IsTrackFrom H P₂ c₁ c₂)
    (ha₁first : firstRungVertex φ P₁ (IsTrackFrom.isTrackList hP₁) hP₁two = a₁)
    (ha₂first : firstRungVertex φ P₂ (IsTrackFrom.isTrackList hP₂) hP₂two = a₂)
    (hdB₁ : ∀ z ∈ B, z ∈ P₁ → z = c₁ ∨ z = c₂) (hdB₂ : ∀ z ∈ B, z ∈ P₂ → z = c₁ ∨ z = c₂)
    (hdP₁P₂ : ∀ z ∈ P₁, z ∈ P₂ → z = c₁ ∨ z = c₂) :
    ∃ (b₁ : V) (b₂ : V) (P₁ : List V) (P₂ : List V) (R : List V), b₁ ∈ NSet G H K φ c₂ ∧
      b₂ ∈ NSet G H K φ c₂ ∧ FormPrism G ![a₁, a₂, r₁] ![b₁, b₂, r₂] P₁ P₂ R ∧
      Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength R) ∧ 2 ≤ pathLength P₁ ∧
      2 ≤ pathLength P₂ ∧ 2 ≤ pathLength R ∧ (∀ v ∈ P₁, v ∈ K) ∧ (∀ v ∈ P₂, v ∈ K) ∧ ∀ v ∈ R,
      v ∈ K := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite V
  subst hdef_r₁
  set r₁ : V := firstRungVertex φ B hfrom.isTrackList hBtwo with hdef_r₁
  subst hdef_r₂
  set r₂ : V := lastRungVertex φ B hfrom.isTrackList hBtwo with hdef_r₂
  have hP₁odd : Odd (trackLength P₁) := Nat.not_even_iff_odd.mp (by
    intro heven
    exact hcolne ((even_trackLength_iff
        col hP₁).1 heven))
  have hP₂odd : Odd (trackLength P₂) := Nat.not_even_iff_odd.mp (by
    intro heven
    exact hcolne ((even_trackLength_iff
        col hP₂).1 heven))
  have hP₁three := three_le_trackLength_of_odd_of_nonadj hP₁ hP₁odd hcnadj
  have hP₂three := three_le_trackLength_of_odd_of_nonadj hP₂ hP₂odd hcnadj
  let b₁ : V := lastRungVertex φ P₁ hP₁.isTrackList hP₁two
  let b₂ : V := lastRungVertex φ P₂ hP₂.isTrackList hP₂two
  have hb₁ : b₁ ∈ NSet G H K φ c₂ := by
    refine ⟨lastTrackEdge P₁ hP₁two, lastTrackEdge_mem hP₁.isTrackList hP₁two, ?_, rfl⟩
    exact ⟨lastTrackEdge_mem hP₁.isTrackList hP₁two, lastTrackEdge_contains hP₁ hP₁two⟩
  have hb₂ : b₂ ∈ NSet G H K φ c₂ := by
    refine ⟨lastTrackEdge P₂ hP₂two, lastTrackEdge_mem hP₂.isTrackList hP₂two, ?_, rfl⟩
    exact ⟨lastTrackEdge_mem hP₂.isTrackList hP₂two, lastTrackEdge_contains hP₂ hP₂two⟩
  have hform := formPrism_of_three_tracks φ hP₁ hP₂ hfrom hP₁two hP₂two hBtwo
    hcne hcnadj hdP₁P₂ (fun z hz₁ hzB => hdB₁ z hzB hz₁)
      (fun z hz₂ hzB => hdB₂ z hzB hz₂)
  rw [ha₁first, ha₂first] at hform
  have hP₁even : Even (pathLength (trackRung φ P₁ hP₁.isTrackList)) := by
    obtain ⟨k, hk⟩ := hP₁odd
    refine ⟨k, ?_⟩
    rw [trackRung_pathLength]
    omega
  have hP₂even : Even (pathLength (trackRung φ P₂ hP₂.isTrackList)) := by
    obtain ⟨k, hk⟩ := hP₂odd
    refine ⟨k, ?_⟩
    rw [trackRung_pathLength]
    omega
  have hReven : Even (pathLength (trackRung φ B hfrom.isTrackList)) := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    rw [trackRung_pathLength]
    omega
  refine ⟨b₁, b₂, trackRung φ P₁ hP₁.isTrackList, trackRung φ P₂ hP₂.isTrackList,
    trackRung φ B hfrom.isTrackList, hb₁, hb₂, ?_, hP₁even, hP₂even, hReven, ?_, ?_, ?_,
    trackRung_subset_K φ P₁ hP₁.isTrackList, trackRung_subset_K φ P₂ hP₂.isTrackList,
    trackRung_subset_K φ B hfrom.isTrackList⟩
  · simpa [r₁, r₂, b₁, b₂] using hform
  · rw [trackRung_pathLength]
    omega
  · rw [trackRung_pathLength]
    omega
  · rw [trackRung_pathLength]
    omega

/-- The middle step of `exists_prism_through_branch`. Expand the tracks `Q₁` and `Q₂` of `J` into
tracks `P₁` and `P₂` of `H` from `c₁` to `c₂`. These and `B` meet only at their ends, and `P₁` and
`P₂` start with the edges of `a₁` and `a₂`. Then the last step applies. -/
private theorem prism_of_three_tracks_in_J {V U W : Type*} [Finite V] [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {B : List W} {hBtwo : 2 ≤ B.length} {c₁ c₂ : W}
    (hfrom : IsTrackFrom H B c₁ c₂) (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    {ι : U → W} {T : U → U → List W} (hS : SubdivWitness J H ι T) (hcne : c₁ ≠ c₂)
    (hcnadj : ¬H.Adj c₁ c₂) {u v : U} (huc₁ : ι u = c₁) (hvc₂ : ι v = c₂)
    (hbase : IsTrackFrom J [u, v] u v) (hExpandBase : expandTracks ι T [u, v] = B)
    {col : H.Coloring Bool} (hcolne : col c₁ ≠ col c₂) {r₁ : V}
    (hr₁def : r₁ = firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hBtwo) {r₂ : V}
    (hr₂def : r₂ = lastRungVertex φ B (IsTrackFrom.isTrackList hfrom) hBtwo)
    (hr₁ : r₁ ∈ NSet G H K φ c₁) (hr₂ : r₂ ∈ NSet G H K φ c₂) {a₁ a₂ : V} (ha₁r : a₁ ≠ r₁)
    (ha₂r : a₂ ≠ r₁) {e₁ : Sym2 W} {he₁E : e₁ ∈ H.edgeSet} (he₁inc : e₁ ∈ incidentEdges H c₁)
    (ha₁eq : a₁ = ↑(φ ⟨e₁, he₁E⟩)) {e₂ : Sym2 W} {he₂E : e₂ ∈ H.edgeSet}
    (he₂inc : e₂ ∈ incidentEdges H c₁) (ha₂eq : a₂ = ↑(φ ⟨e₂, he₂E⟩)) {x₁ : U} (hux₁ : J.Adj u x₁)
    (he₁T : e₁ ∈ trackEdges (T u x₁)) {x₂ : U} (hux₂ : J.Adj u x₂) (he₂T : e₂ ∈ trackEdges (T u x₂))
    {Q₁ : List U} (hQ₁two : 2 ≤ Q₁.length) {Q₂ : List U} (hQ₂two : 2 ≤ Q₂.length)
    (hQ₁ : IsTrackFrom J Q₁ u v) (hQ₂ : IsTrackFrom J Q₂ u v)
    (hd₁₂ : ∀ v_1 ∈ Q₁, v_1 ∈ Q₂ → v_1 = u ∨ v_1 = v) {rest₁ rest₂ : List U}
    (hQ₁shape : Q₁ = u :: x₁ :: rest₁) (hQ₂shape : Q₂ = u :: x₂ :: rest₂)
    (havoid₁ : s(u, v) ∉ trackEdges Q₁) (havoid₂ : s(u, v) ∉ trackEdges Q₂) :
    ∃ (b₁ : V) (b₂ : V) (P₁ : List V) (P₂ : List V) (R : List V), b₁ ∈ NSet G H K φ c₂ ∧
      b₂ ∈ NSet G H K φ c₂ ∧ FormPrism G ![a₁, a₂, r₁] ![b₁, b₂, r₂] P₁ P₂ R ∧
      Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength R) ∧ 2 ≤ pathLength P₁ ∧
      2 ≤ pathLength P₂ ∧ 2 ≤ pathLength R ∧ (∀ v ∈ P₁, v ∈ K) ∧ (∀ v ∈ P₂, v ∈ K) ∧ ∀ v ∈ R,
      v ∈ K := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  let P₁ : List W := expandTracks ι T Q₁
  let P₂ : List W := expandTracks ι T Q₂
  have hP₁ : IsTrackFrom H P₁ c₁ c₂ := by
    have ht := expandTracks_isTrackFrom hS hQ₁
    simpa [P₁, huc₁, hvc₂] using ht
  have hP₂ : IsTrackFrom H P₂ c₁ c₂ := by
    have ht := expandTracks_isTrackFrom hS hQ₂
    simpa [P₂, huc₁, hvc₂] using ht
  have hQ₁chain : List.IsChain J.Adj Q₁ := List.isChain_iff_getElem.mpr hQ₁.1.2.2
  have hQ₂chain : List.IsChain J.Adj Q₂ := List.isChain_iff_getElem.mpr hQ₂.1.2.2
  have hP₁two : 2 ≤ P₁.length := by
    dsimp [P₁]
    exact two_le_expandTracks_length hS hQ₁chain hQ₁two
  have hP₂two : 2 ≤ P₂.length := by
    dsimp [P₂]
    exact two_le_expandTracks_length hS hQ₂chain hQ₂two
  have hQ₁tail : List.IsChain J.Adj (x₁ :: rest₁) := by
    rw [hQ₁shape] at hQ₁chain
    exact hQ₁chain.tail
  have hQ₂tail : List.IsChain J.Adj (x₂ :: rest₂) := by
    rw [hQ₂shape] at hQ₂chain
    exact hQ₂chain.tail
  have he₁P₁ : e₁ ∈ trackEdges P₁ := by
    dsimp [P₁]
    rw [hQ₁shape]
    exact trackEdges_expandTracks_prefix hS hux₁ hQ₁tail he₁T
  have he₂P₂ : e₂ ∈ trackEdges P₂ := by
    dsimp [P₂]
    rw [hQ₂shape]
    exact trackEdges_expandTracks_prefix hS hux₂ hQ₂tail he₂T
  have ha₁first : firstRungVertex φ P₁ hP₁.isTrackList hP₁two = a₁ := by
    have heq := edge_eq_firstTrackEdge hP₁ hP₁two he₁P₁ he₁inc.2
    rw [ha₁eq]
    dsimp [firstRungVertex]
    apply congrArg (fun z : H.edgeSet => (φ z : V))
    exact Subtype.ext heq.symm
  have ha₂first : firstRungVertex φ P₂ hP₂.isTrackList hP₂two = a₂ := by
    have heq := edge_eq_firstTrackEdge hP₂ hP₂two he₂P₂ he₂inc.2
    rw [ha₂eq]
    dsimp [firstRungVertex]
    apply congrArg (fun z : H.edgeSet => (φ z : V))
    exact Subtype.ext heq.symm
  have htriv₁ : ∀ z ∈ [u, v], z ∈ Q₁ → z = u ∨ z = v := by
    intro z hz _
    simpa using hz
  have htriv₂ : ∀ z ∈ [u, v], z ∈ Q₂ → z = u ∨ z = v := by
    intro z hz _
    simpa using hz
  have hdExpBase₁ := expandTracks_meet_only_ends hS hbase hQ₁ htriv₁ (Or.inr havoid₁)
  have hdExpBase₂ := expandTracks_meet_only_ends hS hbase hQ₂ htriv₂ (Or.inr havoid₂)
  have hdExp₁₂ := expandTracks_meet_only_ends hS hQ₁ hQ₂ hd₁₂ (Or.inl havoid₁)
  have hdB₁ : ∀ z ∈ B, z ∈ P₁ → z = c₁ ∨ z = c₂ := by
    intro z hzB hzP
    have hz := hdExpBase₁ z (by rw [hExpandBase]; exact hzB) (by simpa [P₁] using hzP)
    simpa [huc₁, hvc₂] using hz
  have hdB₂ : ∀ z ∈ B, z ∈ P₂ → z = c₁ ∨ z = c₂ := by
    intro z hzB hzP
    have hz := hdExpBase₂ z (by rw [hExpandBase]; exact hzB) (by simpa [P₂] using hzP)
    simpa [huc₁, hvc₂] using hz
  have hdP₁P₂ : ∀ z ∈ P₁, z ∈ P₂ → z = c₁ ∨ z = c₂ := by
    intro z hz₁ hz₂
    have hz := hdExp₁₂ z (by simpa [P₁] using hz₁) (by simpa [P₂] using hz₂)
    simpa [huc₁, hvc₂] using hz
  exact prism_of_three_odd_tracks hfrom hodd hlen hcne hcnadj hcolne r₁ hr₁def r₂ hr₂def hr₁ hr₂
    ha₁r ha₂r hP₁ hP₂ ha₁first ha₂first hdB₁ hdB₂ hdP₁P₂

/-- The step of `exists_prism_through_branch` for given `a₁` and `a₂`. Their edges at `c₁` lie on
tracks of the subdivision from `u` to two neighbours `x₁` and `x₂` of `u`, which differ from each
other and from `v`. Since `J` is 3-connected, there are three tracks from `u` to `v` that meet only
at their ends and start with the edges `u v`, `u x₁` and `u x₂`. Then the middle step applies. -/
private theorem prism_of_two_star_edges {V U W : Type*} [Finite V] [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3) {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {B : List W} {hBtwo : 2 ≤ B.length} {c₁ c₂ : W}
    (hfrom : IsTrackFrom H B c₁ c₂) (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    {ι : U → W} {T : U → U → List W}
    (htrack : ∀ (u v : U), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hedges : H.edgeSet = ⋃ (u : U), ⋃ (v : U), ⋃ (_ : J.Adj u v), trackEdges (T u v))
    (hS : SubdivWitness J H ι T) (hcne : c₁ ≠ c₂) (hcnadj : ¬H.Adj c₁ c₂) {u v : U}
    (huv : J.Adj u v) (huc₁ : ι u = c₁) (hvc₂ : ι v = c₂) (hBT : B = T u v)
    (hbase : IsTrackFrom J [u, v] u v) (hExpandBase : expandTracks ι T [u, v] = B)
    {col : H.Coloring Bool} (hcolne : col c₁ ≠ col c₂) {r₁ : V}
    (hr₁def : r₁ = firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hBtwo) {r₂ : V}
    (hr₂def : r₂ = lastRungVertex φ B (IsTrackFrom.isTrackList hfrom) hBtwo)
    (hr₁ : r₁ ∈ NSet G H K φ c₁) (hr₂ : r₂ ∈ NSet G H K φ c₂) :
    ∀ (a₁ a₂ : V), a₁ ∈ NSet G H K φ c₁ → a₂ ∈ NSet G H K φ c₁ → a₁ ≠ r₁ → a₂ ≠ r₁ → a₁ ≠ a₂ →
      ∃ (b₁ : V) (b₂ : V) (P₁ : List V) (P₂ : List V) (R : List V), b₁ ∈ NSet G H K φ c₂ ∧
      b₂ ∈ NSet G H K φ c₂ ∧ FormPrism G ![a₁, a₂, r₁] ![b₁, b₂, r₂] P₁ P₂ R ∧
      Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength R) ∧ 2 ≤ pathLength P₁ ∧
      2 ≤ pathLength P₂ ∧ 2 ≤ pathLength R ∧ (∀ v ∈ P₁, v ∈ K) ∧ (∀ v ∈ P₂, v ∈ K) ∧ ∀ v ∈ R,
      v ∈ K := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  intro a₁ a₂ ha₁ ha₂ ha₁r ha₂r ha₁₂
  obtain ⟨e₁, he₁E, he₁inc, ha₁eq⟩ := ha₁
  obtain ⟨e₂, he₂E, he₂inc, ha₂eq⟩ := ha₂
  have hu₁ : ι u ∈ e₁ := by rw [huc₁]; exact he₁inc.2
  have hu₂ : ι u ∈ e₂ := by rw [huc₁]; exact he₂inc.2
  obtain ⟨x₁, hux₁, he₁T⟩ := edge_at_embedded_vertex hS hedges he₁E hu₁
  obtain ⟨x₂, hux₂, he₂T⟩ := edge_at_embedded_vertex hS hedges he₂E hu₂
  have hx₁v : x₁ ≠ v := by
    intro hx
    subst x₁
    have he₁B : e₁ ∈ trackEdges B := by rw [hBT]; exact he₁T
    have heq := edge_eq_firstTrackEdge hfrom hBtwo he₁B he₁inc.2
    apply ha₁r
    rw [ha₁eq]
    rw [hr₁def]
    dsimp [firstRungVertex]
    apply congrArg (fun z : H.edgeSet => (φ z : V))
    exact Subtype.ext heq
  have hx₂v : x₂ ≠ v := by
    intro hx
    subst x₂
    have he₂B : e₂ ∈ trackEdges B := by rw [hBT]; exact he₂T
    have heq := edge_eq_firstTrackEdge hfrom hBtwo he₂B he₂inc.2
    apply ha₂r
    rw [ha₂eq]
    rw [hr₁def]
    dsimp [firstRungVertex]
    apply congrArg (fun z : H.edgeSet => (φ z : V))
    exact Subtype.ext heq
  have hx₁₂ : x₁ ≠ x₂ := by
    intro hx
    subst x₂
    have hTtwo : 2 ≤ (T u x₁).length := two_le_track_length hS hux₁
    have heq₁ := edge_eq_firstTrackEdge (htrack u x₁ hux₁) hTtwo he₁T hu₁
    have heq₂ := edge_eq_firstTrackEdge (htrack u x₁ hux₁) hTtwo he₂T hu₂
    have heq : e₁ = e₂ := heq₁.trans heq₂.symm
    apply ha₁₂
    rw [ha₁eq, ha₂eq]
    apply congrArg (fun z : H.edgeSet => (φ z : V))
    exact Subtype.ext heq
  have hec₁ : s(u, x₁) ≠ s(u, v) := by
    intro heq
    exact hx₁v (Sym2.congr_right.mp heq)
  have hec₂ : s(u, x₂) ≠ s(u, v) := by
    intro heq
    exact hx₂v (Sym2.congr_right.mp heq)
  have he₁₂ : s(u, x₁) ≠ s(u, x₂) := by
    intro heq
    exact hx₁₂ (Sym2.congr_right.mp heq)
  obtain ⟨Qbase, Q₁, Q₂, hQbase, hQ₁, hQ₂, hdBase₁, hdBase₂, hd₁₂,
      hfirstBase, hfirst₁, hfirst₂⟩ :=
    exists_three_tracks_of_adj J hJ u v huv (s(u, x₁)) (s(u, x₂))
      hux₁ hux₂ (by simp) (by simp) hec₁ hec₂ he₁₂
  obtain ⟨w₁, rest₁, hQ₁shape, hw₁⟩ := hfirst₁
  obtain ⟨w₂, rest₂, hQ₂shape, hw₂⟩ := hfirst₂
  have hw₁x : w₁ = x₁ := Sym2.congr_right.mp hw₁
  have hw₂x : w₂ = x₂ := Sym2.congr_right.mp hw₂
  subst w₁
  subst w₂
  have hQ₁two : 2 ≤ Q₁.length := by rw [hQ₁shape]; simp
  have hQ₂two : 2 ≤ Q₂.length := by rw [hQ₂shape]; simp
  have havoid₁ : s(u, v) ∉ trackEdges Q₁ := by
    intro he
    have heq := edge_eq_firstTrackEdge hQ₁ hQ₁two he (by simp)
    have hfirst : firstTrackEdge Q₁ hQ₁two = s(u, x₁) := by
      simp [firstTrackEdge, hQ₁shape]
    exact hx₁v (Sym2.congr_right.mp (heq.trans hfirst)).symm
  have havoid₂ : s(u, v) ∉ trackEdges Q₂ := by
    intro he
    have heq := edge_eq_firstTrackEdge hQ₂ hQ₂two he (by simp)
    have hfirst : firstTrackEdge Q₂ hQ₂two = s(u, x₂) := by
      simp [firstTrackEdge, hQ₂shape]
    exact hx₂v (Sym2.congr_right.mp (heq.trans hfirst)).symm
  exact prism_of_three_tracks_in_J hfrom hodd hlen hS hcne hcnadj huc₁ hvc₂ hbase hExpandBase hcolne
    hr₁def hr₂def hr₁ hr₂ ha₁r ha₂r he₁inc ha₁eq he₂inc ha₂eq hux₁ he₁T hux₂ he₂T hQ₁two hQ₂two hQ₁
    hQ₂ hd₁₂ hQ₁shape hQ₂shape havoid₁ havoid₂

/-- The rung of the branch has ends `r₁` in the clique at `c₁` and `r₂` in the clique at `c₂`. For
any two distinct vertices `a₁, a₂` of the clique at `c₁` other than `r₁`, there is a prism in `G[K]`
formed by the rung and two other paths, with triangles `{a₁, a₂, r₁}` and a triangle in the clique
at `c₂`, and all three paths even of length at least two. -/
theorem exists_prism_through_branch {V U W : Type*} [Finite V] [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B) :
    ∃ r₁ r₂ : V, r₁ ∈ NSet G H K φ c₁ ∧ r₂ ∈ NSet G H K φ c₂ ∧
      r₁ ∈ trackRung φ B hfrom.isTrackList ∧ r₂ ∈ trackRung φ B hfrom.isTrackList ∧
      ∀ a₁ a₂ : V, a₁ ∈ NSet G H K φ c₁ → a₂ ∈ NSet G H K φ c₁ →
        a₁ ≠ r₁ → a₂ ≠ r₁ → a₁ ≠ a₂ →
        ∃ (b₁ b₂ : V) (P₁ P₂ R : List V),
          b₁ ∈ NSet G H K φ c₂ ∧ b₂ ∈ NSet G H K φ c₂ ∧
          FormPrism G ![a₁, a₂, r₁] ![b₁, b₂, r₂] P₁ P₂ R ∧
          Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength R) ∧
          2 ≤ pathLength P₁ ∧ 2 ≤ pathLength P₂ ∧ 2 ≤ pathLength R ∧
          (∀ v ∈ P₁, v ∈ K) ∧ (∀ v ∈ P₂, v ∈ K) ∧ (∀ v ∈ R, v ∈ K) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  have hsub : IsSubdivision J H := happ.isBipartiteSubdivision.1
  have hbip : H.IsBipartite := happ.isBipartiteSubdivision.2
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hS : SubdivWitness J H ι T := ⟨hι, htrack, hlenT, hrev, hdisj, hnew⟩
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ
  have hBtwo : 2 ≤ B.length := by
    simp only [trackLength] at hlen
    omega
  have hBtwoEdges : 2 ≤ trackLength B := by omega
  obtain ⟨hcne, hc₁branch, hc₂branch, hcnadj⟩ :=
    branchEnds_ne_and_not_adj J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂
      hbranch hfrom hBtwoEdges
  obtain ⟨u₀, v₀, hu₀v₀, hBedges, hends⟩ :=
    exists_trackEdges_eq_and_ends
      hι htrack hlenT hrev hdisj hnew hcover hedges hdeg hbranch hBtwo hfrom
      hc₁branch hc₂branch
  obtain ⟨u, v, huv, huc₁, hvc₂, hBT⟩ :
      ∃ u v : U, J.Adj u v ∧ ι u = c₁ ∧ ι v = c₂ ∧ B = T u v := by
    rcases hends with ⟨hc₁u, hc₂v⟩ | ⟨hc₁v, hc₂u⟩
    · have hTfrom : IsTrackFrom H (T u₀ v₀) c₁ c₂ := by
        simpa [hc₁u, hc₂v] using htrack u₀ v₀ hu₀v₀
      have hEq : B = T u₀ v₀ :=
        eq_of_trackEdges_subset_of_nodup
          hfrom.nodup hTfrom.nodup hfrom.head?_eq hTfrom.head?_eq hfrom.getLast?_eq
              hTfrom.getLast?_eq
          (by rw [hBedges])
      exact ⟨u₀, v₀, hu₀v₀, hc₁u.symm, hc₂v.symm, hEq⟩
    · have hTfrom : IsTrackFrom H (T v₀ u₀) c₁ c₂ := by
        simpa [hc₁v, hc₂u] using htrack v₀ u₀ hu₀v₀.symm
      have hBedges' : trackEdges B = trackEdges (T v₀ u₀) := by
        rw [hrev u₀ v₀ hu₀v₀,
          trackEdges_reverse]
        exact hBedges
      have hEq : B = T v₀ u₀ :=
        eq_of_trackEdges_subset_of_nodup
          hfrom.nodup hTfrom.nodup hfrom.head?_eq hTfrom.head?_eq hfrom.getLast?_eq
              hTfrom.getLast?_eq
          (by rw [hBedges'])
      exact ⟨v₀, u₀, hu₀v₀.symm, hc₁v.symm, hc₂u.symm, hEq⟩
  have hbase : IsTrackFrom J [u, v] u v := by
    refine ⟨⟨by simp, by simp [huv.ne], ?_⟩, rfl, rfl⟩
    intro i hi
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst i
    simpa using huv
  have hExpandBase : expandTracks ι T [u, v] = B := by
    have hEq := expandTracks_cons_cons_full hS u v [] huv (by simp)
    have hEq' : expandTracks ι T [u, v] = T u v := by simpa using hEq
    exact hEq'.trans hBT.symm
  obtain ⟨col⟩ :=
    exists_boolColoring_of_isBipartite
        hbip
  have hcolne : col c₁ ≠ col c₂ := by
    intro heq
    have heven : Even (trackLength B) :=
      (even_trackLength_iff col hfrom).2
          heq
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  obtain ⟨r₁, hr₁def⟩ : ∃ r, r = firstRungVertex φ B hfrom.isTrackList hBtwo := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂def⟩ : ∃ r, r = lastRungVertex φ B hfrom.isTrackList hBtwo := ⟨_, rfl⟩
  have hr₁ : r₁ ∈ NSet G H K φ c₁ := by
    rw [hr₁def]
    refine ⟨firstTrackEdge B hBtwo, firstTrackEdge_mem hfrom.isTrackList hBtwo, ?_, rfl⟩
    exact ⟨firstTrackEdge_mem hfrom.isTrackList hBtwo, firstTrackEdge_contains hfrom hBtwo⟩
  have hr₂ : r₂ ∈ NSet G H K φ c₂ := by
    rw [hr₂def]
    refine ⟨lastTrackEdge B hBtwo, lastTrackEdge_mem hfrom.isTrackList hBtwo, ?_, rfl⟩
    exact ⟨lastTrackEdge_mem hfrom.isTrackList hBtwo, lastTrackEdge_contains hfrom hBtwo⟩
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁def ▸ firstRungVertex_mem φ hfrom.isTrackList hBtwo,
    hr₂def ▸ lastRungVertex_mem φ hfrom.isTrackList hBtwo, ?_⟩
  exact prism_of_two_star_edges hJ hfrom hodd hlen htrack hedges hS hcne hcnadj huv huc₁ hvc₂ hBT
    hbase hExpandBase hcolne hr₁def hr₂def hr₁ hr₂

end PaperLib.PerfectGraph
