/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.Connectivity.AvoidingTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.CycleThroughBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackExpansion
import Mathlib.Tactic.TypeStar

/-!
# A track with a given first edge that avoids a branch

Let `q` be a branch of `H` from `c` to `v`, and let `e, f` be two edges at `c` that are not edges of
`q`. This file finds a track of `H` from `c` to `v` that starts with `e`, uses no edge of `q`, and
meets `f` only at `c`. It uses that `H` is a subdivision of a 3-connected graph.

## Main results

* `exists_side_track`: a track with a given first edge that avoids a branch
* `end_not_mem_edge`: an edge at one branch end off the branch misses the other end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- The second vertex of a subdividing track is either an internal vertex of it or the image
of the far end. -/
private theorem second_vertex_cases {t : List W} (h2 : 2 ≤ t.length) :
    t[1]'(by omega) ∈ trackInterior t ∨ t[1]'(by omega) = t[t.length - 1]'(by omega) := by
  by_cases hlen : 3 ≤ t.length
  · exact Or.inl ((mem_trackInterior_iff t _).mpr ⟨0, by omega, rfl⟩)
  · right
    congr 1
    omega

omit [Fintype W] [DecidableEq W] in
/-- A vertex of an edge of a track is a vertex of the track. -/
private theorem mem_of_mem_edge {t : List W} {g : Sym2 W} (hg : g ∈ trackEdges t) {w : W}
    (hw : w ∈ g) : w ∈ t := by
  obtain ⟨i, hi, rfl⟩ := hg
  rcases Sym2.mem_iff.mp hw with hh | hh <;> rw [hh] <;> exact List.getElem_mem _

omit [Fintype U] [DecidableEq W] [Fintype W] [DecidableEq U] in
/-- An edge of `H` at one end of a branch, which is not an edge of that branch, does not
contain the other end.  (In a subdivision, two branch-vertices are joined by at most one
branch, because `J` is simple.) -/
theorem end_not_mem_edge [Finite U] [Finite W] {J : SimpleGraph U} {H : SimpleGraph W}
    (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {c v : W} {q : List W} (hq : IsBranch H q) (hqfrom : IsTrackFrom H q c v)
    (hq2 : 2 ≤ q.length) (hbc : c ∈ branchVertices H) (hbv : v ∈ branchVertices H)
    {e : Sym2 W} (he : e ∈ H.edgeSet) (hce : c ∈ e) (heq : e ∉ trackEdges q) : v ∉ e := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hS : SubdivWitness J H ι T := ⟨hι, htrack, hlen, hrev, hdisj, hnew⟩
  have hdeg := three_le_degree_of_three_connected J hJ
  obtain ⟨u₀, v₀, hu₀v₀, hEq0, hcase⟩ :=
    exists_trackEdges_eq_and_ends hι htrack hlen hrev hdisj hnew hcover
      hedges hdeg hq hq2 hqfrom hbc hbv
  obtain ⟨α, β, hαβ, hEq, hcα, hvβ⟩ :
      ∃ a b : U, J.Adj a b ∧ trackEdges q = trackEdges (T a b) ∧ c = ι a ∧ v = ι b := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u₀, v₀, hu₀v₀, hEq0, h1, h2⟩
    · refine ⟨v₀, u₀, hu₀v₀.symm, ?_, h1, h2⟩
      rw [hrev u₀ v₀ hu₀v₀, trackEdges_reverse]
      exact hEq0
  subst hcα
  subst hvβ
  obtain ⟨ξ, hαξ, heT⟩ :=
    edge_at_embedded_vertex hS hedges he hce
  intro hve
  have hvT : ι β ∈ T α ξ := mem_of_mem_edge heT hve
  have hvint : ι β ∉ trackInterior (T α ξ) := fun hh => hnew α ξ hαξ _ hh ⟨β, rfl⟩
  rcases mem_ends_of_mem (hS.track_head? hαξ) (hS.track_getLast? hαξ) hvT hvint with hh | hh
  · exact hαβ.ne' (hι hh)
  · have : ξ = β := hι hh.symm
    subst this
    exact heq (hEq ▸ heT)

omit [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] in
/-- The first edge of an expanded track starting with `α, ξe` equals the first edge of `T α ξe`. -/
private theorem firstTrackEdge_expandTracks {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W} (hS : SubdivWitness J H ι T)
    {α ξe : U} (hαξe : J.Adj α ξe) {p : List U} (hpch : List.IsChain J.Adj p)
    (hp0 : p.head? = some α) (hp1 : p[1]? = some ξe) (hp3 : 3 ≤ p.length)
    (ht2 : 2 ≤ (expandTracks ι T p).length) :
    firstTrackEdge (expandTracks ι T p) ht2 =
      firstTrackEdge (T α ξe) (two_le_track_length hS hαξe) := by
  obtain ⟨tail, hptail⟩ : ∃ tail, p = α :: tail := by
    cases p with
    | nil => simp at hp0
    | cons a l => exact ⟨l, by simp only [List.head?_cons, Option.some.injEq] at hp0; rw [hp0]⟩
  obtain ⟨rest, hrest⟩ : ∃ rest, tail = ξe :: rest := by
    cases tail with
    | nil => rw [hptail] at hp3; simp at hp3
    | cons b l =>
      refine ⟨l, ?_⟩
      rw [hptail] at hp1
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp1
      rw [hp1]
  have hpeq : p = α :: ξe :: rest := by rw [hptail, hrest]
  have hchtail : List.IsChain J.Adj (ξe :: rest) := by rw [hpeq] at hpch; exact hpch.tail
  have hsplit : expandTracks ι T p = T α ξe ++ (expandTracks ι T (ξe :: rest)).tail := by
    rw [hpeq]
    exact expandTracks_cons_cons_full hS α ξe rest hαξe hchtail
  have hTe2 : 2 ≤ (T α ξe).length := two_le_track_length hS hαξe
  have hq0 : (expandTracks ι T p)[0]? = (T α ξe)[0]? := by
    conv_lhs => rw [hsplit]
    exact List.getElem?_append_left (by omega)
  have hq1 : (expandTracks ι T p)[1]? = (T α ξe)[1]? := by
    conv_lhs => rw [hsplit]
    exact List.getElem?_append_left (by omega)
  have ht0 : 0 < (expandTracks ι T p).length := by omega
  have ht1 : 1 < (expandTracks ι T p).length := by omega
  have hT0 : 0 < (T α ξe).length := by omega
  have hT1 : 1 < (T α ξe).length := by omega
  rw [List.getElem?_eq_getElem ht0, List.getElem?_eq_getElem hT0] at hq0
  rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem hT1] at hq1
  simp only [firstTrackEdge, Option.some_injective _ hq0, Option.some_injective _ hq1]

omit [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] in
/-- If a skeleton track from `α` to `β` avoids the edge `αβ`, its expansion uses no edge of
`T α β`. -/
private theorem expandTracks_disjoint_branch {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W} (hS : SubdivWitness J H ι T)
    {α β : U} (hαβ : J.Adj α β) {p : List U} (hp : IsTrackFrom J p α β)
    (hpch : List.IsChain J.Adj p) (hpedge : s(α, β) ∉ trackEdges p)
    (ht3 : 3 ≤ (expandTracks ι T p).length) :
    ∀ g ∈ trackEdges (expandTracks ι T p), g ∉ trackEdges (T α β) := by
  set t := expandTracks ι T p
  have htfrom : IsTrackFrom H t (ι α) (ι β) := expandTracks_isTrackFrom hS hp
  have key : ∀ z ∈ t, z ∉ trackInterior (T α β) := by
    intro z hz hint
    rcases mem_expandTracks_edge hS p hpch z hz with
      ⟨x, _, rfl⟩ | ⟨x, y, hxy, hadjxy, hzint⟩
    · exact hS.new α β hαβ (ι x) hint ⟨x, rfl⟩
    · have hne : s(x, y) ≠ s(α, β) := fun hc => hpedge (hc ▸ hxy)
      exact hS.disj x y α β hadjxy hαβ hne z hzint (mem_track_of_mem_trackInterior hint)
  have hTlen : 0 < (T α β).length := by
    have := hS.len α β hαβ; simp only [trackLength] at this; omega
  have hTtrack := hS.track α β hαβ
  obtain ⟨⟨_, hTnd, _⟩, _, _⟩ := id hTtrack
  have hhead : (T α β)[0]'hTlen = ι α := track_head hTtrack hTlen
  have hlast : (T α β)[(T α β).length - 1]'(by omega) = ι β := track_getLast hTtrack hTlen
  intro g hgt ⟨i, hi, hgEq⟩
  subst hgEq
  have hmemQ := mem_of_mem_trackEdges hgt
  have hends : ∀ j : ℕ, ∀ hj : j < (T α β).length,
      (T α β)[j]'hj ∈ t → (T α β)[j]'hj = ι α ∨ (T α β)[j]'hj = ι β := by
    intro j hj hjQ
    rcases mem_ends_of_notMem_interior (List.getElem_mem hj) (key _ hjQ) hTlen with hh | hh
    · exact Or.inl (hh.trans hhead)
    · exact Or.inr (hh.trans hlast)
  have hne : (T α β)[i]'(by omega) ≠ (T α β)[i + 1]'hi := fun hc =>
    by have := hTnd.getElem_inj_iff.mp hc; omega
  have hi1 := hends i (by omega) hmemQ.1
  have hi2 := hends (i + 1) hi hmemQ.2
  have habs : s((T α β)[i]'(by omega), (T α β)[i + 1]'hi) = s(ι α, ι β) := by
    rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) hne
  exact ends_edge_not_mem htfrom (by omega) (habs ▸ hgt)

omit [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] in
/-- If a skeleton track `p` starting at `α` avoids `ξf`, then no edge of `expandTracks ι T p`
other than its first edge shares a vertex with the first edge of `T α ξf`. -/
private theorem expandTracks_tail_avoids_edge {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W} (hS : SubdivWitness J H ι T)
    {α β ξf : U} (hαξf : J.Adj α ξf) {p : List U} (hp : IsTrackFrom J p α β)
    (hpch : List.IsChain J.Adj p) (hpξf : ξf ∉ p)
    (ht2 : 2 ≤ (expandTracks ι T p).length) {e f : Sym2 W}
    (hfe : firstTrackEdge (expandTracks ι T p) ht2 = e)
    (hffirst : f = firstTrackEdge (T α ξf) (two_le_track_length hS hαξf)) :
    ∀ g ∈ trackEdges (expandTracks ι T p), g ≠ e → ∀ w : W, w ∈ g → w ∉ f := by
  set t := expandTracks ι T p
  have htfrom : IsTrackFrom H t (ι α) (ι β) := expandTracks_isTrackFrom hS hp
  obtain ⟨⟨_, hnd, _⟩, _, _⟩ := id htfrom
  have hTf2 : 2 ≤ (T α ξf).length := two_le_track_length hS hαξf
  have hfz : f = s(ι α, (T α ξf)[1]'(by omega)) := by
    rw [hffirst]; simp only [firstTrackEdge]
    congr 1; exact track_head (hS.track α ξf hαξf) (by omega)
  have hlastf : (T α ξf)[(T α ξf).length - 1]'(by omega) = ι ξf :=
    track_getLast (hS.track α ξf hαξf) (by omega)
  have hznot : (T α ξf)[1]'(by omega) ∉ t := by
    intro hzt
    have hzcases := second_vertex_cases (t := T α ξf) hTf2
    rcases mem_expandTracks_edge hS p hpch _ hzt with
      ⟨x, hx, hxz⟩ | ⟨x, y, hxy, hadjxy, hzint⟩
    · rcases hzcases with hint | hlz
      · exact hS.new α ξf hαξf _ hint ⟨x, hxz.symm⟩
      · have hxf : x = ξf := hS.inj (hxz.symm.trans (hlz.trans hlastf))
        exact hpξf (hxf ▸ hx)
    · rcases hzcases with hint | hlz
      · have hne : s(x, y) ≠ s(α, ξf) := by
          intro hc
          rcases Sym2.eq_iff.mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpξf (mem_of_mem_trackEdges hxy).2
          · exact hpξf (mem_of_mem_trackEdges hxy).1
        exact hS.disj x y α ξf hadjxy hαξf hne _ hzint (mem_track_of_mem_trackInterior hint)
      · exact hS.new x y hadjxy _ hzint ⟨ξf, (hlz.trans hlastf).symm⟩
  intro g hgt hge w hwg hwf
  rw [hfz] at hwf
  have hwt : w ∈ t := mem_of_mem_edge hgt hwg
  have hwα : w = ι α := by
    rcases Sym2.mem_iff.mp hwf with hh | hh
    · exact hh
    · exact absurd (hh ▸ hwt) hznot
  subst hwα
  apply hge
  obtain ⟨i, hi, rfl⟩ := hgt
  have h0 : t[0]'(by omega) = ι α := track_head htfrom (by omega)
  have hi0 : i = 0 := by
    rcases Sym2.mem_iff.mp hwg with hh | hh
    · have := hnd.getElem_inj_iff.mp (h0.trans hh); omega
    · have := hnd.getElem_inj_iff.mp (h0.trans hh); omega
  subst hi0
  exact hfe

omit [Fintype U] [DecidableEq U] [DecidableEq W] [Fintype W] in
/-- Let `H` be a subdivision of a 3-connected graph, `q` a branch from `c` to `v`, and `e, f`
distinct edges at `c` that are not edges of `q`. Then there is a track of `H` from `c` to `v` whose
first edge is `e`, which uses no edge of `q`, and which meets `f` only at `c`. -/
theorem exists_side_track [Finite U] [Finite W] {J : SimpleGraph U} {H : SimpleGraph W}
    (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {c v : W} {q : List W} (hq : IsBranch H q) (hqfrom : IsTrackFrom H q c v)
    (hq2 : 2 ≤ q.length) (hbc : c ∈ branchVertices H) (hbv : v ∈ branchVertices H)
    {e f : Sym2 W} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (hce : c ∈ e) (hcf : c ∈ f) (hef : e ≠ f)
    (heq : e ∉ trackEdges q) (hfq : f ∉ trackEdges q) :
    ∃ (t : List W) (h2 : 2 ≤ t.length),
      IsTrackFrom H t c v ∧ firstTrackEdge t h2 = e ∧
      (∀ g ∈ trackEdges t, g ∉ trackEdges q) ∧
      (∀ g ∈ trackEdges t, g ≠ e → ∀ w : W, w ∈ g → w ∉ f) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hS : SubdivWitness J H ι T := ⟨hι, htrack, hlen, hrev, hdisj, hnew⟩
  have hdeg := three_le_degree_of_three_connected J hJ
  obtain ⟨u₀, v₀, hu₀v₀, hEq0, hcase⟩ :=
    exists_trackEdges_eq_and_ends hι htrack hlen hrev hdisj hnew hcover
      hedges hdeg hq hq2 hqfrom hbc hbv
  obtain ⟨α, β, hαβ, hEq, hcα, hvβ⟩ :
      ∃ a b : U, J.Adj a b ∧ trackEdges q = trackEdges (T a b) ∧ c = ι a ∧ v = ι b := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u₀, v₀, hu₀v₀, hEq0, h1, h2⟩
    · refine ⟨v₀, u₀, hu₀v₀.symm, ?_, h1, h2⟩
      rw [hrev u₀ v₀ hu₀v₀, trackEdges_reverse]
      exact hEq0
  subst hcα
  subst hvβ
  obtain ⟨ξe, hαξe, heT⟩ := edge_at_embedded_vertex hS hedges he hce
  obtain ⟨ξf, hαξf, hfT⟩ := edge_at_embedded_vertex hS hedges hf hcf
  have hfirst : ∀ (x : U) (hx : J.Adj α x) (g : Sym2 W), g ∈ trackEdges (T α x) → ι α ∈ g →
      g = firstTrackEdge (T α x) (two_le_track_length hS hx) :=
    fun x hx g hg hmem => edge_eq_firstTrackEdge (htrack α x hx) _ hg hmem
  have hξeβ : ξe ≠ β := fun h => heq (hEq ▸ h ▸ heT)
  have hξfβ : ξf ≠ β := fun h => hfq (hEq ▸ h ▸ hfT)
  have hξeξf : ξe ≠ ξf := by
    rintro rfl
    exact hef ((hfirst ξe hαξe e heT hce).trans (hfirst ξe hαξf f hfT hcf).symm)
  obtain ⟨p, hp, hpξf, hpedge, hp3, hp1⟩ :=
    exists_avoiding_track_first hJ hαβ hαξe hξeβ hξeξf hαξf.ne' hξfβ
  obtain ⟨⟨_, _, hpadj⟩, hp0, _⟩ := id hp
  have hpch : List.IsChain J.Adj p := List.isChain_iff_getElem.mpr hpadj
  set t : List W := expandTracks ι T p
  have ht3 : 3 ≤ t.length := le_trans hp3 (length_le_expandTracks hS p hpch)
  have ht2 : 2 ≤ t.length := by omega
  have hfe : firstTrackEdge t ht2 = e :=
    (firstTrackEdge_expandTracks hS hαξe hpch hp0 hp1 hp3 ht2).trans
      (hfirst ξe hαξe e heT hce).symm
  refine ⟨t, ht2, expandTracks_isTrackFrom hS hp, hfe, ?_, ?_⟩
  · intro g hgt hgq
    exact expandTracks_disjoint_branch hS hαβ hp hpch hpedge ht3 g hgt (hEq ▸ hgq)
  · exact expandTracks_tail_avoids_edge hS hαξf hp hpch hpξf ht2 hfe (hfirst ξf hαξf f hfT hcf)

end PaperLib.PerfectGraph
