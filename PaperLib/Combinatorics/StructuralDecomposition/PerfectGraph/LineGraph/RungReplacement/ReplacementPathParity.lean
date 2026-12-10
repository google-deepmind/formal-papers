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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.AppearanceCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.ThreeTracksFromEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackExpansion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The parity of a replacing path

This file shows that a path replacing a rung of an appearance has the same parity as the rung. A
second track between the ends of the branch closes the path into a hole, which is even since `G` is
Berge.

## Main results

* `parity_from_return_track`: the replacing path has the parity of the old rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- Every branch-vertex of a `J`-track survives in the expansion of that track. -/
private theorem mem_expandTracks_of_mem (hS : SubdivWitness J H ι T) :
    ∀ p : List U, List.IsChain J.Adj p → ∀ x ∈ p, ι x ∈ expandTracks ι T p := by
  intro p
  induction p with
  | nil => intro _ x hx; simp at hx
  | cons a l ih =>
    cases l with
    | nil =>
      intro _ x hx
      rw [List.mem_singleton] at hx
      subst hx
      simp
    | cons b rest =>
      intro hch x hx
      have hab : J.Adj a b := hch.rel
      rw [expandTracks_cons_cons, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hx'
      · left
        have hA : ((T x b).dropLast).head? = some (ι x) := by
          rw [List.head?_dropLast, ite_eq_left (by have := two_le_track_length hS hab; omega)]
          exact hS.track_head? hab
        exact List.mem_of_mem_head? hA
      · exact Or.inr (ih hch.tail x hx')

/-- A branch of a subdivision of a 3-connected graph equals some oriented subdivision track. -/
private theorem branch_eq_oriented_track [Finite U] [Finite W]
    (hJ : IsKConnected J 3) (hι : Function.Injective ι)
    (htrackT : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hlenT : ∀ u v : U, J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse)
    (hdisjT : ∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcover : ∀ w : W, (∃ u : U, w = ι u) ∨ ∃ u v : U, J.Adj u v ∧ w ∈ trackInterior (T u v))
    (hedges : H.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v))
    {t : List W} {b₁ b₂ : W} (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (ht : IsBranch H t) (htf : IsTrackFrom H t b₁ b₂) (h2 : 2 ≤ t.length) :
    ∃ u v : U, J.Adj u v ∧ ι u = b₁ ∧ ι v = b₂ ∧ t = T u v := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  have hdeg : ∀ w : U, 3 ≤ (J.neighborSet w).ncard := three_le_degree_of_three_connected J hJ
  obtain ⟨u₀, v₀, hu₀v₀, hEdges, hends⟩ :=
    exists_trackEdges_eq_and_ends hι htrackT hlenT hrev hdisjT hnew hcover hedges hdeg
      ht h2 htf hb₁ hb₂
  rcases hends with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · have hTfrom : IsTrackFrom H (T u₀ v₀) b₁ b₂ := by simpa [h1, h2'] using htrackT u₀ v₀ hu₀v₀
    exact ⟨u₀, v₀, hu₀v₀, h1.symm, h2'.symm,
      eq_of_trackEdges_subset_of_nodup htf.nodup hTfrom.nodup htf.head?_eq hTfrom.head?_eq
        htf.getLast?_eq hTfrom.getLast?_eq (by rw [hEdges])⟩
  · have hTfrom : IsTrackFrom H (T v₀ u₀) b₁ b₂ := by
      simpa [h1, h2'] using htrackT v₀ u₀ hu₀v₀.symm
    have hEdges' : trackEdges t = trackEdges (T v₀ u₀) := by
      rw [hrev u₀ v₀ hu₀v₀, trackEdges_reverse]; exact hEdges
    exact ⟨v₀, u₀, hu₀v₀.symm, h1.symm, h2'.symm,
      eq_of_trackEdges_subset_of_nodup htf.nodup hTfrom.nodup htf.head?_eq hTfrom.head?_eq
        htf.getLast?_eq hTfrom.getLast?_eq (by rw [hEdges'])⟩

/-- An expanded track whose second vertex is distinct from both endpoints has at least three
vertices. -/
private theorem three_le_expandTracks_length (hS : SubdivWitness J H ι T)
    {Q₁ : List U} {u v w₁ : U} {b₁ b₂ : W} (hub : ι u = b₁) (hvb : ι v = b₂)
    (hQ₁ : IsTrackFrom J Q₁ u v) (hQ₁chain : List.IsChain J.Adj Q₁)
    (hw₁mem : w₁ ∈ Q₁) (hw₁u : w₁ ≠ u) (hw₁v : w₁ ≠ v) :
    3 ≤ (expandTracks ι T Q₁).length := by
  have hLTfrom : IsTrackFrom H (expandTracks ι T Q₁) b₁ b₂ := by
    simpa [hub, hvb] using expandTracks_isTrackFrom hS hQ₁
  have hmem : ι w₁ ∈ expandTracks ι T Q₁ := mem_expandTracks_of_mem hS Q₁ hQ₁chain w₁ hw₁mem
  have hne₁ : ι w₁ ≠ b₁ := by rw [← hub]; exact fun hc => hw₁u (hS.inj hc)
  have hne₂ : ι w₁ ≠ b₂ := by rw [← hvb]; exact fun hc => hw₁v (hS.inj hc)
  have hpos : 0 < (expandTracks ι T Q₁).length :=
    List.length_pos_iff.mpr (expandTracks_ne_nil hS hQ₁chain hQ₁.ne_nil)
  have hint : ι w₁ ∈ trackInterior (expandTracks ι T Q₁) := by
    by_contra hcon
    rcases mem_ends_of_notMem_interior hmem hcon hpos with hc | hc
    · exact hne₁ (by rw [hc, track_head hLTfrom hpos])
    · exact hne₂ (by rw [hc, track_getLast hLTfrom hpos])
  have hlenint : 0 < (trackInterior (expandTracks ι T Q₁)).length :=
    List.length_pos_iff.mpr (fun hc => by rw [hc] at hint; simp at hint)
  have : (trackInterior (expandTracks ι T Q₁)).length = (expandTracks ι T Q₁).length - 2 :=
    length_interior _
  omega

/-- Two tracks between the same endpoints that meet only at those endpoints share no edge when one
of them has at least three vertices. -/
private theorem trackEdges_disjoint_of_meet_only_ends {t L : List W} {b₁ b₂ : W}
    (htf : IsTrackFrom H t b₁ b₂) (hLf : IsTrackFrom H L b₁ b₂) (hL3 : 3 ≤ L.length)
    (hmeet : ∀ y : W, y ∈ t → y ∈ L → y = b₁ ∨ y = b₂) :
    ∀ e ∈ trackEdges L, e ∉ trackEdges t := by
  intro e he hcon
  obtain ⟨i, hi, rfl⟩ := hcon
  have hmL := mem_of_mem_trackEdges he
  have hne : t[i]'(by omega) ≠ t[i + 1]'hi := fun hc => by
    have := (List.Nodup.getElem_inj_iff htf.nodup).mp hc; omega
  have hEe : s(t[i]'(by omega), t[i + 1]'hi) = s(b₁, b₂) := by
    rcases hmeet _ (List.getElem_mem _) hmL.1 with h1 | h1 <;>
      rcases hmeet _ (List.getElem_mem _) hmL.2 with h2' | h2'
    · exact absurd (h1.trans h2'.symm) hne
    · rw [h1, h2']
    · rw [h1, h2']; exact Sym2.eq_swap
    · exact absurd (h1.trans h2'.symm) hne
  have heL : s(b₁, b₂) ∈ trackEdges L := hEe ▸ he
  have hL2 : 2 ≤ L.length := by omega
  have hfl : firstTrackEdge L hL2 = lastTrackEdge L hL2 :=
    (edge_eq_firstTrackEdge hLf hL2 heL (Sym2.mem_mk_left _ _)).symm.trans
      (edge_eq_lastTrackEdge hLf hL2 heL (Sym2.mem_mk_right _ _))
  simp only [firstTrackEdge, lastTrackEdge] at hfl
  rcases Sym2.eq_iff.mp hfl with ⟨h1, -⟩ | ⟨h1, -⟩
  · have := (List.Nodup.getElem_inj_iff hLf.nodup).mp h1; omega
  · have := (List.Nodup.getElem_inj_iff hLf.nodup).mp h1; omega

/-- A branch of a subdivision of a 3-connected graph has a return track between its ends with at
least three vertices and no edge in common with the branch. -/
private theorem exists_return_track' [Finite U] [Finite W]
    (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    (t : List W) (b₁ b₂ : W) (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (ht : IsBranch H t) (htf : IsTrackFrom H t b₁ b₂) (h2 : 2 ≤ t.length) :
    ∃ LT : List W, IsTrackFrom H LT b₁ b₂ ∧ 3 ≤ LT.length ∧
      ∀ e ∈ trackEdges LT, e ∉ trackEdges t := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, T, hι, htrackT, hlenT, hrev, hdisjT, hnew, hcover, hedges⟩ := hsub
  have hS : SubdivWitness J H ι T := ⟨hι, htrackT, hlenT, hrev, hdisjT, hnew⟩
  obtain ⟨u, v, huv, hub, hvb, htT⟩ :=
    branch_eq_oriented_track hJ hι htrackT hlenT hrev hdisjT hnew hcover hedges
      hb₁ hb₂ ht htf h2
  have hdu : 3 ≤ (J.neighborSet u).ncard := three_le_degree_of_three_connected J hJ u
  obtain ⟨x₁, hx₁⟩ : (J.neighborSet u \ ({v} : Set U)).Nonempty := by
    rw [Set.sdiff_nonempty]
    intro hcon
    have hle := Set.ncard_le_ncard hcon (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨x₂, hx₂⟩ : (J.neighborSet u \ ({v, x₁} : Set U)).Nonempty := by
    rw [Set.sdiff_nonempty]
    intro hcon
    have hle := Set.ncard_le_ncard hcon (Set.toFinite _)
    have hpair := Set.ncard_pair (fun hc => hx₁.2 (by rw [hc]; rfl) : v ≠ x₁)
    omega
  have hx₁v : x₁ ≠ v := fun hc => hx₁.2 (by rw [hc]; rfl)
  have hx₂v : x₂ ≠ v := fun hc => hx₂.2 (Or.inl hc)
  have hx₁₂ : x₁ ≠ x₂ := fun hc => hx₂.2 (Or.inr (by rw [← hc]; rfl))
  obtain ⟨-, Q₁, -, -, hQ₁, -, -, -, -, -, hfirst₁, -⟩ :=
    exists_three_tracks_of_adj J hJ u v huv (s(u, x₁)) (s(u, x₂)) hx₁.1 hx₂.1
      (by simp) (by simp) (fun hc => hx₁v (Sym2.congr_right.mp hc))
      (fun hc => hx₂v (Sym2.congr_right.mp hc)) (fun hc => hx₁₂ (Sym2.congr_right.mp hc))
  obtain ⟨w₁, rest₁, hQ₁shape, hw₁⟩ := hfirst₁
  have hw₁x : w₁ = x₁ := Sym2.congr_right.mp hw₁
  subst hw₁x
  have hQ₁two : 2 ≤ Q₁.length := by rw [hQ₁shape]; simp
  have havoid : s(u, v) ∉ trackEdges Q₁ := by
    intro he
    have heq := edge_eq_firstTrackEdge hQ₁ hQ₁two he (by simp)
    have hfst : firstTrackEdge Q₁ hQ₁two = s(u, w₁) := by simp [firstTrackEdge, hQ₁shape]
    exact hx₁v (Sym2.congr_right.mp (heq.trans hfst)).symm
  have hQ₁chain : List.IsChain J.Adj Q₁ := List.isChain_iff_getElem.mpr hQ₁.adj
  have hLTfrom : IsTrackFrom H (expandTracks ι T Q₁) b₁ b₂ := by
    simpa [hub, hvb] using expandTracks_isTrackFrom hS hQ₁
  have hL3 : 3 ≤ (expandTracks ι T Q₁).length :=
    three_le_expandTracks_length hS hub hvb hQ₁ hQ₁chain (by rw [hQ₁shape]; simp) hx₁.1.ne' hx₁v
  have hbase : IsTrackFrom J [u, v] u v := by
    refine ⟨⟨by simp, by simp [huv.ne], ?_⟩, rfl, rfl⟩
    intro i hi
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0
    simpa using huv
  have hExpandBase : expandTracks ι T [u, v] = t := by
    have hEq := expandTracks_cons_cons_full hS u v [] huv (by simp)
    exact (by simpa using hEq : expandTracks ι T [u, v] = T u v).trans htT.symm
  have hmeet := expandTracks_meet_only_ends hS hbase hQ₁ (fun y hy _ => by simpa using hy)
    (Or.inr havoid)
  refine ⟨expandTracks ι T Q₁, hLTfrom, hL3,
    trackEdges_disjoint_of_meet_only_ends htf hLTfrom hL3 fun y hy hy' => ?_⟩
  simpa [hub, hvb] using hmeet y (by rw [hExpandBase]; exact hy) hy'

/-- A vertex on the rung of a track lies in the first end clique precisely when it is the first
vertex of the rung. -/
private theorem mem_nset_left_iff_firstRungVertex {V : Type*} {G : SimpleGraph V}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K) {LT : List W} {b₁ b₂ : W}
    (hLTfrom : IsTrackFrom H LT b₁ b₂) (hLT2 : 2 ≤ LT.length)
    {w : V} (hw : w ∈ trackRung φ LT hLTfrom.isTrackList) :
    w ∈ NSet G H K φ b₁ ↔ w = firstRungVertex φ LT hLTfrom.isTrackList hLT2 := by
  obtain ⟨e, he, heLT, hwe⟩ := (mem_trackRung_iff φ hLTfrom.isTrackList).mp hw
  constructor
  · rintro ⟨g, hg, hgb, hwg⟩
    have hef : e = g := appearance_image_injective φ he hg (hwe ▸ hwg)
    have hfe := edge_eq_firstTrackEdge hLTfrom hLT2 heLT (hef ▸ hgb.2)
    rw [hwe]
    simp only [firstRungVertex]
    exact congrArg (fun y : H.edgeSet => (φ y : V)) (Subtype.ext hfe)
  · rintro rfl
    exact ⟨firstTrackEdge LT hLT2, firstTrackEdge_mem hLTfrom.isTrackList hLT2,
      ⟨firstTrackEdge_mem hLTfrom.isTrackList hLT2, firstTrackEdge_contains hLTfrom hLT2⟩, rfl⟩

/-- A vertex on the rung of a track lies in the second end clique precisely when it is the last
vertex of the rung. -/
private theorem mem_nset_right_iff_lastRungVertex {V : Type*} {G : SimpleGraph V}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K) {LT : List W} {b₁ b₂ : W}
    (hLTfrom : IsTrackFrom H LT b₁ b₂) (hLT2 : 2 ≤ LT.length)
    {w : V} (hw : w ∈ trackRung φ LT hLTfrom.isTrackList) :
    w ∈ NSet G H K φ b₂ ↔ w = lastRungVertex φ LT hLTfrom.isTrackList hLT2 := by
  obtain ⟨e, he, heLT, hwe⟩ := (mem_trackRung_iff φ hLTfrom.isTrackList).mp hw
  constructor
  · rintro ⟨g, hg, hgb, hwg⟩
    have hef : e = g := appearance_image_injective φ he hg (hwe ▸ hwg)
    have hle := edge_eq_lastTrackEdge hLTfrom hLT2 heLT (hef ▸ hgb.2)
    rw [hwe]
    simp only [lastRungVertex]
    exact congrArg (fun y : H.edgeSet => (φ y : V)) (Subtype.ext hle)
  · rintro rfl
    exact ⟨lastTrackEdge LT hLT2, lastTrackEdge_mem hLTfrom.isTrackList hLT2,
      ⟨lastTrackEdge_mem hLTfrom.isTrackList hLT2, lastTrackEdge_contains hLTfrom hLT2⟩, rfl⟩

/-- A path with distinct endpoints has at least two vertices. -/
private theorem two_le_length_of_ne_ends {V : Type*} {G : SimpleGraph V}
    {R' : List V} {r₁' r₂' : V} (hR' : IsPathFrom G R' r₁' r₂') (hne : r₁' ≠ r₂') :
    2 ≤ R'.length := by
  rcases Nat.lt_or_ge R'.length 2 with hlt | hge
  · exfalso
    have h1 : R'.length = 1 := by have := path_length_pos hR'.isPathList; omega
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp h1
    rw [hw] at hR'
    have e1 : w = r₁' := by simpa using hR'.head?_eq
    have e2 : w = r₂' := by simpa using hR'.getLast?_eq
    exact hne (e1.symm.trans e2)
  · exact hge

/-- A path that replaces the rung of a branch has the same parity as that rung. A return track gives
a rung that, with the path, forms a hole, which is even in a Berge graph. -/
theorem parity_from_return_track {V : Type*} [Finite V] [Finite U] [Finite W]
    (G : SimpleGraph V) (hG : IsBerge G) (hJ : IsKConnected J 3)
    (K : Set V) (φ : H.lineGraph ≃g G.induce K) (happ : IsAppearance G J H K)
    (t : List W) (b₁ b₂ : W) (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (ht : IsBranch H t) (htf : IsTrackFrom H t b₁ b₂) (h2 : 2 ≤ t.length)
    (r₁ r₂ : V)
    (hr₁ : NSet G H K φ b₁ ∩ {x : V | x ∈ trackRung φ t ht.1} = {r₁})
    (hr₂ : NSet G H K φ b₂ ∩ {x : V | x ∈ trackRung φ t ht.1} = {r₂})
    (R' : List V) (r₁' r₂' : V) (hR' : IsPathFrom G R' r₁' r₂') (hne : r₁' ≠ r₂')
    (hdisj : ∀ x ∈ R', x ∈ K → x ∈ trackRung φ t ht.1)
    (hboundary : ∀ x ∈ R', ∀ y ∈ K, y ∉ trackRung φ t ht.1 →
      (G.Adj x y ↔ (x = r₁' ∧ y ∈ NSet G H K φ b₁ \ {r₁}) ∨
        (x = r₂' ∧ y ∈ NSet G H K φ b₂ \ {r₂}))) :
    Even (pathLength R') ↔ Even (pathLength (trackRung φ t ht.1)) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  obtain ⟨LT, hLTfrom, hLT3, hLTdisj⟩ :=
    exists_return_track' hJ happ.isBipartiteSubdivision.1 t b₁ b₂ hb₁ hb₂ ht htf h2
  have hLT2 : 2 ≤ LT.length := by omega
  have hLTlen : 2 ≤ trackLength LT := by simp only [trackLength]; omega
  have hclen : 1 ≤ trackLength t := by simp only [trackLength]; omega
  have hfirst : firstRungVertex φ t ht.1 h2 = r₁ := by
    have hmem : firstRungVertex φ t ht.1 h2 ∈
        NSet G H K φ b₁ ∩ {v : V | v ∈ trackRung φ t ht.1} :=
      ⟨(mem_nset_left_iff_firstRungVertex φ htf h2 (firstRungVertex_mem φ ht.1 h2)).2 rfl,
        firstRungVertex_mem φ ht.1 h2⟩
    rwa [hr₁] at hmem
  have hlast : lastRungVertex φ t ht.1 h2 = r₂ := by
    have hmem : lastRungVertex φ t ht.1 h2 ∈
        NSet G H K φ b₂ ∩ {v : V | v ∈ trackRung φ t ht.1} :=
      ⟨(mem_nset_right_iff_lastRungVertex φ htf h2 (lastRungVertex_mem φ ht.1 h2)).2 rfl,
        lastRungVertex_mem φ ht.1 h2⟩
    rwa [hr₂] at hmem
  have hLQQ : ∀ w ∈ trackRung φ LT hLTfrom.isTrackList, w ∉ trackRung φ t ht.1 := by
    intro w hw hwQ
    obtain ⟨e, he, heLT, hwe⟩ := (mem_trackRung_iff φ hLTfrom.isTrackList).mp hw
    obtain ⟨f, hf, hft, hwf⟩ := (mem_trackRung_iff φ ht.1).mp hwQ
    exact hLTdisj e heLT ((appearance_image_injective φ he hf (hwe ▸ hwf)) ▸ hft)
  have hLQK := trackRung_subset_K φ LT hLTfrom.isTrackList
  have hℓ₁ := fun (w : V) (hw : w ∈ trackRung φ LT hLTfrom.isTrackList) =>
    mem_nset_left_iff_firstRungVertex φ hLTfrom hLT2 hw
  have hℓ₂ := fun (w : V) (hw : w ∈ trackRung φ LT hLTfrom.isTrackList) =>
    mem_nset_right_iff_lastRungVertex φ hLTfrom hLT2 hw
  have hLQfrom := trackRung_isPathFrom_ends φ hLTfrom hLT2
  have hℓ₁r : firstRungVertex φ LT hLTfrom.isTrackList hLT2 ≠ r₁ := by
    rw [← hfirst]
    intro hc
    exact hLTdisj (firstTrackEdge LT hLT2) (firstTrackEdge_mem_trackEdges hLT2)
      ((appearance_image_injective φ (firstTrackEdge_mem hLTfrom.isTrackList hLT2)
        (firstTrackEdge_mem ht.1 h2) hc) ▸ firstTrackEdge_mem_trackEdges h2)
  have hℓ₂r : lastRungVertex φ LT hLTfrom.isTrackList hLT2 ≠ r₂ := by
    rw [← hlast]
    intro hc
    exact hLTdisj (lastTrackEdge LT hLT2) (lastTrackEdge_mem_trackEdges hLT2)
      ((appearance_image_injective φ (lastTrackEdge_mem hLTfrom.isTrackList hLT2)
        (lastTrackEdge_mem ht.1 h2) hc) ▸ lastTrackEdge_mem_trackEdges h2)
  have hR'2 : 2 ≤ R'.length := two_le_length_of_ne_ends hR' hne
  have hLQlen : (trackRung φ LT hLTfrom.isTrackList).length = trackLength LT :=
    trackRung_length φ LT hLTfrom.isTrackList
  have hhole : IsHoleList G (R' ++ (trackRung φ LT hLTfrom.isTrackList).reverse) := by
    refine glue_hole hR' (isPathFrom_reverse hLQfrom) ?_ ?_
      (by simp only [List.length_reverse, hLQlen]; omega)
    · intro w hw hcon
      have hwLQ := List.mem_reverse.mp hcon
      exact hLQQ w hwLQ (hdisj w hw (hLQK w hwLQ))
    · intro w hw y hy
      have hyLQ := List.mem_reverse.mp hy
      rw [hboundary w hw y (hLQK y hyLQ) (hLQQ y hyLQ)]
      constructor
      · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
        · exact Or.inr ⟨h1, (hℓ₁ y hyLQ).mp h2'.1⟩
        · exact Or.inl ⟨h1, (hℓ₂ y hyLQ).mp h2'.1⟩
      · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
        · exact Or.inr ⟨h1, (hℓ₂ y hyLQ).mpr h2', by rw [h2']; exact hℓ₂r⟩
        · exact Or.inl ⟨h1, (hℓ₁ y hyLQ).mpr h2', by rw [h2']; exact hℓ₁r⟩
  have heven := hG.even_of_isHoleList hhole
  simp only [holeLength, List.length_append, List.length_reverse, hLQlen] at heven
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite happ.isBipartiteSubdivision.2
  have hpar : Even (trackLength LT) ↔ Even (trackLength t) :=
    (even_trackLength_iff col hLTfrom).trans (even_trackLength_iff col htf).symm
  rw [trackRung_pathLength φ t ht.1]
  have hA : (R'.length + trackLength LT) % 2 = 0 := by rwa [Nat.even_iff] at heven
  have hB : trackLength LT % 2 = trackLength t % 2 := by
    rcases Nat.even_or_odd (trackLength LT) with hpe | hpo
    · have hpe' := hpar.mp hpe; rw [Nat.even_iff] at hpe hpe'; omega
    · have hpo' : ¬ Even (trackLength t) := fun hc => (Nat.not_even_iff_odd.mpr hpo) (hpar.mpr hc)
      rw [Nat.odd_iff] at hpo; rw [Nat.not_even_iff_odd, Nat.odd_iff] at hpo'; omega
  simp only [Nat.even_iff, pathLength]
  omega

end PaperLib.PerfectGraph
