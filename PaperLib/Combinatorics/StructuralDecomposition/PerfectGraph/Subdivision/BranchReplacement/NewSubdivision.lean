/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.BranchDeletion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.ResidualAppearance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchCriterion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchInterior
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchReplacement.Degrees
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The new graph is a bipartite subdivision

Replace a branch `q` of `H` from `b₁` to `b₂` by a new track `q'` between the same ends, where `H`
is a subdivision of a 3-connected graph `J`. This file shows that the new graph is again a
subdivision of `J`, that it is bipartite when `H` is and `q'` has the parity of `q`, that `q'` is a
branch, and that every other branch of `H` is carried to a branch of the new graph.

## Main results

* `subdivision_of_replacement`: a subdivision
* `bipartite_of_replacement`: bipartite
* `isBranch_new`: the new branch
* `branch_survives`: the other branches

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W Z : Type*}

/-- Mapping a track avoiding the deleted branch's interior and edges yields a track in `D`. -/
private lemma isTrackFrom_map_rho {H : SimpleGraph W} {D : SimpleGraph Z}
    {q t : List W} {x y : W} {ρ : W → Z}
    (ht : IsTrackFrom H t x y)
    (hρinj : ∀ u v : W, u ∉ trackInterior q → v ∉ trackInterior q → ρ u = ρ v → u = v)
    (holdAdj : ∀ u v : W, H.Adj u v → s(u, v) ∉ trackEdges q → D.Adj (ρ u) (ρ v))
    (hmemq : ∀ w ∈ t, w ∉ trackInterior q)
    (hedgeq : ∀ e ∈ trackEdges t, e ∉ trackEdges q) :
    IsTrackFrom D (t.map ρ) (ρ x) (ρ y) := by
  obtain ⟨⟨hneT, hndT, hadjT⟩, hhdT, hltT⟩ := ht
  refine ⟨⟨fun hn => hneT (List.map_eq_nil_iff.mp hn),
    hndT.map_on (fun u hu v hv => hρinj u v (hmemq u hu) (hmemq v hv)), ?_⟩,
    by simp only [List.head?_map, hhdT, Option.map_some],
    by simp only [List.getLast?_map, hltT, Option.map_some]⟩
  intro i hi
  have hi' : i + 1 < t.length := by simpa using hi
  simp only [List.getElem_map]
  exact holdAdj _ _ (hadjT i hi') (hedgeq _ ⟨i, hi', rfl⟩)

/-- The edge set of `D` equals the union of the track edge sets of the replacement tracks `R`. -/
private lemma replTrack_edgeSet_eq {J : SimpleGraph U} {H : SimpleGraph W} {D : SimpleGraph Z}
    {T : U → U → List W} {R : U → U → List Z} {q : List W} {b₁ b₂ : W}
    {hb₁ : b₁ ∉ trackInterior q} {hb₂ : b₂ ∉ trackInterior q}
    {q' : List Z} {rho : resVerts q → Z} {ρ : W → Z} {a b : U}
    (hab : J.Adj a b) (hedges : H.edgeSet = ⋃ u, ⋃ v, ⋃ (_ : J.Adj u v), trackEdges (T u v))
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    (hρe : ∀ (w : W) (h : w ∉ trackInterior q), ρ w = rho ⟨w, h⟩)
    (hmemq : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → ∀ w ∈ T u v, w ∉ trackInterior q)
    (hedgeq : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → ∀ e ∈ trackEdges (T u v), e ∉ trackEdges q)
    (hR : R a b = q')
    (hRo : ∀ u v : U, s(u, v) ≠ s(a, b) → R u v = (T u v).map ρ)
    (hRab_edges : ∀ u v : U, s(u, v) = s(a, b) → trackEdges (R u v) = trackEdges q')
    (hTab_edges : ∀ u v : U, J.Adj u v → s(u, v) = s(a, b) → trackEdges (T u v) = trackEdges q) :
    D.edgeSet = ⋃ u, ⋃ v, ⋃ (_ : J.Adj u v), trackEdges (R u v) := by
  have hmapcomp : ∀ f : Sym2 (resVerts q),
      Sym2.map ρ (Sym2.map Subtype.val f) = Sym2.map rho f := fun f => by
    induction f using Sym2.ind with
    | _ x y => simp only [Sym2.map_mk]; rw [hρe x.val x.2, hρe y.val y.2]
  ext e
  rw [hext.edges]
  simp only [Set.mem_union, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro (⟨f, hf, rfl⟩ | he)
    · obtain ⟨hf1, hf2⟩ := (mem_resGraph_edgeSet f).mp hf
      rw [hedges] at hf1
      simp only [Set.mem_iUnion] at hf1
      obtain ⟨u, v, huv, hf1⟩ := hf1
      have h : s(u, v) ≠ s(a, b) := fun hc => hf2 (hTab_edges u v huv hc ▸ hf1)
      refine ⟨u, v, huv, ?_⟩
      rw [hRo u v h, trackEdges_map]
      exact ⟨_, hf1, hmapcomp f⟩
    · exact ⟨a, b, hab, by rw [hR]; exact he⟩
  · rintro ⟨u, v, huv, he⟩
    by_cases h : s(u, v) = s(a, b)
    · exact Or.inr (hRab_edges u v h ▸ he)
    · rw [hRo u v h, trackEdges_map] at he
      obtain ⟨g, hg, rfl⟩ := he
      obtain ⟨f, hf⟩ := exists_sym2_lift g
        (fun w hw => hmemq u v huv h w (mem_list_of_mem_trackEdges hg hw))
      refine Or.inl ⟨f, (mem_resGraph_edgeSet f).mpr ⟨?_, ?_⟩, by rw [← hmapcomp f, hf]⟩
      · rw [hf, hedges]
        exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨huv, hg⟩⟩⟩
      · rw [hf]; exact hedgeq u v huv h g hg

/-- Interiors of the replacement tracks `R` are pairwise disjoint from other tracks and from all
branch-vertices. -/
private lemma replTrack_interior_disjoint {J : SimpleGraph U} {H : SimpleGraph W}
    {D : SimpleGraph Z} {ι : U → W} {T : U → U → List W} {R : U → U → List Z}
    {q : List W} {b₁ b₂ : W} {hb₁ : b₁ ∉ trackInterior q} {hb₂ : b₂ ∉ trackInterior q}
    {q' : List Z} {rho : resVerts q → Z} {ρ : W → Z} {a b : U}
    (hb1eq : b₁ = ι a) (hb2eq : b₂ = ι b)
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    (hdisj : ∀ u v u' v', J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew0 : ∀ u v, J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hρe : ∀ (w : W) (h : w ∉ trackInterior q), ρ w = rho ⟨w, h⟩)
    (hρinj : ∀ x y : W, x ∉ trackInterior q → y ∉ trackInterior q → ρ x = ρ y → x = y)
    (hnotint : ∀ u : U, ι u ∉ trackInterior q)
    (hmemq : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → ∀ w ∈ T u v, w ∉ trackInterior q)
    (hRo : ∀ u v : U, s(u, v) ≠ s(a, b) → R u v = (T u v).map ρ)
    (hRab_int : ∀ u v : U, s(u, v) = s(a, b) → ∀ z ∈ trackInterior (R u v), z ∈ trackInterior q')
    (hRab_mem : ∀ u v : U, s(u, v) = s(a, b) → ∀ z ∈ R u v, z ∈ q')
    (hρdef : ∀ w, ρ w = rho (resEmb q b₁ hb₁ w)) :
    (∀ u v u' v', J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ z ∈ trackInterior (R u v), z ∉ R u' v') ∧
    (∀ u v, J.Adj u v → ∀ z ∈ trackInterior (R u v), z ∉ Set.range (fun u => ρ (ι u))) := by
  have hoff : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → ∀ w ∈ trackInterior (T u v),
      ρ w ∉ q' := by
    intro u v huv hne w hw
    have hwq : w ∉ trackInterior q :=
      hmemq u v huv hne w (List.tail_subset _ (List.dropLast_subset _ hw))
    rw [hρe w hwq]
    refine rho_notMem_track (w₀ := ⟨w, hwq⟩) hext (fun h => ?_) (fun h => ?_)
    · exact hnew0 u v huv w hw ⟨a, by rw [← hb1eq]; exact (Subtype.ext_iff.mp h).symm⟩
    · exact hnew0 u v huv w hw ⟨b, by rw [← hb2eq]; exact (Subtype.ext_iff.mp h).symm⟩
  constructor
  · intro u v u' v' huv hu'v' hne z hz hz'
    by_cases h : s(u, v) = s(a, b)
    · have h' : s(u', v') ≠ s(a, b) := fun hc => hne (h.trans hc.symm)
      rw [hRo u' v' h'] at hz'
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hz'
      exact hext.newInterior z (hRab_int u v h z hz) ⟨resEmb q b₁ hb₁ w, (hρdef w).symm.trans hw⟩
    · rw [hRo u v h, trackInterior_map] at hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have hwq : w ∉ trackInterior q :=
        hmemq u v huv h w (List.tail_subset _ (List.dropLast_subset _ hw))
      by_cases h' : s(u', v') = s(a, b)
      · exact hoff u v huv h w hw (hRab_mem u' v' h' _ hz')
      · rw [hRo u' v' h'] at hz'
        obtain ⟨w', hw', he⟩ := List.mem_map.mp hz'
        exact hdisj u v u' v' huv hu'v' hne w hw
          ((hρinj _ _ hwq (hmemq u' v' hu'v' h' w' hw') he.symm) ▸ hw')
  · intro u v huv z hz ⟨u', hu'⟩
    by_cases h : s(u, v) = s(a, b)
    · exact hext.newInterior z (hRab_int u v h z hz)
        ⟨resEmb q b₁ hb₁ (ι u'), (hρdef (ι u')).symm.trans hu'⟩
    · rw [hRo u v h, trackInterior_map] at hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      have hwq : w ∉ trackInterior q :=
        hmemq u v huv h w (List.tail_subset _ (List.dropLast_subset _ hw))
      exact hnew0 u v huv w hw ⟨u', hρinj _ _ (hnotint u') hwq hu'⟩

/-- Every vertex of the replacement graph `D` is either a mapped branch-vertex or lies in the
interior of one of the replacement tracks `R u v`. -/
private theorem replTrack_cover
    {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
    {q : List W} {b₁ b₂ : W} {hb₁ : b₁ ∉ trackInterior q} {hb₂ : b₂ ∉ trackInterior q}
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z} {ρ : W → Z} {R : U → U → List Z}
    {a b : U} (hab : J.Adj a b)
    (hcover : ∀ w : W, (∃ u : U, w = ι u) ∨ ∃ u v : U, J.Adj u v ∧ w ∈ trackInterior (T u v))
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    (hρe : ∀ (w : W) (h : w ∉ trackInterior q), ρ w = rho ⟨w, h⟩)
    (hR : R a b = q') (hRo : ∀ u v : U, s(u, v) ≠ s(a, b) → R u v = (T u v).map ρ)
    (hTab_int : ∀ u v : U, J.Adj u v → s(u, v) = s(a, b) →
      ∀ w ∈ trackInterior (T u v), w ∈ trackInterior q) :
    ∀ z : Z, (∃ u : U, z = ρ (ι u)) ∨ ∃ u v : U, J.Adj u v ∧ z ∈ trackInterior (R u v) := by
  intro z
  rcases hext.cover z with ⟨w₀, rfl⟩ | hz
  · have hz : rho w₀ = ρ (w₀ : W) := (hρe (w₀ : W) w₀.2).symm
    rcases hcover (w₀ : W) with ⟨u, hu⟩ | ⟨u, v, huv, hw⟩
    · exact Or.inl ⟨u, by rw [hz, hu]⟩
    · by_cases h : s(u, v) = s(a, b)
      · exact absurd (hTab_int u v huv h _ hw) w₀.2
      · refine Or.inr ⟨u, v, huv, ?_⟩
        rw [hRo u v h, trackInterior_map, hz]; exact List.mem_map.mpr ⟨(w₀ : W), hw, rfl⟩
  · exact Or.inr ⟨a, b, hab, by rw [hR]; exact hz⟩

/-- Replacing a branch of a subdivision `H` of a 3-connected graph `J` by a new track between the
same ends gives a subdivision of `J`. The new track takes the place of the old one in the list of
subdividing tracks, and every other track is carried over. -/
theorem subdivision_of_replacement [Finite U] [Finite W]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q') :
    IsSubdivision J D := by
  have := Fintype.ofFinite U; have := Fintype.ofFinite W
  classical
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisj, hnew0, hcover, hedges⟩ := id hsub
  have hdeg := three_le_degree_of_three_connected J hJ
  have hends := branchEnds_mem_branchVertices J hJ H hsub q b₁ b₂ hq hqf
    (by simp only [trackLength]; omega)
  obtain ⟨a, b, hab, hEq, hb1eq, hb2eq⟩ : ∃ a b : U,
      J.Adj a b ∧ trackEdges q = trackEdges (T a b) ∧ b₁ = ι a ∧ b₂ = ι b := by
    obtain ⟨a, b, hab, hE, h | h⟩ := exists_trackEdges_eq_and_ends
      hι htrack hlenT hrev hdisj hnew0 hcover hedges hdeg hq hq2 hqf hends.1 hends.2
    · exact ⟨a, b, hab, hE, h.1, h.2⟩
    · exact ⟨b, a, hab.symm, by rw [hrev a b hab, trackEdges_reverse]; exact hE, h.1, h.2⟩
  have hqT : q = T a b :=
    eq_of_trackEdges_subset hqf (by rw [hb1eq, hb2eq]; exact htrack a b hab) (le_of_eq hEq)
  set ρ : W → Z := fun w => rho (resEmb q b₁ hb₁ w) with hρdef
  have hρe : ∀ (w : W) (h : w ∉ trackInterior q), ρ w = rho ⟨w, h⟩ :=
    fun w h => by simp only [hρdef, resEmb_of_notMem q b₁ hb₁ h]
  have hρinj : ∀ x y : W, x ∉ trackInterior q → y ∉ trackInterior q → ρ x = ρ y → x = y := by
    intro x y hx hy hxy; rw [hρe x hx, hρe y hy] at hxy; exact Subtype.ext_iff.mp (hext.inj hxy)
  have hnotint : ∀ u : U, ι u ∉ trackInterior q := fun u h =>
    hq.2.1 _ h (range_subset_branchVertices hι htrack hlenT hdisj hnew0 hdeg ⟨u, rfl⟩)
  have hclosed := edges_off_branch_avoid_interior hJ hsub hq hq2
  have holdAdj : ∀ x y : W, H.Adj x y → s(x, y) ∉ trackEdges q → D.Adj (ρ x) (ρ y) := by
    intro x y hxy hne
    rw [hρe x (hclosed _ hxy hne x (by simp)), hρe y (hclosed _ hxy hne y (by simp))]
    exact hext.oldAdj _ _ ⟨hxy, hne⟩
  have hmemq : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) → ∀ w ∈ T u v, w ∉ trackInterior q :=
    fun u v huv hne w hw hwi => hdisj a b u v hab huv (Ne.symm hne) w (hqT ▸ hwi) hw
  have hedgeq : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(a, b) →
      ∀ e ∈ trackEdges (T u v), e ∉ trackEdges q :=
    fun u v huv hne e he hq' =>
      hne (trackEdges_disjoint hι htrack hlenT hdisj u v a b huv hab e he (hqT ▸ hq'))
  set R : U → U → List Z := fun u v =>
    if u = a ∧ v = b then q' else if u = b ∧ v = a then q'.reverse else (T u v).map ρ with hRdef
  have hR : R a b = q' := by simp [hRdef]
  have hRr : R b a = q'.reverse := by simp [hRdef, hab.ne, hab.ne.symm]
  have hRo : ∀ u v : U, s(u, v) ≠ s(a, b) → R u v = (T u v).map ρ := by
    intro u v hne
    have h1 : ¬ (u = a ∧ v = b) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    have h2 : ¬ (u = b ∧ v = a) := by rintro ⟨rfl, rfl⟩; exact hne Sym2.eq_swap
    simp [hRdef, h1, h2]
  have hRab_int : ∀ u v : U, s(u, v) = s(a, b) → ∀ z ∈ trackInterior (R u v),
      z ∈ trackInterior q' := fun u v h z hz => by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [hR] at hz
    · rw [hRr, trackInterior_reverse, List.mem_reverse] at hz; exact hz
  have hRab_mem : ∀ u v : U, s(u, v) = s(a, b) → ∀ z ∈ R u v, z ∈ q' := fun u v h z hz => by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [hR] at hz
    · rw [hRr, List.mem_reverse] at hz; exact hz
  have hRab_edges : ∀ u v : U, s(u, v) = s(a, b) → trackEdges (R u v) = trackEdges q' := by
    intro u v h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hR]
    · rw [hRr, trackEdges_reverse]
  have hTab_int : ∀ u v : U, J.Adj u v → s(u, v) = s(a, b) →
      ∀ w ∈ trackInterior (T u v), w ∈ trackInterior q := fun u v huv h w hw => by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hqT]; exact hw
    · rw [hrev v u huv.symm, trackInterior_reverse, List.mem_reverse] at hw; rw [hqT]; exact hw
  have hTab_edges : ∀ u v : U, J.Adj u v → s(u, v) = s(a, b) →
      trackEdges (T u v) = trackEdges q := fun u v huv h => by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hqT]
    · rw [hrev v u huv.symm, trackEdges_reverse, hqT]
  have htrack_ab : IsTrackFrom D q' (ρ (ι a)) (ρ (ι b)) := by
    rw [← hb1eq, ← hb2eq, hρe b₁ hb₁, hρe b₂ hb₂]; exact hext.track
  obtain ⟨hRdisj, hRnew⟩ := replTrack_interior_disjoint hb1eq hb2eq hext hdisj hnew0 hρe hρinj
    hnotint hmemq hRo hRab_int hRab_mem (fun _ => rfl)
  refine ⟨fun u => ρ (ι u), R, fun u v h => hι (hρinj _ _ (hnotint u) (hnotint v) h), ?_, ?_, ?_,
    hRdisj, hRnew, replTrack_cover hab hcover hext hρe hR hRo hTab_int,
    replTrack_edgeSet_eq hab hedges hext hρe hmemq hedgeq hR hRo hRab_edges hTab_edges⟩
  · intro u v huv
    by_cases h : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hR]; exact htrack_ab
      · rw [hRr]; exact isTrackFrom_reverse htrack_ab
    · rw [hRo u v h]
      exact isTrackFrom_map_rho (htrack u v huv) hρinj holdAdj (hmemq u v huv h) (hedgeq u v huv h)
  · intro u v huv
    by_cases h : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hR]; have := hext.length; simp only [trackLength]; omega
      · rw [hRr]; have := hext.length; simp only [trackLength, List.length_reverse]; omega
    · rw [hRo u v h]; simpa only [trackLength, List.length_map] using hlenT u v huv
  · intro u v huv
    by_cases h : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hR, hRr]
      · rw [hR, hRr, List.reverse_reverse]
    · have h' : s(v, u) ≠ s(a, b) := fun hc => h (Sym2.eq_swap.trans hc)
      rw [hRo u v h, hRo v u h', hrev u v huv, List.map_reverse]

/-- Alternate a two-colouring `j` steps from `x`. -/
private def altColor (x : Fin 2) (j : ℕ) : Fin 2 :=
  if j % 2 = 0 then x else if x = 0 then 1 else 0

/-- Adjacent indices get different values under `altColor`. -/
private lemma altColor_ne_succ (x : Fin 2) (j : ℕ) : altColor x j ≠ altColor x (j + 1) := by
  fin_cases x <;> rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [altColor, h, Nat.add_mod]

/-- Along any track of a 2-coloured graph, vertex colours alternate according to `altColor`. -/
private lemma color_along_track {H : SimpleGraph W} (C : H.Coloring (Fin 2))
    {t : List W} (ht : IsTrackList H t) :
    ∀ (j : ℕ) (hj : j < t.length), C (t[j]'hj) = altColor (C (t[0]'(by omega))) j := by
  have hne_swap : ∀ x y : Fin 2, x ≠ y → y = if x = 0 then 1 else 0 := by decide
  have hstep : ∀ (x : Fin 2) (j : ℕ),
      (if altColor x j = 0 then (1 : Fin 2) else 0) = altColor x (j + 1) := by
    intro x j
    fin_cases x <;> rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
      simp [altColor, h, Nat.add_mod]
  intro j
  induction j with
  | zero => intro hj; simp [altColor]
  | succ k ih =>
    intro hj
    have hk : k < t.length := by omega
    rw [hne_swap _ _ (C.valid (ht.adj k hj)), ih hk, hstep]

/-- If `H` is bipartite and the new track has the parity of the old branch, then the new graph is
bipartite. Colour the kept vertices as in `H` and colour the new track alternately from `b₁`. -/
theorem bipartite_of_replacement [Finite W] {H : SimpleGraph W}
    (hbip : H.IsBipartite)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    (hpar : Even (trackLength q') ↔ Even (trackLength q)) :
    D.IsBipartite := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨C⟩ := hbip
  have hlen' := hext.length
  obtain ⟨⟨-, hnd', -⟩, -, -⟩ := hext.track
  have hq0 : q[0]'(by omega) = b₁ := track_head hqf (by omega)
  have hqL : q[q.length - 1]'(by omega) = b₂ := by
    have h' := hqf.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  have hpar' : trackLength q' % 2 = trackLength q % 2 := by
    have h1 := hpar; simp only [Nat.even_iff] at h1; omega
  have hCb₂' : C b₂ = altColor (C b₁) (q'.length - 1) := by
    have h := color_along_track C hq.1 (q.length - 1) (by omega)
    rw [hqL, hq0] at h
    rw [h]; simp only [altColor]
    have : (q'.length - 1) % 2 = (q.length - 1) % 2 := by simpa only [trackLength] using hpar'
    rw [this]
  let col : Z → Fin 2 := fun z =>
    if h : ∃ w : resVerts q, rho w = z then C (Classical.choose h).val
    else altColor (C b₁) (q'.idxOf z)
  have hcol_rho : ∀ w : resVerts q, col (rho w) = C w.val := fun w => by
    have h : ∃ w' : resVerts q, rho w' = rho w := ⟨w, rfl⟩
    dsimp only [col]; rw [dite_eq_left h]
    exact congrArg C (congrArg Subtype.val (hext.inj (Classical.choose_spec h)))
  have hq'0 : q'[0]'(by omega) = rho ⟨b₁, hb₁⟩ := track_head hext.track (by omega)
  have hq'L : q'[q'.length - 1]'(by omega) = rho ⟨b₂, hb₂⟩ := by
    have h' := hext.track.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  have hcol_new : ∀ (j : ℕ) (hj : j < q'.length), col (q'[j]'hj) = altColor (C b₁) j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hq'0, hcol_rho]; simp [altColor]
    · rcases Nat.lt_or_ge j (q'.length - 1) with hlt | hge
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have hnr : ¬ ∃ w : resVerts q, rho w = q'[k + 1]'hj := fun ⟨w, hw⟩ =>
          hext.newInterior _ (mem_trackInterior_getElem q' k (by omega)) ⟨w, hw⟩
        dsimp only [col]; rw [dite_eq_right hnr, hnd'.idxOf_getElem (k + 1) hj]
      · have hjeq : j = q'.length - 1 := by omega
        subst hjeq; rw [hq'L, hcol_rho]; exact hCb₂'
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro a b hab
  have hedge : s(a, b) ∈ D.edgeSet := hab
  rw [hext.edges] at hedge
  rcases hedge with ⟨e₀, he₀, heq⟩ | ⟨j, hj, heq⟩
  · induction e₀ using Sym2.ind with
    | _ x y =>
      have hxy : (resGraph H q).Adj x y := he₀
      rcases Sym2.eq_iff.mp (heq : s(rho x, rho y) = s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, hcol_rho, hcol_rho]; exact C.valid hxy.1
      · rw [← h1, ← h2, hcol_rho, hcol_rho]; exact C.valid hxy.1.symm
  · rcases Sym2.eq_iff.mp (heq.symm : s(q'[j]'(by omega), q'[j + 1]'hj) = s(a, b)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hcol_new j (by omega), hcol_new (j + 1) hj]; exact altColor_ne_succ _ _
    · rw [← h1, ← h2, hcol_new j (by omega), hcol_new (j + 1) hj]; exact (altColor_ne_succ _ _).symm

/-- The first end of the deleted branch remains a branch-vertex in `D`. -/
private lemma branchVertex_first_end [Finite U] [Finite W]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    (hb₁v : b₁ ∈ branchVertices H) : rho ⟨b₁, hb₁⟩ ∈ branchVertices D := by
  have := Fintype.ofFinite U; have := Fintype.ofFinite W
  have hq'2 := hext.length
  obtain ⟨⟨-, hnd, hqadj⟩, -, -⟩ := id hq
  obtain ⟨⟨-, -, hq'adj⟩, -, -⟩ := hext.track
  have hclosed := edges_off_branch_avoid_interior hJ hsub hq hq2
  have hnadj := not_resGraph_adj_ends hJ hsub hq hqf hq2 hb₁ hb₂
  have hq0 : q[0]'(by omega) = b₁ := track_head hqf (by omega)
  have hq'0 : q'[0]'(by omega) = rho ⟨b₁, hb₁⟩ := track_head hext.track (by omega)
  have hq'L : q'[q'.length - 1]'(by omega) = rho ⟨b₂, hb₂⟩ := by
    have h' := hext.track.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  have huniq₁ : ∀ y : W, H.Adj b₁ y → s(b₁, y) ∈ trackEdges q → y = q[1]'(by omega) := by
    intro y _ ⟨i, hi, hie⟩
    rcases Sym2.eq_iff.mp hie with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have : (0 : ℕ) = i := hnd.getElem_inj_iff.mp (by rw [hq0]; exact h1); subst this; exact h2
    · have : (0 : ℕ) = i + 1 := hnd.getElem_inj_iff.mp (by rw [hq0]; exact h1); omega
  have hznot₁ : ∀ y₀ : resVerts q, (resGraph H q).Adj ⟨b₁, hb₁⟩ y₀ →
      rho y₀ ≠ q'[1]'(by omega) := by
    intro y₀ hy₀ hcon
    rcases Nat.lt_or_ge q'.length 3 with hlt | hge
    · have h1 : q'[1]'(by omega) = rho ⟨b₂, hb₂⟩ := by
        rw [getElem_eq_of_index_eq q' (by omega : (1 : ℕ) = q'.length - 1) (by omega) (by omega)]
        exact hq'L
      rw [h1] at hcon; rw [hext.inj hcon] at hy₀; exact hnadj hy₀
    · exact hext.newInterior _ (mem_trackInterior_getElem q' 0 (by omega)) ⟨y₀, hcon⟩
  exact branchVertex_end hext hclosed hb₁
    huniq₁ (hq'0 ▸ hq'adj 0 (by omega)) hznot₁ hb₁v

/-- The last end of the deleted branch remains a branch-vertex in `D`. -/
private lemma branchVertex_last_end [Finite U] [Finite W]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    (hb₂v : b₂ ∈ branchVertices H) : rho ⟨b₂, hb₂⟩ ∈ branchVertices D := by
  have := Fintype.ofFinite U; have := Fintype.ofFinite W
  have hq'2 := hext.length
  obtain ⟨⟨-, hnd, hqadj⟩, -, -⟩ := id hq
  obtain ⟨⟨-, -, hq'adj⟩, -, -⟩ := hext.track
  have hclosed := edges_off_branch_avoid_interior hJ hsub hq hq2
  have hnadj := not_resGraph_adj_ends hJ hsub hq hqf hq2 hb₁ hb₂
  have hqL : q[q.length - 1]'(by omega) = b₂ := by
    have h' := hqf.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  have hq'0 : q'[0]'(by omega) = rho ⟨b₁, hb₁⟩ := track_head hext.track (by omega)
  have hq'L : q'[q'.length - 1]'(by omega) = rho ⟨b₂, hb₂⟩ := by
    have h' := hext.track.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  have huniq₂ : ∀ y : W, H.Adj b₂ y → s(b₂, y) ∈ trackEdges q → y = q[q.length - 2]'(by omega) := by
    intro y _ ⟨i, hi, hie⟩
    rcases Sym2.eq_iff.mp hie with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have : q.length - 1 = i := hnd.getElem_inj_iff.mp (by rw [hqL]; exact h1); omega
    · have hidx : q.length - 1 = i + 1 := hnd.getElem_inj_iff.mp (by rw [hqL]; exact h1)
      rw [h2]; exact getElem_eq_of_index_eq q (by omega) (by omega) (by omega)
  have hd₂ : H.Adj b₂ (q[q.length - 2]'(by omega)) := by
    have := hqadj (q.length - 2) (by omega)
    rw [getElem_eq_of_index_eq q (by omega : q.length - 2 + 1 = q.length - 1) (by omega) (by omega),
      hqL] at this
    exact this.symm
  have hdq₂ : s(b₂, q[q.length - 2]'(by omega)) ∈ trackEdges q := by
    refine ⟨q.length - 2, by omega, ?_⟩
    rw [Sym2.eq_swap,
      getElem_eq_of_index_eq q (by omega : q.length - 2 + 1 = q.length - 1) (by omega) (by omega),
      hqL]
  have hznot₂ : ∀ y₀ : resVerts q, (resGraph H q).Adj ⟨b₂, hb₂⟩ y₀ →
      rho y₀ ≠ q'[q'.length - 2]'(by omega) := by
    intro y₀ hy₀ hcon
    rcases Nat.lt_or_ge q'.length 3 with hlt | hge
    · have h0 : q'[q'.length - 2]'(by omega) = rho ⟨b₁, hb₁⟩ := by
        rw [getElem_eq_of_index_eq q' (by omega : q'.length - 2 = 0) (by omega) (by omega)]
        exact hq'0
      rw [h0] at hcon; rw [hext.inj hcon] at hy₀; exact hnadj hy₀.symm
    · refine hext.newInterior _ ?_ ⟨y₀, hcon⟩
      have := mem_trackInterior_getElem q' (q'.length - 3) (by omega)
      rwa [getElem_eq_of_index_eq q'
        (by omega : q'.length - 3 + 1 = q'.length - 2) (by omega) (by omega)] at this
  have hzadj₂ : D.Adj (rho ⟨b₂, hb₂⟩) (q'[q'.length - 2]'(by omega)) := by
    have := hq'adj (q'.length - 2) (by omega)
    rw [getElem_eq_of_index_eq q'
      (by omega : q'.length - 2 + 1 = q'.length - 1) (by omega) (by omega), hq'L] at this
    exact this.symm
  exact branchVertex_end hext hclosed hb₂ huniq₂ hzadj₂ hznot₂ hb₂v

/-- The two ends of the deleted branch are still branch-vertices after the surgery: each of
them loses its neighbour on the old branch and gains one on the new one. -/
private theorem branchVertex_ends [Finite U] [Finite W]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q') :
    rho ⟨b₁, hb₁⟩ ∈ branchVertices D ∧ rho ⟨b₂, hb₂⟩ ∈ branchVertices D := by
  have := Fintype.ofFinite U; have := Fintype.ofFinite W
  have hends := branchEnds_mem_branchVertices J hJ H hsub q b₁ b₂ hq hqf
    (by simp only [trackLength]; omega)
  exact ⟨branchVertex_first_end hJ hsub hq hqf hq2 hb₁ hb₂ hext hends.1,
    branchVertex_last_end hJ hsub hq hqf hq2 hb₁ hb₂ hext hends.2⟩

/-- **Every branch-vertex of `H` outside the interior of the deleted branch is still a
branch-vertex.** -/
private theorem branchVertex_map [Finite U] [Finite W] [Finite Z]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    {w : W} (hw : w ∉ trackInterior q) (hwb : w ∈ branchVertices H) :
    rho ⟨w, hw⟩ ∈ branchVertices D := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  have hclosed :=
    edges_off_branch_avoid_interior
      hJ hsub hq hq2
  by_cases hw₁ : w = b₁
  · subst hw₁
    exact (branchVertex_ends hJ hsub hq hqf hq2 hw hb₂ hext).1
  · by_cases hw₂ : w = b₂
    · subst hw₂
      exact (branchVertex_ends hJ hsub hq hqf hq2 hb₁ hw hext).2
    · have hwq : w ∉ q := by
        intro hcon
        rcases mem_track_cases hqf hq2
            hcon with
          h | h | h
        · exact hw₁ h
        · exact hw₂ h
        · exact hw h
      have hnq' := rho_notMem_track
        (w₀ := ⟨w, hw⟩) hext
        (fun h => hw₁ (Subtype.ext_iff.mp h)) (fun h => hw₂ (Subtype.ext_iff.mp h))
      have hcard :=
          ncard_neighborSet_of_notMem
        hext hclosed hwq hw hnq'
      simp only [mem_branchVertices_iff] at hwb ⊢
      omega

/-- A vertex of `H` off the deleted branch that was not a branch-vertex does not become one. -/
private theorem not_branchVertex_map [Finite U] [Finite W] [Finite Z]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    {w : W} (hw : w ∉ trackInterior q) (hwq : w ∉ q) (hwb : w ∉ branchVertices H) :
    rho ⟨w, hw⟩ ∉ branchVertices D := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  have hclosed := edges_off_branch_avoid_interior hJ hsub hq hq2
  have hb₁q : b₁ ∈ q := List.mem_of_mem_head? hqf.2.1
  have hb₂q : b₂ ∈ q := List.mem_of_mem_getLast? hqf.2.2
  have hnq' := rho_notMem_track (w₀ := ⟨w, hw⟩) hext
    (fun h => hwq (by have heq : w = b₁ := Subtype.ext_iff.mp h; exact heq ▸ hb₁q))
    (fun h => hwq (by have heq : w = b₂ := Subtype.ext_iff.mp h; exact heq ▸ hb₂q))
  have hcard := ncard_neighborSet_of_notMem
    hext hclosed hwq hw hnq'
  simp only [mem_branchVertices_iff] at hwb ⊢
  omega

/-- The new track is a branch of the new graph. -/
theorem isBranch_new [Finite U] [Finite W]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q') :
    IsBranch D q' := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  obtain ⟨hu, hv⟩ := branchVertex_ends hJ hsub hq hqf hq2 hb₁ hb₂ hext
  exact isBranch_of_ends hext.track
      hext.length
    (fun x hx =>
        not_branchVertex_new_interior
      hext hx) hu hv

/-- A branch of `H` other than `q` avoids the interior of `q`, and its image is a branch of the new
graph with the images of its ends as ends. Its vertices keep their degrees, so its maximality still
holds. -/
theorem branch_survives [Finite U] [Finite W] [Finite Z]
    {J : SimpleGraph U} {H : SimpleGraph W} (hJ : IsKConnected J 3) (hsub : IsSubdivision J H)
    {q : List W} {b₁ b₂ : W} (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hq2 : 2 ≤ q.length) (hb₁ : b₁ ∉ trackInterior q) (hb₂ : b₂ ∉ trackInterior q)
    {D : SimpleGraph Z} {q' : List Z} {rho : resVerts q → Z}
    (hext : IsBranchExtension (resGraph H q) ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ D rho q')
    {p : List W} {u v : W} (hp : IsBranch H p) (hp2 : 2 ≤ p.length)
    (hpf : IsTrackFrom H p u v) (hpq : trackEdges p ≠ trackEdges q) :
    IsBranch D (p.map (fun w => rho (resEmb q b₁ hb₁ w))) ∧
      IsTrackFrom D (p.map (fun w => rho (resEmb q b₁ hb₁ w)))
        (rho (resEmb q b₁ hb₁ u)) (rho (resEmb q b₁ hb₁ v)) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  have hpin :=
      other_branch_avoids_interior
    hJ hsub hq hq2 hp hp2 hpq
  have hpqe :=
      trackEdges_disjoint_of_ne
    hJ hsub hq hq2 hp hp2 hpq
  have hρ : ∀ (w : W) (hw : w ∈ p), resEmb q b₁ hb₁ w = ⟨w, hpin w hw⟩ :=
    fun w hw => resEmb_of_notMem q b₁ hb₁ (hpin w hw)
  have hinjp : ∀ x ∈ p, ∀ y ∈ p,
      (fun w => rho (resEmb q b₁ hb₁ w)) x = (fun w => rho (resEmb q b₁ hb₁ w)) y → x = y := by
    intro x hx y hy hxy
    have hEq := hext.inj hxy
    rw [hρ x hx, hρ y hy] at hEq
    exact Subtype.ext_iff.mp hEq
  obtain ⟨⟨hpne, hpnd, hpadj⟩, -, -⟩ := id hp
  have htl : IsTrackList D (p.map (fun w => rho (resEmb q b₁ hb₁ w))) := by
    refine ⟨by simpa using hpne, hpnd.map_on hinjp, ?_⟩
    intro i hi
    have hi' : i + 1 < p.length := by simpa using hi
    simp only [List.getElem_map]
    rw [hρ _ (List.getElem_mem _), hρ _ (List.getElem_mem _)]
    exact hext.oldAdj _ _ ⟨hpadj i hi', hpqe _ ⟨i, hi', rfl⟩⟩
  have htf : IsTrackFrom D (p.map (fun w => rho (resEmb q b₁ hb₁ w)))
      (rho (resEmb q b₁ hb₁ u)) (rho (resEmb q b₁ hb₁ v)) := by
    refine ⟨htl, ?_, ?_⟩
    · rw [List.head?_map, hpf.2.1]; rfl
    · rw [List.getLast?_map, hpf.2.2]; rfl
  refine ⟨?_, htf⟩
  have hendsq := branchEnds_mem_branchVertices
    J hJ H hsub q b₁ b₂ hq hqf (by simp only [trackLength]; omega)
  have hendsp := branchEnds_mem_branchVertices
    J hJ H hsub p u v hp hpf (by simp only [trackLength]; omega)
  refine isBranch_of_ends htf
    (by simpa using hp2) ?_ ?_ ?_
  · intro x hx
    rw [trackInterior_map] at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hwp : w ∈ p := List.tail_subset _ (List.dropLast_subset _ hw)
    have hwb : w ∉ branchVertices H := hp.2.1 w hw
    have hwq : w ∉ q := by
      intro hcon
      rcases mem_track_cases hqf hq2 hcon
          with
        h | h | h
      · exact hwb (h ▸ hendsq.1)
      · exact hwb (h ▸ hendsq.2)
      · exact hpin w hwp h
    rw [hρ w hwp]
    exact not_branchVertex_map hJ hsub hq hqf hq2 hb₁ hb₂ hext (hpin w hwp) hwq hwb
  · rw [hρ u (List.mem_of_mem_head? hpf.2.1)]
    exact branchVertex_map hJ hsub hq hqf hq2 hb₁ hb₂ hext _ hendsp.1
  · rw [hρ v (List.mem_of_mem_getLast? hpf.2.2)]
    exact branchVertex_map hJ hsub hq hqf hq2 hb₁ hb₂ hext _ hendsp.2

end PaperLib.PerfectGraph
