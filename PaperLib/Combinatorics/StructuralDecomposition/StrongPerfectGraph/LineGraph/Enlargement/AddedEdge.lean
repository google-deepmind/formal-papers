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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# Subdividing the new skeleton edge

Once the two attachment vertices are skeleton vertices `a` and `b`, the new track subdivides the new
edge `ab`. This file shows that `D` is a subdivision of the skeleton with the edge `ab` added,
keeping every old track.

## Main results

* `isSubdivision_sup_edge_of_branchExtension`: `D` subdivides the new skeleton

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Distinct tracks of the extended subdivision have disjoint interiors from other tracks. -/
private theorem branchExtension_tracks_disjoint {m : ℕ} {W Z : Type*} {J : SimpleGraph (Fin m)}
    {H : SimpleGraph W} {ι : Fin m → W} {T : Fin m → Fin m → List W}
    (hs : IsSubdivisionWith J H ι T) {a b : Fin m} {D : SimpleGraph Z} {rho : W → Z} {p : List Z}
    (hext : IsBranchExtension H (ι a) (ι b) D rho p)
    {R : Fin m → Fin m → List Z}
    (hR : R a b = p) (hRr : R b a = p.reverse)
    (hRo : ∀ u v, J.Adj u v → R u v = (T u v).map rho)
    (splitAdj : ∀ u v, (J ⊔ SimpleGraph.edge a b).Adj u v →
      J.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    {u v u' v' : Fin m} (huv : (J ⊔ SimpleGraph.edge a b).Adj u v)
    (huv' : (J ⊔ SimpleGraph.edge a b).Adj u' v') (hne : s(u, v) ≠ s(u', v'))
    {z : Z} (hz : z ∈ interior (R u v)) : z ∉ R u' v' := by
  have havoid : ∀ x y, J.Adj x y → ∀ w ∈ interior (T x y), rho w ∉ p := by
    intro x y hxy w hw hwp
    by_cases hwi : rho w ∈ interior p
    · exact hext.notMem_range _ hwi ⟨w, rfl⟩
    · rcases mem_ends_of_mem hext.track.head?_eq hext.track.getLast?_eq hwp hwi with ha | hb
      · exact hs.new x y hxy w hw ⟨a, (hext.inj ha).symm⟩
      · exact hs.new x y hxy w hw ⟨b, (hext.inj hb).symm⟩
  intro hz'
  rcases splitAdj u v huv with ho | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hRo u v ho, interior_map] at hz
    obtain ⟨w, hw, he⟩ := List.mem_map.mp hz
    subst z
    rcases splitAdj u' v' huv' with ho' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hRo u' v' ho'] at hz'
      obtain ⟨w', hw', he'⟩ := List.mem_map.mp hz'
      exact hs.disj u v u' v' ho ho' hne w hw ((hext.inj he') ▸ hw')
    · rw [hR] at hz'; exact havoid u v ho w hw hz'
    · rw [hRr, List.mem_reverse] at hz'; exact havoid u v ho w hw hz'
  · rw [hR] at hz
    rcases splitAdj u' v' huv' with ho' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hRo u' v' ho'] at hz'
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hz'
      exact hext.notMem_range z hz ⟨w, hw⟩
    · exact hne rfl
    · exact hne Sym2.eq_swap
  · rw [hRr, interior_reverse, List.mem_reverse] at hz
    rcases splitAdj u' v' huv' with ho' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hRo u' v' ho'] at hz'
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hz'
      exact hext.notMem_range z hz ⟨w, hw⟩
    · exact hne Sym2.eq_swap
    · exact hne rfl

/-- The edge set of the branch extension `D` is the union of the track edges of `R`. -/
private theorem branchExtension_edgeSet_eq {m : ℕ} {W Z : Type*} {J : SimpleGraph (Fin m)}
    {H : SimpleGraph W} {ι : Fin m → W} {T : Fin m → Fin m → List W}
    (hs : IsSubdivisionWith J H ι T) {a b : Fin m} {D : SimpleGraph Z} {rho : W → Z} {p : List Z}
    (hext : IsBranchExtension H (ι a) (ι b) D rho p)
    {R : Fin m → Fin m → List Z} (hnedge : (J ⊔ SimpleGraph.edge a b).Adj a b)
    (hR : R a b = p) (hRr : R b a = p.reverse)
    (hRo : ∀ u v, J.Adj u v → R u v = (T u v).map rho)
    (splitAdj : ∀ u v, (J ⊔ SimpleGraph.edge a b).Adj u v →
      J.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    D.edgeSet = ⋃ (u : Fin m) (v : Fin m) (_ : (J ⊔ SimpleGraph.edge a b).Adj u v),
      trackEdges (R u v) := by
  ext e
  rw [hext.edges]
  simp only [Set.mem_union, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro (⟨f, hf, he⟩ | he)
    · rw [hs.edges] at hf
      simp only [Set.mem_iUnion] at hf
      obtain ⟨u, v, huv, hf⟩ := hf
      refine ⟨u, v, Or.inl huv, ?_⟩
      rw [hRo u v huv, trackEdges_map]
      exact ⟨f, hf, he⟩
    · exact ⟨a, b, hnedge, by rwa [hR]⟩
  · rintro ⟨u, v, huv, he⟩
    rcases splitAdj u v huv with ho | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      rw [hRo u v ho, trackEdges_map] at he
      obtain ⟨f, hf, he⟩ := he
      refine ⟨f, ?_, he⟩
      rw [hs.edges]
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨ho, hf⟩⟩⟩
    · right; rwa [hR] at he
    · right; rwa [hRr, trackEdges_reverse] at he

/-- Let `H` be a subdivision of `J` with branch-vertices `ι` and tracks `T`, and let `a ≠ b` be
nonadjacent in `J`. If `D` is `H` with a new track between `ι a` and `ι b`, then `D` is a
subdivision of `J` with the edge `ab` added. -/
theorem isSubdivision_sup_edge_of_branchExtension {m : ℕ} {W Z : Type*} (J : SimpleGraph (Fin m))
    (H : SimpleGraph W)
    (ι : Fin m → W) (T : Fin m → Fin m → List W) (hs : IsSubdivisionWith J H ι T)
    (a b : Fin m) (hab : a ≠ b) (hnadj : ¬ J.Adj a b)
    (D : SimpleGraph Z) (rho : W → Z) (p : List Z)
    (hext : IsBranchExtension H (ι a) (ι b) D rho p) :
    IsSubdivision (J ⊔ SimpleGraph.edge a b) D := by
  classical
  let R : Fin m → Fin m → List Z := fun u v =>
    if u = a ∧ v = b then p else if u = b ∧ v = a then p.reverse else (T u v).map rho
  have hR : R a b = p := by simp [R]
  have hRr : R b a = p.reverse := by simp [R, hab, hab.symm]
  have hRo : ∀ u v, J.Adj u v → R u v = (T u v).map rho := by
    intro u v huv
    have h1 : ¬ (u = a ∧ v = b) := by rintro ⟨rfl, rfl⟩; exact hnadj huv
    have h2 : ¬ (u = b ∧ v = a) := by rintro ⟨rfl, rfl⟩; exact hnadj huv.symm
    simp [R, h1, h2]
  have splitAdj : ∀ u v, (J ⊔ SimpleGraph.edge a b).Adj u v →
      J.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    intro u v h
    rcases h with h | h
    · exact Or.inl h
    · rw [SimpleGraph.edge_adj] at h
      exact Or.inr h.1
  have hnedge : (J ⊔ SimpleGraph.edge a b).Adj a b :=
    Or.inr (by simp [SimpleGraph.edge_adj, hab])
  have hmaptrack : ∀ u v, J.Adj u v →
      IsTrackFrom D ((T u v).map rho) (rho (ι u)) (rho (ι v)) := by
    intro u v huv
    have h := hs.track u v huv
    refine ⟨⟨fun hn => h.ne_nil (List.map_eq_nil_iff.mp hn), h.nodup.map hext.inj, fun i hi => ?_⟩,
      ?_, ?_⟩
    · simp only [List.length_map] at hi
      simpa only [List.getElem_map] using hext.map_adj _ _ (h.adj i hi)
    · simp only [List.head?_map, h.head?_eq, Option.map_some]
    · simp only [List.getLast?_map, h.getLast?_eq, Option.map_some]
  have hnew : ∀ u v, (J ⊔ SimpleGraph.edge a b).Adj u v →
      ∀ z ∈ interior (R u v), z ∉ Set.range (rho ∘ ι) := by
    intro u v huv z hz ⟨w, hw⟩
    rcases splitAdj u v huv with ho | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hRo u v ho, interior_map] at hz
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hz
      exact hs.new u v ho x hx ⟨w, hext.inj (hw.trans he.symm)⟩
    · rw [hR] at hz; exact hext.notMem_range z hz ⟨ι w, hw⟩
    · rw [hRr, interior_reverse, List.mem_reverse] at hz
      exact hext.notMem_range z hz ⟨ι w, hw⟩
  refine ⟨rho ∘ ι, R, hext.inj.comp hs.inj, ?_, ?_, ?_,
    fun u v u' v' huv huv' hne z hz =>
      branchExtension_tracks_disjoint hs hext hR hRr hRo splitAdj huv huv' hne hz,
    hnew, ?_,
    branchExtension_edgeSet_eq hs hext hnedge hR hRr hRo splitAdj⟩
  · intro u v huv
    rcases splitAdj u v huv with ho | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hRo u v ho]; exact hmaptrack u v ho
    · rw [hR]; exact hext.track
    · rw [hRr]; exact isTrackFrom_reverse hext.track
  · intro u v huv
    rcases splitAdj u v huv with ho | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [hRo u v ho, pathLength, List.length_map] using hs.len u v ho
    · rw [hR]; have := hext.length; dsimp only [pathLength]; omega
    · rw [hRr]; have := hext.length; simp only [pathLength, List.length_reverse]; omega
  · intro u v huv
    rcases splitAdj u v huv with ho | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hRo u v ho, hRo v u ho.symm, hs.rev u v ho, List.map_reverse]
    · rw [hR, hRr]
    · rw [hR, hRr, List.reverse_reverse]
  · intro z
    rcases hext.cover z with ⟨w, rfl⟩ | hz
    · rcases hs.cover w with ⟨u, rfl⟩ | ⟨u, v, huv, hw⟩
      · exact Or.inl ⟨u, rfl⟩
      · right
        refine ⟨u, v, Or.inl huv, ?_⟩
        rw [hRo u v huv, interior_map]
        exact List.mem_map.mpr ⟨w, hw, rfl⟩
    · exact Or.inr ⟨a, b, hnedge, by rwa [hR]⟩

end PaperLib.PerfectGraph
