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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Subdivisions and isomorphisms

If `H` is a subdivision of `J`, then so is every graph isomorphic to `H`, and `H` is a subdivision
of every graph isomorphic to `J`. The map on vertices and the tracks are renamed along the
isomorphism.

## Main results

* `IsSubdivision.of_iso`: a graph isomorphic to a subdivision
* `IsSubdivision.of_iso_base`: subdivisions of isomorphic graphs
* `IsSubdivision.cyclicallyThreeConnected`: a subdivision of a finite 3-connected graph is
  cyclically 3-connected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}

/-- An isomorphism maps the edge set of one graph onto the edge set of the other. -/
theorem edgeSet_image_of_iso {Vx Wx : Type*} {A : SimpleGraph Vx} {B : SimpleGraph Wx}
    (ψ : A ≃g B) : Sym2.map ψ '' A.edgeSet = B.edgeSet := by
  refine (SimpleGraph.Hom.image_edgeSet_subset ψ.toHom).antisymm fun e he =>
    ⟨e.map ψ.symm, ψ.symm.map_mem_edgeSet_iff.mpr he, ?_⟩
  simp [Sym2.map_map]

/-- An isomorphism maps the branch-vertices and the tracks of a subdivision of `J` to those of an
isomorphic graph. -/
theorem IsSubdivisionWith.of_iso {U Vx Wx : Type*} {J : SimpleGraph U} {A : SimpleGraph Vx}
    {B : SimpleGraph Wx} {ι : U → Vx} {T : U → U → List Vx} (ψ : A ≃g B)
    (hS : IsSubdivisionWith J A ι T) :
    IsSubdivisionWith J B (ψ ∘ ι) (fun u v => (T u v).map ψ) := by
  refine (hS.map ψ.injective fun _ _ => ψ.map_adj_iff.mpr).isSubdivisionWith (fun w => ?_)
    fun e he => ?_
  · obtain ⟨y, rfl⟩ := ψ.surjective w
    exact (hS.cover y).imp (fun ⟨u, hu⟩ => ⟨u, congrArg ψ hu.symm⟩) fun ⟨u, v, huv, hy⟩ =>
      ⟨u, v, huv, List.mem_map_of_mem (interior_subset hy)⟩
  · obtain ⟨g, hg, rfl⟩ := (edgeSet_image_of_iso ψ).ge he
    obtain ⟨u, v, huv, hg⟩ := hS.mem_edgeSet_iff.mp hg
    exact ⟨u, v, huv, trackEdges_map ψ (T u v) ▸ ⟨g, hg, rfl⟩⟩

/-- A graph isomorphic to a subdivision of `J` is a subdivision of `J`. -/
theorem IsSubdivision.of_iso {U Vx Wx : Type*} {J : SimpleGraph U} {A : SimpleGraph Vx}
    {B : SimpleGraph Wx} (ψ : A ≃g B) (h : IsSubdivision J A) : IsSubdivision J B :=
  have ⟨_, _, hS⟩ := h
  ⟨_, _, hS.of_iso ψ⟩

/-- If `H` is a subdivision of `J` with branch-vertices `ι` and tracks `T`, and `e` is an
isomorphism from `J` to `J'`, then `H` is a subdivision of `J'`, with `ι` and `T` renamed along `e`.
-/
theorem IsSubdivisionWith.of_iso_base {U' : Type*} {J' : SimpleGraph U'} (e : J ≃g J')
    (h : IsSubdivisionWith J H ι T) :
    IsSubdivisionWith J' H (fun a => ι (e.symm a)) fun a b => T (e.symm a) (e.symm b) where
  inj := h.inj.comp e.symm.injective
  track _ _ hab := h.track _ _ (e.symm.map_adj_iff.mpr hab)
  len _ _ hab := h.len _ _ (e.symm.map_adj_iff.mpr hab)
  rev _ _ hab := h.rev _ _ (e.symm.map_adj_iff.mpr hab)
  disj _ _ _ _ hab hcd hne := h.disj _ _ _ _ (e.symm.map_adj_iff.mpr hab)
    (e.symm.map_adj_iff.mpr hcd) fun heq => hne (Sym2.map.injective e.symm.injective heq)
  new _ _ hab w hw := fun ⟨a, ha⟩ => h.new _ _ (e.symm.map_adj_iff.mpr hab) w hw ⟨e.symm a, ha⟩
  cover w := (h.cover w).imp (fun ⟨u, hu⟩ => ⟨e u, by simpa using hu⟩) fun ⟨u, v, huv, hw⟩ =>
    ⟨e u, e v, e.map_adj_iff.mpr huv, by simpa using hw⟩
  edges := by
    ext f
    rw [h.mem_edgeSet_iff]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨u, v, huv, hf⟩ => ⟨e u, e v, e.map_adj_iff.mpr huv, by simpa using hf⟩,
      fun ⟨a, b, hab, hf⟩ => ⟨_, _, e.symm.map_adj_iff.mpr hab, hf⟩⟩

/-- If `H` is a subdivision of `J` and `J` is isomorphic to `J'`, then `H` is a subdivision of `J'`.
-/
theorem IsSubdivision.of_iso_base {U U' W : Type*} {J : SimpleGraph U} {J' : SimpleGraph U'}
    {H : SimpleGraph W} (e : J ≃g J') (h : IsSubdivision J H) : IsSubdivision J' H := by
  obtain ⟨ι, T, hS⟩ := h
  exact ⟨_, _, hS.of_iso_base e⟩

/-- A subdivision of a finite 3-connected graph is cyclically 3-connected. -/
theorem IsSubdivision.cyclicallyThreeConnected {U W : Type*} [Finite U] {J : SimpleGraph U}
    {H : SimpleGraph W} (h : IsSubdivision J H) (hJ : J.IsVertexConnected 3) :
    CyclicallyThreeConnected H := by
  let e := SimpleGraph.Iso.map (Finite.equivFin U) J
  exact ⟨_, _, e.isVertexConnected_iff.mpr hJ, h.of_iso_base e⟩

end PaperLib.PerfectGraph
