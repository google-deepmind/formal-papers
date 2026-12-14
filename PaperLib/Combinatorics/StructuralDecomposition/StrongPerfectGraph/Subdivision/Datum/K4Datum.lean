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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# The `K₄` datum

A subdivision of `K₄` in the strict sense must use every vertex and edge of the graph. Results about
subdivisions found inside larger graphs need a weaker notion. A `K₄` datum in a graph keeps only the
local conditions: four distinct vertices joined pairwise by six tracks that meet only at their ends.
This file defines it, shows that it moves along injective homomorphisms, and shows that a subgraph
which is a subdivision of `K₄` gives a datum in the whole graph.

## Main definitions

* `IsK4Datum`: a `K₄` datum
* `HasK4Datum`: the graph has a `K₄` datum

## Main results

* `hasK4Datum_of_injHom`: transfer along injective maps
* `hasK4Datum_of_subgraph_subdivision`: from a subgraph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Pushing a track along an injective homomorphism -/

/-- An injective map that keeps adjacency sends a track from `a` to `b` to a track from the image of
`a` to the image of `b`. The map need not be onto and need not reflect adjacency. -/
theorem isTrackFrom_of_injHom {X W : Type*} {D : SimpleGraph X} {H : SimpleGraph W}
    (f : X → W) (hinj : Function.Injective f)
    (hf : ∀ x y : X, D.Adj x y → H.Adj (f x) (f y))
    {q : List X} {a b : X} (h : IsTrackFrom D q a b) :
    IsTrackFrom H (q.map f) (f a) (f b) := by
  obtain ⟨⟨hne, hnd, hadj⟩, hh, hl⟩ := h
  have hne' : q.map f ≠ [] := by
    cases q with
    | nil => exact absurd rfl hne
    | cons x t => exact List.cons_ne_nil _ _
  refine ⟨⟨hne', hnd.map hinj, ?_⟩, ?_, ?_⟩
  · intro i hi
    have hi' : i + 1 < q.length := by simpa using hi
    simp only [List.getElem_map]
    exact hf _ _ (hadj i hi')
  · rw [List.head?_map, hh]; rfl
  · rw [List.getLast?_map, hl]; rfl

/-! ### The datum -/

/-- **A `K₄`-subdivision datum in `D`**: the six *local* clauses of
`IsSubdivision (⊤ : SimpleGraph (Fin 4)) D`, with the two exactness clauses (cover, edge-set)
dropped.  Informally: four distinct branch-vertices `ι 0, …, ι 3` of `D`, joined pairwise by
six tracks of `D` that meet only at their ends. -/
@[expose] def IsK4Datum {X : Type*} (D : SimpleGraph X) (ι : Fin 4 → X)
    (T : Fin 4 → Fin 4 → List X) : Prop :=
  Function.Injective ι ∧
  (∀ u v : Fin 4, u ≠ v → IsTrackFrom D (T u v) (ι u) (ι v)) ∧
  (∀ u v : Fin 4, u ≠ v → 1 ≤ trackLength (T u v)) ∧
  (∀ u v : Fin 4, u ≠ v → T v u = (T u v).reverse) ∧
  (∀ u v u' v' : Fin 4, u ≠ v → u' ≠ v' → s(u, v) ≠ s(u', v') →
    ∀ w ∈ trackInterior (T u v), w ∉ T u' v') ∧
  (∀ u v : Fin 4, u ≠ v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)

/-- `D` carries a `K₄`-subdivision datum. -/
@[expose] def HasK4Datum {X : Type*} (D : SimpleGraph X) : Prop :=
  ∃ (ι : Fin 4 → X) (T : Fin 4 → Fin 4 → List X), IsK4Datum D ι T

/-- A `K₄`-subdivision is in particular a `K₄`-subdivision datum: forget the two exactness
clauses. -/
private theorem hasK4Datum_of_isSubdivision {X : Type*} {D : SimpleGraph X}
    (h : IsSubdivision (⊤ : SimpleGraph (Fin 4)) D) : HasK4Datum D := by
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisjint, hnew, -, -⟩ := h
  have top : ∀ u v : Fin 4, u ≠ v → (⊤ : SimpleGraph (Fin 4)).Adj u v := by
    intro u v huv; rw [SimpleGraph.top_adj]; exact huv
  exact ⟨ι, T, hι, fun u v h => htrack u v (top u v h),
    fun u v h => hlen u v (top u v h), fun u v h => hrev u v (top u v h),
    fun u v u' v' h h' hs => hdisjint u v u' v' (top u v h) (top u' v' h') hs,
    fun u v h => hnew u v (top u v h)⟩

/-- **A datum transports along an injective graph homomorphism.**

This is what makes the datum the right intermediate object: none of its six clauses mentions
the ambient graph beyond "these consecutive vertices are adjacent", so all six survive being
moved into a larger host graph.  Neither exactness clause would. -/
theorem hasK4Datum_of_injHom {X W : Type*} {D : SimpleGraph X} {H : SimpleGraph W}
    (f : X → W) (hinj : Function.Injective f)
    (hf : ∀ x y : X, D.Adj x y → H.Adj (f x) (f y))
    (h : HasK4Datum D) : HasK4Datum H := by
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisjint, hnew⟩ := h
  refine ⟨fun u => f (ι u), fun u v => (T u v).map f, hinj.comp hι, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact isTrackFrom_of_injHom f hinj hf (htrack u v huv)
  · intro u v huv
    have := hlen u v huv
    simp only [trackLength, List.length_map] at *
    omega
  · intro u v huv
    dsimp only
    rw [hrev u v huv, List.map_reverse]
  · intro u v u' v' huv huv' hs w hw hmem
    rw [trackInterior_map] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    obtain ⟨z, hz, hzw⟩ := List.mem_map.mp hmem
    exact hdisjint u v u' v' huv huv' hs w₀ hw₀ (by rw [← hinj hzw]; exact hz)
  · intro u v huv w hw hrng
    rw [trackInterior_map] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    obtain ⟨k, hk⟩ := hrng
    exact hnew u v huv w₀ hw₀ ⟨k, hinj hk⟩

/-- If some subgraph of `H` is a subdivision of `K₄`, then `H` has a `K₄` datum. -/
theorem hasK4Datum_of_subgraph_subdivision {W : Type*} {H : SimpleGraph W} (S : H.Subgraph)
    (h : IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe) : HasK4Datum H :=
  hasK4Datum_of_injHom Subtype.val Subtype.val_injective (fun _ _ hxy => S.adj_sub hxy)
    (hasK4Datum_of_isSubdivision h)

end PaperLib.PerfectGraph
