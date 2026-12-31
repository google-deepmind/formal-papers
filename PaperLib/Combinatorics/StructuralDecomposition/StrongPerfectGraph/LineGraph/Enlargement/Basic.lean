/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33OrK4Subdivision
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.TypeStar

/-!
# Basic facts about enlargements

A `J`-enlargement has at least as many vertices as `J` and more edges, so an enlargement of a
3-connected graph is never `K₄`. This file proves this. It also shows that only `K₄` has an
enlargement isomorphic to `K₃,₃`, and that when every appearance of `K₄` in `G` is degenerate, an
enlargement of a 3-connected graph can only appear in `G` through a subdivision isomorphic to
`K₃,₃`.

## Main results

* `IsSubdivision.isJEnlargement_of_lt`: adding edges to a subdivision of `J` gives an enlargement if
  the result is 3-connected
* `IsJEnlargement.ncard_edgeSet_lt`: an enlargement has more edges
* `IsJEnlargement.not_nonempty_iso_k4`: an enlargement of a 3-connected graph is not `K₄`
* `IsJEnlargement.nonempty_iso_k4`: an enlargement isomorphic to `K₃,₃` comes from `K₄`
* `IsJEnlargement.nonempty_iso_k33`: the appearances of an enlargement when `G` has no nondegenerate
  appearance of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U U' : Type*} {J : SimpleGraph U} {J' : SimpleGraph U'}

/-- If `B` is a subdivision of `J` and `J'` is a 3-connected graph that has all edges of `B` and at
least one more, then `J'` is a `J`-enlargement. -/
theorem IsSubdivision.isJEnlargement_of_lt {m : ℕ} {B J' : SimpleGraph (Fin m)}
    (hsub : IsSubdivision J B) (hlt : B < J') (hconn : J'.IsVertexConnected 3) :
    IsJEnlargement J J' :=
  ⟨hconn, SimpleGraph.toSubgraph B hlt.le,
    fun htop => hlt.not_ge fun _ _ h => (htop ▸ h : (SimpleGraph.toSubgraph B hlt.le).Adj _ _),
    m, B, hsub, ⟨((SimpleGraph.toSubgraph B hlt.le).spanningCoeEquivCoeOfSpanning
      (SimpleGraph.toSubgraph.isSpanning B hlt.le)).symm⟩⟩

/-- A `J`-enlargement has at least as many vertices as `J`. -/
private theorem IsJEnlargement.natCard_le [Finite U'] (h : IsJEnlargement J J') :
    Nat.card U ≤ Nat.card U' := by
  obtain ⟨-, S, -, n, D, ⟨ι, T, hS⟩, ⟨φ⟩⟩ := h
  exact Nat.card_le_card_of_injective (fun u => (φ.symm (ι u) : U'))
    (Subtype.val_injective.comp (φ.symm.injective.comp hS.inj))

/-- A `J`-enlargement has more edges than `J`. -/
theorem IsJEnlargement.ncard_edgeSet_lt [Finite U'] (h : IsJEnlargement J J') :
    J.edgeSet.ncard < J'.edgeSet.ncard := by
  obtain ⟨hJ', S, hS, n, D, hD, ⟨φ⟩⟩ := h
  exact hD.edgeSet_ncard_le.trans_lt (edgeSet_ncard_lt_of_ne_top J' hJ' S hS D φ)

/-- An enlargement of a 3-connected graph is not isomorphic to `K₄`. Otherwise the graph itself
would be `K₄`, with as many edges as its enlargement. -/
theorem IsJEnlargement.not_nonempty_iso_k4 [Finite U] [Finite U'] (h : IsJEnlargement J J')
    (hJ : J.IsVertexConnected 3) : ¬ Nonempty (J' ≃g (⊤ : SimpleGraph (Fin 4))) := by
  rintro ⟨e⟩
  have hcard : Nat.card U' = 4 := by simpa using Nat.card_congr e.toEquiv
  obtain ⟨e'⟩ := hJ.nonempty_iso_top_of_natCard_eq_four
    (le_antisymm (h.natCard_le.trans_eq hcard) hJ.add_one_le_natCard)
  exact h.ncard_edgeSet_lt.ne (Set.ncard_congr' (SimpleGraph.Iso.mapEdgeSet (e'.trans e.symm)))

/-- If `J` is 3-connected and some enlargement of `J` is isomorphic to `K₃,₃`, then `J` is
isomorphic to `K₄`. Each edge that is missing in the subdivision of `J` leaves its two ends with
degree at most two, so at most four vertices of `K₃,₃` come from vertices of `J`. -/
theorem IsJEnlargement.nonempty_iso_k4 [Finite U] [Finite U'] (h : IsJEnlargement J J')
    (hJ : J.IsVertexConnected 3) (h33 : Nonempty (J' ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
  obtain ⟨e⟩ := h33
  obtain ⟨hA, S, hS, n, B, ⟨ι, T, hT⟩, ⟨φ⟩⟩ := h
  obtain ⟨x, y, hxy, hmiss⟩ := exists_adj_and_not_adj_of_ne_top hA.exists_adj hS
  let f : Fin n → Fin 3 ⊕ Fin 3 := fun v => e (φ.symm v : U')
  have hf : Function.Injective f := e.injective.comp
    (Subtype.val_injective.comp φ.symm.injective)
  -- A vertex of `B` at an end of the missing edge has at most two neighbours.
  have avoid : ∀ {x y : U'}, J'.Adj x y → ¬ S.Adj x y → ∀ u ∈ branchVertices B, f u ≠ e x := by
    intro x y hxy hmiss u hu hux
    have hsub : f '' B.neighborSet u ⊆
        (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (e x) \ {e y} := by
      rintro _ ⟨v, hv, rfl⟩
      have huv : S.Adj (φ.symm u) (φ.symm v) := φ.symm.map_adj_iff.mpr hv
      refine ⟨hux ▸ e.map_adj_iff.mpr (S.adj_sub huv), fun hvy => hmiss ?_⟩
      rwa [e.injective hux, e.injective hvy] at huv
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ hf, Set.ncard_sdiff_singleton_of_mem
      (show e y ∈ _ from e.map_adj_iff.mpr hxy), ncard_neighborSet_k33] at hcard
    rw [mem_branchVertices_iff] at hu
    omega
  have hb : Set.range ι ⊆ branchVertices B :=
    hT.toSubdivWitness.range_subset_branchVertices hJ.three_le_ncard_neighborSet
  have hsmall : Set.range (f ∘ ι) ⊆ ({e x, e y} : Set (Fin 3 ⊕ Fin 3))ᶜ := by
    rintro _ ⟨u, rfl⟩ (h | h)
    · exact avoid hxy hmiss (ι u) (hb ⟨u, rfl⟩) h
    · exact avoid hxy.symm (fun h' => hmiss h'.symm) (ι u) (hb ⟨u, rfl⟩) h
  have hle := Set.ncard_le_ncard hsmall (Set.toFinite _)
  rw [Set.ncard_range_of_injective (hf.comp hT.inj), Set.ncard_compl,
    Set.ncard_pair (e.injective.ne hxy.ne)] at hle
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at hle
  exact hJ.nonempty_iso_top_of_natCard_eq_four (le_antisymm hle hJ.add_one_le_natCard)

/-- Suppose every appearance of `K₄` in `G` is degenerate, and let `H` give an appearance in `G` of
an enlargement `J'` of a 3-connected graph. Then `H` is isomorphic to `K₃,₃`. -/
theorem IsJEnlargement.nonempty_iso_k33 {V W : Type*} [Finite U] [Finite U'] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V} (h : IsJEnlargement J J')
    (hJ : J.IsVertexConnected 3) (hno : NoNondegenerateK4Appearance G)
    (happ : IsAppearance G J' H K) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have hJ' := h.1
  obtain ⟨⟨hsub, hbip⟩, ⟨φ⟩⟩ := happ
  rcases k33_or_k4Subdivision_or_nondegenerate_subgraph H hbip (hsub.cyclicallyThreeConnected hJ')
    with h33 | ⟨ι₄, T₄, h₄⟩ | ⟨S, hS, hnd⟩
  · exact h33
  · -- The branch-vertices of `H` come from `K₄`, so `J'` has only four vertices.
    obtain ⟨ι, T, hS⟩ := hsub
    have hle := Set.ncard_le_ncard ((hS.toSubdivWitness.range_subset_branchVertices
      hJ'.three_le_ncard_neighborSet).trans h₄.branchVertices_subset_range) (Set.toFinite _)
    rw [Set.ncard_range_of_injective hS.inj, Set.ncard_range_of_injective h₄.inj,
      Nat.card_fin] at hle
    exact (h.not_nonempty_iso_k4 hJ (hJ'.nonempty_iso_top_of_natCard_eq_four
      (le_antisymm hle hJ'.add_one_le_natCard))).elim
  · obtain ⟨K', -, hK'⟩ := exists_lineGraph_iso_induce_of_subgraph φ S
    exact (hno (IsAppearance.exists_fin_nondegenerateAppearance
      ⟨⟨hS, SimpleGraph.Colorable.of_hom S.hom hbip⟩, hK'⟩ hnd)).elim

end PaperLib.PerfectGraph
