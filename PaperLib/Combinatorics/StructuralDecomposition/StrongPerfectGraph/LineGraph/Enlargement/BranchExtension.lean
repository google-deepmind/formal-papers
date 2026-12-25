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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.NoCommonBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.TrackCutting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.TwoTrackHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K4AppearanceCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.DegenerateK4.SixVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The enlarged skeleton and its appearance

Let `H` be a subdivision of a 3-connected graph `J`, and let `D` be `H` with a new track between two
vertices on no common branch. This file shows that the skeleton with the new edge is an enlargement
`J'` of `J` subdivided by `D`. It also shows that `D` is bipartite when `L(D)` appears in a Berge
graph, and that the enlarged appearance is nondegenerate when `J'` is `K₃,₃`.

## Main results

* `exists_enlargement_of_branchExtension`: the enlarged skeleton
* `isBipartite_of_branchExtension`: the new graph is bipartite
* `nondegenerate_of_branchExtension`: the enlarged appearance is nondegenerate

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U W Z : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {D : SimpleGraph Z} {c₁ c₂ : W}
  {ρ : W → Z} {p : List Z}

/-- Let `H` be a subdivision of a 3-connected graph `J`, and let `D` be `H` with a new track between
`c₁` and `c₂`, which lie on no common branch. Then `D` is a subdivision of some enlargement of
`J`. -/
theorem exists_enlargement_of_branchExtension [Finite U] [Finite W] (hJ : J.IsVertexConnected 3)
    (hsub : IsSubdivision J H) (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (hext : IsBranchExtension H c₁ c₂ D ρ p) :
    ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ IsSubdivision J' D := by
  obtain ⟨m, B, a, b, ι, T, hJB, hs, rfl, rfl, hcover, hnbB⟩ := exists_refined_skeleton hJ hsub hnb
  have hB := hJB.cyclicallyThreeConnected hJ
  have hab := hB.ne_and_not_adj_of_no_common_branch hnbB
  have hlt : B < B ⊔ SimpleGraph.edge a b := lt_of_le_of_ne le_sup_left fun h =>
    hab.2 (h ▸ Or.inr (by simp [SimpleGraph.edge_adj, hab.1]))
  obtain ⟨R, hR, -⟩ := hs.exists_sup_edge hab.2 hext
  exact ⟨m, _, hJB.isJEnlargement_of_lt hlt (hB.isVertexConnected_sup_edge hcover hnbB), _, R, hR⟩

/-- Let `G` be Berge, let `H` be a bipartite subdivision of a 3-connected graph `J`, and let `D` be
`H` with a new track between two vertices on no common branch. If `L(D)` is isomorphic to an induced
subgraph of `G`, then `D` is bipartite. The reason is that the new track and an old track of length
at least three give a hole of `G`, so their lengths have the same parity. -/
theorem isBipartite_of_branchExtension [Finite U] [Finite W] {G : SimpleGraph V} (hG : IsBerge G)
    (hJ : J.IsVertexConnected 3) (hsub : IsBipartiteSubdivision J H)
    (hnb : ¬ ∃ q : List W, IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) (hext : IsBranchExtension H c₁ c₂ D ρ p)
    {K : Set V} (ψ : D.lineGraph ≃g G.induce K) : D.IsBipartite := by
  have hc3 := hsub.1.cyclicallyThreeConnected hJ
  have hc := hc3.ne_and_not_adj_of_no_common_branch hnb
  obtain ⟨r, hr, hrlen⟩ := hc3.exists_long_track hnb
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hsub.2
  refine hext.isBipartite_of_parity col (Iff.trans ?_ (hr.even_pathLength_iff col))
  have hlen : pathLength (r.map ρ) = pathLength r := by simp [pathLength]
  have hdisj : Disjoint (trackEdges p) (trackEdges (r.map ρ)) := by
    rw [trackEdges_map]
    exact ((hext.disjoint_trackEdges hc.2).mono_left
      (Set.image_mono hr.isTrackList.trackEdges_subset_edgeSet)).symm
  have h := even_pathLength_add_of_common_ends hG ψ hext.track (hr.map hext.inj hext.map_adj)
    hdisj
    (fun z hz hzr => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hzr
      exact (hext.eq_or_eq_of_mem hz).imp (congrArg ρ) (congrArg ρ))
    (by have := hext.length; simp only [pathLength, List.length_map] at *; omega)
  rwa [Nat.even_add, hlen] at h

/-- A bipartite subdivision of `K₄` has at least six vertices, since it has at least eight edges and
a bipartite graph with `n` vertices has at most `n² / 4` edges. -/
private theorem six_le_card_of_bipartite_k4_subdivision [Finite W]
    (hH : IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H) : 6 ≤ Nat.card W := by
  have h8 := hH.eight_le_edgeSet_ncard
  have hle := hH.2.four_mul_encard_edgeSet_le
  rw [← (Set.toFinite H.edgeSet).cast_ncard_eq, ENat.card_eq_coe_natCard] at hle
  have hle' : 4 * H.edgeSet.ncard ≤ Nat.card W ^ 2 := by exact_mod_cast hle
  by_contra hlt
  have : Nat.card W ^ 2 ≤ 5 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- If adding a branch to a bipartite subdivision `H` of `K₄` gives `K₃,₃`, then the appearance of
`K₄` given by `H` is degenerate, since `H` has exactly six vertices. -/
private theorem degenerateAppearance_of_branchExtension_k33 [Finite W]
    (hsub : IsBipartiteSubdivision J H) (hext : IsBranchExtension H c₁ c₂ D ρ p)
    (hJ4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hD33 : Nonempty (D ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    DegenerateAppearance J H := by
  obtain ⟨e⟩ := hD33
  have hle : Nat.card W ≤ 6 := by
    simpa using Nat.card_le_card_of_injective (e ∘ ρ) (e.injective.comp hext.inj)
  exact degenerateAppearance_of_six_vertices J H hJ4 hsub (le_antisymm hle
    (six_le_card_of_bipartite_k4_subdivision ⟨hsub.1.of_iso_base hJ4.some, hsub.2⟩))

/-- Let `D` be `H` with a new track, and suppose `D` subdivides an enlargement `J'` of the
3-connected graph `J`. If the appearance given by `H` is nondegenerate whenever `J` is `K₄`, then
the appearance given by `D` is nondegenerate. The reason is that `J'` is not `K₄`, and that `J` is
`K₄` if `J'` is `K₃,₃`. -/
theorem nondegenerate_of_branchExtension [Finite U] [Finite W] {U' : Type*} [Finite U']
    {J' : SimpleGraph U'} (hJ : J.IsVertexConnected 3) (hsub : IsSubdivision J H)
    (hext : IsBranchExtension H c₁ c₂ D ρ p) (henl : IsJEnlargement J J')
    (hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H) :
    NondegenerateAppearance J' D := by
  rintro (⟨h4, -⟩ | ⟨-, h33, ⟨e⟩⟩)
  · exact henl.not_nonempty_iso_k4 hJ h4
  · have hbip : H.IsBipartite := SimpleGraph.Colorable.of_hom
      (e.toHom.comp ⟨ρ, hext.map_adj _ _⟩) (SimpleGraph.IsBipartite.completeBipartiteGraph _ _)
    have h4 := henl.nonempty_iso_k4 hJ h33
    exact hnd h4 (degenerateAppearance_of_branchExtension_k33 ⟨hsub, hbip⟩ hext h4 ⟨e⟩)

end PaperLib.PerfectGraph
