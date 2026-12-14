/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Moving the appearance data onto `Fin n`

The data `KnotAppearanceData` asks for a subdivision of `K₄` on a vertex type of the form `Fin n`,
while the host graph of the model knot lives on a sum type. This file moves the data from any finite
vertex type onto `Fin n`, using the transport results for appearances.

## Main results

* `knotAppearanceData_of_dictionary`: the data on `Fin n`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `H` be a bipartite subdivision of `K₄` on a finite vertex type, with a four-cycle through
its branch-vertices, and let `φ` be an isomorphism from the line graph of `H` onto the subgraph
induced on `K`. Suppose the corners `c₁, c₂, c₃, c₄`, the cliques `N c` and the branches carrying
`P₁` and `P₂` satisfy the conditions of `KnotAppearanceDictionary`. Then `KnotAppearanceData` holds.
-/
theorem knotAppearanceData_of_dictionary {V W : Type*} [Finite W] {G : SimpleGraph V} {H :
    SimpleGraph W}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    (P₁ P₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (c₁ c₂ c₃ c₄ : W) (N : W → Set V)
    (hsub : IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) H)
    (hdeg : DegenerateK4Appearance H)
    (hN : ∀ c : W, N c = {v : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(φ ⟨e, he⟩) : V)})
    (hnd : [c₁, c₂, c₃, c₄].Nodup)
    (h12 : H.Adj c₁ c₂) (h23 : H.Adj c₂ c₃) (h34 : H.Adj c₃ c₄) (h41 : H.Adj c₄ c₁)
    (hbv : branchVertices H = ({c₁, c₂, c₃, c₄} : Set W))
    (hx₁ : ∃ he : s(c₁, c₂) ∈ H.edgeSet, (↑(φ ⟨s(c₁, c₂), he⟩) : V) = x₁)
    (hy₂ : ∃ he : s(c₂, c₃) ∈ H.edgeSet, (↑(φ ⟨s(c₂, c₃), he⟩) : V) = y₂)
    (hy₁ : ∃ he : s(c₃, c₄) ∈ H.edgeSet, (↑(φ ⟨s(c₃, c₄), he⟩) : V) = y₁)
    (hx₂ : ∃ he : s(c₄, c₁) ∈ H.edgeSet, (↑(φ ⟨s(c₄, c₁), he⟩) : V) = x₂)
    (hN₁ : N c₁ = ({x₁, x₂, a₁} : Set V)) (hN₂ : N c₂ = ({x₁, y₂, a₂} : Set V))
    (hN₃ : N c₃ = ({y₁, y₂, b₁} : Set V)) (hN₄ : N c₄ = ({y₁, x₂, b₂} : Set V))
    (hB₁ : ∃ q : List W, IsBranch H q ∧ IsTrackFrom H q c₁ c₃ ∧
      {v : V | v ∈ P₁} = {v : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ trackEdges q ∧ v = (↑(φ ⟨e, he⟩) : V)})
    (hB₂ : ∃ q : List W, IsBranch H q ∧ IsTrackFrom H q c₂ c₄ ∧
      {v : V | v ∈ P₂} = {v : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ trackEdges q ∧ v = (↑(φ ⟨e, he⟩) : V)}) :
    KnotAppearanceData G P₁ P₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K := by
  have := Fintype.ofFinite W
  classical
  set ψ : H ≃g SimpleGraph.map (Fintype.equivFin W).toEmbedding H :=
    SimpleGraph.Iso.map (Fintype.equivFin W) H with hψ
  set H' := SimpleGraph.map (Fintype.equivFin W).toEmbedding H with hH'
  set φ' := (lineGraphIso ψ).symm.trans φ with hφ'
  have hedge : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet),
      (↑(φ' ⟨Sym2.map ψ e, map_mem_edgeSet ψ e he⟩) : V)
        = (↑(φ ⟨e, he⟩) : V) := phi_bridge ψ φ
  have hcross : ∀ (u v : W) (huv : H.Adj u v) (z : V),
      (∃ he : s(u, v) ∈ H.edgeSet, (↑(φ ⟨s(u, v), he⟩) : V) = z) →
      ∃ he : s(ψ u, ψ v) ∈ H'.edgeSet, (↑(φ' ⟨s(ψ u, ψ v), he⟩) : V) = z := by
    intro u v huv z hz
    obtain ⟨he0, hval⟩ := hz
    have hmem : s(ψ u, ψ v) ∈ H'.edgeSet := ψ.map_adj_iff.mpr huv
    refine ⟨hmem, ?_⟩
    have hsub2 : (⟨s(ψ u, ψ v), hmem⟩ : H'.edgeSet)
        = ⟨Sym2.map ψ s(u, v), map_mem_edgeSet ψ _
            he0⟩ :=
      Subtype.ext (Sym2.map_mk ..).symm
    rw [hsub2, hedge s(u, v) he0, hval]
  refine ⟨Fintype.card W, H', φ',
    ⟨isBipartiteSubdivision_map ψ hsub, ⟨φ'⟩⟩,
    degenerateK4Appearance_of_iso ψ hdeg,
    ψ c₁, ψ c₂, ψ c₃, ψ c₄, fun c => N (ψ.symm c), ?_, ?_,
    ψ.map_adj_iff.mpr h12, ψ.map_adj_iff.mpr h23, ψ.map_adj_iff.mpr h34,
    ψ.map_adj_iff.mpr h41, ?_,
    hcross c₁ c₂ h12 x₁ hx₁, hcross c₂ c₃ h23 y₂ hy₂, hcross c₃ c₄ h34 y₁ hy₁,
    hcross c₄ c₁ h41 x₂ hx₂,
    by simpa using hN₁, by simpa using hN₂, by simpa using hN₃, by simpa using hN₄, ?_, ?_⟩
  · intro c
    dsimp only
    rw [hN (ψ.symm c)]
    ext v
    constructor
    · rintro ⟨e, he, hec, rfl⟩
      refine ⟨Sym2.map ψ e, map_mem_edgeSet ψ e he, ?_,
          ?_⟩
      · have h := (mem_incidentEdges_map ψ (ψ.symm c)
            e).mpr hec
        rwa [RelIso.apply_symm_apply] at h
      · exact (hedge e he).symm
    · rintro ⟨e', he', hec', rfl⟩
      refine ⟨Sym2.map ψ.symm e', map_mem_edgeSet ψ.symm
          e' he', ?_, ?_⟩
      · refine (mem_incidentEdges_map ψ (ψ.symm c) _).mp
            ?_
        rw [sym2_map_symm' ψ, RelIso.apply_symm_apply]
        exact hec'
      · have hb := hedge (Sym2.map ψ.symm e') (map_mem_edgeSet ψ.symm e' he')
        have heq : (⟨Sym2.map ψ (Sym2.map ψ.symm e'),
            map_mem_edgeSet ψ (Sym2.map ψ.symm e') (map_mem_edgeSet ψ.symm e' he')⟩ : H'.edgeSet)
            = ⟨e', he'⟩ := Subtype.ext (sym2_map_symm' ψ e')
        rw [heq] at hb
        exact hb
  · -- nodup
    have := hnd.map (EquivLike.injective ψ)
    simpa using this
  · -- branch-vertices
    rw [branchVertices_image_of_iso ψ, hbv]
    simp [Set.image_insert_eq]
  · obtain ⟨q, hq, ht, hset⟩ := hB₁
    refine ⟨q.map ψ, isBranch_map ψ hq,
      isTrackFrom_map ψ ht, ?_⟩
    rw [hset, ← rungSet_map ψ φ (q.map ψ)]
    simp [List.map_map]
  · obtain ⟨q, hq, ht, hset⟩ := hB₂
    refine ⟨q.map ψ, isBranch_map ψ hq,
      isTrackFrom_map ψ ht, ?_⟩
    rw [hset, ← rungSet_map ψ φ (q.map ψ)]
    simp [List.map_map]

end PaperLib.PerfectGraph
