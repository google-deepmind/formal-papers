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
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchExternalEdge
import Mathlib.Tactic.TypeStar

/-!
# The two sides are anticomplete

This file shows that the rung side `S` and the other side `T` of the overshadowed appearance
argument have no edges between them. An edge would join two vertices of one end clique, neither in
`X`.

## Main results

* `rung_side_anticomplete_other_side`: the two sides are anticomplete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If each end clique has at most one vertex outside `X`, then `S` and `T` are anticomplete. -/
theorem rung_side_anticomplete_other_side {V W : Type*} [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (X X₁ Rset S T : Set V)
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂))
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (hsmall : (vertexStar G H K φ c₁ \ X).Subsingleton ∧
      (vertexStar G H K φ c₂ \ X).Subsingleton) :
    G.IsAntiCompleteBetween S T := by
  classical
  intro s hsS t htT hst
  have hsS' : s ∈ Rset \ X₁ := by rwa [← hS]
  have htT' : t ∈ (K \ Rset) \ X₁ := by rwa [← hT]
  obtain ⟨eₛ, heₛE, heₛB, hsφ⟩ := by
    rw [hRset] at hsS'
    exact hsS'.1
  have hsK : s ∈ K := by rw [hsφ]; exact Subtype.coe_prop _
  let eₜ : H.edgeSet := φ.symm ⟨t, htT'.1.1⟩
  have heₜφ : (↑(φ eₜ) : V) = t := by
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨t, htT'.1.1⟩)
  have heₜB : (eₜ : Sym2 W) ∉ trackEdges B := by
    intro heB
    apply htT'.1.2
    rw [hRset]
    exact ⟨eₜ, eₜ.property, heB, heₜφ.symm⟩
  have hline : H.lineGraph.Adj ⟨eₛ, heₛE⟩ eₜ := by
    apply φ.map_adj_iff.mp
    -- unfold the goal: the steps below need this form
    change G.Adj (↑(φ ⟨eₛ, heₛE⟩) : V) (↑(φ eₜ) : V)
    rw [← hsφ, heₜφ]
    exact hst
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hline
  obtain ⟨-, w, hweₛ, hweₜ⟩ := hline
  have hwends :=
    external_edge_meets_branch_only_at_ends
      hbranch hfrom heₛB eₜ.property heₜB hweₜ hweₛ
  have hne : s ≠ t := fun h => htT'.1.2 (h ▸ hsS'.1)
  rcases hwends with hw₁ | hw₂
  · subst w
    have hsN : s ∈ vertexStar G H K φ c₁ := ⟨eₛ, heₛE, ⟨heₛE, hweₛ⟩, hsφ⟩
    have htN : t ∈ vertexStar G H K φ c₁ := ⟨eₜ, eₜ.property, ⟨eₜ.property, hweₜ⟩, heₜφ.symm⟩
    have hsX : s ∉ X := fun hsx => hsS'.2 (by rw [hX₁]; exact ⟨hsx, Or.inl hsN⟩)
    have htX : t ∉ X := fun htx => htT'.2 (by rw [hX₁]; exact ⟨htx, Or.inl htN⟩)
    exact hne (hsmall.1 ⟨hsN, hsX⟩ ⟨htN, htX⟩)
  · subst w
    have hsN : s ∈ vertexStar G H K φ c₂ := ⟨eₛ, heₛE, ⟨heₛE, hweₛ⟩, hsφ⟩
    have htN : t ∈ vertexStar G H K φ c₂ := ⟨eₜ, eₜ.property, ⟨eₜ.property, hweₜ⟩, heₜφ.symm⟩
    have hsX : s ∉ X := fun hsx => hsS'.2 (by rw [hX₁]; exact ⟨hsx, Or.inr hsN⟩)
    have htX : t ∉ X := fun htx => htT'.2 (by rw [hX₁]; exact ⟨htx, Or.inr htN⟩)
    exact hne (hsmall.2 ⟨hsN, hsX⟩ ⟨htN, htX⟩)

end PaperLib.PerfectGraph
