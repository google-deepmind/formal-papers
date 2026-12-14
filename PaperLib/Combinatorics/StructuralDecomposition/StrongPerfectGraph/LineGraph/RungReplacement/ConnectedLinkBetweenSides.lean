/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.ConnectedLinkInduction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# A connected set linking the two sides

This file proves a key step of the overshadowed appearance theorem. A connected set avoiding the
complete vertices that has neighbours both on the rung of the branch and in the rest of the
appearance leads to the conclusion of the theorem.

## Main results

* `enlargement_or_balancedSkewPartition_of_connected_link`: a link between the two sides gives the
  outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `F` be connected and disjoint from `X₀ ∪ X₁ ∪ Y`, with a neighbour of `F` in `S` and a
neighbour of `F` in `T`. Then some `J`-enlargement has a nondegenerate appearance in `G` or `G`
admits a balanced skew partition. -/
theorem enlargement_or_balancedSkewPartition_of_connected_link {V U W : Type*} [Finite V] [Finite
    U] [Finite W]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (Y : Set V) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y)
    (hYmax : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
      (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y)
    (X X₀ X₁ Rset S T : Set V)
    (hX : X = {x : V | VertexComplete G x Y})
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hX₀ : X₀ = X \ K)
    (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂))
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (F : Set V) (hFconn : ConnectedSet G F)
    (hFdisj : ∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y)
    (hSF : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f)
    (hTF : ∃ t ∈ T, ∃ f ∈ F, G.Adj t f) :
    (∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
        ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
          IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') ∨
      AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  let H' : SimpleGraph (Fin (Fintype.card W)) :=
    SimpleGraph.map (Fintype.equivFin W).toEmbedding H
  let ψ : H ≃g H' := SimpleGraph.Iso.map (Fintype.equivFin W) H
  let φ' : H'.lineGraph ≃g G.induce K :=
    (lineGraphIso ψ).symm.trans φ
  let B' : List (Fin (Fintype.card W)) := B.map ψ
  have happ' : IsAppearance G J H' K :=
    isAppearance_map ψ happ φ
  have hbranch' : IsBranch H' B' := by
    exact isBranch_map ψ hbranch
  have hfrom' : IsTrackFrom H' B' (ψ c₁) (ψ c₂) := by
    exact isTrackFrom_map ψ hfrom
  have hodd' : Odd (trackLength B') := by
    simpa [B', trackLength] using hodd
  have hlen' : 3 ≤ trackLength B' := by
    simpa [B', trackLength] using hlen
  have hN (c : W) : vertexStar G H' K φ' (ψ c) = vertexStar G H K φ c := by
    ext x
    constructor
    · rintro ⟨e', he', hec', hx⟩
      have he : Sym2.map ψ.symm e' ∈ H.edgeSet :=
        map_mem_edgeSet ψ.symm e' he'
      have hec : Sym2.map ψ.symm e' ∈ incidentEdges H c := by
        refine (mem_incidentEdges_map ψ c
          (Sym2.map ψ.symm e')).mp ?_
        rw [sym2_map_symm' ψ]
        exact hec'
      refine ⟨Sym2.map ψ.symm e', he, hec, ?_⟩
      have hb := phi_bridge ψ φ (Sym2.map ψ.symm e') he
      rw [show (⟨Sym2.map ψ (Sym2.map ψ.symm e'),
          map_mem_edgeSet ψ (Sym2.map ψ.symm e') he⟩ :
              H'.edgeSet) =
          ⟨e', he'⟩ from Subtype.ext (sym2_map_symm' ψ
              e')] at hb
      exact hx.trans hb
    · rintro ⟨e, he, hec, hx⟩
      refine ⟨Sym2.map ψ e, map_mem_edgeSet ψ e he, ?_,
          ?_⟩
      · exact (mem_incidentEdges_map ψ c e).mpr hec
      · exact hx.trans (phi_bridge ψ φ e he).symm
  have hYdom' : ∀ y ∈ Y,
      IsDominantFor G (vertexStar G H' K φ' (ψ c₁)) (vertexStar G H' K φ' (ψ c₂)) y := by
    intro y hy
    simpa only [hN c₁, hN c₂] using hYdom y hy
  have hYmax' : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
      (∀ y ∈ Y', IsDominantFor G (vertexStar G H' K φ' (ψ c₁))
        (vertexStar G H' K φ' (ψ c₂)) y) → Y' = Y := by
    intro Y' hsub hanti hdom
    apply hYmax Y' hsub hanti
    intro y hy
    simpa only [hN c₁, hN c₂] using hdom y hy
  have hmapback : B'.map ψ.symm = B := by
    simp [B', List.map_map]
  have hRset' : Rset = {x : V | ∃ (e : Sym2 (Fin (Fintype.card W))) (he : e ∈ H'.edgeSet),
      e ∈ trackEdges B' ∧ x = (↑(φ' ⟨e, he⟩) : V)} := by
    rw [hRset]
    rw [← rungSet_map ψ φ B']
    rw [hmapback]
  have hX₁' : X₁ = X ∩
      (vertexStar G H' K φ' (ψ c₁) ∪ vertexStar G H' K φ' (ψ c₂)) := by
    rw [hN c₁, hN c₂]
    exact hX₁
  have hFcard : F.ncard ≤ Fintype.card V := by
    simpa using Set.ncard_le_card F
  exact enlargement_or_balancedSkewPartition_of_link_size_le
    G hG J hJ (Fintype.card V) (Fintype.card W) H' K φ' happ' B' (ψ c₁) (ψ c₂)
      hbranch' hfrom' hodd' hlen' Y hYne hYanti hYdom' hYmax' X X₀ X₁ Rset S T F hX
      hRset' hX₀ hX₁' hS hT hFcard hFconn hFdisj hSF hTF

end PaperLib.PerfectGraph
