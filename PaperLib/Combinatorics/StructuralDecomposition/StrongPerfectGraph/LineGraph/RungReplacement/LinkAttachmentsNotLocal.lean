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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import Mathlib.Tactic.TypeStar

/-!
# The attachments of a link are not local

This file shows that a connected set with neighbours on both sides of the branch has a set of
attachments in `L(H)` that is not local. This is what allows the small attachment theorem to be
applied to it.

## Main results

* `link_attachments_not_local`: the attachments of a link are not local

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- An edge of a branch can contain a branch-vertex only at one of the named ends. -/
private theorem branchVertex_on_branch_edge_is_end {W : Type*} {H : SimpleGraph W}
    {B : List W} {c₁ c₂ v : W} {e : Sym2 W}
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (heB : e ∈ trackEdges B) (hve : v ∈ e) (hv : v ∈ branchVertices H) :
    v = c₁ ∨ v = c₂ := by
  have hvB : v ∈ B := by
    obtain ⟨i, hi, hie⟩ := heB
    rw [hie] at hve
    rcases Sym2.mem_iff.mp hve with h₁ | h₁
    · rw [h₁]
      exact List.getElem_mem _
    · rw [h₁]
      exact List.getElem_mem _
  have hvint : v ∉ interior B := fun hint => hbranch.2.1 v hint hv
  exact mem_ends_of_mem
    hfrom.head?_eq hfrom.getLast?_eq hvB hvint

/-- The attachments of `F` in `L(H)` are not local, since they include a vertex of the rung of the
branch and a vertex of the rest of the appearance outside the two end cliques. -/
theorem link_attachments_not_local {V U W : Type*} [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hlen : 3 ≤ pathLength B)
    (X X₁ Rset S T : Set V)
    (hRset : Rset = {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂))
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (hsmall : (vertexStar G H K φ c₁ \ X).Subsingleton ∧
      (vertexStar G H K φ c₂ \ X).Subsingleton)
    (F : Set V)
    (hSF : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f) (hTF : ∃ t ∈ T, ∃ f ∈ F, G.Adj t f) :
    ¬ LocalForLineGraph H
      {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ attachments G F K} := by
  classical
  let A : Set (Sym2 W) :=
    {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ attachments G F K}
  obtain ⟨s, hsS, fₛ, hfₛF, hsfₛ⟩ := hSF
  have hsS' : s ∈ Rset \ X₁ := by rwa [← hS]
  obtain ⟨eₛ, heₛE, heₛB, hsφ⟩ := by
    rw [hRset] at hsS'
    exact hsS'.1
  have hsK : s ∈ K := by rw [hsφ]; exact Subtype.coe_prop _
  have heₛA : eₛ ∈ A := by
    refine ⟨heₛE, ?_⟩
    rw [← hsφ]
    exact ⟨hsK, fₛ, hfₛF, hsfₛ⟩
  obtain ⟨t, htT, fₜ, hfₜF, htfₜ⟩ := hTF
  have htT' : t ∈ (K \ Rset) \ X₁ := by rwa [← hT]
  let eₜ : H.edgeSet := φ.symm ⟨t, htT'.1.1⟩
  have heₜφ : (↑(φ eₜ) : V) = t := by
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨t, htT'.1.1⟩)
  have heₜB : (eₜ : Sym2 W) ∉ trackEdges B := by
    intro heB
    apply htT'.1.2
    rw [hRset]
    exact ⟨eₜ, eₜ.property, heB, heₜφ.symm⟩
  have heₜA : (eₜ : Sym2 W) ∈ A := by
    refine ⟨eₜ.property, ?_⟩
    rw [heₜφ]
    exact ⟨htT'.1.1, fₜ, hfₜF, htfₜ⟩
  have hst : s ≠ t := by
    intro hst
    apply htT'.1.2
    rw [← hst]
    exact hsS'.1
  intro hlocal
  rcases hlocal with ⟨v, hv, hAv⟩ | ⟨q, hq, hAq⟩
  · have heₛv := hAv heₛA
    have heₜv := hAv heₜA
    rcases branchVertex_on_branch_edge_is_end hbranch hfrom heₛB heₛv.2 hv with hv₁ | hv₂
    · subst v
      have hsN : s ∈ vertexStar G H K φ c₁ := ⟨eₛ, heₛE, heₛv, hsφ⟩
      have htN : t ∈ vertexStar G H K φ c₁ := ⟨eₜ, eₜ.property, heₜv, heₜφ.symm⟩
      have hsX : s ∉ X := fun hsx => hsS'.2 (by rw [hX₁]; exact ⟨hsx, Or.inl hsN⟩)
      have htX : t ∉ X := fun htx => htT'.2 (by rw [hX₁]; exact ⟨htx, Or.inl htN⟩)
      exact hst (hsmall.1 ⟨hsN, hsX⟩ ⟨htN, htX⟩)
    · subst v
      have hsN : s ∈ vertexStar G H K φ c₂ := ⟨eₛ, heₛE, heₛv, hsφ⟩
      have htN : t ∈ vertexStar G H K φ c₂ := ⟨eₜ, eₜ.property, heₜv, heₜφ.symm⟩
      have hsX : s ∉ X := fun hsx => hsS'.2 (by rw [hX₁]; exact ⟨hsx, Or.inr hsN⟩)
      have htX : t ∉ X := fun htx => htT'.2 (by rw [hX₁]; exact ⟨htx, Or.inr htN⟩)
      exact hst (hsmall.2 ⟨hsN, hsX⟩ ⟨htN, htX⟩)
  · have hsub := happ.isBipartiteSubdivision.1
    obtain ⟨ι, R, hι, htrack, hlenR, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
    have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
      three_le_degree_of_three_connected J hJ
    have hBlen : 2 ≤ B.length := by simp only [pathLength] at hlen; omega
    have hqlen : 2 ≤ q.length := by
      obtain ⟨i, hi, -⟩ := hAq heₛA
      omega
    obtain ⟨u, v, huv, hBR⟩ :=
      exists_trackEdges_eq_of_isBranch
        hι htrack hlenR hrev hdisj hnew hcover hedges hdeg hbranch hBlen
    obtain ⟨u', v', hu'v', hqR⟩ :=
      exists_trackEdges_eq_of_isBranch
        hι htrack hlenR hrev hdisj hnew hcover hedges hdeg hq hqlen
    have hpairs : s(u, v) = s(u', v') :=
      trackEdges_disjoint hι htrack hlenR
          hdisj
        u v u' v' huv hu'v' eₛ (hBR ▸ heₛB) (hqR ▸ hAq heₛA)
    have htracks : trackEdges (R u v) = trackEdges (R u' v') := by
      rcases Sym2.eq_iff.mp hpairs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · subst u'
        subst v'
        rfl
      · subst u'
        subst v'
        rw [hrev u v huv, trackEdges_reverse]
    have hqB : trackEdges q = trackEdges B :=
      hqR.trans (htracks.symm.trans hBR.symm)
    exact heₜB (hqB ▸ hAq heₜA)

end PaperLib.PerfectGraph
