/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.DistinctRungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.SelectedStripSeparation
import Mathlib.Tactic.TypeStar

/-!
# Disjoint strip ends give a proper 2-join

Let `G` have a maximal strip system for a 3-connected graph `J`, and suppose every component outside
it attaches to a single strip. This file treats a selected strip whose two end sets are disjoint and
shows that the separation around it is a proper 2-join. A surviving old rung rules out the
exceptional appearance of `K₃,₃`. It is one of the final cases of the result that a Berge graph with
a line graph structure is a line graph or has a decomposition.

## Main results

* `proper2Join_of_disjoint_strip_ends`: the proper 2-join

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `S` be a maximal `J`-strip system of `G`, where `J` is 3-connected, such that every
component outside the system attaches to a single strip. If the two end sets of the selected strip
are disjoint and an old rung survives in it, then the separation around this strip is a proper
2-join of `G`. -/
theorem proper2Join_of_disjoint_strip_ends
    {V U W : Type*} [Finite V] [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hS : IsJStripSystem G J S N)
    (Z : Set V)
    (hZ : Z = (stripSystemVertices J S)ᶜ)
    (hLocal : ∀ F : Set V, IsComponent G Z F → F.Nonempty →
      ∃! T : Set V,
        IsStripOfStripSystem J S T ∧
          (attachments G F (stripSystemVertices J S)).Nonempty ∧
          attachments G F (stripSystemVertices J S) ⊆ T ∧
          ∀ v : U, ¬ attachments G F (stripSystemVertices J S) ⊆ N v)
    (b₁ b₂ : U) (hb₁b₂ : J.Adj b₁ b₂)
    (hselected :
      (∃ R₁ R₂ : List V,
        IsUVRung G J S N b₁ b₂ R₁ ∧ IsUVRung G J S N b₁ b₂ R₂ ∧
          ({x : V | x ∈ R₁} : Set V) ≠ {x : V | x ∈ R₂}) ∨
      ∃ F : Set V, IsComponent G Z F ∧
        (attachments G F (stripSystemVertices J S) ∩ S b₁ b₂).Nonempty)
    (S₀ : U → U → Set V) (N₀ : U → Set V) (R₀ : U → U → List V)
    (H₀ : SimpleGraph W) (hS₀ : IsJStripSystem G J S₀ N₀)
    (hForms : FormsLineGraph G J S₀ N₀ R₀ H₀)
    (hOldRung : IsUVRung G J S N b₁ b₂ (R₀ b₁ b₂))
    (hEndsDisjoint : Disjoint (N b₁ ∩ S b₁ b₂) (N b₂ ∩ S b₁ b₂)) :
    let A : Set V := S b₁ b₂ ∪
      ⋃ (F : Set V) (_ : IsComponent G Z F ∧
        (attachments G F (stripSystemVertices J S) ∩ S b₁ b₂).Nonempty), F
    let B : Set V := Set.univ \ A
    let _A₁ : Set V := N b₁ ∩ S b₁ b₂
    let _A₂ : Set V := N b₂ ∩ S b₁ b₂
    IsProper2Join G A B ∧
      ¬ Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  intro A B A₁ A₂
  obtain ⟨hunion, hdisj, hA₁ne, hA₁sub, hA₂ne, hA₂sub,
      hB₁ne, hB₁sub, hB₁card, hB₂ne, hB₂sub, hB₂card,
      hcross, hcompA, hBconn, hBB₁, hBB₂, hAcard, hBmid, hpathA⟩ :=
    separation_of_selected_strip
      G J hJ S N hS Z hZ hLocal b₁ b₂ hb₁b₂ hselected
  refine ⟨⟨hunion, hdisj, A₁, A₂, N b₁ \ A₁, N b₂ \ A₂,
    hA₁sub, hA₂sub, hB₁sub, hB₂sub, hA₁ne, hA₂ne, hB₁ne, hB₂ne,
    hEndsDisjoint, ?_, hcross, hcompA, ?_, ?_, ?_⟩, ?_⟩
  · -- `B₁` and `B₂` are disjoint: they live in strips at `b₁`, resp. `b₂`, other than
    -- `S_{b₁b₂}`, and distinct strips are disjoint.
    rw [Set.disjoint_left]
    rintro x ⟨hxN₁, hxA₁⟩ ⟨hxN₂, hxA₂⟩
    have hxS : x ∉ S b₁ b₂ := fun h => hxA₁ ⟨hxN₁, h⟩
    exact hxS
      (N_inter_N_subset_strip hS hb₁b₂.ne hb₁b₂
        ⟨hxN₁, hxN₂⟩)
  · -- `B` is connected, so it is its own unique component.
    intro C hC
    have hCB : B = C := hC.2.2 B hC.1 (subset_refl B) hBconn
    rw [← hCB]
    exact ⟨hBB₁, hBB₂⟩
  · -- The odd-path bullet on the `A` side is vacuous by `hpathA`.
    intro a b ha hb p hp hpA
    exact absurd ⟨p, hp, hpA⟩ (hpathA a b ha hb)
  · -- The odd-path bullet on the `B` side is vacuous because `|B₁| ≥ 2`.
    intro a b ha hb p hp hpB
    exfalso
    rw [ha, Set.ncard_singleton] at hB₁card
    omega
  · -- `H₀` is not `K₃,₃`: the surviving old rung has two distinct ends.
    exact not_iso_k33_of_disjoint_rung_ends
      G J S N S₀ N₀ R₀ H₀ hS₀ hForms b₁ b₂ hb₁b₂ hOldRung hEndsDisjoint

end PaperLib.PerfectGraph
