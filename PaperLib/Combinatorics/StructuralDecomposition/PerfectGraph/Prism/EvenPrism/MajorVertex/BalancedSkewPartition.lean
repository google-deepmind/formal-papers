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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.MajorVertex.BalancedSkewFromChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.MajorAnticonnectedSaturates
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# A major vertex for an even prism

Assume there is no nondegenerate appearance of `K₄`. If some vertex is major for an even prism, then
the graph admits a balanced skew partition.

## Main results

* `balancedSkewPartition_of_major_evenPrism`: a major vertex gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge such that there is no nondegenerate appearance of `K₄` in `G`. If some vertex
is major for an even prism of `G`, then `G` admits a balanced skew partition. This is statement 10.5
of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_major_evenPrism [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (a b : Fin 3 → V) (R₁ R₂ R₃ : List V) (v : V)
    (hprism : IsEvenPrism G a b R₁ R₂ R₃)
    (hv : MajorForPrism G a b v) :
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite V
  classical
  let R₀ : Fin 3 → List V := ![R₁, R₂, R₃]
  obtain ⟨α, β, R, Y, ⟨hchosen, hYne, hYanti, hYmajor⟩, hmin, hmax⟩ :=
    exists_optimal_evenPrismMajorChoice G a b R₀ v hprism hv
  have hchosen0 := hchosen
  obtain ⟨hform, hev0, hev1, hev2⟩ := hchosen
  have heven : ∀ j : Fin 3, Even (pathLength (R j)) := by
    intro j
    fin_cases j
    exacts [hev0, hev1, hev2]
  have hYoutside : ∀ i : Fin 3, ∀ x ∈ R i, x ∉ Y := by
    intro i x hxR hxY
    apply major_not_mem_evenPrism G α β R hchosen0 x (hYmajor x hxY)
    fin_cases i
    exacts [Or.inl (Or.inl hxR), Or.inl (Or.inr hxR), Or.inr hxR]
  have hlength : ∀ i : Fin 3, 1 < pathLength (R i) := by
    intro i
    have hlist := formPrism_two_le_length hform i
    have hpos : 1 ≤ pathLength (R i) := by simp only [pathLength]; omega
    obtain ⟨k, hk⟩ := heven i
    omega
  have hsat : SaturatesPrism α β {x : V | VertexComplete G x Y} :=
    saturatesPrism_of_major_anticonnected G hG Y hYanti α β
      (R 0) (R 1) (R 2) hform (hYoutside 0) (hYoutside 1)
      (hYoutside 2) (hlength 0) (hlength 1) (hlength 2) hYmajor
  have hαpairs := two_members_of_saturated_triple α {x : V | VertexComplete G x Y} hsat.1
  have hβpairs := two_members_of_saturated_triple β {x : V | VertexComplete G x Y} hsat.2
  obtain ⟨i, hαi, hβi⟩ : ∃ i : Fin 3,
      VertexComplete G (α i) Y ∧ VertexComplete G (β i) Y := by
    rcases hαpairs with hα01 | hα02 | hα12 <;>
      rcases hβpairs with hβ01 | hβ02 | hβ12
    · exact ⟨0, hα01.1, hβ01.1⟩
    · exact ⟨0, hα01.1, hβ02.1⟩
    · exact ⟨1, hα01.2, hβ12.1⟩
    · exact ⟨0, hα02.1, hβ01.1⟩
    · exact ⟨0, hα02.1, hβ02.1⟩
    · exact ⟨2, hα02.2, hβ12.2⟩
    · exact ⟨1, hα12.1, hβ01.2⟩
    · exact ⟨2, hα12.2, hβ02.2⟩
    · exact ⟨1, hα12.1, hβ12.1⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  let α' : Fin 3 → V := fun j ↦ α (σ j)
  let β' : Fin 3 → V := fun j ↦ β (σ j)
  let R' : Fin 3 → List V := fun j ↦ R (σ j)
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  have hprism' : IsEvenPrism G α' β' (R' 0) (R' 1) (R' 2) :=
    ⟨formPrism_perm hform σ, heven (σ 0), heven (σ 1), heven (σ 2)⟩
  have hYmajor' : ∀ y ∈ Y, MajorForPrism G α' β' y := fun y hy ↦
    (majorForPrism_perm σ).mpr (hYmajor y hy)
  have hmax' : ∀ Z : Set V, Y ⊆ Z → AnticonnectedSet G Z →
      (∀ z ∈ Z, MajorForPrism G α' β' z) → Z = Y := fun Z hYZ hZanti hZmajor ↦
    hmax Z hYZ hZanti fun z hz ↦ (majorForPrism_perm σ).mp (hZmajor z hz)
  have hmin' : ∀ (a' b' : Fin 3 → V) (Q : Fin 3 → List V) (Z : Set V),
      EvenPrismMajorChoice G a' b' Q Z →
        triangleCompleteCount G α' β' Y ≤ triangleCompleteCount G a' b' Z := by
    intro a' b' Q Z hgood'
    rw [triangleCompleteCount_perm G α β Y σ]
    exact hmin a' b' Q Z hgood'
  have hsat' : SaturatesPrism α' β' {x : V | VertexComplete G x Y} :=
    (saturatesPrism_perm σ).mpr hsat
  have hα0 : VertexComplete G (α' 0) Y := by
    dsimp only [α']
    rwa [hσ0]
  have hβ0 : VertexComplete G (β' 0) Y := by
    dsimp only [β']
    rwa [hσ0]
  exact balancedSkewPartition_of_optimal_choice G hG hK4 α' β' R' Y
    hprism' hYne hYanti hYmajor' hmax' hmin' hsat' hα0 hβ0

end PaperLib.PerfectGraph
