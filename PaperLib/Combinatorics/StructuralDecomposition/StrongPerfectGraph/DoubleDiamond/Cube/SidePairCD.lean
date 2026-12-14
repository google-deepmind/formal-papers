/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.AttachmentSides
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MaximalCube
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.SidePairAB
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/-!
# No component and anticomponent on the side `C ∪ D`

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
This file shows that no component of `F` has all its attachments in `C ∪ D` while some anticomponent
of `Y` is complete to `C ∪ D`. The argument is the same as for `A ∪ B`.

## Main results

* `false_of_component_and_anticomponent_cd`: no such pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
Then there are not both a nonempty component of `F` whose attachments lie in `C ∪ D` and a nonempty
anticomponent of `Y` complete to `C ∪ D`. -/
theorem false_of_component_and_anticomponent_cd [Finite V] {G : SimpleGraph V} {A B C D F Y : Set V}
    (hG : InF5 G) (hno : ¬ AdmitsBalancedSkewPartition G)
    (hcube : MaximalCube G A B C D)
    (hFdef : F = {v : V | MinorForCube G A B C D v})
    (hYdef : Y = {v : V | MajorForCube G A B C D v})
    (F₁ : Set V) (hF₁ : IsComponent G F F₁) (hF₁ne : F₁.Nonempty)
    (hF₁att : ∀ w ∈ attachments G F₁ (A ∪ B ∪ C ∪ D), w ∈ C ∪ D)
    (Y₁ : Set V) (hY₁ : IsAnticomponent G Y Y₁) (hY₁ne : Y₁.Nonempty)
    (hcomp : G.IsCompleteBetween Y₁ (C ∪ D)) :
    False := by
  classical
  obtain ⟨⟨⟨hBerge, -⟩, -⟩, -⟩ := id hG
  obtain ⟨⟨⟨-, dAC, dAD, dBC, dBD, -⟩, ⟨a', ha'⟩, -, ⟨c', hc'⟩, -⟩, -, -, hsqCD⟩ := hcube.1
  let M : Set V := A ∪ B ∪ (F \ F₁)
  let Xs : Set V := {v : V | v ∉ M ∪ F₁ ∧ VertexComplete G v Y₁}
  have hFmin : ∀ v ∈ F, MinorForCube G A B C D v := by intro v hv; rw [hFdef] at hv; exact hv
  have hYmaj : ∀ v ∈ Y, MajorForCube G A B C D v := by intro v hv; rw [hYdef] at hv; exact hv
  have hFK : ∀ v ∈ F, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hFmin v hv).1
  have hYK : ∀ v ∈ Y, v ∉ A ∪ B ∪ C ∪ D := fun v hv => (hYmaj v hv).1
  have hFYd : ∀ v, v ∈ F → v ∈ Y → False :=
    fun v hvF hvY => not_minor_major hcube.1 (hFmin v hvF) (hYmaj v hvY)
  have hF₁F : F₁ ⊆ F := hF₁.1
  have hY₁Y : Y₁ ⊆ Y := hY₁.1
  -- Every vertex of `C ∪ D` belongs to `Xs`.
  have hCDX : ∀ v ∈ C ∪ D, v ∈ Xs := by
    intro v hv
    have hvK : v ∈ A ∪ B ∪ C ∪ D := hv.elim (fun h => Or.inl (Or.inr h)) Or.inr
    have hvF : v ∉ F := fun hc => hFK v hc hvK
    refine ⟨?_, fun y hy => (hcomp hy hv).symm⟩
    rintro (((hvA | hvB) | hvFd) | hvF₁)
    · exact hv.elim (fun h => Set.disjoint_left.mp dAC hvA h)
        (fun h => Set.disjoint_left.mp dAD hvA h)
    · exact hv.elim (fun h => Set.disjoint_left.mp dBC hvB h)
        (fun h => Set.disjoint_left.mp dBD hvB h)
    · exact hvF hvFd.1
    · exact hvF (hF₁F hvF₁)
  -- There are no edges between `F₁` and `M`.
  have hF₁M : G.IsAntiCompleteBetween F₁ M := by
    rintro f hf m ((hmA | hmB) | hmF) hadj
    · rcases hF₁att _ ⟨Or.inl (Or.inl (Or.inl hmA)), f, hf, hadj.symm⟩ with h | h
      exacts [Set.disjoint_left.mp dAC hmA h, Set.disjoint_left.mp dAD hmA h]
    · rcases hF₁att _ ⟨Or.inl (Or.inl (Or.inr hmB)), f, hf, hadj.symm⟩ with h | h
      exacts [Set.disjoint_left.mp dBC hmB h, Set.disjoint_left.mp dBD hmB h]
    · obtain ⟨P, hP, hmP⟩ := exists_isComponent_mem G F hmF.1
      exact anticomplete_of_isComponent G hP hF₁ (fun he => hmF.2 (he ▸ hmP)) hmP hf hadj.symm
  obtain ⟨c, hc, d, hd, hnadjcd⟩ := exists_nonadj_of_antisquareConnected hsqCD
  have h142 := attachments_two_sides_and_complete_of_minor G hG A B C D hcube F₁
    (fun v hv => hFK v (hF₁F hv)) hF₁.2.1 (fun v hv => hFmin v (hF₁F hv))
    (attachments G F₁ (A ∪ B ∪ C ∪ D)) rfl
  have hloose : ∃ v ∈ Xs ∪ Y₁, VertexAnticomplete G v F₁ ∨ VertexAnticomplete G v M := by
    by_cases hC' : c ∈ attachments G F₁ (A ∪ B ∪ C ∪ D)
    · have hD' : d ∉ attachments G F₁ (A ∪ B ∪ C ∪ D) :=
        fun hcc => hnadjcd (h142.2 ⟨hC', Or.inr hc⟩ ⟨hcc, Or.inr hd⟩)
      exact ⟨d, Or.inl (hCDX d (Or.inr hd)),
        Or.inl fun f hf hadj => hD' ⟨Or.inr hd, f, hf, hadj⟩⟩
    · exact ⟨c, Or.inl (hCDX c (Or.inl hc)),
        Or.inl fun f hf hadj => hC' ⟨Or.inl (Or.inr hc), f, hf, hadj⟩⟩
  refine hno (balancedSkewPartition_of_four_sets G hBerge Xs Y₁ F₁ M
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨c', hCDX c' (Or.inl hc')⟩ hY₁ne hF₁ne ⟨a', Or.inl (Or.inl ha')⟩
    hF₁M (fun _ hv => hv.2) (Or.inl hloose))
  · refine Set.eq_univ_of_forall fun v => ?_
    by_cases hvK : v ∈ A ∪ B ∪ C ∪ D
    · rcases hvK with ((hvA | hvB) | hvC) | hvD
      · exact Or.inr (Or.inl (Or.inl hvA))
      · exact Or.inr (Or.inl (Or.inr hvB))
      · exact Or.inl (Or.inl (Or.inl (hCDX v (Or.inl hvC))))
      · exact Or.inl (Or.inl (Or.inl (hCDX v (Or.inr hvD))))
    · rcases minor_or_major G hG hcube hvK with h | h
      · have hvF : v ∈ F := by rw [hFdef]; exact h
        by_cases hvF₁ : v ∈ F₁
        · exact Or.inl (Or.inr hvF₁)
        · exact Or.inr (Or.inr ⟨hvF, hvF₁⟩)
      · have hvY : v ∈ Y := by rw [hYdef]; exact h
        by_cases hvY₁ : v ∈ Y₁
        · exact Or.inl (Or.inl (Or.inr hvY₁))
        · refine Or.inl (Or.inl (Or.inl ⟨?_, vertexComplete_of_notMem_anticomponent hY₁ hvY hvY₁⟩))
          rintro (((hvA | hvB) | hvFd) | hvF₁)
          · exact hYK v hvY (Or.inl (Or.inl (Or.inl hvA)))
          · exact hYK v hvY (Or.inl (Or.inl (Or.inr hvB)))
          · exact hFYd v hvFd.1 hvY
          · exact hFYd v (hF₁F hvF₁) hvY
  · exact Set.disjoint_left.mpr fun x hxX hxY => G.irrefl (hxX.2 x hxY)
  · exact Set.disjoint_left.mpr fun _ hxX hxF => hxX.1 (Or.inr hxF)
  · exact Set.disjoint_left.mpr fun _ hxX hxM => hxX.1 (Or.inl hxM)
  · exact Set.disjoint_left.mpr fun x hxY hxF => hFYd x (hF₁F hxF) (hY₁Y hxY)
  · exact Set.disjoint_left.mpr (by
      rintro x hxY ((hxA | hxB) | hxF)
      exacts [hYK x (hY₁Y hxY) (Or.inl (Or.inl (Or.inl hxA))),
        hYK x (hY₁Y hxY) (Or.inl (Or.inl (Or.inr hxB))), hFYd x hxF.1 (hY₁Y hxY)])
  · exact Set.disjoint_left.mpr (by
      rintro x hxF ((hxA | hxB) | hxFd)
      exacts [hFK x (hF₁F hxF) (Or.inl (Or.inl (Or.inl hxA))),
        hFK x (hF₁F hxF) (Or.inl (Or.inl (Or.inr hxB))), hxFd.2 hxF])

end PaperLib.PerfectGraph
