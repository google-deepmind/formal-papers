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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Regions.ComponentAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Regions.VertexClasses
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The components outside a staircase

Let `(A, C, B)` with banister `a₀-R₀-b₀` be a strongly maximal staircase in a Berge graph `H`. Let
`A₀` be the left-stars, `B₀` the right-stars, `N` the `(A ∪ B)`-complete vertices, and `H₀` the
remaining vertices outside the strip. Let `M` be the union of the components of `H₀` with no
attachment in the strip and `D` the union of the others. Suppose `H` has no appearance of `K₄`, no
even prism, no 1-breaker and no 3-breaker. Suppose also that `H` has no balanced skew partition and
`R₀` has odd length. This file shows that a component of `H₀` with an attachment in the strip
attaches only in the strip, and in both `A ∪ C` and `B ∪ C`. The eight classes `A, B, C, D, A₀, B₀,
N, M` partition the vertices, the interior of the banister lies in `M`, every component in `M`
attaches to both `A₀` and `B₀`, and every component in `D` attaches to neither.

## Main results

* `components_of_stronglyMaximalStaircase`: the structure of the components

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Two components of `H₀` sharing a vertex are equal. -/
private theorem eq_of_isComponent_mem {V : Type*} {H : SimpleGraph V} {H₀ F F' : Set V}
    (hF : IsComponent H H₀ F) (hF' : IsComponent H H₀ F') {v : V} (hv : v ∈ F) (hv' : v ∈ F') :
    F = F' := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_of_isComponent H hF hF' hne) hv hv'

/-- The eight vertex classes `A, B, C, D, A₀, B₀, N, M` are pairwise disjoint and cover `V`. -/
private theorem staircase_classes_disjoint_and_cover {V : Type*} [Finite V]
    (H : SimpleGraph V) {A C B A₀ B₀ N : Set V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA₀B₀ : Disjoint A₀ B₀) (hA₀N : Disjoint A₀ N) (hB₀N : Disjoint B₀ N)
    (hA₀VS : Disjoint A₀ (A ∪ B ∪ C)) (hB₀VS : Disjoint B₀ (A ∪ B ∪ C))
    (hNVS : Disjoint N (A ∪ B ∪ C)) :
    let VS : Set V := A ∪ B ∪ C
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    let M : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      attachments H F VS = ∅}
    let D : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      (attachments H F VS).Nonempty}
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint A A₀ ∧ Disjoint A B₀ ∧
      Disjoint A N ∧ Disjoint A M ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint B A₀ ∧
      Disjoint B B₀ ∧ Disjoint B N ∧ Disjoint B M ∧ Disjoint C D ∧ Disjoint C A₀ ∧
      Disjoint C B₀ ∧ Disjoint C N ∧ Disjoint C M ∧ Disjoint D A₀ ∧ Disjoint D B₀ ∧
      Disjoint D N ∧ Disjoint D M ∧ Disjoint A₀ B₀ ∧ Disjoint A₀ N ∧ Disjoint A₀ M ∧
      Disjoint B₀ N ∧ Disjoint B₀ M ∧ Disjoint N M ∧
      A ∪ B ∪ C ∪ D ∪ A₀ ∪ B₀ ∪ N ∪ M = Set.univ := by
  classical
  intro VS H₀ M D
  have hMH₀ : M ⊆ H₀ := fun _ ⟨_, hF, hvF, _⟩ => hF.1 hvF
  have hDH₀ : D ⊆ H₀ := fun _ ⟨_, hF, hvF, _⟩ => hF.1 hvF
  have hH₀_VS : Disjoint H₀ VS := Set.disjoint_left.mpr fun _ hv h =>
    hv.2 (Or.inl (Or.inl (Or.inl h)))
  have hH₀_A₀ : Disjoint H₀ A₀ := Set.disjoint_left.mpr fun _ hv h =>
    hv.2 (Or.inl (Or.inl (Or.inr h)))
  have hH₀_B₀ : Disjoint H₀ B₀ := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl (Or.inr h))
  have hH₀_N : Disjoint H₀ N := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inr h)
  have hAVS : A ⊆ VS := fun _ h => Or.inl (Or.inl h)
  have hBVS : B ⊆ VS := fun _ h => Or.inl (Or.inr h)
  have hCVS : C ⊆ VS := fun _ h => Or.inr h
  have hDM : Disjoint D M := Set.disjoint_left.mpr fun v ⟨F, hF, hvF, hatt⟩
      ⟨F', hF', hvF', hatt'⟩ => by
    rw [eq_of_isComponent_mem hF hF' hvF hvF'] at hatt
    obtain ⟨x, hx⟩ := hatt
    exact Set.notMem_empty x (hatt'.subset hx)
  have huniv : A ∪ B ∪ C ∪ D ∪ A₀ ∪ B₀ ∪ N ∪ M = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    by_cases h1 : v ∈ VS ∪ A₀ ∪ B₀ ∪ N
    · rcases h1 with (((((h | h) | h) | h) | h) | h) <;> simp only [Set.mem_union] <;> tauto
    · obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem H H₀ (⟨trivial, h1⟩ : v ∈ H₀)
      by_cases hatt : (attachments H F VS).Nonempty
      · have hvD : v ∈ D := ⟨F, hF, hvF, hatt⟩
        simp only [Set.mem_union]; tauto
      · have hvM : v ∈ M := ⟨F, hF, hvF, Set.not_nonempty_iff_eq_empty.mp hatt⟩
        simp only [Set.mem_union]; tauto
  exact ⟨hAB, hAC,
    Set.disjoint_of_subset hAVS hDH₀ hH₀_VS.symm,
    Set.disjoint_of_subset_left hAVS hA₀VS.symm,
    Set.disjoint_of_subset_left hAVS hB₀VS.symm,
    Set.disjoint_of_subset_left hAVS hNVS.symm,
    Set.disjoint_of_subset hAVS hMH₀ hH₀_VS.symm,
    hBC,
    Set.disjoint_of_subset hBVS hDH₀ hH₀_VS.symm,
    Set.disjoint_of_subset_left hBVS hA₀VS.symm,
    Set.disjoint_of_subset_left hBVS hB₀VS.symm,
    Set.disjoint_of_subset_left hBVS hNVS.symm,
    Set.disjoint_of_subset hBVS hMH₀ hH₀_VS.symm,
    Set.disjoint_of_subset hCVS hDH₀ hH₀_VS.symm,
    Set.disjoint_of_subset_left hCVS hA₀VS.symm,
    Set.disjoint_of_subset_left hCVS hB₀VS.symm,
    Set.disjoint_of_subset_left hCVS hNVS.symm,
    Set.disjoint_of_subset hCVS hMH₀ hH₀_VS.symm,
    Set.disjoint_of_subset_left hDH₀ hH₀_A₀,
    Set.disjoint_of_subset_left hDH₀ hH₀_B₀,
    Set.disjoint_of_subset_left hDH₀ hH₀_N,
    hDM, hA₀B₀, hA₀N,
    Set.disjoint_of_subset_right hMH₀ hH₀_A₀.symm,
    hB₀N,
    Set.disjoint_of_subset_right hMH₀ hH₀_B₀.symm,
    Set.disjoint_of_subset_right hMH₀ hH₀_N.symm,
    huniv⟩

/-- Under the hypotheses above, with no balanced skew partition: a nonempty component of `H₀` with
an attachment in the strip has all its attachments among `A₀ ∪ B₀` and the strip in the strip, and
meets both `A ∪ C` and `B ∪ C`. The eight classes `A, B, C, D, A₀, B₀, N, M` are pairwise
disjoint and cover the vertices. The interior of `R₀` is nonempty and lies in `M`. Every component
in `M` has attachments in both `A₀` and `B₀`, and every component in `D` has none in `A₀ ∪ B₀` and
some in both `A ∪ C` and `B ∪ C`. -/
theorem components_of_stronglyMaximalStaircase
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism H s t R₁ R₂ R₃)
    (h1breaker : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker H A' C' B' F Q)
    (h3breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' x : V),
      IsThreeBreaker H A' C' B' a₀' R₀' b₀' x)
    (hskew : ¬ AdmitsBalancedSkewPartition H)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀) :
    let VS : Set V := A ∪ B ∪ C
    let A₀ : Set V := {v : V | IsLeftStar H A C B v}
    let B₀ : Set V := {v : V | IsRightStar H A C B v}
    let N : Set V := {v : V | VertexComplete H v (A ∪ B)}
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    let M : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      attachments H F VS = ∅}
    let D : Set V := {v : V | ∃ F : Set V, IsComponent H H₀ F ∧ v ∈ F ∧
      (attachments H F VS).Nonempty}
    (∀ F : Set V, F.Nonempty → IsComponent H H₀ F →
      (attachments H F (VS ∪ A₀ ∪ B₀) ∩ VS).Nonempty →
      attachments H F (VS ∪ A₀ ∪ B₀) ⊆ VS ∧
        (attachments H F (VS ∪ A₀ ∪ B₀) ∩ (A ∪ C)).Nonempty ∧
        (attachments H F (VS ∪ A₀ ∪ B₀) ∩ (B ∪ C)).Nonempty) ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint A A₀ ∧ Disjoint A B₀ ∧
      Disjoint A N ∧ Disjoint A M ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint B A₀ ∧
      Disjoint B B₀ ∧ Disjoint B N ∧ Disjoint B M ∧ Disjoint C D ∧ Disjoint C A₀ ∧
      Disjoint C B₀ ∧ Disjoint C N ∧ Disjoint C M ∧ Disjoint D A₀ ∧ Disjoint D B₀ ∧
      Disjoint D N ∧ Disjoint D M ∧ Disjoint A₀ B₀ ∧ Disjoint A₀ N ∧ Disjoint A₀ M ∧
      Disjoint B₀ N ∧ Disjoint B₀ M ∧ Disjoint N M ∧
      A ∪ B ∪ C ∪ D ∪ A₀ ∪ B₀ ∪ N ∪ M = Set.univ ∧
    ({v : V | v ∈ interior R₀}).Nonempty ∧ {v : V | v ∈ interior R₀} ⊆ M ∧ M.Nonempty ∧
    (∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ M →
      (attachments H F A₀).Nonempty ∧ (attachments H F B₀).Nonempty) ∧
    (∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ D →
      attachments H F (A₀ ∪ B₀) = ∅ ∧
        (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty) := by
  classical
  intro VS A₀ B₀ N H₀ M D
  have hDichotomy := component_attachments_dichotomy H hBerge hK4 heven
    h1breaker h3breaker hskew A C B a₀ b₀ R₀ hstairs
  have hInt := banister_component_no_strip_attachment H hBerge
    hK4 heven h1breaker h3breaker hskew A C B a₀ b₀ R₀ hstairs
  have hStars := component_attaches_both_stars H hBerge hK4
    heven h1breaker h3breaker hskew A C B a₀ b₀ R₀ hstairs
  obtain ⟨⟨hA₀B₀, hA₀N, hB₀N⟩, ⟨hA₀VS, hB₀VS, hNVS⟩, _, _, _, _, hclInt⟩ :=
    vertex_classes_of_stronglyMaximalStaircase H hBerge hK4 heven h1breaker h3breaker
      A C B a₀ b₀ R₀ hstairs
  have hsc : StepConnected H A C B := hstairs.1.1.stepConnected
  have hpath : IsPathFrom H R₀ a₀ b₀ := hstairs.1.1.isBanister.isPathFrom
  have hpart := staircase_classes_disjoint_and_cover H hsc.disjoint.1 hsc.disjoint.2.1
    hsc.disjoint.2.2 hA₀B₀ hA₀N hB₀N hA₀VS hB₀VS hNVS
  have hposi : 0 < (interior R₀).length := by
    have := hstairs.1.1.three_le_length
    have := length_eq_pathLength_add_one hpath.isPathList
    have := length_interior R₀
    omega
  have hintNe : ({v : V | v ∈ interior R₀}).Nonempty :=
    ⟨(interior R₀)[0]'hposi, List.getElem_mem hposi⟩
  have hintM : {v : V | v ∈ interior R₀} ⊆ M := fun v hv => by
    obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem H H₀ (hclInt hv)
    exact ⟨F, hF, hvF, hInt F hF ⟨v, hv, hvF⟩⟩
  have hdpart : ∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ M →
      (attachments H F A₀).Nonempty ∧ (attachments H F B₀).Nonempty := by
    intro F ⟨v, hv⟩ hF hFM
    obtain ⟨F', hF', hvF', hatt⟩ := hFM hv
    exact hStars F ⟨v, hv⟩ hF (eq_of_isComponent_mem hF hF' hv hvF' ▸ hatt)
  have hepart : ∀ F : Set V, F.Nonempty → IsComponent H H₀ F → F ⊆ D →
      attachments H F (A₀ ∪ B₀) = ∅ ∧
        (attachments H F (A ∪ C)).Nonempty ∧ (attachments H F (B ∪ C)).Nonempty := by
    intro F ⟨v, hv⟩ hF hFD
    obtain ⟨F', hF', hvF', hatt⟩ := hFD hv
    obtain ⟨w, hwVS, hwn⟩ := eq_of_isComponent_mem hF hF' hv hvF' ▸ hatt
    obtain ⟨hsub, ⟨x₁, hx₁, hx₁'⟩, ⟨x₂, hx₂, hx₂'⟩⟩ :=
      hDichotomy F ⟨v, hv⟩ hF ⟨w, ⟨Or.inl (Or.inl hwVS), hwn⟩, hwVS⟩
    refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxAB, hxN⟩ => ?_,
      ⟨x₁, hx₁', hx₁.2⟩, ⟨x₂, hx₂', hx₂.2⟩⟩
    have hxVS := hsub ⟨hxAB.elim (fun h => Or.inl (Or.inr h)) Or.inr, hxN⟩
    exact hxAB.elim (fun h => Set.disjoint_left.mp hA₀VS h hxVS)
      (fun h => Set.disjoint_left.mp hB₀VS h hxVS)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28, huniv⟩ := hpart
  exact ⟨hDichotomy, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, huniv, hintNe, hintM,
    hintNe.mono hintM, hdpart, hepart⟩

end PaperLib.PerfectGraph
