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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Reducing the even prism theorem to three parts

The even prism theorem is proved from three statements about a maximal hyperprism. The first says
that every connected set outside has local attachments, unless there is a balanced skew partition.
The second gives a balanced skew partition from a component attaching only to one triangle side. The
third finishes when all attachments are local.

## Main definitions

* `EvenPrismOutcome`: the three outcomes of the even prism theorem
* `NoNondegenerateK4Appearance`: there is no nondegenerate appearance of `K₄` in `G`
* `MaximalHyperprism`: a hyperprism with the most vertices
* `HyperprismLocalOrSkew`: attachments to a maximal hyperprism are local, or a balanced skew
  partition exists
* `HyperprismSideSkew`: a component attaching to one side gives a balanced skew partition
* `HyperprismLocalOutcome`: local attachments give the outcome

## Main results

* `evenPrismOutcome_of_parts`: the even prism theorem from the three parts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph is an even prism on nine vertices, or admits a proper 2-join, or admits a balanced
skew partition. -/
@[expose] def EvenPrismOutcome (G : SimpleGraph V) : Prop :=
  ((∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃ ∧
      {v : V | v ∈ R₁} ∪ {v : V | v ∈ R₂} ∪ {v : V | v ∈ R₃} = Set.univ) ∧
    Nat.card V = 9) ∨
  AdmitsProper2Join G ∨ AdmitsBalancedSkewPartition G

/-- There is no nondegenerate appearance of `K₄` in `G`. -/
@[expose] def NoNondegenerateK4Appearance (G : SimpleGraph V) : Prop :=
  ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
    IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
      NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H

/-- The hyperprism given by `A`, `B`, `C` has at least as many vertices as every hyperprism of `G`.
-/
@[expose] def MaximalHyperprism (G : SimpleGraph V) (A B C : Fin 3 → Set V) : Prop :=
  ∀ A' B' C' : Fin 3 → Set V, IsHyperprism G A' B' C' →
    (hyperVerts A' B' C').ncard ≤ (hyperVerts A B C).ncard

/-- For a Berge graph with no nondegenerate appearance of `K₄` and a maximal hyperprism, either `G`
admits a balanced skew partition, or every connected set outside the hyperprism has local
attachments. -/
@[expose] def HyperprismLocalOrSkew (G : SimpleGraph V) : Prop :=
  IsBerge G → NoNondegenerateK4Appearance G → ∀ A B C : Fin 3 → Set V, IsHyperprism G A B C →
    MaximalHyperprism G A B C →
      AdmitsBalancedSkewPartition G ∨
      ∀ F : Set V, ConnectedSet G F → F ⊆ (hyperVerts A B C)ᶜ →
        LocalForHyperprism A B C (attachments G F (hyperVerts A B C))

/-- For a Berge graph and a maximal hyperprism, a nonempty component outside the hyperprism whose
attachments lie in `A 0 ∪ A 1 ∪ A 2` gives a balanced skew partition. -/
@[expose] def HyperprismSideSkew (G : SimpleGraph V) : Prop :=
  IsBerge G → ∀ A B C : Fin 3 → Set V, IsHyperprism G A B C →
    MaximalHyperprism G A B C →
    ∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F → F.Nonempty →
      attachments G F (hyperVerts A B C) ⊆ A 0 ∪ A 1 ∪ A 2 →
      AdmitsBalancedSkewPartition G

/-- For a Berge graph with no nondegenerate appearance of `K₄` and a maximal hyperprism, if every
component outside has its attachments in some `A i ∪ B i ∪ C i`, then the outcome of the even prism
theorem holds. -/
@[expose] def HyperprismLocalOutcome (G : SimpleGraph V) : Prop :=
  IsBerge G → NoNondegenerateK4Appearance G → ∀ A B C : Fin 3 → Set V, IsHyperprism G A B C →
    MaximalHyperprism G A B C →
    (∀ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F →
      ∃ i : Fin 3, attachments G F (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i) →
    EvenPrismOutcome G

omit [Fintype V] [DecidableEq V] in
/-- `hyperVerts` is symmetric in its first two arguments, so the swapped hyperprism inherits
maximality. -/
private theorem hyperVerts_swap (A B C : Fin 3 → Set V) :
    hyperVerts B A C = hyperVerts A B C := by
  have aux : ∀ X Y : Fin 3 → Set V, hyperVerts X Y C ⊆ hyperVerts Y X C := by
    intro X Y x hx
    obtain ⟨i, (h | h) | h⟩ := mem_hyperVerts_iff.mp hx
    · exact mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inr h)⟩
    · exact mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inl h)⟩
    · exact mem_hyperVerts_iff.mpr ⟨i, Or.inr h⟩
  exact Set.Subset.antisymm (aux B A) (aux A B)

omit [Fintype V] [DecidableEq V] in
/-- If `G` is Berge, has an even prism and no nondegenerate appearance of `K₄`, and the three parts
hold, then the outcome of the even prism theorem holds. -/
theorem evenPrismOutcome_of_parts [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (hK4 :
    NoNondegenerateK4Appearance G)
    (hlocalOrSkew : HyperprismLocalOrSkew G) (hside : HyperprismSideSkew G) (hend :
        HyperprismLocalOutcome G)
    (heven : ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) :
    EvenPrismOutcome G := by
  have := Fintype.ofFinite V
  classical
  -- Choose a maximal hyperprism.
  obtain ⟨A, B, C, hH, hmax⟩ :=
    exists_maximal_hyperprism_of_evenPrism heven
  rcases hlocalOrSkew hG hK4 A B C hH hmax with hbal | hlocal
  · exact Or.inr (Or.inr hbal)
  by_cases hAside : ∃ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F ∧ F.Nonempty ∧
      attachments G F (hyperVerts A B C) ⊆ A 0 ∪ A 1 ∪ A 2
  · obtain ⟨F, hF, hFne, hFA⟩ := hAside
    exact Or.inr (Or.inr (hside hG A B C hH hmax F hF hFne hFA))
  by_cases hBside : ∃ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F ∧ F.Nonempty ∧
      attachments G F (hyperVerts A B C) ⊆ B 0 ∪ B 1 ∪ B 2
  · -- Apply the A-side hypothesis to the swapped hyperprism.
    obtain ⟨F, hF, hFne, hFB⟩ := hBside
    have hswap : IsHyperprism G B A C := isHyperprism_swap hH
    have hvs : hyperVerts B A C = hyperVerts A B C := hyperVerts_swap A B C
    have hmax' : MaximalHyperprism G B A C := by
      intro A' B' C' h'
      rw [hvs]
      exact hmax A' B' C' h'
    refine Or.inr (Or.inr (hside hG B A C hswap hmax' F ?_ hFne ?_))
    · rw [hvs]; exact hF
    · rw [hvs]; exact hFB
  -- Every component's attachment set lies inside a single strip.
  refine hend hG hK4 A B C hH hmax ?_
  have hemp : ∃ i : Fin 3, attachments G (∅ : Set V) (hyperVerts A B C) ⊆ A i ∪ B i ∪ C i :=
    ⟨0, fun _ hv => absurd hv.2 (by rintro ⟨_, hf, -⟩; exact hf)⟩
  intro F hF
  rcases hlocal F hF.2.1 hF.1 with h | h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · rcases Set.eq_empty_or_nonempty F with rfl | hFne
    · exact hemp
    · exact absurd ⟨F, hF, hFne, h⟩ hAside
  · rcases Set.eq_empty_or_nonempty F with rfl | hFne
    · exact hemp
    · exact absurd ⟨F, hF, hFne, h⟩ hBside

end PaperLib.PerfectGraph
