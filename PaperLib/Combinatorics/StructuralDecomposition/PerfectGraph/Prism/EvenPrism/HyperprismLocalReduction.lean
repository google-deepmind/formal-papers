/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.HyperprismReduction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.LocalOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.SideSkew
import Mathlib.Tactic.TypeStar

/-!
# The even prism theorem from local attachments

This file supplies two of the three parts of the even prism theorem. So the theorem follows from the
statement that attachments to a maximal hyperprism are local, unless there is a balanced skew
partition.

## Main results

* `evenPrismOutcome_of_hyperprismLocalOrSkew`: the even prism theorem from the locality part

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
private theorem skewFromSide [Finite V] (G : SimpleGraph V) : HyperprismSideSkew G := by
  classical
  have := Fintype.ofFinite V
  intro hG A B C hH _hmax F hF hFne hatt
  exact admitsBalancedSkewPartition_of_attachments_subset_A
    hG hH hF hFne hatt

omit [Fintype V] [DecidableEq V] in
/-- Deduce the even prism outcome when every component outside a maximal hyperprism has local
attachments. -/
private theorem endgame [Finite V] (G : SimpleGraph V) : HyperprismLocalOutcome G := by
  have := Fintype.ofFinite V
  classical
  intro hG _hK4 A B C hH _hmax hloc
  by_cases hemp : ∃ F : Set V, IsComponent G (hyperVerts A B C)ᶜ F ∧
      F.Nonempty ∧ attachments G F (hyperVerts A B C) = ∅
  · -- A component with no attachments attaches trivially inside one triangle side.
    obtain ⟨F, hF, hFne, hFe⟩ := hemp
    exact Or.inr (Or.inr
      (admitsBalancedSkewPartition_of_attachments_subset_A hG hH hF hFne
        (by rw [hFe]; exact Set.empty_subset _)))
  · refine evenPrismOutcome_of_local_attachments hG hH ?_ hloc
    intro F hF hFne
    rw [Set.nonempty_iff_ne_empty]
    intro hcon
    exact hemp ⟨F, hF, hFne, hcon⟩

omit [Fintype V] [DecidableEq V] in
/-- If `G` is Berge, has an even prism and no nondegenerate appearance of `K₄`, and
`HyperprismLocalOrSkew G` holds, then the outcome of the even prism theorem holds. -/
theorem evenPrismOutcome_of_hyperprismLocalOrSkew [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G)
    (hlocalOrSkew : HyperprismLocalOrSkew G)
    (heven : ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃) :
    EvenPrismOutcome G :=
  open scoped Classical in
  evenPrismOutcome_of_parts G hG hK4 hlocalOrSkew (skewFromSide G) (endgame G) heven

end PaperLib.PerfectGraph
