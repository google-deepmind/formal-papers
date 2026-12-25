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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Complement
import Mathlib.Tactic.TypeStar

/-!
# The outcome for degenerate appearances

Let `G` be Berge with no induced `L(K₃,₃)`, such that every appearance of `K₄` in `G` or its
complement is degenerate. The aim is to show that `G` is a double split graph, or `G` admits a
balanced skew partition, or `G` or its complement admits a proper 2-join, or `K₄` appears in neither
`G` nor its complement. This file names this conclusion `DoubleSplitOutcome` and shows that it
passes from the complement to `G`. Each part is kept by complementation, since the complement of a
double split graph is a double split graph, a balanced skew partition of the complement is one of
`G`, and the last two parts are symmetric.

## Main definitions

* `DoubleSplitOutcome`: the four outcomes for degenerate appearances

## Main results

* `DoubleSplitOutcome.of_compl`: the outcome passes from the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The four outcomes: `G` is a double split graph, or `G` admits a balanced skew partition, or `G`
or its complement admits a proper 2-join, or `K₄` appears in neither `G` nor its complement. -/
@[expose] def DoubleSplitOutcome (G : SimpleGraph V) : Prop :=
  IsDoubleSplitGraph G ∨
  AdmitsBalancedSkewPartition G ∨
  (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
  (¬ Appears G (⊤ : SimpleGraph (Fin 4)) ∧ ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4)))

/-- If `DoubleSplitOutcome` holds for the complement of `G`, then it holds for `G`. -/
theorem DoubleSplitOutcome.of_compl {G : SimpleGraph V} (h : DoubleSplitOutcome Gᶜ) :
    DoubleSplitOutcome G := by
  have hcc : Gᶜᶜ = G := compl_compl G
  rcases h with hds | hbsp | h2j | hnoapp
  · exact Or.inl (hcc ▸ hds.compl)
  · exact Or.inr (Or.inl (admitsBalancedSkewPartition_compl.mp hbsp))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rcases h2j with h | h
    · exact Or.inr h
    · exact Or.inl (hcc ▸ h)
  · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
    · exact hcc ▸ hnoapp.2
    · exact hnoapp.1

end PaperLib.PerfectGraph
