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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.K4AppearanceOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.NineVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.ThreeOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Outcomes
import Mathlib.Tactic.TypeStar

/-!
# Recalcitrant graphs lie in `F₅`

A graph is recalcitrant if it is Berge, neither it nor its complement is a line graph of a bipartite
graph, it is not a double split graph, and neither it nor its complement admits a proper 2-join, a
proper homogeneous pair or a balanced skew partition. This file shows that every recalcitrant graph
lies in `F₅`, that is, neither it nor its complement has an appearance of `K₄` or a long prism. It
follows from the theorems on long prisms and on appearances of `K₄`.

## Main results

* `Recalcitrant.inF5`: recalcitrant graphs are in `F₅`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The complement of a recalcitrant graph is recalcitrant. -/
private theorem Recalcitrant.compl (h : Recalcitrant G) : Recalcitrant Gᶜ where
  isBerge := h.isBerge.compl
  not_isLineGraphOfBipartite := h.not_isLineGraphOfBipartite_compl
  not_isLineGraphOfBipartite_compl := (compl_compl G).symm ▸ h.not_isLineGraphOfBipartite
  not_isDoubleSplitGraph h' := h.not_isDoubleSplitGraph (by
    simpa only [compl_compl] using h'.compl)
  not_admitsProper2Join := h.not_admitsProper2Join_compl
  not_admitsProper2Join_compl := (compl_compl G).symm ▸ h.not_admitsProper2Join
  not_admitsProperHomogeneousPair :=
    mt admitsProperHomogeneousPair_compl.mp h.not_admitsProperHomogeneousPair
  not_admitsBalancedSkewPartition :=
    mt admitsBalancedSkewPartition_compl.mp h.not_admitsBalancedSkewPartition

variable [Finite V]

/-- A recalcitrant graph has no appearance of `K₄`. -/
private theorem Recalcitrant.not_appears (h : Recalcitrant G) :
    ¬ Appears G (⊤ : SimpleGraph (Fin 4)) := by
  obtain ⟨hBerge, hlg, hlgc, hds, h2j, h2jc, -, hsk⟩ := h
  intro happ
  rcases lineGraph_or_doubleSplit_or_decomposition_of_k4_appearance G hBerge happ with
    (h | h) | h | (h | h) | h
  exacts [hlg h, hlgc h, hds h, h2j h, h2jc h, hsk h]

/-- A recalcitrant graph has no long prism. -/
private theorem Recalcitrant.not_isLongPrism (h : Recalcitrant G) :
    ¬ ∃ a b R, IsLongPrism G a b R := by
  have hK4 := h.not_appears
  have hK4c := h.compl.not_appears
  obtain ⟨hBerge, hlg, -, -, h2j, h2jc, hhp, hsk⟩ := h
  rintro ⟨a, b, R, hlong⟩
  by_cases heven : ∀ i, Even (pathLength (R i))
  · rcases evenPrism_or_proper2Join_or_balancedSkewPartition G hBerge
        (noNondegenerateK4Appearance_of_not_appears hK4)
        ⟨a, b, R, hlong.toIsPrism, heven⟩ with h | h | h
    exacts [hlg h.isLineGraphOfBipartite, h2j h, hsk h]
  · rcases proper2Join_or_balancedSkewPartition_or_homogeneousPair_of_longOddPrism G hBerge
        hK4 hK4c ⟨a, b, R, hlong, heven⟩ with
      (h | h) | h | h
    exacts [h2j h, h2jc h, hsk h, hhp h]

/-- Every finite recalcitrant graph lies in `F₅`. -/
theorem Recalcitrant.inF5 {G : SimpleGraph V} (hG : Recalcitrant G) : InF5 G :=
  -- an even prism is long, so `F₄` also follows from there being no long prism
  ⟨⟨⟨hG.isBerge, hG.not_appears, hG.compl.not_appears⟩, fun ⟨_, _, _, he⟩ =>
    hG.not_isLongPrism ⟨_, _, _, he.isLongPrism⟩⟩,
    hG.not_isLongPrism, hG.compl.not_isLongPrism⟩

end PaperLib.PerfectGraph
