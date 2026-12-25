/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import Mathlib.Tactic.TypeStar

/-!
# The common setting for breakers

The theorems about 2-breakers and 3-breakers start from the same hypotheses. The graph is Berge, it
has no appearance of `K₄`, no even prism and no 1-breaker, and it has a strongly maximal staircase.
This file collects these hypotheses in one structure and proves the facts about the staircase that
both arguments use.

## Main definitions

* `BreakerSetup`: the hypotheses

## Main results

* `BreakerSetup.odd_banister`: the banister has odd length
* `BreakerSetup.swap`: exchanging the two ends of the staircase

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The common setting for breakers: a Berge graph with no appearance of `K₄`, no even prism and no
1-breaker, and a strongly maximal staircase in it with banister `a₀-R₀-b₀`. -/
structure BreakerSetup (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) :
    Prop extends StronglyMaximalStaircase G A C B a₀ R₀ b₀, OneBreakerFree G

namespace BreakerSetup

variable {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}

/-- The banister has odd length. -/
theorem odd_banister (h : BreakerSetup G A C B a₀ R₀ b₀) : Odd (pathLength R₀) :=
  (odd_rungs_and_odd_banister G h.isBerge h.not_isEvenPrism A C B h.stepConnected
    a₀ b₀ R₀ h.isBanister).2

/-- Exchanging the two ends of the strip and reversing the banister keeps the setting. -/
theorem swap (h : BreakerSetup G A C B a₀ R₀ b₀) : BreakerSetup G B C A b₀ R₀.reverse a₀ :=
  ⟨stronglyMaximalStaircase_swap.mp h.toStronglyMaximalStaircase, h.toOneBreakerFree⟩

end BreakerSetup

end PaperLib.PerfectGraph
