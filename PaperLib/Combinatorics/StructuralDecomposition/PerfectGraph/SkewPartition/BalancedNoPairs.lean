/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Defs
import Mathlib.Tactic.TypeStar

/-!
# Balanced pairs have no path pairs or antipath pairs

A path pair of a skew partition is a component `A₁` and an anticomponent `B₁` joined by an odd path
with ends in `B₁` and interior in `A₁`. An antipath pair is the same with an odd antipath. This file
shows that neither can sit inside a balanced pair `(L, Y)`. It is used in the result on four sets
that gives a balanced skew partition.

## Main results

* `not_isPathPair_and_not_isAntipathPair_of_balanced`: no path pair and no antipath pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `(L, Y)` is balanced, `A₁ ⊆ L` and `B₁ ⊆ Y`, then `(A₁, B₁)` is neither a path pair nor an
antipath pair of the skew partition `(A, B)`. -/
theorem not_isPathPair_and_not_isAntipathPair_of_balanced
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B L Y A₁ B₁ : Set V)
    (hbalanced : Balanced G L Y) (hA₁ : A₁ ⊆ L) (hB₁ : B₁ ⊆ Y) :
    ¬ IsPathPair G A B A₁ B₁ ∧ ¬ IsAntipathPair G A B A₁ B₁ := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro hpair
    obtain ⟨-, -, -, p, u, v, hu, hv, huv, hp, hint, hodd⟩ := hpair
    exact hbalanced.1 u v p (hB₁ hu) (hB₁ hv) huv hp
      (fun x hx => hA₁ (hint x hx)) hodd
  · intro hpair
    obtain ⟨-, -, -, p, u, v, hu, hv, huv, hp, hint, hodd⟩ := hpair
    exact hbalanced.2 u v p (hA₁ hu) (hA₁ hv) huv hp
      (fun x hx => hB₁ (hint x hx)) hodd

end PaperLib.PerfectGraph
