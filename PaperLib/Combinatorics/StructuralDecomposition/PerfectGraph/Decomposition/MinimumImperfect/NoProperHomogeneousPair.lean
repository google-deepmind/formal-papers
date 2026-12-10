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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.HomogeneousPair.Colouring
import Mathlib.Tactic.TypeStar

/-!
# Minimum imperfect graphs have no proper homogeneous pair

Chvátal and Sbihi showed that a minimum imperfect graph admits no proper homogeneous pair. This is
one of the facts that turn the decomposition theorem for Berge graphs into the strong perfect graph
theorem. The proof is in the files on homogeneous pairs. Two small gadget graphs built from the pair
are perfect, and weighted covers of them by stable sets fit together into a colouring of the graph
with as many colours as its clique number. A minimum imperfect graph has no such colouring.

## Main results

* `not_admitsProperHomogeneousPair_of_minimumImperfect`: no proper homogeneous pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* V. Chvátal, N. Sbihi, *Bull-free Berge graphs are perfect*, Graphs Combin. 3 (1987) 127–139,
  doi:10.1007/BF01788536
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- A minimum imperfect graph admits no proper homogeneous pair. This is a result of Chvátal and
Sbihi. -/
theorem not_admitsProperHomogeneousPair_of_minimumImperfect [Finite V]
    (G : SimpleGraph V) (hG : MinimumImperfect G) :
    ¬ AdmitsProperHomogeneousPair G := by
  have := Fintype.ofFinite V
  classical
  rintro ⟨A, B, hAB⟩
  exact false_of_properHomogeneousPair_of_minimumImperfect G hG A B hAB

end PaperLib.PerfectGraph
