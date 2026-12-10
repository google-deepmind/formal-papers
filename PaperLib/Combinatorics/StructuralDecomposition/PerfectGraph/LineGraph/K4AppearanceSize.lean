/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.K4AppearanceCount
import Mathlib.Tactic.TypeStar

/-!
# An appearance of `K₄` needs eight vertices

A bipartite subdivision of `K₄` has at least eight edges, so its line graph has at least eight
vertices. This file shows that a graph in which `K₄` appears has at least eight vertices. It is used
for double split graphs.

## Main results

* `eight_le_card_of_appears_k4`: at least eight vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `K₄` appears in `G`, then `G` has at least eight vertices. -/
theorem eight_le_card_of_appears_k4
    {V : Type*} [Finite V]
    (G : SimpleGraph V)
    (happears : Appears G (⊤ : SimpleGraph (Fin 4))) :
    8 ≤ Nat.card V :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  eight_le_card_of_appears G happears

end PaperLib.PerfectGraph
