/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar

/-!
# The rim of a wheel has an even number of complete edges

In a Berge graph, the rim of a wheel `(C, Y)` has an even number of `Y`-complete edges. This follows
from the result on a hole and an anticonnected set, since a wheel has two disjoint `Y`-complete
edges and so cannot have exactly two adjacent `Y`-complete vertices. So the facts on wheel parity
apply to the rim.

## Main results

* `IsWheel.even_ncard_listCompleteEdges`: even number of complete edges
* `IsWheel.exists_parity_colouring`: the rim has a parity colouring

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The rim of a wheel `(C, Y)` in a Berge graph has an even number of `Y`-complete edges. -/
theorem IsWheel.even_ncard_listCompleteEdges [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hw : IsWheel G C Y) (hBerge : IsBerge G) : Even (listCompleteEdges G Y C).ncard := by
  obtain ⟨hhole, -, -, hYanti, hCY, a, b, c, d, haC, hbC, hcC, -, hab, hcd, hac, -, hbc, -⟩ := hw
  exact even_completeEdges_of_three hBerge hYanti hhole ⟨haC, hab.2.1⟩ ⟨hbC, hab.2.2⟩
    ⟨hcC, hcd.2.1⟩ hab.1.ne hac hbc

/-- The rim of a wheel in a Berge graph has a parity colouring. -/
theorem IsWheel.exists_parity_colouring [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hw : IsWheel G C Y) (hBerge : IsBerge G) : ∃ π, IsParityColouring G C Y π :=
  hw.isHoleList.exists_parity_colouring (hw.even_ncard_listCompleteEdges hBerge)

end PaperLib.PerfectGraph
