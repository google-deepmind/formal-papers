/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K4OrK33Reduction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Realize
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.MinDegreeThree
import Mathlib.Tactic.TypeStar

/-!
# A `K₄` subdivision in a cyclically 3-connected graph

This file shows that every cyclically 3-connected graph has a subgraph that is a subdivision of
`K₄`. Dirac's theorem is applied to the 3-connected graph that `H` subdivides, and the result is
lifted back to `H`.

## Main results

* `hasK4SubdivisionSubgraph_of_cyclicallyThreeConnected`: a cyclically 3-connected graph has a `K₄`
  subdivision

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

/-- A cyclically 3-connected graph has a subgraph that is a subdivision of `K₄`. No bipartiteness is
needed.

This uses G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J.
London Math. Soc. 27 (1952) 85–92. -/
theorem hasK4SubdivisionSubgraph_of_cyclicallyThreeConnected {W : Type*} (H : SimpleGraph W)
    (hc3 : CyclicallyThreeConnected H) : HasK4SubdivisionSubgraph H := by
  obtain ⟨n, J, hJ, hsub⟩ := hc3
  -- `J` is 3-connected, so it has more than three vertices and `Fin n` is nonempty.
  have : Nonempty (Fin n) := by
    have h := hJ.lt_card
    rw [Nat.card_fin] at h
    exact ⟨⟨0, by omega⟩⟩
  -- Apply Dirac's theorem to the 3-connected skeleton `J`.
  obtain ⟨SJ, hSJ⟩ :=
    exists_k4_subdivision_subgraph_of_min_degree_three
      J (fun v => three_le_degree_of_three_connected J hJ v)
  -- Convert the subdivision in `J` to a `K₄` datum, lift it to `H`, and realize it as a subgraph.
  exact exists_subgraph_isSubdivision_of_hasK4Datum
    (hasK4Datum_of_subdivision
      (hasK4Datum_of_subgraph_subdivision SJ hSJ) hsub)

end PaperLib.PerfectGraph
