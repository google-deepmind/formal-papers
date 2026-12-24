/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ThetaBranchExtension

/-!
# Parity of an added branch

This file shows that adding an even branch between two vertices of the same colour keeps a graph
bipartite. It is used for the enlargement in the odd antipath case of the major attachment theorem.

## Main results

* `bipartite_of_even_extension`: an even branch between vertices of the same colour keeps the host
  bipartite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- An even branch joining two vertices of colour zero keeps the graph bipartite. -/
theorem bipartite_of_even_extension {m n : ℕ} (D : SimpleGraph (Fin m))
    (z z' : Fin m) (col : D.Coloring (Fin 2)) (hz : col z = 0) (hz' : col z' = 0)
    (H : SimpleGraph (Fin n)) (ρ : Fin m → Fin n) (p : List (Fin n))
    (hext : IsBranchExtension D z z' H ρ p) (heven : Even (pathLength p)) :
    H.IsBipartite :=
  bipartite_of_branch_extension col hz (by rw [hz', Nat.even_iff.mp heven]; rfl) hext

end PaperLib.PerfectGraph
