/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.AppearanceTransport
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import Mathlib.Tactic.TypeStar

/-!
# Moving the glued subdivision to `Fin n`

The glued graph lives on its own vertex type, while the line graphs in the statements come from
graphs on `Fin n`. This file moves a bipartite subdivision along a bijection with `Fin n`. If `Hs`
is a bipartite subdivision of `J` whose line graph is isomorphic to the subgraph of `G` induced on
`K`, then the same holds for some graph `H` on `Fin n`.

## Main results

* `exists_isBipartiteSubdivision_fin_of_iso`: the subdivision on `Fin n`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let `Hs` be a bipartite subdivision of `J` on a finite type, whose line graph is isomorphic to
the subgraph of `G` induced on `K`. Then for some `n` there is a bipartite subdivision `H` of `J` on
`Fin n` whose line graph is isomorphic to the same subgraph. -/
theorem exists_isBipartiteSubdivision_fin_of_iso {U Wt : Type*} [Finite Wt]
    (G : SimpleGraph V) (J : SimpleGraph U) (K : Set V) (Hs : SimpleGraph Wt)
    (hsub : IsSubdivision J Hs) (hbip : Hs.IsBipartite)
    (hiso : Nonempty (Hs.lineGraph ≃g G.induce K)) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision J H ∧ Nonempty (H.lineGraph ≃g G.induce K) := by
  classical
  let : Fintype Wt := Fintype.ofFinite Wt
  obtain ⟨H, ⟨ψ⟩⟩ := exists_iso_fin Hs
  obtain ⟨φ⟩ := hiso
  exact ⟨Nat.card Wt, H,
    isBipartiteSubdivision_map ψ ⟨hsub, hbip⟩,
    ⟨(lineGraphIso ψ).symm.trans φ⟩⟩

end PaperLib.PerfectGraph
