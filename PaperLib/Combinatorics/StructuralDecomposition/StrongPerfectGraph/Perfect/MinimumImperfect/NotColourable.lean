/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import Mathlib.Tactic.TypeStar

/-!
# A minimum imperfect graph is not `ω`-colourable

A minimum imperfect graph is not perfect, but all its proper induced subgraphs are. So the failure
must happen at the whole graph: its chromatic number exceeds its clique number. This file proves
that it has no colouring with `ω(G)` colours. As a consequence, two nonempty sets that split the
vertices have clique numbers with sum greater than `ω(G)`.

## Main results

* `MinimumImperfect.not_colorable_cliqueNum`: a minimum imperfect graph has no colouring with `ω(G)`
  colours
* `MinimumImperfect.cliqueNum_lt_add`: splitting the vertices of a minimum imperfect graph into two
  nonempty sets increases the sum of the clique numbers

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A minimum imperfect graph has no proper colouring with `ω(G)` colours. Such a colouring would
give `χ(G) = ω(G)`, and together with the proper induced subgraphs, which are perfect, this would
make `G` perfect. -/
theorem MinimumImperfect.not_colorable_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) : ¬ G.Colorable G.cliqueNum := by
  intro hcol
  refine hG.not_isPerfect fun X _ ↦ ?_
  rcases eq_or_ne X Set.univ with rfl | hX
  · -- the `ω`-colouring of `G` gives `χ(G) = ω(G)`
    rw [SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso G),
      SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso G)]
    exact chromaticNumber_eq_cliqueNum_of_colorable hcol
  · exact chromaticNumber_eq_cliqueNum_of_isPerfect _ (hG.isPerfect_induce_of_ne_univ hX)

/-- Let `G` be minimum imperfect, and let `X` be a nonempty proper subset of its vertices. Then
`ω(G) < ω(X) + ω(V(G) \ X)`. The subgraphs induced on `X` and on its complement are perfect. So
otherwise colourings of the two parts with disjoint sets of colours give a colouring of `G` with
`ω(G)` colours. -/
theorem MinimumImperfect.cliqueNum_lt_add {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) {X : Set V} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    G.cliqueNum < (G.induce X).cliqueNum + (G.induce Xᶜ).cliqueNum := by
  by_contra hle
  have hperf : ∀ Y : Set V, Yᶜ.Nonempty → (G.induce Y).Colorable (G.induce Y).cliqueNum :=
    fun Y hY => colorable_cliqueNum_of_isPerfect _
      (hG.isPerfect_induce_of_ne_univ (Set.nonempty_compl.mp hY))
  exact hG.not_colorable_cliqueNum ((SimpleGraph.colorable_of_union_induce
    (fun v => em (v ∈ X)) (hperf X hXc) (hperf Xᶜ (by rwa [compl_compl]))).mono (not_lt.mp hle))

end PaperLib.PerfectGraph
