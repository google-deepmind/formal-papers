/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.BergeStructure
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.NoBalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.NoProperHomogeneousPair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.NoProperTwoJoin
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Perfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import Mathlib.Tactic.TypeStar

/-!
# The strong perfect graph theorem

A graph is perfect if every induced subgraph has chromatic number equal to its clique number. A
graph is Berge if neither the graph nor its complement has an odd hole. This file proves the main
theorem of the development: a finite graph is perfect if and only if it is Berge. Take a Berge graph
that is not perfect, with as few vertices as possible. It is not basic, since basic graphs are
perfect. By the decomposition theorem it has a proper 2-join in the graph or in its complement, a
proper homogeneous pair, or a balanced skew partition, and each of these is impossible for such a
graph. The file also derives the version for graphs on any vertex type and Lovász's theorem that the
complement of a perfect graph is perfect.

## Implementation notes

The proof is adapted from the formalization by Arshia Soltani Moakhar, Iman Gholami, Max Springer,
Mahdi JafariRaviz and MohammadTaghi Hajiaghayi at
https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0). Odd holes and Berge graphs
are defined in `StrongPerfectGraph/Berge.lean`, which this file imports publicly, so files that
import this module see them as before. The supporting files are grouped by topic in the
subdirectories of `StrongPerfectGraph/`: `Basic` (paths, holes and antiholes),
`Perfect` (perfection of the basic classes and of replication), `Decomposition` (the decomposition
theorem and the minimum imperfect graph), `SkewPartition`, `RousselRubio`, `Subdivision`,
`LineGraph`, `DoubleSplit`, `Prism`, `DoubleDiamond` and `Wheel`.

## Main results

* `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite`: every finite Berge graph is perfect
* `PaperLib.SimpleGraph.isPerfect_iff_isBerge`: a graph is perfect if and only if it is Berge
* `PaperLib.SimpleGraph.IsPerfect.compl`: the complement of a perfect graph is perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 1.2)
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

namespace PaperLib.PerfectGraph

/-- There is no minimum imperfect Berge graph. Such a graph is not basic, because basic graphs are
perfect. It admits no proper 2-join, and neither does its complement, which is also a minimum
imperfect Berge graph. It admits no proper homogeneous pair and no balanced skew partition. This
contradicts the decomposition theorem `isBasic_or_decomposition_of_isBerge`. -/
private theorem no_minimumImperfect {W : Type*} [Finite W]
    (G : SimpleGraph W) (hG : MinimumImperfect G) : False := by
  classical
  have hGc : MinimumImperfect Gᶜ := minimumImperfect_compl hG
  rcases isBasic_or_decomposition_of_isBerge G (minimumImperfect_berge hG) with h | (h | h) | h | h
  · exact minimumImperfect_not_perfect hG (isPerfect_of_isBasic G h)
  · exact not_admitsProper2Join_of_minimumImperfect G hG h
  · exact not_admitsProper2Join_of_minimumImperfect Gᶜ hGc h
  · exact not_admitsProperHomogeneousPair_of_minimumImperfect G hG h
  · exact not_admitsBalancedSkewPartition_of_minimumImperfect G hG h

end PaperLib.PerfectGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Strong Perfect Graph Theorem and corollaries -/

section StrongPerfectGraphTheorem

/-- **Strong Perfect Graph Theorem** (Chudnovsky–Robertson–Seymour–Thomas, 2006): every finite
Berge graph is perfect. -/
theorem IsBerge.isPerfect_of_finite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) : G.IsPerfect := by
  by_contra hnP
  -- A Berge graph that is not perfect has a minimum imperfect Berge graph on `Fin n₀` below it.
  obtain ⟨n₀, H₀, hH₀⟩ := PaperLib.PerfectGraph.exists_minimumImperfect G hG hnP
  exact PaperLib.PerfectGraph.no_minimumImperfect H₀ hH₀

/-- **Strong Perfect Graph Theorem (arbitrary vertex type)**: every Berge simple graph on an
arbitrary (possibly infinite) vertex type `V` is Berge-perfect. -/
theorem IsBerge.isPerfect {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) : G.IsPerfect := by
  intro S hS
  have : Finite S := hS.to_subtype
  have huniv := (hG.induce S).isPerfect_of_finite (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _)] at huniv

/-- **Strong Perfect Graph Theorem (biconditional)**: a simple graph `G` on an arbitrary vertex
type `V` is Berge-perfect if and only if it is a Berge graph (contains neither an odd hole nor an
odd antihole). -/
theorem isPerfect_iff_isBerge {V : Type*} {G : SimpleGraph V} : G.IsPerfect ↔ IsBerge G :=
  ⟨IsPerfect.isBerge, IsBerge.isPerfect⟩

/-- **Lovász's Weak Perfect Graph Theorem (forward direction)**: the complement `Gᶜ` of any
Berge-perfect simple graph `G` on an arbitrary vertex type `V` is Berge-perfect. -/
theorem IsPerfect.compl {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect) : Gᶜ.IsPerfect :=
  (IsPerfect.isBerge hG).compl.isPerfect

/-- **Lovász's Weak Perfect Graph Theorem**: a simple graph's complement `Gᶜ` is Berge-perfect if
and only if `G` is Berge-perfect. -/
theorem isPerfect_compl_iff {V : Type*} {G : SimpleGraph V} : Gᶜ.IsPerfect ↔ G.IsPerfect :=
  ⟨fun h ↦ compl_compl G ▸ IsPerfect.compl h, IsPerfect.compl⟩

/-- Every finite Berge simple graph has chromatic number equal to its clique number. -/
theorem IsBerge.chromaticNumber_eq_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) : G.chromaticNumber = G.cliqueNum := by
  have huniv := hG.isPerfect_of_finite (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _)] at huniv

/-- Every finite Berge simple graph is colorable with `G.cliqueNum` colors. -/
theorem IsBerge.colorable_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsBerge G) :
    G.Colorable G.cliqueNum :=
  chromaticNumber_le_iff_colorable.mp hG.chromaticNumber_eq_cliqueNum.le

/-- The complement `Gᶜ` of any chordal simple graph `G` on an arbitrary vertex type `V` is
Berge-perfect. -/
theorem IsChordal.isPerfect_compl {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) :
    Gᶜ.IsPerfect :=
  IsPerfect.compl hG.isPerfect

/-- The complement `Gᶜ` of any `2`-colorable (bipartite) simple graph `G` on an arbitrary vertex
type `V` is Berge-perfect. -/
theorem Colorable.isPerfect_compl_of_two {V : Type*} {G : SimpleGraph V} (hG : G.Colorable 2) :
    Gᶜ.IsPerfect :=
  IsPerfect.compl (Colorable.isPerfect_of_two hG)

end StrongPerfectGraphTheorem

end PaperLib.SimpleGraph
