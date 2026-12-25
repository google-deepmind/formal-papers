/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/-!
# Paths of both parities

Let `(A, B)` be a skew partition of a Berge graph that is not loose, and let `u, v ∈ B` be
nonadjacent. Two paths from `u` to `v` whose interiors lie in different components of `A` form a
hole, so their lengths have the same parity. Every component of `A` has neighbours of both `u` and
`v`, so any path from `u` to `v` through `A` can be compared with one through another component. So
all these paths have the same parity. The same holds for antipaths, by taking complements.

## Main results

* `even_pathLength_iff_of_not_loose`: all paths through `A` have the same parity
* `even_antipath_iff_of_not_loose`: all antipaths through `B` have the same parity
* `exists_odd_path_in_component`: an odd path through `A` can be moved into any component of `A`
* `isLoose_and_balanced_of_mixed_parity`: both parities occur only if the skew partition is loose

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B : Set V} {u v : V} {p q : List V}

/-- In a Berge graph, two paths with the same nonadjacent ends whose interiors lie in different
components of `A` have lengths of the same parity. -/
private theorem even_pathLength_iff_of_isComponent (hG : IsBerge G)
    {C D : Set V} (hC : IsComponent G A C) (hD : IsComponent G A D) (hCD : C ≠ D)
    (hp : IsPathFrom G p u v) (hpC : ∀ x ∈ interior p, x ∈ C) (hq : IsPathFrom G q u v)
    (hqD : ∀ x ∈ interior q, x ∈ D) : Even (pathLength p) ↔ Even (pathLength q) := by
  rw [← Nat.even_add]
  by_contra h
  rcases exists_mem_interior_or_adj_of_odd_add_pathLength hG hp hq h with ⟨x, hx, hx'⟩ | ⟨x, hx, y,
    hy, hxy⟩
  · exact Set.disjoint_left.mp (hC.disjoint hD hCD) (hpC x hx) (hqD x hx')
  · exact hC.anticomplete hD hCD (hpC x hx) (hqD y hy) hxy

/-- Let `(A, B)` be a skew partition of a Berge graph that is not loose. Any two paths between the
same nonadjacent vertices of `B`, with interiors in `A`, have lengths of the same parity. -/
theorem even_pathLength_iff_of_not_loose (hG : IsBerge G) (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) (hu : u ∈ B) (hv : v ∈ B) (huv : ¬ G.Adj u v)
    (hp : IsPathFrom G p u v) (hpA : ∀ x ∈ interior p, x ∈ A) (hq : IsPathFrom G q u v)
    (hqA : ∀ x ∈ interior q, x ∈ A) : Even (pathLength p) ↔ Even (pathLength q) := by
  rcases eq_or_ne u v with rfl | hne
  · rw [hp.eq_singleton_of_self, hq.eq_singleton_of_self]
  obtain ⟨C, hC, hpC⟩ := hp.isPathList.connectedSet_interior.exists_isComponent_superset hpA
  obtain ⟨D, hD, hqD⟩ := hq.isPathList.connectedSet_interior.exists_isComponent_superset hqA
  rcases eq_or_ne C D with rfl | hCD
  · -- compare both paths with one through another component
    obtain ⟨E, hE, hEC⟩ := exists_isComponent_ne hAB.not_connectedSet C
    obtain ⟨r, hr, hrE⟩ := hE.connectedSet.exists_path_interior_in
      (hAB.exists_adj_of_not_loose hnl hu hE) (hAB.exists_adj_of_not_loose hnl hv hE)
    exact (even_pathLength_iff_of_isComponent hG hC hE hEC.symm hp hpC hr hrE).trans
      (even_pathLength_iff_of_isComponent hG hC hE hEC.symm hq hqD hr hrE).symm
  · exact even_pathLength_iff_of_isComponent hG hC hD hCD hp hpC hq hqD

/-- Let `(A, B)` be a skew partition of a Berge graph that is not loose. Any two antipaths between
the same adjacent vertices of `A`, with interiors in `B`, have lengths of the same parity. -/
theorem even_antipath_iff_of_not_loose (hG : IsBerge G) (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) (hu : u ∈ A) (hv : v ∈ A) (huv : G.Adj u v)
    (hp : IsAntipathFrom G p u v) (hpB : ∀ x ∈ interior p, x ∈ B) (hq : IsAntipathFrom G q u v)
    (hqB : ∀ x ∈ interior q, x ∈ B) : Even (pathLength p) ↔ Even (pathLength q) :=
  even_pathLength_iff_of_not_loose hG.compl (isSkewPartition_compl.mpr hAB)
    (mt IsLooseSkewPartition.of_compl hnl) hu hv (fun h => h.2 huv) hp hpB hq hqB

/-- Let `(A, B)` be a skew partition of a Berge graph that is not loose. If an odd path with
interior in `A` joins two nonadjacent vertices of `B`, then there is one with interior in any given
component of `A`. -/
theorem exists_odd_path_in_component (hG : IsBerge G) (hAB : IsSkewPartition G A B)
    (hnl : ¬ IsLooseSkewPartition G A B) (hu : u ∈ B) (hv : v ∈ B) (huv : ¬ G.Adj u v)
    (hp : IsPathFrom G p u v) (hpA : ∀ x ∈ interior p, x ∈ A) (hodd : Odd (pathLength p))
    {C : Set V} (hC : IsComponent G A C) :
    ∃ q, IsPathFrom G q u v ∧ (∀ x ∈ interior q, x ∈ C) ∧ Odd (pathLength q) := by
  obtain ⟨q, hq, hqC⟩ := hC.connectedSet.exists_path_interior_in
    (hAB.exists_adj_of_not_loose hnl hu hC) (hAB.exists_adj_of_not_loose hnl hv hC)
  refine ⟨q, hq, hqC, ?_⟩
  rwa [← Nat.not_even_iff_odd, even_pathLength_iff_of_not_loose hG hAB hnl hu hv huv hq
    (fun x hx => hC.subset (hqC x hx)) hp hpA, Nat.not_even_iff_odd]

/-- Let `(A, B)` be a skew partition of a Berge graph. If two vertices of `B` are joined by an odd
path and by an even path, both with interior in `A`, then `(A, B)` is loose. -/
private theorem isLoose_of_mixed_parity (hG : IsBerge G) (hAB : IsSkewPartition G A B)
    (hu : u ∈ B) (hv : v ∈ B) (hp : IsPathFrom G p u v) (hpA : ∀ x ∈ interior p, x ∈ A)
    (hodd : Odd (pathLength p)) (hq : IsPathFrom G q u v) (hqA : ∀ x ∈ interior q, x ∈ A)
    (heven : Even (pathLength q)) : IsLooseSkewPartition G A B := by
  by_contra hnl
  have hne : u ≠ v := by rintro rfl; exact hp.not_odd_pathLength_of_ends_eq hodd
  have huv : ¬ G.Adj u v := fun h => by
    rw [hq.adj_ends_iff.mp h] at heven
    exact absurd heven (by decide)
  exact Nat.not_even_iff_odd.mpr hodd
    ((even_pathLength_iff_of_not_loose hG hAB hnl hu hv huv hp hpA hq hqA).mpr heven)

/-- Let `G` be Berge with a skew partition `(A, B)`. Suppose two vertices of `B` are joined by an
odd path and by an even path, both with interior in `A`, or two vertices of `A` are joined by an odd
antipath and by an even antipath, both with interior in `B`. Then `(A, B)` is loose and `G` admits a
balanced skew partition. This is statement 4.3 of Chudnovsky, Robertson, Seymour and Thomas (2006).
-/
theorem isLoose_and_balanced_of_mixed_parity [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V)
    (hAB : IsSkewPartition G A B)
    (h : (∃ (u v : V) (p p' : List V), u ∈ B ∧ v ∈ B ∧
        IsPathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ A) ∧ Odd (pathLength p) ∧
        IsPathFrom G p' u v ∧ (∀ x ∈ interior p', x ∈ A) ∧ Even (pathLength p')) ∨
      (∃ (u v : V) (p p' : List V), u ∈ A ∧ v ∈ A ∧
        IsAntipathFrom G p u v ∧ (∀ x ∈ interior p, x ∈ B) ∧ Odd (pathLength p) ∧
        IsAntipathFrom G p' u v ∧ (∀ x ∈ interior p', x ∈ B) ∧ Even (pathLength p'))) :
    IsLooseSkewPartition G A B ∧ AdmitsBalancedSkewPartition G := by
  have hloose : IsLooseSkewPartition G A B := by
    rcases h with ⟨u, v, p, p', hu, hv, hp, hpA, hodd, hp', hp'A, heven⟩ |
      ⟨u, v, p, p', hu, hv, hp, hpB, hodd, hp', hp'B, heven⟩
    · exact isLoose_of_mixed_parity hG hAB hu hv hp hpA hodd hp' hp'A heven
    · exact IsLooseSkewPartition.of_compl (isLoose_of_mixed_parity hG.compl
        (isSkewPartition_compl.mpr hAB) hu hv hp hpB hodd hp' hp'B heven)
  exact ⟨hloose, balancedSkewPartition_of_loose hG hloose⟩

end PaperLib.PerfectGraph
