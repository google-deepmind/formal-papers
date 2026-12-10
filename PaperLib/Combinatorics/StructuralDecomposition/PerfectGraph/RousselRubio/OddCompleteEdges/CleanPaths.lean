/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Paths with no complete internal vertex

A path of length at least two with complete ends and no complete internal vertex has no complete
edge. If a complete vertex misses its interior, the path is even. In `F₅`, if it is odd, its length
is three.

## Main results

* `no_completeEdge_of_clean`: no complete edge
* `even_of_clean_path`: the path is even
* `pathLength_eq_three_of_odd_clean`: an odd one has length three

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
variable {G : SimpleGraph V} {A : Set V} {P : List V} {u v : V}

/-- A path of length at least two with no `A`-complete internal vertex has no `A`-complete edge. -/
theorem no_completeEdge_of_clean (hP : IsPathFrom G P u v) (hlen : 2 ≤ pathLength P)
    (hclean : ∀ w ∈ interior P, ¬ VertexComplete G w A) :
    ¬ ∃ x ∈ P, ∃ y ∈ P, EdgeComplete G A x y := by
  classical
  have hn : ¬ G.Adj u v := by
    have hh := path_ends_not_adj hP.isPathList (by dsimp only [pathLength] at hlen; omega)
    rw [getElem_zero_of_head? hP.head?_eq (by dsimp only [pathLength] at hlen; omega),
      getElem_last_of_getLast? hP.getLast?_eq (by dsimp only [pathLength] at hlen; omega)] at hh
    exact hh
  have honly : ∀ w ∈ P, VertexComplete G w A → w = u ∨ w = v := by
    intro w hw hc
    by_cases hwu : w = u
    · exact Or.inl hwu
    by_cases hwv : w = v
    · exact Or.inr hwv
    exact (hclean w ((mem_interior_iff_of_pathFrom hP).mpr
      ⟨hw, hwu, hwv⟩) hc).elim
  rintro ⟨x, hx, y, hy, ha, hxA, hyA⟩
  rcases honly x hx hxA with hx | hx <;> rcases honly y hy hyA with hy | hy
  · rw [hx, hy] at ha
    exact G.irrefl ha
  · rw [hx, hy] at ha
    exact hn ha
  · rw [hx, hy] at ha
    exact hn ha.symm
  · rw [hx, hy] at ha
    exact G.irrefl ha

/-- Let `G` be Berge and `A` anticonnected. Let `P` be a path off `A` of length at least two, with
`A`-complete ends and no `A`-complete internal vertex. If some `A`-complete vertex has no neighbour
in the interior of `P`, then `P` has even length. -/
theorem even_of_clean_path [Finite V] (hG : IsBerge G) (hA : AnticonnectedSet G A)
    (hP : IsPathFrom G P u v) (hlen : 2 ≤ pathLength P)
    (hout : ∀ w ∈ P, w ∉ A) (hu : VertexComplete G u A) (hv : VertexComplete G v A)
    (hclean : ∀ w ∈ interior P, ¬ VertexComplete G w A)
    (z : V) (hz : VertexComplete G z A)
    (hzanti : ∀ w ∈ interior P, ¬ G.Adj z w) : Even (pathLength P) := by
  classical
  have := Fintype.ofFinite V
  apply Nat.not_odd_iff_even.mp
  intro ho
  obtain ⟨w, hw, ha⟩ := exists_interior_adj_of_vertexComplete G hG A hA
    P u v hP hout ho hu hv (no_completeEdge_of_clean hP hlen hclean) z hz
  exact hzanti w hw ha

/-- Let `G` be in `F₅` and `A` anticonnected. Let `P` be a path off `A` of odd length at least two,
with `A`-complete ends and no `A`-complete internal vertex. Then `P` has length three. -/
theorem pathLength_eq_three_of_odd_clean [Finite V] (hG : InF5 G) (hA : AnticonnectedSet G A)
    (hP : IsPathFrom G P u v) (hlen : 2 ≤ pathLength P)
    (hout : ∀ w ∈ P, w ∉ A) (hu : VertexComplete G u A) (hv : VertexComplete G v A)
    (hclean : ∀ w ∈ interior P, ¬ VertexComplete G w A)
    (ho : Odd (pathLength P)) : pathLength P = 3 := by
  classical
  have := Fintype.ofFinite V
  rcases complete_edge_or_short_of_odd_path G hG P u v hP ho A
    (fun w hw hwP => hout w hwP hw) hA hu hv with he | hthree
  · exact (no_completeEdge_of_clean hP hlen hclean he).elim
  · exact hthree.1

end PaperLib.PerfectGraph
