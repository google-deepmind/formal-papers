/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Paths with no complete internal vertex

A path of length at least two with complete ends and no complete internal vertex has no complete
edge. If a complete vertex misses its interior, the path is even. In `F₅`, if it is odd, its length
is three.

## Main results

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

/-- An edge of a path of length at least two has an internal end. Thus it cannot be
complete to `F` when every internal vertex fails to be complete to `F`. -/
theorem no_completeEdge_of_clean {G : SimpleGraph V} {p : List V} {a b : V} {F : Set V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ pathLength p)
    (hinterior : ∀ w ∈ interior p, ¬ VertexComplete G w F) :
    ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G F u v := by
  rintro ⟨u, hu, v, hv, hadj, huc, hvc⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hc := (hp.1.adj_iff hi hj).mp hadj
  have hl := length_eq_pathLength_add_one hp.1
  have hmid : (1 ≤ i ∧ i + 2 ≤ p.length) ∨ (1 ≤ j ∧ j + 2 ≤ p.length) := by omega
  rcases hmid with h | h
  · exact hinterior _ (getElem_mem_interior hp.1 hi h.1 h.2) huc
  · exact hinterior _ (getElem_mem_interior hp.1 hj h.1 h.2) hvc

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
  rcases complete_edge_or_short_of_odd_path G hG P u v hP ho A
    (fun w hw hwP => hout w hwP hw) hA hu hv with he | hthree
  · exact (no_completeEdge_of_clean hP hlen hclean he).elim
  · exact hthree.1

end PaperLib.PerfectGraph
