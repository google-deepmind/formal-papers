/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# Joining pieces of two antirungs

Let `X`, `Z` and `Y` be sets of vertices. Along a rung of `(X, Z, Y)`, every vertex other than the
end in `Y` reaches the end in `X` through `Z`, and every vertex other than the end in `X` reaches
the end in `Y` through `Z`. In the complement graph this holds for antirungs.

Now let `T = (X, Z, Y)` be an antistrip. Suppose that in the complement `u` reaches `x ∈ X` through
`Z` and `v` reaches `y ∈ Y` through `Z`, and that `u` and `v` are not adjacent in `G`. Then `x`
reaches `y` through `Z` over the nonedge `uv`, and an induced path of the complement from `x` to `y`
inside `Z ∪ {x, y}` is an antirung.

## Main results

* `IsSRung.reachableIn_first`, `IsSRung.reachableIn_last`: reaching the ends of a rung
* `IsAntistrip.exists_antirung_of_not_adj`: an antirung from two pieces that are joined by a nonedge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {S T : StripTriple V} {p : List V} {u v w x y : V}

/-- Every vertex of a rung other than its last end reaches the first end through the middle set. -/
theorem IsSRung.reachableIn_first (hp : IsSRung G S p) (hxy : IsPathFrom G p x y) (hw : w ∈ p)
    (hwy : w ≠ y) : ReachableIn G (insert x S.middle) w x := by
  have hxy' : x ≠ y := by
    rintro rfl
    rw [hxy.eq_singleton_of_self] at hw
    exact hwy (by simpa using hw)
  exact hxy.connectedSet_sdiff_last.reachableIn (fun z ⟨hzp, hzy⟩ => or_iff_not_imp_left.mpr
    fun hzx => hp.mem_middle_of_mem_interior z (hxy.mem_interior_iff.mpr ⟨hzp, hzx, hzy⟩))
    ⟨hw, hwy⟩ ⟨hxy.ends_mem.1, hxy'⟩

/-- Every vertex of a rung other than its first end reaches the last end through the middle set. -/
theorem IsSRung.reachableIn_last (hp : IsSRung G S p) (hxy : IsPathFrom G p x y) (hw : w ∈ p)
    (hwx : w ≠ x) : ReachableIn G (insert y S.middle) w y :=
  hp.reverse.reachableIn_first hxy.reverse (List.mem_reverse.mpr hw) hwx

/-- If an end `x` in the first set of a strip reaches an end `y` in the last set through the middle
set, then the strip has a rung from `x` to `y`. -/
private theorem exists_isSRung_of_reachableIn (hS : IsStrip G S) (hx : x ∈ S.left)
    (hy : y ∈ S.right) (h : ReachableIn G (insert x (insert y S.middle)) x y) :
    ∃ p : List V, IsSRung G S p ∧ IsPathFrom G p x y := by
  obtain ⟨p, hp, hmem⟩ := h.exists_isPathFrom
  refine ⟨p, ⟨x, y, hp, hx, hy, fun z hz hzX => (hmem z hz).resolve_right ?_,
    fun z hz hzY => (or_left_comm.mp (hmem z hz)).resolve_right ?_, fun z hz => ?_⟩, hp⟩
  · rintro (rfl | hzZ)
    exacts [Set.disjoint_left.mp hS.disjoint_left_right hzX hy,
      Set.disjoint_left.mp hS.disjoint_left_middle hzX hzZ]
  · rintro (rfl | hzZ)
    exacts [Set.disjoint_left.mp hS.disjoint_left_right hx hzY,
      Set.disjoint_left.mp hS.disjoint_right_middle hzY hzZ]
  · obtain ⟨hzp, hzx, hzy⟩ := hp.mem_interior_iff.mp hz
    exact ((hmem z hzp).resolve_left hzx).resolve_left hzy

/-- Let `T` be an antistrip with `x` in its first set and `y` in its last set. If in the complement
`u` reaches `x` and `v` reaches `y` through the middle set of `T`, and `u` and `v` are not adjacent,
then `T` has an antirung from `x` to `y`. Here `u = v` is allowed. -/
theorem IsAntistrip.exists_antirung_of_not_adj (hT : IsAntistrip G T) (hx : x ∈ T.left)
    (hy : y ∈ T.right) (hu : ReachableIn Gᶜ (insert x T.middle) u x)
    (hv : ReachableIn Gᶜ (insert y T.middle) v y) (huv : ¬ G.Adj u v) :
    ∃ Q : List V, IsSRung Gᶜ T Q ∧ IsPathFrom Gᶜ Q x y := by
  have hu' := hu.mono le_rfl (Set.insert_subset_insert (Set.subset_insert y T.middle))
  have hv' := hv.mono le_rfl (Set.subset_insert x _)
  refine exists_isSRung_of_reachableIn hT hx hy (hu'.symm.trans ?_)
  by_cases h : u = v
  · rwa [h]
  · exact (ReachableIn.of_adj (H := Gᶜ) hu'.mem_left hv'.mem_left ⟨h, huv⟩).trans hv'

end PaperLib.PerfectGraph
