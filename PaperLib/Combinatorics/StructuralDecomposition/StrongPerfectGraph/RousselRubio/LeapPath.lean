/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths

/-!
# The path through a leap

If `a, b` is a leap for a path, then `a` and `b` are not on the path, and replacing the ends of the
path by `a` and `b` gives another path of the same length. When the path is written as `s-p-t`, the
vertex `a` sees only the first vertex of `p` and `b` sees only the last one.

## Main results

* `IsLeapForPath.notMem`: the vertices of a leap are off the path
* `IsLeapForPath.isPathFrom`: the path between the two vertices of a leap
* `IsLeapForPath.adj_iff_of_cons_concat`: the neighbours of the two vertices of a leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {P : List V} {a b : V}

/-- Neither vertex of a leap for a path is on the path. -/
theorem IsLeapForPath.notMem (h : IsLeapForPath G P a b) : a ∉ P ∧ b ∉ P := by
  obtain ⟨hP, h2, -, -, hA, hB⟩ := h
  rw [pathLength.eq_1] at h2
  refine ⟨fun hmem => ?_, fun hmem => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    have h0 := (hP.adj_iff hk (by omega)).mp ((hA 0 (by omega)).mpr (Or.inl rfl))
    have h1 := (hP.adj_iff hk (by omega)).mp ((hA 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
    omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    have h0 := (hP.adj_iff hk (by omega)).mp
      ((hB (P.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl)))
    have h1 := (hP.adj_iff hk (by omega)).mp
      ((hB (P.length - 1) (by omega)).mpr (Or.inr (Or.inr rfl)))
    omega

/-- If `a, b` is a leap for a path `P`, then replacing the ends of `P` by `a` and `b` gives a
path. -/
theorem IsLeapForPath.isPathFrom (h : IsLeapForPath G P a b) :
    IsPathFrom G (a :: (interior P ++ [b])) a b := by
  obtain ⟨ha, hb⟩ := h.notMem
  obtain ⟨hP, h2, hab, hnab, hA, hB⟩ := h
  rw [pathLength.eq_1] at h2
  refine IsPathFrom.cons_concat (hP.isPathFrom_interior (by omega))
    ((hA 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
    ((hB (P.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl)))
    hnab hab ?_ ?_
  · intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := mem_interior_iff_exists_getElem.mp hx
    have hcase := (hA k hk).mp hadj
    exact hxne (getElem_congr_idx (c := P) (by omega))
  · intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := mem_interior_iff_exists_getElem.mp hx
    have hcase := (hB k hk).mp hadj
    exact hxne (getElem_congr_idx (c := P) (by omega))

/-- The path through a leap for `P` has the same length as `P`. -/
theorem IsLeapForPath.pathLength_eq (h : IsLeapForPath G P a b) :
    pathLength (a :: (interior P ++ [b])) = pathLength P := by
  have h2 := h.two_le_pathLength
  rw [pathLength.eq_1] at h2
  rw [pathLength_cons_append_singleton, length_interior, pathLength.eq_1]
  omega

/-- Let `a, b ∈ X` be a leap for an odd path `P`. If `P` has length less than five, then it is
`x₀-x₁-x₂-x₃`, and `x₁-b-a-x₂` is an antipath between its interior vertices. -/
theorem IsLeapForPath.hasLongLeap_or_hasShortAntipath {X : Set V} (h : IsLeapForPath G P a b)
    (ha : a ∈ X) (hb : b ∈ X) (hodd : Odd (pathLength P)) :
    HasLongLeap G X P ∨ HasShortAntipath G X P := by
  by_cases h5 : 5 ≤ pathLength P
  · exact Or.inl ⟨h5, a, ha, b, hb, h⟩
  have h4 : P.length = 4 := by
    obtain ⟨k, hk⟩ := hodd
    have := h.two_le_pathLength
    have := h.isPathList.length_eq_pathLength_add_one
    omega
  obtain ⟨x₀, x₁, x₂, x₃, rfl⟩ := List.length_eq_four.mp h4
  refine Or.inr ⟨rfl, x₁, x₂, rfl, [x₁, b, a, x₂],
    ⟨h.isPathFrom.isPathList.compl_four, rfl, rfl⟩, ⟨1, rfl⟩, fun w hw => ?_⟩
  rcases List.mem_pair.mp hw with rfl | rfl
  exacts [hb, ha]

/-- Let `x, y` be a leap for the path `s :: (P ++ [t])`, where `P` is a path from `u` to `v`. Then
the only neighbour of `x` on `P` is `u`, and the only neighbour of `y` on `P` is `v`. -/
theorem IsLeapForPath.adj_iff_of_cons_concat {P : List V} {s t u v x y : V}
    (hleap : IsLeapForPath G (s :: (P ++ [t])) x y) (hP : IsPathFrom G P u v) :
    (∀ z ∈ P, (G.Adj x z ↔ z = u)) ∧ ∀ z ∈ P, (G.Adj y z ↔ z = v) := by
  have hR := hleap.isPathFrom
  rw [interior_cons_append_singleton] at hR
  exact ⟨hR.adj_head_iff_of_cons_concat hP.head?_eq, hR.adj_last_iff_of_cons_concat hP.getLast?_eq⟩

end PaperLib.PerfectGraph
