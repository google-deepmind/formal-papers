/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# The first neighbour of `y`

Suppose `x₂` sees only `p₁` on the path, and `y` sees `x₀` and some `pᵢ`. Let `pⱼ` be the first
neighbour of `y` on the path. The hole `z-x₂-p₁-⋯-pⱼ-y-z` shows that `j` is odd. So
`x₀-p₁-⋯-pⱼ-y-x₀` is not a hole, which forces `j = 1`.

## Main results

* `adj_second_of_first_neighbour`: `y` is adjacent to `p₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let `G` be Berge and let `P` be a path from `a` to `b` with at least three vertices. Let `z`,
`u` and `y` be vertices off `P`, where `z` is adjacent to `u` and `y` and to no internal vertex of
`P`. Suppose `y` is adjacent to `a` but not to `u`, and `u` is adjacent to the second vertex of `P`
and to no other internal vertex. If `y` has a neighbour in the interior of `P`, then `y` is adjacent
to the second vertex of `P`. -/
theorem adj_second_of_first_neighbour {G : SimpleGraph V} (hG : IsBerge G)
    {P : List V} {a b z u y : V} (hP : IsPathFrom G P a b) (hlen : 3 ≤ P.length)
    (hzP : z ∉ P) (huP : u ∉ P) (hyP : y ∉ P)
    (hzI : ∀ w ∈ interior P, ¬ G.Adj z w)
    (hzu : G.Adj z u) (hzy : G.Adj z y) (hya : G.Adj y a)
    (huy : ¬ G.Adj u y)
    (hu1 : G.Adj u (P[1]'(by omega)))
    (huonly : ∀ i (hi : i < P.length), 1 ≤ i → i + 1 < P.length →
      G.Adj u (P[i]'hi) → i = 1)
    (hyI : ∃ w ∈ interior P, G.Adj y w) :
    G.Adj y (P[1]'(by omega)) := by
  classical
  obtain ⟨w, hw, hyw⟩ := hyI
  obtain ⟨k, hk, hk1, hk2, hkw⟩ := exists_getElem_of_mem_interior hP.1 hw
  have hex : ∃ j : ℕ, ∃ hj : j < P.length,
      1 ≤ j ∧ j + 1 < P.length ∧ G.Adj y (P[j]'hj) :=
    ⟨k, hk, hk1, by omega, by rwa [hkw]⟩
  obtain ⟨hj, hj1, hjn, hyj⟩ := Nat.find_spec hex
  set j := Nat.find hex with hjdef
  have hyj' : G.Adj y (P[j]'hj) := hyj
  have hmin : ∀ i (hi : i < P.length), 1 ≤ i → i < j → ¬ G.Adj y (P[i]'hi) := by
    intro i hi hi1 hij hyi
    exact Nat.find_min hex hij ⟨hi, hi1, by omega, hyi⟩
  by_cases hjone : j = 1
  · simpa only [hjone] using hyj'
  have hj2 : 2 ≤ j := by omega
  have hp0 := getElem_zero_of_head? hP.2.1 (by omega)
  have hL : IsPathFrom G ((P.drop 0).take (j - 0 + 1)) a (P[j]'hj) := by
    simpa only [hp0] using isPathFrom_slice hP.1 (by omega : 0 < j) hj
  have hLI : ∀ v ∈ interior ((P.drop 0).take (j - 0 + 1)), ¬ G.Adj y v := by
    intro v hv
    obtain ⟨i, hi, hi0, hij, rfl⟩ :=
      (mem_interior_slice_iff hP.1 (by omega : 0 < j) hj).mp hv
    exact hmin i hi (by omega) hij
  have hLC : IsHoleList G (y :: ((P.drop 0).take (j - 0 + 1))) :=
    isHoleList_of_path_add_vertex hL
      (by rw [pathLength, length_slice P (by omega) hj]; omega) hya hyj
      (fun h => hyP (List.mem_of_mem_drop (List.mem_of_mem_take h))) hLI
  have hR : IsPathFrom G ((P.drop 1).take (j - 1 + 1)) (P[1]'(by omega)) (P[j]'hj) :=
    isPathFrom_slice hP.1 (by omega) hj
  have hRmem : ∀ v ∈ (P.drop 1).take (j - 1 + 1), v ∈ interior P := by
    intro v hv
    obtain ⟨i, hi, hi1, hij, rfl⟩ := (mem_slice_iff P (by omega : 1 ≤ j) hj).mp hv
    exact getElem_mem_interior hP.1 hi (by omega) (by omega)
  have hRsub : ∀ v ∈ (P.drop 1).take (j - 1 + 1), v ∈ P :=
    fun v hv => interior_subset (hRmem v hv)
  have hRy : IsPathFrom G (((P.drop 1).take (j - 1 + 1)) ++ [y]) (P[1]'(by omega)) y := by
    apply isPathFrom_concat hR hyj (fun h => hyP (hRsub y h))
    intro v hv hvj
    obtain ⟨i, hi, hi1, hij, hvi⟩ := (mem_slice_iff P (by omega : 1 ≤ j) hj).mp hv
    have hij' : i < j := by
      by_contra h
      have he : i = j := by omega
      subst i
      exact hvj hvi.symm
    rw [← hvi]
    exact hmin i hi hi1 hij'
  have huyne : u ≠ y := by
    intro he
    have : G.Adj y (P[1]'(by omega)) := he ▸ hu1
    exact hmin 1 (by omega) le_rfl (by omega) this
  have huR : u ∉ ((P.drop 1).take (j - 1 + 1)) ++ [y] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun h => huP (hRsub u h), huyne⟩
  have hzR : z ∉ ((P.drop 1).take (j - 1 + 1)) ++ [y] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun h => hzP (hRsub z h), hzy.ne⟩
  have hRC : IsHoleList G (z :: u :: (((P.drop 1).take (j - 1 + 1)) ++ [y])) := by
    apply isHoleList_of_path_add_two_vertices hRy
      (by simp only [pathLength, List.length_append, List.length_cons, List.length_nil,
        length_slice P (by omega : 1 ≤ j) hj]; omega)
      hu1 hzy hzu.symm huR hzR huy (hzI _ (hRmem _ (mem_of_head?_eq_some hR.2.1)))
    · intro v hv huv
      have hvRy := interior_subset hv
      have hvy := ((mem_interior_iff_of_pathFrom hRy).mp hv).2.2
      have hv1 := ((mem_interior_iff_of_pathFrom hRy).mp hv).2.1
      rcases List.mem_append.mp hvRy with hvR | hv
      · obtain ⟨i, hi, hi1, hij, hvi⟩ := (mem_slice_iff P (by omega : 1 ≤ j) hj).mp hvR
        have he := huonly i hi hi1 (by omega) (by rwa [hvi])
        subst i
        exact hv1 hvi.symm
      · exact hvy (by simpa using hv)
    · intro v hv
      have hvRy := interior_subset hv
      have hvy := ((mem_interior_iff_of_pathFrom hRy).mp hv).2.2
      rcases List.mem_append.mp hvRy with hvR | hv
      · exact hzI v (hRmem v hvR)
      · exact (hvy (by simpa using hv)).elim
  have heL := hG.even_of_isHoleList hLC
  have heR := hG.even_of_isHoleList hRC
  rw [Nat.even_iff] at heL heR
  simp only [holeLength, List.length_cons,
    length_slice P (by omega : 0 ≤ j) hj] at heL
  simp only [holeLength, List.length_cons, List.length_append, List.length_nil,
    length_slice P (by omega : 1 ≤ j) hj] at heR
  omega

end PaperLib.PerfectGraph
