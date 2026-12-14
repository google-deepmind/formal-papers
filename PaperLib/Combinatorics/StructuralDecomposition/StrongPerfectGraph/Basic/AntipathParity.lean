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
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Closing an antipath into an antihole

In a Berge graph, an antipath is often shown to be even by closing it into an antihole. This file
gives the two common forms. A vertex that is complete to the interior of the antipath and misses
both ends closes it with one more vertex. Two antipaths with the same ends, adjacent in `G`, close
into one antihole when their interiors lie in two disjoint sets that are complete to each other.
These facts are used in many parity arguments about prisms and wheels.

## Main results

* `even_pathLength_of_witness`: an antipath closed by one vertex is even
* `even_add_pathLength_of_two_antipaths`: two antipaths closing into an antihole have lengths of the
  same parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- An antipath whose two ends are **adjacent in `G`** has at least three vertices: it cannot be
a single vertex (the ends are distinct) and it cannot be a single edge of `Gᶜ` (the ends are
adjacent in `G`). -/
theorem three_le_length_of_antipath {G : SimpleGraph V} {Q : List V} {u v : V}
    (hQ : IsAntipathFrom G Q u v) (hadj : G.Adj u v) : 3 ≤ Q.length := by
  have hpos : 0 < Q.length := path_length_pos hQ.1
  by_contra hcon
  have h12 : Q.length = 1 ∨ Q.length = 2 := by omega
  rcases h12 with h | h
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
    have hu : a = u := by simpa using hQ.2.1
    have hv : a = v := by simpa using hQ.2.2
    exact hadj.ne (hu.symm.trans hv)
  · obtain ⟨a, b, rfl⟩ := length_eq_two h
    have hu : a = u := by simpa using hQ.2.1
    have hv : b = v := by simpa using hQ.2.2
    have hadj' : Gᶜ.Adj a b := by
      simpa using path_adj_succ hQ.1 (i := 0) (by simp)
    subst hu; subst hv
    exact hadj'.2 hadj

/-- Let `G` be Berge and let `Q` be an antipath between adjacent vertices `u` and `v` with interior
in `X`. If a vertex `z` other than `u` and `v` is `X`-complete and adjacent to neither `u` nor `v`,
then `Q` is even. Indeed `Q` together with `z` is an antihole with two more edges than `Q`. -/
theorem even_pathLength_of_witness {G : SimpleGraph V} (hBerge : IsBerge G) {X : Set V}
    {u v z : V} (hadjuv : G.Adj u v)
    (hzX : VertexComplete G z X) (hzu : ¬ G.Adj z u) (hzv : ¬ G.Adj z v)
    (hzneu : z ≠ u) (hznev : z ≠ v)
    {Q : List V} (hQ : IsAntipathFrom G Q u v)
    (hQint : ∀ w ∈ interior Q, w ∈ X) :
    Even (pathLength Q) := by
  have hQ3 : 3 ≤ Q.length := three_le_length_of_antipath hQ hadjuv
  -- `z ∉ X`, since `z` is `X`-complete and `G` has no loops.
  have hznotX : z ∉ X := fun h => G.irrefl (hzX z h)
  -- `z` is not a vertex of `Q`: it is neither end, and the interior lies in `X`.
  have hznotQ : z ∉ Q := by
    intro hz
    exact hznotX (hQint z ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hz, hzneu, hznev⟩))
  have hRpath : IsPathFrom Gᶜ [z] z z := ⟨isPathList_singleton Gᶜ z, rfl, rfl⟩
  have hdisj : ∀ x ∈ Q, x ∉ [z] := by
    intro x hx hmem
    have hxz : x = z := by simpa using hmem
    exact hznotQ (hxz ▸ hx)
  have hcross : ∀ x ∈ Q, ∀ y ∈ [z], (Gᶜ.Adj x y ↔ (x = v ∧ y = z) ∨ (x = u ∧ y = z)) := by
    intro x hx y hy
    have hyz : y = z := by simpa using hy
    subst hyz
    constructor
    · intro hadjxz
      by_cases hxu : x = u
      · exact Or.inr ⟨hxu, rfl⟩
      by_cases hxv : x = v
      · exact Or.inl ⟨hxv, rfl⟩
      exact absurd (hzX x (hQint x
        ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hx, hxu, hxv⟩))).symm hadjxz.2
    · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · exact ⟨fun h => hznev h.symm, fun h => hzv h.symm⟩
      · exact ⟨fun h => hzneu h.symm, fun h => hzu h.symm⟩
  have hhole : IsHoleList Gᶜ (Q ++ [z]) :=
    glue_hole hQ hRpath hdisj hcross (by simp only [List.length_singleton]; omega)
  have heven := hBerge.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_singleton] at heven
  have hple := pathLength.eq_1 Q
  rw [Nat.even_iff] at heven ⊢
  omega

/-- Let `G` be Berge, let `X` and `Y` be disjoint sets complete to each other, and let `u` and `v`
be adjacent vertices outside `X`. If `Q` and `R` are antipaths from `u` to `v` with interiors in
`Y` and in `X`, then `pathLength Q + pathLength R` is even. Indeed `Q` and `R` together form an
antihole. -/
theorem even_add_pathLength_of_two_antipaths {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} (hXY : Disjoint X Y) (hcompl : G.IsCompleteBetween X Y)
    {u v : V} (hadjuv : G.Adj u v)
    (huX : u ∉ X) (hvX : v ∉ X)
    {Q R : List V}
    (hQ : IsAntipathFrom G Q u v) (hQint : ∀ w ∈ interior Q, w ∈ Y)
    (hR : IsAntipathFrom G R u v) (hRint : ∀ w ∈ interior R, w ∈ X) :
    Even (pathLength Q + pathLength R) := by
  have hQ3 : 3 ≤ Q.length := three_le_length_of_antipath hQ hadjuv
  have hR3 : 3 ≤ R.length := three_le_length_of_antipath hR hadjuv
  have hRpos : 0 < R.length := by omega
  have hR1lt : 1 < R.length := by omega
  have hRm2 : R.length - 2 < R.length := by omega
  have hRm1 : R.length - 1 < R.length := by omega
  have hR0 : R[0]'hRpos = u := getElem_zero_of_head? hR.2.1 hRpos
  have hRL : R[R.length - 1]'hRm1 = v := getElem_last_of_getLast? hR.2.2 hRpos
  have hRnd : R.Nodup := hR.1.nodup
  have hIpath : IsPathFrom Gᶜ (interior R) (R[1]'hR1lt) (R[R.length - 2]'hRm2) :=
    isPathFrom_interior hR.1 hR3
  have hIrev : IsPathFrom Gᶜ (interior R).reverse (R[R.length - 2]'hRm2) (R[1]'hR1lt) :=
    isPathFrom_reverse hIpath
  -- Membership in `R*` as an index range.
  have hIeq : interior R = (R.drop 1).take ((R.length - 2) - 1 + 1) := by
    rw [interior_eq_drop_take]; congr 1; omega
  have hImem : ∀ y : V, y ∈ interior R ↔
      ∃ (k : ℕ) (hk : k < R.length), 1 ≤ k ∧ k ≤ R.length - 2 ∧ (R[k]'hk) = y := by
    intro y
    rw [hIeq]
    exact mem_slice_iff R (by omega) hRm2
  -- `R*` lies in `X`, so it misses `Q` entirely.
  have hdisj : ∀ x ∈ Q, x ∉ (interior R).reverse := by
    intro x hx hmem
    have hxX : x ∈ X := hRint x (List.mem_reverse.mp hmem)
    by_cases hxu : x = u
    · exact huX (hxu ▸ hxX)
    by_cases hxv : x = v
    · exact hvX (hxv ▸ hxX)
    exact (Set.disjoint_left.mp hXY hxX)
      (hQint x ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hx, hxu, hxv⟩))
  have hcross : ∀ x ∈ Q, ∀ y ∈ (interior R).reverse,
      (Gᶜ.Adj x y ↔ (x = v ∧ y = R[R.length - 2]'hRm2) ∨ (x = u ∧ y = R[1]'hR1lt)) := by
    intro x hx y hy
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hImem y).mp (List.mem_reverse.mp hy)
    have hkX : (R[k]'hk) ∈ X := hRint _ ((hImem _).mpr ⟨k, hk, hk1, hk2, rfl⟩)
    have hinjR : ∀ (m : ℕ) (hm : m < R.length), ((R[k]'hk) = (R[m]'hm) ↔ k = m) := by
      intro m hm
      exact List.Nodup.getElem_inj_iff hRnd
    have huv : u ≠ v := hadjuv.ne
    have hadju : Gᶜ.Adj u (R[k]'hk) ↔ k = 1 := by
      rw [← hR0, hR.1.adj_iff hRpos hk]; omega
    have hadjv : Gᶜ.Adj v (R[k]'hk) ↔ k = R.length - 2 := by
      rw [← hRL, hR.1.adj_iff hRm1 hk]; omega
    have hik1 : ((R[k]'hk) = (R[1]'hR1lt)) ↔ k = 1 := hinjR 1 hR1lt
    have hikm : ((R[k]'hk) = (R[R.length - 2]'hRm2)) ↔ k = R.length - 2 := hinjR _ hRm2
    by_cases hxu : x = u
    · rw [hxu, hadju, hikm, hik1]
      constructor
      · intro h
        exact Or.inr ⟨rfl, h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h huv
        · exact h
    by_cases hxv : x = v
    · rw [hxv, hadjv, hikm, hik1]
      constructor
      · intro h
        exact Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd h.symm huv
    · -- `x` is an interior vertex of `Q`, hence in `Y`, hence `G`-adjacent to `R[k] ∈ X`.
      have hxY : x ∈ Y := hQint x ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hx, hxu, hxv⟩)
      refine iff_of_false (fun hcon => hcon.2 (hcompl hkX hxY).symm) ?_
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hxv h
      · exact hxu h
  have hlen : 4 ≤ Q.length + (interior R).reverse.length := by
    rw [List.length_reverse, length_interior]
    omega
  have hhole : IsHoleList Gᶜ (Q ++ (interior R).reverse) :=
    glue_hole hQ hIrev hdisj hcross hlen
  have heven := hBerge.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_reverse,
    length_interior] at heven
  have hpq := pathLength.eq_1 Q
  have hpr := pathLength.eq_1 R
  rw [Nat.even_iff] at heven ⊢
  omega

end PaperLib.PerfectGraph
