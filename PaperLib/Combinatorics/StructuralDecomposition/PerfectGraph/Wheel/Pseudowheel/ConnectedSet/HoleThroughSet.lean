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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# A hole through the set

Let `P` be a path and `Q` a path from `P[0]` to `P[c]` with interior in a set `F` off `P`. If no
vertex of `P` strictly between them has a neighbour in `F`, then the stretch of `P` from `P[0]` to
`P[c]` closed through the interior of `Q` is a hole.

## Main results

* `isHoleList_slice_through_set`: the hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The only edges between `P.take (c + 1)` and `(interior Q).reverse` join `P[0]` to `Q[1]` and
`P[c]` to `Q[Q.length - 2]`. -/
private theorem slice_interior_cross_adj {G : SimpleGraph V} {P Q : List V} {F : Set V} {c : ℕ}
    (hP : IsPathList G P) (hc : c < P.length) (hc2 : 2 ≤ c)
    (hQ : IsPathFrom G Q (P[0]'(by omega)) (P[c]'hc)) (hQ3 : 3 ≤ Q.length)
    (hQint : ∀ z ∈ interior Q, z ∈ F)
    (hnoatt : ∀ (k : ℕ) (hk : k < P.length), 0 < k → k < c → ∀ f ∈ F, ¬ G.Adj (P[k]'hk) f)
    {x y : V} (hx : x ∈ P.take (c + 1)) (hy : y ∈ (interior Q).reverse) :
    G.Adj x y ↔ (x = P[c]'hc ∧ y = Q[Q.length - 2]'(by omega)) ∨
      (x = P[0]'(by omega) ∧ y = Q[1]'(by omega)) := by
  have hQl : IsPathList G Q := hQ.1
  have hPpos : 0 < P.length := by omega
  have hQ0 : (Q[0]'(by omega)) = (P[0]'hPpos) := getElem_zero_of_head? hQ.2.1 (by omega)
  have hQlast : (Q[Q.length - 1]'(by omega)) = (P[c]'hc) :=
    getElem_last_of_getLast? hQ.2.2 (by omega)
  obtain ⟨k, hk, -, hkc, rfl⟩ :=
    (mem_slice_iff P (i := 0) (j := c) (Nat.zero_le c) hc (x := x)).mp (by simpa using hx)
  obtain ⟨m, hm, hm1, hm2, rfl⟩ := exists_getElem_of_mem_interior hQl (List.mem_reverse.mp hy)
  have hyF : (Q[m]'hm) ∈ F := hQint _ (getElem_mem_interior hQl hm hm1 hm2)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hne : (P[0]'hPpos) ≠ (P[c]'hc) := path_ne_of_ne_index hP hPpos hc (by omega)
    constructor
    · intro hadj
      refine Or.inr ⟨rfl, ?_⟩
      have : G.Adj (Q[0]'(by omega)) (Q[m]'hm) := by rw [hQ0]; exact hadj
      have hidx := (path_adj_iff hQl (by omega : 0 < Q.length) hm).mp this
      have hm1' : m = 1 := by omega
      subst hm1'
      rfl
    · rintro (⟨hcon, -⟩ | ⟨-, hy1⟩)
      · exact absurd hcon hne
      · have hmeq : m = 1 := by
          by_contra hcon
          exact path_ne_of_ne_index hQl hm (by omega) hcon hy1
        subst hmeq
        rw [← hQ0]
        exact (path_adj_iff hQl (by omega : 0 < Q.length) hm).mpr (Or.inl rfl)
  rcases Nat.lt_or_ge k c with hklt | hkge
  · constructor
    · intro hadj
      exact absurd hadj (hnoatt k hk hkpos hklt _ hyF)
    · rintro (⟨hcon, -⟩ | ⟨hcon, -⟩)
      · exact absurd hcon (path_ne_of_ne_index hP hk hc (by omega))
      · exact absurd hcon (path_ne_of_ne_index hP hk hPpos (by omega))
  · have hkc' : k = c := by omega
    subst hkc'
    have hne : (P[k]'hk) ≠ (P[0]'hPpos) := path_ne_of_ne_index hP hk hPpos (by omega)
    constructor
    · intro hadj
      refine Or.inl ⟨rfl, ?_⟩
      have : G.Adj (Q[Q.length - 1]'(by omega)) (Q[m]'hm) := by rw [hQlast]; exact hadj
      have hidx := (path_adj_iff hQl (by omega : Q.length - 1 < Q.length) hm).mp this
      have hmeq : m = Q.length - 2 := by omega
      subst hmeq
      rfl
    · rintro (⟨-, hy2⟩ | ⟨hcon, -⟩)
      · have hmeq : m = Q.length - 2 := by
          by_contra hcon
          exact path_ne_of_ne_index hQl hm (by omega) hcon hy2
        subst hmeq
        rw [← hQlast]
        exact (path_adj_iff hQl (by omega : Q.length - 1 < Q.length) hm).mpr (Or.inr (by omega))
      · exact absurd hcon hne

/-- Let `P` be a path, let `F` be a set off `P`, and let `c ≥ 2` be a position of `P`. Let `Q` be a
path from `P[0]` to `P[c]` with at least three vertices and interior in `F`. If no vertex of `P` at
a position strictly between `0` and `c` has a neighbour in `F`, then `P[0], …, P[c]` followed by the
interior of `Q` in reverse is a hole. -/
theorem isHoleList_slice_through_set {G : SimpleGraph V} {P : List V} (hP : IsPathList G P)
    {F : Set V} (hFP : ∀ f ∈ F, f ∉ P)
    {c : ℕ} (hc : c < P.length) (hc2 : 2 ≤ c)
    {Q : List V} (hQ : IsPathFrom G Q (P[0]'(by omega)) (P[c]'hc))
    (hQ3 : 3 ≤ Q.length)
    (hQint : ∀ z ∈ interior Q, z ∈ F)
    (hnoatt : ∀ (k : ℕ) (hk : k < P.length), 0 < k → k < c →
        ∀ f ∈ F, ¬ G.Adj (P[k]'hk) f) :
    IsHoleList G (P.take (c + 1) ++ (interior Q).reverse) := by
  have hQl : IsPathList G Q := hQ.1
  have hPpos : 0 < P.length := by omega
  have hslice : IsPathFrom G (P.take (c + 1)) (P[0]'hPpos) (P[c]'hc) := by
    have h := isPathFrom_slice hP (i := 0) (j := c) (by omega) hc
    simpa using h
  have hR : IsPathFrom G (interior Q).reverse
      (Q[Q.length - 2]'(by omega)) (Q[1]'(by omega)) :=
    isPathFrom_reverse (isPathFrom_interior hQl hQ3)
  refine glue_hole hslice hR ?_ ?_ ?_
  · intro x hx hcon
    exact hFP x (hQint x (List.mem_reverse.mp hcon)) (List.mem_of_mem_take hx)
  · intro x hx y hy
    exact slice_interior_cross_adj hP hc hc2 hQ hQ3 hQint hnoatt hx hy
  · have h1 : (P.take (c + 1)).length = c + 1 := by rw [List.length_take]; omega
    have h2 : ((interior Q).reverse).length = Q.length - 2 := by
      rw [List.length_reverse, length_interior]
    omega

end PaperLib.PerfectGraph
