/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.MixedEndsPath.Penultimate
import Mathlib.Tactic.TypeStar

/-!
# Optimal counterexamples

Let `X`, `Y`, `P` be an optimal counterexample to statement 17.5. Smaller sets on the same path, and
shorter parts of the path, are not counterexamples. It follows that `p₁` is the only `X`-complete
vertex of `P`, so reversing `P` and exchanging `X` and `Y` gives another optimal counterexample.

## Main results

* `OptimalEvenEdgePath.eq_add_one_or_even_sub_of_ends`: no part of the path is a counterexample
* `OptimalEvenEdgePath.odd_ncard_of_smaller`: smaller sets are not a counterexample
* `OptimalEvenEdgePath.vertexComplete_left_iff`: `p₁` is the only `X`-complete vertex
* `OptimalEvenEdgePath.reverse`: the symmetry between `X` and `Y`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 17.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

namespace OptimalEvenEdgePath

/-- In an optimal counterexample `X`, `Y`, `P`, let `X'` and `Y'` be anticonnected sets with
`X' ∪ Y'` anticonnected and inside `X ∪ Y`. Let `i < j` be positions on the path, not both ends. If
the vertex at position `i` is the only `X'`-complete vertex between them, and the vertex at position
`j` the only `Y'`-complete one, then `j = i + 1` or `j - i` is even. Otherwise this part of the path
would be a shorter counterexample. -/
theorem eq_add_one_or_even_sub_of_ends (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) {X' Y' : Set V}
    (hX' : AnticonnectedSet G X') (hY' : AnticonnectedSet G Y')
    (hXY' : AnticonnectedSet G (X' ∪ Y')) (hsub : X' ∪ Y' ⊆ X ∪ Y) {i j : ℕ} (hij : i < j)
    (hj : j < P.length) (hlt : 0 < i ∨ j < P.length - 1) (hi : VertexComplete G P[i] X')
    (hjY : VertexComplete G P[j] Y')
    (hnoX : ∀ (k : ℕ) (hk : k < P.length), i < k → k ≤ j → ¬ VertexComplete G P[k] X')
    (hnoY : ∀ (k : ℕ) (hk : k < P.length), i ≤ k → k < j → ¬ VertexComplete G P[k] Y') :
    j = i + 1 ∨ Even (j - i) := by
  refine or_iff_not_imp_left.mpr fun hne => ?_
  by_contra hodd
  have hlen := length_slice P hij.le hj
  have hle := h.length_le (P' := (P.drop i).take (j - i + 1))
    { h.slice hY' hsub (by omega) hj hi hjY hnoY with
      odd_pathLength := by
        rw [pathLength, hlen, Nat.add_sub_cancel]
        exact Nat.not_even_iff_odd.mp hodd
      left_anticonnected := hX'
      union_anticonnected := hXY'
      even_ncard := by
        rw [listCompleteEdges_eq_empty_of_unique (a := P[i]) fun v hv hc => ?_, Set.ncard_empty]
        · exact Even.zero
        obtain ⟨k, hk, hik, hkj, rfl⟩ := (mem_slice_iff P hij.le hj).mp hv
        obtain rfl : k = i := by
          by_contra hki
          exact hnoX k hk (by omega) hkj hc
        rfl }
  rw [hlen] at hle
  omega

/-- In an optimal counterexample `X`, `Y`, `P`, let `X'` be an anticonnected set with `X' ∪ Y`
anticonnected and inside `X ∪ Y`, and let `p₁` be `X'`-complete. If `X' ∪ Y` is not all of `X ∪ Y`,
or `X'` has fewer vertices than `X`, then the path has an odd number of `X'`-complete edges.
Otherwise `X'` and `Y` would be a smaller counterexample. -/
theorem odd_ncard_of_smaller [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) {X' : Set V}
    (hX' : AnticonnectedSet G X') (hXY' : AnticonnectedSet G (X' ∪ Y)) (hsub : X' ∪ Y ⊆ X ∪ Y)
    (hp₁ : VertexComplete G p₁ X') (hlt : X' ∪ Y = X ∪ Y → X'.ncard < X.ncard) :
    Odd (listCompleteEdges G X' P).ncard := by
  by_contra heven
  have hc : IsEvenEdgePath G z X' Y P p₁ pₙ :=
    { h.toIsEvenEdgePath with
      vertexComplete_first := hp₁
      hub_vertexComplete := h.hub_vertexComplete.mono hsub
      left_anticonnected := hX'
      union_anticonnected := hXY'
      even_ncard := Nat.not_odd_iff_even.mp heven }
  by_cases heq : X' ∪ Y = X ∪ Y
  · have := h.ncard_add_le hc rfl (congrArg Set.ncard heq)
    have := hlt heq
    omega
  · exact (Set.ncard_lt_ncard (hsub.ssubset_of_ne heq)).not_ge (h.ncard_union_le hc rfl)

/-- In an optimal counterexample, `p₁` is the only `X`-complete vertex of the path. This is step (1)
in the proof of statement 17.5. -/
theorem vertexComplete_left_iff [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) {v : V}
    (hv : v ∈ P) : VertexComplete G v X ↔ v = p₁ := by
  have h3 := h.two_lt_length
  have hodd := h.odd_pathLength
  rw [pathLength, Nat.odd_iff] at hodd
  obtain ⟨m, ⟨hm, hmX⟩, hmax⟩ := exists_isGreatest_positions (p := (VertexComplete G · X))
    ⟨p₁, h.first_mem, h.vertexComplete_first⟩
  -- An odd path from `p₁` to an `X`-complete vertex has an odd number of `X`-complete edges.
  have hmodd : Even m := by
    by_contra hmodd
    refine Nat.not_odd_iff_even.mpr h.even_ncard ?_
    rw [listCompleteEdges_eq_take_of_last hmax]
    refine odd_ncard_listCompleteEdges_of_no_interior_adj h.inF7.isBerge h.left_anticonnected
      (h.isPathFrom.take_succ hm) ?_ h.vertexComplete_first hmX
      h.hub_vertexComplete_left
      fun w hw => h.hub_not_adj w (List.mem_of_mem_take (interior_subset hw))
    rwa [pathLength, List.length_take, Nat.min_eq_left hm, Nat.succ_sub_one, ← Nat.not_even_iff_odd]
  rw [Nat.even_iff] at hmodd
  have hpₙ : ¬ VertexComplete G pₙ X := fun hc => by
    have := hmax (h.isPathFrom.last_mem_positions_iff.mpr hc)
    omega
  have hm2 : m ≠ P.length - 2 := fun he =>
    h.not_vertexComplete_penultimate h.inF7 h.union_anticonnected hpₙ (by simpa only [he] using hmX)
  obtain rfl : m = 0 := by
    by_contra hm0
    have := h.eq_add_one_or_even_sub_of_ends h.left_anticonnected h.right_anticonnected
      h.union_anticonnected subset_rfl (i := m) (j := P.length - 1) (by omega) (by omega)
      (Or.inl (by omega)) hmX (h.isPathFrom.getElem_last.symm ▸ h.vertexComplete_last)
      (fun k hk hmk _ hc => hmk.not_ge (hmax ⟨hk, hc⟩))
      fun k hk _ hkl hc => absurd ((h.vertexComplete_right_getElem_iff hk).mp hc) (by omega)
    rw [Nat.even_iff] at this
    omega
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  rw [h.isPathFrom.getElem_eq_first_iff]
  refine ⟨fun hc => Nat.le_zero.mp (hmax ⟨hk, hc⟩), fun he => ?_⟩
  subst he
  exact hmX

/-- In an optimal counterexample `X`, `Y`, `P`, the vertex at position `i` on the path is
`X`-complete exactly when `i = 0`. -/
theorem vertexComplete_left_getElem_iff [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) {i : ℕ}
    (hi : i < P.length) : VertexComplete G P[i] X ↔ i = 0 :=
  (h.vertexComplete_left_iff (List.getElem_mem hi)).trans (h.isPathFrom.getElem_eq_first_iff hi)

/-- Reversing the path and exchanging `X` and `Y` gives another optimal counterexample. It has no
`Y`-complete edge, since `pₙ` is the only `Y`-complete vertex of the path. -/
theorem reverse [Finite V] (h : OptimalEvenEdgePath G z X Y P p₁ pₙ) :
    OptimalEvenEdgePath G z Y X P.reverse pₙ p₁ where
  isPathFrom := h.isPathFrom.reverse
  one_lt_pathLength := by rw [pathLength_reverse]; exact h.one_lt_pathLength
  right_anticonnected := h.left_anticonnected
  vertexComplete_first := h.vertexComplete_last
  vertexComplete_right_iff v hv := h.vertexComplete_left_iff (List.mem_reverse.mp hv)
  hub_vertexComplete := by rw [Set.union_comm]; exact h.hub_vertexComplete
  hub_not_adj v hv := h.hub_not_adj v (List.mem_reverse.mp hv)
  odd_pathLength := by rw [pathLength_reverse]; exact h.odd_pathLength
  left_anticonnected := h.right_anticonnected
  union_anticonnected := by rw [Set.union_comm]; exact h.union_anticonnected
  even_ncard := by
    rw [listCompleteEdges_eq_empty_of_unique fun v hv =>
      (h.vertexComplete_right_iff v (List.mem_reverse.mp hv)).mp, Set.ncard_empty]
    exact Even.zero
  inF7 := h.inF7
  length_le h' := by rw [List.length_reverse]; exact h.length_le h'
  ncard_union_le h' hl := by
    rw [Set.union_comm Y]
    exact h.ncard_union_le h' (hl.trans P.length_reverse)
  ncard_add_le h' hl hu := by
    rw [add_comm]
    exact h.ncard_add_le h' (hl.trans P.length_reverse) (by rw [hu, Set.union_comm])

end OptimalEvenEdgePath

end PaperLib.PerfectGraph
