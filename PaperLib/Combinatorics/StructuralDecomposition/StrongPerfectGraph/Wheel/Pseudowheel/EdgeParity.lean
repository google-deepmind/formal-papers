/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompletePair
import Mathlib.Tactic.TypeStar

/-!
# Parity of the number of complete edges

Let `P = p₁-⋯-pₙ` be a path with complete ends for the sets `X` and `Y`, and suppose that at least
two of its vertices are `Y`-complete. This file shows that the number of `Y`-complete edges of `P`
is odd exactly when one of `p₁` and `pₙ` is `Y`-complete and the other is not.

Let `a` be the first and `b` the last position of a `Y`-complete vertex. The Roussel–Rubio lemma for
the subpath from `a` to `b` says that the number of `Y`-complete edges has the same parity as
`b - a`, or that only the two ends of this subpath are `Y`-complete. In the second case the same
holds, because two consecutive `Y`-complete vertices at distance at least two are at even distance.
If `p₁` is not `Y`-complete, then `a` is odd, and if `pₙ` is not `Y`-complete, then `n - 1 - b` is
odd. The length `n - 1` is even, so the claim follows.

## Main results

* `IsCompleteEndsPath.even_sub`: the distance between consecutive complete vertices
* `IsCompleteEndsPath.odd_sub_last`: the distance from the last complete vertex to `pₙ`
* `IsCompleteEndsPath.odd_ncard_completeEdges_iff`: the parity of the number of complete edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {P : List V} {p₁ pₙ : V}

namespace IsCompleteEndsPath

/-- Let `P` be a path with complete ends for `X` and `Y` in a graph of the class `F₅`. If the
vertices at positions `i` and `j ≥ i + 2` are `Y`-complete and no vertex between them is, then
`j - i` is even. -/
theorem even_sub (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hG : InF5 G) {i j : ℕ} (hij : i + 2 ≤ j)
    (hi : i ∈ positions P (VertexComplete G · Y)) (hj : j ∈ positions P (VertexComplete G · Y))
    (hbetween : ∀ t ∈ positions P (VertexComplete G · Y), t ≤ i ∨ j ≤ t) : Even (j - i) := by
  obtain ⟨hi, hiY⟩ := hi
  obtain ⟨hj, hjY⟩ := hj
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hP := h.isPathList
  have hS := hP.isPathFrom_slice (by omega : i ≤ j) hj
  have hSlen : pathLength ((P.drop i).take (j - i + 1)) = j - i := by
    simp only [pathLength, length_slice P (by omega : i ≤ j) hj]
    omega
  have hn := h.five_le_length
  -- The subpath has length three, and every `X`-complete vertex is adjacent to an internal vertex.
  obtain ⟨h3, hadj⟩ := length_three_of_odd_path_of_complete_pair hG h.right_anticonnected
    h.left_anticonnected h.isCompleteBetween.symm hS (by rwa [hSlen]) (by omega) hiY hjY
    (fun w hw => by
      obtain ⟨t, ht, h1, h2, rfl⟩ := (mem_interior_slice_iff _ (by omega) hj).mp hw
      exact ⟨fun hY => by have := hbetween t ⟨ht, hY⟩; omega,
        (h.vertexComplete_left_getElem_iff ht).not.mpr (by omega)⟩)
  -- But one end of `P` is not.
  obtain ⟨t, ht, hte, h1⟩ : ∃ (t : ℕ) (_ : t < P.length), (t = 0 ∨ t = P.length - 1) ∧
      (t < i ∨ j < t) := by
    by_cases hi : i = 0
    · exact ⟨P.length - 1, by omega, Or.inr rfl, by omega⟩
    · exact ⟨0, by omega, Or.inl rfl, by omega⟩
  obtain ⟨w, hw, htw⟩ := hadj P[t] (Or.inr ((h.vertexComplete_left_getElem_iff ht).mpr hte))
  obtain ⟨r, hr, h2, h3, rfl⟩ := (mem_interior_slice_iff _ (by omega) hj).mp hw
  exact hP.not_adj_of_gap ht hr (by omega) (by omega) htw

/-- Let `P` be a path with complete ends for `X` and `Y` in a graph of the class `F₅`. Suppose its
last vertex is not `Y`-complete. If the last `Y`-complete vertex of `P` is at position `a` and
another vertex is `Y`-complete, then the distance from position `a` to the last vertex is odd. -/
theorem odd_sub_last (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hG : InF5 G)
    (hn : ¬ VertexComplete G pₙ Y) {a m : ℕ}
    (ha : IsGreatest (positions P (VertexComplete G · Y)) a)
    (hm : m ∈ positions P (VertexComplete G · Y)) (hma : m < a) : Odd (P.length - 1 - a) := by
  have han : a ≠ P.length - 1 := fun he =>
    hn (h.isPathFrom.last_mem_positions_iff.mp (he ▸ ha.1))
  obtain ⟨⟨ha, haY⟩, hlast⟩ := ha
  obtain ⟨_, hmY⟩ := hm
  by_contra heven
  rw [Nat.not_odd_iff_even] at heven
  have hP := h.isPathList
  have hlen5 := h.five_le_length
  have hS := (h.isPathFrom.drop ha).reverse
  have hSlen : pathLength (P.drop a).reverse = P.length - 1 - a := by
    simp only [pathLength, List.length_reverse, List.length_drop]
    omega
  -- The reversed end of the path has length two, with an odd antipath on one side.
  obtain ⟨h2, c, hSeq, Q, R, ⟨hQ, hQX⟩, ⟨hR, hRY⟩, hxor⟩ :=
    length_two_and_antipaths_of_even_path hG h.left_anticonnected h.right_anticonnected
      h.isCompleteBetween hS (hSlen ▸ heven) (by omega) (fun u hu => by
        exact h.vertexComplete_left_iff_of_mem_drop (by omega) (List.mem_reverse.mp hu))
      (fun u hu => by
        obtain ⟨t, ht, hat, rfl⟩ := mem_drop_iff_exists_le_getElem.mp (List.mem_reverse.mp hu)
        rw [h.isPathFrom.nodup.getElem_inj_iff]
        exact getElem_iff_eq_of_isGreatest ⟨⟨ha, haY⟩, hlast⟩ ht hat)
  have hla : P.length = a + 3 := by omega
  have hdrop : P.drop a = [P[a], c, pₙ] := by simpa using congrArg List.reverse hSeq
  obtain ⟨_, hc⟩ := List.getElem?_eq_some_iff.mp
    (show P[a + 1]? = some c by rw [← List.getElem?_drop, hdrop]; rfl)
  subst hc
  obtain rfl : P[a + 2] = pₙ := by
    rw [← h.isPathFrom.getElem_last]
    exact getElem_congr_idx (by omega)
  -- The first vertex shows that one antipath is even, and position `m` does so for the other.
  have hQeven := even_pathLength_of_witness hG.isBerge (hP.adj_succ (by omega)).symm
    ((h.vertexComplete_left_getElem_iff (by omega : 0 < P.length)).mpr (Or.inl rfl))
    (hP.not_adj_of_gap (by omega) (by omega) (by omega) (by omega))
    (hP.not_adj_of_gap (by omega) ha (by omega) (by omega)) hQ hQX
  have hReven := even_pathLength_of_witness hG.isBerge
    (hP.adj_succ (show a + 1 + 1 < P.length by omega)).symm hmY
    (hP.not_adj_of_gap (by omega) (by omega) (by omega) (by omega))
    (hP.not_adj_of_gap (by omega) (by omega) (by omega) (by omega)) hR hRY
  rcases hxor with ⟨hodd, -⟩ | ⟨hodd, -⟩
  · exact Nat.not_odd_iff_even.mpr hQeven hodd
  · exact Nat.not_odd_iff_even.mpr hReven hodd

/-- Let `P` be a path with complete ends for `X` and `Y` whose first vertex is not `Y`-complete. If
the first `Y`-complete vertex of `P` is at position `a` and another vertex is `Y`-complete, then `a`
is odd. -/
private theorem odd_first (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hG : InF5 G)
    (h1 : ¬ VertexComplete G p₁ Y) {a b : ℕ}
    (ha : IsLeast (positions P (VertexComplete G · Y)) a)
    (hb : IsGreatest (positions P (VertexComplete G · Y)) b) (hab : a < b) : Odd a := by
  have hbn := lt_length_of_mem_positions hb.1
  have := h.reverse.odd_sub_last hG h1 (isGreatest_positions_reverse ha)
    (isLeast_positions_reverse hb).1 (by omega)
  rwa [List.length_reverse, Nat.sub_sub_self (by omega)] at this

/-- Let `P` be a path with complete ends for `X` and `Y`, with its first `Y`-complete vertex at
position `a` and its last one at position `b > a`. Then the number of `Y`-complete edges of `P` has
the same parity as `b - a`. -/
private theorem even_ncard_completeEdges_iff (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hG : InF5 G)
    {a b : ℕ} (ha : IsLeast (positions P (VertexComplete G · Y)) a)
    (hb : IsGreatest (positions P (VertexComplete G · Y)) b) (hab : a < b) :
    Even (listCompleteEdges G Y P).ncard ↔ Even (b - a) := by
  obtain ⟨⟨_, haY⟩, hfirst⟩ := ha
  obtain ⟨⟨hb, hbY⟩, hlast⟩ := hb
  have hP := h.isPathList
  have hS := hP.isPathFrom_slice hab.le hb
  have hSlen : pathLength ((P.drop a).take (b - a + 1)) = b - a := by
    simp only [pathLength, length_slice P hab.le hb]
    omega
  have hedges : listCompleteEdges G Y ((P.drop a).take (b - a + 1)) = listCompleteEdges G Y P := by
    refine listCompleteEdges_congr fun u huY =>
      ⟨fun h => List.mem_of_mem_drop (List.mem_of_mem_take h), fun hu => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hu
    exact (mem_slice_iff P hab.le hb).mpr ⟨t, ht, hfirst ⟨ht, huY⟩, hlast ⟨ht, huY⟩, rfl⟩
  rcases (completeEdge_parity G hG.isBerge Y h.right_anticonnected P).1 _ _ _
    (Or.inl hP) (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)) hS haY hbY with hpar |
    honly
  · rw [hedges, hSlen] at hpar
    rw [Nat.even_iff, hpar, Nat.even_iff]
  · -- Only the vertices at positions `a` and `b` are `Y`-complete.
    by_cases hb1 : b = a + 1
    · subst hb1
      have hmem : s(P[a], P[a + 1]) ∈ listCompleteEdges G Y P :=
        ⟨_, List.getElem_mem _, _, List.getElem_mem _, rfl, hP.adj_succ hb, haY, hbY⟩
      have : listCompleteEdges G Y P = {s(P[a], P[a + 1])} :=
        (listCompleteEdges_subset_singleton honly).antisymm (Set.singleton_subset_iff.mpr hmem)
      rw [this, Set.ncard_singleton, Nat.add_sub_cancel_left]
    · rw [listCompleteEdges_eq_empty_of_not_adj honly
        (hP.not_adj_of_gap (by omega) hb (by omega) (by omega)), Set.ncard_empty]
      refine iff_of_true Even.zero
        (h.even_sub hG (by omega) ⟨_, haY⟩ ⟨hb, hbY⟩ fun t ⟨ht, hY⟩ => ?_)
      rcases honly _ (List.getElem_mem ht) hY with he | he
      · exact Or.inl (h.isPathFrom.nodup.getElem_inj_iff.mp he).le
      · exact Or.inr (h.isPathFrom.nodup.getElem_inj_iff.mp he).ge

/-- Let `G` be in `F₅`, and let `P` be a path from `p₁` to `pₙ` with complete ends for `X` and `Y`,
with at least two `Y`-complete vertices. The number of `Y`-complete edges of `P` is odd if and only
if exactly one of `p₁` and `pₙ` is `Y`-complete. This is part of statement 18.3 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem odd_ncard_completeEdges_iff (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hG : InF5 G)
    (h2 : {v | v ∈ P ∧ VertexComplete G v Y}.Nontrivial) :
    Odd (listCompleteEdges G Y P).ncard ↔
      ¬ (VertexComplete G p₁ Y ↔ VertexComplete G pₙ Y) := by
  obtain ⟨u, ⟨hu, huY⟩, w, ⟨hw, hwY⟩, huw⟩ := h2
  obtain ⟨a, ha⟩ := exists_isLeast_positions (p := (VertexComplete G · Y)) ⟨u, hu, huY⟩
  obtain ⟨b, hb⟩ := exists_isGreatest_positions (p := (VertexComplete G · Y)) ⟨u, hu, huY⟩
  have hab : a < b := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have hne : i ≠ j := fun he => huw (getElem_congr_idx he)
    have := ha.2 ⟨hi, huY⟩
    have := ha.2 ⟨hj, hwY⟩
    have := hb.2 ⟨hi, huY⟩
    have := hb.2 ⟨hj, hwY⟩
    omega
  have h1 : VertexComplete G p₁ Y ↔ a = 0 :=
    h.isPathFrom.zero_mem_positions_iff.symm.trans
      ⟨fun h0 => Nat.le_zero.mp (ha.2 h0), fun he => he ▸ ha.1⟩
  have hl : VertexComplete G pₙ Y ↔ b = P.length - 1 :=
    h.isPathFrom.last_mem_positions_iff.symm.trans ⟨fun hn => le_antisymm
      (Nat.le_sub_one_of_lt (lt_length_of_mem_positions hb.1)) (hb.2 hn), fun he => he ▸ hb.1⟩
  have hoddA : ¬ VertexComplete G p₁ Y → Odd a := fun hY => h.odd_first hG hY ha hb hab
  have hoddB : ¬ VertexComplete G pₙ Y → Odd (P.length - 1 - b) := fun hY =>
    h.odd_sub_last hG hY hb ha.1 hab
  have hbn := lt_length_of_mem_positions hb.1
  have heven := h.even_pathLength hG
  rw [← Nat.not_even_iff_odd, h.even_ncard_completeEdges_iff hG ha hb hab, not_iff_not, h1, hl]
  rw [h1, Nat.odd_iff] at hoddA
  rw [hl, Nat.odd_iff] at hoddB
  rw [pathLength, Nat.even_iff] at heven
  rw [Nat.even_iff]
  omega

/-- Let `P` be a path with complete ends for `X` and `Y` in a graph of the class `F₅`. If neither
end is `Y`-complete, then the number of `Y`-complete edges of `P` is even. -/
theorem even_ncard_completeEdges (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hG : InF5 G)
    (h1 : ¬ VertexComplete G p₁ Y) (hn : ¬ VertexComplete G pₙ Y) :
    Even (listCompleteEdges G Y P).ncard := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨_, u, hu, w, hw, -, hE⟩ := Set.nonempty_of_ncard_ne_zero hodd.pos.ne'
  exact (h.odd_ncard_completeEdges_iff hG ⟨u, ⟨hu, hE.2.1⟩, w, ⟨hw, hE.2.2⟩, hE.1.ne⟩).mp hodd
    (iff_of_false h1 hn)

end IsCompleteEndsPath

end PaperLib.PerfectGraph
