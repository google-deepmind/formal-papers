/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.UncoveredPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Shortcut
import Mathlib.Tactic.TypeStar

/-!
# An `X`-complete vertex and an early neighbour

Let `(X, Y, P)` be an optimal pseudowheel in the class `F₇`, where `P = p₁-⋯-pₙ`, and let the
`Y`-complete vertices of `P` other than `p₁` be between the positions `i` and `j`. Let `F` be a
smallest attaching set without a covering subpath. This file shows that `F` cannot have both an
`X`-complete vertex `g` and a vertex `f` with a neighbour strictly between `p₁` and the vertex at
position `j`. Suppose it has. Then `F` is the vertex set of a path `R` from `f` to `g`, and `g` is
its only `X`-complete vertex. Let `a` and `b` be the positions of the first and the last neighbour
of `f`.

The set `F \ {f}` has a covering subpath. Since `g` is `X`-complete, either all its neighbours are
at position `j` or later, or `p₁` is its only possible neighbour. In the first case the path
`p₁-⋯-pₐ-R` shows that `a < i`, by optimality, and then `R` closes a hole with all `Y`-complete
edges of `P`. This is impossible.

In the second case the path from `g` through `f` and position `b` to `pₙ` has `X`-complete ends that
are not `Y`-complete. So the number of `Y`-complete edges after position `b` is even. The total
number is odd, so `i < b`, and then `i ≤ a`. By optimality `p₁` has a neighbour in `F`.

* If `p₁` has a neighbour in `F` other than `g`, then there is a pseudowheel whose path starts with
  `p₁`, enters `F` and leaves it from `f` to position `b`. It misses the vertex at position `i`,
  which contradicts optimality.
* If `g` is the only neighbour of `p₁` in `F`, then `p₁-⋯-pₐ-R` is a hole. It has an even number of
  `Y`-complete edges, so another one is between the positions `a` and `b`, and `b = a + 1`. The only
  `X`-complete vertices of the hole are `p₁` and `g`. So `X` contains a hat or a leap for the hole
  at this edge. A hat gives a long prism, and a leap gives an odd hole through `pₙ`.

## Main results

* `IsUncoveredPath.false_of_vertexComplete`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {P R : List V} {p₁ pₙ f g : V}
  {i j a b : ℕ}

namespace IsUncoveredPath

/-! ### The first neighbour -/

/-- Suppose `g` is the only `X`-complete vertex of `R`, the first neighbour of `f` is at position
`a < j`, and all neighbours of the other vertices of `R` are after position `a`. Then `a < i`. -/
private theorem first_lt (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hX : ∀ u ∈ R, VertexComplete G u X ↔ u = g) (ha : IsLeast (positions P (G.Adj f)) a)
    (haj : a < j) (hafter : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), a < t) : a < i := by
  by_contra hia
  have hi2 := h.two_le
  have hR2 := h.two_le_length
  have := (h.not_vertexComplete_of_shortcut h.toIsAttachingSet h.isPathFrom_inside
    h.first_mem_inside (fun _ => Or.inl)
    (fun u hu _ _ => adj_iff_of_isLeast ha (hafter u hu)) hX (by omega)
    (Nat.lt_of_succ_lt h.succ_lt_length) haj j.lt_succ_self h.vertexComplete_right).1 i
    ((not_lt.mp hia).trans_lt ha.1.fst) (not_lt.mp hia) h.vertexComplete_left
  omega

/-! ### Only `f` has neighbours after the first vertex -/

/-- Suppose the last neighbour of `f` is at position `b > 0`, the other vertices of `R` have no
neighbours after `p₁`, and `g` is the only `X`-complete vertex of `R`. Then the number of
`Y`-complete edges of `P` from position `b` on is even. -/
private theorem even_ncard_drop (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hX : ∀ u ∈ R, VertexComplete G u X ↔ u = g) (hb : IsGreatest (positions P (G.Adj f)) b)
    (hb0 : 0 < b) (hzero : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), t = 0) :
    Even (listCompleteEdges G Y (P.drop b)).ncard := by
  have hn := h.succ_lt_length
  have hR2 := h.two_le_length
  have hP : ∀ u ∈ R, u ∉ P := h.notMem_path
  by_cases h3 : b + 3 ≤ P.length
  · have hends : IsCompleteEndsPath G X Y (R.reverse ++ P.drop b) g pₙ :=
      { h with
        isPathFrom := h.isPathFrom.append_drop hb.1.fst
          h.isPathFrom_inside.reverse fun u hu t ht hbt =>
            have hu := List.mem_reverse.mp hu
            ⟨fun he => hP u hu (he ▸ List.getElem_mem ht),
              adj_iff_of_isGreatest hb (fun huf t ht => hzero u hu huf t ht ▸ hb0) ht hbt⟩
        five_le_length := by
          rw [List.length_append, List.length_reverse, List.length_drop]
          omega
        notMem := fun u hu => (List.mem_append.mp hu).elim
          (fun hu => h.notMem_sets u (List.mem_reverse.mp hu))
          fun hu => h.notMem u (List.mem_of_mem_drop hu)
        vertexComplete_left_iff := fun u hu => by
          rcases List.mem_append.mp hu with hu | hu
          · rw [List.mem_reverse] at hu
            rw [hX u hu, or_iff_left fun he : u = pₙ => hP u hu (he ▸ h.last_mem)]
          · rw [h.vertexComplete_left_iff_of_mem_drop hb0 hu, or_iff_right fun he : u = g =>
              hP g h.last_mem_inside (he ▸ List.mem_of_mem_drop hu)] }
    have heven := hends.even_ncard_completeEdges h.inF7.toInF5
      (h.not_vertexComplete g h.last_mem_inside) h.not_vertexComplete_last
    rwa [listCompleteEdges_congr fun u huY => List.mem_append.trans (or_iff_right fun hu =>
      h.not_vertexComplete u (List.mem_reverse.mp hu) huY)] at heven
  · -- The only possible `Y`-complete vertex is the one at position `j`.
    rw [listCompleteEdges_eq_empty fun u hu w hw hE => ?_, Set.ncard_empty]
    · exact Even.zero
    obtain ⟨t, ht, hbt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hu
    obtain ⟨r, hr, hbr, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hw
    have h1 := h.eq_zero_or_mem t ⟨ht, hE.2.1⟩
    have h2 := h.eq_zero_or_mem r ⟨hr, hE.2.2⟩
    have := (h.isPathList.adj_iff ht hr).mp hE.1
    omega

/-- Suppose `g` is the only `X`-complete vertex of `R`, the only possible neighbour of the vertices
of `R` other than `f` on `P` is `p₁`, and the first and the last neighbour of `f` are at positions
`a` and `b > 0`. Then `i < b` and `i ≤ a`. -/
private theorem range_start_lt_and_le (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hX : ∀ u ∈ R, VertexComplete G u X ↔ u = g) (ha : IsLeast (positions P (G.Adj f)) a)
    (hb : IsGreatest (positions P (G.Adj f)) b) (hb0 : 0 < b)
    (hzero : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), t = 0) : i < b ∧ i ≤ a := by
  -- After position `b` the number of `Y`-complete edges is even, but in total it is odd.
  have hib : i < b := by
    by_contra hbi
    refine Nat.not_even_iff_odd.mpr (h.odd_ncard_completeEdges h.inF7) ?_
    rw [(listCompleteEdges_subset fun u hu w hw hE => ?_).antisymm
      (listCompleteEdges_subset fun u hu _ _ _ => List.mem_of_mem_drop hu)]
    · exact h.even_ncard_drop hX hb hb0 hzero
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hw
    have := h.mem_range_of_edgeComplete h.toIsCompleteRange ht hr hE
    exact mem_drop_iff_exists_le_getElem.mpr ⟨t, ht, by omega, rfl⟩
  refine ⟨hib, ?_⟩
  by_contra hai
  exact hib.not_ge (h.le_of_adj_of_lt ha.1 ⟨hib.trans hb.1.fst, h.vertexComplete_left⟩
    (not_le.mp hai) f h.first_mem_inside h.ne b hb.1)

/-- Suppose `g` is the only `X`-complete vertex of `R`, the only possible neighbour of the vertices
of `R` other than `f` on `P` is `p₁`, and the last neighbour of `f` is at position `b` with
`i < b ≤ j`. If `f` is not adjacent to `p₁`, then no vertex of `R` except `g` is adjacent to `p₁`,
since otherwise there is a pseudowheel that misses the vertex at position `i`. -/
private theorem eq_last_of_adj_first (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hX : ∀ u ∈ R, VertexComplete G u X ↔ u = g) (hb : IsGreatest (positions P (G.Adj f)) b)
    (hib : i < b) (hbj : b ≤ j) (hf1 : ¬ G.Adj f p₁)
    (hzero : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), t = 0) :
    ∀ u ∈ R, G.Adj u p₁ → u = g := by
  have hn := h.succ_lt_length
  have hi2 := h.two_le
  have hR := h.isPathFrom_inside
  intro u hu hu1
  -- Let `R[m]` be the first vertex of `R` that is adjacent to `p₁`.
  obtain ⟨m, hm⟩ := exists_isLeast_positions (p := (G.Adj · p₁)) ⟨u, hu, hu1⟩
  have hml := lt_length_of_mem_positions hm.1
  have hm0 : m ≠ 0 := fun he => hf1 (hR.zero_mem_positions_iff.mp (he ▸ hm.1))
  by_contra hug
  have hmR : m + 1 < R.length := by
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hu
    have := hm.2 ⟨hr, hu1⟩
    have := hR.succ_lt_of_getElem_ne hr hug
    omega
  -- The path from `R[m]` back to `f` leaves `P` at `p₁` and enters it at position `b`.
  have hSR : ∀ w ∈ (R.take (m + 1)).reverse, w ∈ R := fun w hw =>
    List.mem_of_mem_take (List.mem_reverse.mp hw)
  have hSm : ∀ w ∈ (R.take (m + 1)).reverse, G.Adj w p₁ → w = R[m] := fun w hw hw1 => by
    obtain ⟨r, hr, hrm, rfl⟩ := mem_take_succ_iff_exists_getElem.mp (List.mem_reverse.mp hw)
    exact getElem_congr_idx ((getElem_iff_eq_of_isLeast hm hr hrm).mp hw1)
  have hSX : ∀ w ∈ (R.take (m + 1)).reverse, ¬ VertexComplete G w X := fun w hw => by
    obtain ⟨r, hr, hrm, rfl⟩ := mem_take_succ_iff_exists_getElem.mp (List.mem_reverse.mp hw)
    rw [hX _ (List.getElem_mem hr), hR.getElem_eq_last_iff]
    omega
  exact hbj.not_gt (h.lt_and_lt_of_shortcut (a := 0) (t := j) h.toIsAttachingSet
    (hR.take_succ hml).reverse hSR hSX hb.1.fst
    (fun w hw _ => adj_iff_of_isLeast ⟨h.isPathFrom.zero_mem_positions_iff.mpr hm.1.snd,
      fun t _ => t.zero_le⟩ fun hne t ht => Nat.pos_of_ne_zero fun he => hne (hSm w hw
        (h.isPathFrom.zero_mem_positions_iff.mp (he ▸ ht))))
    (fun w hw _ => adj_iff_of_isGreatest hb fun hwf t ht => by
      have := hzero w (hSR w hw) hwf t ht
      omega)
    (by rw [List.length_reverse, List.length_take_of_le hml]; omega) (hib.trans hb.1.fst)
    (by omega) hib h.vertexComplete_left (Nat.lt_of_succ_lt hn) h.vertexComplete_right
    (by omega)).2

/-! ### The hole through the first vertex -/

/-- Suppose the last neighbour of `f` is at position `a + 1`, the only possible neighbour of the
vertices of `R` other than `f` on `P` is `p₁`, and the only edges between `p₁-⋯-pₐ` and `R` are
`pₐf` and `p₁g`. Then the hole `p₁-⋯-pₐ-R` has no hat `x ∈ X` at the edge `p₁g`. Otherwise a path
from `x` through `pₙ` to position `a + 1` completes a long prism. -/
private theorem false_of_hat (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g) (ha1 : 1 < a)
    (hb : IsGreatest (positions P (G.Adj f)) (a + 1))
    (hzero : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), t = 0)
    (hal : a < P.length) (hcross : ∀ x ∈ P.take (a + 1), ∀ u ∈ R,
      (G.Adj x u ↔ x = P[a] ∧ u = f ∨ x = p₁ ∧ u = g)) {x : V} (hxX : x ∈ X)
    (hx1 : G.Adj x p₁) (hxg : G.Adj x g)
    (hx : ∀ u ∈ P.take (a + 1) ++ R, u ≠ p₁ → u ≠ g → ¬ G.Adj x u) : False := by
  have hP := h.isPathFrom
  have hR := h.isPathFrom_inside
  have hbl := hb.1.fst
  have hxP : ∀ (t : ℕ) (ht : t < P.length), P[t] ≠ x := fun t ht he =>
    (h.notMem x (he ▸ List.getElem_mem ht)).1 hxX
  have hRP : ∀ u ∈ R, ∀ (t : ℕ) (ht : t < P.length), P[t] ≠ u := fun u hu t ht he =>
    h.notMem_path u hu (he ▸ List.getElem_mem ht)
  have hdrop := hP.drop hbl
  obtain ⟨S, hS, hSmem⟩ := ConnectedSet.exists_isPathFrom
    (hdrop.isPathList.connectedSet_setOf_mem.union_singleton
      ⟨pₙ, hdrop.ends_mem.2, (h.vertexComplete_left_last x hxX).symm⟩)
    (Or.inr rfl) (Or.inl hdrop.ends_mem.1)
  have hSmem' : ∀ w ∈ S, w = x ∨ ∃ (t : ℕ) (ht : t < P.length), a + 1 ≤ t ∧ P[t] = w :=
    fun w hw => (hSmem w hw).symm.imp_right mem_drop_iff_exists_le_getElem.mp
  refine h.inF7.not_isLongPrism ⟨_, _, _, isPrism_of_paths (P₀ := P.take (a + 1))
    (P₁ := R.reverse) (P₂ := S)
    (fun he => (zero_lt_one.trans ha1).ne' ((hP.getElem_eq_first_iff hal).mp he.symm))
    h.ne.symm (hxP _ hbl).symm (hP.take_succ hal) hR.reverse hS
    (fun w hw u hu => (hcross w hw u (List.mem_reverse.mp hu)).trans or_comm)
    (fun w hw u hu => ?_) (fun w hw u hu => ?_), 0, ?_⟩
  · obtain ⟨r, hr, hra, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hw
    rcases hSmem' u hu with rfl | ⟨t, ht, hat, rfl⟩
    · rw [or_iff_left fun hc => hxP _ hbl hc.2.symm, and_iff_left rfl]
      refine ⟨fun hadj => ?_, fun he => he ▸ hx1.symm⟩
      by_contra hne
      exact hx _ (List.mem_append_left _ hw) hne (hRP g h.last_mem_inside r hr) hadj.symm
    · rw [or_iff_right fun hc => hxP t ht hc.2, hP.isPathList.adj_iff hr ht,
        hP.nodup.getElem_inj_iff, hP.nodup.getElem_inj_iff]
      omega
  · rw [List.mem_reverse] at hw
    rcases hSmem' u hu with rfl | ⟨t, ht, hat, rfl⟩
    · rw [or_iff_left fun hc => hxP _ hbl hc.2.symm, and_iff_left rfl]
      refine ⟨fun hadj => ?_, fun he => he ▸ hxg.symm⟩
      by_contra hne
      exact hx w (List.mem_append_right _ hw)
        (fun he => h.notMem_path w hw (he ▸ h.first_mem)) hne hadj.symm
    · rw [or_iff_right fun hc => hxP t ht hc.2, hP.nodup.getElem_inj_iff]
      exact adj_iff_of_isGreatest hb (fun hwf t ht => by have := hzero w hw hwf t ht; omega) ht hat
  · simp only [Matrix.cons_val]
    rwa [pathLength, List.length_take_of_le hal]

/-- Suppose the last neighbour of `f` is at position `a + 1`, where `2 ≤ a < j`, and the only
possible neighbour of the vertices of `R` other than `f` on `P` is `p₁`. Suppose the only edges
between `p₁-⋯-pₐ` and `R` are `pₐf` and `p₁g`, and `g` is the only `X`-complete vertex of `R`. Then
`p₁-⋯-pₐ-R` is not a hole. -/
private theorem not_isHoleList (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hX : ∀ u ∈ R, VertexComplete G u X ↔ u = g) (ha2 : 2 ≤ a) (haj : a < j)
    (hb : IsGreatest (positions P (G.Adj f)) (a + 1))
    (hzero : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), t = 0)
    (hal : a < P.length) (hcross : ∀ x ∈ P.take (a + 1), ∀ u ∈ R,
      (G.Adj x u ↔ x = P[a] ∧ u = f ∨ x = p₁ ∧ u = g)) :
    ¬ IsHoleList G (P.take (a + 1) ++ R) := by
  intro hC
  have hn := h.succ_lt_length
  have hR2 := h.two_le_length
  have hgR := h.last_mem_inside
  have hp₁ := (h.isPathFrom.take_succ hal).ends_mem.1
  -- The only `X`-complete vertices of the hole are `p₁` and `g`.
  rcases hat_or_leap_of_complete_edge G h.inF7.isBerge X h.left_anticonnected _ hC
    (fun u hu => (List.mem_append.mp hu).elim (fun hu => (h.notMem u (List.mem_of_mem_take hu)).1)
      fun hu => (h.notMem_sets u hu).1)
    (by rw [List.length_append, List.length_take_of_le hal]; omega) p₁ g
    (List.mem_append_left _ hp₁) (List.mem_append_right _ hgR)
    ((hcross p₁ hp₁ g hgR).mpr (Or.inr ⟨rfl, rfl⟩)) h.vertexComplete_left_first
    ((hX g hgR).mpr rfl)
    (fun u hu huX => (List.mem_append.mp hu).imp (fun hu => by
      obtain ⟨t, ht, hta, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hu
      rw [h.vertexComplete_left_getElem_iff] at huX
      exact (h.isPathFrom.getElem_eq_first_iff ht).mpr (by omega)) fun hu => (hX u hu).mp huX) with
    ⟨x, hxX, -, -, -, -, hx1, hxg, hx⟩ | ⟨x, hxX, y, hyX, hleap⟩
  · exact h.false_of_hat (by omega) hb hzero hal hcross hxX hx1 hxg hx
  · -- The vertex `pₙ` is a common neighbour of the leap and has no neighbour on the hole.
    have hpC : ∀ u ∈ P.take (a + 1) ++ R, ¬ G.Adj pₙ u := fun u hu hadj => by
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨t, ht, hta, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hu
        have := (h.isPathFrom.adj_last_iff ht).mp hadj
        omega
      · have hun := h.isPathFrom.last_mem_positions_iff.mpr hadj.symm
        by_cases huf : u = f
        · have := hb.2 (huf ▸ hun)
          omega
        · have := hzero u hu huf _ hun
          omega
    have hpX := h.vertexComplete_left_last
    exact hleap.elim
      (fun hl => hl.false_of_common_neighbour h.inF7.isBerge (hpX x hxX) (hpX y hyX) hpC)
      fun hl => hl.false_of_common_neighbour h.inF7.isBerge (hpX x hxX) (hpX y hyX) hpC

/-- Suppose `g` is the only `X`-complete vertex of `R`, the only possible neighbour of the vertices
of `R` other than `f` on `P` is `p₁`, and the first and the last neighbour of `f` are at positions
`a` and `b`, where `i ≤ a < j`. If `p₁-⋯-pₐ-R` is a hole, then `b = a + 1`. The reason is that this
hole has an even number of `Y`-complete edges, all of them on `P`, and the number of them after
position `b` is even as well. -/
private theorem eq_add_one_of_isHoleList (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hX : ∀ u ∈ R, VertexComplete G u X ↔ u = g) (ha : IsLeast (positions P (G.Adj f)) a)
    (hb : IsGreatest (positions P (G.Adj f)) b) (hia : i ≤ a)
    (hzero : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), t = 0)
    (hC : IsHoleList G (P.take (a + 1) ++ R)) : b = a + 1 := by
  have hP := h.isPathFrom
  have hi2 := h.two_le
  have hal := lt_length_of_mem_positions ha.1
  have hab := ha.2 hb.1
  have hleft : Even (listCompleteEdges G Y (P.take (a + 1))).ncard := by
    have := even_completeEdges_of_not_adj h.inF7.isBerge h.right_anticonnected hC
      ⟨List.mem_append_left _ (hP.take_succ hal).ends_mem.1, h.vertexComplete_first⟩
      ⟨List.mem_append_left _ (mem_take_succ_iff_exists_getElem.mpr ⟨i, _, hia, rfl⟩),
        h.vertexComplete_left⟩
      (fun he => by have := (hP.getElem_eq_first_iff _).mp he.symm; omega)
      (by rw [h.isPathFrom.adj_first_iff]; omega)
    rwa [listCompleteEdges_congr fun u huY => List.mem_append.trans
      (or_iff_left fun hu => h.not_vertexComplete u hu huY)] at this
  by_contra hne
  -- Otherwise no `Y`-complete edge is between the positions `a` and `b`.
  have hlt : ∀ t ∈ positions P (VertexComplete G · Y), a < t → b ≤ t := fun t ht hat =>
    h.le_of_adj_of_lt ha.1 ht hat f h.first_mem_inside h.ne b hb.1
  have hdrop : listCompleteEdges G Y (P.drop a) = listCompleteEdges G Y (P.drop b) := by
    refine (listCompleteEdges_subset fun u hu w hw hE => ?_).antisymm
      (listCompleteEdges_subset fun u hu _ _ _ => (List.drop_subset_drop_left P hab) hu)
    obtain ⟨t, ht, hat, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hu
    obtain ⟨r, hr, har, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hw
    refine mem_drop_iff_exists_le_getElem.mpr ⟨t, ht, ?_, rfl⟩
    have h1 := hlt t ⟨ht, hE.2.1⟩
    have h2 := hlt r ⟨hr, hE.2.2⟩
    have := (hP.isPathList.adj_iff ht hr).mp hE.1
    omega
  refine Nat.not_even_iff_odd.mpr (h.odd_ncard_completeEdges h.inF7) ?_
  rw [hP.isPathList.ncard_listCompleteEdges_split hal, hdrop]
  exact hleft.add (h.even_ncard_drop hX hb (by omega) hzero)

/-- Suppose `g` is the only `X`-complete vertex of `R`, the only possible neighbour of the vertices
of `R` other than `f` on `P` is `p₁`, and `f` has a neighbour strictly between `p₁` and the vertex
at position `j`. This is impossible. -/
private theorem false_of_adj_only_first (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hX : ∀ u ∈ R, VertexComplete G u X ↔ u = g) {c : ℕ} (hc : c ∈ positions P (G.Adj f))
    (hc0 : 0 < c) (hcj : c < j)
    (hzero : ∀ u ∈ R, u ≠ f → ∀ t ∈ positions P (G.Adj u), t = 0) : False := by
  have hP := h.isPathFrom
  have hi2 := h.two_le
  have hfR := h.first_mem_inside
  have hex : ∃ x ∈ P, G.Adj f x := ⟨_, List.getElem_mem hc.fst, hc.snd⟩
  obtain ⟨a, ha⟩ := exists_isLeast_positions hex
  obtain ⟨b, hb⟩ := exists_isGreatest_positions hex
  have hal := lt_length_of_mem_positions ha.1
  have haj : a < j := (ha.2 hc).trans_lt hcj
  have hbj := h.le_of_adj_of_lt ha.1 ⟨_, h.vertexComplete_right⟩ haj f hfR h.ne b hb.1
  -- Some `Y`-complete edge is before position `b`, so `i < b`, and then `i ≤ a`.
  obtain ⟨hib, hia⟩ := h.range_start_lt_and_le hX ha hb (hc0.trans_le (hb.2 hc)) hzero
  have hf1 : ¬ G.Adj f p₁ := fun hadj => by
    have := ha.2 (hP.zero_mem_positions_iff.mpr hadj)
    omega
  have honly := h.eq_last_of_adj_first hX hb hib hbj hf1 hzero
  -- By optimality `p₁` has a neighbour on `R`, and it is `g`.
  have hg1 : G.Adj g p₁ := by
    by_contra hg1
    refine hia.not_gt (h.first_lt hX ha haj fun u hu huf t ht => ?_)
    obtain rfl := hzero u hu huf t ht
    have hu1 := hP.zero_mem_positions_iff.mp ht
    exact absurd (honly u hu hu1 ▸ hu1) hg1
  have hcross : ∀ x ∈ P.take (a + 1), ∀ u ∈ R,
      (G.Adj x u ↔ x = P[a] ∧ u = f ∨ x = p₁ ∧ u = g) := fun x hx u hu => by
    obtain ⟨t, ht, hta, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
    constructor
    · intro hadj
      by_cases huf : u = f
      · subst huf
        exact Or.inl ⟨getElem_congr_idx
          ((getElem_iff_eq_of_isLeast ha ht hta).mp hadj.symm), rfl⟩
      · obtain rfl := hzero u hu huf t ⟨ht, hadj.symm⟩
        rw [hP.getElem_zero] at hadj ⊢
        exact Or.inr ⟨rfl, honly u hu hadj.symm⟩
    · rintro (⟨he, rfl⟩ | ⟨he, rfl⟩)
      · exact he ▸ ha.1.snd.symm
      · exact he ▸ hg1.symm
  have hC : IsHoleList G (P.take (a + 1) ++ R) :=
    (hP.take_succ hal).isHoleList_append h.isPathFrom_inside
      (fun u hu huR => h.notMem_path u huR (List.mem_of_mem_take hu)) hcross
      (by have := h.two_le_length; rw [List.length_take_of_le hal]; omega)
  obtain rfl := h.eq_add_one_of_isHoleList hX ha hb hia hzero hC
  exact h.not_isHoleList hX (hi2.trans hia) haj hb hzero hal hcross hC

/-! ### The contradiction -/

/-- It is impossible that `g` is `X`-complete and `f` has a neighbour strictly between `p₁` and the
vertex at position `j`. -/
theorem false_of_vertexComplete (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hgX : VertexComplete G g X) {c : ℕ} (hc : c ∈ positions P (G.Adj f)) (hc0 : 0 < c)
    (hcj : c < j) : False := by
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  have hfR := h.first_mem_inside
  have hj : j ∈ positions P (VertexComplete G · Y) := ⟨_, h.vertexComplete_right⟩
  -- The vertex `g` is the only `X`-complete one, since the other vertices have a covering subpath.
  have hX : ∀ u ∈ R, VertexComplete G u X ↔ u = g := fun u hu => by
    refine ⟨fun huX => ?_, fun he => he ▸ hgX⟩
    by_contra hug
    rcases h.hasCoveringSubpath_ne_last.eq_zero_or_le ⟨hu, hug⟩ huX hj hn with h0 | hle
    · exact hc0.ne' (h0 f ⟨hfR, h.ne⟩ c hc)
    · exact hcj.not_ge (hle f ⟨hfR, h.ne⟩ c hc)
  rcases h.hasCoveringSubpath_ne_first.eq_zero_or_le ⟨h.last_mem_inside, h.ne.symm⟩ hgX hj hn
    with hzero | hle
  · exact h.false_of_adj_only_first hX hc hc0 hcj fun u hu huf => hzero u ⟨hu, huf⟩
  -- The other vertices of `R` have neighbours only from position `j` on.
  have hex : ∃ x ∈ P, G.Adj f x := ⟨_, List.getElem_mem hc.fst, hc.snd⟩
  obtain ⟨a, ha⟩ := exists_isLeast_positions hex
  have haj : a < j := (ha.2 hc).trans_lt hcj
  have hai := h.first_lt hX ha haj fun u hu huf t ht => haj.trans_le (hle u ⟨hu, huf⟩ t ht)
  have hleft := h.le_of_adj_of_lt ha.1 ⟨_, h.vertexComplete_left⟩ hai
  by_cases hg : ∃ x ∈ P, G.Adj g x
  · exact h.false_of_adj hleft (fun u hu huf => hle u ⟨hu, huf⟩) hex hg
  · refine h.false_of_adj_only_first hX hc hc0 hcj fun u hu huf t ht => ?_
    by_cases hug : u = g
    · exact absurd ⟨_, List.getElem_mem ht.fst, hug ▸ ht.snd⟩ hg
    · have := hleft u hu hug t ht
      have := hle u ⟨hu, huf⟩ t ht
      omega

end IsUncoveredPath

end PaperLib.PerfectGraph
