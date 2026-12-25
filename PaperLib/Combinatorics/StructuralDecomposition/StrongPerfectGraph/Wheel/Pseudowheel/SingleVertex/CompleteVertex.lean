/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.Uncovered
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePairEvenPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompletePair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CoveringSubpath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.FiveVertexTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Shortcut
import Mathlib.Tactic.TypeStar

/-!
# An `X`-complete vertex has a covering subpath

Let `(X, Y, P)` be an optimal pseudowheel in the class `F₇`, where `P = p₁-⋯-pₙ`, and let `v` be a
vertex outside it that is not `Y`-complete and has no covering subpath. This file shows that `v` is
not `X`-complete. Suppose it is. Positions on `P` are counted from zero.

If `v` is adjacent to `p₁`, then `Y ∪ {v}` is anticonnected and complete to `X`. Since `Y` is as
large as possible, `p₁` is the only vertex of `P` complete to `Y ∪ {v}`. A result on such paths then
gives a contradiction, because `v` and every vertex of `Y` have a neighbour inside `P`.

Otherwise, let `m` be the position of the first neighbour of `v`.

1. The path `p₁-⋯-pₘ-v` has `X`-complete ends, so `m` is odd. By optimality its only `Y`-complete
   vertex is `p₁`.
2. Let `Q` be the path from `v` to a `Y`-complete vertex `q` between the positions `i` and `j`. It
   is odd, because `p₁` has no neighbour on it. So `p₁-⋯-pₘ-Q` is odd with `Y`-complete ends, and
   it has length three. Hence `m = 1` and every `Y`-complete vertex of `P` is adjacent to `v`,
   except possibly the ones at positions `0` and `2`.
3. The vertex at position `i` is not adjacent to `v`. Otherwise it would be the only vertex up to
   position `i` that is complete to `Y ∪ {v}`, and then `i` would be odd. So `i = 2`.
4. The next neighbour of `v` is at position `3` and is `Y`-complete. So the first four vertices of
   `P` and `v` form a track that cannot exist in the class `F₇`.

## Main results

* `IsUncoveredVertex.not_vertexComplete_left`: the vertex `v` is not `X`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V} {P Q : List V} {p₁ pₙ v q : V}
  {i j a b : ℕ}

namespace IsUncoveredVertex

omit [Finite V] in
/-- If `v` is `X`-complete, then `X` is complete to `Y ∪ {v}`. -/
private theorem isCompleteBetween_union_singleton (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hvX : VertexComplete G v X) : G.IsCompleteBetween X (Y ∪ {v}) :=
  fun x hx _ hy => hy.elim (fun hy => h.isCompleteBetween hx hy) fun hy => hy ▸ (hvX x hx).symm

/-- If `v` is `X`-complete, then it is not adjacent to `p₁`. -/
private theorem not_adj_first (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hvX : VertexComplete G v X) : ¬ G.Adj v p₁ := by
  intro hv1
  have hP := h.isPathFrom
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  have hi2 := h.two_le
  have hYv := h.right_anticonnected.union_singleton h.not_vertexComplete
  have hXYv := h.isCompleteBetween_union_singleton hvX
  have hends : IsCompleteEndsPath G X (Y ∪ {v}) P p₁ pₙ :=
    { h with
      disjoint := Set.disjoint_union_right.mpr
        ⟨h.disjoint, Set.disjoint_singleton_right.mpr h.vertex_notMem_left⟩
      right_nonempty := h.right_nonempty.inl
      right_anticonnected := hYv
      isCompleteBetween := hXYv
      notMem := fun u hu => ⟨(h.notMem u hu).1, fun huY => huY.elim (h.notMem u hu).2
        fun he => h.vertex_notMem_path (he ▸ hu)⟩ }
  -- Since `Y` cannot be enlarged, `p₁` is the only vertex of `P` complete to `Y ∪ {v}`.
  have honly := hends.vertexComplete_right_iff
    (fun hpw => h.not_ssubset _ hpw ((Set.ssubset_iff_of_subset Set.subset_union_left).mpr
      ⟨v, Or.inr rfl, h.vertex_notMem_right⟩))
    (vertexComplete_union_singleton.mpr ⟨h.vertexComplete_first, hv1.symm⟩)
    (fun hY => h.not_vertexComplete_second (vertexComplete_union_singleton.mp hY).1)
    (fun hY => h.not_vertexComplete_last (vertexComplete_union_singleton.mp hY).1)
  have htail : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t → P[t] ∈ P.tail := fun t ht h1 =>
    List.drop_one (l := P) ▸ mem_drop_iff_exists_le_getElem.mpr ⟨t, ht, h1, rfl⟩
  have hiY := h.vertexComplete_left
  rcases anticomplete_or_path_of_complete_pair h.inF7.isBerge hYv h.left_anticonnected hXYv.symm hP
    (h.even_pathLength h.inF7.toInF5) (by simp only [pathLength]; omega) honly
    h.vertexComplete_left_iff with
    ⟨y, hy | hy, hno⟩ | ⟨y₁, hy₁, y₂, hy₂, -, hL⟩
  · exact hno _ (htail i _ (by omega)) (hiY y hy).symm
  · obtain ⟨t, ⟨ht, hvt⟩, h1, -⟩ := h.exists_adj_between
    exact hno _ (htail t ht (by omega)) ((hy : y = v) ▸ hvt)
  · -- The vertex at position `i` is adjacent to neither end of the longer path.
    have hL' : IsPathFrom G (y₁ :: (P.tail ++ [y₂])) y₁ y₂ :=
      ⟨hL, rfl, by rw [← List.cons_append, List.getLast?_concat]⟩
    have h1 := hP.tail (by omega)
    rcases hy₁ with hy₁ | hy₁
    · have := (hL'.adj_head_iff_of_cons_concat h1.head?_eq _ (htail i _ (by omega))).mp
        (hiY y₁ hy₁).symm
      rw [hP.nodup.getElem_inj_iff] at this
      omega
    rcases hy₂ with hy₂ | hy₂
    · have := (hL'.adj_last_iff_of_cons_concat h1.getLast?_eq _ (htail i _ (by omega))).mp
        (hiY y₂ hy₂).symm
      rw [h.isPathFrom.getElem_eq_last_iff] at this
      omega
    · refine (List.nodup_cons.mp hL.nodup).1 (List.mem_append_right _ ?_)
      rw [(hy₁ : y₁ = v), (hy₂ : y₂ = v)]
      exact List.mem_singleton_self v

/-- Suppose `v` is `X`-complete, and its first neighbour on `P` is at position `a`. Then `a` is odd
and `a < i`. -/
private theorem odd_first_adj (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hvX : VertexComplete G v X) (ha : IsLeast (positions P (G.Adj v)) a) :
    Odd a ∧ a < i := by
  have hv1 := h.not_adj_first hvX
  have hn := h.succ_lt_length
  have hi2 := h.two_le
  have ha0 : a ≠ 0 := fun he => hv1 (h.isPathFrom.zero_mem_positions_iff.mp (he ▸ ha.1))
  obtain ⟨t, ⟨ht, hvt⟩, -, htj⟩ := h.exists_adj_between
  have hat := ha.2 ⟨ht, hvt⟩
  have hS := isPathFrom_singleton G v
  have hpath := h.isPathFrom.take_append_of_isLeast h.vertex_notMem_path ha hS
    fun _ hu => Or.inl (List.mem_singleton.mp hu)
  have hlen : pathLength (P.take (a + 1) ++ [v]) = a + 1 :=
    pathLength_take_append (hat.trans_lt ht) hS.ne_nil
  have hint : ∀ u ∈ interior (P.take (a + 1) ++ [v]),
      ∃ (t : ℕ) (ht : t < P.length), 0 < t ∧ t ≤ a ∧ P[t] = u := fun u hu =>
    (h.isPathFrom.mem_interior_take_append hpath hu).resolve_right
      fun hu => hu.2 (List.mem_singleton.mp hu.1)
  have heven := even_pathLength_of_no_interior_adj h.inF7.isBerge hpath (by omega)
    h.left_anticonnected (fun u hu => by
      obtain ⟨r, hr, h1, h2, rfl⟩ := hint u hu
      exact (h.vertexComplete_left_getElem_iff hr).not.mpr (by omega)) h.vertexComplete_left_first
    hvX h.vertexComplete_left_last fun u hu => by
      obtain ⟨r, hr, h1, h2, rfl⟩ := hint u hu
      rw [h.isPathFrom.adj_last_iff hr]
      omega
  rw [hlen, Nat.even_add_one, Nat.not_even_iff_odd] at heven
  refine ⟨heven, ?_⟩
  -- Otherwise the path `p₁-⋯-pₐ-v` has a second `Y`-complete vertex, at position `i`.
  by_contra hia
  obtain ⟨c, hc⟩ := heven
  have := (h.not_vertexComplete_of_shortcut (isAttachingSet_singleton h.vertex_notMem_left
    h.vertex_notMem_right h.vertex_notMem_path h.not_vertexComplete) hS rfl
    (fun u hu => Or.inl (List.mem_singleton.mp hu)) (fun u _ hu t ht hta => by
      rw [Set.mem_singleton_iff.mp hu, getElem_iff_eq_of_isLeast ha ht hta, and_iff_right rfl])
    (fun u hu => iff_of_true (List.mem_singleton.mp hu ▸ hvX) (List.mem_singleton.mp hu))
    (by rw [List.length_singleton]; omega) (by omega : j < P.length) (by omega) j.lt_succ_self
    h.vertexComplete_right).1 i (by omega) (by omega) h.vertexComplete_left
  omega

/-- Suppose `v` is `X`-complete, and its first neighbour on `P` is at position `a`. Then `a = 1`,
and `v` is adjacent to every `Y`-complete vertex of `P`, except possibly those at positions `0` and
`2`. -/
private theorem first_adj_eq_one (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hvX : VertexComplete G v X) (ha : IsLeast (positions P (G.Adj v)) a) :
    a = 1 ∧ ∀ (t : ℕ) (ht : t < P.length), VertexComplete G P[t] Y → t = 0 ∨ t = 2 ∨
      G.Adj v P[t] := by
  obtain ⟨haodd, hai⟩ := h.odd_first_adj hvX ha
  have hn := h.succ_lt_length
  obtain ⟨Q, q, hQ⟩ := h.exists_isPathToComplete
  have hvq := h.ne_of_isPathToComplete hQ
  -- The path `Q` is odd, since `p₁` has no neighbour on it.
  have hQodd := h.odd_pathLength h.inF7.isBerge hQ.isPathFrom hvq (fun u hu => by
      by_cases huv : u = v
      · exact iff_of_true (huv ▸ hvX) huv
      · obtain ⟨t, ht, h1, h2, rfl⟩ := hQ.exists_getElem u hu huv
        exact iff_of_false ((h.vertexComplete_left_getElem_iff ht).not.mpr (by omega)) huv)
    hQ.vertexComplete_iff fun u hu => by
      by_cases huv : u = v
      · exact huv ▸ fun hadj => h.not_adj_first hvX hadj.symm
      · obtain ⟨t, ht, h1, -, rfl⟩ := hQ.exists_getElem u hu huv
        rw [h.isPathFrom.adj_first_iff ht]
        omega
  have hQpos := hQodd.pos
  have ha0 := haodd.pos
  -- So `p₁-⋯-pₐ-Q` is odd, and it has length three.
  obtain ⟨hpath, hlen, hint⟩ := h.isPathFrom_take_append_of_isPathToComplete ha hai hQ
  have hodd : Odd (pathLength (P.take (a + 1) ++ Q)) := by
    rw [hlen, add_right_comm]
    exact (haodd.add_odd hQodd).add_one
  have hqY := (hQ.vertexComplete_iff q hQ.isPathFrom.ends_mem.2).mpr rfl
  obtain ⟨c, d, hcd, -⟩ := exists_odd_antipath_of_odd_path h.inF7.toInF5 hpath hodd (by omega)
    h.right_anticonnected (fun u hu => (hint u hu).1) h.vertexComplete_first hqY
  have h3 : pathLength (P.take (a + 1) ++ Q) = 3 := by rw [hcd]; rfl
  obtain rfl : a = 1 := by
    obtain ⟨c, hc⟩ := haodd
    omega
  refine ⟨rfl, fun t ht htY => ?_⟩
  -- Every `Y`-complete vertex is adjacent to an internal vertex, which is `v` or at position `1`.
  obtain ⟨w, hw, htw⟩ := exists_interior_adj_of_odd_path h.inF7.isBerge hpath hodd (by omega)
    h.right_anticonnected (fun u hu => (hint u hu).1) h.vertexComplete_first hqY htY
  rcases (hint w hw).2 with ⟨r, hr, hr0, hr1, rfl⟩ | ⟨hw, hneq⟩
  · have := (h.isPathList.adj_iff ht hr).mp htw
    omega
  · rw [(hQ.isPathFrom.eq_or_eq_of_pathLength_one (by omega) w hw).resolve_right hneq] at htw
    exact Or.inr (Or.inr htw.symm)

/-- Suppose `v` is `X`-complete, and it is adjacent to every `Y`-complete vertex of `P` except
possibly those at positions `0` and `2`. Then `i = 2`, and `v` is not adjacent to the vertex at this
position. -/
private theorem range_start_eq_two (h : IsUncoveredVertex G X Y P p₁ pₙ v i j)
    (hvX : VertexComplete G v X)
    (hadj : ∀ (t : ℕ) (ht : t < P.length), VertexComplete G P[t] Y → t = 0 ∨ t = 2 ∨
      G.Adj v P[t]) : i = 2 ∧ i ∉ positions P (G.Adj v) := by
  have hv1 := h.not_adj_first hvX
  have hP := h.isPathFrom
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  have hi2 := h.two_le
  have hno : i ∉ positions P (G.Adj v) := fun ⟨hi, hvi⟩ => by
    -- Otherwise position `i` has the only vertex up to there that is complete to `Y ∪ {v}`.
    have hvj := ((hadj j _ h.vertexComplete_right).resolve_left (by omega)).resolve_left (by omega)
    have hodd := odd_pathLength_of_complete_pair h.inF7.isBerge h.left_anticonnected
      (h.right_anticonnected.union_singleton h.not_vertexComplete)
      (h.isCompleteBetween_union_singleton hvX)
      (hP.take_succ hi) (fun he => by
        have := (h.isPathFrom.getElem_eq_first_iff hi).mp he.symm
        omega) (fun u hu => by
        obtain ⟨t, ht, hti, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hu
        rw [h.vertexComplete_left_getElem_iff, h.isPathFrom.getElem_eq_first_iff]
        omega) (fun u hu => by
        obtain ⟨t, ht, hti, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hu
        rw [vertexComplete_union_singleton, hP.nodup.getElem_inj_iff]
        refine ⟨fun ⟨hY, hv⟩ => ?_, fun he => ?_⟩
        · have ht0 : t ≠ 0 := fun he => by
            subst he
            exact hv1 (h.isPathFrom.getElem_zero ▸ hv.symm)
          have := h.eq_zero_or_mem t ⟨ht, hY⟩
          omega
        · subst he
          exact ⟨h.vertexComplete_left, hvi.symm⟩) h.vertexComplete_left_last (fun u hu _ => by
        obtain ⟨t, ht, hti, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hu
        rw [h.isPathFrom.adj_last_iff ht]
        omega) (vertexComplete_union_singleton.mpr ⟨h.vertexComplete_right, hvj.symm⟩)
      fun u hu _ => by
        obtain ⟨t, ht, hti, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hu
        exact hP.isPathList.not_adj_of_gap _ ht (by omega) (by omega)
    rw [pathLength, List.length_take_of_le hi] at hodd
    exact Nat.not_even_iff_odd.mpr hodd h.even_left
  refine ⟨?_, hno⟩
  by_contra hne
  exact ((hadj i _ h.vertexComplete_left).resolve_left (by omega)).elim hne fun hvi => hno ⟨_, hvi⟩

/-- Suppose `v` is adjacent to the vertex at position `1` of `P`, but not to the one at position
`2`. Then the next neighbour of `v` on `P` is at an odd position, since `v` closes a hole with the
vertices from position `1` to this position. -/
private theorem exists_next_adj (h : IsUncoveredVertex G X Y P p₁ pₙ v 2 j)
    (h1 : 1 ∈ positions P (G.Adj v)) (h2 : 2 ∉ positions P (G.Adj v)) :
    ∃ b, IsLeast (positions P (G.Adj v) ∩ Set.Ioi 1) b ∧ Odd b := by
  have hP := h.isPathList
  obtain ⟨t, ht, h2t, -⟩ := h.exists_adj_between
  obtain ⟨b, hb⟩ : ∃ b, IsLeast (positions P (G.Adj v) ∩ Set.Ioi 1) b :=
    ⟨_, isLeast_csInf ⟨t, ht, one_lt_two.trans h2t⟩⟩
  obtain ⟨⟨hbv, hb1⟩, hmin⟩ := hb
  have hb2 : b ≠ 2 := fun he => h2 (he ▸ hbv)
  have hb1 : 1 < b := hb1
  obtain ⟨hbl, hvb⟩ := hbv
  refine ⟨b, ⟨⟨⟨hbl, hvb⟩, hb1⟩, hmin⟩, ?_⟩
  have := even_pathLength_of_common_neighbour h.inF7.isBerge (hP.isPathFrom_slice hb1.le hbl)
    (hP.not_adj_of_gap _ hbl (by omega) (by omega)) h1.snd hvb fun u hu => by
      obtain ⟨s, hs, h1, h2, rfl⟩ := (mem_interior_slice_iff P hb1.le hbl).mp hu
      exact fun hvs => h2.not_ge (hmin ⟨⟨hs, hvs⟩, h1⟩)
  rw [pathLength, length_slice P hb1.le hbl, Nat.add_sub_cancel, Nat.even_iff] at this
  rw [Nat.odd_iff]
  omega

/-- Suppose `v` is `X`-complete, and it is adjacent to every `Y`-complete vertex of `P` except
possibly those at positions `0` and `2`. If the first neighbour of `v` after position `1` is at an
odd position `b`, then it is `Y`-complete. Otherwise the path from `v` through position `b` back to
position `2` is odd, since `p₁` has no neighbour on it. -/
private theorem vertexComplete_of_next_adj (h : IsUncoveredVertex G X Y P p₁ pₙ v 2 j)
    (hvX : VertexComplete G v X)
    (hadj : ∀ (t : ℕ) (ht : t < P.length), VertexComplete G P[t] Y → t = 0 ∨ t = 2 ∨
      G.Adj v P[t])
    (hb : IsLeast (positions P (G.Adj v) ∩ Set.Ioi 1) b) (hbodd : Odd b) :
    b ∈ positions P (VertexComplete G · Y) := by
  have hv1 := h.not_adj_first hvX
  have h2 := (h.range_start_eq_two hvX hadj).2
  obtain ⟨⟨⟨hbl, hvb⟩, hb1⟩, hmin⟩ := hb
  have hb2 : 2 ≤ b := hb1
  refine ⟨hbl, by_contra fun hbY => ?_⟩
  have hP := h.isPathFrom
  have hn := h.succ_lt_length
  obtain ⟨r, ⟨hr, hvr⟩, h2r, hrj⟩ := h.exists_adj_between
  have hbr := hmin ⟨⟨hr, hvr⟩, one_lt_two.trans h2r⟩
  have hvt : ∀ (t : ℕ) (ht : t < P.length), P[t] ≠ v := fun t ht =>
    ne_of_mem_of_not_mem (List.getElem_mem ht) h.vertex_notMem_path
  have hmem : ∀ u ∈ v :: ((P.drop 2).take (b - 2 + 1)).reverse, u = v ∨
      ∃ (t : ℕ) (ht : t < P.length), 2 ≤ t ∧ t ≤ b ∧ P[t] = u := fun u hu =>
    (List.mem_cons.mp hu).imp_right fun hu =>
      (mem_slice_iff P hb2 hbl).mp (List.mem_reverse.mp hu)
  have hpath := IsPathFrom.cons (hP.isPathList.isPathFrom_slice hb2 hbl).reverse hvb
    (fun hv => h.vertex_notMem_path (List.mem_of_mem_drop
    (List.mem_of_mem_take (List.mem_reverse.mp hv))))
    fun u hu hne hvu => by
      obtain ⟨t, ht, h2t, htb, rfl⟩ := (mem_slice_iff P hb2 hbl).mp (List.mem_reverse.mp hu)
      exact hne (getElem_congr_idx (le_antisymm htb (hmin ⟨⟨ht, hvu⟩, h2t⟩)))
  have hodd := h.odd_pathLength h.inF7.isBerge hpath (hvt 2 _).symm (fun u hu => by
      rcases hmem u hu with rfl | ⟨t, ht, h2t, htb, rfl⟩
      · exact iff_of_true hvX rfl
      · exact iff_of_false ((h.vertexComplete_left_getElem_iff ht).not.mpr (by omega))
          (hvt t ht)) (fun u hu => by
      rcases hmem u hu with rfl | ⟨t, ht, h2t, htb, rfl⟩
      · exact iff_of_false h.not_vertexComplete (hvt 2 _).symm
      · rw [hP.nodup.getElem_inj_iff]
        refine ⟨fun hY => ?_, fun he => by subst he; exact h.vertexComplete_left⟩
        refine ((hadj t ht hY).resolve_left (by omega)).resolve_right fun hvt => hbY ?_
        have := hmin ⟨⟨ht, hvt⟩, h2t⟩
        obtain rfl : t = b := by omega
        exact hY) fun u hu => by
      rcases hmem u hu with rfl | ⟨t, ht, h2t, htb, rfl⟩
      · exact fun hadj => hv1 hadj.symm
      · rw [h.isPathFrom.adj_first_iff ht]
        omega
  rw [pathLength, List.length_cons, List.length_reverse, length_slice P hb2 hbl, Nat.odd_iff]
    at hodd
  rw [Nat.odd_iff] at hbodd
  omega

/-- Suppose `v` is `X`-complete, and it is adjacent to the vertex at position `1` and to every
`Y`-complete vertex after position `2`. Then the vertex at position `3` is `Y`-complete and adjacent
to `v`. -/
private theorem adj_and_vertexComplete_three (h : IsUncoveredVertex G X Y P p₁ pₙ v 2 j)
    (hvX : VertexComplete G v X) (h1 : 1 ∈ positions P (G.Adj v))
    (hadj : ∀ (t : ℕ) (ht : t < P.length), VertexComplete G P[t] Y → t = 0 ∨ t = 2 ∨
      G.Adj v P[t]) :
    3 ∈ positions P (G.Adj v) ∧ 3 ∈ positions P (VertexComplete G · Y) := by
  have h2 := (h.range_start_eq_two hvX hadj).2
  obtain ⟨b, hb, hbodd⟩ := h.exists_next_adj h1 h2
  have hbY := h.vertexComplete_of_next_adj hvX hadj hb hbodd
  suffices b = 3 from this ▸ ⟨hb.1.1, hbY⟩
  -- Otherwise the path from position `2` to position `b` has `Y`-complete ends, so it is even.
  by_contra hb3
  obtain ⟨hbl, hbY⟩ := hbY
  have hb2 : 2 ≤ b := hb.1.2
  have hlen : pathLength ((P.drop 2).take (b - 2 + 1)) = b - 2 := by
    rw [pathLength, length_slice P hb2 hbl, Nat.add_sub_cancel]
  rw [Nat.odd_iff] at hbodd
  have := even_pathLength_of_no_interior_adj h.inF7.isBerge
    (h.isPathList.isPathFrom_slice hb2 hbl) (by omega) h.right_anticonnected (fun u hu => by
      obtain ⟨t, ht, h2t, htb, rfl⟩ := (mem_interior_slice_iff P hb2 hbl).mp hu
      exact fun hY => htb.not_ge (hb.2 ⟨⟨ht, ((hadj t ht hY).resolve_left (by omega)).resolve_left
        h2t.ne'⟩, one_lt_two.trans h2t⟩)) h.vertexComplete_left hbY h.vertexComplete_first
    fun u hu => by
      obtain ⟨t, ht, h2t, htb, rfl⟩ := (mem_interior_slice_iff P hb2 hbl).mp hu
      rw [h.isPathFrom.adj_first_iff ht]
      omega
  rw [hlen, Nat.even_iff] at this
  omega

/-- A vertex without a covering subpath is not `X`-complete. -/
theorem not_vertexComplete_left (h : IsUncoveredVertex G X Y P p₁ pₙ v i j) :
    ¬ VertexComplete G v X := by
  intro hvX
  have hP := h.isPathList
  have hn := h.succ_lt_length
  have hij := h.add_three_le
  obtain ⟨t, ⟨ht, hvt⟩, -⟩ := h.exists_adj_between
  obtain ⟨a, ha⟩ := exists_isLeast_positions (p := (G.Adj v ·)) ⟨_, List.getElem_mem ht, hvt⟩
  obtain ⟨rfl, hadj⟩ := h.first_adj_eq_one hvX ha
  obtain ⟨rfl, hadj2⟩ := h.range_start_eq_two hvX hadj
  obtain ⟨⟨h3, hv3⟩, _, h3Y⟩ := h.adj_and_vertexComplete_three hvX ha.1 hadj
  have hP0 := h.isPathFrom.getElem_zero
  have hnX : ∀ (t : ℕ) (ht : t < P.length), 0 < t → t + 1 < P.length → ¬ VertexComplete G P[t] X :=
    fun t ht h1 h2 => (h.vertexComplete_left_getElem_iff ht).not.mpr (by omega)
  have hpath : IsPathList G [P[0], P[1], P[2], P[3]] :=
    isPathList_four_iff.mpr ⟨hP.adj_succ _, hP.adj_succ _, hP.adj_succ _,
    hP.not_adj_of_gap _ _ (by omega) (by omega), hP.not_adj_of_gap _ _ (by omega)
    (by omega), hP.not_adj_of_gap _ _ (by omega) (by omega)⟩
  -- The first four vertices of `P` and `v` form a track that is impossible in `F₇`.
  exact (vertexComplete_second_or_last_of_five_track h.inF7 h.left_anticonnected
    h.right_anticonnected hpath hv3.symm (fun hadj => h.not_adj_first hvX (hP0 ▸ hadj.symm))
    (fun hadj => hadj2 ⟨_, hadj.symm⟩) (hP0 ▸ h.vertexComplete_left_first) hvX
    (hnX 1 _ (by omega) (by omega)) (hnX 2 _ (by omega) (by omega)) (hP0 ▸ h.vertexComplete_first)
    h.vertexComplete_left h3Y).elim h.not_vertexComplete_second h.not_vertexComplete

end IsUncoveredVertex

end PaperLib.PerfectGraph
