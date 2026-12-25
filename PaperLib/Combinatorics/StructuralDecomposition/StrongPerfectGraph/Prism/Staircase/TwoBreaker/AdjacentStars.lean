/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.MaximalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.ComplementEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StarAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.CompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap

/-!
# No edge between two stars that miss `Q`

In the setting for a 2-breaker, let `u` be a left-star and `v` a right-star, adjacent and both not
complete to `Q`. This file derives a contradiction. An antipath from `u` to `v` through `Q` is odd,
because the interior is complete to `A ∪ B`. So the middle class `C` is empty, and every
`Q`-complete vertex sees `u` or `v`.

First, `u` has a neighbour in the interior of the banister. Otherwise every `Q`-complete vertex of
the banister sees `v`. Let `a₁b₁` be a rung. The hole formed by the banister and this rung has an
odd number of edges that are complete to `Q ∪ {v}`, namely the `Q`-complete edges of the banister.
It has at least three vertices complete to `Q ∪ {v}`, because `b₁` is one, and this contradicts the
parity of complete edges in a hole. By symmetry `v` has a neighbour in the interior of the banister
too.

So every internal vertex of the antipath `b₁-u-⋯-v-a₁` has a neighbour in the interior of the
banister, and its ends do not. The Roussel–Rubio lemma in the complement gives a leap. Its two
vertices turn the antipath from `u` to `v` into the banister of a larger staircase in the
complement, against strong maximality.

## Main results

* `TwoBreakerSetup.vertexComplete_or_of_adj_stars`: one of two adjacent stars is `Q`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {Q : Set V}
  {u v : V}

/-- If a left-star `u` and a right-star `v` are adjacent and both not complete to `Q`, then some odd
antipath from `u` to `v` has its interior in `Q`, and the middle class is empty. -/
private theorem exists_star_antipath [Finite V] (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    (huv : G.Adj u v) (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (huQ : ¬ VertexComplete G u Q) (hvQ : ¬ VertexComplete G v Q) :
    ∃ q : List V, IsAntipathFrom G q u v ∧ (∀ z ∈ interior q, z ∈ Q) ∧ Odd (pathLength q) ∧
      3 ≤ pathLength q ∧ C = ∅ := by
  obtain ⟨q, hq, hqQ⟩ := h.anticonnectedSet.exists_antipath_interior_in huQ hvQ
  have hint : ∀ z ∈ interior q, VertexComplete G z (A ∪ B) := fun z hz x hx =>
    (h.vertexComplete_of_mem_end_classes x hx z (hqQ z hz)).symm
  have hodd := odd_pathLength_of_star_antipath h.isBerge h.stepConnected hu hv hq hint
  have h3 : 3 ≤ pathLength q := by
    have := hq.three_le_length_of_adj huv
    have := pathLength.eq_1 q
    obtain ⟨m, hm⟩ := hodd
    omega
  exact ⟨q, hq, hqQ, hodd, h3, middle_empty_of_star_antipath h.isBerge h.not_isEvenPrism
    h.stepConnected h.isBanister hu hv hq (by omega) hint⟩

/-- If a left-star `u` and a right-star `v` are adjacent and both not complete to `Q`, then `u` has
a neighbour in the interior of the banister. -/
private theorem exists_interior_adj [Finite V] (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    (huv : G.Adj u v) (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (huQ : ¬ VertexComplete G u Q) (hvQ : ¬ VertexComplete G v Q) :
    ∃ z ∈ interior R₀, G.Adj u z := by
  by_contra! hno
  obtain ⟨q, hq, hqQ, hodd, -, rfl⟩ := exists_star_antipath h huv hu hv huQ hvQ
  have hban := h.isBanister
  -- Every `Q`-complete vertex of the banister is complete to `Q ∪ {v}`.
  have hcomp : ∀ w ∈ R₀, VertexComplete G w Q → VertexComplete G w (Q ∪ {v}) := by
    refine fun w hw hwQ => vertexComplete_union_singleton.mpr ⟨hwQ, by_contra fun hwv => ?_⟩
    rcases hban.isPathFrom.eq_or_eq_or_mem_interior hw with rfl | rfl | hint
    · exact h.not_vertexComplete_a₀ hwQ
    · exact h.not_vertexComplete_b₀ hwQ
    · exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_witness h.isBerge huv hwQ
        (fun h => hno w hint h.symm) hwv hq
        hqQ)
  obtain ⟨a, ha⟩ := h.stepConnected.left_nonempty
  obtain ⟨a₁, R, b₁, hR, -⟩ := h.stepConnected.exists_rung a (Or.inl (Or.inl ha))
  have hH := hban.isHoleList_append_rung hR
  have hb₁ : VertexComplete G b₁ (Q ∪ {v}) := vertexComplete_union_singleton.mpr
    ⟨h.vertexComplete_of_mem_end_classes b₁ (Or.inr hR.right_mem),
      (hv.complete b₁ hR.right_mem).symm⟩
  have hb₁R : b₁ ∉ R₀ := fun h => hban.notMem b₁ h (Or.inl (Or.inr hR.right_mem))
  -- On the rung only `b₁` is complete to `Q ∪ {v}`, and it is in no complete edge of the hole.
  have hrung : ∀ x ∈ R, VertexComplete G x (Q ∪ {v}) → x = b₁ := by
    intro x hx hxQ
    rcases hR.mem_strip x hx with (hxA | hxB) | hxC
    · exact absurd (hxQ v (Or.inr rfl)).symm (hv.anticomplete x (Or.inl hxA))
    · exact hR.eq_right x hx hxB
    · exact hxC.elim
  have key : ∀ x ∈ R₀ ++ R.reverse, ∀ y ∈ R₀ ++ R.reverse, G.Adj x y →
      VertexComplete G x (Q ∪ {v}) → VertexComplete G y (Q ∪ {v}) → x ∈ R₀ := by
    intro x hx y hy hxy hxQ hyQ
    simp only [List.mem_append, List.mem_reverse] at hx hy
    refine hx.resolve_right fun hx => ?_
    obtain rfl := hrung x hx hxQ
    rcases hy with hy | hy
    · exact h.not_vertexComplete_b₀ ((hban.adj_right_iff hR.right_mem hy).mp hxy ▸
        fun z hz => hyQ z (Or.inl hz))
    · exact hxy.ne (hrung y hy hyQ).symm
  have hE : listCompleteEdges G (Q ∪ {v}) (R₀ ++ R.reverse) = listCompleteEdges G Q R₀ := by
    ext e
    constructor
    · rintro ⟨x, hx, y, hy, rfl, hxy, hxQ, hyQ⟩
      exact ⟨x, key x hx y hy hxy hxQ hyQ, y, key y hy x hx hxy.symm hyQ hxQ, rfl, hxy,
        fun z hz => hxQ z (Or.inl hz), fun z hz => hyQ z (Or.inl hz)⟩
    · rintro ⟨x, hx, y, hy, rfl, hxy, hxQ, hyQ⟩
      exact ⟨x, List.mem_append_left _ hx, y, List.mem_append_left _ hy, rfl, hxy, hcomp x hx hxQ,
        hcomp y hy hyQ⟩
  have hoddE := h.odd_ncard_listCompleteEdges
  obtain ⟨_, x, hx, y, hy, -, hxy, hxQ, hyQ⟩ := Set.nonempty_of_ncard_ne_zero hoddE.pos.ne'
  refine Nat.not_even_iff_odd.mpr hoddE (hE ▸ even_completeEdges_of_three h.isBerge
    (h.anticonnectedSet.union_singleton hvQ) hH
    ⟨List.mem_append_left _ hx, hcomp x hx hxQ⟩ ⟨List.mem_append_left _ hy, hcomp y hy hyQ⟩
    ⟨by simp [hR.last_mem], hb₁⟩ hxy.ne (fun h => hb₁R (h ▸ hx)) fun h => hb₁R (h ▸ hy))

/-- In the setting for a 2-breaker, if a left-star `u` and a right-star `v` are adjacent, then `u`
or `v` is complete to `Q`. -/
theorem TwoBreakerSetup.vertexComplete_or_of_adj_stars [Finite V]
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) (huv : G.Adj u v) (hu : IsLeftStar G A C B u)
    (hv : IsRightStar G A C B v) : VertexComplete G u Q ∨ VertexComplete G v Q := by
  by_contra! ⟨huQ, hvQ⟩
  obtain ⟨q, hq, hqQ, hodd, h3, rfl⟩ := exists_star_antipath h huv hu hv huQ hvQ
  have hban := h.isBanister
  have hS := h.stepConnected
  have hAB := h.vertexComplete_of_mem_end_classes
  -- Every vertex of the antipath has a neighbour in the interior of the banister.
  have hqF : ∀ x ∈ q, ∃ z ∈ interior R₀, G.Adj x z := by
    intro x hx
    rcases hq.eq_or_eq_or_mem_interior hx with rfl | rfl | hx
    · exact exists_interior_adj h huv hu hv huQ hvQ
    · obtain ⟨z, hz, hxz⟩ := exists_interior_adj h.swap huv.symm (isRightStar_swap.mp hv)
        (isLeftStar_swap.mp hu) hvQ huQ
      exact ⟨z, mem_interior_reverse.mp hz, hxz⟩
    · obtain ⟨r, hr, hrQ⟩ := h.exists_banister_complete
      exact ⟨r, hban.isPathFrom.mem_interior_iff.mpr ⟨hr,
        fun he => h.not_vertexComplete_a₀ (he ▸ hrQ), fun he => h.not_vertexComplete_b₀ (he ▸ hrQ)⟩,
        (hrQ x (hqQ x hx)).symm⟩
  have hanti : ∀ x ∈ interior R₀, VertexAnticomplete G x (A ∪ B) := fun x hx z hz =>
    hban.interior_anticomplete hx (Or.inl hz)
  have hout : ∀ x ∈ interior R₀, x ∉ A ∪ B := fun x hx hxS =>
    hban.notMem x (interior_subset hx) (Or.inl hxS)
  -- Add the ends of an edge `a₁b₁` from `A` to `B` to the antipath.
  obtain ⟨a₁, ha₁⟩ := hS.left_nonempty
  obtain ⟨b₁, hb₁, hab⟩ := hS.exists_adj_right_of_empty_middle ha₁
  have hint : ∀ z ∈ interior q, VertexComplete G z (A ∪ B) := fun z hz w hw =>
    (hAB w hw z (hqQ z hz)).symm
  have hq₂ := (hu.isBanister_compl hv hq hint).isPathFrom_cons_concat hb₁ ha₁
    fun h => h.2 hab.symm
  have hends : ∀ x ∈ A ∪ B, VertexComplete Gᶜ x {z | z ∈ interior R₀} := fun x hx z hz =>
    ⟨fun he => hout z hz (he ▸ hx), fun h => hanti z hz x hx h.symm⟩
  obtain ⟨x, hx, y, hy, hleap⟩ := exists_leap_of_long_odd_path h.isBerge.compl hq₂
    (odd_pathLength_cons_append_singleton b₁ a₁ hodd)
    (by
      have := hq.isPathList.length_eq_pathLength_add_one
      rw [pathLength_cons_append_singleton]
      omega)
    hban.isPathFrom.isPathList.connectedSet_interior.anticonnectedSet_compl
    (fun w hw hwF => by
      rw [interior_cons_append_singleton] at hw
      obtain ⟨z, hz, hwz⟩ := hqF w hw
      exact (hwF z hz).2 hwz)
    (hends b₁ (Or.inr hb₁)) (hends a₁ (Or.inl ha₁))
  -- The two vertices of the leap enlarge the strip in the complement.
  obtain ⟨hxq, hyq⟩ := hleap.adj_iff_of_cons_concat hq
  exact h.toStronglyMaximalStaircase.false_of_banister_pair hu hv hq h3 hint hban hx hy
    (adj_of_not_compl_adj hleap.ne hleap.not_adj) hxq hyq

end PaperLib.PerfectGraph
