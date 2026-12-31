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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CompleteStepVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleCompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap

/-!
# Vertices complete to `Q`

In the setting for a 2-breaker, every vertex of `A ∪ B` is complete to `Q`, and every major vertex
lies in `Q` or is complete to `Q`.

For the first claim, suppose that a step has a left end `a₁` that is complete to `Q` and a left end
`a₂` that is not. Then no vertex of the second rung `R₂` is complete to `Q`. So `R₀` and `R₂` form a
hole with an odd number of `Q`-complete edges. Such a hole has only two `Q`-complete vertices, and
they are adjacent. The Roussel–Rubio lemma for holes gives a vertex of `Q` with no neighbour on
`R₂`. This vertex sees `R₀` and `a₁`, against statement 10.4.

For the second claim, suppose that a major vertex `v` can be added to `Q`. No vertex of the banister
is complete to `Q ∪ {v}`, because `Q` is maximal. The Roussel–Rubio lemma for odd paths gives two
vertices of `Q ∪ {v}` that see only `a₀` and only `b₀` on the banister. One of them is in `Q`, but
every vertex of `Q` sees an interior vertex of the banister.

## Main results

* `TwoBreakerSetup.vertexComplete_of_mem_end_classes`: `A ∪ B` is complete to `Q`
* `TwoBreakerSetup.mem_or_vertexComplete_of_major`: a major vertex is in `Q` or complete to it

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {Q : Set V}

/-- If no vertex of a rung is complete to `Q`, then some vertex of `Q` has no neighbour on the rung.
It is a hat or an end of a leap for the hole formed by the banister and the rung. -/
private theorem exists_anticomplete_rung [Finite V] (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {a b : V} {R : List V} (hR : IsRungOfStrip G A C B a R b)
    (hnc : ∀ w ∈ R, ¬ VertexComplete G w Q) : ∃ q ∈ Q, ∀ x ∈ R, ¬ G.Adj q x := by
  have hban := h.isBanister
  have hH := hban.isHoleList_append_rung hR
  have hmem : ∀ x, x ∈ R₀ ++ R.reverse ↔ x ∈ R₀ ∨ x ∈ R := fun x => by simp
  have hR₀ : ∀ x ∈ R₀ ++ R.reverse, VertexComplete G x Q → x ∈ R₀ := fun x hx hxQ =>
    ((hmem x).mp hx).resolve_right fun hx => hnc x hx hxQ
  have hE : listCompleteEdges G Q (R₀ ++ R.reverse) = listCompleteEdges G Q R₀ :=
    listCompleteEdges_congr fun x hxQ =>
      ⟨fun hx => hR₀ x hx hxQ, fun hx => (hmem x).mpr (Or.inl hx)⟩
  obtain ⟨-, c, d, hcd, -, hadj⟩ := exactly_one_yEdge_of_odd h.isBerge h.anticonnectedSet hH
    (hE ▸ h.odd_ncard_listCompleteEdges)
  obtain ⟨hcH, hcQ⟩ := hcd.symm.subset (Or.inl rfl)
  obtain ⟨hdH, hdQ⟩ := hcd.symm.subset (Or.inr rfl)
  have hends : ∀ x, VertexComplete G x Q → x ≠ a₀ ∧ x ≠ b₀ := fun x hx =>
    ⟨fun he => h.not_vertexComplete_a₀ (he ▸ hx), fun he => h.not_vertexComplete_b₀ (he ▸ hx)⟩
  -- The end of a leap at `uv` sees `u`, `v` and a neighbour of `v`, and `v` has none on the rung.
  have hleap : ∀ {u v x y : V}, u ∈ R₀ → v ∈ R₀ → VertexComplete G v Q →
      IsLeapForHole G (R₀ ++ R.reverse) u v x y → ∀ z ∈ R, ¬ G.Adj x z := by
    intro u v x y hu hv hvQ hl z hz hxz
    obtain ⟨s, -, -, -, -, ⟨hvs, -⟩, -, hx, -⟩ := hl.exists_neighbours
    have hzS := hR.mem_strip z hz
    rcases (hx z ((hmem z).mpr (Or.inr hz))).mp hxz with rfl | rfl | rfl
    · exact hban.notMem _ hu hzS
    · exact hban.notMem _ hv hzS
    · exact ((hban.adj_rung_iff hR v hv z hz).mp hvs).elim (fun h => (hends v hvQ).1 h.1)
        fun h => (hends v hvQ).2 h.1
  rcases hat_or_leap_of_complete_edge G h.isBerge Q h.anticonnectedSet _ hH
      (fun w hw hwQ => h.notMem w hwQ (((hmem w).mp hw).imp id (hR.mem_strip w)))
      (by
        have := h.three_le_length
        have := hban.isPathFrom.isPathList.length_eq_pathLength_add_one
        have := List.length_pos_of_mem hR.first_mem
        simp only [List.length_append, List.length_reverse]
        omega)
      c d hcH hdH hadj hcQ hdQ (fun w hw hwQ => hcd.subset ⟨hw, hwQ⟩) with
    ⟨q, hq, -, -, -, -, -, -, hqH⟩ | ⟨q, hq, _, -, hl | hl⟩
  · exact ⟨q, hq, fun x hx => hqH x ((hmem x).mpr (Or.inr hx)) (fun he => hnc x hx (he ▸ hcQ))
      fun he => hnc x hx (he ▸ hdQ)⟩
  · exact ⟨q, hq, hleap (hR₀ c hcH hcQ) (hR₀ d hdH hdQ) hdQ hl⟩
  · exact ⟨q, hq, hleap (hR₀ d hdH hdQ) (hR₀ c hcH hcQ) hcQ hl⟩

/-- Every vertex of `A` is complete to `Q`. -/
private theorem vertexComplete_of_mem_left [Finite V] (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∀ v ∈ A, VertexComplete G v Q := by
  by_contra! hcon
  have hban := h.isBanister
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, ha₁Q, ha₂Q⟩ :=
    h.stepConnected.exists_step_left (p := fun a => VertexComplete G a Q)
      h.exists_left_complete hcon
  have ha₁ := hstep.rung₁.left_mem
  have ha₂ := hstep.rung₂.left_mem
  obtain ⟨r, hr, hrQ⟩ := h.exists_banister_complete
  have hra : r ≠ a₀ := fun he => h.not_vertexComplete_a₀ (he ▸ hrQ)
  -- If `R₂` had a `Q`-complete vertex, then both ends of a `Q`-complete edge would see `a₀`.
  have hR₂ : ∀ w ∈ R₂, ¬ VertexComplete G w Q := by
    intro w hw hwQ
    obtain ⟨_, x, hx, y, hy, -, hxy, hxQ, hyQ⟩ :=
      Set.nonempty_of_ncard_ne_zero h.odd_ncard_listCompleteEdges.pos.ne'
    have hsee : ∀ z ∈ R₀, VertexComplete G z Q → G.Adj z a₀ := fun z hz hzQ =>
      (hban.adj_or_adj_of_vertexComplete h.isBerge hstep h.anticonnectedSet
        h.not_vertexComplete_a₀ ha₁Q ha₂Q
        ⟨r, hr, fun he => h.not_vertexComplete_b₀ (he ▸ hrQ), hrQ⟩ ⟨w, hw, hwQ⟩ hzQ).resolve_right
        fun hadj => h.not_vertexComplete_a₀ ((hban.adj_left_iff ha₂ hz).mp hadj.symm ▸ hzQ)
    exact hban.isPathFrom.isPathList.no_triangle hban.first_mem hx hy
      (hsee x hx hxQ).symm hxy (hsee y hy hyQ)
  obtain ⟨q, hq, hqR₂⟩ := exists_anticomplete_rung h hstep.rung₂ hR₂
  -- The vertex `q` sees `r` and `a₁`, so it sees `R₂` by statement 10.4.
  obtain ⟨y, hy, hqy⟩ := hstep.swap.exists_adj_second_rung h.toEvenPrismFree
    hban.swap (staircaseVertices_swap_ends A C B R₀ ▸ h.notMem q hq)
    ⟨r, List.mem_reverse.mpr hr, hra, (hrQ q hq).symm⟩ ⟨a₁, List.mem_reverse.mpr
      hstep.rung₁.first_mem, hstep.rung₁.ends_ne hban.disjoint, (ha₁Q q hq).symm⟩
  exact hqR₂ y (List.mem_reverse.mp hy) hqy

/-- In the setting for a 2-breaker, every vertex of `A ∪ B` is complete to `Q`. -/
theorem TwoBreakerSetup.vertexComplete_of_mem_end_classes [Finite V]
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : ∀ v ∈ A ∪ B, VertexComplete G v Q := fun v hv =>
  hv.elim (vertexComplete_of_mem_left h v) (vertexComplete_of_mem_left h.swap v)

/-- A major vertex has nonadjacent neighbours in `A` and in `B`, because it is complete to one of
these sets. -/
private theorem exists_nonadj_ends_of_major (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {v : V} (hv : MajorForStaircase G A C B R₀ v) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj v a ∧ G.Adj v b ∧ ¬ G.Adj a b := by
  obtain ⟨x, hx, hvx⟩ := hv.exists_adj_left
  obtain ⟨y, hy, hvy⟩ := hv.exists_adj_right
  have hor : VertexComplete G v A ∨ VertexComplete G v B := by
    rcases hv.diagonal_or_central h.toOneBreakerFree h.toMaximalStaircase with hd | hd | hd
    exacts [Or.inl fun x hx => hd.complete x (Or.inl hx),
      Or.inr fun x hx => hd.complete x (Or.inl hx),
      Or.inl fun x hx => hd.complete x (Or.inl hx)]
  rcases hor with hvA | hvB
  · obtain ⟨a, ha, hya⟩ := h.stepConnected.swap.exists_not_adj_right hy
    exact ⟨a, ha, y, hy, hvA a ha, hvy, fun h => hya h.symm⟩
  · obtain ⟨b, hb, hxb⟩ := h.stepConnected.exists_not_adj_right hx
    exact ⟨x, hx, b, hb, hvx, hvB b hb, hxb⟩

/-- In the setting for a 2-breaker, every major vertex lies in `Q` or is complete to `Q`. -/
theorem TwoBreakerSetup.mem_or_vertexComplete_of_major [Finite V]
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {v : V} (hv : MajorForStaircase G A C B R₀ v) :
    v ∈ Q ∨ VertexComplete G v Q := by
  by_contra! ⟨hvQ, hvnc⟩
  have hanti : AnticonnectedSet G (Q ∪ {v}) :=
    h.anticonnectedSet.union_singleton hvnc
  obtain ⟨a, ha, b, hb, hva, hvb, hab⟩ := exists_nonadj_ends_of_major h hv
  have haQ : VertexComplete G a (Q ∪ {v}) := vertexComplete_union_singleton.mpr
    ⟨h.vertexComplete_of_mem_end_classes a (Or.inl ha), hva.symm⟩
  have hbQ : VertexComplete G b (Q ∪ {v}) := vertexComplete_union_singleton.mpr
    ⟨h.vertexComplete_of_mem_end_classes b (Or.inr hb), hvb.symm⟩
  have hR₀ : ∀ w ∈ R₀, ¬ VertexComplete G w (Q ∪ {v}) := by
    refine fun w hw hwQ => hvQ (h.maximal (Q ∪ {v}) Set.subset_union_left
      ⟨h.toStronglyMaximalStaircase, ?_, hanti, ⟨a, ha, haQ⟩, ⟨b, hb, hbQ⟩,
        fun hc => h.not_vertexComplete_a₀ fun x hx => hc x (Or.inl hx),
        fun hc => h.not_vertexComplete_b₀ fun x hx => hc x (Or.inl hx), w, hw, hwQ⟩ ▸ Or.inr rfl)
    rintro x (hx | rfl)
    exacts [h.notMem x hx, hv.notMem]
  obtain ⟨x, hx, y, hy, hleap⟩ := exists_leap_of_long_odd_path h.isBerge
    (h.isBanister.isPathFrom_cons_concat ha hb hab)
    (odd_pathLength_cons_append_singleton a b h.odd_banister)
    (by
      have := h.three_le_length
      rw [pathLength_cons_append_singleton_of_ne_nil a b h.isBanister.isPathFrom.ne_nil]
      omega)
    hanti (by rwa [interior_cons_append_singleton]) haQ hbQ
  obtain ⟨hxR, hyR⟩ := hleap.adj_iff_of_cons_concat h.isBanister.isPathFrom
  -- A `Q`-complete vertex of the banister is not an end, so neither `x` nor `y` sees it.
  obtain ⟨s, hs, hsQ⟩ := h.exists_banister_complete
  rcases hx with hx | rfl
  · exact h.not_vertexComplete_a₀ ((hxR s hs).mp (hsQ x hx).symm ▸ hsQ)
  rcases hy with hy | rfl
  · exact h.not_vertexComplete_b₀ ((hyR s hs).mp (hsQ y hy).symm ▸ hsQ)
  exact hleap.ne rfl

end PaperLib.PerfectGraph
