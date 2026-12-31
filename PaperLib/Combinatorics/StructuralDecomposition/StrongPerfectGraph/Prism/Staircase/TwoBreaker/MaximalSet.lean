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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerSetup
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The setting for a 2-breaker

This file fixes a 2-breaker made of a staircase with banister `a₀-R₀-b₀` and an anticonnected set
`Q`, with `Q` maximal for the staircase. It records the basic facts of this setting. It also shows
that an odd number of edges of the banister are complete to `Q`.

## Main definitions

* `TwoBreakerSetup`: the 2-breaker with `Q` maximal

## Main results

* `exists_twoBreakerSetup`: the setting exists
* `TwoBreakerSetup.odd_ncard_listCompleteEdges`: the number of `Q`-complete edges is odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The setting for a 2-breaker: the common setting for breakers, a set `Q` that forms a 2-breaker
with the staircase `a₀-R₀-b₀`, and the choice that `Q` is maximal for this staircase. -/
structure TwoBreakerSetup (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V)
    (Q : Set V) : Prop
    extends BreakerSetup G A C B a₀ R₀ b₀, IsTwoBreaker G A C B a₀ R₀ b₀ Q where
  /-- For this staircase, no larger set than `Q` forms a 2-breaker. -/
  maximal : ∀ Q' : Set V, Q ⊆ Q' → IsTwoBreaker G A C B a₀ R₀ b₀ Q' → Q' = Q

/-! ### The left–right exchange

The setting is symmetric under exchanging `A` with `B`, `a₀` with `b₀` and reversing `R₀`. The
staircase notions are already known to be symmetric, so the 2-breaker and the setting follow. -/

private theorem isTwoBreaker_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V} (h : IsTwoBreaker G A C B a₀ R₀ b₀ Q) :
    IsTwoBreaker G B C A b₀ R₀.reverse a₀ Q where
  toStronglyMaximalStaircase := stronglyMaximalStaircase_swap.mp h.toStronglyMaximalStaircase
  notMem := staircaseVertices_swap_ends A C B R₀ ▸ h.notMem
  anticonnectedSet := h.anticonnectedSet
  exists_left_complete := h.exists_right_complete
  exists_right_complete := h.exists_left_complete
  not_vertexComplete_a₀ := h.not_vertexComplete_b₀
  not_vertexComplete_b₀ := h.not_vertexComplete_a₀
  exists_banister_complete := by simpa only [List.mem_reverse] using h.exists_banister_complete

/-- Exchanging the two ends of the strip and reversing the banister keeps the setting. -/
theorem TwoBreakerSetup.swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    TwoBreakerSetup G B C A b₀ R₀.reverse a₀ Q :=
  { h.toBreakerSetup.swap, isTwoBreaker_swap h.toIsTwoBreaker with
    maximal := fun Q' hsub hQ' =>
      h.maximal Q' hsub (List.reverse_reverse R₀ ▸ isTwoBreaker_swap hQ') }

/-! ### Choosing the 2-breaker with `Q` maximal -/

/-- If `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker, and `G` has a
2-breaker, then the setting exists, with `Q` maximal for its staircase. -/
theorem exists_twoBreakerSetup [Finite V] (G : SimpleGraph V) (hG : OneBreakerFree G)
    (h2breaker : ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
      IsTwoBreaker G A C B a₀ R₀ b₀ Q) :
    ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
      TwoBreakerSetup G A C B a₀ R₀ b₀ Q := by
  obtain ⟨A, C, B, a₀, R₀, b₀, Q₀, hQ₀⟩ := h2breaker
  obtain ⟨Q, hQ, hmax⟩ :=
    (Set.toFinite {Q | IsTwoBreaker G A C B a₀ R₀ b₀ Q}).exists_maximal ⟨Q₀, hQ₀⟩
  exact ⟨A, C, B, a₀, R₀, b₀, Q, { hQ, hG with
    maximal := fun Q' hsub hQ' => (hmax hQ' hsub).antisymm hsub }⟩

/-! ### The complete edges of the banister -/

/-- In the setting for a 2-breaker, the banister has an odd number of `Q`-complete edges. Let
`a ∈ A` and `b ∈ B` be complete to `Q`. If `a` and `b` are not adjacent, then `a-R₀-b` is an odd
path with a `Q`-complete internal vertex, and its ends are complete to `Q`. Otherwise `a-R₀-b-a` is
a hole with at least three `Q`-complete vertices, so it has an even number of `Q`-complete edges,
and `ab` is one of them. -/
theorem TwoBreakerSetup.odd_ncard_listCompleteEdges [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    Odd (listCompleteEdges G Q R₀).ncard := by
  have hban := h.isBanister
  obtain ⟨a, ha, haQ⟩ := h.exists_left_complete
  obtain ⟨b, hb, hbQ⟩ := h.exists_right_complete
  obtain ⟨r, hr, hrQ⟩ := h.exists_banister_complete
  have haR : a ∉ R₀ := fun h => hban.notMem a h (Or.inl (Or.inl ha))
  have hbR : b ∉ R₀ := fun h => hban.notMem b h (Or.inl (Or.inr hb))
  -- The vertices `a` and `b` see only `a₀` and `b₀` on the banister, which are not `Q`-complete.
  have ha' : ∀ x ∈ R₀, VertexComplete G x Q → ¬ G.Adj a x := fun x hx hxQ hax =>
    h.not_vertexComplete_a₀ ((hban.adj_left_iff ha hx).mp hax ▸ hxQ)
  have hb' : ∀ x ∈ R₀, VertexComplete G x Q → ¬ G.Adj b x := fun x hx hxQ hbx =>
    h.not_vertexComplete_b₀ ((hban.adj_right_iff hb hx).mp hbx ▸ hxQ)
  by_cases hab : G.Adj a b
  · -- the banister with `b` and `a` is a hole, and `ab` is its only complete edge that is not on
    -- the banister
    have hH := hban.isHoleList_append_rung
      (isRungOfStrip_of_adj (C := C) h.stepConnected.disjoint_left_right ha hb hab)
    have heven := even_completeEdges_of_three h.isBerge h.anticonnectedSet hH
      (u := a) (v := b) (w := r) ⟨by simp, haQ⟩ ⟨by simp, hbQ⟩ ⟨by simp [hr], hrQ⟩ hab.ne
      (fun h => haR (h ▸ hr)) fun h => hbR (h ▸ hr)
    have hE : listCompleteEdges G Q (R₀ ++ [a, b].reverse) =
        insert s(a, b) (listCompleteEdges G Q R₀) := by
      ext e
      constructor
      · rintro ⟨x, hx, y, hy, rfl, hxy, hxQ, hyQ⟩
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl
        exacts [Or.inr ⟨x, hx, y, hy, rfl, hxy, hxQ, hyQ⟩, absurd hxy.symm (hb' x hx hxQ),
          absurd hxy.symm (ha' x hx hxQ), absurd hxy (hb' y hy hyQ), absurd hxy (G.irrefl),
          Or.inl Sym2.eq_swap, absurd hxy (ha' y hy hyQ), Or.inl rfl, absurd hxy (G.irrefl)]
      · rintro (rfl | ⟨x, hx, y, hy, rfl, hxy⟩)
        · exact ⟨a, by simp, b, by simp, rfl, hab, haQ, hbQ⟩
        · exact ⟨x, by simp [hx], y, by simp [hy], rfl, hxy⟩
    have hnot : s(a, b) ∉ listCompleteEdges G Q R₀ := by
      rintro ⟨x, hx, y, hy, he, -⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [haR hx, haR hy]
    rw [hE, Set.ncard_insert_of_notMem hnot finite_listCompleteEdges] at heven
    exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
  · -- the path `a-R₀-b` is odd and has the same complete edges as the banister
    have hP := hban.isPathFrom_cons_concat ha hb hab
    have hodd := odd_pathLength_cons_append_singleton a b h.odd_banister
    have hE : listCompleteEdges G Q (a :: (R₀ ++ [b])) = listCompleteEdges G Q R₀ := by
      refine (listCompleteEdges_subset ?_).antisymm (listCompleteEdges_subset fun x hx _ _ _ => by
        simp [hx])
      rintro x hx y hy ⟨hxy, hxQ, hyQ⟩
      rw [mem_cons_append_singleton] at hx hy
      rcases hx with rfl | hx | rfl <;> rcases hy with rfl | hy | rfl
      exacts [absurd hxy (G.irrefl), absurd hxy (ha' y hy hyQ), absurd hxy hab, hx, hx, hx,
        absurd hxy.symm hab, absurd hxy (hb' y hy hyQ), absurd hxy (G.irrefl)]
    rcases completeEdge_parity_or_exists_interior_adj h.isBerge h.anticonnectedSet hP haQ hbQ with
      hpar | ⟨-, hz⟩
    · rw [hE, Nat.odd_iff.mp hodd] at hpar
      exact Nat.odd_iff.mpr hpar
    · exact absurd (by rwa [interior_cons_append_singleton]) (hz r hrQ).1

end PaperLib.PerfectGraph
