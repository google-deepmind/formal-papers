/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.AnticonnectedAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.CompleteOrLeftStar
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.TypeStar

/-!
# Facts for the 1-breaker theorem

This file proves the facts used in the proof that a 1-breaker gives a balanced skew partition. The
theorem on anticonnected sets attached to a step-connected strip shows that a 1-breaker stays one
when the two ends of the strip are exchanged. For a 1-breaker `(F, Q)` with `|F| + |Q|` as large as
possible, every vertex outside `F` that sees `F` also sees the strip, and no vertex can be added to
`Q`. If there is no balanced skew partition, then every anticomponent of the vertices that see `F`
contains a left-star.

## Main results

* `IsOneBreaker.vertexComplete_of_isRightStar`: right-stars that see `F` are complete to `Q`
* `IsOneBreaker.swap`: exchanging the ends of the strip
* `IsOneBreaker.exists_adj_strip_of_maximal`: a vertex that sees `F` sees the strip
* `IsOneBreaker.not_adj_of_isLeftStar_of_maximal`: a new vertex next to `Q` misses the left-stars
* `IsStarLink.exists_isLeftStar_mem_anticomponent`: an anticomponent contains a left-star
* `IsStarLink.vertexComplete_right_of_not_isLeftStar`: a vertex that is not a star is complete to
  `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B F Q : Set V}

namespace IsOneBreaker

/-- The set `F` of a 1-breaker links some left-star that is complete to `Q` to some right-star. -/
theorem exists_isStarLink (h : IsOneBreaker G A C B F Q) :
    ∃ u w : V, IsStarLink G A C B F u w ∧ VertexComplete G u Q := by
  obtain ⟨u, hu, huF, huQ⟩ := h.exists_isLeftStar
  obtain ⟨w, hw, hwF⟩ := h.exists_isRightStar
  exact ⟨u, w, ⟨h.stepConnected, h.link_notMem, h.link_connectedSet, h.link_anticomplete, hu, huF,
    hw, hwF⟩, huQ⟩

/-- In a Berge graph with no appearance of `K₄` and no even prism, every right-star with a neighbour
in `F` is complete to `Q`. Otherwise `Q` contradicts the theorem on anticonnected sets attached to a
step-connected strip. -/
theorem vertexComplete_of_isRightStar [Finite V] (hG : EvenPrismFree G)
    (h : IsOneBreaker G A C B F Q) {w : V} (hw : IsRightStar G A C B w) (hwF : ∃ f ∈ F, G.Adj w f) :
    VertexComplete G w Q := by
  obtain ⟨u, w', hF, huQ⟩ := h.exists_isStarLink
  by_contra hcon
  exact no_anticonnected_set_between_stars hG
    { hF with isRightStar := hw, exists_adj_right := hwF } h.anticonnectedSet
    (fun q hq hqS => h.notMem q hq (Or.inl hqS)) (not_vertexComplete_iff.mp hcon)
    h.exists_not_adj_right huQ h.exists_adj_link h.exists_adj_strip h.not_isLeftStar

/-- In a Berge graph with no appearance of `K₄` and no even prism, exchanging the two ends of the
strip of a 1-breaker gives a 1-breaker. No vertex of `Q` is a right-star, because a right-star that
sees `F` is complete to `Q`. -/
theorem swap [Finite V] (hG : EvenPrismFree G) (h : IsOneBreaker G A C B F Q) :
    IsOneBreaker G B C A F Q := by
  obtain ⟨u, w, hF, -⟩ := h.exists_isStarLink
  have hF' := hF.swap
  exact {
    stepConnected := hF'.stepConnected
    link_notMem := hF'.notMem
    link_connectedSet := hF'.connectedSet
    link_anticomplete := hF'.anticomplete
    exists_isRightStar := ⟨u, hF'.isRightStar, hF'.exists_adj_right⟩
    notMem := Set.union_comm A B ▸ h.notMem
    anticonnectedSet := h.anticonnectedSet
    exists_not_adj_left := h.exists_not_adj_right
    exists_not_adj_right := h.exists_not_adj_left
    exists_adj_link := h.exists_adj_link
    exists_adj_strip := Set.union_comm A B ▸ h.exists_adj_strip
    exists_isLeftStar := ⟨w, hF'.isLeftStar, hF'.exists_adj_left,
      h.vertexComplete_of_isRightStar hG hF.isRightStar hF.exists_adj_right⟩
    not_isLeftStar := fun q hq hs => G.irrefl (h.vertexComplete_of_isRightStar hG
      (isRightStar_swap.mpr hs) (h.exists_adj_link q hq) q hq) }

/-- Let `|F| + |Q|` be as large as possible for a 1-breaker with the given strip. Then every vertex
outside `F` with a neighbour in `F` has a neighbour in the strip, since otherwise it could be added
to `F`. -/
theorem exists_adj_strip_of_maximal [Finite V] (h : IsOneBreaker G A C B F Q)
    (hmax : ∀ F' Q' : Set V, IsOneBreaker G A C B F' Q' →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard) {x : V} (hx : x ∉ F) (hxF : ∃ f ∈ F, G.Adj x f) :
    ∃ y ∈ A ∪ B ∪ C, G.Adj x y := by
  by_contra! hcon
  have hxS : x ∉ A ∪ B ∪ C := fun hxS => let ⟨f, hf, hxf⟩ := hxF
    h.link_anticomplete hf hxS hxf.symm
  have hmono : ∀ {y}, (∃ f ∈ F, G.Adj y f) → ∃ f ∈ F ∪ {x}, G.Adj y f :=
    fun ⟨f, hf, hyf⟩ => ⟨f, Or.inl hf, hyf⟩
  have hle := hmax (F ∪ {x}) Q { h with
    link_notMem := by rintro y (hy | rfl); exacts [h.link_notMem y hy, hxS]
    link_connectedSet := h.link_connectedSet.union_singleton hxF
    link_anticomplete := by rintro y (hy | rfl) z hz; exacts [h.link_anticomplete hy hz, hcon z hz]
    exists_isRightStar := h.exists_isRightStar.imp fun _ hz => hz.imp_right hmono
    notMem := by
      rintro q hq (hqS | hqF | rfl)
      · exact h.notMem q hq (Or.inl hqS)
      · exact h.notMem q hq (Or.inr hqF)
      · obtain ⟨y, hy, hqy⟩ := h.exists_adj_strip q hq
        exact hcon y hy hqy
    exists_adj_link := fun q hq => hmono (h.exists_adj_link q hq)
    exists_isLeftStar := h.exists_isLeftStar.imp fun _ hz => hz.imp_right (.imp_left hmono) }
  rw [Set.union_singleton, Set.ncard_insert_of_notMem hx F.toFinite] at hle
  omega

/-- Let `|F| + |Q|` be as large as possible for a 1-breaker with the given strip. Let `v` be a
vertex outside `F` and `Q` that sees `F`, misses some vertex of `Q`, and is not a
left-star. Then `v` misses every left-star that sees `F` and is complete to `Q`, since otherwise `v`
could be added to `Q`. -/
theorem not_adj_of_isLeftStar_of_maximal [Finite V] (h : IsOneBreaker G A C B F Q)
    (hmax : ∀ F' Q' : Set V, IsOneBreaker G A C B F' Q' →
      F'.ncard + Q'.ncard ≤ F.ncard + Q.ncard) {u v : V} (hvF : v ∉ F) (hvQ : v ∉ Q)
    (hvFnbr : ∃ f ∈ F, G.Adj v f)
    (hvmiss : ¬ VertexComplete G v Q) (hvL : ¬ IsLeftStar G A C B v)
    (hu : IsLeftStar G A C B u) (huF : ∃ f ∈ F, G.Adj u f) (huQ : VertexComplete G u Q) :
    ¬ G.Adj u v := by
  intro huv
  have hvS := h.exists_adj_strip_of_maximal hmax hvF hvFnbr
  have hmono : ∀ {y}, (∃ q ∈ Q, ¬ G.Adj y q) → ∃ q ∈ Q ∪ {v}, ¬ G.Adj y q :=
    fun ⟨q, hq, hyq⟩ => ⟨q, Or.inl hq, hyq⟩
  have hle := hmax F (Q ∪ {v}) { h with
    notMem := by
      rintro q (hq | rfl)
      · exact h.notMem q hq
      · rintro (hqS | hqF)
        · obtain ⟨f, hf, hqf⟩ := hvFnbr
          exact h.link_anticomplete hf hqS hqf.symm
        · exact hvF hqF
    anticonnectedSet := h.anticonnectedSet.union_singleton hvmiss
    exists_not_adj_left := h.exists_not_adj_left.imp fun _ => .imp_right hmono
    exists_not_adj_right := h.exists_not_adj_right.imp fun _ => .imp_right hmono
    exists_adj_link := by rintro q (hq | rfl); exacts [h.exists_adj_link q hq, hvFnbr]
    exists_adj_strip := by rintro q (hq | rfl); exacts [h.exists_adj_strip q hq, hvS]
    exists_isLeftStar := ⟨u, hu, huF, by rintro q (hq | rfl); exacts [huQ q hq, huv]⟩
    not_isLeftStar := by rintro q (hq | rfl); exacts [h.not_isLeftStar q hq, hvL] }
  rw [Set.union_singleton, Set.ncard_insert_of_notMem hvQ Q.toFinite] at hle
  omega

end IsOneBreaker

namespace IsStarLink

variable {u w : V}

/-- Let `F` link two stars of a strip in a Berge graph with no nondegenerate appearance of `K₄` and
no balanced skew partition, and suppose every vertex outside `F` that sees `F` sees the strip. Then
every nonempty anticomponent `N₁` of the set of these vertices contains a left-star. Otherwise the
left-star `u` is complete to `N₁`, every vertex of `N₁` sees `B`, and `F`, the other vertices that
see `F`, `N₁` and the connected set `B ∪ C` give a balanced skew partition. -/
theorem exists_isLeftStar_mem_anticomponent [Finite V] (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G) (hno : ¬ AdmitsBalancedSkewPartition G)
    (hF : IsStarLink G A C B F u w)
    (hFS : ∀ x, x ∉ F → (∃ f ∈ F, G.Adj x f) → ∃ y ∈ A ∪ B ∪ C, G.Adj x y) {N₁ : Set V}
    (hN₁ : IsAnticomponent G {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f} N₁) (hne : N₁.Nonempty) :
    ∃ s ∈ N₁, IsLeftStar G A C B s := by
  by_contra! hcon
  have huN : u ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f} := ⟨hF.left_notMem, hF.exists_adj_left⟩
  have huN₁ : u ∉ N₁ := fun h => hcon u h hF.isLeftStar
  have hBC : ∀ k ∈ B ∪ C, k ∈ A ∪ B ∪ C := fun k hk => hk.elim (Or.inl ∘ Or.inr) Or.inr
  have hnS : ∀ x, (∃ f ∈ F, G.Adj x f) → x ∉ A ∪ B ∪ C := fun _ => hF.notMem_strip_of_adj
  have hN : ∀ x, x ∈ {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f} \ N₁ ∪ N₁ ↔ x ∉ F ∧ ∃ f ∈ F, G.Adj x f :=
    Set.ext_iff.mp (Set.sdiff_union_of_subset hN₁.subset)
  have hbal : IsBalanced G F N₁ := (balanced_transfer G hG (B ∪ C) N₁
    (balanced_of_complete_anticomplete_vertex G hG (B ∪ C) N₁ u
      (hN₁.vertexComplete_of_notMem huN huN₁)
      hF.isLeftStar.anticomplete) F
    fun f hf h => h.elim (fun h => hF.notMem f hf (hBC f h)) fun h => (hN₁.subset h).1 hf).1
    hF.stepConnected.connectedSet_union_right_middle (fun y hy => by
      have hyF := (hN₁.subset hy).2
      obtain ⟨b, hb, hyb⟩ := hF.exists_adj_right_of_not_isLeftStar hG hK4 hyF
        (hFS y (hN₁.subset hy).1 hyF) (hcon y hy)
      exact ⟨b, Or.inl hb, hyb⟩)
    fun k hk f hf h => hF.anticomplete hf (hBC k hk) h.symm
  obtain ⟨b, hb⟩ := hF.stepConnected.right_nonempty
  refine hno (balancedSkewPartition_of_cutset hG
    (X := {x | x ∉ F ∧ ∃ f ∈ F, G.Adj x f} \ N₁) ⟨u, huN, huN₁⟩ hne
    (hF.exists_adj_left.imp fun _ h => h.1) (Set.disjoint_left.mpr fun x hx => hx.1.1)
    (Set.disjoint_left.mpr fun x hx => (hN₁.subset hx).1)
    ⟨b, fun h => h.elim (fun h => hnS b ((hN b).mp h).2 (hBC b (Or.inl hb)))
      fun h => hF.notMem b h (hBC b (Or.inl hb))⟩
    hN₁.complete_sdiff.symm (fun f hf v hfv => ?_) (Or.inr (Or.inr hbal)))
  by_cases hv : v ∈ F
  · exact Or.inr hv
  · exact Or.inl ((hN v).mpr ⟨hv, f, hf, hfv.symm⟩)

/-- Let `F` link the stars `u` and `w` of a strip in a Berge graph with no appearance of `K₄`. If
`v` sees `F` and the strip, is not a left-star, is different from `w` and misses `w`, then `v` is
complete to `B`. This is the theorem on a vertex with paths to both ends of a banister. -/
theorem vertexComplete_right_of_not_isLeftStar (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4))) (hF : IsStarLink G A C B F u w) {v : V}
    (hvF : ∃ f ∈ F, G.Adj v f) (hvS : ∃ y ∈ A ∪ B ∪ C, G.Adj v y)
    (hvL : ¬ IsLeftStar G A C B v) (hvne : v ≠ w) (hvw : ¬ G.Adj v w) : VertexComplete G v B := by
  have hv := hF.notMem_strip_of_adj hvF
  obtain ⟨R₀, hban, -⟩ := hF.exists_isBanister
  obtain ⟨Q, hQ, hQavoid, hQint⟩ := hF.exists_path_right hv hvF fun h => hvL (h ▸ hF.isLeftStar)
  obtain ⟨P, hP, hPavoid, hPint⟩ := hF.swap.exists_path_right (Set.union_comm A B ▸ hv) hvF hvne
  rw [Set.union_comm B A] at hPavoid hPint
  exact (vertexComplete_B_or_isLeftStar_of_paths G hG hK4 A C B hF.stepConnected u w R₀ hban v hv
    hvS hvw P Q hP hPavoid hQ hQavoid
    fun x hx y hy => hx.elim (fun hx => hPint hx hy) fun hx => hQint hx hy).resolve_right hvL

end IsStarLink

end PaperLib.PerfectGraph
