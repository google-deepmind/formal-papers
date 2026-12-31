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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerSetup
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.LeftStarBanister.MajorOrBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets

/-!
# The region around the strip of a staircase

Fix a strongly maximal staircase. Consider the vertices that are not left-stars, not right-stars and
not complete to `A ∪ B`. The strip is a connected set of such vertices. Let `K` be the component
that contains it. This file shows that no star has a neighbour in `K` outside the strip, and that
every other component has a left-star neighbour, unless the graph admits a balanced skew partition.

Let `F` be a component of the vertices considered that lie outside the strip. None of its vertices
is major. So by statement 12.3, if `F` has a neighbour in `B ∪ C`, then it has no left-star
neighbour, and the same holds with the two sides exchanged. If all neighbours of `F` outside `F` are
in `A`, are left-stars or are complete to `A ∪ B`, then these neighbours are the cutset of a
balanced skew partition. So `F` has a neighbour that is in `B ∪ C` or a right-star, and a neighbour
that is in `A ∪ C` or a left-star.

## Main definitions

* `nonStars`: the vertices that are not stars and not complete to `A ∪ B`
* `IsStripRegion`: the component of the strip, with the two facts on its neighbours

## Main results

* `exists_isStripRegion`: the component of the strip is such a region

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (the proof of 13.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B K : Set V} {a₀ b₀ : V} {R₀ : List V}

/-- The vertices that are not left-stars, not right-stars, and not complete to `A ∪ B`. -/
@[expose] def nonStars (G : SimpleGraph V) (A C B : Set V) : Set V :=
  {v | ¬ IsLeftStar G A C B v ∧ ¬ IsRightStar G A C B v ∧ ¬ VertexComplete G v (A ∪ B)}

/-- The set `K` is the component of the strip `(A, C, B)` among the vertices that are not stars and
not complete to `A ∪ B`. No star has a neighbour in `K` outside the strip, and every other component
has a left-star neighbour. -/
structure IsStripRegion (G : SimpleGraph V) (A C B K : Set V) : Prop where
  /-- The set `K` is a component. -/
  isComponent : IsComponent G (nonStars G A C B) K
  /-- The strip lies in `K`. -/
  strip_subset : A ∪ B ∪ C ⊆ K
  /-- No star has a neighbour in `K` outside the strip. -/
  not_adj_star : ∀ v ∈ K, v ∉ A ∪ B ∪ C → ∀ w, IsLeftStar G A C B w ∨ IsRightStar G A C B w →
    ¬ G.Adj v w
  /-- Every other component has a left-star neighbour. -/
  exists_adj_leftStar : ∀ F, IsComponent G (nonStars G A C B) F → F ≠ K →
    ∃ w, IsLeftStar G A C B w ∧ ∃ f ∈ F, G.Adj f w

/-- Exchanging `A` and `B` does not change the set. -/
private theorem nonStars_swap : nonStars G B C A = nonStars G A C B := by
  ext v
  simp only [nonStars, Set.mem_ofPred_eq, ← isLeftStar_swap (A := A), ← isRightStar_swap (A := A),
    Set.union_comm B A]
  tauto

/-- The strip contains no star and no vertex complete to `A ∪ B`. -/
private theorem strip_subset_nonStars (hS : StepConnected G A C B) :
    A ∪ B ∪ C ⊆ nonStars G A C B := fun _ hv =>
  ⟨fun h => h.notMem hv, fun h => h.notMem hv, fun h =>
    hS.notMem_of_vertexComplete_right (fun b hb => h b (Or.inr hb)) hv⟩

/-- A step-connected strip is connected. -/
private theorem connectedSet_strip (hS : StepConnected G A C B) :
    ConnectedSet G (A ∪ B ∪ C) := by
  obtain ⟨b, hb⟩ := hS.right_nonempty
  have hBC : B ∪ C ⊆ A ∪ B ∪ C := Set.union_subset_union_left C Set.subset_union_right
  have key : ∀ v ∈ B ∪ C, ReachableIn G (A ∪ B ∪ C) v b := fun v hv =>
    hS.connectedSet_union_right_middle.reachableIn hBC hv (Or.inl hb)
  refine connectedSet_of_reachableIn (b := b) ?_
  rintro v ((hv | hv) | hv)
  · obtain ⟨x, hx, hvx⟩ := hS.exists_adj_right_or_middle v hv
    exact (ReachableIn.of_adj (Or.inl (Or.inl hv)) (hBC hx) hvx).trans (key x hx)
  · exact key v (Or.inl hv)
  · exact key v (Or.inr hv)

/-- The common setting for breakers in a graph with no 3-breaker and no balanced skew partition. -/
private structure Setting (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) :
    Prop extends BreakerSetup G A C B a₀ R₀ b₀ where
  not_isThreeBreaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' x : V),
    IsThreeBreaker G A' C' B' a₀' R₀' b₀' x
  not_skew : ¬ AdmitsBalancedSkewPartition G

namespace Setting

private theorem swap (h : Setting G A C B a₀ R₀ b₀) : Setting G B C A b₀ R₀.reverse a₀ :=
  { h with toBreakerSetup := h.toBreakerSetup.swap }

/-- A major vertex that is complete to `B` is complete to `A ∪ B`, because there is no 3-breaker. -/
private theorem vertexComplete_of_major (h : Setting G A C B a₀ R₀ b₀) {v : V}
    (hv : MajorForStaircase G A C B R₀ v) (hB : VertexComplete G v B) :
    VertexComplete G v (A ∪ B) := by
  by_contra hcon
  obtain ⟨a, ha, hva⟩ := hv.exists_adj_left
  exact h.not_isThreeBreaker ⟨A, C, B, a₀, R₀, b₀, v, h.toStronglyMaximalStaircase, hv.notMem, hB,
    fun hA => hcon fun x hx => hx.elim (hA x) (hB x), fun hA => hA a ha hva⟩

/-- A vertex that is not a star and not complete to `A ∪ B` is not major. -/
private theorem not_major (h : Setting G A C B a₀ R₀ b₀) {v : V}
    (hv : v ∈ nonStars G A C B) : ¬ MajorForStaircase G A C B R₀ v := by
  intro hmaj
  rcases hmaj.diagonal_or_central h.toOneBreakerFree h.toMaximalStaircase with hd | hd | hd
  · exact hv.2.2 (Set.union_comm B A ▸ h.swap.vertexComplete_of_major
      (majorForStaircase_swap.mp hmaj) fun x hx => hd.complete x (Or.inl hx))
  · exact hv.2.2 (h.vertexComplete_of_major hmaj fun x hx => hd.complete x (Or.inl hx))
  · exact hv.2.2 hd.complete

/-- Let `F` be a connected set of vertices outside the strip that are not stars and not complete to
`A ∪ B`. If `F` has a neighbour in `B ∪ C`, then it has no left-star neighbour. Otherwise `F` with
this left-star contains a major vertex or a banister, by statement 12.3. -/
private theorem not_adj_leftStar [Finite V] (h : Setting G A C B a₀ R₀ b₀) {F : Set V}
    (hF : F ⊆ nonStars G A C B) (hFS : ∀ f ∈ F, f ∉ A ∪ B ∪ C) (hFconn : ConnectedSet G F)
    (hBC : ∃ f ∈ F, ∃ y ∈ B ∪ C, G.Adj f y) {w : V} (hw : IsLeftStar G A C B w) :
    ∀ f ∈ F, ¬ G.Adj f w := by
  intro f hf hfw
  obtain ⟨g, hg, y, hy, hgy⟩ := hBC
  rcases major_or_banister_of_leftStar h.toOneBreakerFree h.toMaximalStaircase (F := F ∪ {w})
      (fun x hx => hx.elim (hFS x) fun hx => (hx : x = w) ▸ hw.notMem)
      (hFconn.union_singleton ⟨f, hf, hfw.symm⟩) ⟨w, Or.inr rfl, hw⟩
      ⟨g, Or.inl hg, y, hy, hgy⟩ with ⟨v, hv | rfl, hmaj⟩ | ⟨u, v, R, hR, hban⟩
  · exact h.not_major (hF hv) hmaj
  · obtain ⟨b, hb, hvb⟩ := hmaj.exists_adj_right
    exact hw.anticomplete b (Or.inl hb) hvb
  · -- Both ends of the banister are stars, so both are `w`.
    obtain ⟨hu, hv⟩ := hban.isPathFrom.ends_mem
    exact hban.ends_ne h.stepConnected.left_nonempty
      (((hR u hu).resolve_left fun hu => (hF hu).1 hban.isLeftStar).trans
        ((hR v hv).resolve_left fun hv => (hF hv).2.1 hban.isRightStar).symm)

/-- Let `F` be a component of the vertices outside the strip that are not stars and not complete to
`A ∪ B`. Then `F` has a neighbour that is in `B ∪ C` or is a right-star. Otherwise the left-stars,
the vertices complete to `A ∪ B` and the set `A` form the cutset of a skew partition. It is balanced
because `(B ∪ C, A)` is, by the left end `a₀` of the banister. -/
private theorem exists_adj_right [Finite V] (h : Setting G A C B a₀ R₀ b₀) {F : Set V}
    (hF : IsComponent G (nonStars G A C B \ (A ∪ B ∪ C)) F) (hFne : F.Nonempty) :
    ∃ f ∈ F, ∃ v, (v ∈ B ∪ C ∨ IsRightStar G A C B v) ∧ G.Adj f v := by
  by_contra! hno
  have hS := h.stepConnected
  have hls := h.isBanister.isLeftStar
  have hrs := h.isBanister.isRightStar
  obtain ⟨a, ha⟩ := hS.left_nonempty
  have hBC : B ∪ C ⊆ A ∪ B ∪ C := Set.union_subset_union_left C Set.subset_union_right
  have hbal : IsBalanced G F A := (balanced_transfer G h.isBerge (B ∪ C) A
    (balanced_of_complete_anticomplete_vertex G h.isBerge (B ∪ C) A a₀
      hls.complete hls.anticomplete) F
    fun f hf h => (hF.subset hf).2 (h.elim (fun h => hBC h) (Or.inl ∘ Or.inl))).1
    hS.connectedSet_union_right_middle hS.exists_adj_right_or_middle
    fun w hw f hf hadj => hno f hf w (Or.inl hw) hadj.symm
  have hFstar : ∀ v ∈ F, ¬ IsLeftStar G A C B v ∧ ¬ IsRightStar G A C B v ∧
      ¬ VertexComplete G v (A ∪ B) := fun v hv => (hF.subset hv).1
  refine h.not_skew (balancedSkewPartition_of_cutset h.isBerge
    (X := {v | IsLeftStar G A C B v ∨ VertexComplete G v (A ∪ B)}) ⟨a₀, Or.inl hls⟩ ⟨a, ha⟩ hFne
    (Set.disjoint_left.mpr fun v hv hvF =>
      have ⟨hleft, _, hcomplete⟩ := hFstar v hvF
      hv.elim hleft hcomplete)
    (Set.disjoint_left.mpr fun v hv hvF => (hF.subset hvF).2 (Or.inl (Or.inl hv))) ⟨b₀, ?_⟩
    (fun x hx y hy => hx.elim (fun hx => hx.complete y hy) fun hx => hx y (Or.inl hy))
    (fun f hf v hfv => ?_) (Or.inr (Or.inr hbal)))
  · rintro (((hv | hv) | hv) | hv)
    · exact hrs.anticomplete a (Or.inl ha) (hv.complete a ha)
    · exact hrs.anticomplete a (Or.inl ha) (hv a (Or.inl ha))
    · exact hrs.notMem (Or.inl (Or.inl hv))
    · obtain ⟨-, hright, -⟩ := hFstar b₀ hv
      exact hright hrs
  · by_contra hv
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hv
    obtain ⟨⟨⟨hleft, hcomplete⟩, hvA'⟩, hvF⟩ := hv
    refine hvF (hF.mem_of_adj hf ⟨⟨hleft, fun hr => hno f hf v (Or.inr hr) hfv, hcomplete⟩, ?_⟩ hfv)
    rintro ((hvA | hvB) | hvC)
    exacts [hvA' hvA, hno f hf v (Or.inl (Or.inl hvB)) hfv, hno f hf v (Or.inl (Or.inr hvC)) hfv]

/-- A left-star has no neighbour outside the strip in the component `K` of the strip. -/
private theorem not_adj_leftStar_of_mem [Finite V] (h : Setting G A C B a₀ R₀ b₀)
    (hK : IsComponent G (nonStars G A C B) K) (hSK : A ∪ B ∪ C ⊆ K) {v w : V} (hv : v ∈ K)
    (hvS : v ∉ A ∪ B ∪ C) (hw : IsLeftStar G A C B w) : ¬ G.Adj v w := by
  intro hvw
  obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem G (nonStars G A C B \ (A ∪ B ∪ C))
    ⟨hK.subset hv, hvS⟩
  obtain ⟨a, ha⟩ := h.stepConnected.left_nonempty
  -- The set `F` has a neighbour in the strip, because `K` is connected.
  obtain ⟨f, -, hf, y, hyK, hyF, hfy⟩ := (hK.connectedSet.reachableIn subset_rfl hv
    (hSK (Or.inl (Or.inl ha)))).exists_adj_of_mem_of_notMem hvF
    fun haF => (hF.subset haF).2 (Or.inl (Or.inl ha))
  have hy : y ∈ A ∪ B ∪ C := by_contra fun hy => hyF (hF.mem_of_adj hf ⟨hK.subset hyK, hy⟩ hfy)
  have hFS : ∀ f ∈ F, f ∉ A ∪ B ∪ C := fun f hf => (hF.subset hf).2
  have hFN : F ⊆ nonStars G A C B := fun f hf => (hF.subset hf).1
  have hnoBC : ∀ f ∈ F, ∀ y ∈ B ∪ C, ¬ G.Adj f y := fun f hf y hy hfy =>
    h.not_adj_leftStar hFN hFS hF.connectedSet ⟨f, hf, y, hy, hfy⟩ hw v hvF hvw
  have hyA : y ∈ A ∪ C := by
    rcases hy with (hy | hy) | hy
    exacts [Or.inl hy, absurd hfy (hnoBC f hf y (Or.inl hy)), Or.inr hy]
  -- So `F` has no right-star neighbour, and it has no neighbour in `B ∪ C`.
  obtain ⟨g, hg, z, hz | hz, hgz⟩ := h.exists_adj_right hF ⟨v, hvF⟩
  · exact hnoBC g hg z hz hgz
  · exact h.swap.not_adj_leftStar (nonStars_swap ▸ hFN) (Set.union_comm B A ▸ hFS) hF.connectedSet
      ⟨f, hf, y, hyA, hfy⟩ (isRightStar_swap.mp hz) g hg hgz

end Setting

/-- Let `G` be Berge with no appearance of `K₄`, no even prism, no 1-breaker, no 3-breaker and no
balanced skew partition, and take a strongly maximal staircase. Consider the vertices that are not
stars and not complete to `A ∪ B`, and the component `K` of the strip among them. No star has a
neighbour in `K` outside the strip, and every other component has a left-star neighbour. -/
theorem exists_isStripRegion [Finite V] (hG : OneBreakerFree G)
    (h3breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' x : V),
      IsThreeBreaker G A' C' B' a₀' R₀' b₀' x)
    (hskew : ¬ AdmitsBalancedSkewPartition G)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀) :
    ∃ K, IsStripRegion G A C B K := by
  have h : Setting G A C B a₀ R₀ b₀ := ⟨⟨hK, hG⟩, h3breaker, hskew⟩
  have hS := h.stepConnected
  obtain ⟨K, hK, hSK⟩ := (connectedSet_strip hS).exists_isComponent_superset
    (strip_subset_nonStars hS)
  refine ⟨K, hK, hSK, fun v hv hvS w hw => ?_, fun F hF hFK => ?_⟩
  · rcases hw with hw | hw
    · exact h.not_adj_leftStar_of_mem hK hSK hv hvS hw
    · exact h.swap.not_adj_leftStar_of_mem (nonStars_swap ▸ hK) (Set.union_comm B A ▸ hSK) hv
        (Set.union_comm B A ▸ hvS) (isRightStar_swap.mp hw)
  · -- A component other than `K` has no neighbour in the strip.
    have hdisj := hF.disjoint hK hFK
    have hFne : F.Nonempty := nonempty_of_isComponent
      (hS.left_nonempty.mono fun a ha => strip_subset_nonStars hS (Or.inl (Or.inl ha))) hF
    have hF' : IsComponent G (nonStars G B C A \ (B ∪ A ∪ C)) F := by
      rw [nonStars_swap, Set.union_comm B A]
      exact hF.of_subset (fun f hf => ⟨hF.subset hf, fun hfS => hdisj.notMem_of_mem_left hf
        (hSK hfS)⟩) Set.sdiff_subset
    obtain ⟨f, hf, w, hw | hw, hfw⟩ := h.swap.exists_adj_right hF' hFne
    · exact absurd hfw (hF.anticomplete hK hFK hf
        (hSK (hw.elim (fun h => Or.inl (Or.inl h)) Or.inr)))
    · exact ⟨w, isLeftStar_swap.mpr hw, f, hf, hfw⟩

/-! ### Examples -/

/-- An edge between `A = {0}` and `B = {1}` is the only component, and there are no stars. -/
example : IsStripRegion (⊤ : SimpleGraph (Fin 2)) {0} ∅ {1} {0, 1} := by
  have hstrip : ∀ v : Fin 2, v ∈ ({0} ∪ {1} ∪ ∅ : Set (Fin 2)) := by decide
  have huniv : ∀ v : Fin 2, v ∈ ({0, 1} : Set (Fin 2)) := by decide
  have hstar : nonStars (⊤ : SimpleGraph (Fin 2)) {0} ∅ {1} = {0, 1} := by
    refine Set.ext fun v => iff_of_true ⟨fun h => h.notMem (hstrip v), fun h =>
      h.notMem (hstrip v), fun h => SimpleGraph.irrefl _ (h v ?_)⟩ (huniv v)
    exact (hstrip v).resolve_right id
  have hK : ConnectedSet (⊤ : SimpleGraph (Fin 2)) {0, 1} :=
    (SimpleGraph.induce_pair_connected_of_adj (by decide)).preconnected
  refine ⟨hstar.symm ▸ hK.isComponent_self, fun v _ => huniv v, fun v _ h => absurd (hstrip v) h,
    fun F hF hne => ?_⟩
  obtain ⟨hF, -, hmax⟩ := hstar ▸ hF
  exact (hne (hmax _ hF subset_rfl hK).symm).elim

end PaperLib.PerfectGraph
