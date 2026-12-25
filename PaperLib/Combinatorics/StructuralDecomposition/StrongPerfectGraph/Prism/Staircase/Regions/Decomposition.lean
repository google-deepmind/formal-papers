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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Regions.StripRegion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossedPairExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets

/-!
# Decompositions from the region around the strip

Let `K` be the component of the strip of a staircase among the vertices that are not stars and not
complete to `A ∪ B`. A vertex outside `K` that is not complete to `A ∪ B` has the following
neighbours in `K`: all of `A` if it is a left-star, all of `B` if it is a right-star, and none
otherwise. The banister lies outside `K`. This gives three decompositions.

* If no vertex is complete to `A ∪ B`, then let `X₂` be the component of the complement of `K` that
  contains the banister. This set and its complement form a proper 2-join.
* If some vertex is complete to `A ∪ B` and `K` is larger than `A ∪ B`, then the vertices complete
  to `A ∪ B` together with `A ∪ B` are one side of a skew partition. An odd banister shows that it
  is loose, so there is a balanced one.
* If some vertex is complete to `A ∪ B` and `K = A ∪ B`, then `(A, B)` is a proper homogeneous pair.

## Main results

* `IsStripRegion.admitsProper2Join`: the first case
* `IsStripRegion.admitsBalancedSkewPartition`: the second case
* `IsStripRegion.isProperHomogeneousPair`: the third case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (the proof of 13.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B K : Set V} {a₀ b₀ : V} {R₀ : List V}

namespace IsStripRegion

/-- Let `u ∈ K` and `v ∉ K`, where `v` is not complete to `A ∪ B`. If `u` and `v` are adjacent, then
`v` is a left-star and `u ∈ A`, or `v` is a right-star and `u ∈ B`. -/
private theorem of_adj (h : IsStripRegion G A C B K) {u v : V} (hu : u ∈ K) (hv : v ∉ K)
    (hvN : ¬ VertexComplete G v (A ∪ B)) (huv : G.Adj u v) :
    (IsLeftStar G A C B v ∧ u ∈ A) ∨ IsRightStar G A C B v ∧ u ∈ B := by
  by_cases hstar : IsLeftStar G A C B v ∨ IsRightStar G A C B v
  swap
  · exact absurd (h.isComponent.mem_of_adj hu
      ⟨fun hl => hstar (Or.inl hl), fun hr => hstar (Or.inr hr), hvN⟩ huv) hv
  by_cases huS : u ∈ A ∪ B ∪ C
  swap
  · exact absurd huv (h.not_adj_star u hu huS v hstar)
  rcases hstar with hl | hr <;> rcases huS with (huA | huB) | huC
  exacts [Or.inl ⟨hl, huA⟩, absurd huv.symm (hl.anticomplete u (Or.inl huB)),
    absurd huv.symm (hl.anticomplete u (Or.inr huC)),
    absurd huv.symm (hr.anticomplete u (Or.inl huA)), Or.inr ⟨hr, huB⟩,
    absurd huv.symm (hr.anticomplete u (Or.inr huC))]

/-- A left-star lies outside `K`. -/
private theorem leftStar_notMem (h : IsStripRegion G A C B K) {v : V}
    (hv : IsLeftStar G A C B v) : v ∉ K := fun hvK => (h.isComponent.subset hvK).1 hv

/-- A right-star lies outside `K`. -/
private theorem rightStar_notMem (h : IsStripRegion G A C B K) {v : V}
    (hv : IsRightStar G A C B v) : v ∉ K := fun hvK => (h.isComponent.subset hvK).2.1 hv

/-- The banister of a staircase lies outside `K`. If a vertex of its interior was in `K`, then the
whole interior would be, and the left-star `a₀` has a neighbour there. -/
private theorem banister_notMem (h : IsStripRegion G A C B K)
    (hK : IsStaircase G A C B a₀ R₀ b₀) : ∀ v ∈ R₀, v ∉ K := by
  intro v hv hvK
  have hban := hK.isBanister
  rcases hban.isPathFrom.eq_or_eq_or_mem_interior hv with rfl | rfl | hint
  · exact h.leftStar_notMem hban.isLeftStar hvK
  · exact h.rightStar_notMem hban.isRightStar hvK
  obtain ⟨a, ha⟩ := hK.stepConnected.left_nonempty
  obtain ⟨b, hb⟩ := hK.stepConnected.right_nonempty
  have hsub : {x | x ∈ interior R₀} ⊆ K := h.isComponent.subset_of_connectedSet_of_mem
    hban.isPathFrom.isPathList.connectedSet_interior (fun x hx => by
      have hanti := hban.interior_anticomplete hx
      exact ⟨fun hl => hanti (Or.inl (Or.inl ha)) (hl.complete a ha),
        fun hr => hanti (Or.inl (Or.inr hb)) (hr.complete b hb),
        fun hN => hanti (Or.inl (Or.inl ha)) (hN a (Or.inl ha))⟩) hint hvK
  obtain ⟨x, hx, hax⟩ := (hban.isStarLink hK.stepConnected hK.three_le_length).exists_adj_left
  exact h.not_adj_star x (hsub hx) (hban.notMem x (interior_subset hx)) a₀
    (Or.inl hban.isLeftStar) hax.symm

/-- Let `X` be a component of the complement of `K`. If no vertex is complete to `A ∪ B`, then the
complement of `X` is connected. A star sees `K`, and every other vertex outside `K` lies in a
component with a left-star neighbour. -/
private theorem connectedSet_compl (h : IsStripRegion G A C B K)
    (hN : ∀ v, ¬ VertexComplete G v (A ∪ B)) (hA : A.Nonempty) (hB : B.Nonempty) {X : Set V}
    (hX : IsComponent G Kᶜ X) : ConnectedSet G Xᶜ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hKX : K ⊆ Xᶜ := fun v hv hvX => hX.subset hvX hv
  have haK : a ∈ K := h.strip_subset (Or.inl (Or.inl ha))
  have hbK : b ∈ K := h.strip_subset (Or.inl (Or.inr hb))
  have key : ∀ v ∈ K, ReachableIn G Xᶜ v a := fun v hv =>
    h.isComponent.connectedSet.reachableIn hKX hv haK
  have hleft : ∀ v ∈ Xᶜ, IsLeftStar G A C B v → ReachableIn G Xᶜ v a := fun v hv hl =>
    ReachableIn.of_adj hv (hKX haK) (hl.complete a ha)
  refine connectedSet_of_reachableIn (b := a) fun v hv => ?_
  by_cases hvK : v ∈ K
  · exact key v hvK
  by_cases hl : IsLeftStar G A C B v
  · exact hleft v hv hl
  by_cases hr : IsRightStar G A C B v
  · exact (ReachableIn.of_adj hv (hKX hbK) (hr.complete b hb)).trans (key b hbK)
  -- Another component `F` lies outside `X` and has a left-star neighbour.
  obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem G (nonStars G A C B) ⟨hl, hr, hN v⟩
  have hFK : F ≠ K := fun he => hvK (he ▸ hvF)
  have hFK' : F ⊆ Kᶜ := fun f hf hfK =>
    (hF.disjoint h.isComponent hFK).notMem_of_mem_left hf hfK
  have hFX : F ⊆ Xᶜ := fun f hf hfX => hv (hX.subset_of_connectedSet_of_mem hF.connectedSet hFK' hf
    hfX hvF)
  obtain ⟨w, hw, f, hf, hfw⟩ := h.exists_adj_leftStar F hF hFK
  have hwX : w ∈ Xᶜ := fun hwX =>
    hFX hf (hX.mem_of_adj hwX (hFK' hf) hfw.symm)
  exact ((hF.connectedSet.reachableIn hFX hvF hf).trans (ReachableIn.of_adj (hFX hf) hwX hfw)).trans
    (hleft w hwX hw)

/-- Let `K` be the strip region of a staircase. If the banister is odd and no vertex is complete to
`A ∪ B`, then the graph admits a proper 2-join. -/
theorem admitsProper2Join (h : IsStripRegion G A C B K)
    (hK : IsStaircase G A C B a₀ R₀ b₀) (hodd : Odd (pathLength R₀))
    (hN : ∀ v, ¬ VertexComplete G v (A ∪ B)) : AdmitsProper2Join G := by
  have hS := hK.stepConnected
  have hban := hK.isBanister
  obtain ⟨ha₀, hb₀⟩ := hban.isPathFrom.ends_mem
  obtain ⟨X, hX,
    hRX⟩ := hban.isPathFrom.isPathList.connectedSet_setOf_mem.exists_isComponent_superset
    (show {v | v ∈ R₀} ⊆ Kᶜ from h.banister_notMem hK)
  have hKX : K ⊆ Xᶜ := fun v hv hvX => hX.subset hvX hv
  have hAX : A ⊆ Xᶜ := fun a ha => hKX (h.strip_subset (Or.inl (Or.inl ha)))
  have hBX : B ⊆ Xᶜ := fun b hb => hKX (h.strip_subset (Or.inl (Or.inr hb)))
  refine ⟨Xᶜ, A, B, X, {v | IsLeftStar G A C B v} ∩ X, {v | IsRightStar G A C B v} ∩ X,
    isCompl_compl.symm,
    .of_connectedSet (h.connectedSet_compl hN hS.left_nonempty hS.right_nonempty hX) hAX hBX
      hS.left_nonempty hS.right_nonempty hS.disjoint_left_right ?_,
    .of_connectedSet hX.connectedSet Set.inter_subset_right Set.inter_subset_right
      ⟨a₀, hban.isLeftStar, hRX ha₀⟩ ⟨b₀, hban.isRightStar, hRX hb₀⟩ ?_ ?_,
    fun u hu v hv => ⟨fun huv => ?_, ?_⟩⟩
  · -- The set `A` has two vertices, because the strip has a step.
    rintro a b rfl
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, -⟩ := hS.exists_step a (Or.inl (Or.inl rfl))
    have h₁ : a₁ = a := hstep.rung₁.left_mem
    have h₂ : a₂ = a := hstep.rung₂.left_mem
    exact absurd hstep.rung₂.first_mem
      (hstep.disjoint a₂ (h₂.trans h₁.symm ▸ hstep.rung₁.first_mem))
  · refine Set.disjoint_left.mpr fun v hl hr => ?_
    obtain ⟨a, ha⟩ := hS.left_nonempty
    exact hr.1.anticomplete a (Or.inl ha) (hl.1.complete a ha)
  · -- A path with vertex set `X` between the ends of the banister is the banister.
    intro a b hAa hBb p hp hpX
    have ha : a₀ = a := hAa.subset ⟨hban.isLeftStar, hRX ha₀⟩
    have hb : b₀ = b := hBb.subset ⟨hban.isRightStar, hRX hb₀⟩
    subst ha hb
    have hpR := hp.subset_of_connectedSet (hpX ▸ hRX)
      hban.isPathFrom.isPathList.connectedSet_setOf_mem ha₀ hb₀
    rw [hp.isPathList.eq_of_mem_iff_of_head?_eq hban.isPathFrom.isPathList
      (hp.head?_eq.trans hban.isPathFrom.head?_eq.symm)
      fun x => ⟨fun hx => hpR hx, fun hx => hpX.symm.subset (hRX hx)⟩]
    exact ⟨hodd, hK.three_le_length⟩
  · have huK : u ∈ K := by_contra fun huK => hu (hX.mem_of_adj hv huK huv.symm)
    exact (h.of_adj huK (hX.subset hv) (hN v) huv).imp (fun h => ⟨h.2, h.1, hv⟩)
      fun h => ⟨h.2, h.1, hv⟩
  · rintro (⟨huA, hl, -⟩ | ⟨huB, hr, -⟩)
    exacts [(hl.complete u huA).symm, (hr.complete u huB).symm]

/-- Let `K` be the strip region of a maximal staircase in a Berge graph. If the banister is odd,
some vertex is complete to `A ∪ B`, and `K` is larger than `A ∪ B`, then the graph admits a balanced
skew partition. -/
theorem admitsBalancedSkewPartition [Finite V] (h : IsStripRegion G A C B K) (hG : IsBerge G)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) (hodd : Odd (pathLength R₀))
    (hN : ∃ v, VertexComplete G v (A ∪ B)) (hne : K ≠ A ∪ B) :
    AdmitsBalancedSkewPartition G := by
  have hS := hK.stepConnected
  have hban := hK.isBanister
  obtain ⟨n, hn⟩ := hN
  -- An anticomponent `X` of the vertices complete to `A ∪ B` has a complete vertex `z` on the
  -- banister.
  obtain ⟨X, hX, hnX⟩ := exists_isComponent_mem Gᶜ {v | VertexComplete G v (A ∪ B)} hn
  obtain ⟨z, hz, hzX⟩ : ∃ z ∈ R₀, VertexComplete G z X := by
    rcases hK.exists_completeEdge_of_odd_banister hG hban hodd hX.connectedSet
      (fun z hz => hX.subset hz) with ⟨u, hu, -, -, -, huX, -⟩ | h | h | h
    exacts [⟨u, hu, huX⟩, ⟨a₀, hban.first_mem, h⟩, ⟨b₀, hban.last_mem, h⟩,
      absurd (h ▸ hK.three_le_length) (by decide)]
  have hzN := hban.not_vertexComplete hS.left_nonempty hS.right_nonempty hz
  have hzK := h.banister_notMem hK.toIsStaircase z hz
  have hABK : A ∪ B ⊆ K := Set.subset_union_left.trans h.strip_subset
  have hNK : ∀ v, VertexComplete G v (A ∪ B) → v ∉ K := fun v hv hvK =>
    (h.isComponent.subset hvK).2.2 hv
  have hzout : z ∉ X ∪ ({v | VertexComplete G v (A ∪ B)} \ X ∪ (A ∪ B)) := by
    rintro (hz | hz | hz)
    exacts [hzN (hX.subset hz), hzN hz.1, hzK (hABK hz)]
  refine balancedSkewPartition_of_cutset hG (X := X)
    (Y := {v | VertexComplete G v (A ∪ B)} \ X ∪ (A ∪ B)) (F := K \ (A ∪ B)) ⟨n, hnX⟩
    (hS.left_nonempty.mono fun a ha => Or.inr (Or.inl ha))
    (Set.nonempty_of_ssubset (hABK.ssubset_of_ne hne.symm))
    (Set.disjoint_left.mpr fun v hv hvF => hNK v (hX.subset hv) hvF.1)
    (Set.disjoint_left.mpr fun v hv hvF => hv.elim (fun hv => hNK v hv.1 hvF.1) hvF.2)
    ⟨z, fun hz => hz.elim hzout fun hz => hzK hz.1⟩ ?_ ?_ (Or.inr (Or.inl ⟨z, hzout, Or.inl hzX⟩))
  · rintro x hx y (⟨hy, hyX⟩ | hy)
    · exact by_contra fun hxy => hyX (hX.mem_of_adj hx hy ⟨fun he => hyX (he ▸ hx), hxy⟩)
    · exact hX.subset hx y hy
  · intro f hf v hfv
    by_cases hvN : VertexComplete G v (A ∪ B)
    · by_cases hvX : v ∈ X
      exacts [Or.inl (Or.inl hvX), Or.inl (Or.inr (Or.inl ⟨hvN, hvX⟩))]
    by_cases hvAB : v ∈ A ∪ B
    · exact Or.inl (Or.inr (Or.inr hvAB))
    exact Or.inr ⟨by_contra fun hvK =>
      hf.2 ((h.of_adj hf.1 hvK hvN hfv).imp And.right And.right), hvAB⟩

/-- In a step-connected strip with empty middle, suppose every vertex outside `A ∪ B` is complete or
anticomplete to `A`. Then the vertices outside `A ∪ B` are the vertices complete to `A` and the
vertices outside `A` anticomplete to `A`. -/
private theorem notMem_iff_of_empty_middle (hS : StepConnected G A ∅ B)
    (hout : ∀ v ∉ A ∪ B, VertexComplete G v A ∨ VertexAnticomplete G v A) (v : V) :
    v ∉ A ∪ B ↔ VertexComplete G v A ∨ v ∉ A ∧ VertexAnticomplete G v A := by
  refine ⟨fun hv => (hout v hv).imp id fun h => ⟨fun hvA => hv (Or.inl hvA), h⟩, ?_⟩
  rintro (hv | ⟨hvA, hv⟩) hvAB
  · exact hS.swap.notMem_of_vertexComplete_right hv (Or.inl hvAB.symm)
  · obtain ⟨a, ha, hva⟩ := hS.swap.exists_adj_right_of_empty_middle (hvAB.resolve_left hvA)
    exact hv a ha hva

/-- Let `K` be the strip region of a staircase. If some vertex is complete to `A ∪ B` and
`K = A ∪ B`, then `(A, B)` is a proper homogeneous pair. -/
theorem isProperHomogeneousPair (h : IsStripRegion G A C B K)
    (hK : IsStaircase G A C B a₀ R₀ b₀) (hN : ∃ v, VertexComplete G v (A ∪ B))
    (hKAB : K = A ∪ B) : IsProperHomogeneousPair G A B := by
  subst hKAB
  have hS := hK.stepConnected
  have hban := hK.isBanister
  obtain rfl : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun c hc =>
    (h.strip_subset (Or.inr hc)).elim (hS.disjoint_left_middle.notMem_of_mem_right hc)
      (hS.disjoint_right_middle.notMem_of_mem_right hc)
  -- A vertex outside `A ∪ B` is a star, or complete to `A ∪ B`, or anticomplete to `A ∪ B`.
  have hout : ∀ v ∉ A ∪ B, (VertexComplete G v A ∨ VertexAnticomplete G v A) ∧
      (VertexComplete G v B ∨ VertexAnticomplete G v B) := by
    intro v hv
    by_cases hvN : VertexComplete G v (A ∪ B)
    · exact ⟨Or.inl fun x hx => hvN x (Or.inl hx), Or.inl fun x hx => hvN x (Or.inr hx)⟩
    by_cases hl : IsLeftStar G A ∅ B v
    · exact ⟨Or.inl hl.complete, Or.inr fun x hx => hl.anticomplete x (Or.inl hx)⟩
    by_cases hr : IsRightStar G A ∅ B v
    · exact ⟨Or.inr fun x hx => hr.anticomplete x (Or.inl hx), Or.inl hr.complete⟩
    have hanti : ∀ x ∈ A ∪ B, ¬ G.Adj v x := fun x hx hvx =>
      (h.of_adj hx hv hvN hvx.symm).elim (fun h => hl h.1) fun h => hr h.1
    exact ⟨Or.inr fun x hx => hanti x (Or.inl hx), Or.inr fun x hx => hanti x (Or.inr hx)⟩
  have hA := hban.isLeftStar
  have hB := hban.isRightStar
  obtain ⟨n, hn⟩ := hN
  obtain ⟨w, hw, -⟩ := (hban.isStarLink hS hK.three_le_length).exists_adj_left
  have hw' := hban.interior_anticomplete hw
  refine ⟨hS.disjoint_left_right, hS.left_nonempty, hS.right_nonempty,
    notMem_iff_of_empty_middle hS fun v hv => (hout v hv).1,
    Set.union_comm B A ▸ notMem_iff_of_empty_middle hS.swap
      fun v hv => (hout v (Set.union_comm B A ▸ hv)).2,
    ⟨n, fun x hx => hn x (Or.inl hx), fun x hx => hn x (Or.inr hx)⟩,
    ⟨a₀, hA.complete, fun x hx => hA.anticomplete x (Or.inl hx)⟩,
    ⟨b₀, fun x hx => hB.anticomplete x (Or.inl hx), hB.complete⟩,
    ⟨w, fun x hx => hw' (Or.inl (Or.inl hx)), fun x hx => hw' (Or.inl (Or.inr hx))⟩⟩

end IsStripRegion

end PaperLib.PerfectGraph
