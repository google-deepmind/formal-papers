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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.CrossedPairExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.LeftStarBanister.MajorOrBanister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.AdjacentStars
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.CompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.MaximalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets

/-!
# A 2-breaker gives a balanced skew partition

If a Berge graph with no appearance of `K₄`, no even prism and no 1-breaker has a 2-breaker, then it
admits a balanced skew partition.

Let `Q` be the set of a 2-breaker, chosen maximal, and let `X` be the set of vertices complete to
`Q`. Let `F` be the component that contains `a₀` of the graph without `Q`, `X` and `C`. If `F` had a
neighbour in `B ∪ C`, then by statement 12.3 it would contain a major vertex or a banister. A major
vertex is in `Q ∪ X`, and every banister meets `X`, so this is impossible. Hence all neighbours of
`F` are in `Q ∪ X`. The set `X` contains a vertex of `B`, which has no neighbour in `F`. So `Q ∪ X`
is the cutset of a loose skew partition, and there is a balanced one.

## Main results

* `balancedSkewPartition_of_twoBreaker`: a 2-breaker gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.4)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every banister for the strip contains a vertex complete to `Q`. If it has length one, then its
ends are adjacent stars. Otherwise the Roussel–Rubio lemma applies to `Q` and the banister. -/
private theorem exists_vertexComplete_of_isBanister [Finite V] {A C B : Set V}
    {a₀ b₀ : V} {R₀ : List V} {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    {u v : V} {R : List V} (hban : IsBanister G A C B u R v) :
    ∃ w ∈ R, VertexComplete G w Q := by
  obtain ⟨huR, hvR⟩ := hban.isPathFrom.ends_mem
  have hodd := (odd_rungs_and_odd_banister G h.isBerge h.not_isEvenPrism A C B
    h.stepConnected u v R hban).2
  rcases h.toMaximalStaircase.exists_completeEdge_of_odd_banister h.isBerge hban hodd
      h.anticonnectedSet
      (fun z hz x hx => (h.vertexComplete_of_mem_end_classes x hx z hz).symm) with
    ⟨x, hx, -, -, -, hxQ, -⟩ | huQ | hvQ | hone
  · exact ⟨x, hx, hxQ⟩
  · exact ⟨u, huR, huQ⟩
  · exact ⟨v, hvR, hvQ⟩
  · exact (h.vertexComplete_or_of_adj_stars (hban.isPathFrom.adj_ends_iff.mpr hone)
      hban.isLeftStar hban.isRightStar).elim (fun huQ => ⟨u, huR, huQ⟩) fun hvQ => ⟨v, hvR, hvQ⟩

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. If `G` has a
2-breaker, then `G` admits a balanced skew partition. This is statement 12.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_twoBreaker [Finite V] (G : SimpleGraph V) (hG : OneBreakerFree G)
    (h2breaker : ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
      IsTwoBreaker G A C B a₀ R₀ b₀ Q) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨A, C, B, a₀, R₀, b₀, Q, h⟩ := exists_twoBreakerSetup G hG h2breaker
  have hban := h.isBanister
  have hl := hban.isLeftStar
  have hr := hban.isRightStar
  have hAB := h.vertexComplete_of_mem_end_classes
  obtain ⟨b, hb⟩ := h.stepConnected.right_nonempty
  obtain ⟨ha₀, hb₀⟩ := hban.isPathFrom.ends_mem
  have hQne : Q.Nonempty := by
    by_contra! hQ
    exact h.not_vertexComplete_a₀ (hQ ▸ fun _ h => h.elim)
  obtain ⟨F, hF, ha₀F⟩ := exists_isComponent_mem G {v | v ∉ Q ∧ ¬ VertexComplete G v Q ∧ v ∉ C}
    (show a₀ ∈ _ from ⟨fun h' => h.notMem a₀ h' (Or.inl ha₀),
      h.not_vertexComplete_a₀,
      fun h => hl.notMem (Or.inr h)⟩)
  have hFS : ∀ f ∈ F, f ∉ A ∪ B ∪ C := fun f hf hfS =>
    hfS.elim (fun hfAB => (hF.subset hf).2.1 (hAB f hfAB)) (hF.subset hf).2.2
  -- By statement 12.3 the set `F` has no neighbour in `B ∪ C`.
  have hno : ∀ f ∈ F, ∀ y ∈ B ∪ C, ¬ G.Adj f y := by
    intro f hf y hy hfy
    rcases major_or_banister_of_leftStar hG h.toMaximalStaircase hFS
      hF.connectedSet ⟨a₀, ha₀F, hl⟩ ⟨f, hf, y, hy, hfy⟩ with ⟨v, hv, hmaj⟩ | ⟨u, v, R, hR, hRban⟩
    · exact (h.mem_or_vertexComplete_of_major hmaj).elim (hF.subset hv).1 (hF.subset hv).2.1
    · obtain ⟨w, hw, hwQ⟩ := exists_vertexComplete_of_isBanister h hRban
      exact (hF.subset (hR w hw)).2.1 hwQ
  refine balancedSkewPartition_of_cutset hG.isBerge (X := Q) (Y := {v | VertexComplete G v Q}) hQne
    ⟨b, hAB b (Or.inr hb)⟩ ⟨a₀, ha₀F⟩ (Set.disjoint_left.mpr fun v hv hvF => (hF.subset hvF).1 hv)
    (Set.disjoint_left.mpr fun v hv hvF => (hF.subset hvF).2.1 hv) ⟨b₀, ?_⟩
    (fun q hq v hv => (hv q hq).symm) (fun f hf v hfv => ?_)
    (Or.inl ⟨b, Or.inr (hAB b (Or.inr hb)), fun f hf hbf => hno f hf b (Or.inl hb) hbf.symm⟩)
  · rintro ((hbQ | hbQ) | hbF)
    exacts [h.notMem b₀ hbQ (Or.inl hb₀), h.not_vertexComplete_b₀ hbQ,
      hno b₀ hbF b (Or.inl hb) (hr.complete b hb)]
  · by_contra hv
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hv
    exact hv.2 (hF.mem_of_adj hf ⟨hv.1.1, hv.1.2, fun hvC => hno f hf v (Or.inr hvC) hfv⟩ hfv)

end PaperLib.PerfectGraph
