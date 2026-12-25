/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.AntipathContradiction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.MixedNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import Mathlib.Tactic.TypeStar

/-!
# No anticonnected set between the stars

Let `F` be a connected set outside a step-connected strip with no edges to it. There is no
anticonnected set `Q` outside the strip and `F` with these properties: some right-star sees `F` and
misses part of `Q`, some vertex of `B` misses part of `Q`, some left-star seeing `F` is complete to
`Q`, every vertex of `Q` sees both `F` and the strip, and no vertex of `Q` is a left-star. The proof
takes a shortest antipath in `Q` and uses a balanced pair to reach a contradiction.

## Main results

* `no_anticonnected_set_between_stars`: no such set exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.4)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `F` link the left-star `a₀` to the right-star `b₀`, and let every vertex of `X` see `F`. If
some vertex `b₁` of the strip is complete to `X` and to `b₀`, then the strip and `X ∪ {b₀}` form a
balanced pair. The vertex `b₁` shows that `F` and `X ∪ {b₀}` form one, and this transfers from `F`
to the strip because `F` is connected. -/
private theorem isBalanced_strip_insert [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A C B F X : Set V} {a₀ b₀ b₁ : V} (hF : IsStarLink G A C B F a₀ b₀)
    (hXF : ∀ x ∈ X, ∃ f ∈ F, G.Adj x f) (hb₁ : b₁ ∈ A ∪ B ∪ C) (hb₁X : VertexComplete G b₁ X)
    (hb₁b₀ : G.Adj b₁ b₀) : IsBalanced G (A ∪ B ∪ C) (insert b₀ X) := by
  refine (balanced_transfer G hG F _ (balanced_of_complete_anticomplete_vertex G hG F _ b₁
    ?_ fun f hf h => hF.anticomplete hf hb₁ h.symm) (A ∪ B ∪ C)
    ?_).1 hF.connectedSet ?_ hF.anticomplete
  · rintro x (rfl | hx)
    exacts [hb₁b₀, hb₁X x hx]
  · rintro x hxS (hx | rfl | hx)
    · exact hF.notMem x hx hxS
    · exact hF.isRightStar.notMem hxS
    · obtain ⟨f, hf, hxf⟩ := hXF x hx
      exact hF.anticomplete hf hxS hxf.symm
  · rintro x (rfl | hx)
    exacts [hF.exists_adj_right, hXF x hx]

/-- Let `G` be Berge with no appearance of `K₄` and no even prism. Let `F` be a connected set
outside a step-connected strip `(A, C, B)` and anticomplete to it, and let `F` link a left-star `a₀`
to a right-star `b₀`. Then there is no anticonnected set `Q` outside the strip such that `b₀` and
some vertex of `B` each have a nonneighbour in `Q`, `a₀` is complete to `Q`, every vertex of `Q` has
a neighbour in `F` and a neighbour in the strip, and no vertex of `Q` is a left-star. This is
statement 11.4 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem no_anticonnected_set_between_stars [Finite V] {G : SimpleGraph V} (hG : EvenPrismFree G)
    {A C B F : Set V} {a₀ b₀ : V} (hF : IsStarLink G A C B F a₀ b₀) {Q : Set V}
    (hQ : AnticonnectedSet G Q) (hQS : ∀ q ∈ Q, q ∉ A ∪ B ∪ C) (hb₀Q : ∃ q ∈ Q, ¬ G.Adj b₀ q)
    (hBQ : ∃ b ∈ B, ∃ q ∈ Q, ¬ G.Adj b q) (ha₀Q : VertexComplete G a₀ Q)
    (hQF : ∀ q ∈ Q, ∃ f ∈ F, G.Adj q f) (hQnbr : ∀ q ∈ Q, ∃ w ∈ A ∪ B ∪ C, G.Adj q w)
    (hQL : ∀ q ∈ Q, ¬ IsLeftStar G A C B q) :
    False := by
  obtain ⟨R₀, hban, hR₀F⟩ := hF.exists_isBanister
  have hQnF : ∀ q ∈ Q, q ∉ F := fun q hq =>
    let ⟨_, hw, hqw⟩ := hQnbr q hq
    notMem_of_adj_strip hF.anticomplete hw hqw
  -- A shortest antipath in `Q` from a vertex missed by `b₀` to a vertex missed by part of `B`.
  obtain ⟨b, hb, q, hq, hbq⟩ := hBQ
  obtain ⟨qs, q₁, qn, hqs, hqsQ, hb₀q, hBq⟩ := hQ.exists_path_between (G := Gᶜ)
    (L := fun x => ¬ G.Adj b₀ x) (R := fun x => ∃ b ∈ B, ¬ G.Adj b x) hb₀Q ⟨q, hq, b, hb, hbq⟩
  obtain ⟨hq₁, hqn⟩ := hqs.ends_mem
  have hqnQ := hqsQ qn hqn
  obtain ⟨b', hb', hb'qn⟩ := (hBq qn hqn).mpr rfl
  -- The last vertex of the antipath sees one right end of a step and misses the other.
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hqnb₁, hqnb₂⟩ :=
    hF.stepConnected.exists_step_right (p := G.Adj qn)
      (hF.exists_adj_right_of_not_isLeftStar hG.isBerge
        (noNondegenerateK4Appearance_of_not_appears hG.not_appears)
        (hQF qn hqnQ) (hQnbr qn hqnQ) (hQL qn hqnQ))
      ⟨b', hb', fun h => hb'qn h.symm⟩
  have hb₁B := hstep.rung₁.right_mem
  have hb₂q : ∀ x ∈ qs, (¬ G.Adj b₂ x ↔ x = qn) := fun x hx =>
    ⟨fun h => (hBq x hx).mp ⟨b₂, hstep.rung₂.right_mem, h⟩, fun h h' => hqnb₂ (h ▸ h'.symm)⟩
  have hb₁q : ∀ x ∈ qs, G.Adj b₁ x := fun x hx => by_contra fun h =>
    h ((hBq x hx).mp ⟨b₁, hb₁B, h⟩ ▸ hqnb₁.symm)
  have hlen2 : 2 ≤ qs.length := hqs.two_le_length_of_ends_ne fun he =>
    false_of_mixed_step_neighbour hG hF hban hR₀F hstep (hQS qn hqnQ) (hQnF qn hqnQ)
      (hQF qn hqnQ) (ha₀Q qn hqnQ) hqnb₁.symm (he ▸ (hb₀q q₁ hq₁).mpr rfl) fun h => hqnb₂ h.symm
  have hqsR₀ : ∀ x ∈ qs, x ∉ R₀ := by
    intro x hx hxR
    rcases hban.isPathFrom.mem_ends_or_mem_of_interior_subset hR₀F hxR with rfl | rfl | hxF
    · exact hQL x (hqsQ x hx) hban.isLeftStar
    · -- Then `b₀ = q₁`, and `b₀` misses the second vertex of the antipath too.
      obtain rfl := (hb₀q x hx).mp G.irrefl
      have h2 := hqs.adj_second hlen2
      exact h2.ne' ((hb₀q _ (List.getElem_mem _)).mp h2.2)
    · exact hQnF x (hqsQ x hx) hxF
  have hodd := odd_rungs_and_odd_banister G hG.isBerge hG.not_isEvenPrism A C B
    hF.stepConnected a₀ b₀ R₀ hban
  exact false_of_minimal_antipath_balanced hG.isBerge hban hstep (hodd.1 a₂ R₂ b₂ hstep.rung₂) hqs
    hlen2 (fun x hx => hQS x (hqsQ x hx)) hqsR₀ (fun x hx => ha₀Q x (hqsQ x hx)) hb₁q hb₀q hb₂q
    (isBalanced_strip_insert hG.isBerge hF (fun x hx => hQF x (hqsQ x hx)) (Or.inl (Or.inr hb₁B))
      hb₁q (hban.isRightStar.complete b₁ hb₁B).symm)

end PaperLib.PerfectGraph
