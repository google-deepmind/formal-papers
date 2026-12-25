/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ComplementAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CrossOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EdgeClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenShape
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.FourCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.OddShape
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Square
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33

/-!
# Major vertices and saturation

Let `L(H)` be an appearance in a Berge graph `G` of a 3-connected graph `J`, and let `Y` be an
anticonnected set of major vertices. This file proves that the `Y`-complete vertices of `L(H)`
saturate `L(H)`, except when `J` is `K₃,₃` or `K₄` and one of five outcomes holds.

A minimal set `Y` for which this fails is an antipath. It splits the edges of `H` into three
classes, and the parity of the antipath decides which configurations are possible. Each of them
gives one of the outcomes.

## Main results

* `majorAttachmentOutcome_of_not_saturates`: the five outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {U V : Type*} {G : SimpleGraph V} {J : SimpleGraph U}

/-- If all tracks of a subdivision `H` of `J` have length one, then `H` is isomorphic to `J`. -/
private theorem nonempty_iso_of_length_one {W : Type*} {H : SimpleGraph W} {ι : U → W}
    {T : U → U → List W} (hS : IsSubdivisionWith J H ι T)
    (h1 : ∀ u v, J.Adj u v → pathLength (T u v) = 1) : Nonempty (J ≃g H) := by
  have hsurj : ι.Surjective := fun w => by
    obtain ⟨u, rfl⟩ | ⟨u, v, huv, hw⟩ := hS.cover w
    · exact ⟨u, rfl⟩
    · have h1 := h1 u v huv
      have h0 := List.length_pos_of_mem hw
      simp only [interior, List.length_dropLast, List.length_tail, pathLength] at h0 h1
      omega
  refine ⟨⟨Equiv.ofBijective ι ⟨hS.inj, hsurj⟩, fun {u v} => ⟨hS.adj_of_adj_branchVertices, ?_⟩⟩⟩
  intro huv
  have := (hS.toSubdivWitness.startEdge_mem_incidenceSet huv).1
  rwa [hS.toSubdivWitness.startEdge_eq_of_length_one huv (h1 u v huv)] at this

/-- If `J` is `K₃,₃` and all tracks have length one, then the line graph of `H` is degenerate. -/
private theorem degenerateAppearance_of_k33 {W : Type*} {H : SimpleGraph W} {ι : U → W}
    {T : U → U → List W} (hS : IsSubdivisionWith J H ι T)
    (g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J)
    (h1 : ∀ i j, pathLength (T (g (Sum.inl i)) (g (Sum.inr j))) = 1) :
    DegenerateAppearance J H := by
  obtain ⟨e⟩ := nonempty_iso_of_length_one hS fun u v huv => by
    obtain ⟨u, rfl⟩ := g.surjective u
    obtain ⟨v, rfl⟩ := g.surjective v
    rcases u with i | i <;> rcases v with j | j <;> simp [g.map_adj_iff] at huv
    · exact h1 i j
    · exact (hS.toSubdivWitness.pathLength_track_comm (g.map_adj_iff.mpr (by simp))).trans (h1 j i)
  refine Or.inr ⟨fun ⟨g'⟩ => ?_, ⟨g.symm⟩, ⟨e.symm.trans g.symm⟩⟩
  simpa using Nat.card_congr (g.trans g').toEquiv

/-- Let `G` be Berge, let `L(H)` be an appearance in `G` of a 3-connected graph `J`, and let `Y` be
an anticonnected set of major vertices. Suppose that the `Y`-complete vertices of `L(H)` do not
saturate `L(H)`. Then one of the following holds.

* `J` is `K₃,₃` or `K₄`, and `G` has an overshadowed appearance of `J`.
* `J` is `K₃,₃` or `K₄`, `L(H)` is degenerate, and `Gᶜ` has an overshadowed appearance of `J`.
* `J` is `K₃,₃`, `L(H)` is degenerate, and some `J`-enlargement appears in `Gᶜ`.
* `J` is `K₄`, and `H` has six vertices.
* `J` is `K₄`, `L(H)` is degenerate, and two nonadjacent vertices of `Y` have the neighbours
  described in `FourCyclePair`.

This is statement 6.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem majorAttachmentOutcome_of_not_saturates [Finite U] [Finite V] {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K) {Y : Set V}
    (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hnotsat : ¬ SaturatesLineGraph H (edgePreimage φ {v | VertexComplete G v Y})) :
    ((Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
        Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) ∧ HasOvershadowedAppearance G J) ∨
    ((Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
        Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) ∧
      DegenerateAppearance J H ∧ HasOvershadowedAppearance Gᶜ J) ∨
    (Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧ DegenerateAppearance J H ∧
      ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧ Appears Gᶜ J') ∨
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ n = 6) ∨
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateAppearance J H ∧
      ∃ y ∈ Y, ∃ y' ∈ Y, ¬ G.Adj y y' ∧ FourCyclePair φ y y') := by
  obtain ⟨⟨ι, T, hS⟩, hbip⟩ := hsub
  obtain ⟨Q, y₁, y₂, h, hQY⟩ := exists_majorAntipath hG hJ hS hbip hYanti hYmajor hnotsat
  -- a long odd track gives the first outcome, since `y₁` is major
  have hlong : ∀ u v, J.Adj u v → pathLength (T u v) % 2 = 1 → pathLength (T u v) ≠ 1 →
      HasOvershadowedAppearance G J := fun u v huv hodd hne =>
    ⟨n, H, K, φ, ⟨⟨⟨ι, T, hS⟩, hbip⟩, ⟨φ⟩⟩, T u v, ι u, ι v, y₁,
      isBranch_of_isSubdivisionWith hJ.three_le_ncard_neighborSet hS huv, hS.track u v huv,
      Nat.odd_iff.mpr hodd, by omega,
      (h.major y₁ (List.mem_of_mem_head? h.antipath.head?_eq)).2 _
        (h.edgeClasses.mem_branchVertices u),
      (h.major y₁ (List.mem_of_mem_head? h.antipath.head?_eq)).2 _
        (h.edgeClasses.mem_branchVertices v)⟩
  -- a square of tracks of length one gives one of the last two outcomes
  have hsquare : HasPlainSquare T (completeEdges φ {y | y ∈ Q}) →
      (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ n = 6) ∨
      (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateAppearance J H ∧
        ∃ y ∈ Y, ∃ y' ∈ Y, ¬ G.Adj y y' ∧ FourCyclePair φ y y') := by
    rintro ⟨a, b, c, d, sq, hD⟩
    have h4 := sq.nonempty_iso_top hJ
    have : Nat.card (Fin n) = 6 ∨ ∃ y ∈ Q, ∃ y' ∈ Q, ¬ G.Adj y y' ∧ FourCyclePair φ y y' :=
      hD.elim (fun hD => Or.inl (sq.card_eq_six hJ hS hD.1 hD.2)) fun hD =>
        h.card_or_fourCyclePair sq fun u v => sq.disjoint_of_length_ne_one hS.toSubdivWitness hD
    rcases this with h6 | ⟨y, hy, y', hy', hyy⟩
    · exact Or.inl ⟨h4, by simpa using h6⟩
    · exact Or.inr ⟨h4, sq.degenerateAppearance hJ hS, y, hQY y hy, y', hQY y' hy', hyy⟩
  rcases Nat.mod_two_eq_zero_or_one (pathLength Q) with hQ | hQ
  · rcases (h.evenClasses (Nat.even_iff.mpr hQ)).shape with
      hsq | ⟨h4, u, v, huv, hodd, hne⟩ | ⟨a, b, c, d, hc⟩ | ⟨g, hg⟩
    · exact Or.inr (Or.inr (Or.inr (hsquare hsq)))
    · exact Or.inl ⟨Or.inr h4, hlong u v huv hodd hne⟩
    · exact Or.inr (Or.inl ⟨Or.inr (hc.nonempty_iso_top hJ), hc.degenerateAppearance hJ hS,
        h.hasOvershadowedAppearance_compl_of_k4Cross hQ hc⟩)
    · by_cases h1 : pathLength (T (g (Sum.inl 2)) (g (Sum.inr 2))) = 1
      · have hg1 : ∀ i j, pathLength (T (g (Sum.inl i)) (g (Sum.inr j))) = 1 := fun i j => by
          by_cases hij : i = 2 ∧ j = 2
          · rw [hij.1, hij.2, h1]
          · exact hg.length_eq_one i j hij
        exact Or.inr (Or.inl ⟨Or.inl ⟨g.symm⟩, degenerateAppearance_of_k33 hS g hg1,
          h.hasOvershadowedAppearance_compl_of_k33Cross hQ hg hg1⟩)
      · exact Or.inl ⟨Or.inl ⟨g.symm⟩, hlong _ _ (g.map_adj_iff.mpr (by simp)) hg.length_odd h1⟩
  · rcases (h.oddClasses (Nat.odd_iff.mpr hQ)).shape with hsq | ⟨g, hg⟩
    · exact Or.inr (Or.inr (Or.inr (hsquare hsq)))
    · refine Or.inr (Or.inr (Or.inl ⟨⟨g.symm⟩, degenerateAppearance_of_k33 hS g fun i j =>
        (hg i j).1, 6, _, ?_, h.appears_compl_of_k33 hQ (r := ι ∘ g ∘ Sum.inl)
          (c := ι ∘ g ∘ Sum.inr) ?_ ?_⟩))
      · refine IsSubdivision.isJEnlargement_of_lt ((isSubdivision_self k33Model).of_iso_base
          (k33ModelIso.symm.trans g)) (lt_of_le_of_ne le_sup_left fun h' => ?_)
          ((k33ModelIso.isVertexConnected_iff.mpr k33_three_connected).mono le_sup_left)
        exact absurd (h' ▸ Or.inr (by simp [SimpleGraph.edge_adj]) : k33Model.Adj 2 1) (by decide)
      · rw [show Sum.elim _ _ = ι ∘ g by ext (i | i) <;> rfl]
        exact hS.inj.comp g.injective
      · intro i j
        have := (hg i j).2
        have hh := hS.toSubdivWitness.startEdge_eq_of_length_one this.1 (hg i j).1
        exact hh ▸ this.2

end PaperLib.PerfectGraph
