/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.EvenAntipathCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.MinimalAnticonnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.MinimalSetIsAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.OddAntipathCase
import Mathlib.Tactic.TypeStar

/-!
# Major attachments to a line graph

This file proves the major attachment theorem, the main result about major vertices of an appearance
of a line graph. If the common neighbours of an anticonnected set of major vertices do not saturate
the appearance, then one of five special outcomes holds. It is used when proving that a Berge graph
containing a large line graph decomposes.

## Main results

* `majorAttachmentOutcome_of_not_saturates`: the five outcomes for an anticonnected set of major
  vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `L(H)` be an appearance in `G` of a 3-connected graph `J`, and let `Y` be
an anticonnected set of major vertices. If the `Y`-complete vertices of `L(H)` do not saturate
`L(H)`, then `MajorAttachmentOutcome` holds.

See M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
Math. 164 (2006) 51–229. -/
theorem majorAttachmentOutcome_of_not_saturates [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hnotsat : ¬ SaturatesLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        VertexComplete G (↑(φ ⟨e, he⟩) : V) Y}) :
    ((Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
        Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) ∧
      (∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
          (φ' : H'.lineGraph ≃g G.induce K'),
        IsAppearance G J H' K' ∧ IsOvershadowedAppearance G H' K' φ')) ∨
    ((Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨
        Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))) ∧
      DegenerateAppearance J H ∧
      (∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
          (φ' : H'.lineGraph ≃g Gᶜ.induce K'),
        IsAppearance Gᶜ J H' K' ∧ IsOvershadowedAppearance Gᶜ H' K' φ')) ∨
    (Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      DegenerateAppearance J H ∧
      (∃ (m' : ℕ) (J' : SimpleGraph (Fin m')), IsJEnlargement J J' ∧ Appears Gᶜ J')) ∨
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ Fintype.card (Fin n) = 6) ∨
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateAppearance J H ∧
      ∃ y ∈ Y, ∃ y' ∈ Y, ¬ G.Adj y y' ∧
        ∃ (v₁ v₂ v₃ v₄ : Fin n) (a b c d p q r s : Sym2 (Fin n)),
          [v₁, v₂, v₃, v₄].Nodup ∧
          branchVertices H = ({v₁, v₂, v₃, v₄} : Set (Fin n)) ∧
          H.Adj v₁ v₂ ∧ H.Adj v₂ v₃ ∧ H.Adj v₃ v₄ ∧ H.Adj v₄ v₁ ∧
          a = s(v₁, v₂) ∧ b = s(v₂, v₃) ∧ c = s(v₃, v₄) ∧ d = s(v₄, v₁) ∧
          p ∈ incidentEdges H v₂ ∧ p ≠ a ∧ p ≠ b ∧
          q ∈ incidentEdges H v₃ ∧ q ≠ b ∧ q ≠ c ∧
          r ∈ incidentEdges H v₄ ∧ r ≠ c ∧ r ≠ d ∧
          s ∈ incidentEdges H v₁ ∧ s ≠ d ∧ s ≠ a ∧
          ({a, b, d, q, r} : Set (Sym2 (Fin n))) ⊆
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj y (↑(φ ⟨e, he⟩) : V)} ∧
          {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj y (↑(φ ⟨e, he⟩) : V)} ⊆
            ({a, b, c, d, q, r} : Set (Sym2 (Fin n))) ∧
          ({b, c, d, p, s} : Set (Sym2 (Fin n))) ⊆
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj y' (↑(φ ⟨e, he⟩) : V)} ∧
          {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj y' (↑(φ ⟨e, he⟩) : V)} ⊆
            ({a, b, c, d, p, s} : Set (Sym2 (Fin n)))) := by
  classical
  have := Fintype.ofFinite V
  -- Replace `Y` by a minimal anticonnected subset whose common neighbours do not saturate `L(H)`.
  obtain ⟨Y₀, hY₀sub, hY₀anti, hY₀notsat, hY₀min⟩ :=
    exists_minimal_anticonnected_nonsaturating G H K φ Y hYanti hnotsat
  have hY₀major : ∀ y ∈ Y₀, MajorForLineGraph G H K φ y := fun y hy => hYmajor y (hY₀sub hy)
  -- This set is the vertex set of an antipath with distinct ends `y₁` and `y₂`.
  obtain ⟨y₁, y₂, Q, hQ, hQY, hyne⟩ :=
    exists_antipath_of_minimal_major_set G H K φ Y₀ hY₀anti hY₀major hY₀notsat hY₀min
  -- There are two cases, as `Q` is odd or even.
  have hres : MajorAttachmentOutcome G m J n H K φ Y₀ := by
    rcases Nat.even_or_odd (pathLength Q) with he | ho
    · exact majorAttachmentOutcome_of_even_antipath G hG m J hJ n H K hsub φ Y₀ hY₀anti hY₀major
        hY₀notsat hY₀min
        y₁ y₂ Q hQ hQY hyne he
    · exact majorAttachmentOutcome_of_odd_antipath G hG m J hJ n H K hsub φ Y₀ hY₀anti hY₀major
        hY₀notsat hY₀min
        y₁ y₂ Q hQ hQY hyne ho
  -- The conclusion is monotone in `Y`, so it transports from `Y₀` back to `Y`.
  exact majorAttachmentOutcome_mono G m J n H K φ Y₀ Y hY₀sub hres

end PaperLib.PerfectGraph
