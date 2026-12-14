/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import Mathlib.Tactic.TypeStar

/-!
# The outcomes of the major attachment theorem

This file names the disjunction of the five special outcomes of the major attachment theorem, so
that each step of its proof can end with it. It also shows that the outcome is monotone in `Y`,
which justifies taking `Y` minimal.

## Main definitions

* `MajorAttachmentOutcome`: the five outcomes of the major attachment theorem

## Main results

* `majorAttachmentOutcome_mono`: the outcome passes to larger sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The five special outcomes of the major attachment theorem. Either `J` is `K₃,₃` or `K₄` and `G`
has an overshadowed appearance of `J`, or `J` is `K₃,₃` or `K₄`, `L(H)` is degenerate and `Gᶜ` has
an overshadowed appearance of `J`, or `J` is `K₃,₃`, `L(H)` is degenerate and some `J`-enlargement
appears in `Gᶜ`, or `J` is `K₄` and `H` has six vertices, or `J` is `K₄`, `L(H)` is degenerate, and
two nonadjacent vertices of `Y` have the stated attachments. -/
@[expose] def MajorAttachmentOutcome {V : Type*} (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V) : Prop :=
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
          ({a, b, c, d, p, s} : Set (Sym2 (Fin n))))

/-- `MajorAttachmentOutcome` is monotone in `Y`. Only the last outcome mentions `Y`, through a pair
of nonadjacent vertices of `Y`. -/
theorem majorAttachmentOutcome_mono {V : Type*} (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y₀ Y : Set V) (hsub : Y₀ ⊆ Y)
    (h : MajorAttachmentOutcome G m J n H K φ Y₀) : MajorAttachmentOutcome G m J n H K φ Y := by
  rcases h with h | h | h | h | ⟨hJ, hdeg, y, hy, y', hy', hrest⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hJ, hdeg, y, hsub hy, y', hsub hy', hrest⟩)))

end PaperLib.PerfectGraph
