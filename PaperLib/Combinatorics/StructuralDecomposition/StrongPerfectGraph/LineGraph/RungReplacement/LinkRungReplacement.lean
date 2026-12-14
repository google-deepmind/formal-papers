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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.LinkSizeReduction
import Mathlib.Tactic.TypeStar

/-!
# Replacing a rung by a link

This file treats the case of the link argument where the small attachment theorem returns a rung
replacement. Replacing the rung gives a new appearance, and the result follows by induction on the
size of the link.

## Main results

* `enlargement_or_balancedSkewPartition_of_link_rung_replacement`: a rung replacement from a link
  gives the outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Suppose the minimal link `F` contains a path that can replace the rung of some branch, as given
by the small attachment theorem, and the result holds for all smaller links. Then some
`J`-enlargement has a nondegenerate appearance in `G` or `G` admits a balanced skew partition. -/
theorem enlargement_or_balancedSkewPartition_of_link_rung_replacement {V U : Type*} [Finite V]
    [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3) (n : ℕ)
    (ih : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V) (φ : H.lineGraph ≃g G.induce K),
      IsAppearance G J H K →
      ∀ (B : List (Fin m)) (c₁ c₂ : Fin m), IsBranch H B → IsTrackFrom H B c₁ c₂ →
        Odd (trackLength B) → 3 ≤ trackLength B →
      ∀ (Y : Set V), Y.Nonempty → AnticonnectedSet G Y →
        (∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) →
        (∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
          (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y) →
      ∀ (X X₀ X₁ Rset S T F : Set V),
        X = {x : V | VertexComplete G x Y} →
        Rset = {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
          e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)} →
        X₀ = X \ K →
        X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂) →
        S = Rset \ X₁ →
        T = (K \ Rset) \ X₁ →
        F.ncard ≤ n → ConnectedSet G F → (∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y) →
        (∃ s ∈ S, ∃ f ∈ F, G.Adj s f) → (∃ t ∈ T, ∃ f ∈ F, G.Adj t f) →
        ((∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
            ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
              IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') ∨
          AdmitsBalancedSkewPartition G))
    (m : ℕ) (H : SimpleGraph (Fin m)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List (Fin m)) (c₁ c₂ : Fin m)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (Y : Set V) (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y)
    (hYmax : ∀ Y' : Set V, Y ⊆ Y' → AnticonnectedSet G Y' →
      (∀ y ∈ Y', IsDominantFor G (vertexStar G H K φ c₁) (vertexStar G H K φ c₂) y) → Y' = Y)
    (X X₀ X₁ Rset S T : Set V)
    (hX : X = {x : V | VertexComplete G x Y})
    (hRset : Rset = {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hX₀ : X₀ = X \ K)
    (hX₁ : X₁ = X ∩ (vertexStar G H K φ c₁ ∪ vertexStar G H K φ c₂))
    (hS : S = Rset \ X₁) (hT : T = (K \ Rset) \ X₁)
    (F : Set V) (hFcard : F.ncard ≤ n + 1) (hFconn : ConnectedSet G F)
    (hFdisj : ∀ x ∈ F, x ∉ X₀ ∪ X₁ ∪ Y) (hFK : ∀ x ∈ F, x ∉ K)
    (hSF : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f) (hTF : ∃ t ∈ T, ∃ f ∈ F, G.Adj t f)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ConnectedSet G F' →
      (∀ x ∈ F', x ∉ X₀ ∪ X₁ ∪ Y) → (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) →
      (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) → False)
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hPF : ∀ x ∈ P, x ∈ F)
    (b₁ b₂ : Fin m) (q : List (Fin m)) (R : List V) (r₁ r₂ : V)
    (hb₁ : b₁ ∈ branchVertices H) (hb₂ : b₂ ∈ branchVertices H)
    (hq : IsBranch H q) (hqf : IsTrackFrom H q b₁ b₂)
    (hR : IsPathList G R)
    (hRs : {x : V | x ∈ R} =
      {x : V | ∃ (e : Sym2 (Fin m)) (he : e ∈ H.edgeSet),
        e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (hr₁ : vertexStar G H K φ b₁ ∩ {x : V | x ∈ R} = {r₁})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ R} = {r₂})
    (hcases :
      ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
      ((∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \
              {r₂}) ∨
          (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
        (Even (pathLength P) ↔ Even (pathLength R))) ∨
      (p₁ = p₂ ∧
        (∀ x ∈ (vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
        (∀ y ∈ K, G.Adj p₁ y → y ∈ vertexStar G H K φ b₁ ∪ vertexStar G H K φ b₂ ∪ {z : V | z
            ∈ R}) ∧
        Even (pathLength R)) ∨
      (r₁ = r₂ ∧ (∀ x ∈ vertexStar G H K φ b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ vertexStar G H K φ b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ vertexStar G H K φ b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ vertexStar G H K φ b₂ \
              {r₂})) ∧
        Even (pathLength P))) :
    ((∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
        ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
          IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') ∨
      AdmitsBalancedSkewPartition G) := by
  classical
  by_cases hsmall : F.ncard ≤ n
  · exact ih m H K φ happ B c₁ c₂ hbranch hfrom hodd hlen Y hYne hYanti hYdom hYmax
      X X₀ X₁ Rset S T F hX hRset hX₀ hX₁ hS hT hsmall hFconn hFdisj hSF hTF
  · have hcard : F.ncard = n + 1 := by omega
    exact enlargement_or_balancedSkewPartition_of_exact_size_link
      G hG J hJ n ih m H K φ happ B c₁ c₂ hbranch hfrom hodd hlen Y hYne hYanti
        hYdom hYmax X X₀ X₁ Rset S T hX hRset hX₀ hX₁ hS hT F hcard hFconn hFdisj
        hFK hSF hTF hmin P p₁ p₂ hP hPF b₁ b₂ q R r₁ r₂ hb₁ hb₂ hq hqf hR hRs
        hr₁ hr₂ hcases

end PaperLib.PerfectGraph
