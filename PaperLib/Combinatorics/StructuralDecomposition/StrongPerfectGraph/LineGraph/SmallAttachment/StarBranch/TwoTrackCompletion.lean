/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.StarBranch.CompletionData
import Mathlib.Tactic.TypeStar

/-!
# Two completions of different parity

This file treats the case where the branch-vertex `c` lies on the branch `q` and `p₁` sees one
vertex `s₁` of the clique at `c` but not another vertex `s₂`. Two paths from `s₁` and `s₂` to the
far end of the rung have the same parity, since `H` is bipartite. Completed through `F`, they give
two holes whose lengths differ by one.

## Main definitions

* `TwoTrackCompletion`: the data for two holes of different parity

## Main results

* `holes_of_two_tracks`: the two completions are holes of different parity
* `exists_twoTrackCompletion`: the data exist

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V}
  {c : Fin n} {q : List (Fin n)}

/-- The data for two holes of different parity. `Q` is the inner part of a path from the far rung
end `t` to `s₁`, with ends `y₀` and `y₁`. `S₁` runs from `s₁` to `t` and `S₂` from `s₂` to `t`, the
two have the same parity, and `S₂` is completed through `Q` and `s₁`. -/
structure TwoTrackCompletion (G : SimpleGraph V) (t s₁ s₂ : V)
    (S₁ S₂ Q : List V) (y₀ y₁ : V) : Prop where
  first : IsPathFrom G S₁ s₁ t
  second : IsPathFrom G S₂ s₂ t
  middle : IsPathFrom G Q y₀ y₁
  longer : IsPathFrom G (Q ++ [s₁]) y₀ s₁
  disj₁ : ∀ x ∈ S₁, x ∉ Q
  disj₂ : ∀ x ∈ S₂, x ∉ Q ++ [s₁]
  cross₁ : ∀ x ∈ S₁, ∀ y ∈ Q, (G.Adj x y ↔ (x = t ∧ y = y₀) ∨ (x = s₁ ∧ y = y₁))
  cross₂ : ∀ x ∈ S₂, ∀ y ∈ Q ++ [s₁],
    (G.Adj x y ↔ (x = t ∧ y = y₀) ∨ (x = s₂ ∧ y = s₁))
  len₁ : 4 ≤ S₁.length + Q.length
  len₂ : 4 ≤ S₂.length + (Q ++ [s₁]).length
  parity : S₁.length % 2 = S₂.length % 2

/-- The two completions of the path `Q` through the two tracks are holes whose lengths differ by
one. -/
theorem holes_of_two_tracks {t s₁ s₂ : V} {S₁ S₂ Q : List V} {y₀ y₁ : V}
    (hT : TwoTrackCompletion G t s₁ s₂ S₁ S₂ Q y₀ y₁) :
    ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧
      C.length % 2 ≠ D.length % 2 := by
  refine ⟨S₁ ++ Q, S₂ ++ (Q ++ [s₁]),
    glue_hole hT.first hT.middle hT.disj₁ hT.cross₁ hT.len₁,
    glue_hole hT.second hT.longer hT.disj₂ hT.cross₂ hT.len₂, ?_⟩
  have hp := hT.parity
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- In the context `StarBranchContext`, suppose `c` is on `q`, `R` is the rung of `q` from `r` to
`t`, and `r` is the vertex of `R` in the clique at `c`. If `p₁` is adjacent to `s₁` and not to `s₂`,
two other vertices of that clique, then there is a `TwoTrackCompletion`. -/
theorem exists_twoTrackCompletion
    (h : StarBranchContext G m J n H K φ N F P p₁ p₂ c q)
    (hcq : c ∈ q) (R : List V) (r t : V)
    (hR : IsPathFrom G R r t)
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    (hinter : N c ∩ {x : V | x ∈ R} = {r})
    (s₁ s₂ : V) (hs₁ : s₁ ∈ N c \ {r}) (hs₂ : s₂ ∈ N c \ {r})
    (ha : G.Adj p₁ s₁) (hna : ¬ G.Adj p₁ s₂) :
    ∃ (S₁ S₂ Q : List V) (y₀ y₁ : V),
      TwoTrackCompletion G t s₁ s₂ S₁ S₂ Q y₀ y₁ := by
  obtain ⟨S₁, S₂, Qm, y₀, y₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    exists_completion_data h hcq R r t hR hRset hinter s₁ s₂
      hs₁ hs₂ ha hna
  exact ⟨S₁, S₂, Qm, y₀, y₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end PaperLib.PerfectGraph
