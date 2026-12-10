/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.NondegenerateChoices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.MajorOrEnlargement
import Mathlib.Tactic.TypeStar

/-!
# No vertex of the set saturates a choice of rungs

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Suppose no
`J`-enlargement has a nondegenerate appearance in `G`, and if `J` is `K₄`, suppose the system is
nondegenerate and no appearance of `J` is overshadowed. Let `F` be a set outside the system with no
vertex major for it. This file shows that for every choice of rungs forming `L(H)`, the neighbours
of no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J` is `K₄`. The first part
follows from the saturation theorem for strip systems, since a vertex whose neighbours saturate one
choice of rungs would be major. The second part follows from the result on choices of rungs in a
nondegenerate system. This is the first fact used in the proof of the attachment theorem for strip
systems.

## Main results

* `no_saturated_choice_of_no_major`: no saturated choice and no degenerate choice

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose
no `J`-enlargement has a nondegenerate appearance in `G`. If `J` is isomorphic to `K₄`, suppose the
system is nondegenerate and no appearance of `J` in `G` is overshadowed. Let `F` be a set outside
the system with no vertex major for it, and let a choice of rungs `R` form `L(H)` through `φ`. Then
for every `y ∈ F`, the set of edges of `H` whose images are adjacent to `y` does not saturate
`L(H)`. Also, if `J` is isomorphic to `K₄`, the appearance given by `H` is nondegenerate. -/
theorem no_saturated_choice_of_no_major {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ : H.lineGraph ≃g G.induce K'),
          IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' φ)
    (F : Set V) (hF : F ⊆ (stripSystemVertices J S)ᶜ)
    (hFmajor : ∀ f ∈ F, ¬ MajorForStripSystem G J S N f)
    (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K)
    (hK : K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v})
    (hforms : FormsLineGraph G J S N R H) :
    (∀ y ∈ F, ¬ SaturatesLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H) := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  constructor
  · intro y hy hsat
    have hy' : y ∉ stripSystemVertices J S := hF hy
    rcases saturatesStripSystem_or_enlargement_or_overshadowed G hG J hJ S N hSN
        (fun h => (hK₄ h).1) y hy' (G.neighborSet y) rfl
        ⟨n, H, R, K, φ, hK, hforms, hsat⟩ with h1 | h2 | h3
    · refine hFmajor y hy ⟨hy', ?_⟩
      intro u
      have hset :
          {v : U | J.Adj u v ∧
              ¬ (stripSystemNuv S N u v ⊆
                    G.neighborSet y ∩ stripSystemVertices J S)}
            = {v : U | J.Adj u v ∧ ¬ (stripSystemNuv S N u v ⊆ G.neighborSet y)} := by
        ext v
        constructor
        · rintro ⟨hadj, hnot⟩
          refine ⟨hadj, fun hsub => hnot ?_⟩
          exact Set.subset_inter hsub (fun x hx =>
            strip_subset_vertices hadj
              (stripSystemNuv_subset_strip hx))
        · rintro ⟨hadj, hnot⟩
          exact ⟨hadj, fun hsub => hnot (hsub.trans Set.inter_subset_left)⟩
      rw [hset]
      exact h1 u
    · exact hnoenl h2
    · exact (hK₄ h3.1).2 h3.2
  · -- The appearance is nondegenerate, since every choice of rungs is.
    intro hk4
    exact nondegenerateAppearance_of_formsLineGraph G hG J hJ S N hSN (hK₄ hk4).1
        (hK₄ hk4).2
      n H R hforms

end PaperLib.PerfectGraph
