/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.Vertex.LocalCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import Mathlib.Tactic.TypeStar

/-!
# Attachments of a vertex to a maximal striation

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `L` be a maximal striation. This file states that
for a vertex `f` off `L`, the set of neighbours of `f` in `V(L)` is local for `L` or resolves `L`.
If no antirung lies inside the set, it is local, by three steps. It meets each rung or misses a
vertex of each antirung, it meets at most one strip, and its part in the strips is complete to its
part in the antistrips. Otherwise, by the first step, no rung avoids the set, and the same steps in
the complement show that the set resolves `L`.

## Main results

* `local_or_resolves_of_maximalStriation`: the vertex attachment theorem for striations

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `(S, T)` be a maximal striation, let `f` be a vertex
off it, and let `X` be the set of neighbours of `f` in the striation. Then `X` is local for the
striation or `X` resolves it. This is statement 9.4 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem local_or_resolves_of_maximalStriation [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' φ)
    (m n : ℕ) (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (hL : MaximalStriation G S T)
    (f : V) (hf : f ∉ striationVertices S T)
    (X : Set V) (hX : X = G.neighborSet f ∩ striationVertices S T) :
    LocalForStriation G S T X ∨ ResolvesStriation G S T X := by
  classical
  have := Fintype.ofFinite V
  subst hX
  have hsetup : MaximalStriationVertexHypotheses G S T f :=
      ⟨hG, hnoenl, hnoover, hnoovercompl, hL, hf⟩
  by_cases hanti : ∀ (j : Fin n) (Q : List V), IsSRung Gᶜ (T j) Q →
      ∃ v ∈ Q, v ∉ G.neighborSet f ∩ striationVertices S T
  · exact Or.inl (localForStriation_of_antirungs hsetup hanti)
  · -- Some antirung is contained in `X`, so `X` meets every rung; apply the local case in `Gᶜ`.
    right
    push Not at hanti
    obtain ⟨j₀, Q₀, hQ₀, hsub⟩ := hanti
    have hmeet : ∀ (i : Fin m) (P : List V), IsSRung G (S i) P →
        ∃ v ∈ P, v ∈ G.neighborSet f ∩ striationVertices S T := by
      intro i P hP
      rcases meets_rung_or_misses_antirung hsetup i j₀ P Q₀ hP hQ₀ with h | ⟨v, hv, hvn⟩
      · exact h
      · exact absurd (hsub v hv) hvn
    have hsc : MaximalStriationVertexHypotheses Gᶜ T S f :=
        MaximalStriationVertexHypotheses.compl hsetup
    have hXsub : G.neighborSet f ∩ striationVertices S T ⊆ striationVertices S T :=
      Set.inter_subset_right
    have hkey : LocalForStriation Gᶜ T S (Gᶜ.neighborSet f ∩ striationVertices T S) := by
      refine localForStriation_of_antirungs hsc ?_
      intro i P hP
      have hP' : IsSRung G (S i) P := by rwa [compl_compl] at hP
      obtain ⟨v, hv, hvX⟩ := hmeet i P hP'
      refine ⟨v, hv, ?_⟩
      rw [striationVertices_swap S T,
        compl_neighborSet_inter hf]
      exact fun hc => hc.2 hvX
    rw [striationVertices_swap S T,
      compl_neighborSet_inter hf] at hkey
    exact (resolves_iff_local_compl hL.1).mpr hkey

end PaperLib.PerfectGraph
