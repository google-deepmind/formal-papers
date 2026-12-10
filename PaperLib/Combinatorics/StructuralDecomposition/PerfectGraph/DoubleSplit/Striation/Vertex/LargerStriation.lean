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
import Mathlib.Tactic.TypeStar

/-!
# Replacing a strip by a larger one

Let `(S, T)` be a maximal striation and `f` a vertex off it with no neighbours in strips other than
`Sᵢ`. Let `R` be a strip with vertex set `V(Sᵢ) ∪ {f}` whose rungs are odd. Suppose `R` is parallel
to every antistrip that `Sᵢ` is parallel to, and co-parallel to every antistrip that `Sᵢ` is
co-parallel to. This file shows that this cannot happen, because replacing `Sᵢ` by `R` gives a
striation with more vertices.

## Main results

* `replacement_contradicts_maximality`: the replacement contradicts maximality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Replacing both strips preserves a twist when the parallel and co-parallel relations hold. -/
private theorem isTwist_mono {G : SimpleGraph V}
    {S₁ S₂ S₁' S₂' T₁ T₂ : Set V × Set V × Set V}
    (p11 : ParallelStripAntistrip G S₁ T₁ → ParallelStripAntistrip G S₁' T₁)
    (p12 : ParallelStripAntistrip G S₁ T₂ → ParallelStripAntistrip G S₁' T₂)
    (p21 : ParallelStripAntistrip G S₂ T₁ → ParallelStripAntistrip G S₂' T₁)
    (p22 : ParallelStripAntistrip G S₂ T₂ → ParallelStripAntistrip G S₂' T₂)
    (c11 : CoParallel G S₁ T₁ → CoParallel G S₁' T₁)
    (c12 : CoParallel G S₁ T₂ → CoParallel G S₁' T₂)
    (c21 : CoParallel G S₂ T₁ → CoParallel G S₂' T₁)
    (c22 : CoParallel G S₂ T₂ → CoParallel G S₂' T₂)
    (h : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G S₁' S₂' T₁ T₂ := by
  rcases h with ⟨hag, hdis⟩ | ⟨hag, hdis⟩
  · rcases hag with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hdis with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨Or.inl ⟨p11 h1, p21 h2⟩, Or.inl ⟨p12 h3, c22 h4⟩⟩
    · exact Or.inl ⟨Or.inl ⟨p11 h1, p21 h2⟩, Or.inr ⟨c12 h3, p22 h4⟩⟩
    · exact Or.inl ⟨Or.inr ⟨c11 h1, c21 h2⟩, Or.inl ⟨p12 h3, c22 h4⟩⟩
    · exact Or.inl ⟨Or.inr ⟨c11 h1, c21 h2⟩, Or.inr ⟨c12 h3, p22 h4⟩⟩
  · rcases hag with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hdis with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inr ⟨Or.inl ⟨p12 h1, p22 h2⟩, Or.inl ⟨p11 h3, c21 h4⟩⟩
    · exact Or.inr ⟨Or.inl ⟨p12 h1, p22 h2⟩, Or.inr ⟨c11 h3, p21 h4⟩⟩
    · exact Or.inr ⟨Or.inr ⟨c12 h1, c22 h2⟩, Or.inl ⟨p11 h3, c21 h4⟩⟩
    · exact Or.inr ⟨Or.inr ⟨c12 h1, c22 h2⟩, Or.inr ⟨c11 h3, p21 h4⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Replacing strip `S i` by an enlarged strip `R` on `stripVertices (S i) ∪ {f}` yields a valid
striation when `R` has odd rungs, preserves parallel/co-parallel relations, and `f` misses other
strips. -/
private theorem isStriation_update_strip {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {f : V} (hfL : f ∉ striationVertices S T)
    (i : Fin m) (R : Set V × Set V × Set V) (hR : IsStrip G R)
    (hverts : stripVertices R = stripVertices (S i) ∪ {f})
    (hoddR : ∀ p : List V, IsSRung G R p → Odd (pathLength p))
    (hfanti : ∀ k : Fin m, i ≠ k → VertexAnticomplete G f (stripVertices (S k)))
    (hpar : ∀ j : Fin n, ParallelStripAntistrip G (S i) (T j) →
      ParallelStripAntistrip G R (T j))
    (hco : ∀ j : Fin n, CoParallel G (S i) (T j) → CoParallel G R (T j)) :
    IsStriation G (Function.update S i R) T := by
  classical
  set S' : Fin m → Set V × Set V × Set V := Function.update S i R
  obtain ⟨hstripS, hstripT, hdisjS, hdisjT, hdisjST, hoddS, hoddT, hm, hn,
    hantiS, hcompT, hrel, htwS, htwT⟩ := hL
  have hSi : S' i = R := by simp [S']
  have hSk : ∀ k : Fin m, k ≠ i → S' k = S k := fun k hki => by simp [S', hki]
  have hfnotS : ∀ k : Fin m, f ∉ stripVertices (S k) := fun k hmem =>
    hfL (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨k, hmem⟩))
  have hfnotT : ∀ j : Fin n, f ∉ stripVertices (T j) := fun j hmem =>
    hfL (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, hmem⟩))
  have hRdisjS : ∀ k : Fin m, i ≠ k → Disjoint (stripVertices R) (stripVertices (S k)) :=
    fun k hik => hverts ▸ Set.disjoint_union_left.mpr
      ⟨hdisjS i k hik, Set.disjoint_singleton_left.mpr (hfnotS k)⟩
  have hRdisjT : ∀ j : Fin n, Disjoint (stripVertices R) (stripVertices (T j)) := fun j =>
    hverts ▸ Set.disjoint_union_left.mpr ⟨hdisjST i j, Set.disjoint_singleton_left.mpr (hfnotT j)⟩
  have hRantiS : ∀ k : Fin m, i ≠ k →
      G.IsAntiCompleteBetween (stripVertices R) (stripVertices (S k)) := by
    intro k hik
    have hold : G.IsAntiCompleteBetween (stripVertices (S i)) (stripVertices (S k)) := by
      rcases lt_trichotomy i k with hlt | heq | hgt
      · exact hantiS i k hlt
      · exact absurd heq hik
      · exact (hantiS k i hgt).symm
    rw [hverts]
    rintro x (hx | rfl) y hy
    · exact hold hx hy
    · exact hfanti k hik y hy
  have hPmap : ∀ k j, ParallelStripAntistrip G (S k) (T j) →
      ParallelStripAntistrip G (S' k) (T j) := fun k j h => by
    by_cases hki : k = i
    · subst k; rw [hSi]; exact hpar j h
    · rw [hSk k hki]; exact h
  have hCmap : ∀ k j, CoParallel G (S k) (T j) → CoParallel G (S' k) (T j) := fun k j h => by
    by_cases hki : k = i
    · subst k; rw [hSi]; exact hco j h
    · rw [hSk k hki]; exact h
  refine ⟨?_, hstripT, ?_, hdisjT, ?_, ?_, hoddT, hm, hn, ?_, hcompT, ?_, ?_, ?_⟩
  · intro k; by_cases hki : k = i
    · subst k; rwa [hSi]
    · rw [hSk k hki]; exact hstripS k
  · intro k k' hkk'; by_cases hki : k = i
    · subst k; rw [hSi, hSk k' (Ne.symm hkk')]; exact hRdisjS k' hkk'
    · by_cases hk'i : k' = i
      · subst k'; rw [hSk k hki, hSi]; exact (hRdisjS k (Ne.symm hki)).symm
      · rw [hSk k hki, hSk k' hk'i]; exact hdisjS k k' hkk'
  · intro k j; by_cases hki : k = i
    · subst k; rw [hSi]; exact hRdisjT j
    · rw [hSk k hki]; exact hdisjST k j
  · intro k p hp; by_cases hki : k = i
    · subst k; exact hoddR p (hSi ▸ hp)
    · exact hoddS k p (hSk k hki ▸ hp)
  · intro k k' hkk'; by_cases hki : k = i
    · subst k; rw [hSi, hSk k' (by omega)]; exact hRantiS k' (by omega)
    · by_cases hk'i : k' = i
      · subst k'; rw [hSk k hki, hSi]; exact (hRantiS k (by omega)).symm
      · rw [hSk k hki, hSk k' hk'i]; exact hantiS k k' hkk'
  · intro k j; exact (hrel k j).imp (hPmap k j) (hCmap k j)
  · intro k k' hkk'
    obtain ⟨j, j', hjj', htw⟩ := htwS k k' hkk'
    exact ⟨j, j', hjj', isTwist_mono (hPmap k j) (hPmap k j') (hPmap k' j) (hPmap k' j')
      (hCmap k j) (hCmap k j') (hCmap k' j) (hCmap k' j') htw⟩
  · intro j j' hjj'
    obtain ⟨k, k', hkk', htw⟩ := htwT j j' hjj'
    exact ⟨k, k', hkk', isTwist_mono (hPmap k j) (hPmap k j') (hPmap k' j) (hPmap k' j')
      (hCmap k j) (hCmap k j') (hCmap k' j) (hCmap k' j') htw⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, T)` be a maximal striation and `f` a vertex off it with no neighbour in strips other
than `Sᵢ`. Let `R` be a strip with vertex set `V(Sᵢ) ∪ {f}` whose rungs all have odd length. If `R`
is parallel to every antistrip that `Sᵢ` is parallel to, and co-parallel to every antistrip that
`Sᵢ` is co-parallel to, then we get a contradiction. -/
theorem replacement_contradicts_maximality [Finite V] {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hmax : MaximalStriation G S T) {f : V} (hfL : f ∉ striationVertices S T)
    (i : Fin m) (R : Set V × Set V × Set V) (hR : IsStrip G R)
    (hverts : stripVertices R = stripVertices (S i) ∪ {f})
    (hoddR : ∀ p : List V, IsSRung G R p → Odd (pathLength p))
    (hfanti : ∀ k : Fin m, i ≠ k → VertexAnticomplete G f (stripVertices (S k)))
    (hpar : ∀ j : Fin n, ParallelStripAntistrip G (S i) (T j) →
      ParallelStripAntistrip G R (T j))
    (hco : ∀ j : Fin n, CoParallel G (S i) (T j) → CoParallel G R (T j)) : False := by
  have := Fintype.ofFinite V
  classical
  set S' : Fin m → Set V × Set V × Set V := Function.update S i R
  have hnew : IsStriation G S' T :=
    isStriation_update_strip hmax.1 hfL i R hR hverts hoddR hfanti hpar hco
  have hSi : S' i = R := by simp [S']
  have hSk : ∀ k : Fin m, k ≠ i → S' k = S k := fun k hki => by simp [S', hki]
  have hsub : striationVertices S T ⊆ striationVertices S' T := by
    rintro x (hx | hx)
    · left
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      by_cases hki : k = i
      · subst k; exact Set.mem_iUnion.mpr ⟨i, by rw [hSi, hverts]; exact Or.inl hxk⟩
      · exact Set.mem_iUnion.mpr ⟨k, by rwa [hSk k hki]⟩
    · exact Or.inr hx
  have hfnew : f ∈ striationVertices S' T :=
    Or.inl (Set.mem_iUnion.mpr ⟨i, by rw [hSi, hverts]; exact Or.inr rfl⟩)
  exact hmax.2 ⟨m, n, S', T, hnew,
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hfL (heq ▸ hfnew)⟩⟩

end PaperLib.PerfectGraph
