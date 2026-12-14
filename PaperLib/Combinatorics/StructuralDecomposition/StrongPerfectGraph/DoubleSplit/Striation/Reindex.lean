/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import Mathlib.Tactic.TypeStar

/-!
# Striations indexed by finite types

A striation has its strips indexed by `Fin m` and its antistrips by `Fin n`, and its conditions are
stated for pairs of indices `i < i'`. The construction of a larger striation from offspring gives
strips and antistrips indexed by other finite types, with conditions for all pairs `i ≠ i'`. This
file shows that such families give a striation on the same vertex set. It also shows that a twist
stays a twist when its two strips, or its two antistrips, are exchanged.

## Main results

* `isStriation_of_finite_index`: reindexing a striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Exchanging the two antistrips of a twist gives a twist. -/
theorem isTwist_swap_antistrips {S₁ S₂ T₁ T₂ : Set V × Set V × Set V}
    (h : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G S₁ S₂ T₂ T₁ := h.symm

/-- Exchanging the two strips of a twist gives a twist. -/
theorem isTwist_swap_strips {S₁ S₂ T₁ T₂ : Set V × Set V × Set V}
    (h : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G S₂ S₁ T₁ T₂ := by
  have hag : ∀ T, AgreeOn G S₁ S₂ T → AgreeOn G S₂ S₁ T :=
    fun _ h => h.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
  rcases h with ⟨hag', hd⟩ | ⟨hag', hd⟩
  · exact Or.inl ⟨hag _ hag', hd.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩
  · exact Or.inr ⟨hag _ hag', hd.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩

/-- Two distinct elements force `2 ≤ Nat.card`. -/
private theorem two_le_card {ι : Type*} [Finite ι] {i i' : ι} (h : i ≠ i') : 2 ≤ Nat.card ι := by
  classical
  have : Function.Injective (fun b : Bool => if b then i else i') := by
    intro b b' hbb'
    cases b <;> cases b' <;> simp_all
  simpa using Nat.card_le_card_of_injective _ this

/-- Let strips `S i` and antistrips `T j` be indexed by finite types, each with two distinct
indices. Suppose they satisfy the conditions of a striation for all pairs of distinct indices. Then
some striation indexed by `Fin m'` and `Fin n'` has the same vertex set. -/
theorem isStriation_of_finite_index {ι κ : Type*} [Finite ι] [Finite κ]
    (S : ι → Set V × Set V × Set V) (T : κ → Set V × Set V × Set V)
    (hS : ∀ i, IsStrip G (S i)) (hT : ∀ j, IsAntistrip G (T j))
    (hSS : ∀ i i', i ≠ i' → Disjoint (stripVertices (S i)) (stripVertices (S i')))
    (hTT : ∀ j j', j ≠ j' → Disjoint (stripVertices (T j)) (stripVertices (T j')))
    (hST : ∀ i j, Disjoint (stripVertices (S i)) (stripVertices (T j)))
    (hSo : ∀ i p, IsSRung G (S i) p → Odd (pathLength p))
    (hTo : ∀ j p, IsSRung Gᶜ (T j) p → Odd (pathLength p))
    (hi : ∃ i i' : ι, i ≠ i') (hj : ∃ j j' : κ, j ≠ j')
    (hSa : ∀ i i', i ≠ i' → G.IsAntiCompleteBetween (stripVertices (S i)) (stripVertices (S i')))
    (hTc : ∀ j j', j ≠ j' → G.IsCompleteBetween (stripVertices (T j)) (stripVertices (T j')))
    (hpc : ∀ i j, ParallelStripAntistrip G (S i) (T j) ∨ CoParallel G (S i) (T j))
    (htwS : ∀ i i', i ≠ i' → ∃ j j', j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j'))
    (htwT : ∀ j j', j ≠ j' → ∃ i i', i ≠ i' ∧ IsTwist G (S i) (S i') (T j) (T j')) :
    ∃ (m' n' : ℕ) (S' : Fin m' → Set V × Set V × Set V)
      (T' : Fin n' → Set V × Set V × Set V), IsStriation G S' T' ∧
      striationVertices S' T' =
        (⋃ i : ι, stripVertices (S i)) ∪ (⋃ j : κ, stripVertices (T j)) := by
  classical
  obtain ⟨i₀, i₁, hi₀₁⟩ := hi
  obtain ⟨j₀, j₁, hj₀₁⟩ := hj
  let e := Finite.equivFin ι
  let f := Finite.equivFin κ
  refine ⟨Nat.card ι, Nat.card κ, fun a => S (e.symm a), fun b => T (f.symm b), ?_, ?_⟩
  · refine ⟨fun a => hS _, fun b => hT _, ?_, ?_, fun a b => hST _ _, fun a p h => hSo _ p h,
      fun b p h => hTo _ p h, two_le_card hi₀₁, two_le_card hj₀₁, ?_, ?_,
      fun a b => hpc _ _, ?_, ?_⟩
    · exact fun a a' h => hSS _ _ (fun hc => h (e.symm.injective hc))
    · exact fun b b' h => hTT _ _ (fun hc => h (f.symm.injective hc))
    · exact fun a a' h => hSa _ _ (fun hc => (ne_of_lt h) (e.symm.injective hc))
    · exact fun b b' h => hTc _ _ (fun hc => (ne_of_lt h) (f.symm.injective hc))
    · intro a a' h
      obtain ⟨b, b', hbb', ht⟩ := htwS _ _ (fun hc => (ne_of_lt h) (e.symm.injective hc))
      exact ⟨f b, f b', fun hc => hbb' (f.injective hc), by simpa using ht⟩
    · intro b b' h
      obtain ⟨a, a', haa', ht⟩ := htwT _ _ (fun hc => (ne_of_lt h) (f.symm.injective hc))
      exact ⟨e a, e a', fun hc => haa' (e.injective hc), by simpa using ht⟩
  · unfold striationVertices
    congr 1
    · refine Set.ext (fun v => ⟨?_, ?_⟩)
      · rintro hv
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hv
        exact Set.mem_iUnion_of_mem _ ha
      · rintro hv
        obtain ⟨i, hii⟩ := Set.mem_iUnion.mp hv
        exact Set.mem_iUnion_of_mem (e i) (by simpa using hii)
    · refine Set.ext (fun v => ⟨?_, ?_⟩)
      · rintro hv
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hv
        exact Set.mem_iUnion_of_mem _ hb
      · rintro hv
        obtain ⟨j, hjj⟩ := Set.mem_iUnion.mp hv
        exact Set.mem_iUnion_of_mem (f j) (by simpa using hjj)

end PaperLib.PerfectGraph
