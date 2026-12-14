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
import Mathlib.Tactic.TypeStar

/-!
# The outcomes for a path attached to a prism

This file names the conclusion of the theorem on paths attached to a prism, for a fixed path `f`
with ends `f₁` and `fn`. It lists four alternatives. It also shows that the conclusion for a
relabelled prism gives the conclusion for the original prism.

## Main definitions

* `PrismPathOutcome`: the four alternatives for a path attached to a prism

## Main results

* `prismPathOutcome_of_perm`: the outcome survives permuting the three paths of the prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The four alternatives for a path `f` from `f₁` to `fn` attached to a prism with triangles `a`,
`b` and paths `R`, up to relabelling the prism. -/
@[expose] def PrismPathOutcome (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V) (K :
    Set V)
    (f : List V) (f₁ fn : V) : Prop :=
  ∃ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (σ : Equiv.Perm (Fin 3)),
    (R' = fun i => R (σ i)) ∧
    (((a' = fun i => a (σ i)) ∧ (b' = fun i => b (σ i))) ∨
      ((a' = fun i => b (σ i)) ∧ (b' = fun i => a (σ i)))) ∧
    ((∃ u u' : V, u ∈ R' 0 ∧ u' ∈ R' 0 ∧ G.Adj u u' ∧ G.Adj f₁ u ∧ G.Adj f₁ u' ∧
        ∃ w w' : V, w ∈ R' 1 ∧ w' ∈ R' 1 ∧ G.Adj w w' ∧ G.Adj fn w ∧ G.Adj fn w' ∧
          (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
            (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w'))) ∧
          Appears G (⊤ : SimpleGraph (Fin 4))) ∨
      (2 ≤ f.length ∧ (∀ i : Fin 3, G.Adj f₁ (a' i)) ∧ (∀ i : Fin 3, G.Adj fn (b' i)) ∧
        (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
          (x = f₁ ∧ ∃ i : Fin 3, k = a' i) ∨ (x = fn ∧ ∃ i : Fin 3, k = b' i))) ∨
      (2 ≤ f.length ∧ G.Adj f₁ (a' 0) ∧ G.Adj f₁ (a' 1) ∧
        G.Adj fn (b' 0) ∧ G.Adj fn (b' 1) ∧
        (∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
          (x = f₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨ (x = fn ∧ (k = b' 0 ∨ k = b' 1)))) ∨
      (G.Adj f₁ (a' 0) ∧ G.Adj f₁ (a' 1) ∧ (∃ y ∈ R' 2, y ≠ a' 2 ∧ G.Adj fn y) ∧
        (∀ x ∈ f, ∀ k ∈ K, k ≠ a' 2 → G.Adj x k →
          (x = f₁ ∧ (k = a' 0 ∨ k = a' 1)) ∨ (x = fn ∧ k ∈ R' 2))))

/-- If the outcome holds for the prism with its three paths permuted by `τ`, then it holds for the
original prism. -/
theorem prismPathOutcome_of_perm {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {K :
    Set V}
    {f : List V} {f₁ fn : V} (τ : Equiv.Perm (Fin 3))
    (h : PrismPathOutcome G (fun i => a (τ i)) (fun i => b (τ i)) (fun i => R (τ i)) K f f₁ fn) :
    PrismPathOutcome G a b R K f f₁ fn := by
  obtain ⟨a', b', R', σ, hR', hab, hcase⟩ := h
  refine ⟨a', b', R', τ * σ, ?_, ?_, hcase⟩
  · rw [hR']; funext i; simp only [Equiv.Perm.mul_apply]
  · rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1]; funext i; simp only [Equiv.Perm.mul_apply],
        by rw [h2]; funext i; simp only [Equiv.Perm.mul_apply]⟩
    · exact Or.inr ⟨by rw [h1]; funext i; simp only [Equiv.Perm.mul_apply],
        by rw [h2]; funext i; simp only [Equiv.Perm.mul_apply]⟩

private theorem concl_swap {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {K : Set V}
    {f : List V} {f₁ fn : V} (h : PrismPathOutcome G b a R K f f₁ fn) :
    PrismPathOutcome G a b R K f f₁ fn := by
  obtain ⟨a', b', R', σ, hR', hab, hcase⟩ := h
  exact ⟨a', b', R', σ, hR', hab.symm, hcase⟩

end PaperLib.PerfectGraph
