/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Basic
import Mathlib.Tactic.TypeStar

/-!
# Symmetries of a hyperprism and nonlocal pairs

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file shows that permuting the strips, or exchanging `A` and `B`, gives a hyperprism again. In a
Berge graph the even rung needed in the first strip comes from the fact that all rungs are even. It
also shows that a nonlocal set inside the `A`-sets and `B`-sets contains a nonlocal pair `x₁ ∈ Aᵢ`,
`x₂ ∈ Bⱼ` with `i ≠ j`.

## Main results

* `isHyperprism_perm`: permuting the strips
* `isHyperprism_swap`: exchanging `A` and `B`
* `exists_nonlocal_pair_of_not_local`: a nonlocal pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}

/-! ### Permuting the three strips -/

/-- In a Berge graph, permuting the three strips of a hyperprism gives a hyperprism. -/
theorem isHyperprism_perm (hG : IsBerge G) (hH : IsHyperprism G A B C) (σ : Equiv.Perm (Fin 3)) :
    IsHyperprism G (fun i => A (σ i)) (fun i => B (σ i)) (fun i => C (σ i)) := by
  have ⟨hNe, hAB, hAC, hBC, hAA, hBB, hCC, _, hRung, _⟩ := hH
  refine ⟨fun i => hNe (σ i), fun i j => hAB (σ i) (σ j),
    fun i j => hAC (σ i) (σ j), fun i j => hBC (σ i) (σ j),
    fun i j hij => hAA (σ i) (σ j) (fun h => hij (σ.injective h)),
    fun i j hij => hBB (σ i) (σ j) (fun h => hij (σ.injective h)),
    fun i j hij => hCC (σ i) (σ j) (fun h => hij (σ.injective h)), ?_, ?_, ?_⟩
  · intro i j hij
    have hne : σ i ≠ σ j := fun h => (ne_of_lt hij) (σ.injective h)
    exact ⟨complete_A hH hne, complete_B hH hne, fun u hu v hv hadj =>
        adj_cross_of_isHyperprism hH hne hu hv hadj⟩
  · intro i v hv
    exact hRung (σ i) v hv
  · obtain ⟨p, x, y, hp⟩ := exists_isRungFrom hH (σ 0)
    exact ⟨p, ⟨x, y, hp⟩, rung_even hG hH hp⟩

/-! ### Swapping the two ends -/

/-- Exchanging the `A`-sets and the `B`-sets of a hyperprism gives a hyperprism. Every rung is
reversed. -/
theorem isHyperprism_swap (hH : IsHyperprism G A B C) : IsHyperprism G B A C := by
  have ⟨hNe, hAB, hAC, hBC, hAA, hBB, hCC, _, hRung, hEv⟩ := hH
  have hSmem : ∀ (i : Fin 3) (v : V), v ∈ B i ∪ A i ∪ C i → v ∈ A i ∪ B i ∪ C i := by
    rintro i v ((h | h) | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hrev : ∀ (i : Fin 3) (p : List V), IsRungOfHyperprism G A B C i p →
      IsRungOfHyperprism G B A C i p.reverse := by
    rintro i p ⟨x, y, hx, hy, hpath, hint⟩
    refine ⟨y, x, hy, hx, isPathFrom_reverse hpath, ?_⟩
    intro w hw
    exact hint w (mem_interior_reverse.mp hw)
  refine ⟨fun i => ⟨(hNe i).2.1, (hNe i).1, (hNe i).2.2⟩,
    fun i j => (hAB j i).symm, fun i j => hBC i j, fun i j => hAC i j,
    fun i j hij => hBB i j hij, fun i j hij => hAA i j hij,
    fun i j hij => hCC i j hij, ?_, ?_, ?_⟩
  · intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    refine ⟨complete_B hH hne, complete_A hH hne, fun u hu v hv hadj => ?_⟩
    rcases adj_cross_of_isHyperprism hH hne (hSmem i u hu) (hSmem j v hv) hadj with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  · intro i v hv
    obtain ⟨p, hp, hvp⟩ := hRung i v (hSmem i v hv)
    exact ⟨p.reverse, hrev i p hp, List.mem_reverse.mpr hvp⟩
  · obtain ⟨p, hp, hev⟩ := hEv
    refine ⟨p.reverse, hrev 0 p hp, ?_⟩
    rwa [pathLength_reverse]

/-! ### Nonlocal pairs -/

/-- A pair consisting of a vertex of `Aᵢ` and a vertex of `Bⱼ` with `i ≠ j` is never local. -/
theorem not_local_pair (hH : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j) {x₁ x₂ : V}
    (hx₁ : x₁ ∈ A i) (hx₂ : x₂ ∈ B j) :
    ¬ LocalForHyperprism A B C ({x₁, x₂} : Set V) := by
  have hx₁mem : x₁ ∈ ({x₁, x₂} : Set V) := Or.inl rfl
  have hx₂mem : x₂ ∈ ({x₁, x₂} : Set V) := Or.inr rfl
  have hSi : ∀ k : Fin 3, x₁ ∈ A k ∪ B k ∪ C k → k = i := by
    intro k hk
    by_contra hne
    exact notMem_strip_of_isHyperprism hH (fun h => hne h.symm) (Or.inl (Or.inl hx₁)) hk
  have hSj : ∀ k : Fin 3, x₂ ∈ A k ∪ B k ∪ C k → k = j := by
    intro k hk
    by_contra hne
    exact notMem_strip_of_isHyperprism hH (fun h => hne h.symm) (Or.inl (Or.inr hx₂)) hk
  have hx₁nB : ∀ k : Fin 3, x₁ ∉ B k := fun k => Set.disjoint_left.mp (hH.2.1 i k) hx₁
  have hx₂nA : ∀ k : Fin 3, x₂ ∉ A k := fun k hk =>
    Set.disjoint_left.mp (hH.2.1 k j) hk hx₂
  rintro (h | h | h | h | h)
  · exact hij ((hSi 0 (h hx₁mem)).symm.trans (hSj 0 (h hx₂mem)))
  · exact hij ((hSi 1 (h hx₁mem)).symm.trans (hSj 1 (h hx₂mem)))
  · exact hij ((hSi 2 (h hx₁mem)).symm.trans (hSj 2 (h hx₂mem)))
  · -- `{x₁,x₂} ⊆ A`, but `x₂ ∈ B j`
    rcases h hx₂mem with (a | a) | a
    · exact hx₂nA 0 a
    · exact hx₂nA 1 a
    · exact hx₂nA 2 a
  · -- `{x₁,x₂} ⊆ B`, but `x₁ ∈ A i`
    rcases h hx₁mem with (a | a) | a
    · exact hx₁nB 0 a
    · exact hx₁nB 1 a
    · exact hx₁nB 2 a

/-- If `X` lies in the union of the `A`-sets and `B`-sets and is not local, then `X` has a vertex in
some `Aᵢ` and a vertex in some `Bⱼ` with `i ≠ j`. -/
theorem exists_nonlocal_pair_of_not_local {A B C : Fin 3 → Set V} {X : Set V}
    (hXAB : ∀ v ∈ X, (∃ k : Fin 3, v ∈ A k) ∨ (∃ k : Fin 3, v ∈ B k))
    (hnl : ¬ LocalForHyperprism A B C X) :
    ∃ (i j : Fin 3) (x₁ x₂ : V), i ≠ j ∧ x₁ ∈ X ∧ x₂ ∈ X ∧ x₁ ∈ A i ∧ x₂ ∈ B j := by
  rw [LocalForHyperprism] at hnl
  push Not at hnl
  obtain ⟨h0, h1, h2, hA, hB⟩ := hnl
  have hbig : ∀ (f : Fin 3 → Set V) (k : Fin 3) (v : V), v ∈ f k → v ∈ f 0 ∪ f 1 ∪ f 2 := by
    intro f k v hv
    rcases fin3_cases k with rfl | rfl | rfl
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv
  -- `X ⊄ B`, so `X` meets some `Aᵢ`.
  obtain ⟨a, haX, haB⟩ := Set.not_subset.mp hB
  obtain ⟨i₀, hi₀⟩ : ∃ k : Fin 3, a ∈ A k := by
    rcases hXAB a haX with h | ⟨k, hk⟩
    · exact h
    · exact absurd (hbig B k a hk) haB
  -- `X ⊄ A`, so `X` meets some `Bⱼ`.
  obtain ⟨b, hbX, hbA⟩ := Set.not_subset.mp hA
  obtain ⟨j₀, hj₀⟩ : ∃ k : Fin 3, b ∈ B k := by
    rcases hXAB b hbX with ⟨k, hk⟩ | h
    · exact absurd (hbig A k b hk) hbA
    · exact h
  by_cases hne : i₀ = j₀
  · -- the two witnesses sit in the same strip; use `X ⊄ Sᵢ₀` to find a third one
    subst hne
    obtain ⟨c, hcX, hcS⟩ : ∃ c ∈ X, c ∉ A i₀ ∪ B i₀ ∪ C i₀ := by
      rcases fin3_cases i₀ with rfl | rfl | rfl
      · exact Set.not_subset.mp h0
      · exact Set.not_subset.mp h1
      · exact Set.not_subset.mp h2
    rcases hXAB c hcX with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, i₀, c, b, fun e => hcS (e ▸ Or.inl (Or.inl hm)), hcX, hbX, hm, hj₀⟩
    · exact ⟨i₀, m, a, c, fun e => hcS (e ▸ Or.inl (Or.inr hm)), haX, hcX, hi₀, hm⟩
  · exact ⟨i₀, j₀, a, b, hne, haX, hbX, hi₀, hj₀⟩

end PaperLib.PerfectGraph
