/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Extending a hyperprism by a path at one end

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file shows how to add a path `p` outside the hyperprism to the first strip. One vertex `u` of
`p` joins `A₀` and the others join `C₀`. The hypotheses say that `u` is complete to the other
`A`-sets, that `p` has no other edges to the other strips, and that the new sets have a rung through
`p`.

## Main results

* `biggerHyperprism_of_path_extension`: the bigger hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Adding `u` to `A 0` and the rest of `p` to `C 0` preserves all cross-family and within-family
disjointness properties of a hyperprism. -/
private theorem disjoint_of_one_ended_extension
    {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) {p : List V} {u : V}
    (hup : u ∈ p) (hpOut : ∀ z ∈ p, z ∉ hyperVerts A B C) :
    let A' : Fin 3 → Set V := fun k => if k = 0 then A k ∪ {u} else A k
    let C' : Fin 3 → Set V := fun k => if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u} else C k
    (∀ i j : Fin 3, Disjoint (A' i) (B j)) ∧
    (∀ i j : Fin 3, Disjoint (A' i) (C' j)) ∧
    (∀ i j : Fin 3, Disjoint (B i) (C' j)) ∧
    (∀ i j : Fin 3, i ≠ j → Disjoint (A' i) (A' j)) ∧
    (∀ i j : Fin 3, i ≠ j → Disjoint (C' i) (C' j)) := by
  have ⟨_, hAB, hAC, hBC, hAA, _, hCC, _, _, _⟩ := hH
  intro A' C'
  have houtA : ∀ {z : V}, z ∈ p → ∀ k : Fin 3, z ∉ A k := fun hz k hza =>
    hpOut _ hz (mem_hyperVerts_iff.mpr ⟨k, Or.inl (Or.inl hza)⟩)
  have houtB : ∀ {z : V}, z ∈ p → ∀ k : Fin 3, z ∉ B k := fun hz k hzb =>
    hpOut _ hz (mem_hyperVerts_iff.mpr ⟨k, Or.inl (Or.inr hzb)⟩)
  have houtC : ∀ {z : V}, z ∈ p → ∀ k : Fin 3, z ∉ C k := fun hz k hzc =>
    hpOut _ hz (mem_hyperVerts_iff.mpr ⟨k, Or.inr hzc⟩)
  have memA' : ∀ {k : Fin 3} {x : V}, x ∈ A' k → x ∈ A k ∨ (k = 0 ∧ x = u) := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk
      simp only [A', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hx
      exact hx.imp_right fun h => ⟨rfl, h⟩
    · simp only [A', hk, ↓reduceIte] at hx
      exact Or.inl hx
  have memC' : ∀ {k : Fin 3} {x : V}, x ∈ C' k → x ∈ C k ∨ (k = 0 ∧ x ∈ p ∧ x ≠ u) := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk
      simp only [C', ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq] at hx
      exact hx.imp_right fun h => ⟨rfl, h⟩
    · simp only [C', hk, ↓reduceIte] at hx
      exact Or.inl hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [Set.disjoint_left]
    intro x hxA hxB
    rcases memA' hxA with hxA | ⟨-, rfl⟩
    · exact Set.disjoint_left.mp (hAB i j) hxA hxB
    · exact houtB hup j hxB
  · intro i j
    rw [Set.disjoint_left]
    intro x hxA hxC
    rcases memA' hxA with hxA | ⟨-, rfl⟩
    · rcases memC' hxC with hxC | ⟨-, hxp, -⟩
      · exact Set.disjoint_left.mp (hAC i j) hxA hxC
      · exact houtA hxp i hxA
    · rcases memC' hxC with hxC | ⟨-, -, hne⟩
      · exact houtC hup j hxC
      · exact hne rfl
  · intro i j
    rw [Set.disjoint_left]
    intro x hxB hxC
    rcases memC' hxC with hxC | ⟨-, hxp, -⟩
    · exact Set.disjoint_left.mp (hBC i j) hxB hxC
    · exact houtB hxp i hxB
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases memA' hxi with hxi' | ⟨rfl, rfl⟩
    · rcases memA' hxj with hxj' | ⟨-, rfl⟩
      · exact Set.disjoint_left.mp (hAA i j hij) hxi' hxj'
      · exact houtA hup i hxi'
    · rcases memA' hxj with hxj' | ⟨rfl, -⟩
      · exact houtA hup j hxj'
      · exact hij rfl
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases memC' hxi with hxi | ⟨rfl, hxp, -⟩
    · rcases memC' hxj with hxj | ⟨-, hxp, -⟩
      · exact Set.disjoint_left.mp (hCC i j hij) hxi hxj
      · exact houtC hxp i hxi
    · rcases memC' hxj with hxj | ⟨rfl, -, -⟩
      · exact houtC hxp j hxj
      · exact hij rfl

/-- Adding `u` to `A 0` and the rest of `p` to `C 0` preserves the cross-strip adjacency
conditions of a hyperprism. -/
private theorem between_of_one_ended_extension
    {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) {p : List V} {u : V}
    (hup : u ∈ p)
    (huComplete : ∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A k, G.Adj u a)
    (hcross : ∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
      ∀ y ∈ A k ∪ B k ∪ C k, G.Adj z y → z = u ∧ y ∈ A k) :
    let A' : Fin 3 → Set V := fun k => if k = 0 then A k ∪ {u} else A k
    let C' : Fin 3 → Set V := fun k => if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u} else C k
    ∀ i j : Fin 3, i < j →
      G.IsCompleteBetween (A' i) (A' j) ∧ G.IsCompleteBetween (B i) (B j) ∧
        ∀ x ∈ A' i ∪ B i ∪ C' i, ∀ y ∈ A' j ∪ B j ∪ C' j,
          G.Adj x y → (x ∈ A' i ∧ y ∈ A' j) ∨ (x ∈ B i ∧ y ∈ B j) := by
  intro A' C' i j hij
  have hne : i ≠ j := ne_of_lt hij
  have hj0 : j ≠ 0 := by omega
  have hAold : ∀ k : Fin 3, A k ⊆ A' k := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [A', ↓reduceIte, Set.mem_union]; exact Or.inl hx
    · simp only [A', hk, ↓reduceIte]; exact hx
  refine ⟨?_, complete_B hH hne, ?_⟩
  · intro x hx y hy
    have hy0 : y ∈ A j := by simpa only [A', hj0, ↓reduceIte] using hy
    by_cases hi0 : i = 0
    · subst hi0
      simp only [A', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hx
      rcases hx with hx | rfl
      · exact complete_A hH hne hx hy0
      · exact huComplete j hj0 y hy0
    · exact complete_A hH hne (by simpa only [A', hi0, ↓reduceIte] using hx) hy0
  · intro x hx y hy hadj
    have hyOld : y ∈ A j ∪ B j ∪ C j := by simpa only [A', C', hj0, ↓reduceIte] using hy
    have handleOld (hxOld : x ∈ A i ∪ B i ∪ C i) :
        (x ∈ A' i ∧ y ∈ A' j) ∨ (x ∈ B i ∧ y ∈ B j) :=
      (adj_cross_of_isHyperprism hH hne hxOld hyOld hadj).imp_left fun h =>
        ⟨hAold i h.1, hAold j h.2⟩
    by_cases hi0 : i = 0
    · subst hi0
      simp only [A', C', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hx
      rcases hx with ((hxA | rfl) | hxB) | (hxC | hxT)
      · exact handleOld (Or.inl (Or.inl hxA))
      · have hh := hcross x hup j hj0 y hyOld hadj
        exact Or.inl ⟨(by simp only [A', ↓reduceIte, Set.mem_union]; exact Or.inr rfl),
          hAold j hh.2⟩
      · exact handleOld (Or.inl (Or.inr hxB))
      · exact handleOld (Or.inr hxC)
      · exact absurd (hcross x hxT.1 j hj0 y hyOld hadj).1 hxT.2
    · exact handleOld (by simpa only [A', C', hi0, ↓reduceIte] using hx)

/-- Every vertex of the extended strips lies on a rung of the extended hyperprism. -/
private theorem cover_of_one_ended_extension
    {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) {p : List V} {u : V} (hup : u ∈ p)
    (hnewRung :
      let A' := fun k : Fin 3 => if k = 0 then A k ∪ {u} else A k
      let C' := fun k : Fin 3 => if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u} else C k
      ∃ q : List V, IsRungOfHyperprism G A' B C' 0 q ∧ ∀ z ∈ p, z ∈ q) :
    let A' : Fin 3 → Set V := fun k => if k = 0 then A k ∪ {u} else A k
    let C' : Fin 3 → Set V := fun k => if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u} else C k
    ∀ i : Fin 3, ∀ x ∈ A' i ∪ B i ∪ C' i,
      ∃ q : List V, IsRungOfHyperprism G A' B C' i q ∧ x ∈ q := by
  have ⟨_, _, _, _, _, _, _, _, hCov, _⟩ := hH
  intro A' C' i x hx
  have hAold : ∀ k : Fin 3, A k ⊆ A' k := by
    intro k y hy
    by_cases hk : k = 0
    · subst hk; simp only [A', ↓reduceIte, Set.mem_union]; exact Or.inl hy
    · simp only [A', hk, ↓reduceIte]; exact hy
  have hCold : ∀ k : Fin 3, C k ⊆ C' k := by
    intro k y hy
    by_cases hk : k = 0
    · subst hk; simp only [C', ↓reduceIte, Set.mem_union]; exact Or.inl hy
    · simp only [C', hk, ↓reduceIte]; exact hy
  have liftOld (hxOld : x ∈ A i ∪ B i ∪ C i) :
      ∃ q : List V, IsRungOfHyperprism G A' B C' i q ∧ x ∈ q := by
    obtain ⟨q, ⟨a, b, ha, hb, hq, hqC⟩, hxq⟩ := hCov i x hxOld
    exact ⟨q, ⟨a, b, hAold i ha, hb, hq, fun z hz => hCold i (hqC z hz)⟩, hxq⟩
  by_cases hi : i = 0
  · subst hi
    simp only [A', C', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx
    rcases hx with ((hxA | rfl) | hxB) | (hxC | hxT)
    · exact liftOld (Or.inl (Or.inl hxA))
    · obtain ⟨q, hq, hqp⟩ := hnewRung
      exact ⟨q, hq, hqp x hup⟩
    · exact liftOld (Or.inl (Or.inr hxB))
    · exact liftOld (Or.inr hxC)
    · obtain ⟨q, hq, hqp⟩ := hnewRung
      exact ⟨q, hq, hqp x hxT.1⟩
  · exact liftOld (by simpa only [A', C', hi, ↓reduceIte] using hx)

/-- Let `p` be a path outside a hyperprism, and let `u ∈ p` be complete to `A₁` and `A₂`. Suppose
the only edges from `p` to the strips `S₁` and `S₂` go from `u` to `A₁ ∪ A₂`, and that after adding
`u` to `A₀` and the rest of `p` to `C₀` some new rung contains `p`. Then there is a bigger
hyperprism. -/
theorem biggerHyperprism_of_path_extension
    {V : Type*}
    (G : SimpleGraph V) (A B C : Fin 3 → Set V)
    (hH : IsHyperprism G A B C) (p : List V) (u : V)
    (hup : u ∈ p)
    (hpOut : ∀ z ∈ p, z ∉ hyperVerts A B C)
    (huComplete : ∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A k, G.Adj u a)
    (hcross : ∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
      ∀ y ∈ A k ∪ B k ∪ C k, G.Adj z y → z = u ∧ y ∈ A k)
    (hnewRung :
      let A' := fun k : Fin 3 => if k = 0 then A k ∪ {u} else A k
      let C' := fun k : Fin 3 => if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u} else C k
      ∃ q : List V, IsRungOfHyperprism G A' B C' 0 q ∧ ∀ z ∈ p, z ∈ q) :
    BiggerHyperprism G A B C := by
  have ⟨hNE, _, _, _, _, hBB, _, _, _, hEv⟩ := hH
  let A' : Fin 3 → Set V := fun k => if k = 0 then A k ∪ {u} else A k
  let C' : Fin 3 → Set V := fun k => if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u} else C k
  have hAold : ∀ k : Fin 3, A k ⊆ A' k := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [A', ↓reduceIte, Set.mem_union]; exact Or.inl hx
    · simp only [A', hk, ↓reduceIte]; exact hx
  have hCold : ∀ k : Fin 3, C k ⊆ C' k := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [C', ↓reduceIte, Set.mem_union]; exact Or.inl hx
    · simp only [C', hk, ↓reduceIte]; exact hx
  obtain ⟨hAprimeB, hAprimeC, hBCprime, hAprimeAprime, hCprimeCprime⟩ :=
    disjoint_of_one_ended_extension hH hup hpOut
  have hbetween := between_of_one_ended_extension hH hup huComplete hcross
  have hcover := cover_of_one_ended_extension hH hup hnewRung
  have heven : ∃ q : List V, IsRungOfHyperprism G A' B C' 0 q ∧ Even (pathLength q) := by
    obtain ⟨q, ⟨a, b, ha, hb, hq, hqC⟩, hev⟩ := hEv
    exact ⟨q, ⟨a, b, hAold 0 ha, hb, hq, fun z hz => hCold 0 (hqC z hz)⟩, hev⟩
  have hH' : IsHyperprism G A' B C' :=
    ⟨fun i => ⟨(hNE i).1.mono (hAold i), (hNE i).2.1, (hNE i).2.2.mono (hCold i)⟩,
      hAprimeB, hAprimeC, hBCprime, hAprimeAprime, hBB, hCprimeCprime, hbetween, hcover, heven⟩
  refine ⟨A', B, C', hH', ?_⟩
  rw [Set.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    obtain ⟨i, hi⟩ := mem_hyperVerts_iff.mp hx
    refine mem_hyperVerts_iff.mpr ⟨i, ?_⟩
    rcases hi with (hi | hi) | hi
    · exact Or.inl (Or.inl (hAold i hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (hCold i hi)
  · intro heq
    have huNew : u ∈ hyperVerts A' B C' := by
      refine mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inl ?_)⟩
      simp only [A', ↓reduceIte, Set.mem_union]
      exact Or.inr rfl
    exact hpOut u hup (heq.symm ▸ huNew)

end PaperLib.PerfectGraph
