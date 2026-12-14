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
# Extending a hyperprism by a path at both ends

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file shows how to add a path `p` outside the hyperprism to the first strip, with one vertex `u`
joining `A₀`, another vertex `v` joining `B₀`, and the rest joining `C₀`. The hypotheses say which
edges `p` has to the other strips and that the new sets have a rung through `p`.

## Main results

* `biggerHyperprism_of_two_ended_extension`: the bigger hyperprism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Adding `u` to `A 0`, `v` to `B 0`, and the rest of `p` to `C 0` preserves all disjointness
properties of a hyperprism. -/
private theorem disjoint_of_two_ended_extension
    {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) {p : List V} {u v : V}
    (hup : u ∈ p) (hvp : v ∈ p) (huv : u ≠ v)
    (hout : ∀ z ∈ p, z ∉ hyperVerts A B C) :
    let A' : Fin 3 → Set V := fun k => if k = 0 then A k ∪ {u} else A k
    let B' : Fin 3 → Set V := fun k => if k = 0 then B k ∪ {v} else B k
    let C' : Fin 3 → Set V := fun k =>
      if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C k
    (∀ i j : Fin 3, Disjoint (A' i) (B' j)) ∧
    (∀ i j : Fin 3, Disjoint (A' i) (C' j)) ∧
    (∀ i j : Fin 3, Disjoint (B' i) (C' j)) ∧
    (∀ i j : Fin 3, i ≠ j → Disjoint (A' i) (A' j)) ∧
    (∀ i j : Fin 3, i ≠ j → Disjoint (B' i) (B' j)) ∧
    (∀ i j : Fin 3, i ≠ j → Disjoint (C' i) (C' j)) := by
  have ⟨_, hABold, hACold, hBCold, hAAold, hBBold, hCCold, _, _, _⟩ := hH
  intro A' B' C'
  have houtA : ∀ {z : V}, z ∈ p → ∀ k : Fin 3, z ∉ A k := fun hz k hza =>
    hout _ hz (mem_hyperVerts_iff.mpr ⟨k, Or.inl (Or.inl hza)⟩)
  have houtB : ∀ {z : V}, z ∈ p → ∀ k : Fin 3, z ∉ B k := fun hz k hzb =>
    hout _ hz (mem_hyperVerts_iff.mpr ⟨k, Or.inl (Or.inr hzb)⟩)
  have houtC : ∀ {z : V}, z ∈ p → ∀ k : Fin 3, z ∉ C k := fun hz k hzc =>
    hout _ hz (mem_hyperVerts_iff.mpr ⟨k, Or.inr hzc⟩)
  have hmemA : ∀ {k : Fin 3} {x : V}, x ∈ A' k → x ∈ A k ∨ (k = 0 ∧ x = u) := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [A', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hx
      exact hx.imp_right fun h => ⟨rfl, h⟩
    · simp only [A', hk, ↓reduceIte] at hx; exact Or.inl hx
  have hmemB : ∀ {k : Fin 3} {x : V}, x ∈ B' k → x ∈ B k ∨ (k = 0 ∧ x = v) := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [B', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hx
      exact hx.imp_right fun h => ⟨rfl, h⟩
    · simp only [B', hk, ↓reduceIte] at hx; exact Or.inl hx
  have hmemC : ∀ {k : Fin 3} {x : V},
      x ∈ C' k → x ∈ C k ∨ (k = 0 ∧ x ∈ p ∧ x ≠ u ∧ x ≠ v) := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [C', ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq] at hx
      exact hx.imp_right fun h => ⟨rfl, h⟩
    · simp only [C', hk, ↓reduceIte] at hx; exact Or.inl hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [Set.disjoint_left]
    intro x hxa hxb
    rcases hmemA hxa with hxa' | ⟨-, rfl⟩ <;> rcases hmemB hxb with hxb' | ⟨-, hxv⟩
    · exact Set.disjoint_left.mp (hABold i j) hxa' hxb'
    · exact houtA hvp i (hxv ▸ hxa')
    · exact houtB hup j hxb'
    · exact huv hxv
  · intro i j
    rw [Set.disjoint_left]
    intro x hxa hxc
    rcases hmemA hxa with hxa' | ⟨-, rfl⟩ <;> rcases hmemC hxc with hxc' | ⟨-, hxt⟩
    · exact Set.disjoint_left.mp (hACold i j) hxa' hxc'
    · exact houtA hxt.1 i hxa'
    · exact houtC hup j hxc'
    · exact hxt.2.1 rfl
  · intro i j
    rw [Set.disjoint_left]
    intro x hxb hxc
    rcases hmemB hxb with hxb' | ⟨-, rfl⟩ <;> rcases hmemC hxc with hxc' | ⟨-, hxt⟩
    · exact Set.disjoint_left.mp (hBCold i j) hxb' hxc'
    · exact houtB hxt.1 i hxb'
    · exact houtC hvp j hxc'
    · exact hxt.2.2 rfl
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hmemA hxi with hxi' | ⟨hi, hxu⟩ <;> rcases hmemA hxj with hxj' | ⟨hj, hxu'⟩
    · exact Set.disjoint_left.mp (hAAold i j hij) hxi' hxj'
    · exact houtA hup i (hxu' ▸ hxi')
    · exact houtA hup j (hxu ▸ hxj')
    · exact hij (hi.trans hj.symm)
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hmemB hxi with hxi' | ⟨hi, hxv⟩ <;> rcases hmemB hxj with hxj' | ⟨hj, hxv'⟩
    · exact Set.disjoint_left.mp (hBBold i j hij) hxi' hxj'
    · exact houtB hvp i (hxv' ▸ hxi')
    · exact houtB hvp j (hxv ▸ hxj')
    · exact hij (hi.trans hj.symm)
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hmemC hxi with hxi' | ⟨hi, hxi'⟩ <;> rcases hmemC hxj with hxj' | ⟨hj, hxj'⟩
    · exact Set.disjoint_left.mp (hCCold i j hij) hxi' hxj'
    · exact houtC hxj'.1 i hxi'
    · exact houtC hxi'.1 j hxj'
    · exact hij (hi.trans hj.symm)

/-- Adding `u` to `A 0`, `v` to `B 0`, and the rest of `p` to `C 0` preserves the cross-strip
adjacency conditions of a hyperprism. -/
private theorem between_of_two_ended_extension
    {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) {p : List V} {u v : V}
    (hup : u ∈ p) (hvp : v ∈ p) (huv : u ≠ v)
    (huComplete : ∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A k, G.Adj u a)
    (hvComplete : ∀ (k : Fin 3), k ≠ 0 → ∀ b ∈ B k, G.Adj v b)
    (hcross : ∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
      ∀ y ∈ A k ∪ B k ∪ C k, G.Adj z y → (z = u ∧ y ∈ A k) ∨ (z = v ∧ y ∈ B k)) :
    let A' : Fin 3 → Set V := fun k => if k = 0 then A k ∪ {u} else A k
    let B' : Fin 3 → Set V := fun k => if k = 0 then B k ∪ {v} else B k
    let C' : Fin 3 → Set V := fun k =>
      if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C k
    ∀ i j : Fin 3, i < j →
      G.IsCompleteBetween (A' i) (A' j) ∧ G.IsCompleteBetween (B' i) (B' j) ∧
      ∀ x ∈ A' i ∪ B' i ∪ C' i, ∀ y ∈ A' j ∪ B' j ∪ C' j,
        G.Adj x y → (x ∈ A' i ∧ y ∈ A' j) ∨ (x ∈ B' i ∧ y ∈ B' j) := by
  intro A' B' C' i j hij
  have hne : i ≠ j := ne_of_lt hij
  have hj0 : j ≠ 0 := by omega
  have hAj : A' j = A j := by simp only [A', hj0, ↓reduceIte]
  have hBj : B' j = B j := by simp only [B', hj0, ↓reduceIte]
  have hCj : C' j = C j := by simp only [C', hj0, ↓reduceIte]
  have hAold : ∀ k : Fin 3, A k ⊆ A' k := fun k x hx => by
    by_cases hk : k = 0
    · subst hk; simp only [A', ↓reduceIte, Set.mem_union]; exact Or.inl hx
    · simp only [A', hk, ↓reduceIte]; exact hx
  have hBold : ∀ k : Fin 3, B k ⊆ B' k := fun k x hx => by
    by_cases hk : k = 0
    · subst hk; simp only [B', ↓reduceIte, Set.mem_union]; exact Or.inl hx
    · simp only [B', hk, ↓reduceIte]; exact hx
  have hmemA : ∀ {k : Fin 3} {x : V}, x ∈ A' k → x ∈ A k ∨ (k = 0 ∧ x = u) := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [A', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hx
      exact hx.imp_right fun h => ⟨rfl, h⟩
    · simp only [A', hk, ↓reduceIte] at hx; exact Or.inl hx
  have hmemB : ∀ {k : Fin 3} {x : V}, x ∈ B' k → x ∈ B k ∨ (k = 0 ∧ x = v) := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [B', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff] at hx
      exact hx.imp_right fun h => ⟨rfl, h⟩
    · simp only [B', hk, ↓reduceIte] at hx; exact Or.inl hx
  have hmemC : ∀ {k : Fin 3} {x : V},
      x ∈ C' k → x ∈ C k ∨ (k = 0 ∧ x ∈ p ∧ x ≠ u ∧ x ≠ v) := by
    intro k x hx
    by_cases hk : k = 0
    · subst hk; simp only [C', ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq] at hx
      exact hx.imp_right fun h => ⟨rfl, h⟩
    · simp only [C', hk, ↓reduceIte] at hx; exact Or.inl hx
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    rw [hAj] at hy
    rcases hmemA hx with hx | ⟨-, rfl⟩
    · exact complete_A hH hne hx hy
    · exact huComplete j hj0 y hy
  · intro x hx y hy
    rw [hBj] at hy
    rcases hmemB hx with hx | ⟨-, rfl⟩
    · exact complete_B hH hne hx hy
    · exact hvComplete j hj0 y hy
  · intro x hx y hy hadj
    rw [hAj, hBj, hCj] at hy
    have handleOld (hxOld : x ∈ A i ∪ B i ∪ C i) :
        (x ∈ A' i ∧ y ∈ A' j) ∨ (x ∈ B' i ∧ y ∈ B' j) := by
      rcases adj_cross_of_isHyperprism hH hne hxOld hy hadj with h | h
      · exact Or.inl ⟨hAold i h.1, hAj.symm ▸ h.2⟩
      · exact Or.inr ⟨hBold i h.1, hBj.symm ▸ h.2⟩
    rcases hx with (hxA | hxB) | hxC
    · rcases hmemA hxA with hxAold | ⟨-, hxu⟩
      · exact handleOld (Or.inl (Or.inl hxAold))
      · rcases hcross x (hxu ▸ hup) j hj0 y hy hadj with h | h
        · exact Or.inl ⟨hxA, hAj.symm ▸ h.2⟩
        · exact absurd (hxu.symm.trans h.1) huv
    · rcases hmemB hxB with hxBold | ⟨-, hxv⟩
      · exact handleOld (Or.inl (Or.inr hxBold))
      · rcases hcross x (hxv ▸ hvp) j hj0 y hy hadj with h | h
        · exact absurd (h.1.symm.trans hxv) huv
        · exact Or.inr ⟨hxB, hBj.symm ▸ h.2⟩
    · rcases hmemC hxC with hxC | ⟨-, hxT⟩
      · exact handleOld (Or.inr hxC)
      · rcases hcross x hxT.1 j hj0 y hy hadj with h | h
        · exact absurd h.1 hxT.2.1
        · exact absurd h.1 hxT.2.2

/-- Every vertex of the extended strips lies on a rung of the extended hyperprism. -/
private theorem cover_of_two_ended_extension
    {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}
    (hH : IsHyperprism G A B C) {p : List V} {u v : V}
    (hup : u ∈ p) (hvp : v ∈ p)
    (hnewRung :
      let A' := fun k : Fin 3 => if k = 0 then A k ∪ {u} else A k
      let B' := fun k : Fin 3 => if k = 0 then B k ∪ {v} else B k
      let C' := fun k : Fin 3 =>
        if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C k
      ∃ q : List V, IsRungOfHyperprism G A' B' C' 0 q ∧ ∀ z ∈ p, z ∈ q) :
    let A' : Fin 3 → Set V := fun k => if k = 0 then A k ∪ {u} else A k
    let B' : Fin 3 → Set V := fun k => if k = 0 then B k ∪ {v} else B k
    let C' : Fin 3 → Set V := fun k =>
      if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C k
    ∀ i : Fin 3, ∀ x ∈ A' i ∪ B' i ∪ C' i,
      ∃ q : List V, IsRungOfHyperprism G A' B' C' i q ∧ x ∈ q := by
  have ⟨_, _, _, _, _, _, _, _, hCov, _⟩ := hH
  intro A' B' C' i x hx
  have hAold : ∀ k : Fin 3, A k ⊆ A' k := fun k y hy => by
    by_cases hk : k = 0
    · subst hk; simp only [A', ↓reduceIte, Set.mem_union]; exact Or.inl hy
    · simp only [A', hk, ↓reduceIte]; exact hy
  have hBold : ∀ k : Fin 3, B k ⊆ B' k := fun k y hy => by
    by_cases hk : k = 0
    · subst hk; simp only [B', ↓reduceIte, Set.mem_union]; exact Or.inl hy
    · simp only [B', hk, ↓reduceIte]; exact hy
  have hCold : ∀ k : Fin 3, C k ⊆ C' k := fun k y hy => by
    by_cases hk : k = 0
    · subst hk; simp only [C', ↓reduceIte, Set.mem_union]; exact Or.inl hy
    · simp only [C', hk, ↓reduceIte]; exact hy
  have liftOld (hxOld : x ∈ A i ∪ B i ∪ C i) :
      ∃ q : List V, IsRungOfHyperprism G A' B' C' i q ∧ x ∈ q := by
    obtain ⟨q, ⟨a, b, ha, hb, hq, hqC⟩, hxq⟩ := hCov i x hxOld
    exact ⟨q, ⟨a, b, hAold i ha, hBold i hb, hq, fun z hz => hCold i (hqC z hz)⟩, hxq⟩
  by_cases hi : i = 0
  · subst hi
    simp only [A', B', C', ↓reduceIte, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at hx
    rcases hx with ((hxA | rfl) | (hxB | rfl)) | (hxC | hxT)
    · exact liftOld (Or.inl (Or.inl hxA))
    · obtain ⟨q, hq, hqp⟩ := hnewRung; exact ⟨q, hq, hqp x hup⟩
    · exact liftOld (Or.inl (Or.inr hxB))
    · obtain ⟨q, hq, hqp⟩ := hnewRung; exact ⟨q, hq, hqp x hvp⟩
    · exact liftOld (Or.inr hxC)
    · obtain ⟨q, hq, hqp⟩ := hnewRung; exact ⟨q, hq, hqp x hxT.1⟩
  · exact liftOld (by simpa only [A', B', C', hi, ↓reduceIte] using hx)

/-- Let `p` be a path outside a hyperprism, and let `u ≠ v` lie on `p`, with `u` complete to `A₁ ∪
A₂` and `v` complete to `B₁ ∪ B₂`. Suppose the only edges from `p` to `S₁ ∪ S₂` go from `u` to the
`A`-sets or from `v` to the `B`-sets, and that after adding `u` to `A₀`, `v` to `B₀` and the rest of
`p` to `C₀` some new rung contains `p`. Then there is a bigger hyperprism. -/
theorem biggerHyperprism_of_two_ended_extension
    {V : Type*}
    (G : SimpleGraph V) (A B C : Fin 3 → Set V)
    (hH : IsHyperprism G A B C) (p : List V) (u v : V)
    (hup : u ∈ p) (hvp : v ∈ p) (huv : u ≠ v)
    (hout : ∀ z ∈ p, z ∉ hyperVerts A B C)
    (huComplete : ∀ (k : Fin 3), k ≠ 0 → ∀ a ∈ A k, G.Adj u a)
    (hvComplete : ∀ (k : Fin 3), k ≠ 0 → ∀ b ∈ B k, G.Adj v b)
    (hcross : ∀ z ∈ p, ∀ (k : Fin 3), k ≠ 0 →
      ∀ y ∈ A k ∪ B k ∪ C k, G.Adj z y →
        (z = u ∧ y ∈ A k) ∨ (z = v ∧ y ∈ B k))
    (hnewRung :
      let A' := fun k : Fin 3 => if k = 0 then A k ∪ {u} else A k
      let B' := fun k : Fin 3 => if k = 0 then B k ∪ {v} else B k
      let C' := fun k : Fin 3 =>
        if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C k
      ∃ q : List V, IsRungOfHyperprism G A' B' C' 0 q ∧ ∀ z ∈ p, z ∈ q) :
    BiggerHyperprism G A B C := by
  have ⟨hNE, _, _, _, _, _, _, _, _, hEv⟩ := hH
  let A' : Fin 3 → Set V := fun k => if k = 0 then A k ∪ {u} else A k
  let B' : Fin 3 → Set V := fun k => if k = 0 then B k ∪ {v} else B k
  let C' : Fin 3 → Set V := fun k =>
    if k = 0 then C k ∪ {z : V | z ∈ p ∧ z ≠ u ∧ z ≠ v} else C k
  have hAold : ∀ k : Fin 3, A k ⊆ A' k := fun k x hx => by
    by_cases hk : k = 0
    · subst hk; simp only [A', ↓reduceIte, Set.mem_union]; exact Or.inl hx
    · simp only [A', hk, ↓reduceIte]; exact hx
  have hBold : ∀ k : Fin 3, B k ⊆ B' k := fun k x hx => by
    by_cases hk : k = 0
    · subst hk; simp only [B', ↓reduceIte, Set.mem_union]; exact Or.inl hx
    · simp only [B', hk, ↓reduceIte]; exact hx
  have hCold : ∀ k : Fin 3, C k ⊆ C' k := fun k x hx => by
    by_cases hk : k = 0
    · subst hk; simp only [C', ↓reduceIte, Set.mem_union]; exact Or.inl hx
    · simp only [C', hk, ↓reduceIte]; exact hx
  obtain ⟨hAB, hAC, hBC, hAA, hBB, hCC⟩ := disjoint_of_two_ended_extension hH hup hvp huv hout
  have hbetween := between_of_two_ended_extension hH hup hvp huv huComplete hvComplete hcross
  have hcover := cover_of_two_ended_extension hH hup hvp hnewRung
  have heven : ∃ q : List V, IsRungOfHyperprism G A' B' C' 0 q ∧ Even (pathLength q) := by
    obtain ⟨q, ⟨a, b, ha, hb, hq, hqC⟩, hev⟩ := hEv
    exact ⟨q, ⟨a, b, hAold 0 ha, hBold 0 hb, hq, fun z hz => hCold 0 (hqC z hz)⟩, hev⟩
  have hH' : IsHyperprism G A' B' C' :=
    ⟨fun i => ⟨(hNE i).1.mono (hAold i), (hNE i).2.1.mono (hBold i), (hNE i).2.2.mono (hCold i)⟩,
      hAB, hAC, hBC, hAA, hBB, hCC, hbetween, hcover, heven⟩
  refine ⟨A', B', C', hH', ?_⟩
  rw [Set.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    obtain ⟨i, hi⟩ := mem_hyperVerts_iff.mp hx
    refine mem_hyperVerts_iff.mpr ⟨i, ?_⟩
    rcases hi with (hi | hi) | hi
    · exact Or.inl (Or.inl (hAold i hi))
    · exact Or.inl (Or.inr (hBold i hi))
    · exact Or.inr (hCold i hi)
  · intro heq
    have huNew : u ∈ hyperVerts A' B' C' := by
      refine mem_hyperVerts_iff.mpr ⟨0, Or.inl (Or.inl ?_)⟩
      simp only [A', ↓reduceIte, Set.mem_union]
      exact Or.inr rfl
    exact hout u hup (heq.symm ▸ huNew)

end PaperLib.PerfectGraph
