/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Smaller systems from the same terms

In the descent for diamonds, squares and polished diamonds, many of the smaller systems use the same
terms in a new order or without one term. This file collects them. In each case the first `n + 2`
terms `x₀, …, x_{n+1}` stay, so `X_{n+1}` and `A_{n+1}` do not change. The next term is often
`x_{n+3}`. A vertex `q` with a neighbour in `A_{n+1}` that is not adjacent to `x_{n+3}` is then in
the next set of the new sequence.

## Main results

* `IsYDiamond.exists_hasSmallerSystem`: a smaller system when `x_{n+3}` has a neighbour in `A_{n+1}`
* `IsYWheelSystem.hasSmallerSystem`: a square without `x_{n+2}`, or a polished diamond in which
  `x_{n+2}` and `x_{n+3}` are exchanged
* `IsYWheelSystem.exists_isYDiamond_skip`: a diamond without `x_{n+3}`
* `IsYDiamond.exists_isPolishedYDiamond_skip`: a polished diamond without `x_{n+2}`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n : ℕ} {Y : Set V}

/-- Let `x'` be a sequence that starts with `x₀, …, x_{n+1}, x_{n+3}`. If `q` is adjacent neither to
`z` nor to `x_{n+3}` and has a neighbour in `A_{n+1}`, then `q ∈ A'_{n+2}`. -/
private theorem mem_wheelSystemA_of_congr {t : ℕ} (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x t) {x' : ℕ → V} (hx : ∀ i ≤ n + 1, x' i = x i)
    (hx2 : x' (n + 2) = x (n + 3)) {q : V} (hzq : ¬ G.Adj z q) (hq3 : ¬ G.Adj q (x (n + 3)))
    (hqA : ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q b) :
    q ∈ wheelSystemA G z A₀ x' (n + 2) :=
  hframe.mem_wheelSystemA_of_nbr (hws.subset_wheelSystemA_of_one_le hframe (Nat.succ_pos n))
    ((wheelSystemX_congr hx le_rfl).symm.subset.trans (wheelSystemX_mono x' (Nat.le_succ _))) hzq
    (fun h => hq3 (hx2 ▸ h _ (self_mem_wheelSystemX x' le_rfl))) hqA

/-! ### A diamond whose last two terms reach `A_{n+1}` -/

/-- Let `x₀, …, x_{n+4}` be a `Y`-diamond such that `x_{n+3}` and `x_{n+4}` have neighbours in
`A_{n+1}` and `x_{n+3}` is not `X_{n+1}`-complete. Then leaving out `x_{n+2}` gives a `Y`-diamond.
-/
private theorem IsYDiamond.isYDiamond_skip (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (h3X : ¬ VertexComplete G (x (n + 3)) (wheelSystemX x (n + 1)))
    (h4A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 4)) a)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a) :
    IsYDiamond G z A₀ (skipTerm x (n + 2)) (n + 3) Y := by
  have hX := wheelSystemX_skipTerm x (Nat.lt_succ_self (n + 1))
  have hA := wheelSystemA_skipTerm G z A₀ x (Nat.lt_succ_self (n + 1))
  have h2 : skipTerm x (n + 2) (n + 2) = x (n + 3) := skipTerm_of_le x le_rfl
  have h3 : skipTerm x (n + 2) (n + 3) = x (n + 4) := skipTerm_of_le x (Nat.le_succ _)
  refine ⟨hd.toIsYWheelSystem.skip (by omega) (by omega) (by omega) (fun i hi hit => ?_)
    fun i hi hit => ?_, ?_, ?_⟩
  · obtain rfl | rfl : i = n + 1 ∨ i = n + 2 := by omega
    exacts [exists_adj_wheelSystemA_skipTerm (Nat.lt_succ_self _) le_rfl h3A,
      exists_adj_wheelSystemA_skipTerm (Nat.lt_succ_self _) (Nat.le_succ _) h4A]
  · obtain rfl | rfl : i = n + 1 ∨ i = n + 2 := by omega
    · rwa [hX]
    · exact fun h => hd.not_adj_last (h2 ▸ h _ (self_mem_wheelSystemX _ le_rfl))
  · rw [h3]
    exact hX.symm ▸ vertexComplete_wheelSystemX_mono (Nat.le_succ _) hd.vertexComplete_last
  · rw [h3]
    exact hA.symm ▸ h4A

/-- Let `x₀, …, x_{n+4}` be a `Y`-diamond, and suppose `x_{n+3}` has a neighbour in `A_{n+1}`.
Suppose also that `x_{n+4}` has a neighbour in `A_{n+1}`, or that some vertex of `A_{n+2}` adjacent
to both `x_{n+4}` and `x_{n+3}` has one. Then for some `Y' ⊇ Y` there is a diamond or square that is
smaller than one of height `n + 4`, as in `HasSmallerSystem`. If `x_{n+3}` is `X_{n+1}`-complete,
then `x_{n+4}` moves to the hub and we get a diamond of height `n + 3`. Otherwise `x_{n+2}` is left
out, or the diamond itself is polished. -/
theorem IsYDiamond.exists_hasSmallerSystem (hd : IsYDiamond G z A₀ x (n + 4) Y)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a)
    (h : (∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 4)) a) ∨
      ∃ a ∈ wheelSystemA G z A₀ x (n + 2), G.Adj a (x (n + 4)) ∧ G.Adj a (x (n + 3)) ∧
        ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj a b) :
    ∃ Y' : Set V, Y ⊆ Y' ∧ HasSmallerSystem G z A₀ (n + 4) Y' := by
  by_cases h3X : VertexComplete G (x (n + 3)) (wheelSystemX x (n + 1))
  · exact ⟨_, Set.subset_union_left, Or.inl ⟨x, hd.union_singleton h3X h3A⟩⟩
  refine ⟨Y, subset_rfl, ?_⟩
  by_cases h4A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 4)) a
  · exact Or.inl ⟨_, hd.isYDiamond_skip h3X h4A h3A⟩
  · exact Or.inr (Or.inr ⟨x, hd, by omega, h3X, fun a ha hadj => h4A ⟨a, ha, hadj⟩, h3A,
      h.resolve_left h4A⟩)

/-! ### A square or a polished diamond of height `n + 4` -/

/-- Let `x₀, …, x_{n+4}` and `Y` satisfy the conditions of `IsYWheelSystem`. Suppose `x_{n+4}` is
adjacent to `x_{n+3}` and has no neighbour in `A_{n+1}`. Let `q` be a nonneighbour of `z` that is
adjacent to `x_{n+4}`, not adjacent to `x_{n+3}`, and has a neighbour in `A_{n+1}`. If `x_{n+3}` has
a neighbour in `A_{n+1}` and neither `x_{n+3}` nor `x_{n+4}` is `X_{n+1}`-complete, then leaving out
`x_{n+2}` gives a `Y`-square. -/
private theorem IsYWheelSystem.isYSquare_skip (hframe : IsFrame G z A₀)
    (hY : IsYWheelSystem G z A₀ x (n + 4) Y) (h43 : G.Adj (x (n + 4)) (x (n + 3)))
    (h4A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 4)) a) {q : V}
    (hzq : ¬ G.Adj z q) (hq4 : G.Adj q (x (n + 4))) (hq3 : ¬ G.Adj q (x (n + 3)))
    (hqA : ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q b)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a)
    (h3X : ¬ VertexComplete G (x (n + 3)) (wheelSystemX x (n + 1)))
    (h4X : ¬ VertexComplete G (x (n + 4)) (wheelSystemX x (n + 1))) :
    IsYSquare G z A₀ (skipTerm x (n + 2)) (n + 3) Y := by
  have hX := wheelSystemX_skipTerm x (Nat.lt_succ_self (n + 1))
  have hA := wheelSystemA_skipTerm G z A₀ x (Nat.lt_succ_self (n + 1))
  have h2 : skipTerm x (n + 2) (n + 2) = x (n + 3) := skipTerm_of_le x le_rfl
  have h3 : skipTerm x (n + 2) (n + 3) = x (n + 4) := skipTerm_of_le x (Nat.le_succ _)
  have hqA' := mem_wheelSystemA_of_congr hframe hY.isWheelSystem
    (fun i hi => skipTerm_of_lt x (Nat.lt_succ_of_le hi)) h2 hzq hq3 hqA
  refine ⟨hY.skip (by omega) (by omega) (by omega) (fun i hi hit => ?_) fun i hi hit => ?_, ?_, ?_,
    q, hqA', h3.symm ▸ hq4, ?_⟩
  · obtain rfl | rfl : i = n + 1 ∨ i = n + 2 := by omega
    exacts [exists_adj_wheelSystemA_skipTerm (Nat.lt_succ_self _) le_rfl h3A, ⟨q, hqA', hq4.symm⟩]
  · obtain rfl | rfl : i = n + 1 ∨ i = n + 2 := by omega
    · rwa [hX]
    · exact fun h => h4X (hX ▸ vertexComplete_wheelSystemX_mono (Nat.le_succ _) h)
  · exact h3.symm ▸ h2.symm ▸ h43
  · exact h3.symm ▸ hA.symm ▸ h4A
  · exact hA.symm ▸ hqA

/-- Let `x₀, …, x_{n+4}` and `Y` satisfy the conditions of `IsYWheelSystem`. Suppose `x_{n+4}` is
adjacent to `x_{n+3}`, has no neighbour in `A_{n+1}`, and is `X_{n+1}`-complete. Let `q` be a
nonneighbour of `z` that is adjacent to `x_{n+4}`, not adjacent to `x_{n+3}`, `X_{n+2}`-complete,
and has a neighbour in `A_{n+1}`. If `x_{n+3}` has a neighbour in `A_{n+1}` and is not
`X_{n+1}`-complete, then exchanging `x_{n+2}` and `x_{n+3}` gives a polished `Y`-diamond. -/
private theorem IsYWheelSystem.isPolishedYDiamond_swap (hframe : IsFrame G z A₀)
    (hY : IsYWheelSystem G z A₀ x (n + 4) Y) (h43 : G.Adj (x (n + 4)) (x (n + 3)))
    (h4A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 4)) a) {q : V}
    (hzq : ¬ G.Adj z q) (hq4 : G.Adj q (x (n + 4)))
    (hqX : VertexComplete G q (wheelSystemX x (n + 2))) (hq3 : ¬ G.Adj q (x (n + 3)))
    (hqA : ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q b)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a)
    (h3X : ¬ VertexComplete G (x (n + 3)) (wheelSystemX x (n + 1)))
    (h4X : VertexComplete G (x (n + 4)) (wheelSystemX x (n + 1))) :
    IsPolishedYDiamond G z A₀ (x ∘ Equiv.swap (n + 2) (n + 3)) (n + 4) Y := by
  have hws := hY.isWheelSystem
  have hx (i : ℕ) (hi : i ≤ n + 1) : (x ∘ Equiv.swap (n + 2) (n + 3)) i = x i :=
    comp_swap_of_le x hi
  have h2 : (x ∘ Equiv.swap (n + 2) (n + 3)) (n + 2) = x (n + 3) :=
    congrArg x (Equiv.swap_apply_left _ _)
  have h3 : (x ∘ Equiv.swap (n + 2) (n + 3)) (n + 3) = x (n + 2) :=
    congrArg x (Equiv.swap_apply_right _ _)
  have h4 : (x ∘ Equiv.swap (n + 2) (n + 3)) (n + 4) = x (n + 4) :=
    comp_swap_of_lt x (Nat.lt_succ_self _)
  have hX := wheelSystemX_congr hx le_rfl
  have hA := wheelSystemA_congr (G := G) (z := z) (A₀ := A₀) hx le_rfl
  have hqA' := mem_wheelSystemA_of_congr hframe hws hx h2 hzq hq3 hqA
  refine ⟨⟨hY.swap (Nat.succ_pos n) (Nat.lt_succ_self _) h3A h3X, ?_, q, hqA', h4.symm ▸ hq4.symm⟩,
    by omega, ?_, h4.symm ▸ hA.symm ▸ h4A, ?_, q, hqA', h4.symm ▸ hq4,
    h3.symm ▸ hqX _ (self_mem_wheelSystemX x le_rfl), hA.symm ▸ hqA⟩
  · rw [h4]
    exact vertexComplete_wheelSystemX_of_adj le_rfl (hX.symm ▸ h4X) (h2.symm ▸ h43)
  · exact h3.symm ▸ hX.symm ▸ hws.not_vertexComplete (n + 2) (by omega) (by omega)
  · exact h3.symm ▸ hA.symm ▸ hws.exists_nbr_wheelSystemA hframe (by omega) (by omega) le_rfl

/-- Let `(z, A₀)` be a frame, and let `x₀, …, x_{n+4}` and `Y` satisfy the conditions of
`IsYWheelSystem`. Suppose `x_{n+4}` is adjacent to `x_{n+3}` and has no neighbour in `A_{n+1}`,
while `x_{n+3}` has one and is not `X_{n+1}`-complete. Let `q` be a nonneighbour of `z` that is
adjacent to `x_{n+4}`, not adjacent to `x_{n+3}`, `X_{n+2}`-complete, and has a neighbour in
`A_{n+1}`. Then `HasSmallerSystem` holds for `Y` and the height `n + 4`. There is a polished
`Y`-diamond of height `n + 4` if `x_{n+4}` is `X_{n+1}`-complete, and a `Y`-square of height `n + 3`
otherwise. -/
theorem IsYWheelSystem.hasSmallerSystem (hframe : IsFrame G z A₀)
    (hY : IsYWheelSystem G z A₀ x (n + 4) Y) (h43 : G.Adj (x (n + 4)) (x (n + 3)))
    (h4A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 4)) a) {q : V}
    (hzq : ¬ G.Adj z q) (hq4 : G.Adj q (x (n + 4)))
    (hqX : VertexComplete G q (wheelSystemX x (n + 2))) (hq3 : ¬ G.Adj q (x (n + 3)))
    (hqA : ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q b)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a)
    (h3X : ¬ VertexComplete G (x (n + 3)) (wheelSystemX x (n + 1))) :
    HasSmallerSystem G z A₀ (n + 4) Y := by
  by_cases h4X : VertexComplete G (x (n + 4)) (wheelSystemX x (n + 1))
  · exact Or.inr (Or.inr ⟨_, hY.isPolishedYDiamond_swap hframe h43 h4A hzq hq4 hqX hq3 hqA h3A h3X
      h4X⟩)
  · exact Or.inr (Or.inl ⟨_, hY.isYSquare_skip hframe h43 h4A hzq hq4 hq3 hqA h3A h3X h4X⟩)

/-! ### Two diamonds for the descent from height `n + 5` -/

/-- Let `x₀, …, x_{n+4}` and `Y` satisfy the conditions of `IsYWheelSystem`. Suppose `x_{n+4}` is
`X_{n+1}`-complete but not `X_{n+2}`-complete, and has a neighbour in `A_{n+1}`. Then leaving out
`x_{n+3}` gives a `Y`-diamond. -/
theorem IsYWheelSystem.exists_isYDiamond_skip (hY : IsYWheelSystem G z A₀ x (n + 4) Y)
    (h4X' : ¬ VertexComplete G (x (n + 4)) (wheelSystemX x (n + 2)))
    (h4X : VertexComplete G (x (n + 4)) (wheelSystemX x (n + 1)))
    (h4A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 4)) a) :
    ∃ x' : ℕ → V, IsYDiamond G z A₀ x' (n + 3) Y := by
  have hn : n + 1 < n + 3 := by omega
  have h3 : skipTerm x (n + 3) (n + 3) = x (n + 4) := skipTerm_of_le x le_rfl
  refine ⟨skipTerm x (n + 3), hY.skip (by omega) (by omega) (by omega) (fun i hi hit => ?_)
    fun i hi hit => ?_, ?_, ?_⟩
  · obtain rfl : i = n + 2 := by omega
    exact exists_adj_wheelSystemA_skipTerm (by omega) (Nat.le_succ _) h4A
  · obtain rfl : i = n + 2 := by omega
    rwa [wheelSystemX_skipTerm x (Nat.lt_succ_self _)]
  · exact h3.symm ▸ (wheelSystemX_skipTerm x hn).symm ▸ h4X
  · exact h3.symm ▸ (wheelSystemA_skipTerm G z A₀ x hn).symm ▸ h4A

/-- Let `(z, A₀)` be a frame, and let `x₀, …, x_{n+5}` be a `Y`-diamond. Suppose `x_{n+5}` has no
neighbour in `A_{n+1}`, while `x_{n+3}` and `x_{n+4}` have neighbours in `A_{n+1}` and are not
`X_{n+1}`-complete. Let `q` be a nonneighbour of `z` that is adjacent to `x_{n+5}` and `x_{n+4}`,
not adjacent to `x_{n+3}`, and has a neighbour in `A_{n+1}`. Then leaving out `x_{n+2}` gives a
polished `Y`-diamond. -/
theorem IsYDiamond.exists_isPolishedYDiamond_skip (hframe : IsFrame G z A₀)
    (hd : IsYDiamond G z A₀ x (n + 5) Y)
    (h5A : ∀ a ∈ wheelSystemA G z A₀ x (n + 1), ¬ G.Adj (x (n + 5)) a)
    (h3A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 3)) a)
    (h3X : ¬ VertexComplete G (x (n + 3)) (wheelSystemX x (n + 1)))
    (h4A : ∃ a ∈ wheelSystemA G z A₀ x (n + 1), G.Adj (x (n + 4)) a)
    (h4X : ¬ VertexComplete G (x (n + 4)) (wheelSystemX x (n + 1))) {q : V}
    (hzq : ¬ G.Adj z q) (hq5 : G.Adj q (x (n + 5))) (hq4 : G.Adj q (x (n + 4)))
    (hq3 : ¬ G.Adj q (x (n + 3))) (hqA : ∃ b ∈ wheelSystemA G z A₀ x (n + 1), G.Adj q b) :
    ∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' (n + 4) Y := by
  have h5X : VertexComplete G (x (n + 5)) (wheelSystemX x (n + 3)) := hd.vertexComplete_last
  have hX := wheelSystemX_skipTerm x (Nat.lt_succ_self (n + 1))
  have hA := wheelSystemA_skipTerm G z A₀ x (Nat.lt_succ_self (n + 1))
  have h2 : skipTerm x (n + 2) (n + 2) = x (n + 3) := skipTerm_of_le x le_rfl
  have h3 : skipTerm x (n + 2) (n + 3) = x (n + 4) := skipTerm_of_le x (by omega)
  have h4 : skipTerm x (n + 2) (n + 4) = x (n + 5) := skipTerm_of_le x (by omega)
  have hqA' := mem_wheelSystemA_of_congr hframe hd.isWheelSystem
    (fun i hi => skipTerm_of_lt x (Nat.lt_succ_of_le hi)) h2 hzq hq3 hqA
  refine ⟨skipTerm x (n + 2), ⟨hd.toIsYWheelSystem.skip (by omega) (by omega) (by omega)
    (fun i hi hit => ?_) fun i hi hit => ?_, ?_, q, hqA', h4.symm ▸ hq5.symm⟩, by omega,
    h3.symm ▸ hX.symm ▸ h4X, h4.symm ▸ hA.symm ▸ h5A, h3.symm ▸ hA.symm ▸ h4A, q, hqA',
    h4.symm ▸ hq5, h3.symm ▸ hq4, hA.symm ▸ hqA⟩
  · obtain rfl | rfl | rfl : i = n + 1 ∨ i = n + 2 ∨ i = n + 3 := by omega
    exacts [exists_adj_wheelSystemA_skipTerm (Nat.lt_succ_self _) le_rfl h3A,
      exists_adj_wheelSystemA_skipTerm (Nat.lt_succ_self _) (Nat.le_succ _) h4A,
      ⟨q, wheelSystemA_mono (Nat.le_succ _) hqA', hq5.symm⟩]
  · obtain rfl | rfl | rfl : i = n + 1 ∨ i = n + 2 ∨ i = n + 3 := by omega
    · rwa [hX]
    · exact fun h => h4X (hX ▸ vertexComplete_wheelSystemX_mono (Nat.le_succ _) h)
    · exact fun h => hd.not_adj_last (h3 ▸ h _ (self_mem_wheelSystemX _ le_rfl))
  · rw [h4]
    exact vertexComplete_wheelSystemX_of_adj le_rfl
      (hX.symm ▸ vertexComplete_wheelSystemX_mono (by omega) h5X)
      (h2.symm ▸ h5X _ (self_mem_wheelSystemX x le_rfl))

end PaperLib.PerfectGraph
