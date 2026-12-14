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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.FromPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.OddBanisterPrism
import Mathlib.Tactic.TypeStar

/-!
# A long odd prism gives a strongly maximal staircase

Let `G` be Berge and contain a long odd prism, while neither `G` nor its complement contains an even
prism. This file shows that `G` or its complement has a strongly maximal staircase whose rung `R₀`
is odd with length at least three. It starts the proof of the result on long odd prisms.

## Main results

* `exists_strong_staircase_of_long_odd_prism`: the staircase

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A long odd prism in a Berge graph yields an initial staircase. -/
private theorem exists_isStaircase_of_long_odd_prism
    {V : Type*} (G : SimpleGraph V) (hG : IsBerge G)
    {s t : Fin 3 → V} {R₁ R₂ R₃ : List V}
    (hlong : IsLongPrism G s t R₁ R₂ R₃) (hoddPrism : IsOddPrism G s t R₁ R₂ R₃) :
    ∃ (A C B : Set V) (a₀ b₀ : V) (R₀ : List V), IsStaircase G A C B a₀ R₀ b₀ := by
  have hpar := formPrism_rungs_same_parity G hG s t R₁ R₂ R₃ hlong.1
  have hodd₁ : Odd (pathLength R₁) := Nat.not_even_iff_odd.mp fun he₁ =>
    hoddPrism.2 ⟨he₁, hpar.1.mp he₁, hpar.2.mp he₁⟩
  have hodd₂ : Odd (pathLength R₂) := Nat.not_even_iff_odd.mp fun he₂ =>
    have he₁ := hpar.1.mpr he₂
    hoddPrism.2 ⟨he₁, he₂, hpar.2.mp he₁⟩
  have hodd₃ : Odd (pathLength R₃) := Nat.not_even_iff_odd.mp fun he₃ =>
    have he₁ := hpar.2.mpr he₃
    hoddPrism.2 ⟨he₁, hpar.1.mp he₁, he₃⟩
  have of_rung (k i j : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
      (hodd : Odd (pathLength (![R₁, R₂, R₃] k))) (hge : 2 ≤ pathLength (![R₁, R₂, R₃] k)) :
      ∃ (A C B : Set V) (a₀ b₀ : V) (R₀ : List V), IsStaircase G A C B a₀ R₀ b₀ := by
    obtain ⟨q, hq⟩ := hodd
    obtain ⟨A, C, B, hstairs⟩ := exists_isStaircase_of_formPrism
      (R := ![R₁, R₂, R₃]) hlong.1 hki hkj hij (by omega)
    exact ⟨A, C, B, s k, t k, ![R₁, R₂, R₃] k, hstairs⟩
  rcases hlong.2 with hlong₁ | hlong₂ | hlong₃
  · exact of_rung 0 1 2 (by decide) (by decide) (by decide) hodd₁ hlong₁
  · exact of_rung 1 0 2 (by decide) (by decide) (by decide) hodd₂ hlong₂
  · exact of_rung 2 0 1 (by decide) (by decide) (by decide) hodd₃ hlong₃

/-- Let `G` be Berge with a long odd prism, and suppose neither `G` nor `Gᶜ` contains an even prism.
Then `G` or `Gᶜ` has a strongly maximal staircase whose rung `R₀` has odd length at least three. -/
theorem exists_strong_staircase_of_long_odd_prism
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hprism : ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsLongPrism G s t R₁ R₂ R₃ ∧ IsOddPrism G s t R₁ R₂ R₃)
    (hevenG : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    (hevenGc : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism Gᶜ s t R₁ R₂ R₃) :
    ∃ (H : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V),
      (H = G ∨ H = Gᶜ) ∧
      StronglyMaximalStaircase H A C B a₀ R₀ b₀ ∧
      Odd (pathLength R₀) ∧
      3 ≤ pathLength R₀ := by
  classical
  obtain ⟨s, t, R₁, R₂, R₃, hlong, hoddPrism⟩ := hprism
  have hinitial := exists_isStaircase_of_long_odd_prism G hG hlong hoddPrism
  -- Choose a staircase whose strip vertex set has maximum cardinality among staircases in
  -- `G` and in `Gᶜ`. This gives ordinary maximality and the complement clause simultaneously.
  set ℳ : Set ℕ :=
    {n | ∃ (H : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V),
      (H = G ∨ H = Gᶜ) ∧ IsStaircase H A C B a₀ R₀ b₀ ∧
        (A ∪ B ∪ C).ncard = n}
  have hℳne : ℳ.Nonempty := by
    obtain ⟨A, C, B, a₀, b₀, R₀, hstairs⟩ := hinitial
    exact ⟨(A ∪ B ∪ C).ncard, G, A, C, B, a₀, b₀, R₀, Or.inl rfl, hstairs, rfl⟩
  have hℳbdd : BddAbove ℳ := by
    refine ⟨Nat.card V, ?_⟩
    rintro n ⟨H, A, C, B, a₀, b₀, R₀, -, -, rfl⟩
    exact Set.ncard_le_card _
  obtain ⟨H, A, C, B, a₀, b₀, R₀, hHG, hstairs, hcard⟩ : sSup ℳ ∈ ℳ :=
    Nat.sSup_mem hℳne hℳbdd
  have hmaxCard : ∀ (H' : SimpleGraph V) (A' C' B' : Set V)
      (a₀' b₀' : V) (R₀' : List V),
      (H' = G ∨ H' = Gᶜ) → IsStaircase H' A' C' B' a₀' R₀' b₀' →
        (A' ∪ B' ∪ C').ncard ≤ (A ∪ B ∪ C).ncard := by
    intro H' A' C' B' a₀' b₀' R₀' hH' hstairs'
    have hmem : (A' ∪ B' ∪ C').ncard ∈ ℳ :=
      ⟨H', A', C', B', a₀', b₀', R₀', hH', hstairs', rfl⟩
    rw [hcard]
    exact le_csSup hℳbdd hmem
  have hmaximal : MaximalStaircase H A C B a₀ R₀ b₀ := by
    refine ⟨hstairs, ?_⟩
    rintro ⟨A', C', B', a₀', R₀', b₀', hstairs', -, -, -, hstrict⟩
    have hle := hmaxCard H A' C' B' a₀' b₀' R₀' hHG hstairs'
    have hlt : (A ∪ B ∪ C).ncard < (A' ∪ B' ∪ C').ncard :=
      Set.ncard_lt_ncard hstrict (Set.toFinite _)
    omega
  have hstrong : StronglyMaximalStaircase H A C B a₀ R₀ b₀ := by
    refine ⟨hmaximal, ?_⟩
    by_cases hC : C.Nonempty
    · exact Or.inl hC
    · refine Or.inr ?_
      rintro ⟨A', C', B', a₀', R₀', b₀', hstairs', hstrict⟩
      have hcompl : Hᶜ = G ∨ Hᶜ = Gᶜ := by
        rcases hHG with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (compl_compl G)
      have hle := hmaxCard Hᶜ A' C' B' a₀' b₀' R₀' hcompl hstairs'
      have hlt : (A ∪ B ∪ C).ncard < (A' ∪ B' ∪ C').ncard :=
        Set.ncard_lt_ncard hstrict (Set.toFinite _)
      omega
  have hHBerge : IsBerge H := by
    rcases hHG with rfl | rfl
    · exact hG
    · exact hG.compl
  have hNoEvenH : ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
      IsEvenPrism H alpha beta P₁ P₂ P₃ := by
    rcases hHG with rfl | rfl
    · exact hevenG
    · exact hevenGc
  obtain ⟨v, hvA⟩ := hstairs.stepConnected.nonempty.1
  obtain ⟨a₁, Q₁, b₁, a₂, Q₂, b₂, hstep, -⟩ :=
    hstairs.stepConnected.exists_step v (Or.inl (Or.inl hvA))
  obtain ⟨-, hRodd, -⟩ := formPrism_odd_of_step_banister
    H A C B a₀ b₀ a₁ b₁ a₂ b₂ R₀ Q₁ Q₂ hstairs hstep hHBerge hNoEvenH
  exact ⟨H, A, C, B, a₀, b₀, R₀, hHG, hstrong, hRodd, hstairs.three_le_length⟩

end PaperLib.PerfectGraph
