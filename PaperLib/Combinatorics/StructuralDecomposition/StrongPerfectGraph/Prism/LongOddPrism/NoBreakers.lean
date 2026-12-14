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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.ThreeOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.NineVertexEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.BalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.BalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OneBreaker
import Mathlib.Tactic.TypeStar

/-!
# No even prism or breaker

Let `G` be Berge with a long odd prism, with no appearance of `K₄` in `G` or its complement, no
proper 2-join in either, and no balanced skew partition. This file shows that neither `G` nor its
complement contains an even prism, a 1-breaker, a 2-breaker or a 3-breaker. It combines the theorems
on even prisms and on the three kinds of breaker.

## Main results

* `no_evenPrism_or_breaker`: none of these structures

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Rule out even prisms and 1-, 2-, and 3-breakers on one side (`H` or its complement). -/
private theorem no_evenPrism_or_breaker_one_side
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (hH : IsBerge H)
    (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (hnoExceptional :
      ¬ ((∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V),
          IsEvenPrism H a b P₁ P₂ P₃ ∧
            {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ P₃} = Set.univ) ∧
        Nat.card V = 9))
    (h2join : ¬ AdmitsProper2Join H)
    (hskew : ¬ AdmitsBalancedSkewPartition H) :
    (¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsEvenPrism H a b P₁ P₂ P₃) ∧
    (¬ ∃ A C B F Q : Set V, IsOneBreaker H A C B F Q) ∧
    (¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
        IsTwoBreaker H A C B a₀ R₀ b₀ Q) ∧
    (¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ x : V),
        IsThreeBreaker H A C B a₀ R₀ b₀ x) := by
  have hnoNondeg :
      ¬ ∃ (n : ℕ) (K : SimpleGraph (Fin n)) (S : Set V),
        IsAppearance H (⊤ : SimpleGraph (Fin 4)) K S ∧
          NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) K := by
    rintro ⟨n, K, S, happ, -⟩
    exact hK4 ⟨n, K, S, happ⟩
  have heven : ¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V), IsEvenPrism H a b P₁ P₂ P₃ := by
    intro h
    rcases evenPrism_or_proper2Join_or_balancedSkewPartition H hH hnoNondeg h with
      hexception | hjoin | hbalanced
    · exact hnoExceptional hexception
    · exact h2join hjoin
    · exact hskew hbalanced
  have hone : ¬ ∃ A C B F Q : Set V, IsOneBreaker H A C B F Q := fun hb =>
    hskew (balancedSkewPartition_of_oneBreaker H hH hK4 heven hb)
  have htwo : ¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
      IsTwoBreaker H A C B a₀ R₀ b₀ Q := fun hb =>
    hskew (balancedSkewPartition_of_twoBreaker H hH hK4 heven hone hb)
  have hthree : ¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ x : V),
      IsThreeBreaker H A C B a₀ R₀ b₀ x := fun hb =>
    hskew (balancedSkewPartition_of_threeBreaker H hH hK4 heven hone htwo hb)
  exact ⟨heven, hone, htwo, hthree⟩

/-- Let `G` be Berge with a long odd prism, such that `K₄` appears in neither `G` nor `Gᶜ`, neither
admits a proper 2-join, and `G` admits no balanced skew partition. Then neither `G` nor `Gᶜ`
contains an even prism, a 1-breaker, a 2-breaker or a 3-breaker. -/
theorem no_evenPrism_or_breaker
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4G : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hK4Gc : ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4)))
    (hprism : ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsLongPrism G s t R₁ R₂ R₃ ∧ IsOddPrism G s t R₁ R₂ R₃)
    (h2join : ¬ AdmitsProper2Join G ∧ ¬ AdmitsProper2Join Gᶜ)
    (hskew : ¬ AdmitsBalancedSkewPartition G) :
    (¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G a b P₁ P₂ P₃) ∧
    (¬ ∃ A C B F Q : Set V, IsOneBreaker G A C B F Q) ∧
    (¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
        IsTwoBreaker G A C B a₀ R₀ b₀ Q) ∧
    (¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ x : V),
        IsThreeBreaker G A C B a₀ R₀ b₀ x) ∧
    (¬ ∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism Gᶜ a b P₁ P₂ P₃) ∧
    (¬ ∃ A C B F Q : Set V, IsOneBreaker Gᶜ A C B F Q) ∧
    (¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
        IsTwoBreaker Gᶜ A C B a₀ R₀ b₀ Q) ∧
    (¬ ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ x : V),
        IsThreeBreaker Gᶜ A C B a₀ R₀ b₀ x) := by
  have hskewc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun hs =>
    hskew (admitsBalancedSkewPartition_compl.mp hs)
  obtain ⟨hnoExceptionalG, hnoExceptionalGc⟩ :=
    not_nine_vertex_evenPrism_of_long_odd_prism G hG hprism
  obtain ⟨hevenG, honeG, htwoG, hthreeG⟩ :=
    no_evenPrism_or_breaker_one_side G hG hK4G hnoExceptionalG h2join.1 hskew
  obtain ⟨hevenGc, honeGc, htwoGc, hthreeGc⟩ :=
    no_evenPrism_or_breaker_one_side Gᶜ hG.compl hK4Gc hnoExceptionalGc h2join.2 hskewc
  exact ⟨hevenG, honeG, htwoG, hthreeG, hevenGc, honeGc, htwoGc, hthreeGc⟩

end PaperLib.PerfectGraph
