/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm125Case2Finish
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm125Case3Finish
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.StaircaseLeftRightSymmetry

@[expose] public section


/-! # Case (4) of Theorem 12.5 by left--right symmetry -/

namespace PaperLib.PerfectGraph.ProofLemmas.Thm125Case4

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.Staircases PaperLib.PerfectGraph.Types.Staircases.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Case (4), obtained from case (2) by exchanging the two strip ends and reversing both
the banister and the antipath. -/
theorem case4 [Finite V]
    (G : SimpleGraph V) (hG : Berge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B a₀ R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ b₀ w)
    (hq₁ : LeftDiagonal G A C B a₀ R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ b₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ b₀ qk ∧
      ¬ LeftDiagonal G A C B a₀ R₀ b₀ qk)
    (hqa₀ : ¬ G.Adj q₁ a₀) (hqkb₀ : G.Adj qk b₀) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  classical
  have := Fintype.ofFinite V
  have hKswap :=
    PaperLib.PerfectGraph.ProofLemmas.StaircaseLeftRightSymmetry.stronglyMaximalStaircase_swap.mp hK
  have hqrev : IsAntipathFrom G q.reverse qk q₁ :=
    PaperLib.PerfectGraph.ProofLemmas.PathBasics.isPathFrom_reverse hq
  have hqintSwap : ∀ w ∈ interior q.reverse,
      LeftDiagonal G B C A b₀ R₀.reverse a₀ w ∧
        RightDiagonal G B C A b₀ R₀.reverse a₀ w := by
    intro w hw
    have ho := hqint w (PaperLib.PerfectGraph.ProofLemmas.PathBasics.mem_interior_reverse.mp hw)
    exact ⟨PaperLib.PerfectGraph.ProofLemmas.Thm125Case3Finish.rightDiagonal_swap.mp ho.2,
      PaperLib.PerfectGraph.ProofLemmas.Thm125Case3Finish.leftDiagonal_swap.mp ho.1⟩
  have hqkSwap : LeftDiagonal G B C A b₀ R₀.reverse a₀ qk ∧
      ¬ RightDiagonal G B C A b₀ R₀.reverse a₀ qk :=
    ⟨PaperLib.PerfectGraph.ProofLemmas.Thm125Case3Finish.rightDiagonal_swap.mp hqk.1,
      fun h => hqk.2 (PaperLib.PerfectGraph.ProofLemmas.Thm125Case3Finish.leftDiagonal_swap.mpr h)⟩
  have hq₁Swap : RightDiagonal G B C A b₀ R₀.reverse a₀ q₁ ∧
      ¬ LeftDiagonal G B C A b₀ R₀.reverse a₀ q₁ :=
    ⟨PaperLib.PerfectGraph.ProofLemmas.Thm125Case3Finish.leftDiagonal_swap.mp hq₁.1,
      fun h => hq₁.2 (PaperLib.PerfectGraph.ProofLemmas.Thm125Case3Finish.rightDiagonal_swap.mpr h)⟩
  have hs := PaperLib.PerfectGraph.ProofLemmas.Thm125Case2Finish.case2 G hG hK4 hprism hbreaker
    B C A b₀ a₀ R₀.reverse hKswap q.reverse qk q₁ hqrev hqintSwap hqkSwap hq₁Swap
      hqkb₀ hqa₀
  exact ⟨PaperLib.PerfectGraph.ProofLemmas.StaircaseLeftRightSymmetry.isLeftStar_swap.mpr hs.2,
    PaperLib.PerfectGraph.ProofLemmas.StaircaseLeftRightSymmetry.isRightStar_swap.mpr hs.1⟩

end PaperLib.PerfectGraph.ProofLemmas.Thm125Case4
