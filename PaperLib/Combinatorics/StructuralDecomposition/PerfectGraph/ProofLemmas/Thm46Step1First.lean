/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.SkewTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.BalancedRestrictNonComplete
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S04.Thm_4_3

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm46Step1First

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.SkewTools PaperLib.PerfectGraph.Types.SkewTools.SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-  Statement (1) of the proof of **4.6**, first half: the distinguished component `A₁`
    of `A` is balanced with respect to the kernel `W`.  -/
omit [DecidableEq V] [Fintype V] in
theorem balanced_first [Finite V] {G : SimpleGraph V} (hG : Berge G) {A B W A₁ : Set V}
    (hAB : IsSkewPartition G A B) (hWB : W ⊆ B) (hA₁ : IsComponent G A A₁)
    (hpath : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v →
      (∃ x ∈ A₁, G.Adj u x) → (∃ x ∈ A₁, G.Adj v x) →
      ∃ p : List V, IsPathFrom G p u v ∧ (∀ x ∈ SPGT.interior p, x ∈ A) ∧
        Even (pathLength p))
    (hantipath : ∀ u ∈ A₁, ∀ v ∈ A₁, G.Adj u v →
      (∃ w ∈ W, ¬ G.Adj u w) → (∃ w ∈ W, ¬ G.Adj v w) →
      ∃ p : List V, IsAntipathFrom G p u v ∧ (∀ x ∈ SPGT.interior p, x ∈ B) ∧
        Even (pathLength p))
    (hcon : ¬ AdmitsBalancedSkewPartition G) :
    SPGT.Balanced G A₁ W := by
  have := Fintype.ofFinite V
  classical
  have hnl : ¬ IsLooseSkewPartition G A B := by
    intro hloose
    exact hcon (PaperLib.PerfectGraph.Statements.S04.SPGT.thm_4_2 G hG ⟨A, B, hloose⟩)
  apply PaperLib.PerfectGraph.ProofLemmas.BalancedRestrictNonComplete.balanced_of_notComplete
  constructor
  · intro u v p hu hv huv hp hint hodd
    have hunbr : ∃ x ∈ A₁, G.Adj u x := by
      by_contra hn
      push Not at hn
      exact hnl ⟨hAB, Or.inl ⟨u, hWB hu, A₁, hA₁, hn⟩⟩
    have hvnbr : ∃ x ∈ A₁, G.Adj v x := by
      by_contra hn
      push Not at hn
      exact hnl ⟨hAB, Or.inl ⟨v, hWB hv, A₁, hA₁, hn⟩⟩
    obtain ⟨p', hp', hp'int, hp'even⟩ := hpath u hu v hv huv hunbr hvnbr
    exact hcon (PaperLib.PerfectGraph.Statements.S04.SPGT.thm_4_3 G hG A B hAB
      (Or.inl ⟨u, v, p, p', hWB hu, hWB hv, hp,
        (fun x hx => hA₁.1 (hint x hx).1), hodd, hp', hp'int, hp'even⟩)).2
  · intro u v p hu hv huv hp hint hodd
    have hunon : ∃ w ∈ W, ¬ G.Adj u w := by
      simp only [VertexComplete, not_forall] at hu
      obtain ⟨w, hw, hn⟩ := hu.2
      exact ⟨w, hw, hn⟩
    have hvnon : ∃ w ∈ W, ¬ G.Adj v w := by
      simp only [VertexComplete, not_forall] at hv
      obtain ⟨w, hw, hn⟩ := hv.2
      exact ⟨w, hw, hn⟩
    obtain ⟨p', hp', hp'int, hp'even⟩ :=
      hantipath u hu.1 v hv.1 huv hunon hvnon
    exact hcon (PaperLib.PerfectGraph.Statements.S04.SPGT.thm_4_3 G hG A B hAB
      (Or.inr ⟨u, v, p, p', hA₁.1 hu.1, hA₁.1 hv.1, hp,
        (fun x hx => hWB (hint x hx)), hodd, hp', hp'int, hp'even⟩)).2

end PaperLib.PerfectGraph.ProofLemmas.Thm46Step1First
