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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import Mathlib.Tactic.TypeStar

/-!
# A step and the banister form an odd prism

A staircase consists of a strip `(A, C, B)` and a banister path `a₀-R₀-b₀` attached to its ends. A
step `a₁-R₁-b₁, a₂-R₂-b₂` of the strip, together with the banister `a₀-R₀-b₀`, forms a prism. This
file shows that in a Berge graph with no even prism this prism is odd, so all three paths have odd
length.

## Main results

* `formPrism_odd_of_step_banister`: the odd prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

private theorem banister_rung_edges_2
    {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a b : V}
    {R₀ R : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hr : IsRungOfStrip G A C B a R b) :
    ∀ u ∈ R₀, ∀ w ∈ R,
      (G.Adj u w ↔ (u = a₀ ∧ w = a) ∨ (u = b₀ ∧ w = b)) := by
  obtain ⟨hR₀path, _, hLS, hRS, hR₀int⟩ := hban
  intro u hu w hw
  constructor
  · intro hadj
    have hwS : w ∈ A ∪ B ∪ C := IsRungOfStrip.mem_strip hr w hw
    by_cases hua : u = a₀
    · subst u
      refine Or.inl ⟨rfl, ?_⟩
      rcases hwS with (hwA | hwB) | hwC
      · exact hr.eq_left w hw hwA
      · exact absurd hadj (hLS.anticomplete w (Or.inl hwB))
      · exact absurd hadj (hLS.anticomplete w (Or.inr hwC))
    by_cases hub : u = b₀
    · subst u
      refine Or.inr ⟨rfl, ?_⟩
      rcases hwS with (hwA | hwB) | hwC
      · exact absurd hadj (hRS.anticomplete w (Or.inl hwA))
      · exact hr.eq_right w hw hwB
      · exact absurd hadj (hRS.anticomplete w (Or.inr hwC))
    · exact absurd hadj (hR₀int
          ((mem_interior_iff_of_pathFrom hR₀path).mpr
            ⟨hu, hua, hub⟩) hwS)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hLS.complete w hr.left_mem
    · exact hRS.complete w hr.right_mem

/-- Let `G` be Berge with no even prism, let `(A, C, B)` with banister `a₀-R₀-b₀` be a staircase,
and let `a₁-R₁-b₁, a₂-R₂-b₂` be a step. Then `R₀, R₁, R₂` form a prism with triangles `{a₀, a₁, a₂}`
and `{b₀, b₁, b₂}`, and all three paths have odd length. -/
theorem formPrism_odd_of_step_banister
    {V : Type*}
    (G : SimpleGraph V) (A C B : Set V)
    (a₀ b₀ a₁ b₁ a₂ b₂ : V) (R₀ R₁ R₂ : List V)
    (hStaircase : IsStaircase G A C B a₀ R₀ b₀)
    (hStep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hBerge : IsBerge G)
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃) :
    FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ ∧
      Odd (pathLength R₀) ∧ Odd (pathLength R₁) ∧ Odd (pathLength R₂) := by
  classical
  obtain ⟨hSC, hban, _⟩ := hStaircase
  obtain ⟨⟨hdAB, _, _⟩, _, _, _, _⟩ := hSC
  have hban' := hban
  obtain ⟨hR₀path, _, hLS, hRS, _⟩ := hban'
  obtain ⟨hr₁, hr₂, _, hcross12⟩ := hStep
  have ha₁A : a₁ ∈ A := hr₁.left_mem
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have ha₂A : a₂ ∈ A := hr₂.left_mem
  have hb₂B : b₂ ∈ B := hr₂.right_mem
  have ha₁R₁ : a₁ ∈ R₁ :=
    (isPathFrom_ends_mem hr₁.isPathFrom).1
  have hb₁R₁ : b₁ ∈ R₁ :=
    (isPathFrom_ends_mem hr₁.isPathFrom).2
  have ha₂R₂ : a₂ ∈ R₂ :=
    (isPathFrom_ends_mem hr₂.isPathFrom).1
  have hb₂R₂ : b₂ ∈ R₂ :=
    (isPathFrom_ends_mem hr₂.isPathFrom).2
  have hAdj_a0a1 : G.Adj a₀ a₁ := hLS.complete a₁ ha₁A
  have hAdj_a0a2 : G.Adj a₀ a₂ := hLS.complete a₂ ha₂A
  have hAdj_a1a2 : G.Adj a₁ a₂ :=
    (hcross12 a₁ ha₁R₁ a₂ ha₂R₂).mpr (Or.inl ⟨rfl, rfl⟩)
  have hAdj_b0b1 : G.Adj b₀ b₁ := hRS.complete b₁ hb₁B
  have hAdj_b0b2 : G.Adj b₀ b₂ := hRS.complete b₂ hb₂B
  have hAdj_b1b2 : G.Adj b₁ b₂ :=
    (hcross12 b₁ hb₁R₁ b₂ hb₂R₂).mpr (Or.inr ⟨rfl, rfl⟩)
  have hne_a0b0 : a₀ ≠ b₀ := by
    intro hc
    exact hRS.anticomplete a₁ (Or.inl ha₁A) (by rw [← hc]; exact hAdj_a0a1)
  have hne_a0b1 : a₀ ≠ b₁ := by
    intro hc
    exact hLS.notMem (by rw [hc]; exact Or.inl (Or.inr hb₁B))
  have hne_a0b2 : a₀ ≠ b₂ := by
    intro hc
    exact hLS.notMem (by rw [hc]; exact Or.inl (Or.inr hb₂B))
  have hne_a1b0 : a₁ ≠ b₀ := by
    intro hc
    exact hRS.notMem (by rw [← hc]; exact Or.inl (Or.inl ha₁A))
  have hne_a2b0 : a₂ ≠ b₀ := by
    intro hc
    exact hRS.notMem (by rw [← hc]; exact Or.inl (Or.inl ha₂A))
  have hne_a1b1 : a₁ ≠ b₁ := by
    intro hc
    exact Set.disjoint_left.mp hdAB ha₁A (by rw [← hc] at hb₁B; exact hb₁B)
  have hne_a1b2 : a₁ ≠ b₂ := by
    intro hc
    exact Set.disjoint_left.mp hdAB ha₁A (by rw [← hc] at hb₂B; exact hb₂B)
  have hne_a2b1 : a₂ ≠ b₁ := by
    intro hc
    exact Set.disjoint_left.mp hdAB ha₂A (by rw [← hc] at hb₁B; exact hb₁B)
  have hne_a2b2 : a₂ ≠ b₂ := by
    intro hc
    exact Set.disjoint_left.mp hdAB ha₂A (by rw [← hc] at hb₂B; exact hb₂B)
  have hcross01 : ∀ u ∈ R₀, ∀ w ∈ R₁,
      (G.Adj u w ↔ (u = a₀ ∧ w = a₁) ∨ (u = b₀ ∧ w = b₁)) :=
    banister_rung_edges_2 hban hr₁
  have hcross02 : ∀ u ∈ R₀, ∀ w ∈ R₂,
      (G.Adj u w ↔ (u = a₀ ∧ w = a₂) ∨ (u = b₀ ∧ w = b₂)) :=
    banister_rung_edges_2 hban hr₂
  have hprism : FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ :=
    formPrism_of_data
      hAdj_a0a1 hAdj_a0a2 hAdj_a1a2 hAdj_b0b1 hAdj_b0b2 hAdj_b1b2
      hne_a0b0 hne_a0b1 hne_a0b2 hne_a1b0 hne_a1b1 hne_a1b2
      hne_a2b0 hne_a2b1 hne_a2b2 hR₀path hr₁.isPathFrom hr₂.isPathFrom hcross01 hcross02 hcross12
  have hpar := formPrism_rungs_same_parity G hBerge
    ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ hprism
  have hnotEven0 : ¬ Even (pathLength R₀) := by
    intro he0
    have he1 : Even (pathLength R₁) := hpar.1.mp he0
    have he2 : Even (pathLength R₂) := hpar.2.mp he0
    exact hNoEvenPrism ⟨![a₀, a₁, a₂], ![b₀, b₁, b₂], R₀, R₁, R₂,
      hprism, he0, he1, he2⟩
  have hodd0 : Odd (pathLength R₀) := Nat.not_even_iff_odd.mp hnotEven0
  have hodd1 : Odd (pathLength R₁) := Nat.not_even_iff_odd.mp (fun he1 =>
    hnotEven0 (hpar.1.mpr he1))
  have hodd2 : Odd (pathLength R₂) := Nat.not_even_iff_odd.mp (fun he2 =>
    hnotEven0 (hpar.2.mpr he2))
  exact ⟨hprism, hodd0, hodd1, hodd2⟩

end PaperLib.PerfectGraph
