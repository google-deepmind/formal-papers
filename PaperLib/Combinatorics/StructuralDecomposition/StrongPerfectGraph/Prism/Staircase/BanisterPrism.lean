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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# The prism of a banister and a step

Let `a₀-R₀-b₀` be a banister for a strip `(A, C, B)` and let `a₁-R₁-b₁, a₂-R₂-b₂` be a step. This
file shows that `R₁, R₂, R₀` form a prism with triangles `{a₁, a₂, a₀}` and `{b₁, b₂, b₀}`. The
edges `a₁a₂` and `b₁b₂` come from the step, `a₀` is complete to `A` and `b₀` to `B`, and the
banister has no other edges to the strip.

## Main results

* `formPrism_of_banister_and_step`: the prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **The prism formed by a banister and a step.**

If `a₀`-`R₀`-`b₀` is a banister for the strip `S = (A, C, B)` and `a₁`-`R₁`-`b₁`,
`a₂`-`R₂`-`b₂` is a step of `S`, then `R₁, R₂, R₀` form a prism with triangles
`{a₁, a₂, a₀}` and `{b₁, b₂, b₀}`. -/
theorem formPrism_of_banister_and_step {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) :
    FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀ := by
  obtain ⟨hR₀, -, hls, hrs, hac⟩ := hban
  obtain ⟨ha₀S, ha₀A, ha₀BC⟩ := hls
  obtain ⟨hb₀S, hb₀B, hb₀AC⟩ := hrs
  obtain ⟨hr1, hr2, -, hedge⟩ := hstep
  -- every vertex of a rung lies in `V(S) = A ∪ B ∪ C`
  have memS : ∀ {a b : V} {R : List V}, IsRungOfStrip G A C B a R b →
      ∀ u ∈ R, u ∈ A ∪ B ∪ C := by
    intro a b R hrung u hu
    by_cases h1 : u = a
    · exact Or.inl (Or.inl (h1 ▸ hrung.left_mem))
    · by_cases h2 : u = b
      · exact Or.inl (Or.inr (h2 ▸ hrung.right_mem))
      · exact Or.inr (hrung.interior_mem u
          ((mem_interior_iff_of_pathFrom hrung.isPathFrom).mpr ⟨hu, h1, h2⟩))
  -- the only edges between a rung and the banister are `a a₀` and `b b₀`
  have ecross : ∀ {a b : V} {R : List V}, IsRungOfStrip G A C B a R b →
      ∀ u ∈ R, ∀ w ∈ R₀, (G.Adj u w ↔ (u = a ∧ w = a₀) ∨ (u = b ∧ w = b₀)) := by
    intro a b R hrung u hu w hw
    have huS : u ∈ A ∪ B ∪ C := memS hrung u hu
    constructor
    · intro hadj
      by_cases hwa : w = a₀
      · subst hwa
        refine Or.inl ⟨?_, rfl⟩
        have huA : u ∈ A := by
          rcases huS with (h | h) | h
          · exact h
          · exact absurd hadj.symm (ha₀BC u (Or.inl h))
          · exact absurd hadj.symm (ha₀BC u (Or.inr h))
        exact hrung.eq_left u hu huA
      · by_cases hwb : w = b₀
        · subst hwb
          refine Or.inr ⟨?_, rfl⟩
          have huB : u ∈ B := by
            rcases huS with (h | h) | h
            · exact absurd hadj.symm (hb₀AC u (Or.inl h))
            · exact h
            · exact absurd hadj.symm (hb₀AC u (Or.inr h))
          exact hrung.eq_right u hu huB
        · exfalso
          exact hac ((mem_interior_iff_of_pathFrom hR₀).mpr ⟨hw, hwa, hwb⟩)
            huS hadj.symm
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · subst h1; subst h2; exact (ha₀A _ hrung.left_mem).symm
      · subst h1; subst h2; exact (hb₀B _ hrung.right_mem).symm
  have ha₁R₁ : a₁ ∈ R₁ := (isPathFrom_ends_mem hr1.isPathFrom).1
  have hb₁R₁ : b₁ ∈ R₁ := (isPathFrom_ends_mem hr1.isPathFrom).2
  have ha₂R₂ : a₂ ∈ R₂ := (isPathFrom_ends_mem hr2.isPathFrom).1
  have hb₂R₂ : b₂ ∈ R₂ := (isPathFrom_ends_mem hr2.isPathFrom).2
  -- the two triangles
  have ha01 : G.Adj a₁ a₂ := (hedge a₁ ha₁R₁ a₂ ha₂R₂).mpr (Or.inl ⟨rfl, rfl⟩)
  have hb01 : G.Adj b₁ b₂ := (hedge b₁ hb₁R₁ b₂ hb₂R₂).mpr (Or.inr ⟨rfl, rfl⟩)
  have ha02 : G.Adj a₁ a₀ := (ha₀A a₁ hr1.left_mem).symm
  have ha12 : G.Adj a₂ a₀ := (ha₀A a₂ hr2.left_mem).symm
  have hb02 : G.Adj b₁ b₀ := (hb₀B b₁ hr1.right_mem).symm
  have hb12 : G.Adj b₂ b₀ := (hb₀B b₂ hr2.right_mem).symm
  -- the nine disequalities between the two triangles
  have hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := by
    rintro x hx y hy rfl
    exact ha₀BC x (Or.inl hy) (ha₀A x hx)
  have h00 : a₁ ≠ b₁ := hAB a₁ hr1.left_mem b₁ hr1.right_mem
  have h01 : a₁ ≠ b₂ := hAB a₁ hr1.left_mem b₂ hr2.right_mem
  have h10 : a₂ ≠ b₁ := hAB a₂ hr2.left_mem b₁ hr1.right_mem
  have h11 : a₂ ≠ b₂ := hAB a₂ hr2.left_mem b₂ hr2.right_mem
  have h02 : a₁ ≠ b₀ := by rintro rfl; exact hb₀S (Or.inl (Or.inl hr1.left_mem))
  have h12 : a₂ ≠ b₀ := by rintro rfl; exact hb₀S (Or.inl (Or.inl hr2.left_mem))
  have h20 : a₀ ≠ b₁ := by rintro rfl; exact ha₀S (Or.inl (Or.inr hr1.right_mem))
  have h21 : a₀ ≠ b₂ := by rintro rfl; exact ha₀S (Or.inl (Or.inr hr2.right_mem))
  have h22 : a₀ ≠ b₀ := by
    rintro rfl
    exact hb₀AC a₁ (Or.inl hr1.left_mem) (ha₀A a₁ hr1.left_mem)
  exact formPrism_of_data ha01 ha02 ha12 hb01 hb02 hb12
    h00 h01 h02 h10 h11 h12 h20 h21 h22 hr1.isPathFrom hr2.isPathFrom hR₀ hedge
    (ecross hr1) (ecross hr2)

end PaperLib.PerfectGraph
