/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import Mathlib.Tactic.TypeStar

/-!
# Complements of the graphs in `F₅, …, F₁₀`

The classes `F₅, …, F₁₀` of the decomposition theorem are closed under taking complements. Most of
their conditions are stated for the graph and for its complement. Two of them are not. An even prism
is long, so graphs in `F₅` have none in the complement either. The double diamond is
self-complementary, so a graph has one exactly when its complement has one.

## Main results

* `InF5.compl`, …, `InF10.compl`: these classes are closed under complements

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The double diamond is self-complementary, under the relabelling
`(a₁,a₂,a₃,a₄,b₁,b₂,b₃,b₄) ↦ (a₃,a₄,b₁,b₂,b₄,b₃,a₂,a₁)`. -/
private theorem doubleDiamond_self_compl {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V}
    (h : IsDoubleDiamond Gᶜ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) :
    IsDoubleDiamond G a₃ a₄ b₁ b₂ b₄ b₃ a₂ a₁ := by
  simp only [isDoubleDiamond_def, List.nodup_cons, List.mem_cons, SimpleGraph.compl_adj] at h ⊢
  grind [G.adj_comm]

/-- If `G` is in `F₃`, then so is its complement. -/
private theorem InF3.compl (h : InF3 G) : InF3 Gᶜ :=
  ⟨h.isBerge.compl, h.not_appears_compl, by rw [compl_compl]; exact h.not_appears⟩

/-- If `G` is in `F₅`, then so is its complement. -/
theorem InF5.compl (h : InF5 G) : InF5 Gᶜ :=
  ⟨⟨h.toInF3.compl, fun ⟨_, _, _, he⟩ =>
    h.not_isLongPrism_compl ⟨_, _, _, he.isLongPrism⟩⟩,
    h.not_isLongPrism_compl, by rw [compl_compl]; exact h.not_isLongPrism⟩

/-- If `G` is in `F₆`, then so is its complement. This holds because the double diamond is
self-complementary. -/
theorem InF6.compl (h : InF6 G) : InF6 Gᶜ :=
  ⟨h.toInF5.compl, fun ⟨_, _, _, _, _, _, _, _, hd⟩ =>
    h.not_isDoubleDiamond ⟨_, _, _, _, _, _, _, _, doubleDiamond_self_compl hd⟩⟩

/-- If `G` is in `F₇`, then so is its complement. -/
theorem InF7.compl (h : InF7 G) : InF7 Gᶜ :=
  ⟨h.toInF6.compl, h.not_isOddWheel_compl, by rw [compl_compl]; exact h.not_isOddWheel⟩

/-- If `G` is in `F₈`, then so is its complement. -/
theorem InF8.compl (h : InF8 G) : InF8 Gᶜ :=
  ⟨h.toInF7.compl, h.not_isPseudowheel_compl, by rw [compl_compl]; exact h.not_isPseudowheel⟩

/-- If `G` is in `F₉`, then so is its complement. -/
theorem InF9.compl (h : InF9 G) : InF9 Gᶜ :=
  ⟨h.toInF8.compl, h.not_isWheel_compl, by rw [compl_compl]; exact h.not_isWheel⟩

/-- If `G` is in `F₁₀`, then so is its complement. -/
theorem InF10.compl (h : InF10 G) : InF10 Gᶜ :=
  ⟨h.toInF9.compl, h.not_exists_adj_consecutive_compl, by
    rw [compl_compl]; exact h.not_exists_adj_consecutive⟩

end PaperLib.PerfectGraph
