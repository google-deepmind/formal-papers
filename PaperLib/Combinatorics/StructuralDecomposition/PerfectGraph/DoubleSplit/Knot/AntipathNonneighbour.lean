/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import Mathlib.Tactic.TypeStar

/-!
# The nonneighbour in the fourth outcome

The fourth outcome of the attachment theorem for knots asks for a vertex `f` with the same
neighbours as `x` in `P₁ ∪ P₂ ∪ Q'`, where `x` is an end of one antipath and `Q'` is the other
antipath. It also asks for a nonneighbour of `f` on the antipath of `x` other than `x`. This file
shows that if `f` is not adjacent to the other end `y` of that antipath, then `y` is such a
nonneighbour. It lies on the antipath of `x` and not on `Q'`, and it differs from `x`.

## Main results

* `exists_nonadj_on_antipath_of_not_adj_end`: the other end is a nonneighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Let `x` and `y` be the two ends of one antipath of a knot, and let `Q'` be the other antipath.
If `f` is not adjacent to `y`, then some vertex of `Q₁ ∪ Q₂` that is not on `Q'` and differs from
`x` is not adjacent to `f`. -/
theorem exists_nonadj_on_antipath_of_not_adj_end {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    {x y : V} {Q' : List V} {f : V}
    (hchoice : ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
      (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)))
    (hnadj : ¬ G.Adj f y) :
    ∃ w, (w ∈ Q₁ ∨ w ∈ Q₂) ∧ w ∉ Q' ∧ w ≠ x ∧ ¬ G.Adj f w := by
  obtain ⟨-, -, -, -, -, hdisj, -, -, hq₁len, hq₂len, -⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have hxy₁ : x₁ ≠ y₁ := isPathFrom_ends_ne hQ₁ hq₁len
  have hxy₂ : x₂ ≠ y₂ := isPathFrom_ends_ne hQ₂ hq₂len
  have hx₁Q : x₁ ∈ Q₁ := (isPathFrom_ends_mem hQ₁).1
  have hy₁Q : y₁ ∈ Q₁ := (isPathFrom_ends_mem hQ₁).2
  have hx₂Q : x₂ ∈ Q₂ := (isPathFrom_ends_mem hQ₂).1
  have hy₂Q : y₂ ∈ Q₂ := (isPathFrom_ends_mem hQ₂).2
  rcases hchoice with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨e1, e2, e3⟩ := h <;> subst e1 <;> subst e2 <;> subst e3
  · exact ⟨y, Or.inl hy₁Q, hdisj y hy₁Q, Ne.symm hxy₁, hnadj⟩
  · exact ⟨y, Or.inl hx₁Q, hdisj y hx₁Q, hxy₁, hnadj⟩
  · exact ⟨y, Or.inr hy₂Q, fun hc => hdisj y hc hy₂Q, Ne.symm hxy₂, hnadj⟩
  · exact ⟨y, Or.inr hx₂Q, fun hc => hdisj y hc hx₂Q, hxy₂, hnadj⟩

end PaperLib.PerfectGraph
