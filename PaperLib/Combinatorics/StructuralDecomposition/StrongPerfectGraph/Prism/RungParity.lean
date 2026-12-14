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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import Mathlib.Tactic.TypeStar

/-!
# The rungs of a prism have the same parity

This file shows that the three paths of a prism in a Berge graph have the same parity. Two paths of
different parity would form an odd hole together with the triangle edges.

## Main results

* `formPrism_rungs_same_parity`: the three paths of a prism in a Berge graph have the same parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- If three paths form a prism in a Berge graph, then they all have the same parity. -/
theorem formPrism_rungs_same_parity (G : SimpleGraph V) (hG : IsBerge G) (a b : Fin 3 → V) (R₁ R₂
    R₃ : List V)
    (hprism : FormPrism G a b R₁ R₂ R₃) :
    (Even (pathLength R₁) ↔ Even (pathLength R₂)) ∧
      (Even (pathLength R₁) ↔ Even (pathLength R₃)) := by
  obtain ⟨htA, htB, hab, hR1, hR2, hR3, h12, h13, _h23⟩ := hprism
  -- Two ends of a path with distinct ends give at least two vertices.
  have len2 : ∀ (P : List V) (x y : V), IsPathFrom G P x y → x ≠ y → 2 ≤ P.length := by
    intro P x y hP hxy
    have h0 : 0 < P.length := path_length_pos hP.1
    by_contra hcon
    have hone : P.length = 1 := by omega
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hone
    have h1 : c = x := by simpa using hP.2.1
    have h2 : c = y := by simpa using hP.2.2
    exact hxy (h1.symm.trans h2)
  -- If `w` has a neighbour in `Q` but is neither end of `P`, then `w ∉ P`.
  have notmem : ∀ (P Q : List V) (x0 y0 x1 y1 w z : V),
      (∀ u ∈ P, ∀ v ∈ Q, (G.Adj u v ↔ (u = x0 ∧ v = x1) ∨ (u = y0 ∧ v = y1))) →
      z ∈ Q → G.Adj w z → w ≠ x0 → w ≠ y0 → w ∉ P := by
    intro P Q x0 y0 x1 y1 w z hedge hz hadj h1 h2 hw
    rcases (hedge w hw z hz).mp hadj with h | h
    · exact h1 h.1
    · exact h2 h.1
  -- Two rungs of the prism are vertex-disjoint.
  have disjOf : ∀ (P Q : List V) (x0 y0 x1 y1 : V),
      IsPathList G P → 2 ≤ P.length →
      (∀ u ∈ P, ∀ v ∈ Q, (G.Adj u v ↔ (u = x0 ∧ v = x1) ∨ (u = y0 ∧ v = y1))) →
      x1 ∉ P → y1 ∉ P → (∀ u ∈ P, u ∉ Q) := by
    intro P Q x0 y0 x1 y1 hPl hlP hedge hx1 hy1 u hu huQ
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    rcases k with _ | k'
    · have h1 : 0 + 1 < P.length := by omega
      have hadj : G.Adj (P[0 + 1]'h1) (P[0]'hk) :=
        (path_adj_succ hPl h1).symm
      rcases (hedge _ (List.getElem_mem h1) _ huQ).mp hadj with hh | hh
      · exact hx1 (by rw [← hh.2]; exact List.getElem_mem _)
      · exact hy1 (by rw [← hh.2]; exact List.getElem_mem _)
    · have hadj : G.Adj (P[k']'(by omega)) (P[k' + 1]'hk) :=
        path_adj_succ hPl hk
      rcases (hedge _ (List.getElem_mem (by omega : k' < P.length)) _ huQ).mp hadj with hh | hh
      · exact hx1 (by rw [← hh.2]; exact List.getElem_mem _)
      · exact hy1 (by rw [← hh.2]; exact List.getElem_mem _)
  -- The heart: two disjoint rungs close up into a hole, whose length is even.
  have pair : ∀ (P Q : List V) (x0 y0 x1 y1 : V),
      IsPathFrom G P x0 y0 → IsPathFrom G Q x1 y1 →
      2 ≤ P.length → 2 ≤ Q.length →
      (∀ u ∈ P, u ∉ Q) →
      (∀ u ∈ P, ∀ v ∈ Q, (G.Adj u v ↔ (u = x0 ∧ v = x1) ∨ (u = y0 ∧ v = y1))) →
      (Even (pathLength P) ↔ Even (pathLength Q)) := by
    intro P Q x0 y0 x1 y1 hP hQ hlP hlQ hdisj hedge
    have hQr : IsPathFrom G Q.reverse y1 x1 :=
      isPathFrom_reverse hQ
    have hhole : IsHoleList G (P ++ Q.reverse) := by
      refine glue_hole hP hQr ?_ ?_ ?_
      · intro u hu hu'
        exact hdisj u hu (List.mem_reverse.mp hu')
      · intro u hu y hy
        rw [hedge u hu y (List.mem_reverse.mp hy)]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h
      · simp only [List.length_reverse]; omega
    have hev : Even ((P ++ Q.reverse).length) := hG.even_of_isHoleList hhole
    simp only [List.length_append, List.length_reverse] at hev
    rw [Nat.even_iff] at hev
    simp only [pathLength.eq_1, Nat.even_iff]
    omega
  -- Concrete data about the prism.
  have ha0 : a 0 ∈ R₁ := (isPathFrom_ends_mem hR1).1
  have hb0 : b 0 ∈ R₁ := (isPathFrom_ends_mem hR1).2
  have ha1 : a 1 ∈ R₂ := (isPathFrom_ends_mem hR2).1
  have hb1 : b 1 ∈ R₂ := (isPathFrom_ends_mem hR2).2
  have ha2 : a 2 ∈ R₃ := (isPathFrom_ends_mem hR3).1
  have hb2 : b 2 ∈ R₃ := (isPathFrom_ends_mem hR3).2
  have hl1 : 2 ≤ R₁.length := len2 R₁ _ _ hR1 (hab 0 0)
  have hl2 : 2 ≤ R₂.length := len2 R₂ _ _ hR2 (hab 1 1)
  have hl3 : 2 ≤ R₃.length := len2 R₃ _ _ hR3 (hab 2 2)
  have ha01 : a 0 ≠ a 1 := (htA 0 1 (by decide)).ne
  have ha02 : a 0 ≠ a 2 := (htA 0 2 (by decide)).ne
  have hb01 : b 0 ≠ b 1 := (htB 0 1 (by decide)).ne
  have hb02 : b 0 ≠ b 2 := (htB 0 2 (by decide)).ne
  constructor
  · -- the pair `R₁, R₂`, using `R₃` to see that `a 1, b 1 ∉ V(R₁)`
    have hna1 : a 1 ∉ R₁ :=
      notmem R₁ R₃ (a 0) (b 0) (a 2) (b 2) (a 1) (a 2) h13 ha2
        (htA 1 2 (by decide)) (Ne.symm ha01) (hab 1 0)
    have hnb1 : b 1 ∉ R₁ :=
      notmem R₁ R₃ (a 0) (b 0) (a 2) (b 2) (b 1) (b 2) h13 hb2
        (htB 1 2 (by decide)) (Ne.symm (hab 0 1)) (Ne.symm hb01)
    exact pair R₁ R₂ (a 0) (b 0) (a 1) (b 1) hR1 hR2 hl1 hl2
      (disjOf R₁ R₂ (a 0) (b 0) (a 1) (b 1) hR1.1 hl1 h12 hna1 hnb1) h12
  · -- the pair `R₁, R₃`, using `R₂` to see that `a 2, b 2 ∉ V(R₁)`
    have hna2 : a 2 ∉ R₁ :=
      notmem R₁ R₂ (a 0) (b 0) (a 1) (b 1) (a 2) (a 1) h12 ha1
        (htA 2 1 (by decide)) (Ne.symm ha02) (hab 2 0)
    have hnb2 : b 2 ∉ R₁ :=
      notmem R₁ R₂ (a 0) (b 0) (a 1) (b 1) (b 2) (b 1) h12 hb1
        (htB 2 1 (by decide)) (Ne.symm (hab 0 2)) (Ne.symm hb02)
    exact pair R₁ R₃ (a 0) (b 0) (a 2) (b 2) hR1 hR3 hl1 hl3
      (disjOf R₁ R₃ (a 0) (b 0) (a 2) (b 2) hR1.1 hl1 h13 hna2 hnb2) h13

end PaperLib.PerfectGraph
