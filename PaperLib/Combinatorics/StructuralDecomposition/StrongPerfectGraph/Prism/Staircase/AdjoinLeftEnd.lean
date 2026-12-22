/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import Mathlib.Tactic.TypeStar

/-!
# Enlarging a staircase on the left

Add an outside vertex `p` to the set `A` of a strip and a set `D` of outside vertices to `C`. This
file shows that old rungs stay rungs, and that the strip stays step-connected if one new step covers
all of `D`. If moreover `p` is adjacent only to `a₀` on the banister, the enlarged staircase
contradicts maximality.

## Main results

* `stepConnected_adjoin_left`: step-connectedness is kept
* `false_of_stepConnected_adjoin_left`: a contradiction with maximality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V}

/-- Old rungs remain rungs when an outside vertex is added to `A` and `C` is enlarged. -/
theorem isRungOfStrip_adjoin_left {p a b : V} {D : Set V} {R : List V}
    (hp : p ∉ A ∪ B ∪ C) (hR : IsRungOfStrip G A C B a R b) :
    IsRungOfStrip G (A ∪ {p}) (C ∪ D) B a R b := by
  refine ⟨hR.isPathFrom, Or.inl hR.left_mem, hR.right_mem, ?_, hR.eq_right,
    fun z hz => Or.inl (hR.interior_mem z hz)⟩
  rintro z hz (hzA | hzp)
  · exact hR.eq_left z hz hzA
  · subst z
    exact (hp (IsRungOfStrip.mem_strip hR p hz)).elim

/-- Let the strip `(A, C, B)` be step-connected, let `p` be outside the strip and `D` a set of
outside vertices not containing `p`. If there is a step of the enlarged strip `(A ∪ {p}, C ∪ D, B)`
whose first rung starts at `p` and contains all of `D`, then the enlarged strip is step-connected.
-/
theorem stepConnected_adjoin_left
    (hS : StepConnected G A C B) (p : V) (D : Set V)
    (hp : p ∉ A ∪ B ∪ C) (hD : ∀ z ∈ D, z ∉ A ∪ B ∪ C) (hpD : p ∉ D)
    (b a' b' : V) (T R : List V)
    (ha' : a' ∈ A)
    (hnew : IsStep G (A ∪ {p}) (C ∪ D) B p T b a' R b')
    (hcover : ∀ z ∈ D, z ∈ T) :
    StepConnected G (A ∪ {p}) (C ∪ D) B := by
  classical
  have step_up : ∀ {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V},
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ →
      IsStep G (A ∪ {p}) (C ∪ D) B a₁ R₁ b₁ a₂ R₂ b₂ := by
    intro a₁ b₁ a₂ b₂ R₁ R₂ hs
    exact ⟨isRungOfStrip_adjoin_left hp hs.rung₁, isRungOfStrip_adjoin_left hp hs.rung₂,
        hs.disjoint,
        hs.adj_iff⟩
  have hmem : ∀ z ∈ (A ∪ {p}) ∪ B ∪ (C ∪ D),
      z ∈ A ∪ B ∪ C ∨ z ∈ T := by
    rintro z (((hzA | rfl) | hzB) | (hzC | hzD))
    · exact Or.inl (Or.inl (Or.inl hzA))
    · exact Or.inr (List.mem_of_mem_head? hnew.rung₁.isPathFrom.2.1)
    · exact Or.inl (Or.inl (Or.inr hzB))
    · exact Or.inl (Or.inr hzC)
    · exact Or.inr (hcover z hzD)
  refine ⟨?_, ⟨⟨p, Or.inr rfl⟩, hS.nonempty.2⟩, ?_, ?_, ?_⟩
  · refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_,
      Set.disjoint_left.mpr ?_⟩
    · rintro z (hzA | rfl) hzB
      · exact Set.disjoint_left.mp hS.disjoint.1 hzA hzB
      · exact hp (Or.inl (Or.inr hzB))
    · rintro z (hzA | rfl) (hzC | hzD)
      · exact Set.disjoint_left.mp hS.disjoint.2.1 hzA hzC
      · exact hD z hzD (Or.inl (Or.inl hzA))
      · exact hp (Or.inr hzC)
      · exact hpD hzD
    · rintro z hzB (hzC | hzD)
      · exact Set.disjoint_left.mp hS.disjoint.2.2 hzB hzC
      · exact hD z hzD (Or.inl (Or.inr hzB))
  · intro z hz
    rcases hmem z hz with hzOld | hzT
    · obtain ⟨a, Q, b, hQ, hzQ⟩ := hS.exists_rung z hzOld
      exact ⟨a, Q, b, isRungOfStrip_adjoin_left hp hQ, hzQ⟩
    · exact ⟨p, T, b, hnew.rung₁, hzT⟩
  · intro z hz
    rcases hmem z hz with hzOld | hzT
    · obtain ⟨a₁, Q₁, b₁, a₂, Q₂, b₂, hs, hm⟩ := hS.exists_step z hzOld
      exact ⟨a₁, Q₁, b₁, a₂, Q₂, b₂, step_up hs, hm⟩
    · exact ⟨p, T, b, a', R, b', hnew, Or.inl hzT⟩
  · intro X Y hXY hd hX hY
    rcases hXY with hXY | hXY
    · have hpart : (X ∩ A) ∪ (Y ∩ A) = A := by
        rw [← Set.union_inter_distrib_right, hXY]
        exact Set.inter_eq_right.mpr Set.subset_union_left
      by_cases hXA : (X ∩ A).Nonempty
      · by_cases hYA : (Y ∩ A).Nonempty
        · obtain ⟨a₁, Q₁, b₁, a₂, Q₂, b₂, hs, hx, hy⟩ :=
            hS.exists_step_of_partition (X ∩ A) (Y ∩ A) (Or.inl hpart)
              (hd.mono Set.inter_subset_left Set.inter_subset_left) hXA hYA
          exact ⟨a₁, Q₁, b₁, a₂, Q₂, b₂, step_up hs,
            hx.imp And.left And.left, hy.imp And.left And.left⟩
        · have hpY : p ∈ Y := by
            obtain ⟨y, hy⟩ := hY
            have hym : y ∈ A ∪ {p} := hXY ▸ Or.inr hy
            rcases hym with hyA | rfl
            · exact (hYA ⟨y, hy, hyA⟩).elim
            · exact hy
          have haX : a' ∈ X := by
            rcases (show a' ∈ X ∪ Y by rw [hXY]; exact Or.inl ha') with h | h
            · exact h
            · exact (hYA ⟨a', h, ha'⟩).elim
          exact ⟨a', R, b', p, T, b, isStep_symm hnew, Or.inl haX, Or.inl hpY⟩
      · have hpX : p ∈ X := by
          obtain ⟨x, hx⟩ := hX
          have hxm : x ∈ A ∪ {p} := hXY ▸ Or.inl hx
          rcases hxm with hxA | rfl
          · exact (hXA ⟨x, hx, hxA⟩).elim
          · exact hx
        have haY : a' ∈ Y := by
          rcases (show a' ∈ X ∪ Y by rw [hXY]; exact Or.inl ha') with h | h
          · exact (hXA ⟨a', h, ha'⟩).elim
          · exact h
        exact ⟨p, T, b, a', R, b', hnew, Or.inl hpX, Or.inl haY⟩
    · obtain ⟨a₁, Q₁, b₁, a₂, Q₂, b₂, hs, hx, hy⟩ :=
        hS.exists_step_of_partition X Y (Or.inr hXY) hd hX hY
      exact ⟨a₁, Q₁, b₁, a₂, Q₂, b₂, step_up hs, hx, hy⟩

/-- Let the staircase be maximal, and let `q` be a path outside it through `p`. If the strip `(A ∪
{p}, C ∪ (q \ {p}), B)` is step-connected and the only edge between `q` and the banister `R₀` is
`pa₀`, then we get a contradiction. -/
theorem false_of_stepConnected_adjoin_left
    {a₀ b₀ p : V} {R₀ q : List V}
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    (hpq : p ∈ q) (hqout : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀)
    (hS : StepConnected G (A ∪ {p}) (C ∪ {x | x ∈ q ∧ x ≠ p}) B)
    (hcross : ∀ x ∈ q, ∀ z ∈ R₀, (G.Adj x z ↔ x = p ∧ z = a₀)) : False := by
  let D : Set V := {x | x ∈ q ∧ x ≠ p}
  have hban := hMax.1.isBanister
  have haR := List.mem_of_mem_head? hban.isPathFrom.2.1
  have hbR := List.mem_of_mem_getLast? hban.isPathFrom.2.2
  have hab : a₀ ≠ b₀ := isPathFrom_ends_ne hban.isPathFrom (by
    exact le_trans (by decide : 1 ≤ 3) hMax.1.three_le_length)
  have hout : ∀ z ∈ R₀, z ∉ (A ∪ {p}) ∪ B ∪ (C ∪ D) := by
    rintro z hz (((hzA | hzp) | hzB) | (hzC | hzD))
    · exact hban.notMem z hz (Or.inl (Or.inl hzA))
    · subst z
      exact hqout p hpq (Or.inl hz)
    · exact hban.notMem z hz (Or.inl (Or.inr hzB))
    · exact hban.notMem z hz (Or.inr hzC)
    · exact hqout z hzD.1 (Or.inl hz)
  have hnew : IsBanister G (A ∪ {p}) (C ∪ D) B a₀ R₀ b₀ := by
    refine ⟨hban.isPathFrom, hout, ⟨hout a₀ haR, ?_, ?_⟩,
      ⟨hout b₀ hbR, hban.isRightStar.complete, ?_⟩, ?_⟩
    · rintro z (hzA | hzp)
      · exact hban.isLeftStar.complete z hzA
      · subst z
        exact ((hcross p hpq a₀ haR).2 ⟨rfl, rfl⟩).symm
    · rintro z (hzB | (hzC | hzD)) hadj
      · exact hban.isLeftStar.anticomplete z (Or.inl hzB) hadj
      · exact hban.isLeftStar.anticomplete z (Or.inr hzC) hadj
      · exact hzD.2 ((hcross z hzD.1 a₀ haR).1 hadj.symm).1
    · rintro z ((hzA | hzp) | (hzC | hzD)) hadj
      · exact hban.isRightStar.anticomplete z (Or.inl hzA) hadj
      · subst z
        exact hab ((hcross p hpq b₀ hbR).1 hadj.symm).2.symm
      · exact hban.isRightStar.anticomplete z (Or.inr hzC) hadj
      · exact hzD.2 ((hcross z hzD.1 b₀ hbR).1 hadj.symm).1
    · intro z hz w hw hadj
      have hzdata := (mem_interior_iff_of_pathFrom hban.isPathFrom).1 hz
      rcases hw with ((hwA | hwp) | hwB) | (hwC | hwD)
      · exact hban.interior_anticomplete hz (Or.inl (Or.inl hwA)) hadj
      · subst w
        exact hzdata.2.1 ((hcross p hpq z hzdata.1).1 hadj.symm).2
      · exact hban.interior_anticomplete hz (Or.inl (Or.inr hwB)) hadj
      · exact hban.interior_anticomplete hz (Or.inr hwC) hadj
      · exact hwD.2 ((hcross w hwD.1 z hzdata.1).1 hadj.symm).1
  apply hMax.2
  refine ⟨A ∪ {p}, C ∪ D, B, a₀, R₀, b₀, ⟨hS, hnew, hMax.1.three_le_length⟩,
    Set.subset_union_left, Set.Subset.rfl, Set.subset_union_left, ?_⟩
  constructor
  · rintro z ((hzA | hzB) | hzC)
    · exact Or.inl (Or.inl (Or.inl hzA))
    · exact Or.inl (Or.inr hzB)
    · exact Or.inr (Or.inl hzC)
  · intro hsub
    exact hqout p hpq (Or.inr (hsub (Or.inl (Or.inl (Or.inr rfl)))))

end PaperLib.PerfectGraph
