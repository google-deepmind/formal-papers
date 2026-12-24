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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.HeightDescent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# An optimal wheel has no kite

A wheel `(C, Y)` is optimal when no wheel has a hub that strictly contains `Y`. A kite for it is a
vertex off the wheel, not `Y`-complete, with at least four rim neighbours, three of which are
consecutive and `Y`-complete. This file proves that in a graph of the class `F₈` with no balanced
skew partition, an optimal wheel has no kite.

## Main results

* `not_exists_kite_of_optimalWheel`: no kite

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 22.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Then
there is no kite for `(C, Y)`. This is statement 22.3 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem not_exists_kite_of_optimalWheel [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y) :
    ¬ ∃ v : V, IsKite G C Y v := by
  classical
  rintro ⟨y, hkite⟩
  have hwheel : IsWheel G C Y := optimalWheel_isWheel hopt
  have hC : IsHoleList G C := IsWheel.isHoleList hwheel
  have hlen5 : 5 ≤ C.length := by
    have := IsWheel.six_le_length hwheel; omega
  obtain ⟨x₀, z, x₁, hz, hnb, h0Y, hzY, h1Y, hy0, hyz, hy1⟩ :=
    kite_spec hkite
  obtain ⟨x, hx0, hx1⟩ : ∃ x : ℕ → V, x 0 = x₀ ∧ x 1 = x₁ :=
    ⟨fun i => if i = 0 then x₀ else x₁, by simp, by simp⟩
  have hnb' : IsRimNeighbours G C z (x 0) (x 1) := by rw [hx0, hx1]; exact hnb
  obtain ⟨-, hx₀C, hx₁C, -⟩ := hnb
  have hframe : IsFrame G z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) :=
    isFrame_rim_minus hC hz hnb'
  have hws : IsWheelSystem G z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) x 1 :=
    isWheelSystem_rim_pair hC hlen5 hz x hnb'
  have hyY : y ∉ Y := IsKite.notMem_hub hkite
  have hYne : (Y ∪ ({y} : Set V)).Nonempty := ⟨y, Or.inr rfl⟩
  have hYanti : AnticonnectedSet G (Y ∪ ({y} : Set V)) :=
    anticonnectedSet_union_singleton
      (IsWheel.anticonnected hwheel)
      (IsKite.not_vertexComplete hkite)
  have hnotC : ∀ w : V, w ∈ Y ∪ ({y} : Set V) → w ∉ C := by
    rintro w (hwY | hwy)
    · exact fun hwC => IsWheel.notMem hwheel w hwC hwY
    · rw [Set.mem_singleton_iff] at hwy
      subst hwy
      exact IsKite.notMem_rim hkite
  have hYdisj : ∀ w ∈ Y ∪ ({y} : Set V),
      w ∉ ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) ∧ w ≠ z ∧ ∀ i ≤ 1, w ≠ x i := by
    intro w hw
    have hwC := hnotC w hw
    refine ⟨fun hm => hwC (mem_rim_minus.mp hm).1, ?_, ?_⟩
    · rintro rfl; exact hwC hz
    · intro i hi
      interval_cases i
      · rw [hx0]; rintro rfl; exact hwC hx₀C
      · rw [hx1]; rintro rfl; exact hwC hx₁C
  have hzY' : VertexComplete G z (Y ∪ ({y} : Set V)) :=
    vertexComplete_union_singleton hzY hyz.symm
  have hxY : ∀ i ≤ 1, VertexComplete G (x i) (Y ∪ ({y} : Set V)) := by
    intro i hi
    interval_cases i
    · rw [hx0]; exact vertexComplete_union_singleton h0Y hy0.symm
    · rw [hx1]; exact vertexComplete_union_singleton h1Y hy1.symm
  have hsub := rim_minus_subset_wheelSystemA hC hlen5 hz x hnb'
  have hYAs : ∀ w ∈ Y ∪ ({y} : Set V),
      ∃ a ∈ wheelSystemA G z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) x 1, G.Adj w a := by
    intro w hw
    rcases hw with hwY | hwy
    · obtain ⟨v, hvC, hadj, hv1, hv2, hv3⟩ :=
        exists_hub_nbr_outside hwheel hwY z (x 0) (x 1)
      exact ⟨v, hsub (mem_rim_minus.mpr ⟨hvC, hv1, hv2, hv3⟩), hadj⟩
    · rw [Set.mem_singleton_iff] at hwy
      subst hwy
      obtain ⟨v, hvC, hadj, hv1, hv2, hv3⟩ :=
        kite_exists_nbr_outside hkite z (x 0) (x 1)
      exact ⟨v, hsub (mem_rim_minus.mpr ⟨hvC, hv1, hv2, hv3⟩), hadj⟩
  have hone : Set.Subsingleton
      {w ∈ Y ∪ ({y} : Set V) | VertexAnticomplete G w
        (wheelSystemA G z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V)) x 1)} := by
    intro a ha b hb
    exfalso
    obtain ⟨v, hv, hadj⟩ := hYAs a ha.1
    exact ha.2 v hv hadj
  have hnowheel : ¬ ∃ C' : List V, IsWheel G C' (Y ∪ ({y} : Set V)) :=
    no_wheel_hub_union_singleton hopt hyY
  obtain ⟨r, hr1, hr2, -⟩ :=
    exists_descent_vertex_of_no_wheel G hG hbsp z ({v : V | v ∈ C} \ ({z, x 0, x 1} : Set V))
        hframe x 1 hws
      (Y ∪ ({y} : Set V)) hYdisj hYne hYanti hzY' hxY hYAs hone hnowheel
  omega

end PaperLib.PerfectGraph
