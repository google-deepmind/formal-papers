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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.HubExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoKite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.SecondTailVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HubWheel.HubTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# No rim vertex has a tail

Let `(C, Y)` be a wheel and `z` a rim vertex with rim neighbours `x₀, x₁`, where `x₀, z, x₁` are
`Y`-complete and some other rim edge is `Y`-complete. A tail for `z` is a path from `z` to the rest
of the rim that avoids `x₀` and `x₁`, whose second vertex is adjacent to `x₀` and `x₁`, and whose
internal vertices are not in `Y` and not `Y`-complete. This file proves that no rim vertex of an
optimal wheel has a tail.

## Main results

* `not_exists_tail_of_optimalWheel`: no tail

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 22.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Then
no vertex of `C` has a tail. This is statement 22.5 of Chudnovsky, Robertson, Seymour and Thomas
(2006). -/
theorem not_exists_tail_of_optimalWheel [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y) :
    ∀ z ∈ C, ¬ ∃ (x₀ x₁ : V) (T : List V), IsTail G C Y z x₀ x₁ T := by
  classical
  rintro z hzC ⟨x₀, x₁, T, hT⟩
  -- Basic data of the wheel and of the rim neighbours.
  have hwheel : IsWheel G C Y := IsTail.isWheel hT
  have hC : IsHoleList G C := IsWheel.isHoleList hwheel
  have hlen5 : 5 ≤ C.length := by
    have := IsWheel.six_le_length hwheel; omega
  obtain ⟨x, hx0, hx1⟩ : ∃ x : ℕ → V, x 0 = x₀ ∧ x 1 = x₁ :=
    ⟨fun i => if i = 0 then x₀ else x₁, by simp, by simp⟩
  have hnb' : IsRimNeighbours G C z (x 0) (x 1) := by
    rw [hx0, hx1]; exact tail_rimNeighbours hT
  obtain ⟨u, ⟨R, hTeq⟩, huC, huY, hunc, hframe0, hws0, hY'ne, hY'anti, hzY', hxY',
      hY'disj, hYnbr⟩ := exists_wheelSystem_of_tail hT x hx0 hx1
  obtain ⟨A₀, hA₀⟩ : ∃ A : Set V, A = {v : V | v ∈ C} \ ({z, x 0, x 1} : Set V) := ⟨_, rfl⟩
  have hsub0 : A₀ ⊆ wheelSystemA G z A₀ x 1 := by
    rw [hA₀]
    exact rim_minus_subset_wheelSystemA hC hlen5 hzC x hnb'
  rw [← hA₀] at hframe0 hws0 hY'disj hYnbr
  obtain ⟨x', n, h1n, hx'eq, hhub⟩ :=
    exists_hub_wheelSystem_extension G hG hbsp z A₀ hframe0 x 1 hws0 (Y ∪ ({u} : Set V)) hY'disj
        hY'ne hY'anti
      hzY' hxY'
  have hn1 : 1 ≤ n := le_trans (by omega) h1n
  have hA1eq : wheelSystemA G z A₀ x 1 = wheelSystemA G z A₀ x' 1 :=
    wheelSystemA_congr (fun j hj => (hx'eq j hj).symm)
  have hsub0' : A₀ ⊆ wheelSystemA G z A₀ x' 1 := by rw [← hA1eq]; exact hsub0
  have hnowheel : ¬ ∃ C' : List V, IsWheel G C' (Y ∪ ({u} : Set V)) :=
    no_wheel_hub_union_singleton hopt huY
  have hkey : ∀ c : V, c ∈ Y ∪ ({u} : Set V) →
      VertexAnticomplete G c (wheelSystemA G z A₀ x' 1) → c = u := by
    intro c hc hanti
    rcases hc with hcY | hcu
    · exfalso
      obtain ⟨a, ha, hadj⟩ := hYnbr c hcY
      exact hanti a (hsub0' ha) hadj
    · exact Set.mem_singleton_iff.mp hcu
  have hA₁ : {c ∈ Y ∪ ({u} : Set V) |
      VertexAnticomplete G c (wheelSystemA G z A₀ x' 1)}.Subsingleton := by
    intro a ha b hb
    rw [hkey a ha.1 ha.2, hkey b hb.1 hb.2]
  have hstepfail : ¬ (∀ r : ℕ, 1 ≤ r → r ≤ n →
      IsWheelSystem G z A₀ (fun j => if j ≤ r then x' j else x' (n + 1)) (r + 1) →
      ∀ c ∈ Y ∪ ({u} : Set V),
        ∃ a ∈ (wheelSystemA G z A₀ x' r ∪ {x' (n + 1)} : Set V), G.Adj c a) := by
    intro hs
    exact hnowheel (exists_wheel_of_isHubForWheelSystem G hG z A₀ hframe0 x' n
      (Y ∪ ({u} : Set V)) hhub hn1 hA₁ hs)
  push Not at hstepfail
  obtain ⟨r, hr1, hrn, hwsr, c, hcmem, hcanti⟩ := hstepfail
  have hcu : c = u := by
    refine hkey c hcmem ?_
    intro a ha
    exact hcanti a (Or.inl (wheelSystemA_mono hr1 ha))
  rw [hcu] at hcanti
  obtain ⟨w, hw⟩ : ∃ f : ℕ → V, f = (fun j => if j ≤ r then x' j else x' (n + 1)) := ⟨_, rfl⟩
  rw [← hw] at hwsr
  have hwj : ∀ j ≤ r, w j = x' j := by
    intro j hj
    rw [hw]
    dsimp only
    rw [ite_eq_left hj]
  have hwr1 : w (r + 1) = x' (n + 1) := by
    rw [hw]
    dsimp only
    rw [ite_eq_right (by omega)]
  have hw0 : w 0 = x₀ := by rw [hwj 0 (by omega), hx'eq 0 (by omega), hx0]
  have hw1 : w 1 = x₁ := by rw [hwj 1 hr1, hx'eq 1 (by omega), hx1]
  have hArEq : wheelSystemA G z A₀ w r = wheelSystemA G z A₀ x' r :=
    wheelSystemA_congr hwj
  have hhub' : IsHubForWheelSystem G z A₀ w (r + 1) (Y ∪ ({u} : Set V)) := by
    refine ⟨hwsr, hhub.nonempty, hhub.anticonnected, hhub.notMem_and_ne,
      hhub.vertexComplete_center, ?_, ?_⟩
    · intro i hi
      rw [hwj i (by omega)]
      exact hhub.vertexComplete_lt i (by omega)
    · rw [hwr1]
      exact hhub.not_vertexComplete_last
  have hnokite : ¬ ∃ v : V, IsKite G C Y v := not_exists_kite_of_optimalWheel G hG hbsp C Y hopt
  have hT' : IsTail G C Y z (w 0) (w 1) T := by rw [hw0, hw1]; exact hT
  have hA₀' : A₀ = {v : V | v ∈ C} \ ({z, w 0, w 1} : Set V) := by
    rw [hw0, hw1, hA₀, hx0, hx1]
  obtain ⟨a, hamem, hadj⟩ :=
    exists_adj_second_tail_vertex G hG C Y hopt hnokite z w T hT' u R hTeq A₀ hA₀' r hhub'
  rw [hArEq, hwr1] at hamem
  exact hcanti a hamem hadj

end PaperLib.PerfectGraph
