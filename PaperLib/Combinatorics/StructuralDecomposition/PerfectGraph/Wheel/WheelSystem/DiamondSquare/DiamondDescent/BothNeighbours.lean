/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# When both top terms reach `A_{t−3}`

Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-diamond with `t ≥ 4`.
This file handles the case where both `x_t` and `x_{t−1}` have neighbours in `A_{t−3}`. Then there
is a larger hub with a diamond of height `t − 1`. It also proves the last step of the descent, which
gives a diamond of height `t − 1` or a polished diamond of height `t`.

## Main results

* `exists_yDiamond_of_both_adj`: a diamond of smaller height
* `exists_yDiamond_or_polished`: the last step

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Dropping `x_{t−2}` from a `Y`-diamond of height `t ≥ 4` produces a `Y`-diamond of height `t − 1`
when `x_{t−1}` is not `X_{t−3}`-complete and both `x_t` and `x_{t−1}` reach `A_{t−3}`. -/
private theorem isYDiamond_drop_second_top [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hcomp : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)))
    (hxt : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a)
    (hxt1 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a) :
    ∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y := by
  classical
  have := Fintype.ofFinite V
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, _, hXc, _⟩ := hd
  obtain ⟨-, hinj, hout, ⟨hnb0, hnb1, hA₀nc⟩, hcond2, hcond3, hzadj⟩ := id hws
  have he : t - 1 - 2 = t - 3 := by omega
  let x' : ℕ → V := fun i => x (if i ≤ t - 3 then i else if i = t - 2 then t - 1 else t)
  have hx' : ∀ i, x' i = x (if i ≤ t - 3 then i else if i = t - 2 then t - 1 else t) := fun _ => rfl
  have hlo : ∀ i, i ≤ t - 3 → x' i = x i := fun i hi => by rw [hx' i, ite_eq_left hi]
  have hmid : x' (t - 2) = x (t - 1) := by
    rw [hx' (t - 2), ite_eq_right (by omega), ite_eq_left rfl]
  have hhi : x' (t - 1) = x t := by
    rw [hx' (t - 1), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hbd : ∀ i, i ≤ t - 1 →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1 else t) ≤ t := by
    intro i hi; split_ifs <;> omega
  have hbd' : ∀ i, i < t - 1 →
      (if i ≤ t - 3 then i else if i = t - 2 then t - 1 else t) < t := by
    intro i hi; split_ifs <;> omega
  have hinj' : ∀ j ≤ t - 1, ∀ k ≤ t - 1, x' j = x' k → j = k := by
    intro j hj k hk h
    rw [hx' j, hx' k] at h
    have h2 := hinj _ (hbd j hj) _ (hbd k hk) h
    split_ifs at h2 <;> omega
  have hXeq : ∀ j, j ≤ t - 3 → wheelSystemX x' j = wheelSystemX x j := by
    intro j hj
    ext v
    simp only [wheelSystemX, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk, hv⟩ => ⟨k, hk, hv ▸ hlo k (by omega)⟩,
      fun ⟨k, hk, hv⟩ => ⟨k, hk, hv ▸ (hlo k (by omega)).symm⟩⟩
  have hAeq : ∀ j, j ≤ t - 3 → wheelSystemA G z A₀ x' j = wheelSystemA G z A₀ x j := by
    intro j hj; unfold wheelSystemA; rw [hXeq j hj]
  have hsubX : wheelSystemX x (t - 3) ⊆ wheelSystemX x' (t - 2) := by
    intro v hv
    rw [mem_wheelSystemX] at hv ⊢
    obtain ⟨k, hk, rfl⟩ := hv
    exact ⟨k, by omega, (hlo k hk).symm⟩
  have hA₀nc' : ∀ v ∈ A₀, ¬ VertexComplete G v (wheelSystemX x (t - 3)) := by
    intro v hv hcon
    refine hA₀nc v hv ?_
    rintro w (rfl | rfl)
    · exact hcon _ (self_mem_wheelSystemX x (by omega))
    · exact hcon _ (self_mem_wheelSystemX x (by omega))
  have hA₀sub : A₀ ⊆ wheelSystemA G z A₀ x (t - 3) := A₀_subset_wheelSystemA hframe hA₀nc'
  have hAconn : ConnectedSet G (wheelSystemA G z A₀ x (t - 3)) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hws' : IsWheelSystem G z A₀ x' (t - 1) := by
    refine ⟨by omega, hinj', ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro j hj; rw [hx' j]; exact hout _ (hbd j hj)
    · rw [hlo 0 (by omega)]; exact hnb0
    · rw [hlo 1 (by omega)]; exact hnb1
    · rw [hlo 0 (by omega), hlo 1 (by omega)]; exact hA₀nc
    · intro i hi2 hit
      rcases Nat.lt_or_ge i (t - 2) with hsmall | hbig
      · obtain ⟨B, hB0, hBc, hBn, hBz, hBnc⟩ := hcond2 i hi2 (by omega)
        exact ⟨B, hB0, hBc, by rw [hlo i (by omega)]; exact hBn, hBz,
          fun v hv => by rw [hXeq (i - 1) (by omega)]; exact hBnc v hv⟩
      · refine ⟨wheelSystemA G z A₀ x (t - 3), hA₀sub, hAconn, ?_,
          fun v hv => wheelSystemA_no_nbr hv, ?_⟩
        · rcases Nat.eq_or_lt_of_le hbig with hEq | hGt
          · rw [← hEq, hmid]; exact hxt1
          · have : i = t - 1 := by omega
            rw [this, hhi]; exact hxt
        · intro v hv hcon
          refine wheelSystemA_no_complete hv ?_
          rcases Nat.eq_or_lt_of_le hbig with hEq | hGt
          · have hi3 : i - 1 = t - 3 := by omega
            rw [← hXeq (t - 3) le_rfl, ← hi3]; exact hcon
          · have hi2' : i - 1 = t - 2 := by omega
            rw [hi2'] at hcon
            exact fun w hw => hcon w (hsubX hw)
    · intro i hi1 hit
      rcases Nat.lt_or_ge i (t - 2) with hsmall | hbig
      · rw [hlo i (by omega), hXeq (i - 1) (by omega)]
        exact hcond3 i hi1 (by omega)
      · rcases Nat.eq_or_lt_of_le hbig with hEq | hGt
        · have hj3 : t - 2 - 1 = t - 3 := by omega
          rw [← hEq, hmid, hj3, hXeq (t - 3) le_rfl]
          exact hcomp
        · have hii : i = t - 1 := by omega
          have hj2 : t - 1 - 1 = t - 2 := by omega
          rw [hii, hhi, hj2]
          intro hcon
          exact hnonadj (hmid ▸ hcon (x' (t - 2)) (self_mem_wheelSystemX x' (le_refl (t - 2))))
    · intro j hj; rw [hx' j]; exact hzadj _ (hbd j hj)
  refine ⟨x', hws', hYne, hYanti, ⟨hzY, ?_⟩, ?_, ?_, by omega, ?_, ?_⟩
  · intro i hi; rw [hx' i]; exact hxY _ (hbd i hi)
  · intro i hi; rw [hx' i]; exact hVC _ (hbd' i hi)
  · rw [hhi]; exact hnVC
  · rw [hhi, he, hXeq (t - 3) le_rfl]
    exact vertexComplete_wheelSystemX_mono (by omega) hXc
  · rw [hhi, he, hAeq (t - 3) le_rfl]; exact hxt

omit [DecidableEq V] [Fintype V] in
/-- Let `(z, A₀)` be a frame and `x₀, …, x_t` a `Y`-diamond with `t ≥ 4`. If `x_t` and `x_{t−1}`
both have neighbours in `A_{t−3}`, then there is an anticonnected `Y' ⊇ Y` with a `Y'`-diamond of
height `t − 1`. -/
theorem exists_yDiamond_of_both_adj [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hxt : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x t) a)
    (hxt1 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a) :
    ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y' := by
  classical
  have := Fintype.ofFinite V
  have ⟨_, _, hYanti, ⟨_, hxY⟩, _, hnVC, _, _, _⟩ := hd
  by_cases hcomp : VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3))
  · exact ⟨Y ∪ {x t}, anticonnectedSet_union_singleton_of_not_complete hYanti (hxY t le_rfl) hnVC,
      Set.subset_union_left, x, ydiamond_truncate_union hd ht hcomp hxt1⟩
  · exact ⟨Y, hYanti, subset_rfl, isYDiamond_drop_second_top hframe hd ht hcomp hxt hxt1⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_t` be a `Y`-diamond with `t ≥ 4`. Suppose `x_t` has no neighbour in `A_{t−3}`,
`x_{t−1}` has one, and some vertex of `A_{t−2}` adjacent to both `x_t` and `x_{t−1}` has a neighbour
in `A_{t−3}`. Then there is an anticonnected `Y' ⊇ Y` with a `Y'`-diamond of height `t − 1` or a
polished `Y'`-diamond of height `t`. If `x_{t−1}` is not `X_{t−3}`-complete the diamond itself is
polished, and otherwise `x₀, …, x_{t−1}` is a `Y ∪ {x_t}`-diamond. -/
theorem exists_yDiamond_or_polished [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hno : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a)
    (hnbr1 : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a)
    (hq : ∃ a ∈ wheelSystemA G z A₀ x (t - 2),
      G.Adj a (x t) ∧ G.Adj a (x (t - 1)) ∧
        ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj a b) :
    ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ((∃ x' : ℕ → V, IsYDiamond G z A₀ x' (t - 1) Y') ∨
       (∃ x' : ℕ → V, IsPolishedYDiamond G z A₀ x' t Y')) := by
  classical
  have := Fintype.ofFinite V
  have ⟨_, _, hYanti, ⟨_, hxY⟩, _, hnVC, _, _, _⟩ := hd
  by_cases hcomp : VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3))
  · exact ⟨Y ∪ {x t}, anticonnectedSet_union_singleton_of_not_complete hYanti (hxY t le_rfl) hnVC,
      Set.subset_union_left, Or.inl ⟨x, ydiamond_truncate_union hd ht hcomp hnbr1⟩⟩
  · exact ⟨Y, hYanti, subset_rfl, Or.inr ⟨x, hd, ht, hcomp, hno, hnbr1, hq⟩⟩

end PaperLib.PerfectGraph
