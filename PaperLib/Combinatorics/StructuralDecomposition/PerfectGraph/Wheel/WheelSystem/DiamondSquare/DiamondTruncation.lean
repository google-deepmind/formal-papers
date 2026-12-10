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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# Truncating a diamond

Let `x₀, …, x_t` be a `Y`-diamond. A common step says that if `x_{t-1}` is `X_{t-3}`-complete, then
`x₀, …, x_{t-1}` is a `(Y ∪ {x_t})`-diamond of height `t - 1`. This file proves this, together with
the facts it rests on: a wheel system can be truncated, `Y ∪ {w}` is anticonnected when `w` is not
`Y`-complete, and `x_t` is not adjacent to `x_{t-1}`.

## Main results

* `ydiamond_truncate_union`: the truncated diamond

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Truncating a wheel system: `x₀,…,x_s` is a wheel system whenever `x₀,…,x_t`
is and `1 ≤ s ≤ t`. -/
theorem wheelSystem_truncate {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t s : ℕ} (hws : IsWheelSystem G z A₀ x t) (hs : 1 ≤ s) (hst : s ≤ t) :
    IsWheelSystem G z A₀ x s := by
  obtain ⟨-, hinj, hout, hfr, h2, h3, h4⟩ := hws
  exact ⟨hs, fun j hj k hk h => hinj j (by omega) k (by omega) h,
    fun j hj => hout j (by omega), hfr,
    fun i hi hit => h2 i hi (by omega),
    fun i hi hit => h3 i hi (by omega),
    fun j hj => h4 j (by omega)⟩

omit [Fintype V] [DecidableEq V] in
/-- If `Y` is anticonnected, `w ∉ Y`, and `w` is not `Y`-complete, then `Y ∪ {w}` is anticonnected.
-/
theorem anticonnectedSet_union_singleton_of_not_complete {G : SimpleGraph V} {Y : Set V} {w : V}
    (hY : AnticonnectedSet G Y) (hw : w ∉ Y) (hnc : ¬ VertexComplete G w Y) :
    AnticonnectedSet G (Y ∪ {w}) := by
  obtain ⟨y, hyY, hnadj⟩ : ∃ y ∈ Y, ¬ G.Adj w y := by
    by_contra hcon
    push Not at hcon
    exact hnc (fun y hy => hcon y hy)
  refine connectedSet_union_singleton (G := Gᶜ) hY ?_
  refine ⟨y, hyY, ?_⟩
  rw [SimpleGraph.compl_adj]
  exact ⟨fun h => hw (h ▸ hyY), hnadj⟩

omit [DecidableEq V] [Fintype V] in
/-- In a `Y`-diamond `x₀,…,x_t`, the vertex `x_t` is not adjacent to `x_{t−1}`.

`x_t` is `X_{t−2}`-complete by definition, and clause 3 of the wheel-system
definition (at `i = t`) says `x_t` is not `X_{t−1}`-complete; since
`X_{t−1} = X_{t−2} ∪ {x_{t−1}}`, the missing neighbour can only be `x_{t−1}`. -/
theorem ydiamond_top_nonadj [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (hd : IsYDiamond G z A₀ x t Y) :
    ¬ G.Adj (x t) (x (t - 1)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hws, -, -, -, -, -, ht3, hXc, -⟩ := hd
  obtain ⟨-, -, -, -, -, h3, -⟩ := hws
  intro hadj
  refine h3 t (by omega) le_rfl ?_
  intro v hv
  rw [mem_wheelSystemX] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  rcases Nat.lt_or_ge j (t - 1) with hlt | hge
  · exact hXc (x j) (mem_wheelSystemX.2 ⟨j, by omega, rfl⟩)
  · have : j = t - 1 := by omega
    subst this
    exact hadj

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_t` be a `Y`-diamond with `t ≥ 4`. If `x_{t-1}` is `X_{t-3}`-complete and has a
neighbour in `A_{t-3}`, then `x₀, …, x_{t-1}` is a `(Y ∪ {x_t})`-diamond. -/
theorem ydiamond_truncate_union [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hcomp : VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3)))
    (hnbr : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a) :
    IsYDiamond G z A₀ x (t - 1) (Y ∪ {x t}) := by
  classical
  have := Fintype.ofFinite V
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, hnVC, ht3, hXc, hA⟩ := hd
  obtain ⟨-, hinj, hout, -, -, -, -⟩ := id hws
  have hidx : t - 1 - 2 = t - 3 := by omega
  refine ⟨wheelSystem_truncate hws (by omega) (by omega), ?_, ?_, ⟨?_, ?_⟩, ?_, ?_,
    by omega, ?_, ?_⟩
  · exact hYne.mono Set.subset_union_left
  · refine anticonnectedSet_union_singleton_of_not_complete hYanti (hxY t le_rfl) hnVC
  · rintro (hz | hz)
    · exact hzY hz
    · rw [Set.mem_singleton_iff] at hz
      exact (hout t le_rfl).2 hz.symm
  · rintro i hi (hy | hy)
    · exact hxY i (by omega) hy
    · rw [Set.mem_singleton_iff] at hy
      have := hinj i (by omega) t le_rfl hy
      omega
  · intro i hi y hy
    rcases hy with hy | hy
    · exact hVC i (by omega) y hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact (hXc (x i) (mem_wheelSystemX.2 ⟨i, by omega, rfl⟩)).symm
  · intro hcon
    exact hnonadj (hcon (x t) (Or.inr rfl)).symm
  · rw [hidx]; exact hcomp
  · rw [hidx]; exact hnbr

end PaperLib.PerfectGraph
