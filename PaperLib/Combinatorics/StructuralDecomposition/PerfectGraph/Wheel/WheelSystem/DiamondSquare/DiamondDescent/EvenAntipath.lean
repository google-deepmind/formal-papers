/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.CommonNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# An even antipath to `A_{t−2}`

In the descent for diamonds, let `w ∈ A_{t−2}` be adjacent to `x_{t−1}`. There is an antipath
between `x_{t−1}` and `w` with interior in `X_{t−2}`. If none of them is even, a square of smaller
height appears. This file proves that, when no such square exists, one of these antipaths is even.
The argument is used twice.

## Main results

* `exists_even_antipath_to_wheelSystemA`: an even antipath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `x₀, …, x_t` be a wheel system with `t ≥ 4`. For every `w ∈ A_{t−2}` there is an antipath
between `x_{t−1}` and `w` with interior in `X_{t−2}`. -/
theorem exists_antipath_to_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    {w : V} (hwA2 : w ∈ wheelSystemA G z A₀ x (t - 2)) :
    ∃ Q : List V, IsAntipathFrom G Q (x (t - 1)) w ∧
      ∀ y ∈ interior Q, y ∈ wheelSystemX x (t - 2) := by
  classical
  have := Fintype.ofFinite V
  have ⟨_, hinj, _, _, _, hcond3, _⟩ := hws
  have hwX2 : w ∉ wheelSystemX x (t - 2) := by
    rintro ⟨j, hj, rfl⟩
    exact x_notMem_wheelSystemA hws (by omega : j ≤ t) hwA2
  have hx1X2 : x (t - 1) ∉ wheelSystemX x (t - 2) := by
    rintro ⟨j, hj, hje⟩
    have := hinj (t - 1) (by omega) j (by omega) hje
    omega
  have hwnc : ¬ VertexComplete G w (wheelSystemX x (t - 2)) :=
    wheelSystemA_no_complete hwA2
  have hx1nc : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 2)) := by
    have h := hcond3 (t - 1) (by omega) (by omega)
    have he : t - 1 - 1 = t - 2 := by omega
    rwa [he] at h
  have hwnn : ∃ y ∈ wheelSystemX x (t - 2), ¬ G.Adj w y := by
    by_contra hcon
    push Not at hcon
    exact hwnc fun y hy => hcon y hy
  have hx1nn : ∃ y ∈ wheelSystemX x (t - 2), ¬ G.Adj (x (t - 1)) y := by
    by_contra hcon
    push Not at hcon
    exact hx1nc fun y hy => hcon y hy
  exact exists_antipath_interior_in
    (anticonnected_wheelSystemX hws (t - 2) (by omega)) hx1X2 hwX2 hx1nn hwnn

omit [DecidableEq V] [Fintype V] in
private theorem square_from_all_odd [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V}
    {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hno1 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a)
    {w : V} (hwA2 : w ∈ wheelSystemA G z A₀ x (t - 2))
    (hw1 : G.Adj (x (t - 1)) w)
    (hodd : ∀ Q : List V, IsAntipathFrom G Q (x (t - 1)) w →
      (∀ y ∈ interior Q, y ∈ wheelSystemX x (t - 2)) → Odd (pathLength Q)) :
    ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y' := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨hws, _, hYanti, ⟨_, hxY⟩, _, hnVC, _, _, _⟩ := id hd
  have ⟨_, hinj, _, _, _, _, hzadj⟩ := hws
  -- `w ∉ A_{t−3}`, since `x_{t−1}` has no neighbour there
  have hwA3 : w ∉ wheelSystemA G z A₀ x (t - 3) := fun h => hno1 w h hw1
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_to_wheelSystemA hws ht hwA2
  have hQp : IsPathFrom Gᶜ Q (x (t - 1)) w := hQ
  have hQmem : ∀ y ∈ Q, y = x (t - 1) ∨ y = w ∨ y ∈ wheelSystemX x (t - 2) := by
    intro y hy
    by_cases h1 : y = x (t - 1)
    · exact Or.inl h1
    by_cases h2 : y = w
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQint y
      ((mem_interior_iff_of_pathFrom hQp).mpr ⟨hy, h1, h2⟩)))
  have hQnotA3 : ∀ y ∈ Q, y ∉ wheelSystemA G z A₀ x (t - 3) := by
    intro y hy
    rcases hQmem y hy with h | h | h
    · exact h ▸ x_notMem_wheelSystemA hws (by omega : t - 1 ≤ t)
    · exact h ▸ hwA3
    · obtain ⟨j, hj, hje⟩ := h
      exact hje ▸ x_notMem_wheelSystemA hws (by omega : j ≤ t)
  have hintT : ∀ y ∈ interior Q, ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj y a := by
    intro y hy
    obtain ⟨j, hj, hje⟩ := hQint y hy
    subst hje
    exact exists_nbr_wheelSystemA hframe hws (i := j) (k := t - 3)
      (by omega) (by omega) (by omega)
  have hintz : ∀ y ∈ interior Q, G.Adj z y := by
    intro y hy
    obtain ⟨j, hj, hje⟩ := hQint y hy
    exact hje ▸ hzadj j (by omega)
  have hend := exists_adj_end_of_odd_antipath hBerge
    (connectedSet_wheelSystemA hframe.nonempty)
    (z_notMem_wheelSystemA_of_le hws (by omega))
    (fun a ha => wheelSystemA_no_nbr ha)
    hQ (hodd Q hQ hQint) hw1 hQnotA3 hintT hintz
  have hwnbr : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj w a := by
    rcases hend with ⟨a, ha, hadj⟩ | h
    · exact absurd hadj (hno1 a ha)
    · exact h
  obtain ⟨-, hwx2⟩ := vertexComplete_of_common_neighbour hframe hd ht hwA2 hwA3 hwnbr
  have hadj12 : G.Adj (x (t - 1)) (x (t - 2)) := by
    by_contra hnadj
    -- otherwise `x_{t−1}-x_{t−2}-w` is an even antipath with interior in `X_{t−2}`
    have hne12 : x (t - 1) ≠ x (t - 2) := by
      intro h
      have := hinj (t - 1) (by omega) (t - 2) (by omega) h
      omega
    have hne2w : x (t - 2) ≠ w := fun h =>
      x_notMem_wheelSystemA hws (by omega : t - 2 ≤ t) (h ▸ hwA2)
    have hne1w : x (t - 1) ≠ w := fun h =>
      x_notMem_wheelSystemA hws (by omega : t - 1 ≤ t) (h ▸ hwA2)
    have hpair : IsPathFrom Gᶜ [x (t - 2), w] (x (t - 2)) w := by
      refine ⟨isPathList_pair ?_, rfl, rfl⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨hne2w, fun h => hwx2 h.symm⟩
    have hcons : IsPathFrom Gᶜ (x (t - 1) :: [x (t - 2), w]) (x (t - 1)) w := by
      refine isPathFrom_cons hpair ?_ ?_ ?_
      · rw [SimpleGraph.compl_adj]; exact ⟨hne12, hnadj⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hne12, hne1w⟩
      · intro y hy hy2
        rcases List.mem_cons.mp hy with h | h
        · exact absurd h hy2
        · rw [List.mem_singleton] at h
          subst h
          rw [SimpleGraph.compl_adj]
          rintro ⟨-, hnadj'⟩
          exact hnadj' hw1
    have hoddQ := hodd (x (t - 1) :: [x (t - 2), w]) hcons (by
      intro y hy
      have : interior (x (t - 1) :: [x (t - 2), w]) = [x (t - 2)] := rfl
      rw [this] at hy
      rw [List.mem_singleton] at hy
      exact hy ▸ self_mem_wheelSystemX x (le_refl (t - 2)))
    have : pathLength (x (t - 1) :: [x (t - 2), w]) = 2 := rfl
    rw [this] at hoddQ
    exact (Nat.not_odd_iff_even.mpr (by decide)) hoddQ
  refine ⟨Y ∪ {x t}, ?_, Set.subset_union_left, x,
    isYSquare_union_of_isYDiamond hd ht hadj12 hno1
      ⟨w, hwA2, hw1.symm, hwnbr⟩⟩
  exact anticonnectedSet_union_singleton_of_not_complete hYanti (hxY t le_rfl) hnVC

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-diamond with `t ≥
4`. Suppose `x_{t−1}` has no neighbour in `A_{t−3}`, and no anticonnected `Y' ⊇ Y` has a `Y'`-square
of height `t − 1`. If `w ∈ A_{t−2}` is adjacent to `x_{t−1}`, then some antipath between `x_{t−1}`
and `w` with interior in `X_{t−2}` is even. -/
theorem exists_even_antipath_to_wheelSystemA [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V}
    {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    (hno1 : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x (t - 1)) a)
    {w : V} (hwA2 : w ∈ wheelSystemA G z A₀ x (t - 2))
    (hw1 : G.Adj (x (t - 1)) w)
    (hnone : ¬ ∃ Y' : Set V, AnticonnectedSet G Y' ∧ Y ⊆ Y' ∧
      ∃ x' : ℕ → V, IsYSquare G z A₀ x' (t - 1) Y') :
    ∃ Q : List V, IsAntipathFrom G Q (x (t - 1)) w ∧
      (∀ y ∈ interior Q, y ∈ wheelSystemX x (t - 2)) ∧ Even (pathLength Q) := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  refine hnone (square_from_all_odd hG hframe hd ht hno1 hwA2 hw1 ?_)
  intro Q hQ hQint
  exact hcon Q hQ hQint

end PaperLib.PerfectGraph
