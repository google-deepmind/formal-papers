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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.ChangeOfTerms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.HoleThroughCenter
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.LastTermToHub
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.MiddleVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.HeightTwoTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# Small heights

This file handles the smallest heights of diamonds and squares. There is no `Y`-square of height
three and no polished `Y`-diamond of height four. A `Y`-diamond of height three gives a wheel with
hub `Y ∪ {x₃}`.

## Main results

* `no_low_ySquare_and_wheel_of_low_yDiamond`: the three facts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `x₀, …, x_t` be a wheel system with `t ≥ 2`. Let `q ∈ A₂` be `X₁`-complete and not adjacent
to `x₂`, and let `a ∈ A₁` be adjacent to `q` and `x₂`. If some antipath from `x₂` to `a` with
interior in `X₁` is odd, then it extends by `q` and `z` to an antihole of length more than four that
contains `x₀`, `x₁` and `z`. -/
private theorem exists_long_antihole_of_antipath {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t) (ht : 2 ≤ t)
    {q a : V} (hqA2 : q ∈ wheelSystemA G z A₀ x 2)
    (hqX1 : VertexComplete G q (wheelSystemX x 1)) (hqx2 : ¬ G.Adj q (x 2))
    (haA1 : a ∈ wheelSystemA G z A₀ x 1) (hqa : G.Adj q a) (hax2 : G.Adj a (x 2))
    {Q : List V} (hQ : IsAntipathFrom G Q (x 2) a) (hQodd : Odd (pathLength Q))
    (hQint : ∀ y ∈ interior Q, y ∈ wheelSystemX x 1) :
    ∃ D : List V, IsAntiholeList G D ∧ 4 < D.length ∧ x 0 ∈ D ∧ x 1 ∈ D ∧ z ∈ D := by
  have hQ' : Q = [x 2, x 0, x 1, a] ∨ Q = [x 2, x 1, x 0, a] :=
    hQ.eq_four_of_interior_subset_pair hQodd (fun h => h.2 hax2.symm) fun w hw => by
      simpa [wheelSystemX_one] using hQint w hw
  have hz2 := hws.z_notMem_wheelSystemA ht
  refine ⟨z :: q :: Q, hQ.isAntiholeList_of_two_witnesses hQint hqX1
    (hws.vertexComplete_z_wheelSystemX (one_le_two.trans ht))
    (fun h => wheelSystemA_no_nbr hqA2 h.symm) hqx2 hqa (wheelSystemA_no_nbr haA1) (hws.adj 2 ht),
    ?_⟩
  rcases hQ' with rfl | rfl <;> simp

/-- Let `x₀, …, x_t` be a wheel system. A path from `x₀` to `x₁` with interior in `A₀` closes with
`z` to a hole of length more than four that contains `x₀`, `x₁` and `z`. -/
private theorem exists_long_hole_through_frame {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) :
    ∃ C : List V, IsHoleList G C ∧ 4 < C.length ∧ x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C := by
  obtain ⟨h0, h1, hnc⟩ := hws.start
  obtain ⟨P, hP, hPA⟩ := hframe.connectedSet.exists_path_interior_in h0 h1
  have hlen := hP.isPathList.length_eq_pathLength_add_one
  have hP3 : 3 ≤ pathLength P := by
    have h3 := hP.three_le_length_of_not_adj (hws.term_ne (Nat.zero_le t) hws.one_le
      Nat.zero_ne_one) hws.not_adj_zero_one
    by_contra hcon
    obtain ⟨b, rfl, hb0, hb1⟩ := hP.exists_eq_triple_of_length_two (by omega)
    refine hnc b (hPA b (by simp [interior])) ?_
    rintro v (rfl | rfl)
    exacts [hb0.symm, hb1]
  obtain ⟨h0P, h1P⟩ := hP.ends_mem
  refine ⟨z :: P, hws.isHoleList_of_path (Nat.zero_le t) hws.one_le hws.one_le hP
    (Nat.le_of_succ_le hP3) fun v hv => hws.subset_wheelSystemA_of_one_le hframe le_rfl (hPA v hv),
    ?_, List.mem_cons_of_mem _ h0P, List.mem_cons_of_mem _ h1P, List.mem_cons_self⟩
  rw [List.length_cons]
  omega

/-- Let `x₀, …, x_t` be a wheel system with `t ≥ 2`. Let `w` be adjacent to `x₂` and have no
neighbour in `A₁`. Then no neighbour `q ∈ A₂` of `w` has a neighbour in `A₁`. This rules out squares
of height three and polished diamonds of height four. Otherwise there is an antihole and a hole of
length more than four that both contain `x₀`, `x₁` and `z`. -/
private theorem false_of_common_neighbour_two [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V}
    {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t)
    (ht : 2 ≤ t) {w q : V} (hqw : G.Adj q w) (hwx2 : G.Adj w (x 2))
    (hwA1 : ∀ a ∈ wheelSystemA G z A₀ x 1, ¬ G.Adj w a) (hqA2 : q ∈ wheelSystemA G z A₀ x 2)
    (hqb : ∃ b ∈ wheelSystemA G z A₀ x 1, G.Adj q b) : False := by
  obtain ⟨hqX1, hqx2⟩ := hws.vertexComplete_and_not_adj_of_notMem hframe le_rfl hqA2
    (fun h => hwA1 q h hqw.symm) hqb
  obtain ⟨a, haA1, hqa, hax2, Q, hQ, hQodd, hQint⟩ := exists_middle_vertex hG.toInF5 hws ht hwx2
    hwA1 (wheelSystemA_no_nbr hqA2) hqw hqX1 hqx2 (connectedSet_wheelSystemA hframe.nonempty)
    subset_rfl hqb (hws.exists_nbr_wheelSystemA hframe ht le_rfl le_rfl)
  obtain ⟨D, hD, hD4, h0D, h1D, hzD⟩ :=
    exists_long_antihole_of_antipath hws ht hqA2 hqX1 hqx2 haA1 hqa hax2 hQ hQodd hQint
  obtain ⟨C, hC, hC4, h0C, h1C, hzC⟩ := exists_long_hole_through_frame hframe hws
  exact absurd (length_antihole_le_four_of_three_shared hG.toInF6 hC hC4 hD
    (hws.term_ne (Nat.zero_le t) hws.one_le Nat.zero_ne_one) (hws.ne_z 0 (Nat.zero_le t))
    (hws.ne_z 1 hws.one_le) ⟨h0C, h0D⟩ ⟨h1C, h1D⟩ ⟨hzC, hzD⟩)
    (Nat.not_le.mpr hD4)

/-- Let `G` be in `F₇`. If `x₀, …, x₃` is a `Y`-diamond, then `z` is `Y`-complete and there is a
wheel with hub `Y ∪ {x₃}`, by the height-two theorem for `x₀, x₁, x₂` and this hub. -/
private theorem wheel_of_height_three_yDiamond [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {Y : Set V} {x : ℕ → V}
    (hdia : IsYDiamond G z A₀ x 3 Y) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C (Y ∪ {x 3}) := by
  have hws := hdia.isWheelSystem
  have hsub : ∀ y ∈ Y ∪ {x 3}, y ≠ z ∧ y ≠ x 0 ∧ y ≠ x 1 ∧ y ≠ x 2 := by
    have hx (j : ℕ) (hj : j < 3) : ∀ y ∈ Y ∪ {x 3}, y ≠ x j := by
      rintro y (hy | rfl)
      exacts [ne_of_mem_of_not_mem hy (hdia.notMem.2 j hj.le), hws.term_ne le_rfl hj.le hj.ne']
    refine fun y hy => ⟨?_, hx 0 (by omega) y hy, hx 1 (by omega) y hy, hx 2 (by omega) y hy⟩
    rcases hy with hy | rfl
    exacts [ne_of_mem_of_not_mem hy hdia.notMem.1, hws.ne_z 3 le_rfl]
  have hc (j : ℕ) (hj : j ≤ 1) : VertexComplete G (x j) (Y ∪ {x 3}) :=
    vertexComplete_union_singleton.mpr ⟨hdia.vertexComplete_lt j (by omega),
      (hdia.vertexComplete_last (x j) (self_mem_wheelSystemX x hj)).symm⟩
  have hnb : ∀ y ∈ Y ∪ {x 3}, ¬ G.Adj y (x 2) →
      (∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) ∧ G.Adj y z := by
    rintro y (hy | rfl) hnadj
    · exact absurd (hdia.vertexComplete_lt 2 (by omega) y hy).symm hnadj
    · exact ⟨hdia.exists_adj, (hws.adj 3 le_rfl).symm⟩
  obtain ⟨hz, C, hC, -⟩ := exists_wheel_of_heightTwo G hG z A₀ hframe x
    (hws.truncate one_le_two (Nat.le_succ 2)) (Y ∪ {x 3}) hsub
    (hdia.anticonnected.union_singleton hdia.not_vertexComplete_last)
    (hc 0 zero_le_one) (hc 1 le_rfl) (fun h => hdia.not_adj_last (h (x 3) (Or.inr rfl)).symm) hnb
  exact ⟨hz.mono Set.subset_union_left, C, hC⟩

/-- Let `G` be in `F₇`, and let `(z, A₀)` be a frame. There is no `Y`-square of height three and no
polished `Y`-diamond of height four. If `x₀, …, x₃` is a `Y`-diamond of height three, then `z` is
`Y`-complete and there is a wheel with hub `Y ∪ {x₃}`. This is statement 20.2 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem no_low_ySquare_and_wheel_of_low_yDiamond [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V) :
    (¬ ∃ x : ℕ → V, IsYSquare G z A₀ x 3 Y) ∧
    (¬ ∃ x : ℕ → V, IsPolishedYDiamond G z A₀ x 4 Y) ∧
    (∀ x : ℕ → V, IsYDiamond G z A₀ x 3 Y →
      VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C (Y ∪ {x 3})) := by
  refine ⟨?_, ?_, fun _ hdia => wheel_of_height_three_yDiamond hG hframe hdia⟩
  · rintro ⟨x, hY, h32, h3A1, a, haA2, ha3, haA1⟩
    exact false_of_common_neighbour_two hG hframe hY.isWheelSystem (by omega) ha3 h32 h3A1 haA2 haA1
  · rintro ⟨x, hd, -, -, h4A1, -, a, haA2, ha4, -, haA1⟩
    exact false_of_common_neighbour_two hG hframe hd.isWheelSystem (by omega) ha4
      (hd.vertexComplete_last (x 2) (self_mem_wheelSystemX x le_rfl)) h4A1 haA2 haA1

end PaperLib.PerfectGraph
