/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.TypeStar

/-!
# Facts about the sets of a wheel system

This file proves facts about the sets `Xᵢ` and `Aᵢ` of a wheel system `x₀, …, x_t`. Every `Xᵢ` is
anticonnected. For `i ≥ 1` the set `Aᵢ` contains `A₀`, and each of `x₀, …, xᵢ₊₁` has a neighbour in
it. It contains no term, and for `i < t` it contains no member of a hub. Finally, `Aᵢ` is maximal: a
vertex outside it with a neighbour in it, and not adjacent to `z`, is `Xᵢ`-complete.

## Main results

* `IsWheelSystem.anticonnectedSet_wheelSystemX`: each `Xᵢ` is anticonnected
* `IsWheelSystem.exists_nbr_wheelSystemA`: each of `x₀, …, xᵢ₊₁` has a neighbour in `Aᵢ`
* `IsWheelSystem.exists_nbr_of_mem_wheelSystemX`: the same for all vertices of `Xᵢ₊₁` and a set
  containing `Aᵢ`
* `IsPartialHub.notMem_wheelSystemA`: no member of a hub lies in `Aᵢ`
* `IsWheelSystem.vertexComplete_of_nbr_of_notMem`: the maximality of `Aᵢ`
* `IsWheelSystem.vertexComplete_and_not_adj_of_notMem`: a consequence for the vertices of
  `Aᵢ₊₁ \ Aᵢ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}

/-- Every `Xᵢ` is anticonnected. The set `X₀ = {x₀}` is a singleton, and `xᵢ₊₁` has a nonneighbour
in `Xᵢ`. -/
theorem IsWheelSystem.anticonnectedSet_wheelSystemX (hws : IsWheelSystem G z A₀ x t) (i : ℕ)
    (hi : i ≤ t) : AnticonnectedSet G (wheelSystemX x i) := by
  induction i with
  | zero =>
    rw [wheelSystemX_zero]
    exact anticonnectedSet_singleton (x 0)
  | succ n ih =>
    rw [wheelSystemX_succ]
    exact AnticonnectedSet.union_singleton (ih (by omega))
      (hws.not_vertexComplete (n + 1) (by omega) hi)

/-- `A₀ ⊆ Aᵢ` for every `i ≥ 1`, since no vertex of `A₀` is adjacent to both `x₀` and `x₁`. -/
theorem IsWheelSystem.subset_wheelSystemA_of_one_le (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x t) {i : ℕ} (hi : 1 ≤ i) : A₀ ⊆ wheelSystemA G z A₀ x i :=
  Set.subset_sUnion_of_mem ⟨subset_rfl, hframe.connectedSet, hframe.not_adj, fun v hv hc =>
    hws.start.2.2 v hv (wheelSystemX_one x ▸ vertexComplete_wheelSystemX_mono hi hc)⟩

/-- No term `xⱼ` lies in a set `Aᵢ`, since `z` is adjacent to every `xⱼ`. -/
theorem IsWheelSystem.term_notMem_wheelSystemA (hws : IsWheelSystem G z A₀ x t) {i j : ℕ}
    (hj : j ≤ t) : x j ∉ wheelSystemA G z A₀ x i :=
  fun h => wheelSystemA_no_nbr h (hws.adj j hj)

/-- `z ∉ Aᵢ` for `i ≤ t`, since `z` is `Xᵢ`-complete and `Aᵢ` has no `Xᵢ`-complete vertex. -/
theorem IsWheelSystem.z_notMem_wheelSystemA (hws : IsWheelSystem G z A₀ x t) {i : ℕ} (hi : i ≤ t) :
    z ∉ wheelSystemA G z A₀ x i :=
  fun hz => wheelSystemA_no_complete hz (hws.vertexComplete_z_wheelSystemX hi)

/-- The term `xᵢ` has a neighbour in `A_k` for every `k ≥ 1` with `k ≥ i - 1`. For `i ≤ 1` the
neighbour lies in `A₀`. -/
theorem IsWheelSystem.exists_nbr_wheelSystemA (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x t) {i k : ℕ} (hi : i ≤ t) (hk : 1 ≤ k) (hik : i ≤ k + 1) :
    ∃ a ∈ wheelSystemA G z A₀ x k, G.Adj (x i) a := by
  have hA₀ : A₀ ⊆ wheelSystemA G z A₀ x k := hws.subset_wheelSystemA_of_one_le hframe hk
  match i, hi, hik with
  | 0, _, _ => exact hws.start.1.imp fun _ ha => ⟨hA₀ ha.1, ha.2⟩
  | 1, _, _ => exact hws.start.2.1.imp fun _ ha => ⟨hA₀ ha.1, ha.2⟩
  | j + 2, hi, hik =>
    obtain ⟨a, ha, h⟩ := hws.exists_nbr_succ (Nat.succ_pos j) hi
    exact ⟨a, wheelSystemA_mono (Nat.le_of_succ_le_succ hik) ha, h⟩

/-- Let `x₀, …, x_t` be a wheel system, let `1 ≤ i < t`, and let `Aᵢ ⊆ S`. Then every vertex of
`Xᵢ₊₁` has a neighbour in `S`. -/
theorem IsWheelSystem.exists_nbr_of_mem_wheelSystemX (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x t) {i : ℕ} (hi : 1 ≤ i) (hit : i < t) {S : Set V}
    (hS : wheelSystemA G z A₀ x i ⊆ S) {y : V} (hy : y ∈ wheelSystemX x (i + 1)) :
    ∃ a ∈ S, G.Adj y a := by
  obtain ⟨j, hj, rfl⟩ := hy
  obtain ⟨a, ha, h⟩ := hws.exists_nbr_wheelSystemA hframe (hj.trans hit) hi hj
  exact ⟨a, hS ha, h⟩

/-- If `Y` satisfies the conditions of `IsPartialHub` for `x₀, …, x_t`, then no member of `Y` lies
in `Aⱼ` for `j < t`. Every member of `Y` is `Xⱼ`-complete, and `Aⱼ` has no `Xⱼ`-complete vertex. -/
theorem IsPartialHub.notMem_wheelSystemA {Y : Set V} (h : IsPartialHub G z A₀ x t Y) {j : ℕ}
    (hj : j < t) {y : V} (hy : y ∈ Y) : y ∉ wheelSystemA G z A₀ x j := by
  refine fun hmem => wheelSystemA_no_complete hmem ?_
  rintro _ ⟨k, hk, rfl⟩
  exact (h.vertexComplete_lt k (hk.trans_lt hj) y hy).symm

/-- Suppose `A₀ ⊆ Aᵢ` and `Xᵢ ⊆ X'ⱼ`, where `X'ⱼ` and `A'ⱼ` belong to a sequence `x'`. If `v` is a
nonneighbour of `z` with a neighbour in `Aᵢ`, and `v` is not `X'ⱼ`-complete, then `v ∈ A'ⱼ`. -/
theorem IsFrame.mem_wheelSystemA_of_nbr {x' : ℕ → V} {i j : ℕ}
    (hframe : IsFrame G z A₀) (hA₀ : A₀ ⊆ wheelSystemA G z A₀ x i)
    (hsub : wheelSystemX x i ⊆ wheelSystemX x' j) {v : V} (hz : ¬ G.Adj z v)
    (hv : ¬ VertexComplete G v (wheelSystemX x' j))
    (hnbr : ∃ a ∈ wheelSystemA G z A₀ x i, G.Adj v a) : v ∈ wheelSystemA G z A₀ x' j := by
  refine mem_wheelSystemA_of_witness (B := wheelSystemA G z A₀ x i ∪ {v})
    (hA₀.trans Set.subset_union_left)
    ((connectedSet_wheelSystemA hframe.nonempty).union_singleton hnbr)
    ?_ ?_ (Or.inr rfl)
  · rintro w (hw | rfl)
    · exact wheelSystemA_no_nbr hw
    · exact hz
  · rintro w (hw | rfl)
    · exact fun h => wheelSystemA_no_complete hw fun u hu => h u (hsub hu)
    · exact hv

/-- The maximality of `Aᵢ`. Let `i ≥ 1`. If `v ∉ Aᵢ` is not adjacent to `z` and has a neighbour in
`Aᵢ`, then `v` is `Xᵢ`-complete. -/
theorem IsWheelSystem.vertexComplete_of_nbr_of_notMem (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x t) {i : ℕ} (hi : 1 ≤ i) {v : V} (hz : ¬ G.Adj z v)
    (hnot : v ∉ wheelSystemA G z A₀ x i)
    (hnbr : ∃ a ∈ wheelSystemA G z A₀ x i, G.Adj v a) :
    VertexComplete G v (wheelSystemX x i) := by
  by_contra hcon
  exact hnot (hframe.mem_wheelSystemA_of_nbr (hws.subset_wheelSystemA_of_one_le hframe hi)
    subset_rfl hz hcon hnbr)

/-- Let `i ≥ 1`, and let `q ∈ Aᵢ₊₁` have a neighbour in `Aᵢ` but not lie in `Aᵢ`. Then `q` is
`Xᵢ`-complete and not adjacent to `xᵢ₊₁`. -/
theorem IsWheelSystem.vertexComplete_and_not_adj_of_notMem (hframe : IsFrame G z A₀)
    (hws : IsWheelSystem G z A₀ x t) {i : ℕ} (hi : 1 ≤ i) {q : V}
    (hq : q ∈ wheelSystemA G z A₀ x (i + 1)) (hnot : q ∉ wheelSystemA G z A₀ x i)
    (hnbr : ∃ a ∈ wheelSystemA G z A₀ x i, G.Adj q a) :
    VertexComplete G q (wheelSystemX x i) ∧ ¬ G.Adj q (x (i + 1)) :=
  have hc := hws.vertexComplete_of_nbr_of_notMem hframe hi (wheelSystemA_no_nbr hq) hnot hnbr
  ⟨hc, fun h => wheelSystemA_no_complete hq (vertexComplete_wheelSystemX_of_adj le_rfl hc h)⟩

end PaperLib.PerfectGraph
