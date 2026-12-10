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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Facts about the sets of a wheel system

This file proves facts about the sets `Xᵢ` and `Aᵢ` of a wheel system that the later proofs use
without comment. Every `Xᵢ` is anticonnected. `A₀ ⊆ Aᵢ` for `i ≥ 1`, and no term and no hub vertex
lies in the relevant `Aᵢ`. Each term has a neighbour in the right `Aᵢ`. Finally `Aᵢ` is maximal: a
vertex outside it with a neighbour in it, and not adjacent to `z`, is `Xᵢ`-complete.

## Main results

* `anticonnected_wheelSystemX`: each `Xᵢ` is anticonnected
* `vertexComplete_of_nbr_of_notMem`: the maximality of `Aᵢ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## `Xᵢ` -/

omit [Fintype V] [DecidableEq V] in
private theorem wheelSystemX_succ (x : ℕ → V) (i : ℕ) :
    wheelSystemX x (i + 1) = wheelSystemX x i ∪ {x (i + 1)} := by
  ext v
  simp only [wheelSystemX, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_or_ge k (i + 1) with h | h
    · exact Or.inl ⟨k, by omega, rfl⟩
    · have : k = i + 1 := by omega
      exact Or.inr (by rw [this])
  · rintro (⟨k, hk, rfl⟩ | rfl)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨i + 1, le_rfl, rfl⟩

omit [DecidableEq V] [Fintype V] in
/-- **Every `Xᵢ` is anticonnected.**  Induction on `i`: `X₀ = {x₀}` is a singleton, and
`xᵢ₊₁` is not `Xᵢ`-complete, so it has a `Ḡ`-neighbour in `Xᵢ`. -/
theorem anticonnected_wheelSystemX [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t) :
    ∀ i ≤ t, AnticonnectedSet G (wheelSystemX x i) := by
  classical
  have := Fintype.ofFinite V
  intro i
  induction i with
  | zero =>
    intro _
    rw [wheelSystemX_zero]
    exact connectedSet_singleton Gᶜ (x 0)
  | succ n ih =>
    intro hn
    have hIH := ih (by omega)
    obtain ⟨w, hw, hnadj⟩ : ∃ w ∈ wheelSystemX x n, ¬ G.Adj (x (n + 1)) w := by
      by_contra hcon
      push Not at hcon
      exact hws.not_vertexComplete (n + 1) (by omega) hn (by
        intro w hw
        have h := hcon w hw
        exact h)
    have hne : x (n + 1) ∉ wheelSystemX x n := by
      intro hmem
      obtain ⟨k, hk, hkeq⟩ := hmem
      have := hws.inj (n + 1) hn k (by omega) hkeq
      omega
    rw [wheelSystemX_succ]
    refine connectedSet_union_singleton (G := Gᶜ) hIH ⟨w, hw, ?_⟩
    rw [SimpleGraph.compl_adj]
    exact ⟨fun h => hne (h ▸ hw), hnadj⟩

/-! ## `Aᵢ` -/

omit [DecidableEq V] [Fintype V] in
/-- No vertex of `A₀` is `Xᵢ`-complete, for `i ≥ 1`. -/
private theorem A₀_no_complete [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) {i : ℕ} (hi : 1 ≤ i) :
    ∀ v ∈ A₀, ¬ VertexComplete G v (wheelSystemX x i) := by
  classical
  have := Fintype.ofFinite V
  intro v hv hcon
  have ⟨_, _, hA₀nc⟩ := hws.start
  refine hA₀nc v hv ?_
  intro w hw
  rcases hw with hw | hw
  · exact hcon w (mem_wheelSystemX.2 ⟨0, by omega, hw⟩)
  · rw [Set.mem_singleton_iff] at hw
    exact hcon w (mem_wheelSystemX.2 ⟨1, by omega, hw⟩)

omit [DecidableEq V] [Fintype V] in
/-- `A₀ ⊆ Aᵢ` for every `i ≥ 1`. -/
theorem subset_wheelSystemA_of_one_le [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x :
    ℕ → V}
    {t : ℕ} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x t) {i : ℕ}
    (hi : 1 ≤ i) : A₀ ⊆ wheelSystemA G z A₀ x i :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  A₀_subset_wheelSystemA hframe (A₀_no_complete hws hi)

omit [DecidableEq V] [Fintype V] in
/-- A neighbour of `z` never lies in `Aᵢ`. -/
private theorem notMem_wheelSystemA_of_adj_z {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {i : ℕ} {v : V} (h : G.Adj z v) : v ∉ wheelSystemA G z A₀ x i :=
  fun hv => wheelSystemA_no_nbr hv h

omit [DecidableEq V] [Fintype V] in
/-- No `xⱼ` lies in any `Aᵢ`: `z` is adjacent to every `xⱼ`. -/
theorem x_notMem_wheelSystemA {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hws : IsWheelSystem G z A₀ x t) {i j : ℕ} (hj : j ≤ t) :
    x j ∉ wheelSystemA G z A₀ x i :=
  open scoped Classical in
  notMem_wheelSystemA_of_adj_z (hws.adj j hj)

omit [DecidableEq V] [Fintype V] in
/-- `z ∉ Aᵢ` for `i ≤ t`, since `z` is `Xᵢ`-complete and `Aᵢ` has no `Xᵢ`-complete vertex. -/
theorem z_notMem_wheelSystemA_of_le [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hws : IsWheelSystem G z A₀ x t) {i : ℕ} (hi : i ≤ t) :
    z ∉ wheelSystemA G z A₀ x i := by
  classical
  have := Fintype.ofFinite V
  intro hz
  refine wheelSystemA_no_complete hz ?_
  rintro w ⟨j, hj, rfl⟩
  exact hws.adj j (by omega)

omit [DecidableEq V] [Fintype V] in
/-- **Condition 2 of the wheel-system definition, in `Aᵢ` form.**  `xᵢ` has a neighbour in
`A_{i−1}`, hence in every `A_k` with `k ≥ i − 1` (and `k ≥ 1`).  For `i = 0, 1` the
neighbour is supplied by the frame clause and `A₀ ⊆ A_k`. -/
theorem exists_nbr_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x t)
    {i k : ℕ} (hi : i ≤ t) (hk : 1 ≤ k) (hik : i ≤ k + 1) :
    ∃ a ∈ wheelSystemA G z A₀ x k, G.Adj (x i) a := by
  classical
  have := Fintype.ofFinite V
  have hA₀ : A₀ ⊆ wheelSystemA G z A₀ x k := subset_wheelSystemA_of_one_le hframe hws hk
  have ⟨hstart0, hstart1, _⟩ := hws.start
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · interval_cases i
    · obtain ⟨a, ha, hadj⟩ := hstart0
      exact ⟨a, hA₀ ha, hadj⟩
    · obtain ⟨a, ha, hadj⟩ := hstart1
      exact ⟨a, hA₀ ha, hadj⟩
  · obtain ⟨B, hB0, hBc, ⟨b, hb, hadj⟩, hBz, hBnc⟩ := hws.exists_connectedSet i hge hi
    exact ⟨b, wheelSystemA_mono (by omega)
      (mem_wheelSystemA_of_witness hB0 hBc hBz hBnc hb), hadj⟩

omit [DecidableEq V] [Fintype V] in
/-- If `x₀, …, x_{t−1}` are `Y`-complete, then no member of `Y` lies in `Aⱼ` for `j < t`. Every
member of `Y` is `Xⱼ`-complete, and `Aⱼ` has no `Xⱼ`-complete vertex. -/
theorem not_mem_wheelSystemA_of_mem_hub [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x :
    ℕ → V}
    {t : ℕ} {Y : Set V} (hVC : ∀ i < t, VertexComplete G (x i) Y) {j : ℕ} (hj : j < t)
    {y : V} (hy : y ∈ Y) : y ∉ wheelSystemA G z A₀ x j := by
  classical
  have := Fintype.ofFinite V
  intro hmem
  refine wheelSystemA_no_complete hmem ?_
  rintro w ⟨k, hk, rfl⟩
  exact (hVC k (by omega) y hy).symm

omit [DecidableEq V] [Fintype V] in
/-- The maximality of `Aᵢ`. Let `i ≥ 1`. If `v ∉ Aᵢ` is not adjacent to `z` and has a neighbour in
`Aᵢ`, then `v` is `Xᵢ`-complete. Otherwise `Aᵢ ∪ {v}` would belong to the family whose union is
`Aᵢ`. -/
theorem vertexComplete_of_nbr_of_notMem [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x t)
    {i : ℕ} (hi : 1 ≤ i) {v : V} (hz : ¬ G.Adj z v)
    (hnot : v ∉ wheelSystemA G z A₀ x i)
    (hnbr : ∃ a ∈ wheelSystemA G z A₀ x i, G.Adj v a) :
    VertexComplete G v (wheelSystemX x i) := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  refine hnot ?_
  refine mem_wheelSystemA_of_witness
    (B := wheelSystemA G z A₀ x i ∪ {v})
    (Set.Subset.trans (subset_wheelSystemA_of_one_le hframe hws hi) Set.subset_union_left)
    (connectedSet_union_singleton
      (connectedSet_wheelSystemA hframe.nonempty) hnbr)
    ?_ ?_ (Or.inr rfl)
  · rintro w (hw | hw)
    · exact wheelSystemA_no_nbr hw
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact hz
  · rintro w (hw | hw)
    · exact wheelSystemA_no_complete hw
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact hcon

end PaperLib.PerfectGraph
