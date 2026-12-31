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
import Mathlib.Tactic.TypeStar

/-!
# The sets `Xᵢ` and `Aᵢ` of a wheel system

A wheel system is built from a frame `(z, A₀)` and a sequence `x₀, x₁, …`. Write `Xᵢ` for `{x₀, …,
xᵢ}`. The set `Aᵢ` is the union of all connected sets that contain `A₀`, contain no neighbour of
`z`, and contain no `Xᵢ`-complete vertex. This file proves the basic facts about these sets: `Xᵢ`
grows with `i`, `Aᵢ` is connected and grows with `i`, a connected set with the defining properties
lies in `Aᵢ`, and `xᵢ₊₁` has a neighbour in `Aᵢ`.

## Main results

* `connectedSet_wheelSystemA`: `Aᵢ` is connected
* `wheelSystemA_mono`: `Aᵢ` grows
* `mem_wheelSystemA_of_witness`: the membership test
* `IsWheelSystem.exists_nbr_succ`: the term `xᵢ₊₁` has a neighbour in `Aᵢ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}

/-! ## `Xᵢ = {x₀, …, xᵢ}` -/

/-- A vertex lies in `Xᵢ` exactly when it is `x j` for some `j ≤ i`. -/
theorem mem_wheelSystemX {i : ℕ} {v : V} : v ∈ wheelSystemX x i ↔ ∃ j ≤ i, v = x j := Iff.rfl

/-- For `j ≤ i`, the vertex `x j` lies in `Xᵢ`. -/
theorem self_mem_wheelSystemX (x : ℕ → V) {i j : ℕ} (h : j ≤ i) :
    x j ∈ wheelSystemX x i := ⟨j, h, rfl⟩

/-- For `i ≤ j`, the set `Xᵢ` is contained in `Xⱼ`. -/
theorem wheelSystemX_mono (x : ℕ → V) {i j : ℕ} (h : i ≤ j) :
    wheelSystemX x i ⊆ wheelSystemX x j :=
  fun _ ⟨k, hk, hv⟩ => ⟨k, hk.trans h, hv⟩

/-- If two sequences agree up to `r`, then their sets `Xᵢ` are equal for all `i ≤ r`. -/
theorem wheelSystemX_congr {x' : ℕ → V} {r i : ℕ} (h : ∀ j ≤ r, x j = x' j) (hi : i ≤ r) :
    wheelSystemX x i = wheelSystemX x' i :=
  Set.ext fun _ => exists_congr fun j => and_congr_right fun hj => by rw [h j (hj.trans hi)]

/-- The set `X_{k+1}` is obtained from `X_k` by adjoining `x (k + 1)`. -/
theorem wheelSystemX_succ (x : ℕ → V) (k : ℕ) :
    wheelSystemX x (k + 1) = wheelSystemX x k ∪ {x (k + 1)} := by
  ext v
  simp [mem_wheelSystemX, Nat.le_succ_iff, or_and_right, exists_or, or_comm]

/-- `X₀ = {x₀}`. -/
theorem wheelSystemX_zero (x : ℕ → V) : wheelSystemX x 0 = {x 0} := by
  ext v
  simp [mem_wheelSystemX]

/-- `X₁ = {x₀, x₁}`. -/
theorem wheelSystemX_one (x : ℕ → V) : wheelSystemX x 1 = {x 0, x 1} := by
  rw [wheelSystemX_succ, wheelSystemX_zero, Set.singleton_union]

/-- The first two terms of a wheel system are not adjacent, because `x₁` is not `X₀`-complete. -/
theorem IsWheelSystem.not_adj_zero_one {t : ℕ} (hws : IsWheelSystem G z A₀ x t) :
    ¬ G.Adj (x 0) (x 1) := fun h => hws.not_vertexComplete 1 le_rfl hws.one_le <| by
  rw [Nat.sub_self, wheelSystemX_zero]
  rintro _ rfl
  exact h.symm

/-- Being `Xⱼ`-complete for a larger `j` is a stronger condition. -/
theorem vertexComplete_wheelSystemX_mono {i j : ℕ} (h : i ≤ j) {v : V}
    (hv : VertexComplete G v (wheelSystemX x j)) : VertexComplete G v (wheelSystemX x i) :=
  hv.mono (wheelSystemX_mono x h)

/-- Let `i ≤ j + 1`. If `v` is `Xⱼ`-complete and adjacent to `x i`, then `v` is `Xᵢ`-complete. -/
theorem vertexComplete_wheelSystemX_of_adj {i j : ℕ} (hij : i ≤ j + 1) {v : V}
    (hv : VertexComplete G v (wheelSystemX x j)) (hadj : G.Adj v (x i)) :
    VertexComplete G v (wheelSystemX x i) := by
  rintro w ⟨k, hk, rfl⟩
  rcases Nat.lt_or_ge j k with h | h
  · rwa [show k = i by omega]
  · exact hv (x k) ⟨k, h, rfl⟩

/-- In a wheel system `x₀, …, x_t`, the vertex `z` is `Xᵢ`-complete for `i ≤ t`. -/
theorem IsWheelSystem.vertexComplete_z_wheelSystemX {t : ℕ} (hws : IsWheelSystem G z A₀ x t) {i : ℕ}
    (hi : i ≤ t) : VertexComplete G z (wheelSystemX x i) := by
  rintro w ⟨j, hj, rfl⟩
  exact hws.adj j (hj.trans hi)

/-! ## `Aᵢ`, the maximal connected set avoiding `z` and the `Xᵢ`-complete vertices -/

/-- `Aᵢ` contains no neighbour of `z`. -/
theorem wheelSystemA_no_nbr {i : ℕ} {v : V} (hv : v ∈ wheelSystemA G z A₀ x i) :
    ¬ G.Adj z v := by
  obtain ⟨A, ⟨-, -, hAz, -⟩, hvA⟩ := hv
  exact hAz v hvA

/-- `Aᵢ` contains no `Xᵢ`-complete vertex. -/
theorem wheelSystemA_no_complete {i : ℕ} {v : V} (hv : v ∈ wheelSystemA G z A₀ x i) :
    ¬ VertexComplete G v (wheelSystemX x i) := by
  obtain ⟨A, ⟨-, -, -, hAX⟩, hvA⟩ := hv
  exact hAX v hvA

/-- If `A₀` is nonempty, then `Aᵢ` is connected, since every set in the family contains `A₀`. -/
theorem connectedSet_wheelSystemA {i : ℕ} (hne : A₀.Nonempty) :
    ConnectedSet G (wheelSystemA G z A₀ x i) := by
  obtain ⟨a, ha⟩ := hne
  exact connectedSet_of_reachableIn (b := a) fun u ⟨A, hA, hu⟩ =>
    hA.2.1.reachableIn (Set.subset_sUnion_of_mem hA) hu (hA.1 ha)

/-- For `i ≤ j`, the set `Aᵢ` is contained in `Aⱼ`. -/
theorem wheelSystemA_mono {i j : ℕ} (h : i ≤ j) :
    wheelSystemA G z A₀ x i ⊆ wheelSystemA G z A₀ x j :=
  Set.sUnion_subset_sUnion fun _ ⟨hA₀, hAconn, hAz, hAX⟩ => ⟨hA₀, hAconn, hAz, fun w hw hc =>
    hAX w hw (vertexComplete_wheelSystemX_mono h hc)⟩

/-- If two sequences agree up to `r`, then their sets `Aᵢ` are equal for all `i ≤ r`. -/
theorem wheelSystemA_congr {x' : ℕ → V} {r i : ℕ} (h : ∀ j ≤ r, x j = x' j) (hi : i ≤ r) :
    wheelSystemA G z A₀ x i = wheelSystemA G z A₀ x' i := by
  rw [wheelSystemA, wheelSystemA, wheelSystemX_congr h hi]

/-- A connected set containing `A₀`, with no neighbour of `z` and no `Xᵢ`-complete vertex, has all
its vertices in `Aᵢ`. -/
theorem mem_wheelSystemA_of_witness {B : Set V} {i : ℕ} (hA₀ : A₀ ⊆ B) (hcon : ConnectedSet G B)
    (hz : ∀ v ∈ B, ¬ G.Adj z v) (hX : ∀ v ∈ B, ¬ VertexComplete G v (wheelSystemX x i)) {b : V}
    (hb : b ∈ B) : b ∈ wheelSystemA G z A₀ x i :=
  ⟨B, ⟨hA₀, hcon, hz, hX⟩, hb⟩

/-- A vertex has a neighbour in `Aᵢ` exactly when it has a neighbour in one of the connected sets
whose union is `Aᵢ`. -/
theorem exists_nbr_wheelSystemA_iff {i : ℕ} {v : V} :
    (∃ a ∈ wheelSystemA G z A₀ x i, G.Adj v a) ↔
      ∃ B : Set V, A₀ ⊆ B ∧ ConnectedSet G B ∧ (∃ b ∈ B, G.Adj v b) ∧ (∀ u ∈ B, ¬ G.Adj z u) ∧
        ∀ u ∈ B, ¬ VertexComplete G u (wheelSystemX x i) :=
  ⟨fun ⟨a, ⟨B, ⟨h0, hB, hz, hX⟩, ha⟩, h⟩ => ⟨B, h0, hB, ⟨a, ha, h⟩, hz, hX⟩,
    fun ⟨B, h0, hB, ⟨a, ha, h⟩, hz, hX⟩ => ⟨a, ⟨B, ⟨h0, hB, hz, hX⟩, ha⟩, h⟩⟩

/-- In a wheel system `x₀, …, x_t`, the term `xᵢ₊₁` has a neighbour in `Aᵢ` for `1 ≤ i < t`. -/
theorem IsWheelSystem.exists_nbr_succ {t : ℕ} (hws : IsWheelSystem G z A₀ x t) {i : ℕ} (hi : 1 ≤ i)
    (hit : i < t) : ∃ a ∈ wheelSystemA G z A₀ x i, G.Adj (x (i + 1)) a :=
  exists_nbr_wheelSystemA_iff.mpr (hws.exists_connectedSet (i + 1) (Nat.succ_le_succ hi) hit)

end PaperLib.PerfectGraph
