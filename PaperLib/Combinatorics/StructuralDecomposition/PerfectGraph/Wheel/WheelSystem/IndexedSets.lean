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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# The sets `Xᵢ` and `Aᵢ` of a wheel system

A wheel system is built from a frame `(z, A₀)` and a sequence `x₀, x₁, …`. Write `Xᵢ` for `{x₀, …,
xᵢ}`. The set `Aᵢ` is the union of all connected sets that contain `A₀`, contain no neighbour of
`z`, and contain no `Xᵢ`-complete vertex. This file collects the facts about these sets that are
used throughout: `Xᵢ` grows with `i`, `Aᵢ` is connected and grows with `i`, and a connected set with
the defining properties lies in `Aᵢ`.

## Main results

* `connectedSet_wheelSystemA`: `Aᵢ` is connected
* `wheelSystemA_mono`: `Aᵢ` grows
* `mem_wheelSystemA_of_witness`: the membership test

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## `Xᵢ = {x₀, …, xᵢ}` -/

omit [Fintype V] [DecidableEq V] in
/-- A vertex lies in `Xᵢ` exactly when it is `x j` for some `j ≤ i`. -/
theorem mem_wheelSystemX {x : ℕ → V} {i : ℕ} {v : V} :
    v ∈ wheelSystemX x i ↔ ∃ j ≤ i, v = x j := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- For `j ≤ i`, the vertex `x j` lies in `Xᵢ`. -/
theorem self_mem_wheelSystemX (x : ℕ → V) {i j : ℕ} (h : j ≤ i) :
    x j ∈ wheelSystemX x i := ⟨j, h, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- For `i ≤ j`, the set `Xᵢ` is contained in `Xⱼ`. -/
theorem wheelSystemX_mono (x : ℕ → V) {i j : ℕ} (h : i ≤ j) :
    wheelSystemX x i ⊆ wheelSystemX x j := by
  rintro v ⟨k, hk, rfl⟩
  exact ⟨k, hk.trans h, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- `X₀ = {x₀}`. -/
theorem wheelSystemX_zero (x : ℕ → V) : wheelSystemX x 0 = {x 0} := by
  ext v
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Nat.le_zero.mp hk]
    rfl
  · rintro rfl
    exact ⟨0, le_rfl, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- `X₁ = {x₀, x₁}`. -/
theorem wheelSystemX_one (x : ℕ → V) : wheelSystemX x 1 = {x 0, x 1} := by
  ext v
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, le_rfl, rfl⟩

omit [DecidableEq V] [Fintype V] in
/-- Being `Xⱼ`-complete for a larger `j` is a stronger condition. -/
theorem vertexComplete_wheelSystemX_mono {G : SimpleGraph V} {x : ℕ → V} {i j : ℕ}
    (h : i ≤ j)
    {v : V} (hv : VertexComplete G v (wheelSystemX x j)) :
    VertexComplete G v (wheelSystemX x i) :=
  fun w hw => hv w (wheelSystemX_mono x h hw)

/-! ## `Aᵢ`, the maximal connected set avoiding `z` and the `Xᵢ`-complete vertices -/

/-- The defining family of `Aᵢ`. -/
private def Fam (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (i : ℕ) : Set (Set V) :=
  {A : Set V | A₀ ⊆ A ∧ ConnectedSet G A ∧ (∀ v ∈ A, ¬ G.Adj z v) ∧
    (∀ v ∈ A, ¬ VertexComplete G v (wheelSystemX x i))}

omit [Fintype V] [DecidableEq V] in
/-- Any member of the family is contained in `Aᵢ`. -/
private theorem subset_wheelSystemA {G : SimpleGraph V} {z : V} {A₀ A : Set V} {x : ℕ → V} {i : ℕ}
    (hA : A ∈ Fam G z A₀ x i) : A ⊆ wheelSystemA G z A₀ x i :=
  fun _ hv => ⟨A, hA, hv⟩

omit [Fintype V] [DecidableEq V] in
/-- `Aᵢ` contains no neighbour of `z`. -/
theorem wheelSystemA_no_nbr {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {i : ℕ}
    {v : V} (hv : v ∈ wheelSystemA G z A₀ x i) : ¬ G.Adj z v := by
  obtain ⟨A, ⟨_, _, hAz, _⟩, hvA⟩ := hv
  exact hAz v hvA

omit [Fintype V] [DecidableEq V] in
/-- `Aᵢ` contains no `Xᵢ`-complete vertex. -/
theorem wheelSystemA_no_complete {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {i : ℕ}
    {v : V} (hv : v ∈ wheelSystemA G z A₀ x i) :
    ¬ VertexComplete G v (wheelSystemX x i) := by
  obtain ⟨A, ⟨_, _, _, hAX⟩, hvA⟩ := hv
  exact hAX v hvA

omit [DecidableEq V] [Fintype V] in
/-- For a frame `(z, A₀)` in which no vertex of `A₀` is `Xᵢ`-complete, the set `A₀` is contained in
`Aᵢ`. -/
theorem A₀_subset_wheelSystemA {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {i : ℕ}
    (hframe : IsFrame G z A₀)
    (hnc : ∀ v ∈ A₀, ¬ VertexComplete G v (wheelSystemX x i)) :
    A₀ ⊆ wheelSystemA G z A₀ x i :=
  subset_wheelSystemA ⟨subset_rfl, hframe.connectedSet, hframe.not_adj, hnc⟩

omit [Fintype V] [DecidableEq V] in
/-- Reachability in an induced subgraph transfers to a larger induced subgraph. -/
private theorem reachable_induce_mono {H : SimpleGraph V} {A B : Set V}
    (hAB : A ⊆ B) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (hr : (H.induce A).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (H.induce B).Reachable ⟨u, hAB hu⟩ ⟨v, hAB hv⟩ := by
  obtain ⟨p⟩ := hr
  exact ⟨SimpleGraph.Walk.map
    (⟨fun w => ⟨w.1, hAB w.2⟩, fun {_ _} hab => hab⟩ : (H.induce A) →g (H.induce B)) p⟩

omit [DecidableEq V] [Fintype V] in
/-- If `A₀` is nonempty, then `Aᵢ` is connected, since every set in the family contains `A₀`. -/
theorem connectedSet_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {i : ℕ}
    (hne : A₀.Nonempty) : ConnectedSet G (wheelSystemA G z A₀ x i) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, ha⟩ := hne
  -- every vertex of the union reaches `a`
  have key : ∀ u : ↥(wheelSystemA G z A₀ x i), ∀ (haU : a ∈ wheelSystemA G z A₀ x i),
      (G.induce (wheelSystemA G z A₀ x i)).Reachable u ⟨a, haU⟩ := by
    rintro ⟨u, hu⟩ haU
    obtain ⟨A, hA, huA⟩ := hu
    have hsub : A ⊆ wheelSystemA G z A₀ x i := subset_wheelSystemA hA
    have haA : a ∈ A := hA.1 ha
    exact reachable_induce_mono hsub huA haA (hA.2.1 ⟨u, huA⟩ ⟨a, haA⟩)
  intro u v
  by_cases haU : a ∈ wheelSystemA G z A₀ x i
  · exact (key u haU).trans (key v haU).symm
  · exact absurd (u.2) (by
      intro hu
      obtain ⟨A, hA, _⟩ := hu
      exact haU (subset_wheelSystemA hA (hA.1 ha)))

omit [DecidableEq V] [Fintype V] in
/-- For `i ≤ j`, the set `Aᵢ` is contained in `Aⱼ`. -/
theorem wheelSystemA_mono [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {i j : ℕ}
    (h : i ≤ j) : wheelSystemA G z A₀ x i ⊆ wheelSystemA G z A₀ x j := by
  classical
  have := Fintype.ofFinite V
  rintro v ⟨A, ⟨hA₀, hAconn, hAz, hAX⟩, hvA⟩
  exact ⟨A, ⟨hA₀, hAconn, hAz, fun w hw hc =>
    hAX w hw (vertexComplete_wheelSystemX_mono h hc)⟩, hvA⟩

omit [Fintype V] [DecidableEq V] in
/-- A connected set containing `A₀`, with no neighbour of `z` and no `Xᵢ`-complete vertex, has all
its vertices in `Aᵢ`. -/
theorem mem_wheelSystemA_of_witness {G : SimpleGraph V} {z : V} {A₀ B : Set V} {x : ℕ → V}
    {i : ℕ} (hA₀ : A₀ ⊆ B) (hcon : ConnectedSet G B) (hz : ∀ v ∈ B, ¬ G.Adj z v)
    (hX : ∀ v ∈ B, ¬ VertexComplete G v (wheelSystemX x i)) {b : V} (hb : b ∈ B) :
    b ∈ wheelSystemA G z A₀ x i :=
  ⟨B, ⟨hA₀, hcon, hz, hX⟩, hb⟩

omit [DecidableEq V] [Fintype V] in
/-- A witness set containing a neighbour of `u` gives a neighbour of `u` in `Aᵢ`. -/
theorem exists_adj_wheelSystemA_of_witness [Finite V] {G : SimpleGraph V} {z : V} {A₀ B : Set V}
    {x : ℕ → V} {i : ℕ} (hA₀ : A₀ ⊆ B) (hcon : ConnectedSet G B) (hz : ∀ v ∈ B, ¬ G.Adj z v)
    (hX : ∀ v ∈ B, ¬ VertexComplete G v (wheelSystemX x i)) {u : V}
    (hu : ∃ b ∈ B, G.Adj u b) :
    ∃ a ∈ wheelSystemA G z A₀ x i, G.Adj u a := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨b, hb, hub⟩ := hu
  exact ⟨b, mem_wheelSystemA_of_witness hA₀ hcon hz hX hb, hub⟩

end PaperLib.PerfectGraph
