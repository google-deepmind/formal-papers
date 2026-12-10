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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Definitions for the height-two theorem

This file sets up the proof of the height-two theorem. It gives basic facts about `A₁`, and defines
the hypothesis and conclusion of the theorem, the induction hypothesis, and good sets. The proof
takes a hub `Y` of minimum size for which the theorem fails, a vertex `y ∈ Y`, and a good set for
`y` of minimum size.

## Main definitions

* `HeightTwoHypothesis`: the hypotheses on `Y`
* `HeightTwoConclusion`: the conclusion for `Y`
* `HeightTwoInduction`: the induction hypothesis
* `IsGoodSet`: good sets

## Main results

* `exists_minimal_isGoodSet`: a good set of minimum size

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Bookkeeping about `wheelSystemA` -/

omit [Fintype V] [DecidableEq V] in
/-- A walk of `G|A` lifts to a walk of `G|B` whenever `A ⊆ B`. -/
private theorem reachable_induce_mono {G : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (hr : (G.induce A).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce B).Reachable ⟨u, hAB hu⟩ ⟨v, hAB hv⟩ := by
  obtain ⟨p⟩ := hr
  exact ⟨SimpleGraph.Walk.map
    (⟨fun w => ⟨w.1, hAB w.2⟩, fun {_ _} h => h⟩ : (G.induce A) →g (G.induce B)) p⟩

omit [Fintype V] [DecidableEq V] in
/-- `X₁ = {x₀, x₁}`. -/
theorem wheelSystemX_one_eq_pair (x : ℕ → V) :
    wheelSystemX x 1 = ({x 0, x 1} : Set V) := by
  ext v
  simp only [wheelSystemX, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    interval_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- Membership in `Aᵢ` exhibits a member of the defining family. -/
theorem mem_wheelSystemA {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {i : ℕ} {v : V} (hv : v ∈ wheelSystemA G z A₀ x i) :
    ∃ A : Set V, (A₀ ⊆ A ∧ ConnectedSet G A ∧ (∀ w ∈ A, ¬ G.Adj z w) ∧
      (∀ w ∈ A, ¬ VertexComplete G w (wheelSystemX x i))) ∧ v ∈ A := hv

omit [Fintype V] [DecidableEq V] in
/-- Any member of the defining family of `Aᵢ` is contained in `Aᵢ`. -/
private theorem subset_wheelSystemA {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {i : ℕ} {A : Set V} (hA : A₀ ⊆ A) (hAc : ConnectedSet G A)
    (hAz : ∀ w ∈ A, ¬ G.Adj z w)
    (hAX : ∀ w ∈ A, ¬ VertexComplete G w (wheelSystemX x i)) :
    A ⊆ wheelSystemA G z A₀ x i :=
  fun _w hw => ⟨A, ⟨hA, hAc, hAz, hAX⟩, hw⟩

omit [DecidableEq V] [Fintype V] in
/-- `Aᵢ` contains no neighbour of `z`. -/
theorem wheelSystemA_no_z [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {i : ℕ} : ∀ v ∈ wheelSystemA G z A₀ x i, ¬ G.Adj z v := by
  classical
  have := Fintype.ofFinite V
  intro v hv
  obtain ⟨A, ⟨-, -, hAz, -⟩, hvA⟩ := mem_wheelSystemA hv
  exact hAz v hvA

omit [DecidableEq V] [Fintype V] in
/-- No vertex of `Aᵢ` is `Xᵢ`-complete. -/
theorem not_vertexComplete_of_mem_wheelSystemA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {i : ℕ} :
    ∀ v ∈ wheelSystemA G z A₀ x i, ¬ VertexComplete G v (wheelSystemX x i) := by
  classical
  have := Fintype.ofFinite V
  intro v hv
  obtain ⟨A, ⟨-, -, -, hAX⟩, hvA⟩ := mem_wheelSystemA hv
  exact hAX v hvA

omit [DecidableEq V] [Fintype V] in
/-- `A₀ ⊆ A₁`. The set `A₀` belongs to the family that defines `A₁`, because no vertex of `A₀` is
adjacent to both `x₀` and `x₁`. -/
theorem subset_wheelSystemA_one [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x t) :
    A₀ ⊆ wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  refine subset_wheelSystemA Set.Subset.rfl hframe.connectedSet hframe.not_adj ?_
  intro w hw
  rw [wheelSystemX_one_eq_pair]
  exact hws.start.2.2 w hw

omit [DecidableEq V] [Fintype V] in
/-- `A₁` is connected. -/
private theorem A1_connected [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x t) :
    ConnectedSet G (wheelSystemA G z A₀ x 1) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a₀, ha₀⟩ := hframe.nonempty
  have hsub : A₀ ⊆ wheelSystemA G z A₀ x 1 := subset_wheelSystemA_one hframe hws
  have key : ∀ u : ↥(wheelSystemA G z A₀ x 1),
      (G.induce (wheelSystemA G z A₀ x 1)).Reachable u ⟨a₀, hsub ha₀⟩ := by
    rintro ⟨u, hu⟩
    obtain ⟨A, ⟨hA0, hAc, hAz, hAX⟩, huA⟩ := mem_wheelSystemA hu
    have hAsub : A ⊆ wheelSystemA G z A₀ x 1 := subset_wheelSystemA hA0 hAc hAz hAX
    have ha₀A : a₀ ∈ A := hA0 ha₀
    exact reachable_induce_mono hAsub huA ha₀A (hAc ⟨u, huA⟩ ⟨a₀, ha₀A⟩)
  intro u v
  exact (key u).trans (key v).symm

omit [DecidableEq V] [Fintype V] in
/-- `x₀` has a neighbour in `A₁` (it has one in `A₀`). -/
private theorem x0_nb_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x t) :
    ∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj (x 0) a := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, ha, hadj⟩ := hws.start.1
  exact ⟨a, subset_wheelSystemA_one hframe hws ha, hadj⟩

omit [DecidableEq V] [Fintype V] in
/-- `x₁` has a neighbour in `A₁`. -/
private theorem x1_nb_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x t) :
    ∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj (x 1) a := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, ha, hadj⟩ := hws.start.2.1
  exact ⟨a, subset_wheelSystemA_one hframe hws ha, hadj⟩

omit [DecidableEq V] [Fintype V] in
/-- `x₂` has a neighbour in `A₁`, by the connected-set condition of a wheel system at `i = 2`. -/
private theorem x2_nb_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) :
    ∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj (x 2) a := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨B, hB0, hBc, ⟨b, hbB, hadj⟩, hBz, hBX⟩ := hws.exists_connectedSet 2 (by omega) (by omega)
  refine ⟨b, subset_wheelSystemA hB0 hBc hBz ?_ hbB, hadj⟩
  simpa using hBX

omit [Fintype V] [DecidableEq V] in
/-- `x₀` and `x₁` are nonadjacent: condition 3 of a wheel system at `i = 1` says
that `x₁` is not `X₀ = {x₀}`-complete. -/
theorem x0_not_adj_x1 {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (hws : IsWheelSystem G z A₀ x t) : ¬ G.Adj (x 0) (x 1) := by
  intro hadj
  refine hws.not_vertexComplete 1 (by omega) hws.one_le ?_
  intro w hw
  obtain ⟨j, hj, rfl⟩ := hw
  interval_cases j
  exact hadj.symm

/-! ### Good sets and induction setup -/

/-- The set `A` is good for `y`: `A ⊆ A₁` is connected, contains neighbours of `x₀`, `x₁`, `x₂` and
`y`, and contains a neighbour of every member of `Y` that is not adjacent to `x₂`. -/
@[expose] def IsGoodSet (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (Y : Set V)
    (y : V) (A : Set V) : Prop :=
  A ⊆ wheelSystemA G z A₀ x 1 ∧ ConnectedSet G A ∧
    (∃ a ∈ A, G.Adj (x 0) a) ∧ (∃ a ∈ A, G.Adj (x 1) a) ∧ (∃ a ∈ A, G.Adj (x 2) a) ∧
    (∀ w ∈ Y, ¬ G.Adj w (x 2) → ∃ a ∈ A, G.Adj w a) ∧
    (∃ a ∈ A, G.Adj y a)

/-- The hypotheses of the height-two theorem on `Y`: it avoids `z, x₀, x₁, x₂`, it is anticonnected,
`x₀` and `x₁` are `Y`-complete, `x₂` is not, and every member of `Y` nonadjacent to `x₂` has a
neighbour in `A₁` and is adjacent to `z`. -/
@[expose] def HeightTwoHypothesis (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (Y : Set V)
    : Prop :=
  (∀ y ∈ Y, y ≠ z ∧ y ≠ x 0 ∧ y ≠ x 1 ∧ y ≠ x 2) ∧
  AnticonnectedSet G Y ∧
  VertexComplete G (x 0) Y ∧ VertexComplete G (x 1) Y ∧ ¬ VertexComplete G (x 2) Y ∧
  (∀ y ∈ Y, ¬ G.Adj y (x 2) →
    (∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) ∧ G.Adj y z)

omit [Fintype V] [DecidableEq V] in
/-- Under the height-two hypothesis, `x₀` is complete to `Y`. -/
theorem HeightTwoHypothesis.complete_x0 {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {Y : Set V} (h : HeightTwoHypothesis G z A₀ x Y) : VertexComplete G (x 0) Y := by
  obtain ⟨-, -, h0, -⟩ := h
  exact h0

omit [Fintype V] [DecidableEq V] in
/-- Under the height-two hypothesis, `x₁` is complete to `Y`. -/
theorem HeightTwoHypothesis.complete_x1 {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {Y : Set V} (h : HeightTwoHypothesis G z A₀ x Y) : VertexComplete G (x 1) Y := by
  obtain ⟨-, -, -, h1, -⟩ := h
  exact h1

/-- The conclusion of the height-two theorem for `Y`: `z` is `Y`-complete, and there is a wheel with
hub `Y` whose rim contains `x₀`, `x₁` and `z` and lies in `{x₀, x₁, z} ∪ A₁`. -/
@[expose] def HeightTwoConclusion (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (Y : Set V)
    : Prop :=
  VertexComplete G z Y ∧
    ∃ C : List V, IsWheel G C Y ∧
      x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C ∧
      {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ wheelSystemA G z A₀ x 1

/-- The height-two theorem for hubs with fewer than `n` vertices, in every induced subgraph of `G`.
The proof applies the theorem inside an induced subgraph, so the induction must range over all of
them. -/
@[expose] def HeightTwoInduction (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ (S : Set V) (z' : ↥S) (A' : Set ↥S) (x' : ℕ → ↥S) (Y' : Set ↥S),
    InF7 (G.induce S) → IsFrame (G.induce S) z' A' →
    IsWheelSystem (G.induce S) z' A' x' 2 → Y'.ncard < n →
    HeightTwoHypothesis (G.induce S) z' A' x' Y' → HeightTwoConclusion (G.induce S) z' A' x' Y'

omit [DecidableEq V] [Fintype V] in
/-- `A₁` itself is a good set for `y` whenever `y` has a neighbour in `A₁`. -/
private theorem goodA_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    {y : V} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x 2)
    (hHyp : HeightTwoHypothesis G z A₀ x Y) (hy : ∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) :
    IsGoodSet G z A₀ x Y y (wheelSystemA G z A₀ x 1) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, _, _, _, _, hnb⟩ := hHyp
  exact ⟨Set.Subset.rfl, A1_connected hframe hws, x0_nb_A1 hframe hws, x1_nb_A1 hframe hws,
    x2_nb_A1 hws, fun w hw hnw => (hnb w hw hnw).1, hy⟩

omit [Fintype V] [DecidableEq V] in
/-- A set that satisfies the hypotheses of the height-two theorem is nonempty, since `x₂` is not
complete to it. -/
theorem nonempty_of_heightTwoHypothesis {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y :
    Set V}
    (hHyp : HeightTwoHypothesis G z A₀ x Y) : Y.Nonempty := by
  obtain ⟨_, _, _, _, hx2, _⟩ := hHyp
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact hx2 (by rw [h]; intro w hw; exact absurd hw (Set.notMem_empty w))

omit [Fintype V] [DecidableEq V] in
/-- A good set is nonempty, since it contains a neighbour of `x₀`. -/
theorem nonempty_of_isGoodSet {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {Y : Set V} {y : V} {A : Set V} (hA : IsGoodSet G z A₀ x Y y A) : A.Nonempty := by
  obtain ⟨_, _, ⟨a, ha, -⟩, _⟩ := hA
  exact ⟨a, ha⟩

omit [Fintype V] [DecidableEq V] in
/-- Some vertex of `Y` is nonadjacent to `x₂`. -/
theorem exists_nonneighbour_x2 {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) :
    ∃ y ∈ Y, ¬ G.Adj y (x 2) := by
  obtain ⟨_, _, _, _, h, _⟩ := hHyp
  simp only [VertexComplete, not_forall] at h
  obtain ⟨y, hy⟩ := h
  obtain ⟨hyY, hyadj⟩ := by simpa using hy
  exact ⟨y, hyY, fun hcon => hyadj hcon.symm⟩

omit [Fintype V] [DecidableEq V] in
/-- If `(C, W)` is a wheel whose rim lies in `{x₀, x₁, z} ∪ A₁`, then some vertex of `A₁` is
`W`-complete. The wheel has two disjoint `W`-complete rim edges, so four `W`-complete rim vertices,
and only three of them can lie in `{x₀, x₁, z}`. -/
theorem exists_complete_mem_wheelSystemA_one {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {W : Set V} {C : List V} (hW : IsWheel G C W)
    (hCsub : {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ wheelSystemA G z A₀ x 1) :
    ∃ a ∈ wheelSystemA G z A₀ x 1, VertexComplete G a W := by
  obtain ⟨-, -, -, -, -, a, b, c, d, ha, hb, hc, hd, hab, hcd, hac, had, hbc, hbd⟩ := hW
  by_contra hcon
  push Not at hcon
  have step : ∀ w : V, w ∈ C → VertexComplete G w W → w = x 0 ∨ w = x 1 ∨ w = z := by
    intro w hw hwW
    rcases hCsub hw with h | h
    · simpa using h
    · exact absurd hwW (hcon w h)
  have ha' := step a ha hab.2.1
  have hb' := step b hb hab.2.2
  have hc' := step c hc hcd.2.1
  have hd' := step d hd hcd.2.2
  have hab' : a ≠ b := hab.1.ne
  have hcd' : c ≠ d := hcd.1.ne
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;>
    rcases hc' with hc' | hc' | hc' <;> rcases hd' with hd' | hd' | hd' <;> simp_all

omit [DecidableEq V] [Fintype V] in
/-- Let `Y` satisfy the hypotheses of the height-two theorem. If `y` has a neighbour in `A₁`, then
there is a good set for `y` of minimum size. -/
theorem exists_minimal_isGoodSet [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {Y : Set V} {y : V} (hframe : IsFrame G z A₀) (hws : IsWheelSystem G z A₀ x 2)
    (hHyp : HeightTwoHypothesis G z A₀ x Y) (hy : ∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) :
    ∃ A : Set V, IsGoodSet G z A₀ x Y y A ∧
      ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨A, hA, hAmin⟩ :
      ∃ A ∈ {B : Set V | IsGoodSet G z A₀ x Y y B},
        ∀ B ∈ {B : Set V | IsGoodSet G z A₀ x Y y B}, A.ncard ≤ B.ncard :=
    Set.exists_min_image _ Set.ncard (Set.toFinite _)
      ⟨wheelSystemA G z A₀ x 1, goodA_A1 hframe hws hHyp hy⟩
  exact ⟨A, hA, hAmin⟩

omit [DecidableEq V] [Fintype V] in
private theorem aux [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (step : ∀ Y : Set V, HeightTwoHypothesis G z A₀ x Y →
      (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion G z
          A₀ x Y') →
      HeightTwoConclusion G z A₀ x Y) :
    ∀ Y : Set V, HeightTwoHypothesis G z A₀ x Y → HeightTwoConclusion G z A₀ x Y := by
  classical
  have := Fintype.ofFinite V
  have main : ∀ n : ℕ, ∀ Y : Set V, Y.ncard ≤ n →
      HeightTwoHypothesis G z A₀ x Y → HeightTwoConclusion G z A₀ x Y := by
    intro n
    induction n with
    | zero =>
        intro Y hcard hHyp
        exfalso
        have hYe : Y = ∅ := (Set.ncard_eq_zero (Set.toFinite Y)).mp (Nat.le_zero.mp hcard)
        exact absurd hYe (Set.nonempty_iff_ne_empty.mp (nonempty_of_heightTwoHypothesis hHyp))
    | succ n ihn =>
        intro Y hcard hHyp
        exact step Y hHyp (fun Y' hlt hHyp' => ihn Y' (by omega) hHyp')
  exact fun Y hHyp => main Y.ncard Y le_rfl hHyp

end PaperLib.PerfectGraph
