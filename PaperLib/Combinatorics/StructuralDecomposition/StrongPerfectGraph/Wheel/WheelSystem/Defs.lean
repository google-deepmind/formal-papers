/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Frames, wheel systems, kites and tails

A frame `(z, A₀)` is a vertex `z` and a nonempty connected set `A₀` that contains no neighbour of
`z`. A wheel system for the frame is a sequence `x₀, …, x_t` of distinct neighbours of `z` outside
`A₀` in which no term after the first is complete to the earlier terms. Write `Xᵢ` for the set `{x₀,
…, xᵢ}`, and `Aᵢ` for the union of the connected sets that contain `A₀` and contain neither a
neighbour of `z` nor an `Xᵢ`-complete vertex. This file defines frames, wheel systems, hubs,
`Y`-diamonds, `Y`-squares and polished `Y`-diamonds. It also defines kites and tails.

## Main definitions

* `IsFrame`: frames
* `wheelSystemX`: the set of the first terms of a sequence
* `wheelSystemA`: the sets `Aᵢ` of a wheel system
* `IsWheelSystem`: wheel systems
* `IsPartialHub`: the conditions shared by hubs, `Y`-diamonds and `Y`-squares
* `IsHubForWheelSystem`: hubs for a wheel system
* `IsYWheelSystem`: the conditions shared by `Y`-diamonds and `Y`-squares
* `IsYDiamond`: `Y`-diamonds
* `IsYSquare`: `Y`-squares
* `IsPolishedYDiamond`: polished `Y`-diamonds
* `HasSmallerSystem`: diamonds and squares that are smaller than one of height `t`
* `IsKite`: kites for a wheel
* `IsTail`: tails for a rim vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The pair `(z, A₀)` is a frame: `A₀` is a nonempty connected set that does not contain `z` and
contains no neighbour of `z`. -/
structure IsFrame (G : SimpleGraph V) (z : V) (A₀ : Set V) : Prop where
  /-- The set `A₀` is nonempty. -/
  nonempty : A₀.Nonempty
  /-- The set `A₀` is connected. -/
  connectedSet : ConnectedSet G A₀
  /-- The vertex `z` is not in `A₀`. -/
  notMem : z ∉ A₀
  /-- No vertex of `A₀` is adjacent to `z`. -/
  not_adj : ∀ v ∈ A₀, ¬ G.Adj z v

/-- The set `Xᵢ = {x₀, …, xᵢ}` of the first `i + 1` terms of the sequence `x`. -/
@[expose] def wheelSystemX (x : ℕ → V) (i : ℕ) : Set V := {v : V | ∃ j ≤ i, v = x j}

/-- The set `Aᵢ`: the union of all connected sets that contain `A₀` and contain neither a neighbour
of `z` nor an `Xᵢ`-complete vertex. -/
@[expose] def wheelSystemA (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (i : ℕ) : Set V :=
  ⋃₀ {A : Set V | A₀ ⊆ A ∧ ConnectedSet G A ∧ (∀ v ∈ A, ¬ G.Adj z v) ∧
        (∀ v ∈ A, ¬ VertexComplete G v (wheelSystemX x i))}

/-- The sequence `x₀, …, x_t` with `t ≥ 1` is a wheel system for the frame `(z, A₀)`. Its terms are
distinct, different from `z`, adjacent to `z`, and outside `A₀`. Both `x₀` and `x₁` have neighbours
in `A₀`, and no vertex of `A₀` is adjacent to both. For `2 ≤ i ≤ t`, some connected set containing
`A₀` contains a neighbour of `xᵢ`, and contains no neighbour of `z` and no `Xᵢ₋₁`-complete vertex.
For `1 ≤ i ≤ t`, the term `xᵢ` is not `Xᵢ₋₁`-complete. -/
structure IsWheelSystem (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) : Prop where
  /-- The sequence has at least two terms. -/
  one_le : 1 ≤ t
  /-- The terms are distinct. -/
  inj : ∀ j ≤ t, ∀ k ≤ t, x j = x k → j = k
  /-- Every term is outside `A₀` and different from `z`. -/
  notMem_and_ne : ∀ j ≤ t, x j ∉ A₀ ∧ x j ≠ z
  /-- Both `x₀` and `x₁` have neighbours in `A₀`, and no vertex of `A₀` is adjacent to both. -/
  start : (∃ a ∈ A₀, G.Adj (x 0) a) ∧ (∃ a ∈ A₀, G.Adj (x 1) a) ∧
    ∀ a ∈ A₀, ¬ VertexComplete G a ({x 0, x 1} : Set V)
  /-- For `2 ≤ i ≤ t`, some connected set containing `A₀` contains a neighbour of `xᵢ`, and
  contains no neighbour of `z` and no `Xᵢ₋₁`-complete vertex. -/
  exists_connectedSet : ∀ i, 2 ≤ i → i ≤ t →
    ∃ B : Set V, A₀ ⊆ B ∧ ConnectedSet G B ∧ (∃ b ∈ B, G.Adj (x i) b) ∧
      (∀ v ∈ B, ¬ G.Adj z v) ∧
      (∀ v ∈ B, ¬ VertexComplete G v (wheelSystemX x (i - 1)))
  /-- For `1 ≤ i ≤ t`, the term `xᵢ` is not `Xᵢ₋₁`-complete. -/
  not_vertexComplete : ∀ i, 1 ≤ i → i ≤ t → ¬ VertexComplete G (x i) (wheelSystemX x (i - 1))
  /-- Every term is adjacent to `z`. -/
  adj : ∀ j ≤ t, G.Adj z (x j)

variable {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}

/-- No term of a wheel system for the frame `(z, A₀)` is `z`. -/
theorem IsWheelSystem.ne_z (hws : IsWheelSystem G z A₀ x t) (j : ℕ) (hj : j ≤ t) : x j ≠ z :=
  (hws.notMem_and_ne j hj).2

/-- Two terms of a wheel system with different indices are different. -/
theorem IsWheelSystem.term_ne (hws : IsWheelSystem G z A₀ x t) {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t)
    (hij : i ≠ j) : x i ≠ x j :=
  mt (hws.inj i hi j hj) hij

/-- The conditions that hubs, `Y`-diamonds and `Y`-squares share. The sequence `x₀, …, x_t` is a
wheel system, `Y` is nonempty and anticonnected, the terms `x₀, …, x_{t-1}` are `Y`-complete, and
`x_t` is not. -/
structure IsPartialHub (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (Y : Set V) :
    Prop where
  /-- The sequence is a wheel system. -/
  isWheelSystem : IsWheelSystem G z A₀ x t
  /-- The set `Y` is nonempty. -/
  nonempty : Y.Nonempty
  /-- The set `Y` is anticonnected. -/
  anticonnected : AnticonnectedSet G Y
  /-- The terms `x₀, …, x_{t-1}` are `Y`-complete. -/
  vertexComplete_lt : ∀ i < t, VertexComplete G (x i) Y
  /-- The last term is not `Y`-complete. -/
  not_vertexComplete_last : ¬ VertexComplete G (x t) Y

/-- If `Y` satisfies the conditions of `IsPartialHub`, then it contains no term. For `j < t` this
holds because `xⱼ` is `Y`-complete. If `x_t` were in `Y`, it would be `X_{t-1}`-complete. -/
theorem IsPartialHub.term_notMem (h : IsPartialHub G z A₀ x t Y) {j : ℕ} (hj : j ≤ t) :
    x j ∉ Y := by
  intro hmem
  obtain hlt | rfl := hj.lt_or_eq
  · exact G.irrefl (h.vertexComplete_lt j hlt _ hmem)
  have h1 := h.isWheelSystem.one_le
  refine h.isWheelSystem.not_vertexComplete j h1 le_rfl ?_
  rintro _ ⟨k, hk, rfl⟩
  exact (h.vertexComplete_lt k (by omega) _ hmem).symm

/-- The set `Y` is a hub for the wheel system `x₀, …, x_t`: `Y` is nonempty, anticonnected, and
disjoint from `A₀ ∪ {z}`, the vertices `z, x₀, …, x_{t-1}` are `Y`-complete, and `x_t` is not. -/
structure IsHubForWheelSystem (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (Y : Set V) : Prop extends IsPartialHub G z A₀ x t Y where
  /-- The set `Y` is disjoint from `A₀ ∪ {z}`. -/
  notMem_and_ne : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z
  /-- The vertex `z` is `Y`-complete. -/
  vertexComplete_center : VertexComplete G z Y

/-- A hub for a wheel system does not contain `z`. -/
theorem IsHubForWheelSystem.center_notMem (h : IsHubForWheelSystem G z A₀ x t Y) : z ∉ Y :=
  fun hz => (h.notMem_and_ne z hz).2 rfl

/-- The conditions that `Y`-diamonds and `Y`-squares share. The sequence `x₀, …, x_t` is a wheel
system with `t ≥ 3`. The set `Y` is nonempty, anticonnected, and contains neither `z` nor any term.
The terms `x₀, …, x_{t-1}` are `Y`-complete, and `x_t` is not. -/
structure IsYWheelSystem (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (Y : Set V) : Prop extends IsPartialHub G z A₀ x t Y where
  /-- The set `Y` contains neither `z` nor any term. -/
  notMem : z ∉ Y ∧ ∀ i ≤ t, x i ∉ Y
  /-- The sequence has at least four terms. -/
  three_le : 3 ≤ t

/-- If `Y` satisfies the conditions of `IsPartialHub` for `x₀, …, x_t` with `t ≥ 3` and `z` is not
in `Y`, then it satisfies the conditions of `IsYWheelSystem`, because it contains no term. -/
theorem IsPartialHub.isYWheelSystem (h : IsPartialHub G z A₀ x t Y) (hz : z ∉ Y) (ht : 3 ≤ t) :
    IsYWheelSystem G z A₀ x t Y :=
  ⟨h, ⟨hz, fun _ => h.term_notMem⟩, ht⟩

/-- The wheel system is a `Y`-diamond: besides the conditions of `IsYWheelSystem`, the term `x_t` is
`X_{t-2}`-complete and has a neighbour in `A_{t-2}`. -/
structure IsYDiamond (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (Y : Set V) : Prop extends IsYWheelSystem G z A₀ x t Y where
  /-- The last term is `X_{t-2}`-complete. -/
  vertexComplete_last : VertexComplete G (x t) (wheelSystemX x (t - 2))
  /-- The last term has a neighbour in `A_{t-2}`. -/
  exists_adj : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x t) a

/-- The wheel system is a `Y`-square: besides the conditions of `IsYWheelSystem`, the term `x_t` is
adjacent to `x_{t-1}`, has no neighbour in `A_{t-2}`, and has a neighbour in `A_{t-1}` that itself
has a neighbour in `A_{t-2}`. -/
structure IsYSquare (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (Y : Set V) : Prop extends IsYWheelSystem G z A₀ x t Y where
  /-- The last term is adjacent to the term before it. -/
  adj_last : G.Adj (x t) (x (t - 1))
  /-- The last term has no neighbour in `A_{t-2}`. -/
  not_adj : ∀ a ∈ wheelSystemA G z A₀ x (t - 2), ¬ G.Adj (x t) a
  /-- The last term has a neighbour in `A_{t-1}` that has a neighbour in `A_{t-2}`. -/
  exists_adj : ∃ a ∈ wheelSystemA G z A₀ x (t - 1),
    G.Adj a (x t) ∧ ∃ b ∈ wheelSystemA G z A₀ x (t - 2), G.Adj a b

/-- The `Y`-diamond is polished: `t ≥ 4`, the term `x_{t-1}` is not `X_{t-3}`-complete, `x_t` has no
neighbour in `A_{t-3}`, `x_{t-1}` has a neighbour in `A_{t-3}`, and some vertex of `A_{t-2}` is
adjacent to both `x_t` and `x_{t-1}` and has a neighbour in `A_{t-3}`. -/
structure IsPolishedYDiamond (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (Y : Set V) : Prop extends isYDiamond : IsYDiamond G z A₀ x t Y where
  /-- The sequence has at least five terms. -/
  four_le : 4 ≤ t
  /-- The term `x_{t-1}` is not `X_{t-3}`-complete. -/
  not_vertexComplete : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3))
  /-- The last term has no neighbour in `A_{t-3}`. -/
  not_adj : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a
  /-- The term `x_{t-1}` has a neighbour in `A_{t-3}`. -/
  exists_adj_sub_one : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a
  /-- Some vertex of `A_{t-2}` is adjacent to `x_t` and `x_{t-1}` and has a neighbour in
  `A_{t-3}`. -/
  exists_common_adj : ∃ a ∈ wheelSystemA G z A₀ x (t - 2),
    G.Adj a (x t) ∧ G.Adj a (x (t - 1)) ∧
      ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj a b

/-- There is a `Y`-diamond or a `Y`-square of height `t - 1`, or a polished `Y`-diamond of height
`t`. These are the systems with hub `Y` that count as smaller than a diamond or square of height
`t`. -/
@[expose] def HasSmallerSystem (G : SimpleGraph V) (z : V) (A₀ : Set V) (t : ℕ) (Y : Set V) :
    Prop :=
  (∃ x : ℕ → V, IsYDiamond G z A₀ x (t - 1) Y) ∨ (∃ x : ℕ → V, IsYSquare G z A₀ x (t - 1) Y) ∨
    ∃ x : ℕ → V, IsPolishedYDiamond G z A₀ x t Y

/-- The vertex `y` is a kite for the wheel `(C, Y)`: it lies outside `Y` and `C`, is not
`Y`-complete, has at least four neighbours in `C`, and is adjacent to three consecutive `Y`-complete
vertices of `C`. -/
structure IsKite (G : SimpleGraph V) (C : List V) (Y : Set V) (y : V) : Prop where
  /-- The pair `(C, Y)` is a wheel. -/
  isWheel : IsWheel G C Y
  /-- The vertex `y` is not in the hub. -/
  notMem_hub : y ∉ Y
  /-- The vertex `y` is not on the rim. -/
  notMem_rim : y ∉ C
  /-- The vertex `y` is not `Y`-complete. -/
  not_vertexComplete : ¬ VertexComplete G y Y
  /-- The vertex `y` has at least four neighbours on the rim. -/
  four_le_ncard : 4 ≤ {c : V | c ∈ C ∧ G.Adj y c}.ncard
  /-- The vertex `y` is adjacent to three consecutive `Y`-complete rim vertices. -/
  exists_consecutive : ∃ a b c : V, IsRimNeighbours G C b a c ∧
    ∀ v ∈ ({a, b, c} : Set V), G.Adj y v ∧ VertexComplete G v Y

/-- The path `T` is a tail for the rim vertex `z` of the wheel `(C, Y)`, whose rim neighbours are
`x₀` and `x₁`. The path `T` runs from `z` to a rim vertex other than `z, x₀, x₁`, and avoids `x₀`
and `x₁`. The vertices `z, x₀, x₁` are `Y`-complete, and some `Y`-complete rim edge avoids all
three. The second vertex of `T` is adjacent to `x₀` and `x₁`, and no internal vertex of `T` lies in
`Y` or is `Y`-complete. -/
structure IsTail (G : SimpleGraph V) (C : List V) (Y : Set V) (z : V) (x₀ x₁ : V)
    (T : List V) : Prop where
  /-- The pair `(C, Y)` is a wheel. -/
  isWheel : IsWheel G C Y
  /-- The vertices `x₀` and `x₁` are the rim neighbours of `z`. -/
  isRimNeighbours : IsRimNeighbours G C z x₀ x₁
  /-- The path avoids `x₀` and `x₁`. -/
  ne_of_mem : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁
  /-- The path runs from `z` to a rim vertex other than `z`, `x₀` and `x₁`. -/
  exists_end : ∃ w ∈ {v | v ∈ C} \ {z, x₀, x₁}, IsPathFrom G T z w
  /-- The vertices `z`, `x₀` and `x₁` are `Y`-complete. -/
  vertexComplete : ∀ v ∈ ({z, x₀, x₁} : Set V), VertexComplete G v Y
  /-- Some `Y`-complete rim edge avoids `z`, `x₀` and `x₁`. -/
  exists_edge : ∃ u ∈ {v | v ∈ C} \ {z, x₀, x₁}, ∃ v ∈ {v | v ∈ C} \ {z, x₀, x₁},
    EdgeComplete G Y u v
  /-- The second vertex of the path is adjacent to `x₀` and `x₁`. -/
  exists_second : ∃ (y : V) (R : List V), T = z :: y :: R ∧ G.Adj y x₀ ∧ G.Adj y x₁
  /-- No internal vertex of the path lies in `Y` or is `Y`-complete. -/
  interior_notMem : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y

/-! ### Examples -/

section Examples

/-- The hole `0, 1, 2, 3, 4` on five vertices. -/
private def wheelSystemWitness : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b => b.val = (a.val + 1) % 5

private instance : DecidableRel wheelSystemWitness.Adj := fun a b => by
  unfold wheelSystemWitness; infer_instance

/-- In the hole `0, 1, 2, 3, 4`, the terms `x₀ = 1` and `x₁ = 4` form a wheel system with `t = 1`
for `z = 0` and `A₀ = {2, 3}`. Each term has one neighbour in `A₀`, and these neighbours differ. -/
example : IsWheelSystem wheelSystemWitness 0 {2, 3} (fun n => if n = 0 then 1 else 4) 1 where
  one_le := le_rfl
  inj j hj k hk := by interval_cases j <;> interval_cases k <;> simp
  notMem_and_ne j hj := by interval_cases j <;> simp
  start := ⟨⟨2, by simp, by decide⟩, ⟨3, by simp, by decide⟩, fun a ha h => by
    rcases ha with rfl | rfl
    · exact absurd (h 4 (by simp)) (by decide)
    · exact absurd (h 1 (by simp)) (by decide)⟩
  exists_connectedSet i hi hi' := absurd (hi.trans hi') (by decide)
  not_vertexComplete i hi hi' h := by
    obtain rfl : i = 1 := le_antisymm hi' hi
    exact absurd (h 1 ⟨0, le_rfl, rfl⟩) (by decide)
  adj j hj := by interval_cases j <;> decide

/-- In the hole `0, 1, 2, 3, 4`, the pair of `z = 0` and `A₀ = {2, 3}` is a frame. -/
example : IsFrame wheelSystemWitness 0 {2, 3} where
  nonempty := ⟨2, by decide⟩
  connectedSet := connectedSet_of_forall_reachableIn (by
    rintro a (rfl | rfl) b (rfl | rfl)
    exacts [.refl (by decide), .of_adj (by decide) (by decide) (by decide),
      .of_adj (by decide) (by decide) (by decide), .refl (by decide)])
  notMem := by decide
  not_adj := by decide

/-- The graph of the examples of diamonds and squares below. The vertex `z = 0` is adjacent to the
terms `1, 2, 3, 4, 5`, to the hub `9`, and to the last term `10` of the square. The set `A₀` is the
edge `67`. The vertex `6` is adjacent to `1, 3, 4`, and `7` is adjacent to `2`. The vertex `8` is
adjacent to `6` and to all terms except `3`. The hub `9` is adjacent to `1, 2, 3, 4`. The vertex `5`
is adjacent to `1, 2, 3`, and `10` is adjacent to `3`. -/
private def diamondWitness : SimpleGraph (Fin 11) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 9), (0, 10), (6, 7), (6, 1), (6, 3), (6, 4),
      (7, 2), (8, 6), (8, 1), (8, 2), (8, 4), (8, 5), (8, 10), (9, 1), (9, 2), (9, 3), (9, 4),
      (5, 1), (5, 2), (5, 3), (10, 3)]

private instance : DecidableRel diamondWitness.Adj := fun a b => by
  unfold diamondWitness; infer_instance

/-- The terms `1, 2, 3, 4, 5` of the diamond. -/
private def diamondTerms (n : ℕ) : Fin 11 := [1, 2, 3, 4, 5].getD n 0

/-- The terms `1, 2, 3, 10` of the square. -/
private def squareTerms (n : ℕ) : Fin 11 := [1, 2, 3, 10].getD n 0

private theorem vertexComplete_terms {x : ℕ → Fin 11} {v : Fin 11} {i : ℕ} :
    VertexComplete diamondWitness v (wheelSystemX x i) ↔ ∀ j ≤ i, diamondWitness.Adj v (x j) :=
  ⟨fun h j hj => h _ ⟨j, hj, rfl⟩, fun h _ ⟨j, hj, e⟩ => e ▸ h j hj⟩

private theorem connectedSet_diamondWitness {S : Set (Fin 11)} (h6 : 6 ∈ S)
    (hS : ∀ a ∈ S, a = 6 ∨ diamondWitness.Adj a 6) : ConnectedSet diamondWitness S :=
  connectedSet_of_reachableIn (b := 6) fun a ha =>
    (hS a ha).elim (fun h => h ▸ .refl ha) (.of_adj ha h6)

private theorem isWheelSystem_diamondWitness {x : ℕ → Fin 11} {t : ℕ}
    (h : x = diamondTerms ∧ t = 4 ∨ x = squareTerms ∧ t = 3) :
    IsWheelSystem diamondWitness 0 {6, 7} x t where
  one_le := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  inj := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  notMem_and_ne := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  start := by
    have hX : ({x 0, x 1} : Set (Fin 11)) = wheelSystemX x 1 := by
      ext v
      simp [wheelSystemX, Nat.le_one_iff_eq_zero_or_eq_one, or_and_right, exists_or]
    simp only [hX, vertexComplete_terms]
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  exists_connectedSet i h2 ht := by
    simp only [vertexComplete_terms]
    rcases h2.eq_or_lt with rfl | h3
    · refine ⟨{6, 7}, subset_rfl, connectedSet_diamondWitness (by decide) (by decide), ?_⟩
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    · refine ⟨{6, 7, 8}, Set.pair_subset (by decide) (by decide),
        connectedSet_diamondWitness (by decide) (by decide), ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases i <;> decide
  not_vertexComplete i h1 ht := by
    rw [vertexComplete_terms]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases i <;> decide
  adj := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem vertexComplete_hub {v : Fin 11} :
    VertexComplete diamondWitness v {9} ↔ v ∈ ({0, 1, 2, 3, 4} : Set (Fin 11)) := by
  simp only [VertexComplete, Set.mem_singleton_iff, forall_eq]
  revert v
  decide

private theorem isPartialHub_diamondWitness {x : ℕ → Fin 11} {t : ℕ}
    (h : x = diamondTerms ∧ t = 4 ∨ x = squareTerms ∧ t = 3) :
    IsPartialHub diamondWitness 0 {6, 7} x t {9} where
  isWheelSystem := isWheelSystem_diamondWitness h
  nonempty := Set.singleton_nonempty 9
  anticonnected := anticonnectedSet_singleton 9
  vertexComplete_lt := by
    simp only [vertexComplete_hub]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  not_vertexComplete_last := by
    rw [vertexComplete_hub]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The set `{9}` is a hub for the terms `1, 2, 3, 4, 5`, since `z = 0` is adjacent to `9`. -/
private theorem isHubForWheelSystem_diamondTerms :
    IsHubForWheelSystem diamondWitness 0 {6, 7} diamondTerms 4 {9} where
  toIsPartialHub := isPartialHub_diamondWitness (Or.inl ⟨rfl, rfl⟩)
  notMem_and_ne := by decide
  vertexComplete_center := by rw [vertexComplete_hub]; decide

/-- The conditions that diamonds and squares share hold for the terms `1, 2, 3, 4, 5`. -/
private theorem isYWheelSystem_diamondTerms :
    IsYWheelSystem diamondWitness 0 {6, 7} diamondTerms 4 {9} :=
  isHubForWheelSystem_diamondTerms.isYWheelSystem (by decide) (by decide)

/-- The vertices `6, 7` are in all sets `Aᵢ` with `i ≥ 1`, for both sequences of terms. -/
private theorem mem_wheelSystemA {x : ℕ → Fin 11} (hx : x = diamondTerms ∨ x = squareTerms)
    {v : Fin 11} (hv : v ∈ ({6, 7} : Set (Fin 11))) :
    v ∈ wheelSystemA diamondWitness 0 {6, 7} x 1 := by
  refine ⟨{6, 7}, ⟨subset_rfl, connectedSet_diamondWitness (by decide) (by decide), by decide, ?_⟩,
    hv⟩
  simp only [vertexComplete_terms]
  rcases hx with rfl | rfl <;> decide

/-- The vertex `8` is in `A₂` for both sequences of terms, because it is not adjacent to `3`. -/
private theorem eight_mem_wheelSystemA {x : ℕ → Fin 11}
    (hx : x = diamondTerms ∨ x = squareTerms) :
    8 ∈ wheelSystemA diamondWitness 0 {6, 7} x 2 := by
  refine ⟨{6, 7, 8}, ⟨Set.pair_subset (by decide) (by decide),
    connectedSet_diamondWitness (by decide) (by decide), by decide, ?_⟩, by decide⟩
  simp only [vertexComplete_terms]
  rcases hx with rfl | rfl <;> decide

/-- Neither `5` nor `10` has a neighbour in `A₁`. Their neighbours are neighbours of `z`, or they
are complete to the first two terms. -/
private theorem not_adj_wheelSystemA {x : ℕ → Fin 11} (hx : x = diamondTerms ∨ x = squareTerms)
    {u : Fin 11} (hu : u = 5 ∨ u = 10) :
    ∀ a ∈ wheelSystemA diamondWitness 0 {6, 7} x 1, ¬ diamondWitness.Adj u a := by
  rintro a ⟨B, ⟨-, -, hz, hX⟩, ha⟩
  have hza := hz a ha
  have hXa := hX a ha
  rw [vertexComplete_terms] at hXa
  clear hz hX ha
  revert a
  rcases hx with rfl | rfl <;> rcases hu with rfl | rfl <;> decide

private theorem isYDiamond_diamondTerms :
    IsYDiamond diamondWitness 0 {6, 7} diamondTerms 4 {9} where
  toIsYWheelSystem := isYWheelSystem_diamondTerms
  vertexComplete_last := by rw [vertexComplete_terms]; decide
  exists_adj := ⟨8, eight_mem_wheelSystemA (Or.inl rfl), by decide⟩

/-- The wheel system `1, 2, 3, 4, 5` is a diamond: the last term `5` is adjacent to `1, 2, 3` and to
the vertex `8` of `A₂`. -/
example : IsYDiamond diamondWitness 0 {6, 7} diamondTerms 4 {9} := isYDiamond_diamondTerms

/-- The wheel system `1, 2, 3, 10` is a square: the last term `10` is adjacent to `3`. It has no
neighbour in `A₁`, but it is adjacent to the vertex `8` of `A₂`, which is adjacent to `6`. -/
example : IsYSquare diamondWitness 0 {6, 7} squareTerms 3 {9} where
  toIsYWheelSystem :=
    (isPartialHub_diamondWitness (Or.inr ⟨rfl, rfl⟩)).isYWheelSystem (by decide) le_rfl
  adj_last := by decide
  not_adj := not_adj_wheelSystemA (Or.inr rfl) (Or.inr rfl)
  exists_adj := ⟨8, eight_mem_wheelSystemA (Or.inr rfl), by decide, 6,
    mem_wheelSystemA (Or.inr rfl) (by decide), by decide⟩

private theorem isPolishedYDiamond_diamondTerms :
    IsPolishedYDiamond diamondWitness 0 {6, 7} diamondTerms 4 {9} where
  isYDiamond := isYDiamond_diamondTerms
  four_le := le_rfl
  not_vertexComplete := by rw [vertexComplete_terms]; decide
  not_adj := not_adj_wheelSystemA (Or.inl rfl) (Or.inl rfl)
  exists_adj_sub_one := ⟨6, mem_wheelSystemA (Or.inl rfl) (by decide), by decide⟩
  exists_common_adj := ⟨8, eight_mem_wheelSystemA (Or.inl rfl), by decide, by decide, 6,
    mem_wheelSystemA (Or.inl rfl) (by decide), by decide⟩

/-- The diamond `1, 2, 3, 4, 5` is polished: the vertex `8` of `A₂` is adjacent to the last two
terms and to the vertex `6` of `A₁`. -/
example : IsPolishedYDiamond diamondWitness 0 {6, 7} diamondTerms 4 {9} :=
  isPolishedYDiamond_diamondTerms

/-- A polished diamond of height `4` counts as a smaller system than a diamond of height `4`. -/
example : HasSmallerSystem diamondWitness 0 {6, 7} 4 {9} :=
  Or.inr (Or.inr ⟨diamondTerms, isPolishedYDiamond_diamondTerms⟩)

/-- The graph used in the kite and tail witnesses below: the hole `0, 1, 2, 3, 4, 5`, the hub `6`
adjacent to `0, 1, 2, 3, 4`, and the vertex `7` adjacent to `0, 1, 2, 4`. -/
private def kiteWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun a b =>
    (a.val < 6 ∧ b.val < 6 ∧ b.val = (a.val + 1) % 6) ∨ (a = 6 ∧ b.val < 5) ∨
      (a = 7 ∧ (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 4))

private instance : DecidableRel kiteWitness.Adj := fun a b => by
  unfold kiteWitness; infer_instance

private theorem vertexComplete_kiteWitness {a : Fin 8} (ha : a.val < 5) :
    VertexComplete kiteWitness a {6} := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  revert a
  decide

/-- The hole `0, 1, 2, 3, 4, 5` with the hub `{6}` is a wheel. -/
private theorem isWheel_kiteWitness : IsWheel kiteWitness [0, 1, 2, 3, 4, 5] {6} where
  isHoleList := by
    refine ⟨by decide, by decide, fun i j hi hj => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  six_le_length := by decide
  nonempty := Set.singleton_nonempty 6
  anticonnected := anticonnectedSet_singleton 6
  notMem v hv h := by
    rw [Set.mem_singleton_iff] at h
    subst h
    revert hv
    decide
  exists_edges := ⟨0, 1, 3, 4, by decide, by decide, by decide, by decide,
    ⟨by decide, vertexComplete_kiteWitness (by decide), vertexComplete_kiteWitness (by decide)⟩,
    ⟨by decide, vertexComplete_kiteWitness (by decide), vertexComplete_kiteWitness (by decide)⟩,
    by decide, by decide, by decide, by decide⟩

/-- The vertex `7` is a kite: it misses the hub `6`, and it sees `0, 1, 2, 4` on the rim, of which
`0, 1, 2` are consecutive and complete to the hub. -/
example : IsKite kiteWitness [0, 1, 2, 3, 4, 5] {6} 7 where
  isWheel := isWheel_kiteWitness
  notMem_hub := by decide
  notMem_rim := by decide
  not_vertexComplete h := absurd (h 6 rfl) (by decide)
  four_le_ncard := by
    rw [Set.ncard_eq_toFinset_card']
    decide
  exists_consecutive := ⟨0, 1, 2,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, by
      rintro v (rfl | rfl | rfl)
      all_goals exact ⟨by decide, vertexComplete_kiteWitness (by decide)⟩⟩

/-- The path `1, 7, 4` is a tail for the rim vertex `1`, whose rim neighbours are `0` and `2`. -/
example : IsTail kiteWitness [0, 1, 2, 3, 4, 5] {6} 1 0 2 [1, 7, 4] where
  isWheel := isWheel_kiteWitness
  isRimNeighbours :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  ne_of_mem := by decide
  exists_end := ⟨4, by simp, ⟨by simp, by decide, fun i j hi hj => by
      simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;> decide +revert⟩, rfl, rfl⟩
  vertexComplete := by
    rintro v (rfl | rfl | rfl) <;> exact vertexComplete_kiteWitness (by decide)
  exists_edge := ⟨3, by simp, 4, by simp, by decide, vertexComplete_kiteWitness (by decide),
    vertexComplete_kiteWitness (by decide)⟩
  exists_second := ⟨7, [4], rfl, by decide, by decide⟩
  interior_notMem v hv := by
    obtain rfl : v = 7 := by simpa [interior] using hv
    exact ⟨by decide, fun h => absurd (h 6 rfl) (by decide)⟩

end Examples

end PaperLib.PerfectGraph
