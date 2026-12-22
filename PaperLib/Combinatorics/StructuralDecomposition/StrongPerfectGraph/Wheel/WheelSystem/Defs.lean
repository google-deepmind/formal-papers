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
public import Mathlib.Order.CompletePartialOrder
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Frames, wheel systems, kites and tails

A frame `(z, A₀)` is a vertex `z` and a nonempty connected set `A₀` that contains no neighbour of
`z`. A wheel system for the frame is a sequence `x₀, …, x_t` of distinct neighbours of `z` outside
`A₀` in which no term after the first is complete to the earlier terms. Write `Xᵢ` for the set `{x₀,
…, xᵢ}`, and `Aᵢ` for the union of the connected sets that contain `A₀` and contain neither a
neighbour of `z` nor an `Xᵢ`-complete vertex. This file defines frames, wheel systems, hubs,
`Y`-diamonds, `Y`-squares and polished `Y`-diamonds. It also defines optimal wheels, kites and
tails.

## Main definitions

* `IsFrame`: frames
* `wheelSystemX`: the set of the first terms of a sequence
* `wheelSystemA`: the sets `Aᵢ` of a wheel system
* `IsWheelSystem`: wheel systems
* `IsHubForWheelSystem`: hubs for a wheel system
* `IsYDiamond`: `Y`-diamonds
* `IsYSquare`: `Y`-squares
* `IsPolishedYDiamond`: polished `Y`-diamonds
* `OptimalWheel`: wheels whose hub cannot be enlarged
* `IsKite`: kites for a wheel
* `IsTail`: tails for a rim vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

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

/-- The set `Y` is a hub for the wheel system: `Y` is nonempty, anticonnected, and disjoint from `A₀
∪ {z}`, the vertices `z, x₀, …, x_{t-1}` are `Y`-complete, and `x_t` is not. -/
structure IsHubForWheelSystem (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (Y : Set V) : Prop where
  /-- The sequence is a wheel system. -/
  isWheelSystem : IsWheelSystem G z A₀ x t
  /-- The set `Y` is nonempty. -/
  nonempty : Y.Nonempty
  /-- The set `Y` is anticonnected. -/
  anticonnected : AnticonnectedSet G Y
  /-- The set `Y` is disjoint from `A₀ ∪ {z}`. -/
  notMem_and_ne : ∀ y ∈ Y, y ∉ A₀ ∧ y ≠ z
  /-- The vertex `z` is `Y`-complete. -/
  vertexComplete_center : VertexComplete G z Y
  /-- The terms `x₀, …, x_{t-1}` are `Y`-complete. -/
  vertexComplete_lt : ∀ i < t, VertexComplete G (x i) Y
  /-- The last term is not `Y`-complete. -/
  not_vertexComplete_last : ¬ VertexComplete G (x t) Y

/-- The wheel system is a `Y`-diamond. The set `Y` is nonempty, anticonnected, and disjoint from `z`
and the terms, the terms `x₀, …, x_{t-1}` are `Y`-complete, and `x_t` is not. Moreover `t ≥ 3`, the
term `x_t` is `X_{t-2}`-complete, and `x_t` has a neighbour in `A_{t-2}`. -/
structure IsYDiamond (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (Y : Set V) : Prop where
  /-- The sequence is a wheel system. -/
  isWheelSystem : IsWheelSystem G z A₀ x t
  /-- The set `Y` is nonempty. -/
  nonempty : Y.Nonempty
  /-- The set `Y` is anticonnected. -/
  anticonnected : AnticonnectedSet G Y
  /-- The set `Y` contains neither `z` nor any term. -/
  notMem : z ∉ Y ∧ ∀ i ≤ t, x i ∉ Y
  /-- The terms `x₀, …, x_{t-1}` are `Y`-complete. -/
  vertexComplete_lt : ∀ i < t, VertexComplete G (x i) Y
  /-- The last term is not `Y`-complete. -/
  not_vertexComplete_last : ¬ VertexComplete G (x t) Y
  /-- The sequence has at least four terms. -/
  three_le : 3 ≤ t
  /-- The last term is `X_{t-2}`-complete. -/
  vertexComplete_last : VertexComplete G (x t) (wheelSystemX x (t - 2))
  /-- The last term has a neighbour in `A_{t-2}`. -/
  exists_adj : ∃ a ∈ wheelSystemA G z A₀ x (t - 2), G.Adj (x t) a

/-- The wheel system is a `Y`-square. The conditions on `Y` are those of a `Y`-diamond, and `t ≥ 3`.
Moreover `x_t` is adjacent to `x_{t-1}`, has no neighbour in `A_{t-2}`, and has a neighbour in
`A_{t-1}` that itself has a neighbour in `A_{t-2}`. -/
structure IsYSquare (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (Y : Set V) : Prop where
  /-- The sequence is a wheel system. -/
  isWheelSystem : IsWheelSystem G z A₀ x t
  /-- The set `Y` is nonempty. -/
  nonempty : Y.Nonempty
  /-- The set `Y` is anticonnected. -/
  anticonnected : AnticonnectedSet G Y
  /-- The set `Y` contains neither `z` nor any term. -/
  notMem : z ∉ Y ∧ ∀ i ≤ t, x i ∉ Y
  /-- The terms `x₀, …, x_{t-1}` are `Y`-complete. -/
  vertexComplete_lt : ∀ i < t, VertexComplete G (x i) Y
  /-- The last term is not `Y`-complete. -/
  not_vertexComplete_last : ¬ VertexComplete G (x t) Y
  /-- The sequence has at least four terms. -/
  three_le : 3 ≤ t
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
    (Y : Set V) : Prop where
  /-- The wheel system is a `Y`-diamond. -/
  isYDiamond : IsYDiamond G z A₀ x t Y
  /-- The sequence has at least five terms. -/
  four_le : 4 ≤ t
  /-- The term `x_{t-1}` is not `X_{t-3}`-complete. -/
  not_vertexComplete : ¬ VertexComplete G (x (t - 1)) (wheelSystemX x (t - 3))
  /-- The last term has no neighbour in `A_{t-3}`. -/
  not_adj : ∀ a ∈ wheelSystemA G z A₀ x (t - 3), ¬ G.Adj (x t) a
  /-- The term `x_{t-1}` has a neighbour in `A_{t-3}`. -/
  exists_adj : ∃ a ∈ wheelSystemA G z A₀ x (t - 3), G.Adj (x (t - 1)) a
  /-- Some vertex of `A_{t-2}` is adjacent to `x_t` and `x_{t-1}` and has a neighbour in
  `A_{t-3}`. -/
  exists_common_adj : ∃ a ∈ wheelSystemA G z A₀ x (t - 2),
    G.Adj a (x t) ∧ G.Adj a (x (t - 1)) ∧
      ∃ b ∈ wheelSystemA G z A₀ x (t - 3), G.Adj a b

/-- The wheel `(C, Y)` is optimal: no wheel `(C', Y')` has `Y` strictly inside `Y'`. -/
@[expose] def OptimalWheel (G : SimpleGraph V) (C : List V) (Y : Set V) : Prop :=
  IsWheel G C Y ∧ ¬ ∃ (C' : List V) (Y' : Set V), IsWheel G C' Y' ∧ Y ⊂ Y'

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
  exists_consecutive : ∃ a b c : V, (∃ k : ℕ, [a, b, c] <+: C.rotate k) ∧
    G.Adj y a ∧ G.Adj y b ∧ G.Adj y c ∧
    VertexComplete G a Y ∧ VertexComplete G b Y ∧ VertexComplete G c Y

/-- The path `T` is a tail for the rim vertex `z` of the wheel `(C, Y)`, whose rim neighbours are
`x₀` and `x₁`. The path `T` runs from `z` to a rim vertex other than `z, x₀, x₁`, and avoids `x₀`
and `x₁`. The vertices `x₀, z, x₁` are `Y`-complete, and some `Y`-complete rim edge avoids all
three. The second vertex of `T` is adjacent to `x₀` and `x₁`, and no internal vertex of `T` lies in
`Y` or is `Y`-complete. -/
structure IsTail (G : SimpleGraph V) (C : List V) (Y : Set V) (z : V) (x₀ x₁ : V)
    (T : List V) : Prop where
  /-- The pair `(C, Y)` is a wheel. -/
  isWheel : IsWheel G C Y
  /-- The vertex `z` is on the rim. -/
  mem : z ∈ C
  /-- The rim neighbours of `z` are exactly the distinct vertices `x₀` and `x₁`. -/
  rim_neighbours : x₀ ≠ x₁ ∧ x₀ ∈ C ∧ x₁ ∈ C ∧ G.Adj z x₀ ∧ G.Adj z x₁ ∧
    ∀ c ∈ C, G.Adj z c → c = x₀ ∨ c = x₁
  /-- The path avoids `x₀` and `x₁`. -/
  ne_of_mem : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁
  /-- The path runs from `z` to a rim vertex other than `z`, `x₀` and `x₁`. -/
  exists_end : ∃ w : V, IsPathFrom G T z w ∧ w ∈ C ∧ w ≠ z ∧ w ≠ x₀ ∧ w ≠ x₁
  /-- The vertices `x₀, z, x₁` are `Y`-complete, and some `Y`-complete rim edge avoids them. -/
  complete : (VertexComplete G x₀ Y ∧ VertexComplete G z Y ∧
      VertexComplete G x₁ Y) ∧
    ∃ u v : V, u ∈ C ∧ v ∈ C ∧
      (u ≠ x₀ ∧ u ≠ z ∧ u ≠ x₁) ∧ (v ≠ x₀ ∧ v ≠ z ∧ v ≠ x₁) ∧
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
  anticonnected := fun p q =>
      Subtype.ext (p.property.trans q.property.symm) ▸ SimpleGraph.Reachable.refl p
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
  exists_consecutive := ⟨0, 1, 2, ⟨0, by decide⟩, by decide, by decide, by decide,
    vertexComplete_kiteWitness (by decide), vertexComplete_kiteWitness (by decide),
    vertexComplete_kiteWitness (by decide)⟩

/-- The path `1, 7, 4` is a tail for the rim vertex `1`, whose rim neighbours are `0` and `2`. -/
example : IsTail kiteWitness [0, 1, 2, 3, 4, 5] {6} 1 0 2 [1, 7, 4] where
  isWheel := isWheel_kiteWitness
  mem := by decide
  rim_neighbours := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  ne_of_mem := by decide
  exists_end := ⟨4, ⟨⟨by simp, by decide, fun i j hi hj => by
      simp only [List.length_cons, List.length_nil] at hi hj
      interval_cases i <;> interval_cases j <;> decide +revert⟩, rfl, rfl⟩,
    by decide, by decide, by decide, by decide⟩
  complete := ⟨⟨vertexComplete_kiteWitness (by decide), vertexComplete_kiteWitness (by decide),
      vertexComplete_kiteWitness (by decide)⟩, 3, 4, by decide, by decide, by decide, by decide,
    ⟨by decide, vertexComplete_kiteWitness (by decide), vertexComplete_kiteWitness (by decide)⟩⟩
  exists_second := ⟨7, [4], rfl, by decide, by decide⟩
  interior_notMem v hv := by
    obtain rfl : v = 7 := by simpa [interior] using hv
    exact ⟨by decide, fun h => absurd (h 6 rfl) (by decide)⟩

end Examples

end PaperLib.PerfectGraph
