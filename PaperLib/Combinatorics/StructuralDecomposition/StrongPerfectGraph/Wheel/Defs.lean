/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Wheels

A wheel is a pair `(C, Y)`, where the rim `C` is a hole of length at least six and the hub `Y` is a
nonempty anticonnected set disjoint from `C`, such that `C` has two disjoint `Y`-complete edges. A
segment is a maximal subpath of the rim whose vertices are all `Y`-complete, and a wheel is odd if
some segment has odd length. Two rim vertices have the same wheel-parity if some path of the rim
between them has an even number of `Y`-complete edges. This file defines wheels, segments, odd
wheels and wheel-parity.

## Main definitions

* `IsWheel`: wheels
* `IsSegment`: maximal runs of complete vertices on a path or hole
* `IsOddWheel`: wheels with a segment of odd length
* `SameWheelParity`: rim vertices of the same wheel-parity
* `OppositeWheelParity`: rim vertices of opposite wheel-parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The pair `(C, Y)` is a wheel: `C` is a hole of length at least six, `Y` is nonempty,
anticonnected and disjoint from `C`, and `C` has two `Y`-complete edges with no common end. -/
structure IsWheel (G : SimpleGraph V) (C : List V) (Y : Set V) : Prop where
  /-- The rim `C` is a hole. -/
  isHoleList : IsHoleList G C
  /-- The rim has length at least six. -/
  six_le_length : 6 ≤ C.length
  /-- The hub `Y` is nonempty. -/
  nonempty : Y.Nonempty
  /-- The hub `Y` is anticonnected. -/
  anticonnected : AnticonnectedSet G Y
  /-- No rim vertex is in the hub. -/
  notMem : ∀ v ∈ C, v ∉ Y
  /-- The rim has two `Y`-complete edges `ab` and `cd` with no common end. -/
  exists_edges : ∃ a b c d : V,
    a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
    EdgeComplete G Y a b ∧ EdgeComplete G Y c d ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

/-- The list `S` is a `Y`-segment of the path or hole `H`. It is a path of `G` whose vertices are
consecutive along `H`, in one direction or the other, and are all `Y`-complete. It is maximal: every
such path that contains the vertices of `S` has no other vertices. -/
@[expose] def IsSegment (G : SimpleGraph V) (H : List V) (Y : Set V) (S : List V) : Prop :=
  (IsPathList G S ∧
    (∃ k : ℕ, S <+: H.rotate k ∨ S.reverse <+: H.rotate k) ∧
    ∀ w ∈ S, w ∈ H ∧ VertexComplete G w Y) ∧
  (∀ T : List V,
    IsPathList G T →
    (∃ k : ℕ, T <+: H.rotate k ∨ T.reverse <+: H.rotate k) →
    (∀ w ∈ T, w ∈ H ∧ VertexComplete G w Y) →
    (∀ w ∈ S, w ∈ T) → ∀ w ∈ T, w ∈ S)

/-- The wheel `(C, Y)` is odd: some `Y`-segment of `C` has odd length. -/
@[expose] def IsOddWheel (G : SimpleGraph V) (C : List V) (Y : Set V) : Prop :=
  IsWheel G C Y ∧ ∃ S : List V, IsSegment G C Y S ∧ Odd (pathLength S)

/-- The distinct rim vertices `u` and `v` have the same wheel-parity: some path along `C` between
them has an even number of `Y`-complete edges. -/
structure SameWheelParity (G : SimpleGraph V) (C : List V) (Y : Set V) (u v : V) : Prop where
  /-- The two vertices are distinct. -/
  ne : u ≠ v
  /-- The vertex `u` is on the rim. -/
  left_mem : u ∈ C
  /-- The vertex `v` is on the rim. -/
  right_mem : v ∈ C
  /-- Some path along `C` between `u` and `v` has an even number of `Y`-complete edges. -/
  exists_path : ∃ P : List V,
    (IsPathFrom G P u v ∨ IsPathFrom G P v u) ∧
    (∃ k : ℕ, P <+: C.rotate k) ∧
    Even {i : ℕ | ∃ h : i + 1 < P.length, EdgeComplete G Y P[i] P[i + 1]}.ncard

/-- The distinct rim vertices `u` and `v` have opposite wheel-parity: they do not have the same
wheel-parity. -/
structure OppositeWheelParity (G : SimpleGraph V) (C : List V) (Y : Set V) (u v : V) : Prop where
  /-- The two vertices are distinct. -/
  ne : u ≠ v
  /-- The vertex `u` is on the rim. -/
  left_mem : u ∈ C
  /-- The vertex `v` is on the rim. -/
  right_mem : v ∈ C
  /-- The two vertices do not have the same wheel-parity. -/
  not_same : ¬ SameWheelParity G C Y u v

/-- The graph used in the wheel witness below: the hole `0, 1, 2, 3, 4, 5` together with the vertex
`6`, which is adjacent to `0`, `1`, `3` and `4`. -/
private def wheelWitnessGraph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun a b =>
    (a.val < 6 ∧ b.val < 6 ∧ b.val = (a.val + 1) % 6) ∨ (a = 6 ∧ (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4))

private instance : DecidableRel wheelWitnessGraph.Adj := fun a b => by
  unfold wheelWitnessGraph; infer_instance

private theorem vertexComplete_wheelWitnessGraph {a : Fin 7} (ha : a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4) :
    VertexComplete wheelWitnessGraph a {6} := by
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- A wheel: the rim is a hole of length six, the hub is one vertex, and the hub is complete to the
two rim edges `01` and `34`, which have no common end. -/
example : IsWheel wheelWitnessGraph [0, 1, 2, 3, 4, 5] {6} where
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
    ⟨by decide, vertexComplete_wheelWitnessGraph (by decide),
      vertexComplete_wheelWitnessGraph (by decide)⟩,
    ⟨by decide, vertexComplete_wheelWitnessGraph (by decide),
      vertexComplete_wheelWitnessGraph (by decide)⟩, by decide, by decide, by decide, by decide⟩

end PaperLib.PerfectGraph
