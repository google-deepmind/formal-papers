/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.ShortestCounterexample
import Mathlib.Tactic.TypeStar

/-!
# Choosing an optimal counterexample

A counterexample to the odd edge count theorem is chosen in three stages. First the path is as short
as possible, then `X ∪ Y` is as small as possible, and then `|X| + |Y|` is as small as possible.
This file makes that choice.

## Main definitions

* `EvenEdgeCounterexample`: a counterexample with the graph and `z` fixed
* `IsOptimalCounterexample`: the three minimality conditions

## Main results

* `exists_isOptimalCounterexample`: an optimal counterexample exists
* `first_unique_of_optimal`: `p₁` is the only `X`-complete vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A counterexample to the odd edge count theorem for a fixed graph and outside vertex `z`:
anticonnected sets `X` and `Y` with `X ∪ Y` anticonnected, `z` outside `X ∪ Y` and complete to it,
and an `EvenEdgePathConfig` for them. -/
@[ext] structure EvenEdgeCounterexample (G : SimpleGraph V) (z : V) where
  /-- The first anticonnected vertex set `X` of the counterexample. -/
  X : Set V
  /-- The second anticonnected vertex set `Y` of the counterexample. -/
  Y : Set V
  /-- The path and even `X`-complete edge-count data of the counterexample. -/
  core : EvenEdgePathConfig G X Y z
  /-- The set `X` is anticonnected. -/
  anticonnectedSet_X : AnticonnectedSet G X
  /-- The set `Y` is anticonnected. -/
  anticonnectedSet_Y : AnticonnectedSet G Y
  /-- The set `X ∪ Y` is anticonnected. -/
  anticonnectedSet_union : AnticonnectedSet G (X ∪ Y)
  /-- The vertex `z` lies outside `X ∪ Y`. -/
  z_notMem_union : z ∉ X ∪ Y
  /-- The vertex `z` is complete to `X ∪ Y`. -/
  vertexComplete_z : VertexComplete G z (X ∪ Y)

/-- The counterexample is optimal: no counterexample has a shorter path, none with the same path
length has a smaller `X ∪ Y`, and none with both equal has a smaller `|X| + |Y|`. -/
@[expose] def IsOptimalCounterexample {G : SimpleGraph V} {z : V} (c : EvenEdgeCounterexample G z)
    : Prop :=
  (∀ d : EvenEdgeCounterexample G z, d.core.p.length < c.core.p.length → False) ∧
  (∀ d : EvenEdgeCounterexample G z, d.core.p.length = c.core.p.length →
    (d.X ∪ d.Y).ncard < (c.X ∪ c.Y).ncard → False) ∧
  (∀ d : EvenEdgeCounterexample G z, d.core.p.length = c.core.p.length →
    (d.X ∪ d.Y).ncard = (c.X ∪ c.Y).ncard →
    d.X.ncard + d.Y.ncard < c.X.ncard + c.Y.ncard → False)

/-- Every counterexample gives an optimal one. -/
theorem exists_isOptimalCounterexample {G : SimpleGraph V} {z : V}
    (c₀ : EvenEdgeCounterexample G z) :
    ∃ c : EvenEdgeCounterexample G z, IsOptimalCounterexample c := by
  classical
  let HasPathLength : ℕ → Prop := fun n =>
    ∃ c : EvenEdgeCounterexample G z, c.core.p.length = n
  have hexPath : ∃ n, HasPathLength n :=
    ⟨c₀.core.p.length, c₀, rfl⟩
  let pathSize := Nat.find hexPath
  obtain ⟨c₁, hc₁path⟩ := Nat.find_spec hexPath
  let HasUnionSize : ℕ → Prop := fun n =>
    ∃ c : EvenEdgeCounterexample G z,
      c.core.p.length = pathSize ∧ (c.X ∪ c.Y).ncard = n
  have hexUnion : ∃ n, HasUnionSize n :=
    ⟨(c₁.X ∪ c₁.Y).ncard, c₁, hc₁path, rfl⟩
  let unionSize := Nat.find hexUnion
  obtain ⟨c₂, hc₂path, hc₂union⟩ := Nat.find_spec hexUnion
  let HasTotalSize : ℕ → Prop := fun n =>
    ∃ c : EvenEdgeCounterexample G z,
      c.core.p.length = pathSize ∧
      (c.X ∪ c.Y).ncard = unionSize ∧
      c.X.ncard + c.Y.ncard = n
  have hexTotal : ∃ n, HasTotalSize n :=
    ⟨c₂.X.ncard + c₂.Y.ncard, c₂, hc₂path, hc₂union, rfl⟩
  let totalSize := Nat.find hexTotal
  obtain ⟨c, hcpath, hcunion, hctotal⟩ := Nat.find_spec hexTotal
  refine ⟨c, ?_, ?_, ?_⟩
  · intro d hd
    have hleast : pathSize ≤ d.core.p.length :=
      Nat.find_min' hexPath ⟨d, rfl⟩
    omega
  · intro d hdpath hdunion
    have hdpath' : d.core.p.length = pathSize := hdpath.trans hcpath
    have hleast : unionSize ≤ (d.X ∪ d.Y).ncard :=
      Nat.find_min' hexUnion ⟨d, hdpath', rfl⟩
    omega
  · intro d hdpath hdunion hdtotal
    have hdpath' : d.core.p.length = pathSize := hdpath.trans hcpath
    have hdunion' : (d.X ∪ d.Y).ncard = unionSize := hdunion.trans hcunion
    have hleast : totalSize ≤ d.X.ncard + d.Y.ncard :=
      Nat.find_min' hexTotal ⟨d, hdpath', hdunion', rfl⟩
    omega

/-- Let `G` be in `F₇`. In an optimal counterexample, `p₁` is the only vertex of the path complete
to `X`. -/
theorem first_unique_of_optimal [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c) :
    ∀ w ∈ c.core.p, (VertexComplete G w c.X ↔ w = c.core.p₁) := by
  classical
  apply first_unique_of_shortest G hG c.X c.Y c.anticonnectedSet_X c.anticonnectedSet_Y
    c.anticonnectedSet_union z c.z_notMem_union c.vertexComplete_z c.core
  intro d hd
  let d' : EvenEdgeCounterexample G z :=
    { X := c.X
      Y := c.Y
      core := d
      anticonnectedSet_X := c.anticonnectedSet_X
      anticonnectedSet_Y := c.anticonnectedSet_Y
      anticonnectedSet_union := c.anticonnectedSet_union
      z_notMem_union := c.z_notMem_union
      vertexComplete_z := c.vertexComplete_z }
  exact hopt.1 d' hd

end PaperLib.PerfectGraph
