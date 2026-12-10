/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.ResidualCut
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# Maximum flow and minimum cut

This file proves the max-flow min-cut theorem for integral flows in a finite network whose arcs are
given by labels with a tail and a head. There is an integral flow of some value `k` and a set
containing the source but not the sink whose cut has capacity `k`. Every flow has value at most `k`,
and every cut has capacity at least `k`. It is used to find disjoint paths in the proof that line
graphs of bipartite graphs are perfect.

## Main definitions

* `flowOut`: the total flow leaving a vertex
* `flowIn`: the total flow entering a vertex
* `cutCapacity`: the capacity of the arcs leaving a set
* `IsFeasibleIntegralFlow`: an integral flow of a given value within the capacities

## Main results

* `exists_maxFlow_eq_minCut`: the max-flow min-cut theorem

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Total flow on the labelled arcs whose tail is `z`. -/
@[expose] noncomputable def flowOut {V A : Type*} [Fintype A]
    (tail : A → V) (f : A → Nat) (z : V) : Nat := by
  classical
  exact ∑ a : A, if tail a = z then f a else 0

/-- Total flow on the labelled arcs whose head is `z`. -/
@[expose] noncomputable def flowIn {V A : Type*} [Fintype A]
    (head : A → V) (f : A → Nat) (z : V) : Nat := by
  classical
  exact ∑ a : A, if head a = z then f a else 0

/-- Capacity of the labelled arcs directed from `X` to its complement. -/
@[expose] noncomputable def cutCapacity {V A : Type*} [Fintype A]
    (tail head : A → V) (cap : A → Nat) (X : Set V) : Nat := by
  classical
  exact ∑ a : A, if tail a ∈ X ∧ head a ∉ X then cap a else 0

/-- A capacity-respecting integral flow of value `k` from `s` to `t`. -/
@[expose] def IsFeasibleIntegralFlow {V A : Type*} [Fintype A]
    (tail head : A → V) (cap f : A → Nat) (s t : V) (k : Nat) : Prop :=
  (∀ a : A, f a ≤ cap a) ∧
  (∀ z : V, z ≠ s → z ≠ t → flowOut tail f z = flowIn head f z) ∧
  flowOut tail f s = flowIn head f s + k ∧
  flowIn head f t = flowOut tail f t + k

private theorem feasibleFlow_le_cut
    {V A : Type*} [Finite V] [Fintype A]
    (tail head : A → V) (cap f : A → Nat) (s t : V) (k : Nat)
    (hf : IsFeasibleIntegralFlow tail head cap f s t k)
    (X : Set V) (hs : s ∈ X) (ht : t ∉ X) :
    k ≤ cutCapacity tail head cap X := by
  have := Fintype.ofFinite V
  classical
  rcases hf with ⟨hcap, hcons, hsource, _⟩
  let S : Finset V := Finset.univ.filter fun z => z ∈ X
  have hpoint (z : V) (hz : z ∈ S) :
      flowOut tail f z = flowIn head f z + if z = s then k else 0 := by
    by_cases hzs : z = s
    · simpa [hzs] using hsource
    · have hzt : z ≠ t := by
        intro h
        subst z
        exact ht (by simpa [S] using hz)
      simpa [hzs] using hcons z hzs hzt
  have hbalance :
      (∑ z ∈ S, flowOut tail f z) = (∑ z ∈ S, flowIn head f z) + k := by
    calc
      (∑ z ∈ S, flowOut tail f z) =
          ∑ z ∈ S, (flowIn head f z + if z = s then k else 0) := by
            apply Finset.sum_congr rfl
            intro z hz
            exact hpoint z hz
      _ = (∑ z ∈ S, flowIn head f z) + k := by
            simp [Finset.sum_add_distrib, S, hs]
  have hout :
      (∑ z ∈ S, flowOut tail f z) =
        ∑ a : A, if tail a ∈ X then f a else 0 := by
    simp [flowOut, S, Finset.sum_comm]
  have hin :
      (∑ z ∈ S, flowIn head f z) =
        ∑ a : A, if head a ∈ X then f a else 0 := by
    simp [flowIn, S, Finset.sum_comm]
  have harc (a : A) :
      (if tail a ∈ X then f a else 0) ≤
        (if head a ∈ X then f a else 0) +
          (if tail a ∈ X ∧ head a ∉ X then cap a else 0) := by
    by_cases htail : tail a ∈ X <;> by_cases hhead : head a ∈ X
    · simp [htail, hhead]
    · simpa [htail, hhead] using hcap a
    · simp [htail, hhead]
    · simp [htail, hhead]
  have hcutbound :
      (∑ a : A, if tail a ∈ X then f a else 0) ≤
        (∑ a : A, if head a ∈ X then f a else 0) +
          cutCapacity tail head cap X := by
    simpa [cutCapacity, Finset.sum_add_distrib] using
      (Finset.sum_le_sum fun a _ => harc a)
  omega

private theorem exists_maximal_feasible_flow
    {V A : Type*} [Finite V] [Fintype A]
    (tail head : A → V) (cap : A → Nat) (s t : V) (hst : s ≠ t) :
    ∃ (k : Nat) (f : A → Nat),
      IsFeasibleIntegralFlow tail head cap f s t k ∧
      ∀ (g : A → Nat) (m : Nat),
        IsFeasibleIntegralFlow tail head cap g s t m → m ≤ k := by
  have := Fintype.ofFinite V
  classical
  let C := cutCapacity tail head cap ({s} : Set V)
  let P : Nat → Prop := fun n => ∃ f : A → Nat,
    IsFeasibleIntegralFlow tail head cap f s t n
  have hzero : P 0 := by
    refine ⟨fun _ => 0, ?_⟩
    simp [IsFeasibleIntegralFlow, flowOut, flowIn]
  let k := Nat.findGreatest P C
  have hkP : P k := Nat.findGreatest_spec (Nat.zero_le C) hzero
  obtain ⟨f, hf⟩ := hkP
  refine ⟨k, f, hf, ?_⟩
  intro g m hg
  apply Nat.le_findGreatest
  · exact feasibleFlow_le_cut tail head cap g s t m hg ({s} : Set V)
      (by simp) (by simpa using hst.symm)
  · exact ⟨g, hg⟩

/-- In a finite network with labelled arcs, capacities in `ℕ` and distinct source `s` and sink `t`,
there are an integral flow `f` of value `k` and a set `R` with `s ∈ R`, `t ∉ R` and cut capacity
`k`. Moreover every feasible integral flow has value at most `k`, and every set separating `s` from
`t` has cut capacity at least `k`. -/
theorem exists_maxFlow_eq_minCut
    {V A : Type*} [Finite V] [Fintype A]
    (tail head : A → V) (cap : A → Nat) (s t : V) (hst : s ≠ t) :
    ∃ (k : Nat) (f : A → Nat) (R : Set V),
      IsFeasibleIntegralFlow tail head cap f s t k ∧
      s ∈ R ∧
      t ∉ R ∧
      cutCapacity tail head cap R = k ∧
      (∀ (g : A → Nat) (m : Nat),
        IsFeasibleIntegralFlow tail head cap g s t m → m ≤ k) ∧
      ∀ X : Set V, s ∈ X → t ∉ X → k ≤ cutCapacity tail head cap X := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨k, f, hf, hmax⟩ := exists_maximal_feasible_flow tail head cap s t hst
  have hR : ∃ R : Set V, s ∈ R ∧ t ∉ R ∧
      cutCapacity tail head cap R = k := by
    refine ⟨{z : V | Relation.ReflTransGen
      (fun u v =>
        (∃ a : A, tail a = u ∧ head a = v ∧ f a < cap a) ∨
        (∃ a : A, head a = u ∧ tail a = v ∧ 0 < f a)) s z}, ?_⟩
    simpa [IsFeasibleIntegralFlow, flowOut, flowIn, cutCapacity] using
      (tight_residual_cut_of_max_flow
        tail head cap f s t k hst hf hmax)
  obtain ⟨R, hsR, htR, hcut⟩ := hR
  exact ⟨k, f, R, hf, hsR, htR, hcut, hmax,
    fun X hs ht => feasibleFlow_le_cut tail head cap f s t k hf X hs ht⟩

end PaperLib.PerfectGraph
