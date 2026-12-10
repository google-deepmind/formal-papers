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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.Augmentation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.CutBalance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.TypeStar

/-!
# A maximum flow gives a minimum cut

For a maximum integral flow `f`, let `R` be the set of vertices reachable from the source along arcs
with spare capacity, or backwards along arcs with positive flow. This file shows that `R` contains
the source but not the sink, and that the capacity of the arcs leaving `R` equals the value of `f`.

## Main results

* `tight_residual_cut_of_max_flow`: the tight cut

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

/-- Let `f` be a feasible integral flow of value `k` from `s` to `t ≠ s` such that no feasible flow
has larger value. Let `R` be the set of vertices reachable from `s` in the residual network of `f`.
Then `s ∈ R`, `t ∉ R`, and the total capacity of the arcs from `R` to its complement is `k`. -/
theorem tight_residual_cut_of_max_flow
    {V A : Type*} [Finite V] [Fintype A]
    (tail head : A → V) (cap f : A → Nat) (s t : V) (k : Nat)
    (hst : s ≠ t) :
    let flowOut : (A → Nat) → V → Nat := by
      classical
      exact fun q z => ∑ a : A, if tail a = z then q a else 0
    let flowIn : (A → Nat) → V → Nat := by
      classical
      exact fun q z => ∑ a : A, if head a = z then q a else 0
    let feasible : (A → Nat) → Nat → Prop := fun q n =>
      (∀ a : A, q a ≤ cap a) ∧
      (∀ z : V, z ≠ s → z ≠ t → flowOut q z = flowIn q z) ∧
      flowOut q s = flowIn q s + n ∧
      flowIn q t = flowOut q t + n
    let residualStep : V → V → Prop := fun u v =>
      (∃ a : A, tail a = u ∧ head a = v ∧ f a < cap a) ∨
      (∃ a : A, head a = u ∧ tail a = v ∧ 0 < f a)
    let residualReachable : V → V → Prop :=
      Relation.ReflTransGen residualStep
    let R : Set V := {z : V | residualReachable s z}
    feasible f k →
      (∀ (g : A → Nat) (m : Nat), feasible g m → m ≤ k) →
      s ∈ R ∧
      t ∉ R ∧
      (∑ a : A, if tail a ∈ R ∧ head a ∉ R then cap a else 0) = k := by
  have := Fintype.ofFinite V
  classical
  dsimp only
  intro hflow hmax
  obtain ⟨hfCap, hfCons, hfSrc, hfSink⟩ := hflow
  let step : V → V → Prop := fun u v =>
    (∃ a : A, tail a = u ∧ head a = v ∧ f a < cap a) ∨
    (∃ a : A, head a = u ∧ tail a = v ∧ 0 < f a)
  let R : Set V := {z : V | Relation.ReflTransGen step s z}
  have hsR : s ∈ R := Relation.ReflTransGen.refl
  have htR : t ∉ R := by
    intro ht
    have haugment := exists_flow_succ_of_residual_route
      tail head cap f s t k hst
    dsimp only at haugment
    obtain ⟨f', hf'⟩ := haugment ⟨hfCap, hfCons, hfSrc, hfSink⟩ ht
    have hle := hmax f' (k + 1) hf'
    omega
  have hout_sat (a : A) (ha : tail a ∈ R ∧ head a ∉ R) : f a = cap a := by
    have hnotlt : ¬ f a < cap a := by
      intro hlt
      have hstep : step (tail a) (head a) := Or.inl ⟨a, rfl, rfl, hlt⟩
      exact ha.2 (Relation.ReflTransGen.tail ha.1 hstep)
    exact Nat.le_antisymm (hfCap a) (Nat.le_of_not_gt hnotlt)
  have hin_zero (a : A) (ha : tail a ∉ R ∧ head a ∈ R) : f a = 0 := by
    by_contra hne
    have hpos : 0 < f a := Nat.pos_of_ne_zero hne
    have hstep : step (head a) (tail a) := Or.inr ⟨a, rfl, rfl, hpos⟩
    exact ha.1 (Relation.ReflTransGen.tail ha.2 hstep)
  have hcap_out :
      (∑ a : A, if tail a ∈ R ∧ head a ∉ R then cap a else 0) =
        ∑ a : A, if tail a ∈ R ∧ head a ∉ R then f a else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : tail a ∈ R ∧ head a ∉ R
    · simp [ha, hout_sat a ha]
    · simp [ha]
  have hin_sum :
      (∑ a : A, if tail a ∉ R ∧ head a ∈ R then f a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : tail a ∉ R ∧ head a ∈ R
    · simp [ha, hin_zero a ha]
    · simp [ha]
  have hbalance := flow_out_eq_flow_in_add_of_cut
    tail head f s t k hfCons hfSrc R hsR htR
  have hcut :
      (∑ a : A, if tail a ∈ R ∧ head a ∉ R then cap a else 0) = k := by
    calc
      (∑ a : A, if tail a ∈ R ∧ head a ∉ R then cap a else 0) =
          ∑ a : A, if tail a ∈ R ∧ head a ∉ R then f a else 0 := hcap_out
      _ = (∑ a : A, if tail a ∉ R ∧ head a ∈ R then f a else 0) + k := hbalance
      _ = k := by rw [hin_sum, zero_add]
  exact ⟨hsR, htR, hcut⟩

end PaperLib.PerfectGraph
