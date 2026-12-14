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
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# Flow across a cut

For a flow of value `n` from `s` to `t`, the flow leaving any set `X` that contains `s` but not `t`
exceeds the flow entering it by exactly `n`. This file proves this for networks with labelled arcs.
It is used to find a minimum cut from a maximum flow.

## Main results

* `flow_out_eq_flow_in_add_of_cut`: the balance across the cut

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

/-- Let `q` be a flow on labelled arcs that is conserved at every vertex other than `s` and `t`,
with `n` more units leaving `s` than entering it. Then for every `X` with `s ∈ X` and `t ∉ X`, the
flow on arcs leaving `X` equals the flow on arcs entering `X` plus `n`. -/
theorem flow_out_eq_flow_in_add_of_cut
    {V A : Type*} [Finite V] [Fintype A]
    (tail head : A → V) (q : A → Nat) (s t : V) (n : Nat)
    (hconservation : ∀ z : V, z ≠ s → z ≠ t →
      (∑ a : A, if tail a = z then q a else 0) =
        ∑ a : A, if head a = z then q a else 0)
    (hsource : (∑ a : A, if tail a = s then q a else 0) =
      (∑ a : A, if head a = s then q a else 0) + n)
    (X : Set V) (hsX : s ∈ X) (htX : t ∉ X) :
    (∑ a : A, if tail a ∈ X ∧ head a ∉ X then q a else 0) =
      (∑ a : A, if tail a ∉ X ∧ head a ∈ X then q a else 0) + n := by
  have := Fintype.ofFinite V
  classical
  let S : Finset V := Finset.univ.filter fun z => z ∈ X
  have hpoint (z : V) (hz : z ∈ S) :
      (∑ a : A, if tail a = z then q a else 0) =
        (∑ a : A, if head a = z then q a else 0) + if z = s then n else 0 := by
    by_cases hzs : z = s
    · simpa [hzs] using hsource
    · have hzt : z ≠ t := by
        intro h
        subst z
        exact htX (by simpa [S] using hz)
      simpa [hzs] using hconservation z hzs hzt
  have hbalance :
      (∑ z ∈ S, ∑ a : A, if tail a = z then q a else 0) =
        (∑ z ∈ S, ∑ a : A, if head a = z then q a else 0) + n := by
    calc
      (∑ z ∈ S, ∑ a : A, if tail a = z then q a else 0) =
          ∑ z ∈ S, ((∑ a : A, if head a = z then q a else 0) +
            if z = s then n else 0) := by
              apply Finset.sum_congr rfl
              intro z hz
              exact hpoint z hz
      _ = (∑ z ∈ S, ∑ a : A, if head a = z then q a else 0) + n := by
            simp [Finset.sum_add_distrib, S, hsX]
  have hout :
      (∑ z ∈ S, ∑ a : A, if tail a = z then q a else 0) =
        ∑ a : A, if tail a ∈ X then q a else 0 := by
    simp [S, Finset.sum_comm]
  have hin :
      (∑ z ∈ S, ∑ a : A, if head a = z then q a else 0) =
        ∑ a : A, if head a ∈ X then q a else 0 := by
    simp [S, Finset.sum_comm]
  let internal : Nat := ∑ a : A, if tail a ∈ X ∧ head a ∈ X then q a else 0
  let outgoing : Nat := ∑ a : A, if tail a ∈ X ∧ head a ∉ X then q a else 0
  let incoming : Nat := ∑ a : A, if tail a ∉ X ∧ head a ∈ X then q a else 0
  have houtSplit : (∑ a : A, if tail a ∈ X then q a else 0) = internal + outgoing := by
    dsimp only [internal, outgoing]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ht : tail a ∈ X <;> by_cases hh : head a ∈ X <;> simp [ht, hh]
  have hinSplit : (∑ a : A, if head a ∈ X then q a else 0) = internal + incoming := by
    dsimp only [internal, incoming]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ht : tail a ∈ X <;> by_cases hh : head a ∈ X <;> simp [ht, hh]
  have htotal : internal + outgoing = internal + incoming + n := by
    rw [← houtSplit, ← hinSplit, ← hout, ← hin]
    exact hbalance
  exact Nat.add_left_cancel (by omega : internal + outgoing = internal + (incoming + n))

end PaperLib.PerfectGraph
