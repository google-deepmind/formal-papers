/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.MaxFlowMinCut
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.CutBalance
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Flow.QuiverPathLabels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.WellFounded
import Mathlib.Tactic.TypeStar

/-!
# A positive flow has a path from source to sink

A network has arcs with a tail, a head and an integer capacity, a source `s` and a sink `t`. A
feasible flow of value `k` respects the capacities, is conserved at every other vertex, and sends
`k` units out of `s` and into `t`. This file shows that a feasible flow of positive value has a
simple route of arcs from `s` to `t`, each carrying positive flow, using each arc at most as often
as its flow.

## Main results

* `exists_route_of_pos_flow`: the route

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A feasible flow of positive value admits a directed route of positive-flow arcs from `s` to `t`.
-/
private theorem reachable_of_pos_flow
    {V A : Type*} [Finite V] [Fintype A]
    (tail head : A → V) (cap f : A → ℕ) (s t : V) (k : ℕ)
    (hflow : IsFeasibleIntegralFlow tail head cap f s t k) (hk : 0 < k) :
    Relation.ReflTransGen (fun u v => ∃ a : A, tail a = u ∧ head a = v ∧ 0 < f a) s t := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, hfCons, hfSrc, -⟩ := hflow
  let step : V → V → Prop := fun u v => ∃ a : A, tail a = u ∧ head a = v ∧ 0 < f a
  let R : Set V := {z : V | Relation.ReflTransGen step s z}
  have hsR : s ∈ R := Relation.ReflTransGen.refl
  by_contra htR
  have houtzero : (∑ a : A, if tail a ∈ R ∧ head a ∉ R then f a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : tail a ∈ R ∧ head a ∉ R
    · have hfa : f a = 0 := by
        by_contra hne
        exact ha.2 (Relation.ReflTransGen.tail ha.1 ⟨a, rfl, rfl, Nat.pos_of_ne_zero hne⟩)
      simp [ha, hfa]
    · simp [ha]
  have hbalance := flow_out_eq_flow_in_add_of_cut tail head f s t k hfCons hfSrc R hsR htR
  have hzeroEq : 0 = (∑ a : A, if tail a ∉ R ∧ head a ∈ R then f a else 0) + k :=
    houtzero.symm.trans hbalance
  omega

/-- Let `f` be a feasible integral flow of value `k > 0` from `s` to `t ≠ s`. Then there is a
nonempty list of arcs `ρ` from `s` to `t`, where each arc ends where the next begins, the vertices
`s` and the heads of the arcs are distinct, every arc of `ρ` carries positive flow, and each arc
occurs in `ρ` at most `f a` times. -/
theorem exists_route_of_pos_flow
    {V A : Type*}
    [Finite V] [Fintype A] [DecidableEq A]
    (tail head : A → V) (cap f : A → ℕ) (s t : V) (k : ℕ)
    (hst : s ≠ t)
    (hflow : IsFeasibleIntegralFlow tail head cap f s t k)
    (hk : 0 < k) :
    ∃ ρ : List A,
      ρ ≠ [] ∧
      (∃ a, ρ.head? = some a ∧ tail a = s) ∧
      (∃ a, ρ.getLast? = some a ∧ head a = t) ∧
      (∀ ab ∈ ρ.zip ρ.tail, head ab.1 = tail ab.2) ∧
      (s :: ρ.map head).Nodup ∧
      (∀ a ∈ ρ, 0 < f a) ∧
      ∀ a, ρ.count a ≤ f a := by
  classical
  let step : V → V → Prop := fun u v => ∃ a : A, tail a = u ∧ head a = v ∧ 0 < f a
  have htReach : Relation.ReflTransGen step s t :=
    reachable_of_pos_flow tail head cap f s t k hflow hk
  let : Quiver V := ⟨fun u v => {a : A // tail a = u ∧ head a = v ∧ 0 < f a}⟩
  have path_of_reach : ∀ {v : V}, Relation.ReflTransGen step s v → Nonempty (Quiver.Path s v) := by
    intro v hv
    induction hv with
    | refl => exact ⟨Quiver.Path.nil⟩
    | @tail u v _ huv' ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨a, htail, hhead, hpos⟩ := huv'
      exact ⟨p.cons ⟨a, htail, hhead, hpos⟩⟩
  let : Nonempty (Quiver.Path s t) := path_of_reach htReach
  let p : Quiver.Path s t :=
    WellFounded.min (measure Quiver.Path.length).wf Set.univ Set.univ_nonempty
  have hpmin : ∀ q : Quiver.Path s t, p.length ≤ q.length := fun _ =>
    not_lt.mp (WellFounded.not_lt_min (measure Quiver.Path.length).wf Set.univ trivial)
  let lab : Quiver.Labelling V A := fun {_ _} e => e.1
  have htailLab : ∀ {u v : V} (e : u ⟶ v), tail (lab e) = u := fun e => by
    simpa [lab] using e.property.1
  have hheadLab : ∀ {u v : V} (e : u ⟶ v), head (lab e) = v := fun e => by
    simpa [lab] using e.property.2.1
  have hposLab : ∀ {u v : V} (e : u ⟶ v), 0 < f (lab e) := fun e => by
    simpa [lab] using e.property.2.2
  let ρ : List A := pathLabels lab p
  have hρne : ρ ≠ [] := by
    intro hnil
    have hpzero : p.length = 0 := by rw [← length_pathLabels lab p]; simp [ρ, hnil]
    exact hst (Quiver.Path.eq_of_length_zero p hpzero)
  have hρhead : ∃ a, ρ.head? = some a ∧ tail a = s := by
    simpa [ρ] using pathLabels_head lab htailLab p (by simpa [ρ] using hρne)
  have hρlast : ∃ a, ρ.getLast? = some a ∧ head a = t := by
    simpa [ρ] using pathLabels_last lab hheadLab p (by simpa [ρ] using hρne)
  have hρchain : ρ.IsChain (fun a b => head a = tail b) := by
    simpa [ρ] using pathLabels_isChain lab htailLab hheadLab p
  have hρlink : ∀ ab ∈ ρ.zip ρ.tail, head ab.1 = tail ab.2 :=
    forall_zip_tail_of_isChain hρchain
  have hρvertices : (s :: ρ.map head).Nodup := by
    rw [cons_map_head_pathLabels_eq_vertices lab hheadLab p]
    exact vertices_nodup_of_length_minimal p hpmin
  have hρpositive : ∀ a ∈ ρ, 0 < f a := by simpa [ρ] using pathLabels_forall lab hposLab p
  have hρnodup : ρ.Nodup := List.Nodup.of_map head hρvertices.tail
  have hρload : ∀ a, ρ.count a ≤ f a := by
    intro a
    by_cases ha : a ∈ ρ
    · rw [List.count_eq_one_of_mem hρnodup ha]
      exact hρpositive a ha
    · simp [List.count_eq_zero.mpr ha]
  exact ⟨ρ, hρne, hρhead, hρlast, hρlink, hρvertices, hρpositive, hρload⟩

end PaperLib.PerfectGraph
