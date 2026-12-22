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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.Flow.QuiverPathLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# Augmenting along a residual route

A network has arcs with a tail, a head and an integer capacity, a source `s` and a sink `t`. A
feasible flow of value `k` respects the capacities, is conserved at every other vertex, and sends
`k` units out of `s` and into `t`. In the residual network of a flow `f`, one may go forward along
an arc with spare capacity or backward along an arc with positive flow. This file shows that if `t`
can be reached from `s` in the residual network, then there is a feasible flow of value one more. It
pushes one unit along a shortest residual route.

## Main results

* `exists_flow_succ_of_residual_route`: the augmented flow

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open Quiver

private def residualTail {V A : Type*} (tail head : A → V) : Bool × A → V
  | (true, a) => tail a
  | (false, a) => head a

private def residualHead {V A : Type*} (tail head : A → V) : Bool × A → V
  | (true, a) => head a
  | (false, a) => tail a

private def residualDelta {A : Type*} [DecidableEq A]
    (rho : List (Bool × A)) (a : A) : Int :=
  (rho.count (true, a) : Int) - (rho.count (false, a) : Int)

private theorem sum_if_add_single
    {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
    (endpoint : A → V) (d : A → Int) (a₀ : A) (c : Int) (z : V) :
    (∑ a : A, if endpoint a = z then
        d a + (if a₀ = a then c else 0) else 0) =
      (∑ a : A, if endpoint a = z then d a else 0) +
        (if endpoint a₀ = z then c else 0) := by
  calc
    _ = ∑ a : A, ((if endpoint a = z then d a else 0) +
        (if endpoint a = z then (if a₀ = a then c else 0) else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : endpoint a = z <;> simp [h]
    _ = (∑ a : A, if endpoint a = z then d a else 0) +
        ∑ a : A, (if endpoint a = z then (if a₀ = a then c else 0) else 0) :=
          Finset.sum_add_distrib
    _ = _ := by
      congr 1
      calc
        (∑ a : A, (if endpoint a = z then (if a₀ = a then c else 0) else 0)) =
            ∑ a : A, if a = a₀ then (if endpoint a = z then c else 0) else 0 := by
              apply Finset.sum_congr rfl
              intro a _
              by_cases ha : a = a₀
              · simp [ha]
              · simp [ha, Ne.symm ha]
        _ = _ := by simp

private theorem residualDelta_divergence
    {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A] [Quiver V]
    (tail head : A → V) (lab : Quiver.Labelling V (Bool × A))
    (hlabTail : ∀ {x y : V} (e : x ⟶ y),
      residualTail tail head (lab e) = x)
    (hlabHead : ∀ {x y : V} (e : x ⟶ y),
      residualHead tail head (lab e) = y)
    {s t : V} (p : Quiver.Path s t) (z : V) :
    (∑ a : A, if tail a = z then
        residualDelta (pathLabels lab p) a else 0) -
      (∑ a : A, if head a = z then
        residualDelta (pathLabels lab p) a else 0) =
      (if s = z then 1 else 0) - (if t = z then 1 else 0) := by
  induction p with
  | nil => simp [residualDelta]
  | @cons u v p e ih =>
      have htail := hlabTail e
      have hhead := hlabHead e
      rcases hlabel : lab e with ⟨b, a₀⟩
      cases b
      · simp only [residualTail, residualHead] at htail hhead
        have hdelta (a : A) :
            residualDelta (pathLabels lab (p.cons e)) a =
              residualDelta (pathLabels lab p) a +
                (if a₀ = a then -1 else 0) := by
          by_cases ha : a₀ = a <;>
            simp [residualDelta, hlabel, ha, sub_add_eq_sub_sub, ← sub_eq_add_neg]
        simp_rw [hdelta]
        rw [sum_if_add_single, sum_if_add_single]
        rw [hlabel] at htail hhead
        subst u
        subst v
        by_cases hs : s = z <;> by_cases ha : tail a₀ = z <;>
          by_cases hb : head a₀ = z <;>
            simp only [hs, ha, hb, ↓reduceIte] at ih ⊢ <;> omega
      · simp only [residualTail, residualHead] at htail hhead
        have hdelta (a : A) :
            residualDelta (pathLabels lab (p.cons e)) a =
              residualDelta (pathLabels lab p) a +
                (if a₀ = a then 1 else 0) := by
          by_cases ha : a₀ = a <;>
            simp [residualDelta, hlabel, ha, add_sub_right_comm]
        simp_rw [hdelta]
        rw [sum_if_add_single, sum_if_add_single]
        rw [hlabel] at htail hhead
        subst u
        subst v
        by_cases hs : s = z <;> by_cases ha : tail a₀ = z <;>
          by_cases hb : head a₀ = z <;>
            simp only [hs, ha, hb, ↓reduceIte] at ih ⊢ <;> omega

/-- From reachability in the residual network, extract a duplicate-free list of signed residual
arcs whose net divergence is `1` at `s`, `-1` at `t`, and `0` elsewhere. -/
private theorem exists_nodup_residual_list
    {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (cap f : A → Nat) {s t : V}
    (hreach : Relation.ReflTransGen
      (fun u v => (∃ a : A, tail a = u ∧ head a = v ∧ f a < cap a) ∨
        (∃ a : A, head a = u ∧ tail a = v ∧ 0 < f a)) s t) :
    ∃ rho : List (Bool × A),
      rho.Nodup ∧
      (∀ ba ∈ rho, match ba.1 with | true => f ba.2 < cap ba.2 | false => 0 < f ba.2) ∧
      ∀ z : V,
        (∑ a : A, if tail a = z then residualDelta rho a else 0) -
          (∑ a : A, if head a = z then residualDelta rho a else 0) =
          (if s = z then 1 else 0) - (if t = z then 1 else 0) := by
  let : Quiver V :=
    ⟨fun u v => {ba : Bool × A //
      match ba.1 with
      | true => tail ba.2 = u ∧ head ba.2 = v ∧ f ba.2 < cap ba.2
      | false => head ba.2 = u ∧ tail ba.2 = v ∧ 0 < f ba.2}⟩
  have pathOfReach : ∀ {v : V}, Relation.ReflTransGen
      (fun u v => (∃ a : A, tail a = u ∧ head a = v ∧ f a < cap a) ∨
        (∃ a : A, head a = u ∧ tail a = v ∧ 0 < f a)) s v →
      Nonempty (Quiver.Path s v) := by
    intro v hv
    induction hv with
    | refl => exact ⟨Quiver.Path.nil⟩
    | @tail u v _ huv' ih =>
      obtain ⟨p⟩ := ih
      rcases huv' with ⟨a, htail, hhead, hres⟩ | ⟨a, hhead, htail, hres⟩
      · exact ⟨p.cons ⟨(true, a), by simp [htail, hhead, hres]⟩⟩
      · exact ⟨p.cons ⟨(false, a), by simp [htail, hhead, hres]⟩⟩
  let : Nonempty (Quiver.Path s t) := pathOfReach hreach
  let p : Quiver.Path s t :=
    WellFounded.min (measure Quiver.Path.length).wf Set.univ Set.univ_nonempty
  have hpmin : ∀ q : Quiver.Path s t, p.length ≤ q.length := fun _ =>
    not_lt.mp (WellFounded.not_lt_min (measure Quiver.Path.length).wf Set.univ trivial)
  let lab : Quiver.Labelling V (Bool × A) := fun {_ _} e => e.val
  have htailLab : ∀ {u v : V} (e : u ⟶ v), residualTail tail head (lab e) = u := by
    rintro u v ⟨⟨b, a⟩, he⟩
    cases b <;> simpa [lab, residualTail] using he.1
  have hheadLab : ∀ {u v : V} (e : u ⟶ v), residualHead tail head (lab e) = v := by
    rintro u v ⟨⟨b, a⟩, he⟩
    cases b <;> simpa [lab, residualHead] using he.2.1
  have hcapLab : ∀ {u v : V} (e : u ⟶ v),
      match (lab e).1 with
      | true => f (lab e).2 < cap (lab e).2
      | false => 0 < f (lab e).2 := by
    rintro u v ⟨⟨b, a⟩, he⟩
    cases b <;> simpa [lab] using he.2.2
  let rho : List (Bool × A) := pathLabels lab p
  have hrhoVertices : (s :: rho.map (residualHead tail head)).Nodup := by
    rw [cons_map_head_pathLabels_eq_vertices lab hheadLab p]
    exact vertices_nodup_of_length_minimal p hpmin
  refine ⟨rho, List.Nodup.of_map (residualHead tail head) hrhoVertices.tail, ?_, ?_⟩
  · intro ba hba
    have h := pathLabels_forall (P := fun ba : Bool × A =>
      match ba.1 with | true => f ba.2 < cap ba.2 | false => 0 < f ba.2) lab hcapLab p ba hba
    rcases ba with ⟨b, a⟩
    cases b <;> simpa using h
  · intro z
    exact residualDelta_divergence tail head lab htailLab hheadLab p z

/-- Let `f` be a feasible flow of value `k` from `s` to `t ≠ s`. If `t` is reachable from `s` by
steps that go forward along an arc with `f a < cap a` or backward along an arc with `0 < f a`, then
there is a feasible flow of value `k + 1`. -/
theorem exists_flow_succ_of_residual_route
    {V A : Type*} [Fintype A]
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
    feasible f k →
      residualReachable s t →
      ∃ f' : A → Nat, feasible f' (k + 1) := by
  classical
  dsimp only
  rintro ⟨hfCap, hfCons, hfSrc, hfSink⟩ hreach
  obtain ⟨rho, hrhoNodup, hrhoRes, hdiv⟩ := exists_nodup_residual_list tail head cap f hreach
  have hcount (ba : Bool × A) : rho.count ba ≤ 1 := List.nodup_iff_count_le_one.mp hrhoNodup ba
  have hforward (a : A) (ha : 0 < rho.count (true, a)) : f a < cap a :=
    hrhoRes (true, a) (List.count_pos_iff.mp ha)
  have hbackward (a : A) (ha : 0 < rho.count (false, a)) : 0 < f a :=
    hrhoRes (false, a) (List.count_pos_iff.mp ha)
  let g : A → Int := fun a => (f a : Int) + residualDelta rho a
  have hgNonneg (a : A) : 0 ≤ g a := by
    have := hforward a; have := hbackward a; have := hcount (true, a); have := hcount (false, a)
    simp only [g, residualDelta]; omega
  have hgCap (a : A) : g a ≤ (cap a : Int) := by
    have := hfCap a; have := hforward a; have := hbackward a
    have := hcount (true, a); have := hcount (false, a)
    simp only [g, residualDelta]; omega
  let f' : A → Nat := fun a => (g a).toNat
  have hf'Cast (a : A) : (f' a : Int) = g a := Int.toNat_of_nonneg (hgNonneg a)
  have hf'Cap (a : A) : f' a ≤ cap a := by
    have h := hgCap a
    rw [← hf'Cast a] at h
    exact_mod_cast h
  have hsumUpdate (endpoint : A → V) (z : V) :
      (∑ a : A, if endpoint a = z then (f' a : Int) else 0) =
        (∑ a : A, if endpoint a = z then (f a : Int) else 0) +
        (∑ a : A, if endpoint a = z then residualDelta rho a else 0) := by
    calc
      _ = ∑ a : A, if endpoint a = z then ((f a : Int) + residualDelta rho a) else 0 :=
            Finset.sum_congr rfl fun a _ => by rw [hf'Cast]
      _ = ∑ a : A, ((if endpoint a = z then (f a : Int) else 0) +
            (if endpoint a = z then residualDelta rho a else 0)) :=
            Finset.sum_congr rfl fun a _ => by by_cases h : endpoint a = z <;> simp [h]
      _ = _ := Finset.sum_add_distrib
  have hcastSum (q : A → Nat) (endpoint : A → V) (z : V) :
      ((∑ a : A, if endpoint a = z then q a else 0 : Nat) : Int) =
        ∑ a : A, if endpoint a = z then (q a : Int) else 0 := by
    push_cast; rfl
  have hflowDiff (z : V) :
      ((∑ a : A, if tail a = z then f' a else 0 : Nat) : Int) -
          ((∑ a : A, if head a = z then f' a else 0 : Nat) : Int) =
        (((∑ a : A, if tail a = z then f a else 0 : Nat) : Int) -
          ((∑ a : A, if head a = z then f a else 0 : Nat) : Int)) +
          ((if s = z then 1 else 0) - (if t = z then 1 else 0)) := by
    rw [hcastSum, hcastSum, hsumUpdate, hsumUpdate, hcastSum, hcastSum]
    have hd := hdiv z
    omega
  refine ⟨f', hf'Cap, ?_, ?_, ?_⟩
  · intro z hzs hzt
    have hbase := hfCons z hzs hzt
    have hdiff := hflowDiff z
    simp only [ite_eq_right (Ne.symm hzs), ite_eq_right (Ne.symm hzt), sub_zero, add_zero] at hdiff
    omega
  · have hbaseZ : ((∑ a : A, if tail a = s then f a else 0 : Nat) : Int) =
        ((∑ a : A, if head a = s then f a else 0 : Nat) : Int) + k := by exact_mod_cast hfSrc
    have hdiff : ((∑ a : A, if tail a = s then f' a else 0 : Nat) : Int) -
          ((∑ a : A, if head a = s then f' a else 0 : Nat) : Int) =
        (((∑ a : A, if tail a = s then f a else 0 : Nat) : Int) -
          ((∑ a : A, if head a = s then f a else 0 : Nat) : Int)) + 1 := by
      simpa [hst.symm] using hflowDiff s
    omega
  · have hbaseZ : ((∑ a : A, if head a = t then f a else 0 : Nat) : Int) =
        ((∑ a : A, if tail a = t then f a else 0 : Nat) : Int) + k := by exact_mod_cast hfSink
    have hdiff : ((∑ a : A, if tail a = t then f' a else 0 : Nat) : Int) -
          ((∑ a : A, if head a = t then f' a else 0 : Nat) : Int) =
        (((∑ a : A, if tail a = t then f a else 0 : Nat) : Int) -
          ((∑ a : A, if head a = t then f a else 0 : Nat) : Int)) - 1 := by
      simpa [hst, ← sub_eq_add_neg] using hflowDiff t
    omega

end PaperLib.PerfectGraph
