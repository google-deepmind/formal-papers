/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Basic
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Multigraph Nowhere-Zero Flows and Directed Cycle Indicators

Foundational theory of boundary operators, reorientation transport, nowhere-zero group flows,
outward edge values, balanced incident pairs, and signed directed-cycle indicator flows on
multigraphs (`Graph α β`), built directly on `Graph.Orientation`, `TauCeti.Assignment`, and
`Graph.Walk`.

## Main declarations

* `Graph.Orientation.boundary`, `Graph.Orientation.toAssignment`,
  `Graph.Orientation.boundary_eq_excessAt`, `Graph.Orientation.relSign`,
  `Graph.Orientation.transportFlow`, `Graph.Orientation.IsFlow`,
  `Graph.Orientation.IsNowhereZeroFlow`: boundary operator, bridge to `TauCeti.excessAt`,
  reorientation transport, and nowhere-zero group flows.
* `Graph.Orientation.outwardVal`, `Graph.Orientation.sum_outwardVal_eq_neg_boundary`,
  `Graph.Orientation.isFlow_iff_sum_outwardVal_inc_eq_zero`, `Graph.Orientation.IsBalancedPairAt`,
  `Graph.Orientation.HasBalancedPair`: outward edge values, the Kirchhoff equation, and balanced
  incident pairs.
* `Graph.DirectedCycle`, `Graph.DirectedCycle.reverse`, `Graph.DirectedCycle.ofIsLoopAt`,
  `Graph.Orientation.walkIndicator`, `Graph.DirectedCycle.indicator`,
  `Graph.DirectedCycle.isFlow_indicator`, `Graph.DirectedCycle.exists_ends_at_vertex`: directed
  cycles, loop cycles, signed walk and cycle indicator flows, and exact vertex incidence in
  loopless multigraphs.
-/

public section

open Finset Set TauCeti
open scoped Graph

universe u v w w'

namespace Graph

/-! ### Boundary Operator, Reorientation Transport, and Nowhere-Zero Flows -/

section BoundaryAndFlow

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w} {B : Type w'}

namespace Orientation

/-- Boundary (net inflow minus outflow) of `f : E(G) → A` at `v : V(G)` under `o`. -/
noncomputable def boundary [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A)
    (v : V(G)) : A := by
  let _ := Fintype.ofFinite E(G); classical
  exact (∑ e : E(G) with o.head e = v, f e) - (∑ e : E(G) with o.tail e = v, f e)

theorem boundary_eq_sum [Fintype E(G)] [DecidableEq V(G)] [AddCommGroup A] (o : G.Orientation)
    (f : E(G) → A) (v : V(G)) :
    o.boundary f v =
      (∑ e : E(G) with o.head e = v, f e) - (∑ e : E(G) with o.tail e = v, f e) := by
  classical simp only [boundary]
  congr 1 <;> refine Finset.sum_congr ?_ fun _ _ ↦ rfl <;> ext e <;> simp

@[simp] theorem boundary_zero [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (v : V(G)) :
    o.boundary (0 : E(G) → A) v = 0 := by
  let _ := Fintype.ofFinite E(G); classical simp [o.boundary_eq_sum]

@[simp] theorem boundary_add [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f g : E(G) → A)
    (v : V(G)) : o.boundary (f + g) v = o.boundary f v + o.boundary g v := by
  let _ := Fintype.ofFinite E(G); classical
  simp only [o.boundary_eq_sum, Pi.add_apply, Finset.sum_add_distrib]; abel

@[simp] theorem boundary_sub [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f g : E(G) → A)
    (v : V(G)) : o.boundary (f - g) v = o.boundary f v - o.boundary g v := by
  let _ := Fintype.ofFinite E(G); classical
  simp only [o.boundary_eq_sum, Pi.sub_apply, Finset.sum_sub_distrib]; abel

@[simp] theorem boundary_neg [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A)
    (v : V(G)) : o.boundary (-f) v = -o.boundary f v := by
  let _ := Fintype.ofFinite E(G); classical
  simp only [o.boundary_eq_sum, Pi.neg_apply, Finset.sum_neg_distrib]; abel

@[simp] theorem boundary_zsmul [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (n : ℤ)
    (f : E(G) → A) (v : V(G)) : o.boundary (n • f) v = n • o.boundary f v := by
  let _ := Fintype.ofFinite E(G); classical
  simp only [o.boundary_eq_sum, Pi.smul_apply, zsmul_sub]
  congr 1 <;> exact (map_sum (zsmulAddGroupHom (α := A) n) _ _).symm

@[simp] theorem boundary_nsmul [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (n : ℕ)
    (f : E(G) → A) (v : V(G)) : o.boundary (n • f) v = n • o.boundary f v := by
  have h1 : n • f = (n : ℤ) • f := funext fun e ↦ by simp
  rw [h1, o.boundary_zsmul, natCast_zsmul]

/-- `Orientation.boundary` commutes with finite sums of edge assignments. -/
theorem boundary_sum [Finite E(G)] [AddCommGroup A] {ι : Type*} (o : G.Orientation) (s : Finset ι)
    (f : ι → E(G) → A) (v : V(G)) :
    o.boundary (∑ i ∈ s, f i) v = ∑ i ∈ s, o.boundary (f i) v := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, o.boundary_add, ih]

/-- Additive group homomorphisms commute with `Orientation.boundary`. -/
theorem map_boundary [Finite E(G)] [AddCommGroup A] [AddCommGroup B] (o : G.Orientation)
    (φ : A →+ B) (f : E(G) → A) (v : V(G)) : φ (o.boundary f v) = o.boundary (φ ∘ f) v := by
  let _ := Fintype.ofFinite E(G); classical simp [o.boundary_eq_sum, map_sub, map_sum]

@[simp] theorem boundary_reverse [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A)
    (v : V(G)) : o.reverse.boundary f v = -o.boundary f v := by
  let _ := Fintype.ofFinite E(G); classical simp [Orientation.boundary_eq_sum, neg_sub]

/-- The sum of `Orientation.boundary` over all vertices of a finite multigraph vanishes. -/
theorem sum_boundary_eq_zero [Fintype V(G)] [Finite E(G)] [AddCommGroup A] (o : G.Orientation)
    (f : E(G) → A) : ∑ v : V(G), o.boundary f v = 0 := by
  let _ := Fintype.ofFinite E(G); classical
  simp_rw [o.boundary_eq_sum, Finset.sum_sub_distrib, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun v e ↦ if o.head e = v then f e else 0),
    Finset.sum_comm (f := fun v e ↦ if o.tail e = v then f e else 0)]
  simp

/-- View an edge assignment `f : E(G) → A` as a `TauCeti.Assignment` on `o.Hom`. -/
def toAssignment (o : G.Orientation) (f : E(G) → A) : Assignment o.Hom A := fun _ _ a ↦ f a.edge

theorem toAssignment_def (o : G.Orientation) (f : E(G) → A) {x y : V(G)} (a : o.Hom x y) :
    o.toAssignment f a = f a.edge := (rfl)

@[simp, grind =] theorem toAssignment_apply (o : G.Orientation) (f : E(G) → A) {x y : V(G)}
    (a : o.Hom x y) : o.toAssignment f a = f a.edge := (rfl)

/-- Bridge between `Orientation.boundary` and `TauCeti.excessAt`. -/
theorem boundary_eq_excessAt [Fintype V(G)] [Finite E(G)] [AddCommGroup A] (o : G.Orientation)
    [∀ x y, Fintype (o.Hom x y)] (f : E(G) → A) (v : V(G)) :
    o.boundary f v = excessAt (o.toAssignment f) v := by
  let _ := Fintype.ofFinite E(G); classical
  rw [o.boundary_eq_sum, excessAt_def]; simp only [toAssignment_apply]; congr 1
  · rw [← Fintype.sum_sigma (f := fun p : Σ w : V(G), o.Hom w v ↦ f p.2.edge)]
    refine (Finset.sum_bij (fun (p : Σ w : V(G), o.Hom w v) _ ↦ p.2.edge)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.head_eq⟩)
      (fun ⟨_, ⟨_, ht₁, _⟩⟩ _ ⟨_, ⟨_, ht₂, _⟩⟩ _ h ↦ by dsimp at h; subst h ht₁ ht₂; rfl)
      (fun e he ↦ ⟨⟨o.tail e, ⟨e, rfl, (Finset.mem_filter.mp he).2⟩⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl).symm
  · rw [← Fintype.sum_sigma (f := fun p : Σ w : V(G), o.Hom v w ↦ f p.2.edge)]
    refine (Finset.sum_bij (fun (p : Σ w : V(G), o.Hom v w) _ ↦ p.2.edge)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.tail_eq⟩)
      (fun ⟨_, ⟨_, _, hh₁⟩⟩ _ ⟨_, ⟨_, _, hh₂⟩⟩ _ h ↦ by dsimp at h; subst h hh₁ hh₂; rfl)
      (fun e he ↦ ⟨⟨o.head e, ⟨e, (Finset.mem_filter.mp he).2, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl).symm

/-- Relative orientation sign between `o₁, o₂ : G.Orientation` on `e`: `1` if they share the same
tail, and `-1` otherwise. -/
noncomputable def relSign (o₁ o₂ : G.Orientation) (e : E(G)) : ℤ := by
  classical exact if o₁.tail e = o₂.tail e then 1 else -1

theorem relSign_def [DecidableEq V(G)] (o₁ o₂ : G.Orientation) (e : E(G)) :
    o₁.relSign o₂ e = if o₁.tail e = o₂.tail e then 1 else -1 := by
  classical simp only [relSign]; congr

@[simp, grind =] theorem relSign_self (o : G.Orientation) (e : E(G)) : o.relSign o e = 1 := by
  classical simp [relSign_def]

theorem relSign_comm (o₁ o₂ : G.Orientation) (e : E(G)) : o₁.relSign o₂ e = o₂.relSign o₁ e := by
  classical rw [relSign_def, relSign_def]; simp only [eq_comm]

theorem relSign_eq_one_or_neg_one (o₁ o₂ : G.Orientation) (e : E(G)) :
    o₁.relSign o₂ e = 1 ∨ o₁.relSign o₂ e = -1 := by
  classical rw [relSign_def]; split_ifs <;> simp

@[simp] theorem relSign_sq (o₁ o₂ : G.Orientation) (e : E(G)) : o₁.relSign o₂ e ^ 2 = 1 := by
  rcases o₁.relSign_eq_one_or_neg_one o₂ e with h | h <;> simp [h]

theorem relSign_mul_self (o₁ o₂ : G.Orientation) (e : E(G)) :
    o₁.relSign o₂ e * o₁.relSign o₂ e = 1 := by rw [← sq, relSign_sq]

theorem relSign_mul_relSign (o₁ o₂ o₃ : G.Orientation) (e : E(G)) :
    o₁.relSign o₂ e * o₂.relSign o₃ e = o₁.relSign o₃ e := by
  classical rw [relSign_def, relSign_def, relSign_def]
  rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ e with ⟨h12, _⟩ | ⟨h12t, _⟩ <;>
  rcases o₂.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₃ e with ⟨h23, _⟩ | ⟨_, h23h⟩
  · simp [h12, h23]
  · by_cases h : o₂.tail e = o₃.tail e <;> simp [h12, h]
  · rw [h23]; simp
  · have h13 : o₁.tail e = o₃.tail e := h12t.trans h23h
    by_cases h : o₁.tail e = o₂.tail e
    · simp [h, h.symm.trans h13]
    · have h23' : o₂.tail e ≠ o₃.tail e := fun heq ↦ h (h13.trans heq.symm)
      split_ifs; simp_all

theorem relSign_eq_one_of_isLoopAt (o₁ o₂ : G.Orientation) {e : E(G)} {v : α}
    (hl : G.IsLoopAt e.val v) : o₁.relSign o₂ e = 1 := by
  classical rw [relSign_def]
  have h1 : (o₁.tail e).val = v := (o₁.tail_inc e).eq_or_eq_of_isLink hl |>.elim id id
  have h2 : (o₂.tail e).val = v := (o₂.tail_inc e).eq_or_eq_of_isLink hl |>.elim id id
  simp [Subtype.ext (h1.trans h2.symm)]

/-- Transport an `A`-valued edge assignment from orientation `o₁` to orientation `o₂`. -/
noncomputable def transportFlow [AddCommGroup A] (o₁ o₂ : G.Orientation) (f : E(G) → A) :
    E(G) → A := fun e ↦ o₁.relSign o₂ e • f e

theorem transportFlow_def [AddCommGroup A] (o₁ o₂ : G.Orientation) (f : E(G) → A) (e : E(G)) :
    o₁.transportFlow o₂ f e = o₁.relSign o₂ e • f e := (rfl)

@[simp, grind =] theorem transportFlow_self [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) :
    o.transportFlow o f = f := funext fun e ↦ by simp [transportFlow_def]

@[simp] theorem transportFlow_trans [AddCommGroup A] (o₁ o₂ o₃ : G.Orientation) (f : E(G) → A) :
    o₂.transportFlow o₃ (o₁.transportFlow o₂ f) = o₁.transportFlow o₃ f :=
  funext fun e ↦ by
    rw [transportFlow_def, transportFlow_def, transportFlow_def, ← mul_zsmul, mul_comm,
      relSign_mul_relSign]

@[simp] theorem transportFlow_zero [AddCommGroup A] (o₁ o₂ : G.Orientation) :
    o₁.transportFlow o₂ (0 : E(G) → A) = 0 := funext fun e ↦ by simp [transportFlow_def, zsmul_zero]

@[simp] theorem transportFlow_add [AddCommGroup A] (o₁ o₂ : G.Orientation) (f g : E(G) → A) :
    o₁.transportFlow o₂ (f + g) = o₁.transportFlow o₂ f + o₁.transportFlow o₂ g :=
  funext fun e ↦ by simp [transportFlow_def, zsmul_add]

@[simp] theorem transportFlow_sub [AddCommGroup A] (o₁ o₂ : G.Orientation) (f g : E(G) → A) :
    o₁.transportFlow o₂ (f - g) = o₁.transportFlow o₂ f - o₁.transportFlow o₂ g :=
  funext fun e ↦ by simp [transportFlow_def, zsmul_sub]

@[simp] theorem transportFlow_neg [AddCommGroup A] (o₁ o₂ : G.Orientation) (f : E(G) → A) :
    o₁.transportFlow o₂ (-f) = -o₁.transportFlow o₂ f := funext fun e ↦ by simp [transportFlow_def]

@[simp] theorem transportFlow_zsmul [AddCommGroup A] (o₁ o₂ : G.Orientation) (n : ℤ)
    (f : E(G) → A) : o₁.transportFlow o₂ (n • f) = n • o₁.transportFlow o₂ f :=
  funext fun e ↦ by simp only [transportFlow_def, Pi.smul_apply, ← mul_zsmul, mul_comm]

@[simp] theorem transportFlow_ne_zero_iff [AddCommGroup A] (o₁ o₂ : G.Orientation) (f : E(G) → A)
    (e : E(G)) : o₁.transportFlow o₂ f e ≠ 0 ↔ f e ≠ 0 := by
  rw [transportFlow_def]; rcases o₁.relSign_eq_one_or_neg_one o₂ e with h | h <;> simp [h]

/-- Transporting an assignment between orientations preserves its boundary at every vertex. -/
@[simp] theorem boundary_transportFlow [Finite E(G)] [AddCommGroup A] (o₁ o₂ : G.Orientation)
    (f : E(G) → A) (v : V(G)) : o₂.boundary (o₁.transportFlow o₂ f) v = o₁.boundary f v := by
  let _ := Fintype.ofFinite E(G); classical
  rw [o₂.boundary_eq_sum, o₁.boundary_eq_sum]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [transportFlow_def, relSign_def]
  rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ e with ⟨ht, hh⟩ | ⟨hth, hht⟩
  · simp [ht, hh]
  · by_cases h : o₁.tail e = o₂.tail e
    · simp [h, head_eq_of_tail_eq h]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, neg_zsmul, one_zsmul, hth, hht]
      by_cases hv1 : o₂.tail e = v <;> by_cases hv2 : o₂.head e = v <;> simp [hv1, hv2]

/-- An edge assignment `f : E(G) → A` is an `A`-flow under `o` if its boundary vanishes. -/
def IsFlow [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) : Prop :=
  ∀ v : V(G), o.boundary f v = 0

theorem isFlow_def [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) :
    o.IsFlow f ↔ ∀ v : V(G), o.boundary f v = 0 := Iff.rfl

@[simp] theorem isFlow_zero [Finite E(G)] [AddCommGroup A] (o : G.Orientation) :
    o.IsFlow (0 : E(G) → A) := fun v ↦ o.boundary_zero v

theorem IsFlow.add [Finite E(G)] [AddCommGroup A] {o : G.Orientation} {f g : E(G) → A}
    (hf : o.IsFlow f) (hg : o.IsFlow g) : o.IsFlow (f + g) :=
  fun v ↦ by rw [o.boundary_add, hf v, hg v, add_zero]

theorem IsFlow.sub [Finite E(G)] [AddCommGroup A] {o : G.Orientation} {f g : E(G) → A}
    (hf : o.IsFlow f) (hg : o.IsFlow g) : o.IsFlow (f - g) :=
  fun v ↦ by rw [o.boundary_sub, hf v, hg v, sub_zero]

theorem IsFlow.neg [Finite E(G)] [AddCommGroup A] {o : G.Orientation} {f : E(G) → A}
    (hf : o.IsFlow f) : o.IsFlow (-f) := fun v ↦ by rw [o.boundary_neg, hf v, neg_zero]

theorem IsFlow.zsmul [Finite E(G)] [AddCommGroup A] {o : G.Orientation} {f : E(G) → A}
    (hf : o.IsFlow f) (n : ℤ) : o.IsFlow (n • f) :=
  fun v ↦ by rw [o.boundary_zsmul, hf v, zsmul_zero]

theorem IsFlow.map [Finite E(G)] [AddCommGroup A] [AddCommGroup B] {o : G.Orientation}
    {f : E(G) → A} (hf : o.IsFlow f) (φ : A →+ B) : o.IsFlow (φ ∘ f) :=
  fun v ↦ by rw [← o.map_boundary, hf v, map_zero]

@[simp] theorem isFlow_transportFlow_iff [Finite E(G)] [AddCommGroup A] (o₁ o₂ : G.Orientation)
    (f : E(G) → A) : o₂.IsFlow (o₁.transportFlow o₂ f) ↔ o₁.IsFlow f := by simp [isFlow_def]

/-- `f : E(G) → A` is a nowhere-zero `A`-flow under `o` if it is a flow nonzero on every edge. -/
def IsNowhereZeroFlow [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) : Prop :=
  o.IsFlow f ∧ ∀ e : E(G), f e ≠ 0

theorem isNowhereZeroFlow_def [Finite E(G)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) :
    o.IsNowhereZeroFlow f ↔ o.IsFlow f ∧ ∀ e : E(G), f e ≠ 0 := Iff.rfl

@[simp] theorem isNowhereZeroFlow_transportFlow_iff [Finite E(G)] [AddCommGroup A]
    (o₁ o₂ : G.Orientation) (f : E(G) → A) :
    o₂.IsNowhereZeroFlow (o₁.transportFlow o₂ f) ↔ o₁.IsNowhereZeroFlow f := by
  simp [isNowhereZeroFlow_def]

theorem IsNowhereZeroFlow.neg [Finite E(G)] [AddCommGroup A] {o : G.Orientation} {f : E(G) → A}
    (hf : o.IsNowhereZeroFlow f) : o.IsNowhereZeroFlow (-f) :=
  ⟨hf.1.neg, fun e ↦ neg_ne_zero.mpr (hf.2 e)⟩

/-! ### Outward Values, Kirchhoff Equation, and Balanced Pairs -/

/-- Outward value of `f : E(G) → A` at `v : V(G)` along `e : E(G)`: `f e` if `e` leaves `v`
(nonloop), `-f e` if `e` enters `v` (nonloop), and `0` for loops or non-incident edges. -/
noncomputable def outwardVal [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) (v : V(G))
    (e : E(G)) : A := by
  classical
  exact if o.tail e = v then (if o.head e = v then 0 else f e)
    else if o.head e = v then -f e else 0

theorem outwardVal_def [DecidableEq V(G)] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A)
    (v : V(G)) (e : E(G)) :
    o.outwardVal f v e =
      if o.tail e = v then (if o.head e = v then 0 else f e)
      else if o.head e = v then -f e else 0 := by classical simp only [outwardVal]; congr

theorem outwardVal_eq_of_tail [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) {v : V(G)}
    {e : E(G)} (ht : o.tail e = v) (hh : o.head e ≠ v) : o.outwardVal f v e = f e := by
  classical simp [outwardVal_def, ht, hh]

theorem outwardVal_eq_of_head [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) {v : V(G)}
    {e : E(G)} (ht : o.tail e ≠ v) (hh : o.head e = v) : o.outwardVal f v e = -f e := by
  classical simp [outwardVal_def, ht, hh]

theorem outwardVal_eq_zero_of_not_inc [AddCommGroup A] (o : G.Orientation) (f : E(G) → A)
    {v : V(G)} {e : E(G)} (h : ¬ G.Inc e.val v.val) : o.outwardVal f v e = 0 := by
  classical
  have ht : o.tail e ≠ v := fun heq ↦ h (heq ▸ o.tail_inc e)
  have hh : o.head e ≠ v := fun heq ↦ h (heq ▸ o.head_inc e)
  simp [outwardVal_def, ht, hh]

theorem outwardVal_eq_zero_of_isLoopAt [AddCommGroup A] (o : G.Orientation) (f : E(G) → A)
    {v : V(G)} {e : E(G)} (hl : G.IsLoopAt e.val v.val) : o.outwardVal f v e = 0 := by
  classical
  have ht : o.tail e = v := Subtype.ext ((o.tail_inc e).eq_or_eq_of_isLink hl |>.elim id id)
  have hh : o.head e = v := Subtype.ext ((o.head_inc e).eq_or_eq_of_isLink hl |>.elim id id)
  simp [outwardVal_def, ht, hh]

@[simp] theorem outwardVal_zero [AddCommGroup A] (o : G.Orientation) (v : V(G)) (e : E(G)) :
    o.outwardVal (0 : E(G) → A) v e = 0 := by classical simp [outwardVal_def]

@[simp] theorem outwardVal_add [AddCommGroup A] (o : G.Orientation) (f g : E(G) → A) (v : V(G))
    (e : E(G)) : o.outwardVal (f + g) v e = o.outwardVal f v e + o.outwardVal g v e := by
  classical simp only [outwardVal_def, Pi.add_apply]; split_ifs <;> abel

@[simp] theorem outwardVal_sub [AddCommGroup A] (o : G.Orientation) (f g : E(G) → A) (v : V(G))
    (e : E(G)) : o.outwardVal (f - g) v e = o.outwardVal f v e - o.outwardVal g v e := by
  classical simp only [outwardVal_def, Pi.sub_apply]; split_ifs <;> abel

@[simp] theorem outwardVal_neg [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) (v : V(G))
    (e : E(G)) : o.outwardVal (-f) v e = -o.outwardVal f v e := by
  classical simp only [outwardVal_def, Pi.neg_apply]; split_ifs <;> simp

@[simp] theorem outwardVal_zsmul [AddCommGroup A] (o : G.Orientation) (n : ℤ) (f : E(G) → A)
    (v : V(G)) (e : E(G)) : o.outwardVal (n • f) v e = n • o.outwardVal f v e := by
  classical simp only [outwardVal_def, Pi.smul_apply]; split_ifs <;> simp [zsmul_zero]

/-- For a loopless graph and an edge incident to `v`, the outward value is nonzero iff `f e ≠ 0`. -/
theorem outwardVal_ne_zero_iff [G.Loopless] [AddCommGroup A] (o : G.Orientation) (f : E(G) → A)
    {v : V(G)} {e : E(G)} (hinc : G.Inc e.val v.val) : o.outwardVal f v e ≠ 0 ↔ f e ≠ 0 := by
  have hne : o.tail e ≠ o.head e := fun h ↦
    G.not_isLoopAt e.val (o.tail e).val ((o.tail_eq_head_iff_isLoopAt e).mp h)
  rcases hinc.eq_or_eq_of_isLink (o.isLink e) with h | h
  · have ht : o.tail e = v := Subtype.ext h.symm
    rw [o.outwardVal_eq_of_tail f ht fun hh ↦ hne (ht.trans hh.symm)]
  · have hh : o.head e = v := Subtype.ext h.symm
    rw [o.outwardVal_eq_of_head f (fun ht ↦ hne (ht.trans hh.symm)) hh, neg_ne_zero]

/-- Outward values are invariant under transporting a flow to another orientation. -/
@[simp] theorem outwardVal_transportFlow [AddCommGroup A] (o₁ o₂ : G.Orientation) (f : E(G) → A)
    (v : V(G)) (e : E(G)) : o₂.outwardVal (o₁.transportFlow o₂ f) v e = o₁.outwardVal f v e := by
  classical
  rw [outwardVal_def, outwardVal_def, transportFlow_def, relSign_def]
  rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ e with ⟨ht, hh⟩ | ⟨hth, hht⟩
  · simp [ht, hh]
  · by_cases h : o₁.tail e = o₂.tail e
    · simp [h, head_eq_of_tail_eq h]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, neg_zsmul, one_zsmul, hth, hht]
      by_cases hv1 : o₂.tail e = v <;> by_cases hv2 : o₂.head e = v <;> simp [hv1, hv2]

/-- **Kirchhoff equation**: summing outward values over all edges gives minus the boundary. -/
theorem sum_outwardVal_eq_neg_boundary [Fintype E(G)] [AddCommGroup A] (o : G.Orientation)
    (f : E(G) → A) (v : V(G)) : ∑ e : E(G), o.outwardVal f v e = -o.boundary f v := by
  classical
  rw [o.boundary_eq_sum, neg_sub, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [outwardVal_def]; by_cases ht : o.tail e = v <;> by_cases hh : o.head e = v <;> simp [ht, hh]

/-- Kirchhoff characterization of flows on a finite-edge multigraph via incident outward sums. -/
theorem isFlow_iff_sum_outwardVal_inc_eq_zero [Fintype E(G)] [AddCommGroup A] (o : G.Orientation)
    (f : E(G) → A) :
    o.IsFlow f ↔ ∀ v : V(G),
      by classical exact ∑ e : E(G) with G.Inc e.val v.val, o.outwardVal f v e = 0 := by
  classical
  have hsum (v : V(G)) :
      (∑ e : E(G) with G.Inc e.val v.val, o.outwardVal f v e) = ∑ e : E(G), o.outwardVal f v e := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with h
    · rfl
    · exact (o.outwardVal_eq_zero_of_not_inc f h).symm
  simp only [isFlow_def, hsum, o.sum_outwardVal_eq_neg_boundary, neg_eq_zero]

/-- Two distinct edges `e₁, e₂` incident at `v` form a balanced pair for `f` at `v` if their
outward values sum to `0`. -/
def IsBalancedPairAt [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) (v : V(G))
    (e₁ e₂ : E(G)) : Prop :=
  G.Inc e₁.val v.val ∧ G.Inc e₂.val v.val ∧ e₁ ≠ e₂ ∧ o.outwardVal f v e₁ + o.outwardVal f v e₂ = 0

theorem isBalancedPairAt_def [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) (v : V(G))
    (e₁ e₂ : E(G)) :
    o.IsBalancedPairAt f v e₁ e₂ ↔
      G.Inc e₁.val v.val ∧ G.Inc e₂.val v.val ∧ e₁ ≠ e₂ ∧
        o.outwardVal f v e₁ + o.outwardVal f v e₂ = 0 := Iff.rfl

theorem IsBalancedPairAt.symm [AddCommGroup A] {o : G.Orientation} {f : E(G) → A} {v : V(G)}
    {e₁ e₂ : E(G)} (h : o.IsBalancedPairAt f v e₁ e₂) : o.IsBalancedPairAt f v e₂ e₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [add_comm]; exact h.2.2.2⟩

@[simp] theorem isBalancedPairAt_transportFlow_iff [AddCommGroup A] (o₁ o₂ : G.Orientation)
    (f : E(G) → A) (v : V(G)) (e₁ e₂ : E(G)) :
    o₂.IsBalancedPairAt (o₁.transportFlow o₂ f) v e₁ e₂ ↔ o₁.IsBalancedPairAt f v e₁ e₂ := by
  simp [isBalancedPairAt_def]

/-- `f` has a balanced pair if some vertex admits a balanced incident pair of edges. -/
def HasBalancedPair [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) : Prop :=
  ∃ (v : V(G)) (e₁ e₂ : E(G)), o.IsBalancedPairAt f v e₁ e₂

theorem hasBalancedPair_def [AddCommGroup A] (o : G.Orientation) (f : E(G) → A) :
    o.HasBalancedPair f ↔ ∃ (v : V(G)) (e₁ e₂ : E(G)), o.IsBalancedPairAt f v e₁ e₂ := Iff.rfl

@[simp] theorem hasBalancedPair_transportFlow_iff [AddCommGroup A] (o₁ o₂ : G.Orientation)
    (f : E(G) → A) : o₂.HasBalancedPair (o₁.transportFlow o₂ f) ↔ o₁.HasBalancedPair f := by
  simp [hasBalancedPair_def]

end Orientation

end BoundaryAndFlow

/-! ### Directed Cycles and Signed Cycle Indicator Flows -/

section DirectedCycles

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A directed cycle in `G`: a based cycle `walk : G.Walk base base` with direction flag `rev`. -/
structure DirectedCycle (G : Graph α β) where
  /-- Base vertex of the cycle. -/
  base : α
  /-- Membership of the base vertex in `V(G)`. -/
  base_mem : base ∈ V(G)
  /-- Underlying closed cycle walk. -/
  walk : G.Walk base base
  /-- Proof that `walk` is a cycle. -/
  isCycle : walk.IsCycle
  /-- Reversal flag (`false` for forward traversal, `true` for reverse traversal). -/
  rev : Bool := false

namespace DirectedCycle

/-- Reverse the traversal direction of a directed cycle. -/
def reverse (Q : G.DirectedCycle) : G.DirectedCycle := { Q with rev := !Q.rev }

theorem reverse_def (Q : G.DirectedCycle) : Q.reverse = { Q with rev := !Q.rev } := (rfl)

@[simp] theorem reverse_reverse (Q : G.DirectedCycle) : Q.reverse.reverse = Q := by
  cases Q; simp [reverse]

@[simp] theorem reverse_edges (Q : G.DirectedCycle) : Q.reverse.walk.edges = Q.walk.edges := (rfl)

/-- Single-edge directed cycle formed by a loop `G.IsLoopAt e v`. -/
def ofIsLoopAt {e : β} {v : α} (h : G.IsLoopAt e v) (rev : Bool := false) : G.DirectedCycle where
  base := v
  base_mem := h.vertex_mem
  walk := h.toWalk
  isCycle := h.isCycle_toWalk
  rev := rev

@[simp] theorem ofIsLoopAt_edges {e : β} {v : α} (h : G.IsLoopAt e v) (rev : Bool := false) :
    (ofIsLoopAt h rev).walk.edges = [e] := h.edges_toWalk

end DirectedCycle

namespace Orientation

/-- Signed edge indicator of `p : G.Walk x y` relative to `o`: each step traversing `e` from
`o.tail e` adds `1`, and each reverse step adds `-1` (a loop step adds `1`). -/
noncomputable def walkIndicator (o : G.Orientation) : {x y : α} → G.Walk x y → E(G) → ℤ
  | _, _, .nil, _ => 0
  | x, _, .cons e h p, e' => by
    classical
    exact (if e' = ⟨e, h.edge_mem⟩ then
        (if (o.tail ⟨e, h.edge_mem⟩).val = x then 1 else -1) else 0) +
      o.walkIndicator p e'

@[simp] theorem walkIndicator_nil (o : G.Orientation) (x : α) (e : E(G)) :
    o.walkIndicator (.nil : G.Walk x x) e = 0 := (rfl)

theorem walkIndicator_cons (o : G.Orientation) {x y z : α} (e : β) (h : G.IsLink e x y)
    (p : G.Walk y z) (e' : E(G)) :
    o.walkIndicator (.cons e h p) e' =
      (by classical
        exact if e' = ⟨e, h.edge_mem⟩ then
          (if (o.tail ⟨e, h.edge_mem⟩).val = x then 1 else -1) else 0) +
      o.walkIndicator p e' := (rfl)

theorem walkIndicator_eq_zero_of_notMem (o : G.Orientation) {x y : α} {p : G.Walk x y}
    {e : E(G)} (he : e.val ∉ p.edges) : o.walkIndicator p e = 0 := by
  classical induction p with
  | nil => rfl
  | cons f hf p ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    have hne : e ≠ ⟨f, hf.edge_mem⟩ := fun h ↦ he.1 (congrArg Subtype.val h)
    rw [walkIndicator_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]; exact ih he.2

theorem walkIndicator_append (o : G.Orientation) {x y z : α} (p : G.Walk x y) (q : G.Walk y z)
    (e : E(G)) : o.walkIndicator (p.append q) e = o.walkIndicator p e + o.walkIndicator q e := by
  classical induction p with
  | nil => simp
  | cons f hf p ih => rw [Walk.cons_append, walkIndicator_cons, walkIndicator_cons, ih, add_assoc]

theorem walkIndicator_eq_one_or_neg_one_of_isTrail (o : G.Orientation) {x y : α}
    {p : G.Walk x y} (hp : p.IsTrail) {e : E(G)} (he : e.val ∈ p.edges) :
    o.walkIndicator p e = 1 ∨ o.walkIndicator p e = -1 := by
  classical induction p with
  | nil => simp at he
  | cons f hf p ih =>
    rw [Walk.isTrail_cons] at hp; rw [Walk.edges_cons, List.mem_cons] at he
    rw [walkIndicator_cons]
    rcases he with hval | hmem
    · have heq : e = ⟨f, hf.edge_mem⟩ := Subtype.ext hval
      rw [o.walkIndicator_eq_zero_of_notMem (hval ▸ hp.2), add_zero, heq]
      simp only [↓reduceIte]; split_ifs <;> simp
    · have hne : e ≠ ⟨f, hf.edge_mem⟩ := fun h ↦ hp.2 (by subst h; exact hmem)
      simp only [hne, ↓reduceIte, zero_add]; exact ih hp.1 hmem

/-- Boundary of `o.walkIndicator p` at `v`: `+1` at `y`, `-1` at `x`, `0` elsewhere. -/
theorem boundary_walkIndicator [Finite E(G)] (o : G.Orientation) {x y : α} (p : G.Walk x y)
    (v : V(G)) :
    o.boundary (o.walkIndicator p) v =
      (by classical exact (if v.val = y then (1 : ℤ) else 0) - (if v.val = x then 1 else 0)) := by
  let _ := Fintype.ofFinite E(G); classical
  induction p with
  | @nil a =>
    have h0 : o.walkIndicator (.nil : G.Walk a a) = 0 := funext fun e ↦ walkIndicator_nil o a e
    rw [h0, o.boundary_zero, sub_self]
  | @cons x y z f hf p ih =>
    set e₀ : E(G) := ⟨f, hf.edge_mem⟩
    have hsplit : o.walkIndicator (.cons f hf p) =
        (fun e' ↦ if e' = e₀ then (if (o.tail e₀).val = x then (1 : ℤ) else -1) else 0) +
        o.walkIndicator p := funext fun _ ↦ rfl
    rw [hsplit, o.boundary_add, ih]
    have hstep :
        o.boundary (fun e' ↦ if e' = e₀ then (if (o.tail e₀).val =
          x then (1 : ℤ) else -1) else 0) v =
          (if v.val = y then (1 : ℤ) else 0) - (if v.val = x then 1 else 0) := by
      rw [o.boundary_eq_sum, Finset.sum_filter, Finset.sum_filter]
      have h1 : (∑ e' : E(G), if o.head e' = v then
          (if e' = e₀ then (if (o.tail e₀).val = x then (1 : ℤ) else -1) else 0) else 0) =
          if o.head e₀ = v then (if (o.tail e₀).val = x then (1 : ℤ) else -1) else 0 := by
        rw [Finset.sum_eq_single e₀ (fun _ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]
      have h2 : (∑ e' : E(G), if o.tail e' = v then
          (if e' = e₀ then (if (o.tail e₀).val = x then (1 : ℤ) else -1) else 0) else 0) =
          if o.tail e₀ = v then (if (o.tail e₀).val = x then (1 : ℤ) else -1) else 0 := by
        rw [Finset.sum_eq_single e₀ (fun _ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp only [↓reduceIte]
      rw [h1, h2]
      rcases (o.isLink e₀).eq_and_eq_or_eq_and_eq hf with ⟨htx, hhy⟩ | ⟨hty, hhx⟩
      · have hht : o.head e₀ = v ↔ v.val = y := by rw [Subtype.ext_iff, hhy, eq_comm]
        have htt : o.tail e₀ = v ↔ v.val = x := by rw [Subtype.ext_iff, htx, eq_comm]
        simp only [htx, ↓reduceIte, hht, htt]
      · by_cases hxy : x = y
        · subst hxy
          have hht : o.head e₀ = v ↔ v.val = x := by rw [Subtype.ext_iff, hhx, eq_comm]
          have htt : o.tail e₀ = v ↔ v.val = x := by rw [Subtype.ext_iff, hty, eq_comm]
          simp [hty, hht, htt]
        · have hne : (o.tail e₀).val ≠ x := fun h ↦ hxy (h.symm.trans hty)
          have hht : o.head e₀ = v ↔ v.val = x := by rw [Subtype.ext_iff, hhx, eq_comm]
          have htt : o.tail e₀ = v ↔ v.val = y := by rw [Subtype.ext_iff, hty, eq_comm]
          simp only [hne, ↓reduceIte, hht, htt]
          by_cases hvx : v.val = x <;> by_cases hvy : v.val = y <;>
            simp [hvx, hvy, hxy, Ne.symm hxy]
    rw [hstep]; abel

theorem walkIndicator_eq_transportFlow (o₁ o₂ : G.Orientation) {x y : α} (p : G.Walk x y)
    (e : E(G)) : o₂.walkIndicator p e = o₁.transportFlow o₂ (o₁.walkIndicator p) e := by
  classical induction p with
  | nil => simp [transportFlow_def]
  | @cons x y z f hf p ih =>
    rw [walkIndicator_cons, transportFlow_def, walkIndicator_cons, zsmul_add,
      ← transportFlow_def, ih]
    congr 1; by_cases he : e = ⟨f, hf.edge_mem⟩
    · subst he; simp only [↓reduceIte, relSign_def, zsmul_eq_mul]
      rcases o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₂ ⟨f, hf.edge_mem⟩ with
          ⟨ht, _⟩ | ⟨_, hht⟩
      · simp [ht]
      · by_cases h : o₁.tail ⟨f, hf.edge_mem⟩ = o₂.tail ⟨f, hf.edge_mem⟩
        · simp [h]
        · have hne_th : (o₁.tail ⟨f, hf.edge_mem⟩).val ≠ (o₁.head ⟨f, hf.edge_mem⟩).val := fun heq ↦
            h (Subtype.ext (heq.trans (congrArg Subtype.val hht)))
          rcases (o₁.isLink ⟨f, hf.edge_mem⟩).eq_and_eq_or_eq_and_eq hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h2' : (o₂.tail ⟨f, hf.edge_mem⟩).val = y :=
            (congrArg Subtype.val hht).symm.trans h2
            simp [h, h1, h2', show y ≠ x from fun hyx ↦ hne_th (h1.trans (hyx.symm.trans h2.symm))]
          · have h2' : (o₂.tail ⟨f, hf.edge_mem⟩).val = x :=
            (congrArg Subtype.val hht).symm.trans h2
            simp [h, h1, h2', show y ≠ x from fun hyx ↦ hne_th (h1.trans (hyx.trans h2.symm))]
    · simp [he]

private theorem outwardVal_walkIndicator_of_append [G.Loopless] (o : G.Orientation) {u w x y : α}
    {p₁ : G.Walk u x} {p₂ : G.Walk y w} {f : β} (hf : G.IsLink f x y)
    (htrail : (p₁.append (.cons f hf p₂)).IsTrail) (v : V(G)) :
    o.outwardVal (o.walkIndicator (p₁.append (.cons f hf p₂))) v ⟨f, hf.edge_mem⟩ =
      (by classical exact if v.val = x then 1 else if v.val = y then -1 else 0) := by
  classical
  set e₀ : E(G) := ⟨f, hf.edge_mem⟩
  have he_nodup : (p₁.edges ++ f :: p₂.edges).Nodup := by
    simpa [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons] using htrail
  have hf1 : f ∉ p₁.edges := fun h ↦
    (List.nodup_append.mp he_nodup).2.2 f h f List.mem_cons_self rfl
  have hf2 : f ∉ p₂.edges := (List.nodup_cons.mp (List.nodup_append.mp he_nodup).2.1).1
  have hval : o.walkIndicator (p₁.append (.cons f hf p₂)) e₀ =
      if (o.tail e₀).val = x then 1 else -1 := by
    rw [o.walkIndicator_append, o.walkIndicator_eq_zero_of_notMem hf1, zero_add,
      o.walkIndicator_cons, o.walkIndicator_eq_zero_of_notMem hf2, add_zero]; simp [e₀]
  have hxy : x ≠ y := hf.ne
  rw [outwardVal_def, hval]
  rcases (o.isLink e₀).eq_and_eq_or_eq_and_eq hf with ⟨htx, hhy⟩ | ⟨hty, hhx⟩
  · have ht : o.tail e₀ = v ↔ v.val = x := by rw [Subtype.ext_iff, htx, eq_comm]
    have hh : o.head e₀ = v ↔ v.val = y := by rw [Subtype.ext_iff, hhy, eq_comm]
    simp only [htx, ↓reduceIte, ht, hh]
    by_cases hvx : v.val = x <;> by_cases hvy : v.val = y <;> simp [hvx, hvy, hxy, Ne.symm hxy]
  · have hne : (o.tail e₀).val ≠ x := fun h ↦ hxy (h.symm.trans hty)
    have ht : o.tail e₀ = v ↔ v.val = y := by rw [Subtype.ext_iff, hty, eq_comm]
    have hh : o.head e₀ = v ↔ v.val = x := by rw [Subtype.ext_iff, hhx, eq_comm]
    simp only [hne, ↓reduceIte, ht, hh]
    by_cases hvx : v.val = x <;> by_cases hvy : v.val = y <;> simp [hvx, hvy, hxy, Ne.symm hxy]

end Orientation

namespace DirectedCycle

/-- Signed cycle indicator flow $\chi_Q : E(G) \to \mathbb{Z}$ of `Q` relative to `o`. -/
noncomputable def indicator (Q : G.DirectedCycle) (o : G.Orientation) : E(G) → ℤ :=
  fun e ↦ (if Q.rev then -1 else 1) * o.walkIndicator Q.walk e

theorem indicator_def (Q : G.DirectedCycle) (o : G.Orientation) (e : E(G)) :
    Q.indicator o e = (if Q.rev then -1 else 1) * o.walkIndicator Q.walk e := (rfl)

@[simp] theorem indicator_reverse (Q : G.DirectedCycle) (o : G.Orientation) :
    Q.reverse.indicator o = -Q.indicator o :=
  funext fun e ↦ by cases h : Q.rev <;> simp [indicator_def, reverse, h]

theorem indicator_eq_zero_of_notMem (Q : G.DirectedCycle) (o : G.Orientation) {e : E(G)}
    (he : e.val ∉ Q.walk.edges) : Q.indicator o e = 0 := by
  rw [indicator_def, o.walkIndicator_eq_zero_of_notMem he, mul_zero]

theorem indicator_eq_one_or_neg_one (Q : G.DirectedCycle) (o : G.Orientation) {e : E(G)}
    (he : e.val ∈ Q.walk.edges) : Q.indicator o e = 1 ∨ Q.indicator o e = -1 := by
  rw [indicator_def]
  rcases o.walkIndicator_eq_one_or_neg_one_of_isTrail Q.isCycle.isTrail he with h | h <;>
    cases Q.rev <;> simp [h]

@[simp] theorem indicator_ne_zero_iff (Q : G.DirectedCycle) (o : G.Orientation) (e : E(G)) :
    Q.indicator o e ≠ 0 ↔ e.val ∈ Q.walk.edges :=
  ⟨fun hne ↦ by by_contra hnot; exact hne (Q.indicator_eq_zero_of_notMem o hnot),
    fun hmem ↦ by rcases Q.indicator_eq_one_or_neg_one o hmem with h | h <;> simp [h]⟩

theorem indicator_mem_sign (Q : G.DirectedCycle) (o : G.Orientation) (e : E(G)) :
    Q.indicator o e = -1 ∨ Q.indicator o e = 0 ∨ Q.indicator o e = 1 := by
  by_cases he : e.val ∈ Q.walk.edges
  · rcases Q.indicator_eq_one_or_neg_one o he with h | h <;> simp [h]
  · exact .inr (.inl (Q.indicator_eq_zero_of_notMem o he))

/-- The signed cycle indicator $\chi_Q$ is an integral flow (circulation). -/
theorem isFlow_indicator [Finite E(G)] (Q : G.DirectedCycle) (o : G.Orientation) :
    o.IsFlow (Q.indicator o) := fun v ↦ by
  have hfn : Q.indicator o = (if Q.rev then (-1 : ℤ) else 1) • o.walkIndicator Q.walk :=
    funext fun e ↦ by simp [indicator_def]
  rw [hfn, o.boundary_zsmul, o.boundary_walkIndicator]; simp

@[simp] theorem indicator_transportFlow (Q : G.DirectedCycle) (o₁ o₂ : G.Orientation) :
    o₁.transportFlow o₂ (Q.indicator o₁) = Q.indicator o₂ := funext fun e ↦ by
  rw [Orientation.transportFlow_def, indicator_def, indicator_def,
    o₁.walkIndicator_eq_transportFlow o₂ Q.walk e, Orientation.transportFlow_def]
  simp only [zsmul_eq_mul]; ring

@[simp] theorem indicator_ofIsLoopAt_self {e : β} {v : α} (h : G.IsLoopAt e v) (rev : Bool)
    (o : G.Orientation) :
    (ofIsLoopAt h rev).indicator o ⟨e, h.edge_mem⟩ = if rev then -1 else 1 := by
  classical
  have ht : (o.tail ⟨e, h.edge_mem⟩).val = v :=
    (o.tail_inc ⟨e, h.edge_mem⟩).eq_or_eq_of_isLink h |>.elim id id
  have hlink : G.IsLink e v v := h
  have hw : o.walkIndicator (ofIsLoopAt h rev).walk ⟨e, h.edge_mem⟩ = 1 := by
    change o.walkIndicator hlink.toWalk ⟨e, h.edge_mem⟩ = 1
    rw [IsLink.toWalk_eq_cons, Orientation.walkIndicator_cons, Orientation.walkIndicator_nil,
      add_zero]; simp [ht]
  rw [indicator_def, hw, mul_one]; rfl

theorem indicator_ofIsLoopAt_of_ne {e : β} {v : α} (h : G.IsLoopAt e v) (rev : Bool)
    (o : G.Orientation) {e' : E(G)} (hne : e'.val ≠ e) :
    (ofIsLoopAt h rev).indicator o e' = 0 := by
  apply indicator_eq_zero_of_notMem; simp [ofIsLoopAt_edges, hne]

private theorem rotate_cycle_to_vertex [DecidableEq α] {u v : α} {c : G.Walk u u}
    (hc : c.IsCycle) (hv : v ∈ c.support) :
    let c' : G.Walk v v := (c.dropUntil v hv).append (c.takeUntil v hv)
    c'.IsCycle ∧ (∀ e, e ∈ c'.edges ↔ e ∈ c.edges) ∧
      ∀ (o : G.Orientation) (e : E(G)), o.walkIndicator c' e = o.walkIndicator c e := by
  intro c'; have hsplit := c.takeUntil_append_dropUntil hv
  have hedges_perm : c'.edges.Perm c.edges := by
    have h1 := congrArg Walk.edges hsplit; rw [Walk.edges_append] at h1 ⊢
    exact List.perm_append_comm.trans (h1 ▸ List.Perm.refl _)
  have hsupp_perm : c'.support.tail.Perm c.support.tail := by
    have h1 := congrArg Walk.support hsplit; rw [Walk.support_append] at h1
    obtain ⟨_, _, htu⟩ := List.exists_cons_of_ne_nil (Walk.support_ne_nil (c.takeUntil v hv))
    obtain ⟨_, _, hdu⟩ := List.exists_cons_of_ne_nil (Walk.support_ne_nil (c.dropUntil v hv))
    rw [Walk.support_append, ← h1, htu, hdu]; simp only [List.tail_cons, List.cons_append]
    exact List.perm_append_comm
  have hc'_ne : c' ≠ .nil := fun hnil ↦ by
    have hlen := hedges_perm.length_eq
    rw [hnil, Walk.edges_nil, List.length_nil, Walk.length_edges] at hlen
    exact hc.not_nil (Walk.length_eq_zero_iff.mp hlen.symm)
  refine ⟨(Walk.isCycle_def c').mpr ⟨hc'_ne,
    hedges_perm.nodup_iff.mpr ((Walk.isCycle_def c).mp hc).2.1,
    hsupp_perm.nodup_iff.mpr ((Walk.isCycle_def c).mp hc).2.2⟩,
    fun _ ↦ hedges_perm.mem_iff, fun o e ↦ ?_⟩
  rw [Orientation.walkIndicator_append, add_comm, ← Orientation.walkIndicator_append, hsplit]

/-- **Cycle ends at a vertex**: for a loopless multigraph `G`, a directed cycle `Q`, and any vertex
`v` on `Q`, there exist two distinct edges `e₁, e₂` of `Q` incident to `v` with outward indicator
values `-1` and `+1` respectively, and every other edge of `G` has outward indicator value `0`. -/
theorem exists_ends_at_vertex [G.Loopless] (Q : G.DirectedCycle) (o : G.Orientation) (v : V(G))
    (hv : v.val ∈ Q.walk.support) :
    ∃ e₁ e₂ : E(G), e₁ ≠ e₂ ∧ e₁.val ∈ Q.walk.edges ∧ e₂.val ∈ Q.walk.edges ∧
      G.Inc e₁.val v.val ∧ G.Inc e₂.val v.val ∧
      o.outwardVal (Q.indicator o) v e₁ = -1 ∧ o.outwardVal (Q.indicator o) v e₂ = 1 ∧
      (∀ e : E(G), e ≠ e₁ → e ≠ e₂ → o.outwardVal (Q.indicator o) v e = 0) ∧
      (∀ e : E(G), e.val ∈ Q.walk.edges → G.Inc e.val v.val → e = e₁ ∨ e = e₂) := by
  classical
  obtain ⟨hc'_cyc, hc'_edges, hc'_ind⟩ := rotate_cycle_to_vertex Q.isCycle hv
  set c' : G.Walk v.val v.val := (Q.walk.dropUntil v.val hv).append (Q.walk.takeUntil v.val hv)
  cases hc'eq : c' with
  | nil => exact absurd hc'eq hc'_cyc.ne_nil
  | @cons _ w _ f₂ hf₂ p =>
    rw [hc'eq] at hc'_cyc hc'_edges hc'_ind
    have ⟨hp_path, hf₂_not_p⟩ := (Walk.cons_isCycle_iff f₂ hf₂ p).mp hc'_cyc
    cases hrev : p.reverse with
    | nil =>
      have hlen0 : p.length = 0 := by rw [← Walk.length_reverse, hrev, Walk.length_nil]
      exact absurd (Walk.eq_of_length_eq_zero hlen0) hf₂.ne.symm
    | @cons _ z _ f₁ hf₁ q =>
      have hp_eq : p = q.reverse.append hf₁.symm.toWalk := by
        have := congrArg Walk.reverse hrev; rwa [Walk.reverse_reverse, Walk.reverse_cons] at this
      have hc'_decomp : Walk.cons f₂ hf₂ p =
          (Walk.cons f₂ hf₂ q.reverse).append (Walk.cons f₁ hf₁.symm .nil) := by
        rw [hp_eq, Walk.cons_append, IsLink.toWalk_eq_cons]
      let e₁ : E(G) := ⟨f₁, hf₁.edge_mem⟩; let e₂ : E(G) := ⟨f₂, hf₂.edge_mem⟩
      have he₁_mem : f₁ ∈ (Walk.cons f₂ hf₂ p).edges := by
        rw [hc'_decomp, Walk.edges_append, Walk.edges_cons]; simp
      have he₂_mem : f₂ ∈ (Walk.cons f₂ hf₂ p).edges := by simp
      have he₁₂ : e₁ ≠ e₂ := fun heq ↦ by
        have hf12 : f₁ = f₂ := congrArg Subtype.val heq
        have hf1_p : f₁ ∈ p.edges := by rw [hp_eq, Walk.edges_append, IsLink.edges_toWalk]; simp
        exact hf₂_not_p (hf12 ▸ hf1_p)
      have hv_out₂ : o.outwardVal (o.walkIndicator (.cons f₂ hf₂ p)) v e₂ = 1 := by
        simpa [e₂] using o.outwardVal_walkIndicator_of_append (p₁ := .nil) (p₂ := p) hf₂
          (by simpa using hc'_cyc.isTrail) v
      have hv_out₁ : o.outwardVal (o.walkIndicator (.cons f₂ hf₂ p)) v e₁ = -1 := by
        simpa [e₁, ← hc'_decomp, hf₁.ne] using o.outwardVal_walkIndicator_of_append
          (p₁ := .cons f₂ hf₂ q.reverse) (p₂ := .nil) hf₁.symm
          (by simpa [← hc'_decomp] using hc'_cyc.isTrail) v
      have hv_not_q : v.val ∉ q.reverse.support := by
        have hnodup : (q.reverse.support ++ [v.val]).Nodup := by
          simpa [hp_eq, Walk.support_append, IsLink.support_toWalk] using hp_path.support_nodup
        exact fun hm ↦ (List.nodup_append.mp hnodup).2.2 v.val hm v.val List.mem_cons_self rfl
      have hother : ∀ e : E(G), e.val ∈ (Walk.cons f₂ hf₂ p).edges → e ≠ e₁ → e ≠ e₂ →
          ¬ G.Inc e.val v.val := fun e he_mem hne1 hne2 hinc ↦ by
        rw [hc'_decomp, Walk.edges_append, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil,
          List.mem_append, List.mem_cons, List.mem_singleton] at he_mem
        rcases he_mem with (rfl | heq) | rfl
        · exact hne2 (Subtype.ext rfl)
        · obtain ⟨_, hu'⟩ := hinc
          exact hv_not_q (q.reverse.mem_support_of_isLink_of_mem_edges hu' heq)
        · exact hne1 (Subtype.ext rfl)
      have hout_ind (e : E(G)) : o.outwardVal (Q.indicator o) v e =
          (if Q.rev then (-1 : ℤ) else 1) *
            o.outwardVal (o.walkIndicator (.cons f₂ hf₂ p)) v e := by
        have hfn : Q.indicator o = (if Q.rev then (-1 : ℤ) else 1) • o.walkIndicator Q.walk :=
          funext fun _ ↦ by simp [indicator_def]
        rw [hfn, o.outwardVal_zsmul]; simp only [Orientation.outwardVal_def, ← hc'_ind]; rfl
      have hzero : ∀ e : E(G), e ≠ e₁ → e ≠ e₂ → o.outwardVal (Q.indicator o) v e = 0 :=
        fun e hne1 hne2 ↦ by
          by_cases he : e.val ∈ Q.walk.edges
          · exact o.outwardVal_eq_zero_of_not_inc _ (hother e ((hc'_edges e.val).mpr he) hne1 hne2)
          · simp only [Orientation.outwardVal_def, Q.indicator_eq_zero_of_notMem o he,
              neg_zero, ite_self]
      have huniq : ∀ e : E(G), e.val ∈ Q.walk.edges → G.Inc e.val v.val → e = e₁ ∨ e = e₂ :=
        fun e he hinc ↦ by
          by_contra hnot; push Not at hnot
          exact hother e ((hc'_edges e.val).mpr he) hnot.1 hnot.2 hinc
      cases hrevQ : Q.rev
      · refine ⟨e₁, e₂, he₁₂, (hc'_edges f₁).mp he₁_mem, (hc'_edges f₂).mp he₂_mem,
          hf₁.inc_left, hf₂.inc_left, ?_, ?_, hzero, huniq⟩ <;>
          simp [hout_ind, hrevQ, hv_out₁, hv_out₂]
      · refine ⟨e₂, e₁, he₁₂.symm, (hc'_edges f₂).mp he₂_mem, (hc'_edges f₁).mp he₁_mem,
          hf₂.inc_left, hf₁.inc_left, ?_, ?_, fun e h1 h2 ↦ hzero e h2 h1,
          fun e he hinc ↦ (huniq e he hinc).symm⟩ <;>
          simp [hout_ind, hrevQ, hv_out₁, hv_out₂]

end DirectedCycle

end DirectedCycles

end Graph
