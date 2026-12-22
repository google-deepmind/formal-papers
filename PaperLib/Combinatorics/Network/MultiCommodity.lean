/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.Potential
public import PaperLib.Optimization.Combinatorial.MinPlusClosure
public import TauCeti.Combinatorics.Network.Decomposition

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Quiver.BoundedPaths

/-!
# Multi-Commodity Flows, Path–Arc Equivalence, and Shortest-Path Completion

This module develops multi-commodity flow infrastructure on explicit arrow families
(`TauCeti.Assignment`, `TauCeti.ArrowWalk`), connecting simple directed paths, vertex inflow and
outflow calculus, multi-commodity path-to-arc projection and arc-to-path decomposition, and
shortest-path completion of weighted arrow families via `Quiver.shortestPathDist`.

## Main declarations

* `TauCeti.SimplePath`, `TauCeti.SimplePath.nil`, `TauCeti.SimplePath.single`,
  `TauCeti.finite_simplePath`, `TauCeti.instFiniteSimplePath`, `TauCeti.simplePathFinset`.
* `TauCeti.inflowAt`, `TauCeti.outflowAt`, `TauCeti.excessAt_eq_inflowAt_sub_outflowAt`,
  `TauCeti.inflowAt_walkAssignment_of_isPath`, `TauCeti.inflowAt_walkAssignment_source_of_isPath`,
  `TauCeti.outflowAt_walkAssignment_of_isPath`, `TauCeti.outflowAt_walkAssignment_target_of_isPath`.
* `TauCeti.totalArcFlow`, `TauCeti.transshipmentLoad`, `TauCeti.pathFlowToArc`,
  `TauCeti.pathTransshipmentLoad`, `TauCeti.transshipmentLoad_pathFlowToArc`,
  `TauCeti.assignmentCost_pathFlowToArc`, `TauCeti.sum_nodeCost_inflowAt_pathFlowToArc`,
  `TauCeti.exists_pathFlow_of_arcFlow`,
  `TauCeti.exists_pathFlow_of_arcFlow_le_totalArcFlow_and_transshipmentLoad`.
* `TauCeti.shortestPathCompletion`, `TauCeti.shortestPathCompletion_triangle`,
  `TauCeti.shortestPathCost`, `TauCeti.coe_shortestPathCost_of_nonempty`,
  `TauCeti.shortestPathCost_triangle`, `TauCeti.shortestPathCost_le_walkCost`.
-/

@[expose] public section

namespace TauCeti

open Finset

universe u v w z

/-! ### Simple directed paths and finiteness -/

section SimplePath

variable {V : Type u} {Q : V → V → Type v}

/-- A *simple directed path* from `s` to `t` in the arrow family `Q`: a directed walk
`ArrowWalk Q s t` visiting no vertex twice (`IsPath`). -/
abbrev SimplePath (Q : V → V → Type v) (s t : V) : Type (max u v) :=
  {p : ArrowWalk Q s t // p.IsPath}

/-- The empty simple directed path at a vertex `s`. -/
def SimplePath.nil (s : V) : SimplePath Q s s := ⟨ArrowWalk.nil s, ArrowWalk.isPath_nil s⟩

theorem SimplePath.nil_def (s : V) :
    (SimplePath.nil s : SimplePath Q s s) = ⟨ArrowWalk.nil s, ArrowWalk.isPath_nil s⟩ := rfl

@[simp, grind =] theorem SimplePath.nil_val (s : V) :
    (SimplePath.nil s : SimplePath Q s s).val = ArrowWalk.nil s := rfl

/-- A single arrow `e : Q s t` between distinct vertices `s ≠ t` forms a simple directed path. -/
theorem ArrowWalk.isPath_nil_cons {s t : V} (e : Q s t) (hst : s ≠ t) :
    ((ArrowWalk.nil s).cons e).IsPath := by
  rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; simpa using hst

/-- The one-arrow simple directed path from `s` to `t` along `e : Q s t` when `s ≠ t`. -/
def SimplePath.single {s t : V} (e : Q s t) (hst : s ≠ t) : SimplePath Q s t :=
  ⟨(ArrowWalk.nil s).cons e, ArrowWalk.isPath_nil_cons e hst⟩

theorem SimplePath.single_def {s t : V} (e : Q s t) (hst : s ≠ t) :
    SimplePath.single e hst = ⟨(ArrowWalk.nil s).cons e, ArrowWalk.isPath_nil_cons e hst⟩ := rfl

@[simp, grind =] theorem SimplePath.single_val {s t : V} (e : Q s t) (hst : s ≠ t) :
    (SimplePath.single e hst).val = (ArrowWalk.nil s).cons e := rfl

/-- The only simple directed path from a vertex `s` to itself is the empty path. -/
theorem SimplePath.eq_nil {s : V} (p : SimplePath Q s s) : p = SimplePath.nil s := by
  rcases p with ⟨w, hw⟩
  cases w with
  | nil => rfl
  | cons q e =>
    exact False.elim (hw.target_notMem_vertices_of_cons
      (@Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ q))

/-- On a finite vertex set with finite arrow sets, there are only finitely many simple directed
paths between any two vertices `s` and `t`. -/
theorem finite_simplePath [Finite V] [∀ u v, Finite (Q u v)] (s t : V) :
    Finite (SimplePath Q s t) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Quiver V := ⟨Q⟩
  have hfin : Finite (Quiver.Path.BoundedPaths s t (Fintype.card V)) :=
    TauCeti.Quiver.finite_boundedPaths (Fintype.card V) s t
  refine @Finite.of_injective _ _ hfin
    (fun p : SimplePath Q s t ↦
      (⟨p.val,
        (Quiver.Path.length_lt_card_of_nodup_vertices
            ((ArrowWalk.isPath_def p.val).mp p.property)).le⟩ :
        Quiver.Path.BoundedPaths s t (Fintype.card V))) ?_
  intro p₁ p₂ h
  exact Subtype.ext (congrArg (fun x : Quiver.Path.BoundedPaths s t (Fintype.card V) ↦ x.val) h)

/-- `Finite` instance on `TauCeti.SimplePath Q s t` for finite `V` and finite arrow sets. -/
instance instFiniteSimplePath [Finite V] [∀ u v, Finite (Q u v)] (s t : V) :
    Finite (SimplePath Q s t) := finite_simplePath s t

/-- The finite set of all simple directed paths from `s` to `t` in a finite arrow family `Q`. -/
noncomputable def simplePathFinset (Q : V → V → Type v) [Finite V] [∀ u v, Finite (Q u v)]
    (s t : V) : Finset (SimplePath Q s t) :=
  @Finset.univ (SimplePath Q s t) (Fintype.ofFinite (SimplePath Q s t))

theorem simplePathFinset_def [Finite V] [∀ u v, Finite (Q u v)] (s t : V) :
    simplePathFinset Q s t =
      @Finset.univ (SimplePath Q s t) (Fintype.ofFinite (SimplePath Q s t)) := rfl

@[simp] theorem mem_simplePathFinset [Finite V] [∀ u v, Finite (Q u v)] {s t : V}
    (p : SimplePath Q s t) : p ∈ simplePathFinset Q s t :=
  @Finset.mem_univ (SimplePath Q s t) (Fintype.ofFinite (SimplePath Q s t)) p

@[simp] theorem simplePathFinset_self [Finite V] [∀ u v, Finite (Q u v)] (s : V) :
    simplePathFinset Q s s = {SimplePath.nil s} := by ext p; simp [SimplePath.eq_nil p]

end SimplePath

/-! ### Vertex inflow, outflow, and simple-path identities -/

section InflowOutflow

variable {V : Type u} {Q : V → V → Type v} {K : Type w} [Fintype V] [∀ u v, Fintype (Q u v)]

section AddCommMonoid
variable [AddCommMonoid K]

/-- Total value of an arrow assignment `f` entering a vertex `v`. -/
def inflowAt (f : Assignment Q K) (v : V) : K := arrowSum f Finset.univ {v}

theorem inflowAt_def (f : Assignment Q K) (v : V) :
    inflowAt f v = arrowSum f Finset.univ {v} := rfl

/-- Explicit double-sum formula for `TauCeti.inflowAt`. -/
theorem inflowAt_eq_sum (f : Assignment Q K) (v : V) :
    inflowAt f v = ∑ w, ∑ e : Q w v, f e := by simp [inflowAt_def, arrowSum_def]

/-- Total value of an arrow assignment `f` leaving a vertex `v`. -/
def outflowAt (f : Assignment Q K) (v : V) : K := arrowSum f {v} Finset.univ

theorem outflowAt_def (f : Assignment Q K) (v : V) :
    outflowAt f v = arrowSum f {v} Finset.univ := rfl

/-- Explicit double-sum formula for `TauCeti.outflowAt`. -/
theorem outflowAt_eq_sum (f : Assignment Q K) (v : V) :
    outflowAt f v = ∑ w, ∑ e : Q v w, f e := by simp [outflowAt_def, arrowSum_def]

@[simp, grind =] theorem inflowAt_zero (v : V) : inflowAt (0 : Assignment Q K) v = 0 :=
  arrowSum_zero Finset.univ {v}

@[simp, grind =] theorem outflowAt_zero (v : V) : outflowAt (0 : Assignment Q K) v = 0 :=
  arrowSum_zero {v} Finset.univ

@[simp, grind =] theorem inflowAt_add (f g : Assignment Q K) (v : V) :
    inflowAt (f + g) v = inflowAt f v + inflowAt g v := arrowSum_add f g Finset.univ {v}

@[simp, grind =] theorem outflowAt_add (f g : Assignment Q K) (v : V) :
    outflowAt (f + g) v = outflowAt f v + outflowAt g v := arrowSum_add f g {v} Finset.univ

/-- Finite-sum additivity of `TauCeti.inflowAt`. -/
theorem inflowAt_sum {α : Type*} (s : Finset α) (f : α → Assignment Q K) (v : V) :
    inflowAt (∑ i ∈ s, f i) v = ∑ i ∈ s, inflowAt (f i) v := arrowSum_sum s f Finset.univ {v}

/-- Finite-sum additivity of `TauCeti.outflowAt`. -/
theorem outflowAt_sum {α : Type*} (s : Finset α) (f : α → Assignment Q K) (v : V) :
    outflowAt (∑ i ∈ s, f i) v = ∑ i ∈ s, outflowAt (f i) v := arrowSum_sum s f {v} Finset.univ

@[simp, grind =] theorem inflowAt_single [DecidableEq V] {x y : V} (e : Q x y) (q : K) (v : V) :
    inflowAt (Assignment.single e q) v = if v = y then q else 0 := by
  rw [inflowAt_eq_sum, sum_sum_single_in]

@[simp, grind =] theorem outflowAt_single [DecidableEq V] {x y : V} (e : Q x y) (q : K) (v : V) :
    outflowAt (Assignment.single e q) v = if v = x then q else 0 := by
  rw [outflowAt_eq_sum, sum_sum_single_out]

/-- A nonnegative assignment has nonnegative inflow at every vertex. -/
theorem inflowAt_nonneg [PartialOrder K] [IsOrderedAddMonoid K] {f : Assignment Q K} (hf : 0 ≤ f)
    (v : V) : 0 ≤ inflowAt f v := arrowSum_nonneg hf Finset.univ {v}

/-- A nonnegative assignment has nonnegative outflow at every vertex. -/
theorem outflowAt_nonneg [PartialOrder K] [IsOrderedAddMonoid K] {f : Assignment Q K} (hf : 0 ≤ f)
    (v : V) : 0 ≤ outflowAt f v := arrowSum_nonneg hf {v} Finset.univ

/-- Monotonicity of `TauCeti.inflowAt` in the assignment. -/
@[gcongr] theorem inflowAt_mono [Preorder K] [AddLeftMono K] {f g : Assignment Q K} (h : f ≤ g)
    (v : V) : inflowAt f v ≤ inflowAt g v := arrowSum_mono h Finset.univ {v}

/-- Monotonicity of `TauCeti.outflowAt` in the assignment. -/
@[gcongr] theorem outflowAt_mono [Preorder K] [AddLeftMono K] {f g : Assignment Q K} (h : f ≤ g)
    (v : V) : outflowAt f v ≤ outflowAt g v := arrowSum_mono h {v} Finset.univ

/-- The total value that a walk `p` weighted by `q` sends out of `v` is `q` times the number of
occurrences of `v` in `p.vertices.dropLast`. -/
theorem outflowAt_walkAssignment [DecidableEq V] {s t : V} (p : ArrowWalk Q s t) (q : K) (v : V) :
    outflowAt (walkAssignment p q) v = p.vertices.dropLast.count v • q := by
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    change ArrowWalk Q s x at p; change Q x y at e
    rw [walkAssignment_cons, outflowAt_add, ih, outflowAt_single]
    have hdl : (ArrowWalk.cons p e).vertices.dropLast = p.vertices.dropLast ++ [x] := by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
      exact (@Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s x p).symm
    rw [hdl, List.count_append, List.count_singleton, add_nsmul]
    rcases eq_or_ne v x with rfl | h
    · simp
    · simp [h, h.symm]

/-- **Simple-path inflow identity away from the source.** Along a simple directed path `p` from `s`
to `t` weighted by `q`, the inflow at any vertex `v ≠ s` equals `q` if `p` visits `v` and `0`
otherwise. -/
theorem inflowAt_walkAssignment_of_isPath [DecidableEq V] {s t : V} {p : ArrowWalk Q s t}
    (hp : p.IsPath) (q : K) {v : V} (hv : v ≠ s) :
    inflowAt (walkAssignment p q) v = if v ∈ p.vertices then q else 0 := by
  rw [inflowAt_def, arrowSum_walkAssignment_univ_singleton]
  have hcons : p.vertices = s :: p.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨Q⟩ s t p)
  have hnd : p.vertices.tail.Nodup := ((ArrowWalk.isPath_def p).mp hp).tail
  have hmem : v ∈ p.vertices ↔ v ∈ p.vertices.tail := by
    rw [hcons, List.mem_cons]; exact ⟨fun h ↦ h.resolve_left hv, Or.inr⟩
  by_cases hvt : v ∈ p.vertices
  · simp only [hvt, ↓reduceIte, List.count_eq_one_of_mem hnd (hmem.mp hvt), one_nsmul]
  · simp only [hvt, ↓reduceIte,
      List.count_eq_zero_of_not_mem (fun h ↦ hvt (hmem.mpr h)), zero_nsmul]

/-- **Simple-path zero inflow at the source.** A simple directed path from `s` to `t` carries zero
inflow into its source vertex `s`. -/
theorem inflowAt_walkAssignment_source_of_isPath {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath)
    (q : K) : inflowAt (walkAssignment p q) s = 0 := by
  classical
  rw [inflowAt_def, arrowSum_walkAssignment_univ_singleton]
  have hcons : p.vertices = s :: p.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨Q⟩ s t p)
  have hnd : (s :: p.vertices.tail).Nodup := hcons ▸ (ArrowWalk.isPath_def p).mp hp
  rw [List.count_eq_zero_of_not_mem (List.nodup_cons.mp hnd).1, zero_nsmul]

/-- **Simple-path outflow identity away from the target.** Along a simple directed path `p` from `s`
to `t` weighted by `q`, the outflow at any vertex `v ≠ t` equals `q` if `p` visits `v` and `0`
otherwise. -/
theorem outflowAt_walkAssignment_of_isPath [DecidableEq V] {s t : V} {p : ArrowWalk Q s t}
    (hp : p.IsPath) (q : K) {v : V} (hv : v ≠ t) :
    outflowAt (walkAssignment p q) v = if v ∈ p.vertices then q else 0 := by
  rw [outflowAt_walkAssignment]
  have hend : p.vertices.dropLast ++ [t] = p.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s t p
  have hnd : p.vertices.dropLast.Nodup :=
    ((ArrowWalk.isPath_def p).mp hp).sublist (List.dropLast_sublist _)
  have hmem : v ∈ p.vertices ↔ v ∈ p.vertices.dropLast := by
    conv_lhs => rw [← hend]
    rw [List.mem_append, List.mem_singleton]; exact ⟨fun h ↦ h.resolve_right hv, Or.inl⟩
  by_cases hvt : v ∈ p.vertices
  · simp only [hvt, ↓reduceIte, List.count_eq_one_of_mem hnd (hmem.mp hvt), one_nsmul]
  · simp only [hvt, ↓reduceIte,
      List.count_eq_zero_of_not_mem (fun h ↦ hvt (hmem.mpr h)), zero_nsmul]

/-- **Simple-path zero outflow at the target.** A simple directed path from `s` to `t` carries zero
outflow out of its target vertex `t`. -/
theorem outflowAt_walkAssignment_target_of_isPath {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath)
    (q : K) : outflowAt (walkAssignment p q) t = 0 := by
  classical
  rw [outflowAt_walkAssignment]
  have hend : p.vertices.dropLast ++ [t] = p.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s t p
  have hnd : (p.vertices.dropLast ++ [t]).Nodup := hend.symm ▸ (ArrowWalk.isPath_def p).mp hp
  have ht : t ∉ p.vertices.dropLast := fun h ↦
    (List.nodup_append.mp hnd).2.2 t h t (List.mem_singleton_self t) rfl
  rw [List.count_eq_zero_of_not_mem ht, zero_nsmul]

end AddCommMonoid

section AddCommGroup
variable [AddCommGroup K]

@[simp, grind =] theorem inflowAt_neg (f : Assignment Q K) (v : V) :
    inflowAt (-f) v = -inflowAt f v := arrowSum_neg f Finset.univ {v}

@[simp, grind =] theorem inflowAt_sub (f g : Assignment Q K) (v : V) :
    inflowAt (f - g) v = inflowAt f v - inflowAt g v := arrowSum_sub f g Finset.univ {v}

@[simp, grind =] theorem outflowAt_neg (f : Assignment Q K) (v : V) :
    outflowAt (-f) v = -outflowAt f v := arrowSum_neg f {v} Finset.univ

@[simp, grind =] theorem outflowAt_sub (f g : Assignment Q K) (v : V) :
    outflowAt (f - g) v = outflowAt f v - outflowAt g v := arrowSum_sub f g {v} Finset.univ

/-- Vertex excess equals vertex inflow minus vertex outflow. -/
theorem excessAt_eq_inflowAt_sub_outflowAt (f : Assignment Q K) (v : V) :
    excessAt f v = inflowAt f v - outflowAt f v := excessAt_eq_arrowSum_sub f v

end AddCommGroup

end InflowOutflow

/-! ### Multi-commodity path-to-arc projection and arc-to-path decomposition -/

section MultiCommodity

variable {V : Type u} {Q : V → V → Type v} {K : Type w} {L : Type z} {ι : Type*}

section TotalArcFlow
variable [Fintype ι] [AddCommMonoid K]

/-- Aggregate multi-commodity arc flow obtained by summing per-commodity arrow assignments
`f k` over all commodities `k : ι`. -/
def totalArcFlow (f : ι → Assignment Q K) : Assignment Q K := fun _ _ e ↦ ∑ k, f k e

theorem totalArcFlow_def (f : ι → Assignment Q K) :
    totalArcFlow f = fun _ _ e ↦ ∑ k, f k e := rfl

@[simp, grind =] theorem totalArcFlow_apply (f : ι → Assignment Q K) {u v : V} (e : Q u v) :
    totalArcFlow f e = ∑ k, f k e := rfl

@[simp, grind =] theorem totalArcFlow_zero : totalArcFlow (0 : ι → Assignment Q K) = 0 := by
  funext u v e; simp [totalArcFlow_apply]

@[simp, grind =] theorem totalArcFlow_add (f g : ι → Assignment Q K) :
    totalArcFlow (f + g) = totalArcFlow f + totalArcFlow g := by
  funext u v e; simp [totalArcFlow_apply, Finset.sum_add_distrib]

/-- Summing nonnegative commodity flows produces a nonnegative aggregate arc flow. -/
theorem totalArcFlow_nonneg [PartialOrder K] [IsOrderedAddMonoid K] {f : ι → Assignment Q K}
    (hf : ∀ k, 0 ≤ f k) : 0 ≤ totalArcFlow f := fun u v e ↦ Finset.sum_nonneg fun k _ ↦ hf k u v e

/-- Monotonicity of `TauCeti.totalArcFlow` in the commodity-flow family. -/
@[gcongr] theorem totalArcFlow_mono [Preorder K] [AddLeftMono K] {f g : ι → Assignment Q K}
    (h : ∀ k, f k ≤ g k) : totalArcFlow f ≤ totalArcFlow g :=
  fun u v e ↦ Finset.sum_le_sum fun k _ ↦ h k u v e

end TotalArcFlow

section TransshipmentLoad
variable [Fintype ι] [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommMonoid K]

/-- Total transshipment load at vertex `v` for a multi-commodity arc flow `f` with origins `s` and
destinations `t`: the sum of `inflowAt (f k) v` over all commodities `k` with
`v ≠ s k ∧ v ≠ t k`. -/
noncomputable def transshipmentLoad (f : ι → Assignment Q K) (s t : ι → V) (v : V) : K := by
  classical
  exact ∑ k ∈ Finset.univ.filter (fun k ↦ v ≠ s k ∧ v ≠ t k), inflowAt (f k) v

theorem transshipmentLoad_def (f : ι → Assignment Q K) (s t : ι → V) (v : V) :
    transshipmentLoad f s t v =
      (by classical
        exact ∑ k ∈ Finset.univ.filter (fun k ↦ v ≠ s k ∧ v ≠ t k), inflowAt (f k) v) := rfl

/-- Indicator-sum formula for `TauCeti.transshipmentLoad`. -/
theorem transshipmentLoad_eq_sum_ite [DecidableEq V] (f : ι → Assignment Q K) (s t : ι → V)
    (v : V) :
    transshipmentLoad f s t v = ∑ k, if v ≠ s k ∧ v ≠ t k then inflowAt (f k) v else 0 := by
  classical
  rw [transshipmentLoad_def, ← Finset.sum_filter]
  exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl

@[simp, grind =] theorem transshipmentLoad_zero (s t : ι → V) (v : V) :
    transshipmentLoad (0 : ι → Assignment Q K) s t v = 0 := by
  classical simp [transshipmentLoad_def]

@[simp, grind =] theorem transshipmentLoad_add (f g : ι → Assignment Q K) (s t : ι → V) (v : V) :
    transshipmentLoad (f + g) s t v = transshipmentLoad f s t v + transshipmentLoad g s t v := by
  classical simp [transshipmentLoad_def, Finset.sum_add_distrib]

/-- Nonnegative commodity arc flows induce nonnegative transshipment loads. -/
theorem transshipmentLoad_nonneg [PartialOrder K] [IsOrderedAddMonoid K] {f : ι → Assignment Q K}
    (hf : ∀ k, 0 ≤ f k) (s t : ι → V) (v : V) : 0 ≤ transshipmentLoad f s t v := by
  classical rw [transshipmentLoad_def]; exact Finset.sum_nonneg fun k _ ↦ inflowAt_nonneg (hf k) v

/-- Monotonicity of `TauCeti.transshipmentLoad` in the commodity arc flows. -/
@[gcongr] theorem transshipmentLoad_mono [Preorder K] [AddLeftMono K] {f g : ι → Assignment Q K}
    (h : ∀ k, f k ≤ g k) (s t : ι → V) (v : V) :
    transshipmentLoad f s t v ≤ transshipmentLoad g s t v := by
  classical
  rw [transshipmentLoad_def, transshipmentLoad_def]
  exact Finset.sum_le_sum fun k _ ↦ inflowAt_mono (h k) v

end TransshipmentLoad

section PathFlowProjection
variable [Finite V] [∀ u v, Finite (Q u v)] [AddCommMonoid K]

/-- Path-to-arc projection of a multi-commodity simple-path flow `x`: for each commodity `k`, sums
`walkAssignment p.1 (x k p)` over all simple directed paths `p` from `s k` to `t k`. -/
noncomputable def pathFlowToArc {s t : ι → V} (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι) :
    Assignment Q K :=
  ∑ p ∈ simplePathFinset Q (s k) (t k), walkAssignment p.val (x k p)

theorem pathFlowToArc_def {s t : ι → V} (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι) :
    pathFlowToArc x k = ∑ p ∈ simplePathFinset Q (s k) (t k), walkAssignment p.val (x k p) := rfl

/-- Pointwise evaluation of `TauCeti.pathFlowToArc` on an arrow `e : Q u v`. -/
theorem pathFlowToArc_apply {s t : ι → V} (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι)
    {u v : V} (e : Q u v) :
    pathFlowToArc x k e = ∑ p ∈ simplePathFinset Q (s k) (t k), walkAssignment p.val (x k p) e := by
  rw [pathFlowToArc_def]; simp only [Finset.sum_apply]

/-- Filtered-sum formula for `pathFlowToArc x k e`, summing `x k p` over paths traversing `e`. -/
theorem pathFlowToArc_apply_eq_sum_filter {s t : ι → V} (x : ∀ k, SimplePath Q (s k) (t k) → K)
    (k : ι) {u v : V} (e : Q u v) :
    pathFlowToArc x k e =
      (by classical
        exact ∑ p ∈ (simplePathFinset Q (s k) (t k)).filter (fun p ↦ ⟨u, v, e⟩ ∈ p.val.arrows),
          x k p) := by
  classical
  rw [pathFlowToArc_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases he : (⟨u, v, e⟩ : Σ a b, Q a b) ∈ p.val.arrows
  · simp only [he, ↓reduceIte, walkAssignment_eq_of_mem p.property.nodup_arrows _ he]
  · simp only [he, ↓reduceIte, walkAssignment_eq_zero_of_notMem _ _ he]

/-- Nonnegative path flows project to nonnegative arc assignments. -/
theorem pathFlowToArc_nonneg [PartialOrder K] [IsOrderedAddMonoid K] {s t : ι → V}
    {x : ∀ k, SimplePath Q (s k) (t k) → K} (hx : ∀ k p, 0 ≤ x k p) (k : ι) :
    0 ≤ pathFlowToArc x k := by
  rw [pathFlowToArc_def]; exact Finset.sum_nonneg fun p _ ↦ walkAssignment_nonneg p.val (hx k p)

/-- Path-based transshipment load at vertex `v`: sums `x k p` over all commodities `k` with
`v ≠ s k ∧ v ≠ t k` and all simple paths `p` from `s k` to `t k` visiting `v`. -/
noncomputable def pathTransshipmentLoad [Fintype ι] {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) (v : V) : K := by
  classical
  exact ∑ k ∈ Finset.univ.filter (fun k ↦ v ≠ s k ∧ v ≠ t k),
    ∑ p ∈ (simplePathFinset Q (s k) (t k)).filter (fun p ↦ v ∈ p.val.vertices), x k p

theorem pathTransshipmentLoad_def [Fintype ι] {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) (v : V) :
    pathTransshipmentLoad x v =
      (by classical
        exact ∑ k ∈ Finset.univ.filter (fun k ↦ v ≠ s k ∧ v ≠ t k),
          ∑ p ∈ (simplePathFinset Q (s k) (t k)).filter (fun p ↦ v ∈ p.val.vertices), x k p) := rfl

/-- Nonnegative path flows have nonnegative path-based transshipment load. -/
theorem pathTransshipmentLoad_nonneg [Fintype ι] [PartialOrder K] [IsOrderedAddMonoid K]
    {s t : ι → V} {x : ∀ k, SimplePath Q (s k) (t k) → K} (hx : ∀ k p, 0 ≤ x k p) (v : V) :
    0 ≤ pathTransshipmentLoad x v := by
  classical
  rw [pathTransshipmentLoad_def]
  exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun p _ ↦ hx k p

end PathFlowProjection

section PathFlowFintypeIdentities
variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- **Excess of a projected path flow.** For each commodity `k`, `pathFlowToArc x k` has excess
equal to the total path flow at `t k`, minus the total path flow at `s k`, and `0` elsewhere. -/
theorem excessAt_pathFlowToArc [AddCommGroup K] [DecidableEq V] {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι) (v : V) :
    excessAt (pathFlowToArc x k) v =
      (if v = t k then ∑ p ∈ simplePathFinset Q (s k) (t k), x k p else 0) -
        (if v = s k then ∑ p ∈ simplePathFinset Q (s k) (t k), x k p else 0) := by
  have hsum : excessAt (pathFlowToArc x k) v =
      ∑ p ∈ simplePathFinset Q (s k) (t k), excessAt (walkAssignment p.val (x k p)) v := by
    rw [pathFlowToArc_def, ← excessHom_apply, map_sum, Finset.sum_apply]
    simp only [excessHom_apply]
  rw [hsum]; simp only [excessAt_walkAssignment, Finset.sum_sub_distrib]
  congr 1 <;> split_ifs <;> simp

/-- **Inflow of a projected path flow away from the source.** At any vertex `v ≠ s k`, the inflow
of `pathFlowToArc x k` equals the sum of `x k p` over simple paths `p` visiting `v`. -/
theorem inflowAt_pathFlowToArc_of_ne_source [AddCommMonoid K] [DecidableEq V] {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι) {v : V} (hv : v ≠ s k) :
    inflowAt (pathFlowToArc x k) v =
      ∑ p ∈ (simplePathFinset Q (s k) (t k)).filter (fun p ↦ v ∈ p.val.vertices), x k p := by
  rw [pathFlowToArc_def, inflowAt_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ inflowAt_walkAssignment_of_isPath p.property (x k p) hv

/-- At the source vertex `s k`, the inflow of `pathFlowToArc x k` vanishes. -/
theorem inflowAt_pathFlowToArc_source [AddCommMonoid K] {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι) :
    inflowAt (pathFlowToArc x k) (s k) = 0 := by
  rw [pathFlowToArc_def, inflowAt_sum]
  exact Finset.sum_eq_zero fun p _ ↦ inflowAt_walkAssignment_source_of_isPath p.property (x k p)

/-- **Exact transshipment-load correspondence.** The arc-based transshipment load of
`pathFlowToArc x` agrees identically with `pathTransshipmentLoad x` at every vertex `v`. -/
theorem transshipmentLoad_pathFlowToArc [Fintype ι] [AddCommMonoid K] {s t : ι → V}
    (x : ∀ k, SimplePath Q (s k) (t k) → K) (v : V) :
    transshipmentLoad (pathFlowToArc x) s t v = pathTransshipmentLoad x v := by
  classical
  rw [transshipmentLoad_def, pathTransshipmentLoad_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inflowAt_pathFlowToArc_of_ne_source x k (Finset.mem_filter.mp hk).2.1]

private lemma assignmentCost_sum_right [Semiring K] [AddCommMonoid L] [Module K L] {α : Type*}
    (c : Assignment Q L) (s : Finset α) (f : α → Assignment Q K) :
    assignmentCost c (∑ i ∈ s, f i) = ∑ i ∈ s, assignmentCost c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, assignmentCost_add_right, ih]

/-- **Arc cost of a projected path flow.** Pairing `c` with `pathFlowToArc x k` equals the path
sum `∑ p, x k p • walkCost c p.1`. -/
theorem assignmentCost_pathFlowToArc [Semiring K] [AddCommMonoid L] [Module K L]
    (c : Assignment Q L) {s t : ι → V} (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι) :
    assignmentCost c (pathFlowToArc x k) =
      ∑ p ∈ simplePathFinset Q (s k) (t k), x k p • walkCost c p.val := by
  rw [pathFlowToArc_def, assignmentCost_sum_right]
  exact Finset.sum_congr rfl fun p _ ↦ assignmentCost_walkAssignment c p.val (x k p)

/-- **Node-cost inflow identity for a projected path flow.** For any node cost `w : V → L` and
vertex subset `S`, summing `inflowAt (pathFlowToArc x k) v • w v` over `v ∈ S` equals summing
`x k p` times the sum of `w v` over all vertices `v ∈ S` visited by `p` other than `s k`. -/
theorem sum_nodeCost_inflowAt_pathFlowToArc [DecidableEq V] [Semiring K] [AddCommMonoid L]
    [Module K L] (w : V → L) {s t : ι → V} (x : ∀ k, SimplePath Q (s k) (t k) → K) (k : ι)
    (S : Finset V) :
    ∑ v ∈ S, inflowAt (pathFlowToArc x k) v • w v =
      ∑ p ∈ simplePathFinset Q (s k) (t k),
        x k p • ∑ v ∈ S.filter (fun v ↦ v ≠ s k ∧ v ∈ p.val.vertices), w v := by
  have hterm : ∀ v ∈ S, inflowAt (pathFlowToArc x k) v • w v =
      ∑ p ∈ simplePathFinset Q (s k) (t k),
        if v ≠ s k ∧ v ∈ p.val.vertices then x k p • w v else 0 := by
    intro v _
    by_cases hvs : v = s k
    · subst hvs; simp [inflowAt_pathFlowToArc_source]
    · rw [inflowAt_pathFlowToArc_of_ne_source x k hvs, Finset.sum_filter, Finset.sum_smul]
      exact Finset.sum_congr rfl fun p _ ↦ by by_cases hvp : v ∈ p.val.vertices <;> simp [hvs, hvp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.smul_sum, Finset.sum_filter]

end PathFlowFintypeIdentities

private lemma walkAssignment_add_right [AddCommMonoid K] {s t : V} (p : ArrowWalk Q s t)
    (q₁ q₂ : K) : walkAssignment p (q₁ + q₂) = walkAssignment p q₁ + walkAssignment p q₂ := by
  classical funext u v e; simp [walkAssignment_apply, nsmul_add]

private lemma exists_simplePath_weights_of_list [Finite V] [∀ u v, Finite (Q u v)]
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] {s t : V}
    (l : List (WeightedWalk Q K))
    (hl : ∀ w ∈ l, w.source = s ∧ w.target = t ∧ w.walk.IsPath ∧ 0 ≤ w.weight) :
    ∃ x : SimplePath Q s t → K,
      (∀ p, 0 ≤ x p) ∧
      (∑ p ∈ simplePathFinset Q s t, x p = (l.map WeightedWalk.weight).sum) ∧
      (∑ p ∈ simplePathFinset Q s t, walkAssignment p.val (x p) =
        (l.map WeightedWalk.assignment).sum) := by
  classical
  induction l with
  | nil => exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp, by simp⟩
  | cons w l' ih =>
    obtain ⟨hw, hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨x', hx'_nonneg, hx'_sum, hx'_assign⟩ := ih hl'
    obtain ⟨s', t', walk, wt⟩ := w
    rcases hw with ⟨rfl, rfl, hpath, hwt⟩
    let p₀ : SimplePath Q s' t' := ⟨walk, hpath⟩
    refine ⟨fun p ↦ x' p + if p = p₀ then wt else 0, fun p ↦ ?_, ?_, ?_⟩
    · exact add_nonneg (hx'_nonneg p) (by split_ifs <;> [exact hwt; exact le_rfl])
    · rw [Finset.sum_add_distrib, hx'_sum, Finset.sum_ite_eq', List.map_cons, List.sum_cons,
        add_comm]
      simp [mem_simplePathFinset p₀]
    · simp only [walkAssignment_add_right, Finset.sum_add_distrib, hx'_assign, List.map_cons,
        List.sum_cons, WeightedWalk.assignment_def]
      rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ by simp [hp])
        (fun h ↦ False.elim (h (mem_simplePathFinset p₀))), add_comm]
      simp [p₀]

section ArcToPathDecomposition
variable [Fintype V] [∀ u v, Fintype (Q u v)] [AddCommGroup K] [LinearOrder K]
  [IsOrderedAddMonoid K]

private lemma exists_single_pathFlow_of_arcFlow [DecidableEq V] {s t : V} {d : K}
    {f : Assignment Q K} (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hex : ∀ v, excessAt f v = (if v = t then d else 0) - (if v = s then d else 0)) :
    ∃ x : SimplePath Q s t → K,
      (∀ p, 0 ≤ x p) ∧
      (∑ p ∈ simplePathFinset Q s t, x p = d) ∧
      (∑ p ∈ simplePathFinset Q s t, walkAssignment p.val (x p) ≤ f) ∧
      IsCirculation (f - ∑ p ∈ simplePathFinset Q s t, walkAssignment p.val (x p)) := by
  by_cases hst : s = t
  · subst hst
    refine ⟨fun _ ↦ d, fun _ ↦ hd, by simp [simplePathFinset_self],
      by simpa [simplePathFinset_self] using hf, ?_⟩
    simp only [simplePathFinset_self, Finset.sum_singleton, SimplePath.nil_val,
      walkAssignment_nil, sub_zero]
    exact (isCirculation_iff f).mpr fun v ↦ by rw [hex v, sub_self]
  · obtain ⟨D⟩ := nonempty_pathCycleDecomposition hf
    have hsrc : ∀ w ∈ D.paths, w.source = s := fun w hw ↦ by
      by_contra hne
      have hneg : excessAt f w.source < 0 := D.excessAt_source_neg w hw
      simp only [hex w.source, hne, ↓reduceIte, sub_zero] at hneg
      split_ifs at hneg
      · exact hneg.not_ge hd
      · exact lt_irrefl 0 hneg
    have htgt : ∀ w ∈ D.paths, w.target = t := fun w hw ↦ by
      by_contra hne
      have hpos : 0 < excessAt f w.target := D.excessAt_target_pos w hw
      simp only [hex w.target, hne, ↓reduceIte, zero_sub] at hpos
      split_ifs at hpos
      · exact hpos.not_ge (neg_nonpos.mpr hd)
      · simp at hpos
    obtain ⟨x, hx_nonneg, hx_sum, hx_assign⟩ := exists_simplePath_weights_of_list D.paths
      fun w hw ↦ ⟨hsrc w hw, htgt w hw, D.isPath_walk w hw, (D.weight_pos_of_mem_paths w hw).le⟩
    have hsum_d : (D.paths.map WeightedWalk.weight).sum = d := by
      have hft : (D.paths.filter fun w ↦ w.target = t) = D.paths :=
        List.filter_eq_self.mpr fun w hw ↦ decide_eq_true (htgt w hw)
      have hfs : (D.paths.filter fun w ↦ w.source = t) = [] :=
        List.filter_eq_nil_iff.mpr fun w hw ↦ by simp [hsrc w hw, hst]
      have hext := D.excessAt_eq_sum_sub_sum t
      simp only [hex t, ↓reduceIte, Ne.symm hst, sub_zero, hft, hfs] at hext
      simpa using hext.symm
    have hcirc :
        f - ∑ p ∈ simplePathFinset Q s t, walkAssignment p.val (x p) = D.cycleAssignment := by
      rw [hx_assign, ← D.pathAssignment_def]
      exact sub_eq_of_eq_add' D.pathAssignment_add_cycleAssignment.symm
    refine ⟨x, hx_nonneg, hx_sum.trans hsum_d, ?_, hcirc ▸ D.isCirculation_cycleAssignment⟩
    rw [hx_assign, ← D.pathAssignment_def]; exact D.pathAssignment_le

/-- **Multi-commodity arc-to-path flow decomposition.** Given nonnegative commodity arc flows
`f : ι → Assignment Q K` satisfying point-to-point conservation with demands `d k ≥ 0` between
origins `s k` and destinations `t k`, there exists a nonnegative simple-path flow `x` realizing
exact demand `d k` for every commodity, dominated arrowwise by `f k`, and leaving a circulation
residual `f k - pathFlowToArc x k` for every `k`. -/
theorem exists_pathFlow_of_arcFlow [DecidableEq V] {s t : ι → V} {d : ι → K}
    {f : ι → Assignment Q K} (hf : ∀ k, 0 ≤ f k) (hd : ∀ k, 0 ≤ d k)
    (hex : ∀ k v, excessAt (f k) v = (if v = t k then d k else 0) - (if v = s k then d k else 0)) :
    ∃ x : ∀ k, SimplePath Q (s k) (t k) → K,
      (∀ k p, 0 ≤ x k p) ∧
      (∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) ∧
      (∀ k, pathFlowToArc x k ≤ f k) ∧
      (∀ k, IsCirculation (f k - pathFlowToArc x k)) := by
  have hexk : ∀ k : ι, ∃ xk : SimplePath Q (s k) (t k) → K,
      (∀ p, 0 ≤ xk p) ∧
      (∑ p ∈ simplePathFinset Q (s k) (t k), xk p = d k) ∧
      (∑ p ∈ simplePathFinset Q (s k) (t k), walkAssignment p.val (xk p) ≤ f k) ∧
      IsCirculation (f k - ∑ p ∈ simplePathFinset Q (s k) (t k), walkAssignment p.val (xk p)) :=
    fun k ↦ exists_single_pathFlow_of_arcFlow (hf k) (hd k) (hex k)
  choose x hx_nonneg hx_sum hx_le hx_circ using hexk
  exact ⟨x, hx_nonneg, hx_sum, hx_le, hx_circ⟩

/-- **Multi-commodity decomposition with aggregate arc and transshipment bounds.** Any nonnegative
conserved multi-commodity arc flow `f` admits a nonnegative simple-path flow `x` meeting every
demand `d k`, with aggregate arc flow at most `totalArcFlow f` and path transshipment load at most
`transshipmentLoad f s t v` at every vertex `v`. -/
theorem exists_pathFlow_of_arcFlow_le_totalArcFlow_and_transshipmentLoad [Fintype ι] [DecidableEq V]
    {s t : ι → V} {d : ι → K} {f : ι → Assignment Q K} (hf : ∀ k, 0 ≤ f k) (hd : ∀ k, 0 ≤ d k)
    (hex : ∀ k v, excessAt (f k) v = (if v = t k then d k else 0) - (if v = s k then d k else 0)) :
    ∃ x : ∀ k, SimplePath Q (s k) (t k) → K,
      (∀ k p, 0 ≤ x k p) ∧
      (∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) ∧
      totalArcFlow (pathFlowToArc x) ≤ totalArcFlow f ∧
      (∀ v, pathTransshipmentLoad x v ≤ transshipmentLoad f s t v) := by
  obtain ⟨x, hx_nonneg, hx_sum, hx_le, _⟩ := exists_pathFlow_of_arcFlow hf hd hex
  refine ⟨x, hx_nonneg, hx_sum, totalArcFlow_mono hx_le, fun v ↦ ?_⟩
  rw [← transshipmentLoad_pathFlowToArc]; exact transshipmentLoad_mono hx_le s t v

end ArcToPathDecomposition

end MultiCommodity

/-! ### Shortest-path completion of a weighted arrow family -/

section ShortestPathCompletion

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Bridge relating `TauCeti.walkCost` on `ArrowWalk Q u v` to `Quiver.Path.addWeight`. -/
theorem walkCost_eq_addWeight [AddCommMonoid K] (c : Assignment Q K) {u v : V}
    (p : ArrowWalk Q u v) :
    walkCost c p = @Quiver.Path.addWeight V ⟨Q⟩ K _ (fun {_ _} e ↦ c e) u v p := by
  induction p with
  | nil =>
    exact (walkCost_nil c u).trans
      (@Quiver.Path.addWeight_nil V ⟨Q⟩ K _ (fun {_ _} e ↦ c e) u).symm
  | cons p e ih =>
    change walkCost c (ArrowWalk.cons p e) =
      @Quiver.Path.addWeight V ⟨Q⟩ K _ (fun {_ _} e ↦ c e) u _ (ArrowWalk.cons p e)
    rw [walkCost_cons, ih]
    exact (@Quiver.Path.addWeight_cons V ⟨Q⟩ K _ (fun {_ _} e ↦ c e) u _ _ p e).symm

/-- Extended shortest-path completion of an arrow weight `c : Assignment Q K` in `WithTop K`,
bridging `Assignment Q K` to `Quiver.shortestPathDist` (mapping unreachable pairs to `⊤`). -/
noncomputable def shortestPathCompletion [AddMonoid K] [LE K] (c : Assignment Q K) (u v : V) :
    WithTop K :=
  @Quiver.shortestPathDist V ⟨Q⟩ K _ _ (fun {_ _} e ↦ c e) u v

theorem shortestPathCompletion_def [AddMonoid K] [LE K] (c : Assignment Q K) (u v : V) :
    shortestPathCompletion c u v =
      @Quiver.shortestPathDist V ⟨Q⟩ K _ _ (fun {_ _} e ↦ c e) u v := rfl

/-- Finite-valued shortest-path completion `(shortestPathCompletion c u v).untopD 0`; theorems
guard its use with explicit reachability hypotheses `Nonempty (ArrowWalk Q u v)`. -/
noncomputable def shortestPathCost [AddMonoid K] [LE K] (c : Assignment Q K) (u v : V) : K :=
  (shortestPathCompletion c u v).untopD 0

theorem shortestPathCost_def [AddMonoid K] [LE K] (c : Assignment Q K) (u v : V) :
    shortestPathCost c u v = (shortestPathCompletion c u v).untopD 0 := rfl

section NonnegPartialOrder
variable [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- Nonnegative arrow weights `0 ≤ c` are conservative in the quiver sense. -/
theorem isConservativeWeight_of_nonneg {c : Assignment Q K} (hc : 0 ≤ c) :
    @Quiver.IsConservativeWeight V ⟨Q⟩ K _ _ (fun {_ _} e ↦ c e) :=
  @Quiver.isConservativeWeight_of_nonneg V ⟨Q⟩ K _ _ _ (fun {_ _} e ↦ c e) (fun u v e ↦ hc u v e)

/-- Under nonnegative arrow weights, the shortest-path completion from a vertex to itself is `0`. -/
@[simp, grind =] theorem shortestPathCompletion_self {c : Assignment Q K} (hc : 0 ≤ c) (u : V) :
    shortestPathCompletion c u u = 0 :=
  @Quiver.IsConservativeWeight.shortestPathDist_self V ⟨Q⟩ K _ _ (fun {_ _} e ↦ c e)
    (isConservativeWeight_of_nonneg hc) u

/-- Under nonnegative arrow weights, `shortestPathCost c u u = 0`. -/
@[simp, grind =] theorem shortestPathCost_self {c : Assignment Q K} (hc : 0 ≤ c) (u : V) :
    shortestPathCost c u u = 0 := by
  rw [shortestPathCost_def, shortestPathCompletion_self hc u]; rfl

end NonnegPartialOrder

section FiniteLinearOrder
variable [Finite V] [∀ u v, Finite (Q u v)] [AddCommMonoid K] [LinearOrder K]
  [IsOrderedAddMonoid K]

/-- Under nonnegative arrow weights, `shortestPathCompletion c u v` is nonnegative in
`WithTop K`. -/
theorem shortestPathCompletion_nonneg {c : Assignment Q K} (hc : 0 ≤ c) (u v : V) :
    (0 : WithTop K) ≤ shortestPathCompletion c u v := by
  let _ : Quiver V := ⟨Q⟩
  refine (isConservativeWeight_of_nonneg hc).le_shortestPathDist_iff.mpr fun p ↦ ?_
  exact WithTop.coe_le_coe.mpr
    (@Quiver.Path.addWeight_nonneg V ⟨Q⟩ K _ _ _ (fun {_ _} e ↦ c e) (fun _ _ e ↦ hc _ _ e) u v p)

/-- Under nonnegative arrow weights, `shortestPathCompletion c u v` bounds `walkCost c p` from
below for every directed walk `p` from `u` to `v`. -/
theorem shortestPathCompletion_le_walkCost {c : Assignment Q K} (hc : 0 ≤ c) {u v : V}
    (p : ArrowWalk Q u v) : shortestPathCompletion c u v ≤ ((walkCost c p : K) : WithTop K) := by
  let _ : Quiver V := ⟨Q⟩
  rw [shortestPathCompletion_def, walkCost_eq_addWeight]
  exact (isConservativeWeight_of_nonneg hc).shortestPathDist_le_addWeight p

/-- Under nonnegative arrow weights, `shortestPathCompletion c u v` never exceeds `c e` on any
direct arrow `e : Q u v`. -/
theorem shortestPathCompletion_le_arrow {c : Assignment Q K} (hc : 0 ≤ c) {u v : V} (e : Q u v) :
    shortestPathCompletion c u v ≤ (c e : WithTop K) := by
  simpa using shortestPathCompletion_le_walkCost hc ((ArrowWalk.nil u).cons e)

/-- **Triangle inequality for `TauCeti.shortestPathCompletion`.** Under nonnegative arrow weights,
`shortestPathCompletion c` satisfies the min-plus triangle inequality in `WithTop K`. -/
theorem shortestPathCompletion_triangle {c : Assignment Q K} (hc : 0 ≤ c) (u w v : V) :
    shortestPathCompletion c u v ≤ shortestPathCompletion c u w + shortestPathCompletion c w v :=
  @PaperLib.Optimization.shortestPathDist_triangle V ⟨Q⟩ _ _ K _ _ _ (fun {_ _} e ↦ c e)
    (isConservativeWeight_of_nonneg hc) u w v

/-- Under nonnegative arrow weights, `shortestPathCompletion c u v ≠ ⊤` iff `v` is reachable from
`u` by a directed walk in `Q`. -/
theorem shortestPathCompletion_ne_top_iff {c : Assignment Q K} (hc : 0 ≤ c) {u v : V} :
    shortestPathCompletion c u v ≠ ⊤ ↔ Nonempty (ArrowWalk Q u v) :=
  @Quiver.IsConservativeWeight.shortestPathDist_ne_top_iff V ⟨Q⟩ _ K _ _ _ (fun {_ _} e ↦ c e) _
    (isConservativeWeight_of_nonneg hc) u v

/-- Existence of a directed walk from `u` to `v` guarantees `shortestPathCompletion c u v ≠ ⊤`. -/
theorem shortestPathCompletion_ne_top_of_nonempty_walk {c : Assignment Q K} (hc : 0 ≤ c) {u v : V}
    (h : Nonempty (ArrowWalk Q u v)) : shortestPathCompletion c u v ≠ ⊤ :=
  (shortestPathCompletion_ne_top_iff hc).mpr h

/-- Under nonnegative arrow weights, whenever `v` is reachable from `u`, `shortestPathCompletion c
u v` is attained by a simple directed path `p : SimplePath Q u v`. -/
theorem exists_simplePath_walkCost_eq_shortestPathCompletion {c : Assignment Q K} (hc : 0 ≤ c)
    {u v : V} (h : Nonempty (ArrowWalk Q u v)) :
    ∃ p : SimplePath Q u v, ((walkCost c p.val : K) : WithTop K) =
        shortestPathCompletion c u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Quiver V := ⟨Q⟩
  obtain ⟨p, hp_nd, -, hp_eq⟩ :=
    (isConservativeWeight_of_nonneg hc).exists_lt_card_addWeight_eq_shortestPathDist h
  exact ⟨⟨p, (ArrowWalk.isPath_def p).mpr hp_nd⟩,
    by rw [walkCost_eq_addWeight, hp_eq, shortestPathCompletion_def]⟩

/-- When `v` is reachable from `u`, casting `shortestPathCost c u v` to `WithTop K` recovers
`shortestPathCompletion c u v`. -/
theorem coe_shortestPathCost_of_nonempty {c : Assignment Q K} (hc : 0 ≤ c) {u v : V}
    (h : Nonempty (ArrowWalk Q u v)) :
    ((shortestPathCost c u v : K) : WithTop K) = shortestPathCompletion c u v := by
  obtain ⟨x, hx⟩ :=
    WithTop.ne_top_iff_exists.mp (shortestPathCompletion_ne_top_of_nonempty_walk hc h)
  rw [shortestPathCost_def, ← hx]; rfl

/-- Under nonnegative arrow weights, `shortestPathCost c u v` is nonnegative for all `u, v`. -/
theorem shortestPathCost_nonneg {c : Assignment Q K} (hc : 0 ≤ c) (u v : V) :
    0 ≤ shortestPathCost c u v := by
  by_cases h : Nonempty (ArrowWalk Q u v)
  · exact WithTop.coe_le_coe.mp
      ((coe_shortestPathCost_of_nonempty hc h).symm ▸ shortestPathCompletion_nonneg hc u v)
  · have htop : shortestPathCompletion c u v = ⊤ :=
      not_ne_iff.mp fun hne ↦ h ((shortestPathCompletion_ne_top_iff hc).mp hne)
    rw [shortestPathCost_def, htop]; rfl

/-- Under nonnegative arrow weights, `shortestPathCost c u v` never exceeds `c e` on any direct
arrow `e : Q u v`. -/
theorem shortestPathCost_le_arrow {c : Assignment Q K} (hc : 0 ≤ c) {u v : V} (e : Q u v) :
    shortestPathCost c u v ≤ c e := by
  refine WithTop.coe_le_coe.mp ?_
  rw [coe_shortestPathCost_of_nonempty hc ⟨(ArrowWalk.nil u).cons e⟩]
  exact shortestPathCompletion_le_arrow hc e

/-- **Triangle inequality for `TauCeti.shortestPathCost`.** Whenever `u` reaches `w` and `w` reaches
`v` in `Q`, `shortestPathCost c u v ≤ shortestPathCost c u w + shortestPathCost c w v`. -/
theorem shortestPathCost_triangle {c : Assignment Q K} (hc : 0 ≤ c) {u w v : V}
    (huw : Nonempty (ArrowWalk Q u w)) (hwv : Nonempty (ArrowWalk Q w v)) :
    shortestPathCost c u v ≤ shortestPathCost c u w + shortestPathCost c w v := by
  have huv : Nonempty (ArrowWalk Q u v) := ⟨huw.some.comp hwv.some⟩
  refine WithTop.coe_le_coe.mp ?_
  rw [WithTop.coe_add, coe_shortestPathCost_of_nonempty hc huv,
    coe_shortestPathCost_of_nonempty hc huw, coe_shortestPathCost_of_nonempty hc hwv]
  exact shortestPathCompletion_triangle hc u w v

/-- **Walk-cost domination by shortest-path completion.** For any secondary arrow family `Q'` on
`V` whose arrows join `Q`-reachable pairs and carry weights `c' e ≥ shortestPathCost c u v`, every
directed walk `p : ArrowWalk Q' s t` satisfies `shortestPathCost c s t ≤ walkCost c' p`. -/
theorem shortestPathCost_le_walkCost {c : Assignment Q K} (hc : 0 ≤ c) {Q' : V → V → Type*}
    {c' : Assignment Q' K} (hreach : ∀ ⦃u v : V⦄, Q' u v → Nonempty (ArrowWalk Q u v))
    (hle : ∀ u v (e : Q' u v), shortestPathCost c u v ≤ c' e) {s t : V} (p : ArrowWalk Q' s t) :
    shortestPathCost c s t ≤ walkCost c' p := by
  have hwalk : ∀ {a b : V} (q : ArrowWalk Q' a b),
      Nonempty (ArrowWalk Q a b) ∧ shortestPathCost c a b ≤ walkCost c' q := by
    intro a b q
    induction q with
    | nil => exact ⟨⟨ArrowWalk.nil a⟩, by simp [shortestPathCost_self hc]⟩
    | @cons x y q e ih =>
      have he : Nonempty (ArrowWalk Q x y) := hreach e
      refine ⟨⟨ih.1.some.comp he.some⟩, ?_⟩
      change shortestPathCost c a y ≤ walkCost c' (ArrowWalk.cons q e)
      rw [walkCost_cons]
      exact (shortestPathCost_triangle hc ih.1 he).trans (add_le_add ih.2 (hle x y e))
  exact (hwalk p).2

end FiniteLinearOrder

end ShortestPathCompletion

/-! ### Nontrivial `Fin 3` witnesses -/

section Witnesses

private def fin3MultiHom (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))

private instance instFintypeFin3MultiHom (u v : Fin 3) : Fintype (fin3MultiHom u v) := by
  unfold fin3MultiHom; infer_instance

private def fin3Cost : Assignment fin3MultiHom ℤ :=
  fun u v _ ↦ if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 2 then 2 else
    if u = 0 ∧ v = 2 then 5 else 1

private def fin3ArcFlow : Fin 2 → Assignment fin3MultiHom ℤ := fun k u v _ ↦
  if k = 0 then
    if u = 0 ∧ v = 1 then 3 else if u = 1 ∧ v = 2 then 3 else if u = 2 ∧ v = 0 then 1 else 0
  else
    if u = 0 ∧ v = 1 then 1 else 0

/-- **Non-vacuity witness for multi-commodity decomposition on `Fin 3`.** Exhibits a 2-commodity
integer arc flow on `Fin 3` with nonzero circulation and strict transshipment reduction under
`exists_pathFlow_of_arcFlow`, together with both a simple path and a non-simple closed walk. -/
theorem exists_nontrivial_multicommodity_decomposition_fin3 :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v))
      (s t : Fin 2 → Fin 3) (d : Fin 2 → ℤ) (f : Fin 2 → Assignment Q ℤ),
      (∃ p : ArrowWalk Q 0 2, p.IsPath) ∧ (∃ c : ArrowWalk Q 0 0, ¬ c.IsPath) ∧
      (∀ k, 0 ≤ f k) ∧ (∀ k, 0 ≤ d k) ∧
      (∀ k v, excessAt (f k) v = (if v = t k then d k else 0) - (if v = s k then d k else 0)) ∧
      0 < transshipmentLoad f s t 1 ∧
      ∃ x : ∀ k, SimplePath Q (s k) (t k) → ℤ,
        (∀ k p, 0 ≤ x k p) ∧
        (∀ k, ∑ p ∈ simplePathFinset Q (s k) (t k), x k p = d k) ∧
        (∀ k, pathFlowToArc x k ≤ f k) ∧
        (∀ k, IsCirculation (f k - pathFlowToArc x k)) ∧
        pathFlowToArc x 0 ≠ f 0 := by
  let s : Fin 2 → Fin 3 := fun _ ↦ 0
  let t : Fin 2 → Fin 3 := fun k ↦ if k = 0 then 2 else 1
  let d : Fin 2 → ℤ := fun k ↦ if k = 0 then 2 else 1
  have e01 : fin3MultiHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e12 : fin3MultiHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e20 : fin3MultiHom 2 0 := ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hp : (((ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12).IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_nil]; decide
  have hnc : ¬ ((((ArrowWalk.nil (0 : Fin 3)).cons e01).cons e12).cons e20).IsPath := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; decide
  have hf : ∀ k, 0 ≤ fin3ArcFlow k := fun k u v e ↦ by
    fin_cases k <;> fin_cases u <;> fin_cases v <;> simp [fin3ArcFlow]
  have hd : ∀ k, 0 ≤ d k := fun k ↦ by fin_cases k <;> simp [d]
  have hex : ∀ k v, excessAt (fin3ArcFlow k) v =
      (if v = t k then d k else 0) - (if v = s k then d k else 0) := fun k v ↦ by
    fin_cases k <;> fin_cases v <;> simp [excessAt_def, fin3ArcFlow, fin3MultiHom, s, t, d]
  have htrans : 0 < transshipmentLoad fin3ArcFlow s t 1 := by
    rw [transshipmentLoad_eq_sum_ite]; simp [inflowAt_eq_sum, fin3ArcFlow, fin3MultiHom, s, t]
  obtain ⟨x, hx_nonneg, hx_sum, hx_le, hx_circ⟩ := exists_pathFlow_of_arcFlow hf hd hex
  have hne : pathFlowToArc x 0 ≠ fin3ArcFlow 0 := by
    intro heq
    have h20 : pathFlowToArc x 0 e20 = 0 := by
      rw [pathFlowToArc_apply]
      exact Finset.sum_eq_zero fun p _ ↦ walkAssignment_eq_zero_of_notMem _ _ fun hmem ↦
        p.property.source_ne_target_of_mem_arrows hmem rfl
    have hf20 : fin3ArcFlow 0 e20 = 1 := by simp [fin3ArcFlow]
    have := congrFun (congrFun (congrFun heq 2) 0) e20; omega
  exact ⟨fin3MultiHom, instFintypeFin3MultiHom, s, t, d, fin3ArcFlow, ⟨_, hp⟩, ⟨_, hnc⟩,
    hf, hd, hex, htrans, x, hx_nonneg, hx_sum, hx_le, hx_circ, hne⟩

/-- **Non-vacuity and strict-improvement witness for shortest-path completion on `Fin 3`.** Exhibits
nonnegative weights on `Fin 3` where `shortestPathCost c 0 2 = 3 < 5 = c e02` via the two-hop path
`0 → 1 → 2`, together with an unreachable pair yielding `⊤` in `WithTop ℤ`. -/
theorem exists_nontrivial_shortestPathCompletion_fin3 :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (c : Assignment Q ℤ)
      (e02 : Q 0 2),
      0 ≤ c ∧ shortestPathCost c 0 2 < c e02 ∧
      shortestPathCost c 0 2 = shortestPathCost c 0 1 + shortestPathCost c 1 2 ∧
      ∃ (Q' : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q' u v)) (c' : Assignment Q' ℤ),
        0 ≤ c' ∧ shortestPathCompletion c' 2 0 = ⊤ := by
  have hc : 0 ≤ fin3Cost := fun u v _ ↦ by
    fin_cases u <;> fin_cases v <;> simp [fin3Cost]
  have e01 : fin3MultiHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  have e12 : fin3MultiHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e02 : fin3MultiHom 0 2 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hle01 : shortestPathCost fin3Cost 0 1 ≤ 1 := by
    simpa [fin3Cost] using shortestPathCost_le_arrow hc e01
  have hle12 : shortestPathCost fin3Cost 1 2 ≤ 2 := by
    simpa [fin3Cost] using shortestPathCost_le_arrow hc e12
  have hle02 : shortestPathCost fin3Cost 0 2 ≤ 3 :=
    (shortestPathCost_triangle hc ⟨(ArrowWalk.nil 0).cons e01⟩
      ⟨(ArrowWalk.nil 1).cons e12⟩).trans (by omega)
  let π : Fin 3 → ℤ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 3
  have hπ : @Quiver.IsFeasiblePotential (Fin 3) ⟨fin3MultiHom⟩ ℤ _ _ (fun {_ _} e ↦ fin3Cost e) π :=
    fun u v e ↦ by rcases e with ⟨he⟩; fin_cases u <;> fin_cases v <;> simp_all [π, fin3Cost]
  have hlb : ∀ {u v : Fin 3}, Nonempty (ArrowWalk fin3MultiHom u v) →
      π v - π u ≤ shortestPathCost fin3Cost u v := by
    intro u v huv
    let _ : Quiver (Fin 3) := ⟨fin3MultiHom⟩
    have _ : ∀ a b : Fin 3, Finite (a ⟶ b) := fun a b ↦ Finite.of_fintype (fin3MultiHom a b)
    refine WithTop.coe_le_coe.mp ?_
    rw [coe_shortestPathCost_of_nonempty hc huv, shortestPathCompletion_def]
    exact (isConservativeWeight_of_nonneg hc).le_shortestPathDist_iff.mpr fun p ↦
      WithTop.coe_le_coe.mpr (hπ.sub_le_addWeight p)
  have hge01 : 1 ≤ shortestPathCost fin3Cost 0 1 := by
    simpa [π] using hlb ⟨(ArrowWalk.nil 0).cons e01⟩
  have hge12 : 2 ≤ shortestPathCost fin3Cost 1 2 := by
    simpa [π] using hlb ⟨(ArrowWalk.nil 1).cons e12⟩
  have hge02 : 3 ≤ shortestPathCost fin3Cost 0 2 := by
    simpa [π] using hlb ⟨(ArrowWalk.nil 0).cons e02⟩
  let Q' : Fin 3 → Fin 3 → Type := fun u v ↦ PLift (u = 0 ∧ v = 1)
  have htop : shortestPathCompletion (0 : Assignment Q' ℤ) 2 0 = ⊤ := by
    refine not_ne_iff.mp fun hne ↦ ?_
    obtain ⟨w⟩ := (shortestPathCompletion_ne_top_iff (c := (0 : Assignment Q' ℤ)) le_rfl).mp hne
    cases w with
    | cons _ e => exact absurd e.down.2 (by decide)
  refine ⟨fin3MultiHom, instFintypeFin3MultiHom, fin3Cost, e02, hc, ?_, ?_,
    Q', fun u v ↦ by dsimp [Q']; infer_instance, 0, le_rfl, htop⟩
  · have h5 : fin3Cost e02 = 5 := by simp [fin3Cost]
    omega
  · omega

end Witnesses

end TauCeti
