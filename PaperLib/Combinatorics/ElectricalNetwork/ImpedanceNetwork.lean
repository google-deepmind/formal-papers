/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Directed Electrical Impedance Networks, Flow States, and Basic Operations

Finite directed electrical impedance networks over an arbitrary scalar type or field `K`,
Kirchhoff's current law, Ohm's law, two-terminal linear impedance, uniqueness of linear impedance,
and basic network operations (vertex/edge reindexing, single-edge networks, impedance negation,
and nonzero scalar impedance scaling).

## Main declarations

- `ElectricalNetwork.ImpedanceNetwork`, `ImpedanceNetwork.unitDemand`,
  `ImpedanceNetwork.sum_unitDemand_eq_zero`, `ImpedanceNetwork.sum_mul_unitDemand`,
  `ImpedanceNetwork.edgeDiv`, `ImpedanceNetwork.sum_edgeDiv_eq_zero`,
  `ImpedanceNetwork.edgeDiv_const_mul`, `ImpedanceNetwork.kcl_of_ne_eq`,
  `ImpedanceNetwork.kcl_of_internal_zero`: finite directed impedance networks, unit demands,
  discrete divergence, and finite-graph KCL identities.
- `ElectricalNetwork.ImpedanceNetwork.IsFlowState`, `ImpedanceNetwork.LinearImpedance`,
  `ImpedanceNetwork.LinearImpedance.eq_of_isFlowState`,
  `ElectricalNetwork.ImpedanceNetwork.LinearImpedance.unique`: Kirchhoff/Ohm flow states and
  uniqueness of two-terminal linear impedance.
- `ElectricalNetwork.ImpedanceNetwork.reindex`, `ImpedanceNetwork.edgeDiv_reindex`,
  `ImpedanceNetwork.isFlowState_reindex_iff`, `ImpedanceNetwork.reindex_linearImpedance_iff`:
  isomorphism invariance of flow states and linear impedance.
- `ElectricalNetwork.ImpedanceNetwork.singleEdge`, `ImpedanceNetwork.linearImpedance_singleEdge`,
  `ElectricalNetwork.ImpedanceNetwork.negImp`, `ImpedanceNetwork.LinearImpedance.negImp`,
  `ElectricalNetwork.ImpedanceNetwork.scaleImp`, `ImpedanceNetwork.LinearImpedance.scaleImp`:
  single-edge networks, impedance negation, and nonzero scalar scaling.

## References

* Andrew Mackay, *Representation of arbitrary rational functions and polynomials by non-Foster
  resistor-capacitor-inductor networks*, arXiv:2609.06047 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace ElectricalNetwork

/-! ### 1. Directed Impedance Networks, Flow States, and Linear Impedance -/

universe u u' v v' w

/-- A finite directed electrical impedance network on vertex set `V` and edge set `E` over a
scalar type `K`, with designated distinct external terminals `source` and `sink`. -/
@[ext]
structure ImpedanceNetwork (V : Type u) (E : Type v) (K : Type w) where
  /-- Source (tail) vertex of each directed edge. -/
  src : E → V
  /-- Target (head) vertex of each directed edge. -/
  dst : E → V
  /-- Impedance assigned to each edge. -/
  imp : E → K
  /-- Positive external terminal. -/
  source : V
  /-- Negative external terminal. -/
  sink : V
  /-- The two external terminals are distinct. -/
  source_ne_sink : source ≠ sink

namespace ImpedanceNetwork

section DemandAndDiv

/-- The unit `s`-to-`t` demand vector `(if x = s then 1 else 0) - (if x = t then 1 else 0)`. -/
def unitDemand {V : Type u} {K : Type w} [Ring K] [DecidableEq V] (s t x : V) : K :=
  (if x = s then 1 else 0) - (if x = t then 1 else 0)

theorem unitDemand_def {V : Type u} {K : Type w} [Ring K] [DecidableEq V] (s t x : V) :
    (unitDemand s t x : K) = (if x = s then 1 else 0) - (if x = t then 1 else 0) := by rfl

@[simp, grind =] theorem unitDemand_self {V : Type u} {K : Type w} [Ring K] [DecidableEq V]
    (s x : V) : (unitDemand s s x : K) = 0 := by simp [unitDemand_def]

@[simp, grind =] theorem unitDemand_apply_left {V : Type u} {K : Type w} [Ring K] [DecidableEq V]
    {s t : V} (hst : s ≠ t) : (unitDemand s t s : K) = 1 := by simp [unitDemand_def, hst]

@[simp, grind =] theorem unitDemand_apply_right {V : Type u} {K : Type w} [Ring K] [DecidableEq V]
    {s t : V} (hst : s ≠ t) : (unitDemand s t t : K) = -1 := by simp [unitDemand_def, hst.symm]

@[simp, grind =] theorem unitDemand_apply_of_ne {V : Type u} {K : Type w} [Ring K] [DecidableEq V]
    {s t x : V} (hxs : x ≠ s) (hxt : x ≠ t) : (unitDemand s t x : K) = 0 := by
  simp [unitDemand_def, hxs, hxt]

/-- Total unit demand over a finite vertex set vanishes. -/
theorem sum_unitDemand_eq_zero {V : Type u} {K : Type w} [Ring K] [Fintype V] [DecidableEq V]
    (s t : V) : ∑ v : V, (unitDemand s t v : K) = 0 := by simp [unitDemand_def]

/-- Pairing a potential `φ` against `unitDemand s t` yields `φ s - φ t`. -/
theorem sum_mul_unitDemand {V : Type u} {K : Type w} [Ring K] [Fintype V] [DecidableEq V]
    (s t : V) (φ : V → K) : ∑ v : V, φ v * unitDemand s t v = φ s - φ t := by
  have hterm : ∀ v : V, φ v * (unitDemand s t v : K) =
      (if v = s then φ v else 0) - (if v = t then φ v else 0) := fun v ↦ by
    rw [unitDemand_def]; split_ifs <;> simp
  simp [hterm]

/-- Net edge-flow divergence `∑ e, [src e = v] i(e) - ∑ e, [dst e = v] i(e)` at vertex `v`. -/
def edgeDiv {V : Type u} {E : Type v} {K : Type w} [AddCommMonoid K] [Sub K] [Fintype E]
    [DecidableEq V] (N : ImpedanceNetwork V E K) (i : E → K) (v : V) : K :=
  (∑ e : E, if N.src e = v then i e else 0) - (∑ e : E, if N.dst e = v then i e else 0)

theorem edgeDiv_def {V : Type u} {E : Type v} {K : Type w} [AddCommMonoid K] [Sub K] [Fintype E]
    [DecidableEq V] (N : ImpedanceNetwork V E K) (i : E → K) (v : V) :
    N.edgeDiv i v =
      (∑ e : E, if N.src e = v then i e else 0) -
        (∑ e : E, if N.dst e = v then i e else 0) := by rfl

/-- The sum of edge divergences over all vertices is zero. -/
theorem sum_edgeDiv_eq_zero {V : Type u} {E : Type v} {K : Type w} [AddCommGroup K] [Fintype V]
    [Fintype E] [DecidableEq V] (N : ImpedanceNetwork V E K) (i : E → K) :
    ∑ v : V, N.edgeDiv i v = 0 := by
  simp only [edgeDiv_def, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset V))]; simp

end DemandAndDiv

section FlowAndLinear

variable {V : Type u} {E : Type v} {K : Type w}

/-- A pair `(φ, i)` is a valid flow state on `N` at total injected current `α` when every edge
satisfies Ohm's law `i(e) * Z(e) = φ(src e) - φ(dst e)` and every vertex satisfies Kirchhoff's
current law `edgeDiv i v = α * unitDemand source sink v`. -/
def IsFlowState [Ring K] [DecidableEq V] [Fintype E]
    (N : ImpedanceNetwork V E K) (α : K) (φ : V → K) (i : E → K) : Prop :=
  (∀ e, i e * N.imp e = φ (N.src e) - φ (N.dst e)) ∧
    (∀ v, N.edgeDiv i v = α * unitDemand N.source N.sink v)

theorem isFlowState_def [Ring K] [DecidableEq V] [Fintype E]
    (N : ImpedanceNetwork V E K) (α : K) (φ : V → K) (i : E → K) :
    N.IsFlowState α φ i = ((∀ e, i e * N.imp e = φ (N.src e) - φ (N.dst e)) ∧
      (∀ v, N.edgeDiv i v = α * unitDemand N.source N.sink v)) := by rfl

@[simp, grind =] theorem isFlowState_iff [Ring K] [DecidableEq V] [Fintype E]
    (N : ImpedanceNetwork V E K) (α : K) (φ : V → K) (i : E → K) :
    N.IsFlowState α φ i ↔ (∀ e, i e * N.imp e = φ (N.src e) - φ (N.dst e)) ∧
      (∀ v, N.edgeDiv i v = α * unitDemand N.source N.sink v) := by rfl

/-- `N` has well-defined two-terminal linear impedance `Z` if a unit-current flow state exists and
every `α`-current flow state induces terminal potential difference `φ(source) - φ(sink) = α * Z`.
-/
def LinearImpedance [Field K] [DecidableEq V] [Fintype E]
    (N : ImpedanceNetwork V E K) (Z : K) : Prop :=
  (∃ φ i, N.IsFlowState 1 φ i) ∧ (∀ α φ i, N.IsFlowState α φ i → φ N.source - φ N.sink = α * Z)

theorem linearImpedance_def [Field K] [DecidableEq V] [Fintype E]
    (N : ImpedanceNetwork V E K) (Z : K) :
    N.LinearImpedance Z = ((∃ φ i, N.IsFlowState 1 φ i) ∧
      (∀ α φ i, N.IsFlowState α φ i → φ N.source - φ N.sink = α * Z)) := by rfl

theorem linearImpedance_iff [Field K] [DecidableEq V] [Fintype E]
    (N : ImpedanceNetwork V E K) (Z : K) :
    N.LinearImpedance Z ↔ (∃ φ i, N.IsFlowState 1 φ i) ∧
      (∀ α φ i, N.IsFlowState α φ i → φ N.source - φ N.sink = α * Z) := by rfl

/-- Every flow state on a network of linear impedance `Z` satisfies
`φ(source) - φ(sink) = α * Z`. -/
theorem LinearImpedance.eq_of_isFlowState [Field K] [DecidableEq V] [Fintype E]
    {N : ImpedanceNetwork V E K} {Z : K} (hZ : N.LinearImpedance Z)
    {α : K} {φ : V → K} {i : E → K} (h : N.IsFlowState α φ i) :
    φ N.source - φ N.sink = α * Z := hZ.2 α φ i h

/-- The linear impedance of a network is unique. -/
theorem LinearImpedance.unique [Field K] [DecidableEq V] [Fintype E]
    {N : ImpedanceNetwork V E K} {Z₁ Z₂ : K}
    (h₁ : N.LinearImpedance Z₁) (h₂ : N.LinearImpedance Z₂) : Z₁ = Z₂ := by
  obtain ⟨φ, i, hflow⟩ := h₁.1
  have e₁ := h₁.eq_of_isFlowState hflow; have e₂ := h₂.eq_of_isFlowState hflow
  rw [one_mul] at e₁ e₂; exact e₁.symm.trans e₂

/-- Scaling an edge flow by a constant `β` scales `edgeDiv` by `β`. -/
theorem edgeDiv_const_mul [CommRing K] [Fintype E] [DecidableEq V]
    (N : ImpedanceNetwork V E K) (β : K) (i : E → K) (v : V) :
    N.edgeDiv (fun e ↦ β * i e) v = β * N.edgeDiv i v := by
  rw [edgeDiv_def, edgeDiv_def]
  have hf : ∀ p : E → V, (∑ e : E, if p e = v then β * i e else 0) =
      β * ∑ e : E, if p e = v then i e else 0 := fun p ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> ring
  rw [hf N.src, hf N.dst]; ring

/-- Over a finite vertex set, Kirchhoff's current law at all vertices except one `w` implies
Kirchhoff's current law at every vertex. -/
theorem kcl_of_ne_eq [Field K] [Finite V] [DecidableEq V] [Fintype E]
    (N : ImpedanceNetwork V E K) {α : K} {i : E → K} (w : V)
    (hw : ∀ v : V, v ≠ w → N.edgeDiv i v = α * unitDemand N.source N.sink v) :
    ∀ v : V, N.edgeDiv i v = α * unitDemand N.source N.sink v := by
  have := Fintype.ofFinite V
  intro v; by_cases hvw : v = w
  · subst hvw
    have hsum : ∑ u : V, (N.edgeDiv i u - α * unitDemand N.source N.sink u) = 0 := by
      simp [Finset.sum_sub_distrib, N.sum_edgeDiv_eq_zero, ← Finset.mul_sum,
        sum_unitDemand_eq_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsum
    have hrem : ∑ u ∈ Finset.univ.erase v,
        (N.edgeDiv i u - α * unitDemand N.source N.sink u) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hw u (Finset.ne_of_mem_erase hu), sub_self]
    linear_combination hsum - hrem
  · exact hw v hvw

/-- Over a finite vertex set, an edge flow whose divergence vanishes on all internal vertices
satisfies Kirchhoff's current law with total current `N.edgeDiv i N.source`. -/
theorem kcl_of_internal_zero [Field K] [Finite V] [DecidableEq V] [Fintype E]
    (N : ImpedanceNetwork V E K) {i : E → K}
    (hother : ∀ v : V, v ≠ N.source → v ≠ N.sink → N.edgeDiv i v = 0) :
    ∀ v : V, N.edgeDiv i v = N.edgeDiv i N.source * unitDemand N.source N.sink v := by
  have := Fintype.ofFinite V
  have hsink : N.edgeDiv i N.sink = -N.edgeDiv i N.source := by
    have hsum := N.sum_edgeDiv_eq_zero i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ N.source), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨N.source_ne_sink.symm, Finset.mem_univ N.sink⟩)] at hsum
    have hrem : ∑ v ∈ (Finset.univ.erase N.source).erase N.sink, N.edgeDiv i v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [Finset.mem_erase] at hv; exact hother v (Finset.ne_of_mem_erase hv.2) hv.1
    linear_combination hsum - hrem
  intro v; by_cases hs : v = N.source
  · subst hs; simp [unitDemand_apply_left N.source_ne_sink]
  · by_cases ht : v = N.sink
    · subst ht; simp [hsink, unitDemand_apply_right N.source_ne_sink]
    · simp [hother v hs ht, unitDemand_apply_of_ne hs ht]

end FlowAndLinear

/-! ### 2. Reindexing, Single Edges, Negation, and Scaling -/

section Reindex

variable {V : Type u} {V' : Type u'} {E : Type v} {E' : Type v'} {K : Type w}

/-- Relabel vertices and edges of an impedance network along bijections `eV` and `eE`. -/
def reindex (eV : V ≃ V') (eE : E ≃ E') (N : ImpedanceNetwork V E K) :
    ImpedanceNetwork V' E' K where
  src e' := eV (N.src (eE.symm e')); dst e' := eV (N.dst (eE.symm e'))
  imp e' := N.imp (eE.symm e'); source := eV N.source; sink := eV N.sink
  source_ne_sink := eV.injective.ne N.source_ne_sink

@[simp, grind =] theorem reindex_src (eV : V ≃ V') (eE : E ≃ E') (N : ImpedanceNetwork V E K)
    (e' : E') : (N.reindex eV eE).src e' = eV (N.src (eE.symm e')) := by rfl

@[simp, grind =] theorem reindex_dst (eV : V ≃ V') (eE : E ≃ E') (N : ImpedanceNetwork V E K)
    (e' : E') : (N.reindex eV eE).dst e' = eV (N.dst (eE.symm e')) := by rfl

@[simp, grind =] theorem reindex_imp (eV : V ≃ V') (eE : E ≃ E') (N : ImpedanceNetwork V E K)
    (e' : E') : (N.reindex eV eE).imp e' = N.imp (eE.symm e') := by rfl

@[simp, grind =] theorem reindex_source (eV : V ≃ V') (eE : E ≃ E') (N : ImpedanceNetwork V E K) :
    (N.reindex eV eE).source = eV N.source := by rfl

@[simp, grind =] theorem reindex_sink (eV : V ≃ V') (eE : E ≃ E') (N : ImpedanceNetwork V E K) :
    (N.reindex eV eE).sink = eV N.sink := by rfl

/-- Reindexing commutes with `edgeDiv`. -/
theorem edgeDiv_reindex [AddCommMonoid K] [Sub K] [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] (eV : V ≃ V') (eE : E ≃ E')
    (N : ImpedanceNetwork V E K) (i' : E' → K) (v' : V') :
    (N.reindex eV eE).edgeDiv i' v' = N.edgeDiv (fun e ↦ i' (eE e)) (eV.symm v') := by
  rw [edgeDiv_def, edgeDiv_def]
  rw [Fintype.sum_equiv eE.symm _ (fun e ↦ if N.src e = eV.symm v' then i' (eE e) else 0)
      fun e' ↦ by simp [← eV.eq_symm_apply],
    Fintype.sum_equiv eE.symm _ (fun e ↦ if N.dst e = eV.symm v' then i' (eE e) else 0)
      fun e' ↦ by simp [← eV.eq_symm_apply]]

/-- Characterization of flow states on a reindexed network. -/
theorem isFlowState_reindex_iff [Ring K] [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] (eV : V ≃ V') (eE : E ≃ E')
    (N : ImpedanceNetwork V E K) (α : K) (φ' : V' → K) (i' : E' → K) :
    (N.reindex eV eE).IsFlowState α φ' i' ↔
      N.IsFlowState α (fun v ↦ φ' (eV v)) (fun e ↦ i' (eE e)) := by
  simp only [isFlowState_iff, reindex_src, reindex_dst, reindex_imp, reindex_source, reindex_sink]
  constructor <;> rintro ⟨hohm, hkcl⟩ <;> refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · simpa using hohm (eE e)
  · have hk := hkcl (eV v); rw [edgeDiv_reindex] at hk
    simpa [unitDemand_def, eV.apply_eq_iff_eq] using hk
  · simpa using hohm (eE.symm e)
  · rw [edgeDiv_reindex]; simpa [unitDemand_def, eV.symm_apply_eq] using hkcl (eV.symm v)

/-- Reindexing preserves two-terminal linear impedance. -/
theorem reindex_linearImpedance_iff [Field K] [Fintype E] [Fintype E']
    [DecidableEq V] [DecidableEq V'] (eV : V ≃ V') (eE : E ≃ E')
    (N : ImpedanceNetwork V E K) (Z : K) :
    (N.reindex eV eE).LinearImpedance Z ↔ N.LinearImpedance Z := by
  rw [linearImpedance_iff, linearImpedance_iff]; constructor
  · rintro ⟨⟨φ', i', h1⟩, huniq⟩
    refine ⟨⟨_, _, (isFlowState_reindex_iff eV eE N 1 φ' i').mp h1⟩, fun α φ i h ↦ ?_⟩
    simpa using huniq α (fun v' ↦ φ (eV.symm v')) (fun e' ↦ i (eE.symm e'))
      ((isFlowState_reindex_iff eV eE N α _ _).mpr (by simpa using h))
  · rintro ⟨⟨φ, i, h1⟩, huniq⟩
    refine ⟨⟨fun v' ↦ φ (eV.symm v'), fun e' ↦ i (eE.symm e'),
      (isFlowState_reindex_iff eV eE N 1 _ _).mpr (by simpa using h1)⟩,
      fun α φ' i' h' ↦ huniq α _ _ ((isFlowState_reindex_iff eV eE N α φ' i').mp h')⟩

end Reindex

section BasicOps

variable {V : Type u} {E : Type v} {K : Type w}

/-- A single-edge network on `Bool` from `false` (`source`) to `true` (`sink`) with impedance `z`.
-/
def singleEdge (z : K) : ImpedanceNetwork Bool Unit K where
  src _ := false; dst _ := true; imp _ := z
  source := false; sink := true; source_ne_sink := Bool.false_ne_true

@[simp, grind =] theorem singleEdge_src (z : K) (e : Unit) : (singleEdge z).src e = false := by rfl

@[simp, grind =] theorem singleEdge_dst (z : K) (e : Unit) : (singleEdge z).dst e = true := by rfl

@[simp, grind =] theorem singleEdge_imp (z : K) (e : Unit) : (singleEdge z).imp e = z := by rfl

@[simp, grind =] theorem singleEdge_source (z : K) : (singleEdge z).source = false := by rfl

@[simp, grind =] theorem singleEdge_sink (z : K) : (singleEdge z).sink = true := by rfl

/-- A single edge of impedance `z` has linear impedance `z`. -/
theorem linearImpedance_singleEdge [Field K] (z : K) : (singleEdge z).LinearImpedance z := by
  rw [linearImpedance_iff]
  refine ⟨⟨fun b ↦ if b then 0 else z, fun _ ↦ 1, fun e ↦ by simp,
    fun v ↦ by rw [edgeDiv_def]; cases v <;> simp⟩, fun α φ i ⟨hohm, hkcl⟩ ↦ ?_⟩
  have hdiv := hkcl false
  simp only [edgeDiv_def, singleEdge_src, singleEdge_dst, Fintype.sum_unique, ↓reduceIte,
    Bool.true_eq_false, sub_zero, singleEdge_source, singleEdge_sink,
    unitDemand_apply_left Bool.false_ne_true, mul_one] at hdiv
  have ho := hohm ()
  simp only [singleEdge_imp, singleEdge_src, singleEdge_dst] at ho
  simp only [singleEdge_source, singleEdge_sink]; rw [← ho, hdiv]

/-- Negate the impedance of every edge of `N`. -/
def negImp [Neg K] (N : ImpedanceNetwork V E K) : ImpedanceNetwork V E K where
  src := N.src; dst := N.dst; imp e := -N.imp e
  source := N.source; sink := N.sink; source_ne_sink := N.source_ne_sink

@[simp, grind =] theorem negImp_src [Neg K] (N : ImpedanceNetwork V E K) (e : E) :
    N.negImp.src e = N.src e := by rfl

@[simp, grind =] theorem negImp_dst [Neg K] (N : ImpedanceNetwork V E K) (e : E) :
    N.negImp.dst e = N.dst e := by rfl

@[simp, grind =] theorem negImp_imp [Neg K] (N : ImpedanceNetwork V E K) (e : E) :
    N.negImp.imp e = -N.imp e := by rfl

@[simp, grind =] theorem negImp_source [Neg K] (N : ImpedanceNetwork V E K) :
    N.negImp.source = N.source := by rfl

@[simp, grind =] theorem negImp_sink [Neg K] (N : ImpedanceNetwork V E K) :
    N.negImp.sink = N.sink := by rfl

/-- Negating every edge impedance negates the two-terminal linear impedance. -/
theorem LinearImpedance.negImp [Field K] [DecidableEq V] [Fintype E]
    {N : ImpedanceNetwork V E K} {Z : K} (hZ : N.LinearImpedance Z) :
    N.negImp.LinearImpedance (-Z) := by
  have hflow : ∀ α φ i, N.negImp.IsFlowState α φ i ↔ N.IsFlowState α (fun v ↦ -φ v) i := by
    intro α φ i
    simp only [isFlowState_iff, negImp_src, negImp_dst, negImp_imp, negImp_source, negImp_sink,
      edgeDiv_def]
    constructor <;> rintro ⟨hohm, hkcl⟩ <;> exact ⟨fun e ↦ by linear_combination -(hohm e), hkcl⟩
  rw [linearImpedance_iff] at hZ ⊢; refine ⟨?_, fun α φ i h ↦ ?_⟩
  · obtain ⟨φ, i, h1⟩ := hZ.1
    exact ⟨fun v ↦ -φ v, i, (hflow 1 (fun v ↦ -φ v) i).mpr (by simpa using h1)⟩
  · have h' := hZ.2 α (fun v ↦ -φ v) i ((hflow α φ i).mp h)
    simp only [negImp_source, negImp_sink]; linear_combination -h'

/-- Scale the impedance of every edge of `N` by `a`. -/
def scaleImp [Mul K] (a : K) (N : ImpedanceNetwork V E K) : ImpedanceNetwork V E K where
  src := N.src; dst := N.dst; imp e := a * N.imp e
  source := N.source; sink := N.sink; source_ne_sink := N.source_ne_sink

@[simp, grind =] theorem scaleImp_src [Mul K] (a : K) (N : ImpedanceNetwork V E K) (e : E) :
    (N.scaleImp a).src e = N.src e := by rfl

@[simp, grind =] theorem scaleImp_dst [Mul K] (a : K) (N : ImpedanceNetwork V E K) (e : E) :
    (N.scaleImp a).dst e = N.dst e := by rfl

@[simp, grind =] theorem scaleImp_imp [Mul K] (a : K) (N : ImpedanceNetwork V E K) (e : E) :
    (N.scaleImp a).imp e = a * N.imp e := by rfl

@[simp, grind =] theorem scaleImp_source [Mul K] (a : K) (N : ImpedanceNetwork V E K) :
    (N.scaleImp a).source = N.source := by rfl

@[simp, grind =] theorem scaleImp_sink [Mul K] (a : K) (N : ImpedanceNetwork V E K) :
    (N.scaleImp a).sink = N.sink := by rfl

/-- Scaling every edge impedance by `a ≠ 0` scales the linear impedance by `a`. -/
theorem LinearImpedance.scaleImp [Field K] [DecidableEq V] [Fintype E]
    {N : ImpedanceNetwork V E K} {a Z : K} (ha : a ≠ 0) (hZ : N.LinearImpedance Z) :
    (N.scaleImp a).LinearImpedance (a * Z) := by
  rw [linearImpedance_iff] at hZ ⊢; refine ⟨?_, fun α φ i ⟨hohm, hkcl⟩ ↦ ?_⟩
  · obtain ⟨φ, i, ⟨hohm, hkcl⟩⟩ := hZ.1
    refine ⟨fun v ↦ a * φ v, i, fun e ↦ ?_, fun v ↦ by simpa [edgeDiv_def] using hkcl v⟩
    simp only [scaleImp_imp, scaleImp_src, scaleImp_dst]; linear_combination a * hohm e
  · have hN : N.IsFlowState α (fun v ↦ a⁻¹ * φ v) i := by
      refine ⟨fun e ↦ ?_, fun v ↦ by simpa [edgeDiv_def] using hkcl v⟩
      have ho := hohm e; simp only [scaleImp_imp, scaleImp_src, scaleImp_dst] at ho
      calc i e * N.imp e = a⁻¹ * (i e * (a * N.imp e)) := by field_simp [ha]
        _ = a⁻¹ * φ (N.src e) - a⁻¹ * φ (N.dst e) := by rw [ho]; ring
    have hmul := congrArg (a * ·) (hZ.2 α (fun v ↦ a⁻¹ * φ v) i hN)
    field_simp [ha] at hmul; simp only [scaleImp_source, scaleImp_sink]; linear_combination hmul

end BasicOps

end ImpedanceNetwork

end ElectricalNetwork
