/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.AbelianColors
public import PaperLib.ModelTheory.FiniteModelTheory.TreeChainAlgebra

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Prime-Power CFI Structures with Abelian Colors

This module constructs the cyclic `ZMod (2 ^ i)` Cai–Fürer–Immerman (CFI) structures over complete
graphs `K_m` equipped with abelian colors, proves that they satisfy `HasAbelianColors`, and proves
that structures with distinct total twist `∑ v, f v` are non-isomorphic.

## Main definitions

* `PaperLib.FiniteModelTheory.cfiSig`: purely relational signature with a binary incidence relation
  and a unary vertex-gadget predicate.
* `PaperLib.FiniteModelTheory.VertGadget`, `PaperLib.FiniteModelTheory.VertGroup`,
  `PaperLib.FiniteModelTheory.CFIElem`: vertex gadgets, vertex translation groups, and full domain
  of cyclic `ZMod q` CFI structures.
* `PaperLib.FiniteModelTheory.cfiStruct`, `PaperLib.FiniteModelTheory.cfiFinStruct`: two-sorted
  abelian-colored CFI structures over `K_m` with twist function `f : Fin m → ZMod (2 ^ i)`.
* `PaperLib.FiniteModelTheory.twistAt`: single-vertex half-period twist `2 ^ (i - 1) · 1_{u₀}`.

## Main results

* `PaperLib.FiniteModelTheory.cfiStruct_hasAbelianColors`: every `cfiStruct m i f` (`m ≥ 2`)
  satisfies `HasAbelianColors`.
* `PaperLib.FiniteModelTheory.cfiStruct_not_iso`: if `m ≥ 2`, `i ≥ 1`, and
  `∑ v, f v ≠ ∑ v, g v`, then `cfiStruct m i f` and `cfiStruct m i g` are not isomorphic.
* `PaperLib.FiniteModelTheory.sum_twistAt_ne_zero`: `∑ v, twistAt i u₀ v ≠ 0` for `i ≥ 1`.

## References

* J.-Y. Cai, M. Fürer, and N. Immerman, *An optimal lower bound on the number of variables for
  graph identification*, Combinatorica **12**(4), pp. 389–410, 1992.
* M. Lichter, *Separating Rank Logic from Polynomial Time*, Journal of the ACM **70**(2),
  pp. 14:1–14:53, 2023, DOI `10.1145/3572916`.
* Anatole Dahan, *Group Order Logic*, arXiv:2505.15359 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FiniteModelTheory

local instance instNeZeroTwoPow (i : ℕ) : NeZero (2 ^ i) :=
  ⟨Nat.ne_of_gt (Nat.two_pow_pos i)⟩

/-! ### 1. Signature, Gadgets, and Ambient Chain Action -/

/-- Purely relational signature for cyclic CFI structures: `false` is binary vertex-to-edge
incidence of arity `(2, 0)` and `true` is the unary vertex-gadget predicate of arity `(1, 0)`. -/
@[expose] def cfiSig : TypedSignature where
  Rel := Bool
  arity
    | false => (2, 0)
    | true => (1, 0)

/-- Neighbors of a vertex `v` in `K_m`. -/
abbrev Nbr (m : ℕ) (v : Fin m) : Type := {u : Fin m // u ≠ v}

/-- Oriented incidence sum at vertex `v`: `∑_{u > v} α(u) - ∑_{u < v} α(u)`. -/
@[expose] def vertSum {m q : ℕ} {v : Fin m} (α : Nbr m v → ZMod q) : ZMod q :=
  ∑ u : Nbr m v, if v < u.val then α u else -α u

/-- Expansion of `vertSum α` as a signed sum over neighbors of `v`. -/
theorem vertSum_eq_sum {m q : ℕ} {v : Fin m} (α : Nbr m v → ZMod q) :
    vertSum α = ∑ u : Nbr m v, if v < u.val then α u else -α u :=
  rfl

/-- `vertSum` is additive. -/
theorem vertSum_add {m q : ℕ} {v : Fin m} (α β : Nbr m v → ZMod q) :
    vertSum (α + β) = vertSum α + vertSum β := by
  simp only [vertSum, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

/-- `vertSum` respects negation. -/
theorem vertSum_neg {m q : ℕ} {v : Fin m} (α : Nbr m v → ZMod q) :
    vertSum (-α) = -vertSum α := by
  simp only [vertSum, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

/-- Vertex gadget at `v : Fin m` with local twist `f v : ZMod q`. -/
abbrev VertGadget (m q : ℕ) (f : Fin m → ZMod q) (v : Fin m) : Type :=
  {α : Nbr m v → ZMod q // vertSum α = f v}

/-- The regular abelian translation group acting on vertex gadget `v` (`vertSum δ = 0`). -/
abbrev VertGroup (m q : ℕ) (v : Fin m) : Type := VertGadget m q 0 v

/-- Full domain of the cyclic `ZMod q` CFI structure over `K_m` with twist `f`. -/
abbrev CFIElem (m q : ℕ) (f : Fin m → ZMod q) : Type :=
  (Σ v : Fin m, VertGadget m q f v) ⊕ (EdgeIdx m × ZMod q)

/-- Unconstrained ambient domain (forgetting the `vertSum = f v` equation) on which `Chain m q`
acts globally. -/
abbrev AmbElem (m q : ℕ) : Type :=
  (Σ v : Fin m, Nbr m v → ZMod q) ⊕ (EdgeIdx m × ZMod q)

/-- Canonical inclusion `CFIElem m q f ↪ AmbElem m q`. -/
@[expose] def ambOfElem {m q : ℕ} {f : Fin m → ZMod q} : CFIElem m q f → AmbElem m q
  | .inl ⟨v, α⟩ => .inl ⟨v, α.val⟩
  | .inr p => .inr p

/-- `ambOfElem` on a vertex gadget forgets the local twist constraint. -/
@[simp] theorem ambOfElem_inl {m q : ℕ} {f : Fin m → ZMod q} (v : Fin m)
    (α : VertGadget m q f v) :
    ambOfElem (f := f) (.inl ⟨v, α⟩) = .inl ⟨v, α.val⟩ := rfl

/-- `ambOfElem` acts as the identity on edge gadgets. -/
@[simp] theorem ambOfElem_inr {m q : ℕ} {f : Fin m → ZMod q} (p : EdgeIdx m × ZMod q) :
    ambOfElem (f := f) (.inr p) = .inr p := rfl

/-- `ambOfElem` is injective. -/
theorem ambOfElem_injective {m q : ℕ} {f : Fin m → ZMod q} :
    Function.Injective (ambOfElem (m := m) (q := q) (f := f)) := by
  rintro (⟨v₁, α₁⟩ | p₁) (⟨v₂, α₂⟩ | p₂) h
  · simp only [ambOfElem, Sum.inl.injEq, Sigma.mk.injEq] at h
    rcases h with ⟨rfl, hα⟩
    have hα' : α₁.val = α₂.val := eq_of_heq hα
    exact congrArg (fun x : VertGadget m q f v₁ => (Sum.inl ⟨v₁, x⟩ : CFIElem m q f))
      (Subtype.ext hα')
  · simp [ambOfElem] at h
  · simp [ambOfElem] at h
  · simp only [ambOfElem, Sum.inr.injEq] at h; rw [h]

/-- Vertex support of an ambient element (`{v}` for a vertex gadget, `{e.src, e.dst}` for an edge).
-/
@[expose] def ambSupport {m q : ℕ} : AmbElem m q → Finset (Fin m)
  | .inl ⟨v, _⟩ => {v}
  | .inr ⟨e, _⟩ => {e.src, e.dst}

/-- Support of an ambient vertex element is `{v}`. -/
@[simp] theorem ambSupport_inl {m q : ℕ} (v : Fin m) (α : Nbr m v → ZMod q) :
    ambSupport (.inl ⟨v, α⟩ : AmbElem m q) = {v} := rfl

/-- Support of an ambient edge element is `{e.src, e.dst}`. -/
@[simp] theorem ambSupport_inr {m q : ℕ} (e : EdgeIdx m) (a : ZMod q) :
    ambSupport (.inr ⟨e, a⟩ : AmbElem m q) = {e.src, e.dst} := rfl

/-- Vertex support of a CFI element. -/
@[expose] def elemSupport {m q : ℕ} {f : Fin m → ZMod q} (x : CFIElem m q f) : Finset (Fin m) :=
  ambSupport (ambOfElem x)

/-- Support of a CFI vertex gadget is `{v}`. -/
@[simp] theorem elemSupport_inl {m q : ℕ} {f : Fin m → ZMod q} (v : Fin m)
    (α : VertGadget m q f v) :
    elemSupport (f := f) (.inl ⟨v, α⟩) = {v} := rfl

/-- Support of a CFI edge gadget is `{e.src, e.dst}`. -/
@[simp] theorem elemSupport_inr {m q : ℕ} {f : Fin m → ZMod q} (e : EdgeIdx m) (a : ZMod q) :
    elemSupport (f := f) (.inr ⟨e, a⟩) = {e.src, e.dst} := rfl

/-- Every ambient element touches at most `2` vertices of `K_m`. -/
theorem card_ambSupport_le {m q : ℕ} (x : AmbElem m q) : (ambSupport x).card ≤ 2 := by
  rcases x with ⟨v, _⟩ | ⟨e, _⟩
  · simp [ambSupport]
  · exact (Finset.card_insert_le _ _).trans (by simp)

/-- Vertex support of an ambient `r`-tuple. -/
@[expose] def ambTupleSupport {m q r : ℕ} (u : Fin r → AmbElem m q) : Finset (Fin m) :=
  Finset.univ.biUnion fun j => ambSupport (u j)

/-- Vertex support of a CFI `r`-tuple. -/
@[expose] def tupleSupport {m q r : ℕ} {f : Fin m → ZMod q} (u : Fin r → CFIElem m q f) :
    Finset (Fin m) :=
  ambTupleSupport (ambOfElem ∘ u)

/-- Expansion of `ambTupleSupport u` as a `biUnion`. -/
theorem ambTupleSupport_eq_biUnion {m q r : ℕ} (u : Fin r → AmbElem m q) :
    ambTupleSupport u = Finset.univ.biUnion fun j => ambSupport (u j) := rfl

/-- Expansion of `tupleSupport u` as a `biUnion`. -/
theorem tupleSupport_eq_biUnion {m q r : ℕ} {f : Fin m → ZMod q} (u : Fin r → CFIElem m q f) :
    tupleSupport u = Finset.univ.biUnion fun j => elemSupport (u j) := rfl

/-- Membership in `ambTupleSupport u`. -/
theorem mem_ambTupleSupport {m q r : ℕ} {u : Fin r → AmbElem m q} {v : Fin m} :
    v ∈ ambTupleSupport u ↔ ∃ j : Fin r, v ∈ ambSupport (u j) := by
  simp [ambTupleSupport]

/-- Membership in `tupleSupport u`. -/
theorem mem_tupleSupport {m q r : ℕ} {f : Fin m → ZMod q} {u : Fin r → CFIElem m q f}
    {v : Fin m} : v ∈ tupleSupport u ↔ ∃ j : Fin r, v ∈ elemSupport (u j) := by
  simp [tupleSupport, ambTupleSupport, elemSupport]

/-- Support of the empty CFI tuple is empty. -/
@[simp] theorem tupleSupport_elim0 {m q : ℕ} {f : Fin m → ZMod q} :
    tupleSupport (f := f) (Fin.elim0 : Fin 0 → CFIElem m q f) = ∅ := by
  simp [tupleSupport, ambTupleSupport]

/-- Every `r`-tuple touches at most `2 * r` vertices of `K_m`. -/
theorem card_ambTupleSupport_le {m q r : ℕ} (u : Fin r → AmbElem m q) :
    (ambTupleSupport u).card ≤ 2 * r := by
  calc (ambTupleSupport u).card
      ≤ ∑ j : Fin r, (ambSupport (u j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin r, 2 := Finset.sum_le_sum fun j _ => card_ambSupport_le (u j)
    _ = 2 * r := by simp [Nat.mul_comm]

/-- Every CFI `r`-tuple touches at most `2 * r` vertices of `K_m`. -/
theorem card_tupleSupport_le {m q r : ℕ} {f : Fin m → ZMod q} (u : Fin r → CFIElem m q f) :
    (tupleSupport u).card ≤ 2 * r :=
  card_ambTupleSupport_le (ambOfElem ∘ u)

/-- Oriented edge connecting distinct vertices `v` and `u`. -/
@[expose] def mkEdge {m : ℕ} (v : Fin m) (u : Nbr m v) : EdgeIdx m :=
  if h : v < u.val then ⟨v, u.val, h⟩
  else ⟨u.val, v, lt_of_le_of_ne (not_lt.mp h) u.property⟩

/-- `mkEdge v u` when `v < u.1`. -/
@[simp] theorem mkEdge_of_lt {m : ℕ} {v : Fin m} {u : Nbr m v} (h : v < u.val) :
    mkEdge v u = ⟨v, u.val, h⟩ := by
  simp [mkEdge, h]

/-- `mkEdge v u` when `u.1 < v`. -/
@[simp] theorem mkEdge_of_gt {m : ℕ} {v : Fin m} {u : Nbr m v} (h : u.val < v) :
    mkEdge v u = ⟨u.val, v, h⟩ := by
  simp [mkEdge, not_lt.mpr (le_of_lt h)]

/-- Two distinct vertices `v₁ ≠ v₂` share the same incident edge `mkEdge v₁ u₁ = mkEdge v₂ u₂`
only when `u₁.1 = v₂` and `u₂.1 = v₁`. -/
theorem mkEdge_eq_of_ne {m : ℕ} {v₁ v₂ : Fin m} (hne : v₁ ≠ v₂)
    {u₁ : Nbr m v₁} {u₂ : Nbr m v₂} (heq : mkEdge v₁ u₁ = mkEdge v₂ u₂) :
    u₁.val = v₂ ∧ u₂.val = v₁ := by
  simp only [mkEdge] at heq
  split_ifs at heq with h1 h2 h2
  · exfalso; exact hne (congrArg EdgeIdx.src heq)
  · exact ⟨congrArg EdgeIdx.dst heq, (congrArg EdgeIdx.src heq).symm⟩
  · exact ⟨congrArg EdgeIdx.src heq, (congrArg EdgeIdx.dst heq).symm⟩
  · exfalso; exact hne (congrArg EdgeIdx.dst heq)

/-- Value of a `1`-chain `c` on the edge connecting `v` to neighbor `u`. -/
@[expose] def chainAt {m q : ℕ} (c : Chain m q) (v : Fin m) (u : Nbr m v) : ZMod q :=
  c (mkEdge v u)

/-- `vertSum (chainAt c v) = boundary c v`. -/
theorem vertSum_chainAt {m q : ℕ} (c : Chain m q) (v : Fin m) :
    vertSum (chainAt c v) = boundary c v := by
  unfold vertSum
  rw [boundary_eq_sum]
  have hfilt : ∑ e : EdgeIdx m, ((if e.src = v then c e else 0) -
      (if e.dst = v then c e else 0)) =
      ∑ e ∈ Finset.univ.filter (fun e : EdgeIdx m => e.src = v ∨ e.dst = v),
        ((if e.src = v then c e else 0) - (if e.dst = v then c e else 0)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.src = v ∨ e.dst = v
    · simp [h]
    · push Not at h
      simp [h.1, h.2]
  rw [hfilt]
  refine Finset.sum_bij (fun u _ => mkEdge v u) ?_ ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkEdge]
    split_ifs <;> simp
  · intro u₁ _ u₂ _ heq
    apply Subtype.ext
    simp only [mkEdge] at heq
    split_ifs at heq with h1 h2 h2
    · exact congrArg EdgeIdx.dst heq
    · exfalso
      have hv : v = u₂.val := congrArg EdgeIdx.src heq
      exact u₂.property hv.symm
    · exfalso
      have hv : u₁.val = v := congrArg EdgeIdx.src heq
      exact u₁.property hv
    · exact congrArg EdgeIdx.src heq
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with h1 | h2
    · have hne : e.dst ≠ v := fun h => ne_of_lt e.lt (h1.trans h.symm)
      refine ⟨⟨e.dst, hne⟩, Finset.mem_univ _, ?_⟩
      apply EdgeIdx.ext
      · have hlt : v < e.dst := h1 ▸ e.lt
        simp only [mkEdge, hlt, ↓reduceDIte]; exact h1.symm
      · have hlt : v < e.dst := h1 ▸ e.lt
        simp only [mkEdge, hlt, ↓reduceDIte]
    · have hne : e.src ≠ v := fun h => ne_of_lt e.lt (h.trans h2.symm)
      refine ⟨⟨e.src, hne⟩, Finset.mem_univ _, ?_⟩
      apply EdgeIdx.ext
      · have hnlt : ¬ (v < e.src) := not_lt.mpr (le_of_lt (h2 ▸ e.lt))
        simp only [mkEdge, hnlt, ↓reduceDIte]
      · have hnlt : ¬ (v < e.src) := not_lt.mpr (le_of_lt (h2 ▸ e.lt))
        simp only [mkEdge, hnlt, ↓reduceDIte]; exact h2.symm
  · intro u _
    by_cases hlt : v < u.val
    · have hne : u.val ≠ v := ne_of_gt hlt
      simp [chainAt, mkEdge, hlt, hne]
    · have hne : u.val ≠ v := u.property
      simp [chainAt, mkEdge, hlt, hne]

/-- Additive action of a `1`-chain `c : Chain m q` on `AmbElem m q`. -/
@[expose] def ambShift {m q : ℕ} (c : Chain m q) : AmbElem m q → AmbElem m q
  | .inl ⟨v, α⟩ => .inl ⟨v, fun u => α u + chainAt c v u⟩
  | .inr ⟨e, a⟩ => .inr ⟨e, a + c e⟩

/-- `ambShift 0 = id`. -/
@[simp] theorem ambShift_zero {m q : ℕ} (x : AmbElem m q) : ambShift (0 : Chain m q) x = x := by
  rcases x with ⟨v, α⟩ | ⟨e, a⟩
  · simp [ambShift, chainAt]
  · simp [ambShift]

/-- `ambShift (c₁ + c₂) x = ambShift c₁ (ambShift c₂ x)`. -/
theorem ambShift_add {m q : ℕ} (c₁ c₂ : Chain m q) (x : AmbElem m q) :
    ambShift (c₁ + c₂) x = ambShift c₁ (ambShift c₂ x) := by
  rcases x with ⟨v, α⟩ | ⟨e, a⟩
  · simp only [ambShift, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    funext u
    simp only [chainAt, Pi.add_apply]
    ring
  · simp only [ambShift, Sum.inr.injEq, Prod.mk.injEq, true_and, Pi.add_apply]
    ring

/-- `ambShift c` preserves `ambSupport`. -/
@[simp] theorem ambSupport_ambShift {m q : ℕ} (c : Chain m q) (x : AmbElem m q) :
    ambSupport (ambShift c x) = ambSupport x := by
  rcases x with ⟨v, α⟩ | ⟨e, a⟩ <;> rfl

/-- `ambShift c₁ x = ambShift c₂ x` whenever `c₁` and `c₂` agree on edges touching
`ambSupport x`. -/
theorem ambShift_eq_of_eq_on {m q : ℕ} {U : Finset (Fin m)} {c₁ c₂ : Chain m q}
    (heq : ∀ e : EdgeIdx m, (e.src ∈ U ∨ e.dst ∈ U) → c₁ e = c₂ e)
    {x : AmbElem m q} (hx : ambSupport x ⊆ U) :
    ambShift c₁ x = ambShift c₂ x := by
  rcases x with ⟨v, α⟩ | ⟨e, a⟩
  · have hv : v ∈ U := hx (Finset.mem_singleton_self v)
    simp only [ambShift, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    funext u
    congr 1
    apply heq
    simp only [mkEdge]
    split_ifs <;> simp [hv]
  · have he1 : e.src ∈ U := hx (Finset.mem_insert_self _ _)
    simp only [ambShift, Sum.inr.injEq, Prod.mk.injEq, true_and]
    rw [heq e (Or.inl he1)]

/-- `ambShift (projChain U c) x = ambShift c x` whenever `ambSupport x ⊆ U`. -/
theorem ambShift_projChain {m q : ℕ} {U : Finset (Fin m)} (c : Chain m q)
    {x : AmbElem m q} (hx : ambSupport x ⊆ U) :
    ambShift (projChain U c) x = ambShift c x :=
  ambShift_eq_of_eq_on (fun _ he => projChain_apply_of_mem U c he) hx

/-- Action of a `1`-chain `c` shifting `CFIElem m q f` to `CFIElem m q g` when
`∀ v, f v + boundary c v = g v`. -/
@[expose] def shiftElem {m q : ℕ} {f g : Fin m → ZMod q} (c : Chain m q)
    (hbd : ∀ v, f v + boundary c v = g v) : CFIElem m q f → CFIElem m q g
  | .inl ⟨v, α⟩ => .inl ⟨v, ⟨fun u => α.val u + chainAt c v u, by
      have h1 : (fun u => α.val u + chainAt c v u) = α.val + chainAt c v := rfl
      rw [h1, vertSum_add, α.property, vertSum_chainAt, hbd v]⟩⟩
  | .inr ⟨e, a⟩ => .inr ⟨e, a + c e⟩

/-- `shiftElem` commutes with the inclusion `ambOfElem`. -/
theorem ambOfElem_shiftElem {m q : ℕ} {f g : Fin m → ZMod q} (c : Chain m q)
    (hbd : ∀ v, f v + boundary c v = g v) (x : CFIElem m q f) :
    ambOfElem (shiftElem c hbd x) = ambShift c (ambOfElem x) := by
  rcases x with ⟨v, α⟩ | ⟨e, a⟩ <;> rfl

/-- `shiftElem` as a bijection `CFIElem m q f ≃ CFIElem m q g`. -/
def shiftElemEquiv {m q : ℕ} {f g : Fin m → ZMod q} (c : Chain m q)
    (hbd : ∀ v, f v + boundary c v = g v) : CFIElem m q f ≃ CFIElem m q g where
  toFun := shiftElem c hbd
  invFun := shiftElem (-c) (fun v => by rw [boundary_neg, ← hbd v]; ring)
  left_inv x := ambOfElem_injective (by
    rw [ambOfElem_shiftElem, ambOfElem_shiftElem, ← ambShift_add, neg_add_cancel, ambShift_zero])
  right_inv y := ambOfElem_injective (by
    rw [ambOfElem_shiftElem, ambOfElem_shiftElem, ← ambShift_add, add_neg_cancel, ambShift_zero])

/-- Underlying function of `shiftElemEquiv c hbd` is `shiftElem c hbd`. -/
@[simp] theorem shiftElemEquiv_apply {m q : ℕ} {f g : Fin m → ZMod q} (c : Chain m q)
    (hbd : ∀ v, f v + boundary c v = g v) (x : CFIElem m q f) :
    shiftElemEquiv c hbd x = shiftElem c hbd x := by
  rfl

/-! ### 2. Nonemptiness, Cardinality, and Abelian-Colored CFI Structures -/

/-- Every vertex gadget `VertGadget m q f v` is nonempty whenever `m ≥ 2`. -/
theorem nonempty_vertGadget {m q : ℕ} (hm : 2 ≤ m) (f : Fin m → ZMod q) (v : Fin m) :
    Nonempty (VertGadget m q f v) := by
  classical
  have hex : ∃ u₀ : Fin m, u₀ ≠ v := by
    by_cases hv0 : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  obtain ⟨u₀, hu₀⟩ := hex
  let u₀' : Nbr m v := ⟨u₀, hu₀⟩
  let α : Nbr m v → ZMod q := fun u =>
    if u = u₀' then (if v < u₀ then f v else -f v) else 0
  refine ⟨⟨α, ?_⟩⟩
  unfold vertSum
  rw [Finset.sum_eq_single u₀']
  · simp only [α, ↓reduceIte, u₀']
    split_ifs <;> ring
  · intro u _ hne
    simp [α, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Translation by a fixed basepoint identifies `VertGroup m q v` bijectively with
`VertGadget m q f v` whenever `m ≥ 2`. -/
noncomputable def vertGroupToGadgetEquiv {m q : ℕ} (hm : 2 ≤ m) (f : Fin m → ZMod q) (v : Fin m) :
    VertGroup m q v ≃ VertGadget m q f v :=
  let α₀ := (nonempty_vertGadget hm f v).some
  { toFun := fun δ => ⟨α₀.val +
      δ.val, by rw [vertSum_add, α₀.property, δ.property, Pi.zero_apply, add_zero]⟩
    invFun := fun α => ⟨α.val - α₀.val, by
      rw [sub_eq_add_neg, vertSum_add, vertSum_neg, α.property, α₀.property, add_neg_cancel]; rfl⟩
    left_inv := fun δ => Subtype.ext (by ext u; simp)
    right_inv := fun α => Subtype.ext (by ext u; simp) }

/-- The cardinality of `VertGadget m q f v` is independent of `f` (for `m ≥ 2`). -/
theorem card_vertGadget_eq {m q : ℕ} [NeZero q] (hm : 2 ≤ m) (f : Fin m → ZMod q) (v : Fin m) :
    Fintype.card (VertGadget m q f v) = Fintype.card (VertGroup m q v) :=
  (Fintype.card_congr (vertGroupToGadgetEquiv hm f v)).symm

/-- The cardinality of `CFIElem m q f` is independent of `f` (for `m ≥ 2`). -/
theorem card_cfiElem_eq {m q : ℕ} [NeZero q] (hm : 2 ≤ m) (f g : Fin m → ZMod q) :
    Fintype.card (CFIElem m q f) = Fintype.card (CFIElem m q g) := by
  simp only [CFIElem, Fintype.card_sum, Fintype.card_sigma]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [card_vertGadget_eq hm f v, card_vertGadget_eq hm g v]

/-- Canonical linear color index of a CFI element: vertices `0, …, m - 1` precede edges
`m, …, m + |EdgeIdx m| - 1`. -/
@[expose] noncomputable def cfiColorKey {m q : ℕ} {f : Fin m → ZMod q} :
    CFIElem m q f → Fin (m + Fintype.card (EdgeIdx m))
  | .inl ⟨v, _⟩ => Fin.castAdd _ v
  | .inr ⟨e, _⟩ => Fin.natAdd m (Fintype.equivFin (EdgeIdx m) e)

/-- Color key of a vertex gadget at `v` is `Fin.castAdd _ v`. -/
@[simp] theorem cfiColorKey_inl {m q : ℕ} {f : Fin m → ZMod q} (v : Fin m)
    (α : VertGadget m q f v) :
    cfiColorKey (f := f) (.inl ⟨v, α⟩) = Fin.castAdd (Fintype.card (EdgeIdx m)) v := rfl

/-- Color key of an edge gadget at `e` is `Fin.natAdd m (Fintype.equivFin (EdgeIdx m) e)`. -/
@[simp] theorem cfiColorKey_inr {m q : ℕ} {f : Fin m → ZMod q} (e : EdgeIdx m) (a : ZMod q) :
    cfiColorKey (f := f) (.inr ⟨e, a⟩) = Fin.natAdd m (Fintype.equivFin (EdgeIdx m) e) := rfl

/-- Canonical `f`-independent enumeration of `VertGroup m q v`. -/
noncomputable def vertGroupEnum (m q : ℕ) [NeZero q] (v : Fin m) :
    Fin (Fintype.card (VertGroup m q v)) ≃ VertGroup m q v :=
  (Fintype.equivFin (VertGroup m q v)).symm

/-- Vertex-to-edge incidence relation in a cyclic `ZMod q` CFI structure. -/
@[expose] def cfiEdge {m q : ℕ} {f : Fin m → ZMod q} : CFIElem m q f → CFIElem m q f → Prop
  | .inl ⟨v, α⟩, .inr ⟨e, a⟩ => ∃ u : Nbr m v, mkEdge v u = e ∧ α.val u = a
  | _, _ => False

/-- Characterization of `cfiEdge` between a vertex gadget and an edge gadget. -/
theorem cfiEdge_inl_inr {m q : ℕ} {f : Fin m → ZMod q} (v : Fin m) (α : VertGadget m q f v)
    (e : EdgeIdx m) (a : ZMod q) :
    cfiEdge (f := f) (.inl ⟨v, α⟩) (.inr ⟨e, a⟩) ↔ ∃ u : Nbr m v, mkEdge v u = e ∧ α.val u = a :=
  Iff.rfl

/-- Two vertex gadgets are never incident under `cfiEdge`. -/
@[simp] theorem cfiEdge_inl_inl {m q : ℕ} {f : Fin m → ZMod q}
    (x y : Σ v : Fin m, VertGadget m q f v) :
    ¬ cfiEdge (f := f) (.inl x) (.inl y) := id

/-- An edge gadget is never the left argument of `cfiEdge`. -/
@[simp] theorem cfiEdge_inr_inl {m q : ℕ} {f : Fin m → ZMod q}
    (p : EdgeIdx m × ZMod q) (y : Σ v : Fin m, VertGadget m q f v) :
    ¬ cfiEdge (f := f) (.inr p) (.inl y) := id

/-- Two edge gadgets are never incident under `cfiEdge`. -/
@[simp] theorem cfiEdge_inr_inr {m q : ℕ} {f : Fin m → ZMod q}
    (p₁ p₂ : EdgeIdx m × ZMod q) :
    ¬ cfiEdge (f := f) (.inr p₁) (.inr p₂) := id

/-- Relation interpretations of the cyclic `ZMod (2 ^ i)` CFI structure `cfiStruct m i f`. -/
@[expose] noncomputable def cfiRelMap (m i : ℕ) (f : Fin m → ZMod (2 ^ i)) :
    (r : (abelianColoredSig cfiSig).Rel) →
    Set (Tuple (CFIElem m (2 ^ i) f) ((abelianColoredSig cfiSig).arity r))
  | .base false => {(xs, _) | cfiEdge (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)}
  | .base true => {(xs, _) | (xs ⟨0, by decide⟩).isLeft}
  | .preord => {(xs, _) |
      (cfiColorKey (xs ⟨0, by decide⟩)).val ≤ (cfiColorKey (xs ⟨1, by decide⟩)).val}
  | .phi => {(xs, ns) |
      (∃ (v : Fin m) (α β : VertGadget m (2 ^ i) f v)
          (hj : (ns ⟨1, by decide⟩).val < Fintype.card (VertGroup m (2 ^ i) v)),
        (ns ⟨0, by decide⟩).val = v.val ∧
        xs ⟨0, by decide⟩ = .inl ⟨v, α⟩ ∧ xs ⟨1, by decide⟩ = .inl ⟨v, β⟩ ∧
        β.val = α.val + (vertGroupEnum m (2 ^ i) v ⟨(ns ⟨1, by decide⟩).val, hj⟩).val) ∨
      (∃ (e : EdgeIdx m) (a b : ZMod (2 ^ i)),
        (ns ⟨0, by decide⟩).val = m + (Fintype.equivFin (EdgeIdx m) e).val ∧
        (ns ⟨1, by decide⟩).val < 2 ^ i ∧
        xs ⟨0, by decide⟩ = .inr ⟨e, a⟩ ∧ xs ⟨1, by decide⟩ = .inr ⟨e, b⟩ ∧
        b = a + ((ns ⟨1, by decide⟩).val : ZMod (2 ^ i)))}

/-- The cyclic `ZMod (2 ^ i)` CFI structure over `K_m` with twist `f`, equipped with abelian
colors. -/
@[expose] noncomputable def cfiStruct (m i : ℕ) (f : Fin m → ZMod (2 ^ i)) :
    TwoSortedStructure.{0} (abelianColoredSig cfiSig) where
  A := CFIElem m (2 ^ i) f
  fintypeA := inferInstance
  decidableEqA := Classical.decEq _
  relMap := cfiRelMap m i f

/-- Characterization of `(cfiStruct m i f).relMap .phi`. -/
theorem cfiStruct_phi_iff {m i : ℕ} {f : Fin m → ZMod (2 ^ i)}
    (xs : Fin 2 → (cfiStruct m i f).A) (ns : Fin 2 → NumSort (cfiStruct m i f).A) :
    (xs, ns) ∈ (cfiStruct m i f).relMap .phi ↔
      (∃ (v : Fin m) (α β : VertGadget m (2 ^ i) f v)
          (hj : (ns ⟨1, by decide⟩).val < Fintype.card (VertGroup m (2 ^ i) v)),
        (ns ⟨0, by decide⟩).val = v.val ∧
        xs ⟨0, by decide⟩ = .inl ⟨v, α⟩ ∧ xs ⟨1, by decide⟩ = .inl ⟨v, β⟩ ∧
        β.val = α.val + (vertGroupEnum m (2 ^ i) v ⟨(ns ⟨1, by decide⟩).val, hj⟩).val) ∨
      (∃ (e : EdgeIdx m) (a b : ZMod (2 ^ i)),
        (ns ⟨0, by decide⟩).val = m + (Fintype.equivFin (EdgeIdx m) e).val ∧
        (ns ⟨1, by decide⟩).val < 2 ^ i ∧
        xs ⟨0, by decide⟩ = .inr ⟨e, a⟩ ∧ xs ⟨1, by decide⟩ = .inr ⟨e, b⟩ ∧
        b = a + ((ns ⟨1, by decide⟩).val : ZMod (2 ^ i))) :=
  Iff.rfl

/-- Characterization of `preordRel` on `cfiStruct m i f`. -/
theorem cfiStruct_preord_iff {m i : ℕ} {f : Fin m → ZMod (2 ^ i)}
    (a b : (cfiStruct m i f).A) :
    preordRel (cfiStruct m i f) a b ↔ (cfiColorKey (f := f) a).val ≤ (cfiColorKey (f := f) b).val :=
  Iff.rfl

/-- Characterization of `phiSlice` on `cfiStruct m i f`. -/
theorem cfiStruct_phiSlice_iff {m i : ℕ} {f : Fin m → ZMod (2 ^ i)}
    (c j : NumSort (cfiStruct m i f).A) (x y : (cfiStruct m i f).A) :
    (x, y) ∈ phiSlice (cfiStruct m i f) c j ↔
      (∃ (v : Fin m) (α β : VertGadget m (2 ^ i) f v)
          (hj : j.val < Fintype.card (VertGroup m (2 ^ i) v)),
        c.val = v.val ∧ x = .inl ⟨v, α⟩ ∧ y = .inl ⟨v, β⟩ ∧
        β.val = α.val + (vertGroupEnum m (2 ^ i) v ⟨j.val, hj⟩).val) ∨
      (∃ (e : EdgeIdx m) (a b : ZMod (2 ^ i)),
        c.val = m + (Fintype.equivFin (EdgeIdx m) e).val ∧
        j.val < 2 ^ i ∧ x = .inr ⟨e, a⟩ ∧ y = .inr ⟨e, b⟩ ∧
        b = a + (j.val : ZMod (2 ^ i))) :=
  Iff.rfl

/-- Finite canonical `Fin`-domain copy of `cfiStruct m i f`. -/
noncomputable def cfiFinStruct (m i : ℕ) (f : Fin m → ZMod (2 ^ i)) :
    FinStructure (abelianColoredSig cfiSig) (Fintype.card (cfiStruct m i f).A) :=
  let e : (cfiStruct m i f).A ≃ Fin (Fintype.card (cfiStruct m i f).A) :=
    Fintype.equivFin (cfiStruct m i f).A
  fun r => (mapTuple e.symm) ⁻¹' (cfiStruct m i f).relMap r

/-- `cfiFinStruct m i f` is canonically isomorphic to `cfiStruct m i f`. -/
noncomputable def cfiFinStructIso (m i : ℕ) (f : Fin m → ZMod (2 ^ i)) :
    TwoSortedIso (cfiFinStruct m i f).toTwoSorted (cfiStruct m i f) :=
  let e : (cfiStruct m i f).A ≃ Fin (Fintype.card (cfiStruct m i f).A) :=
    Fintype.equivFin (cfiStruct m i f).A
  { toEquiv := e.symm
    map_rel_iff' := fun r xs ns => by
      change (e.symm ∘ xs, Fin.cast _ ∘ ns) ∈ (cfiStruct m i f).relMap r ↔
        (e.symm ∘ xs, Fin.cast _ ∘ ns) ∈ (cfiStruct m i f).relMap r
      rfl }

/-- `shiftElemEquiv c hbd` is an isomorphism `cfiStruct m i f ≃ cfiStruct m i g`. -/
noncomputable def shiftElemIso {m i : ℕ} {f g : Fin m → ZMod (2 ^ i)} (c : Chain m (2 ^ i))
    (hbd : ∀ v, f v + boundary c v = g v) :
    TwoSortedIso (cfiStruct m i f) (cfiStruct m i g) where
  toEquiv := shiftElemEquiv c hbd
  map_rel_iff' r xs ns := by
    cases r with
    | base b =>
      cases b
      · change cfiEdge (shiftElem c hbd (xs ⟨0, by decide⟩))
            (shiftElem c hbd (xs ⟨1, by decide⟩)) ↔
          cfiEdge (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)
        rcases h0 : xs ⟨0, by decide⟩ with ⟨v, α⟩ | ⟨e₀, a₀⟩ <;>
          rcases h1 : xs ⟨1, by decide⟩ with ⟨v₁, α₁⟩ | ⟨e, a⟩ <;>
          simp only [shiftElem, cfiEdge]
        constructor
        · rintro ⟨u, rfl, hval⟩
          refine ⟨u, rfl, ?_⟩
          exact add_right_cancel hval
        · rintro ⟨u, rfl, hval⟩
          exact ⟨u, rfl, by simp [chainAt, hval]⟩
      · change (shiftElem c hbd (xs ⟨0, by decide⟩)).isLeft ↔ (xs ⟨0, by decide⟩).isLeft
        rcases xs ⟨0, by decide⟩ with ⟨v, α⟩ | ⟨e, a⟩ <;> rfl
    | preord =>
      let x0 : CFIElem m (2 ^ i) f := xs ⟨0, by decide⟩
      let x1 : CFIElem m (2 ^ i) f := xs ⟨1, by decide⟩
      change (cfiColorKey (shiftElem c hbd x0)).val ≤ (cfiColorKey (shiftElem c hbd x1)).val ↔
        (cfiColorKey x0).val ≤ (cfiColorKey x1).val
      have hk : ∀ x : CFIElem m (2 ^ i) f, cfiColorKey (shiftElem c hbd x) = cfiColorKey x := by
        rintro (⟨v, α⟩ | ⟨e, a⟩) <;> rfl
      rw [hk x0, hk x1]
    | phi =>
      let xs' : Fin 2 → CFIElem m (2 ^ i) f := xs
      let ns' : Fin 2 → NumSort (cfiStruct m i f).A := ns
      have hcard_fg : Fintype.card (cfiStruct m i f).A + 1 =
          Fintype.card (cfiStruct m i g).A + 1 :=
        congrArg (· + 1) (Fintype.card_congr (shiftElemEquiv c hbd))
      refine (cfiStruct_phi_iff (fun z => shiftElem c hbd (xs' z))
          (fun z => Fin.cast hcard_fg (ns' z))).trans
        (Iff.trans ?_ (cfiStruct_phi_iff xs' ns').symm)
      dsimp only [Fin.val_cast]
      generalize xs' ⟨0, by decide⟩ = x0
      generalize xs' ⟨1, by decide⟩ = x1
      refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rintro ⟨v, α, β, hj, hn0, hx0, hx1, hsum⟩
        rcases x0 with ⟨v₀, α₀⟩ | ⟨e₀, a₀⟩
        · rcases x1 with ⟨v₁, α₁⟩ | ⟨e₁, a₁⟩
          · simp only [shiftElem] at hx0 hx1
            rcases Sigma.mk.inj (Sum.inl.inj hx0) with ⟨hv0, hα⟩
            subst v₀
            rcases Sigma.mk.inj (Sum.inl.inj hx1) with ⟨hv1, hβ⟩
            subst v₁
            have hα' : α.val = fun u => α₀.val u + chainAt c v u :=
              (congrArg Subtype.val (eq_of_heq hα)).symm
            have hβ' : β.val = fun u => α₁.val u + chainAt c v u :=
              (congrArg Subtype.val (eq_of_heq hβ)).symm
            refine ⟨v, α₀, α₁, hj, hn0, rfl, rfl, ?_⟩
            funext u
            have hu := congrFun hsum u
            rw [hα', hβ'] at hu
            simp only [Pi.add_apply] at hu ⊢
            exact add_right_cancel (by rw [hu]; ring)
          · simp [shiftElem] at hx1
        · simp [shiftElem] at hx0
      · rintro ⟨v, α, β, hj, hn0, hx0, hx1, hsum⟩
        rw [hx0, hx1]
        refine ⟨v, _, _, hj, hn0, rfl, rfl, ?_⟩
        funext u
        have hu := congrFun hsum u
        simp only [Pi.add_apply] at hu ⊢
        rw [hu]; ring
      · rintro ⟨e, a, b, hn0, hn1, hx0, hx1, hsum⟩
        rcases x0 with ⟨v₀, α₀⟩ | ⟨e₀, a₀⟩
        · simp [shiftElem] at hx0
        · rcases x1 with ⟨v₁, α₁⟩ | ⟨e₁, a₁⟩
          · simp [shiftElem] at hx1
          · simp only [shiftElem] at hx0 hx1
            rcases Prod.mk.inj (Sum.inr.inj hx0) with ⟨he0, ha0⟩
            rcases Prod.mk.inj (Sum.inr.inj hx1) with ⟨he1, ha1⟩
            subst e₀; subst e₁; subst a; subst b
            refine ⟨e, a₀, a₁, hn0, hn1, rfl, rfl, ?_⟩
            exact add_right_cancel (by rw [hsum]; ring)
      · rintro ⟨e, a, b, hn0, hn1, hx0, hx1, hsum⟩
        rw [hx0, hx1]
        refine ⟨e, a + c e, b + c e, hn0, hn1, rfl, rfl, ?_⟩
        rw [hsum]; ring

/-- Underlying equivalence of `shiftElemIso c hbd` is `shiftElemEquiv c hbd`. -/
@[simp] theorem shiftElemIso_toEquiv {m i : ℕ} {f g : Fin m → ZMod (2 ^ i)} (c : Chain m (2 ^ i))
    (hbd : ∀ v, f v + boundary c v = g v) :
    (shiftElemIso c hbd).toEquiv = shiftElemEquiv c hbd := by
  rfl

/-! ### 3. Verification of `HasAbelianColors` and Non-Isomorphism -/

private theorem rawColorIdx_cfiStruct {m i : ℕ} (hm : 2 ≤ m) (f : Fin m → ZMod (2 ^ i))
    (x : (cfiStruct m i f).A) :
    rawColorIdx (cfiStruct m i f) x = (cfiColorKey (f := f) x).val := by
  classical
  have hsurj : ∀ k : Fin (m + Fintype.card (EdgeIdx m)),
      ∃ y : (cfiStruct m i f).A, cfiColorKey (f := f) y = k := by
    intro k
    by_cases hk : k.val < m
    · let v : Fin m := ⟨k.val, hk⟩
      obtain ⟨α⟩ := nonempty_vertGadget hm f v
      refine ⟨.inl ⟨v, α⟩, Fin.ext ?_⟩
      simp [cfiColorKey, v]
    · let j : Fin (Fintype.card (EdgeIdx m)) := ⟨k.val - m, by omega⟩
      let e : EdgeIdx m := (Fintype.equivFin (EdgeIdx m)).symm j
      refine ⟨.inr ⟨e, 0⟩, Fin.ext ?_⟩
      simp only [cfiColorKey, Fin.val_natAdd, e, Equiv.apply_symm_apply, j]
      omega
  have hsame : ∀ a b : (cfiStruct m i f).A,
      sameColorRel (cfiStruct m i f) a b ↔ cfiColorKey (f := f) a = cfiColorKey (f := f) b := by
    intro a b
    change preordRel (cfiStruct m i f) a b ∧ preordRel (cfiStruct m i f) b a ↔ _
    rw [cfiStruct_preord_iff, cfiStruct_preord_iff]
    exact ⟨fun ⟨h1, h2⟩ => Fin.ext (le_antisymm h1 h2), fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  have hstrict : ∀ a b : (cfiStruct m i f).A,
      strictPreordRel (cfiStruct m i f) a b ↔
        (cfiColorKey (f := f) a).val < (cfiColorKey (f := f) b).val := by
    intro a b
    change preordRel (cfiStruct m i f) a b ∧ ¬ preordRel (cfiStruct m i f) b a ↔ _
    rw [cfiStruct_preord_iff, cfiStruct_preord_iff, not_le]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨le_of_lt h, h⟩⟩
  rw [rawColorIdx_eq]
  let cls : (cfiStruct m i f).A → Finset (cfiStruct m i f).A := fun b =>
    Finset.univ.filter (fun c => sameColorRel (cfiStruct m i f) b c)
  have himgEq :
      (@Finset.image _ _ (Classical.decEq _)
        (fun b => @Finset.filter _ (fun c => sameColorRel (cfiStruct m i f) b c)
          (Classical.decPred _) Finset.univ)
        (@Finset.filter _ (fun b => strictPreordRel (cfiStruct m i f) b x)
          (Classical.decPred _) Finset.univ)) =
      (Finset.univ.filter (fun b => strictPreordRel (cfiStruct m i f) b x)).image cls := by
    ext s; simp only [cls, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [himgEq]
  have hbij :
      ((Finset.univ.filter (fun b => strictPreordRel (cfiStruct m i f) b x)).image cls).card =
      (Finset.univ.filter (fun k : Fin (m + Fintype.card (EdgeIdx m))
        => k.val < (cfiColorKey (f := f) x).val)).card := by
    refine Finset.card_bij (fun s hs =>
      cfiColorKey (f := f) (Finset.mem_image.mp hs).choose) ?_ ?_ ?_
    · intro s hs
      have hspec := (Finset.mem_image.mp hs).choose_spec
      have hb := (Finset.mem_filter.mp hspec.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hstrict _ _).mp hb⟩
    · intro s₁ hs₁ s₂ hs₂ hEq
      have h1 := (Finset.mem_image.mp hs₁).choose_spec
      have h2 := (Finset.mem_image.mp hs₂).choose_spec
      set a₁ : (cfiStruct m i f).A := (Finset.mem_image.mp hs₁).choose
      set a₂ : (cfiStruct m i f).A := (Finset.mem_image.mp hs₂).choose
      rw [← h1.2, ← h2.2]
      ext c
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsame a₁ c, hsame a₂ c, hEq]
    · intro k hk
      obtain ⟨y, hy⟩ := hsurj k
      have hy_lt : strictPreordRel (cfiStruct m i f) y x :=
        (hstrict y x).mpr (by rw [hy]; exact (Finset.mem_filter.mp hk).2)
      have hmem : cls y ∈
          (Finset.univ.filter (fun b => strictPreordRel (cfiStruct m i f) b x)).image cls :=
        Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_lt⟩, rfl⟩
      refine ⟨cls y, hmem, ?_⟩
      have hspec := (Finset.mem_image.mp hmem).choose_spec
      set a : (cfiStruct m i f).A := (Finset.mem_image.mp hmem).choose
      have hy_in : y ∈ cls y := by
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsame y y).mpr rfl
      rw [← hspec.2] at hy_in
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hy_in
      exact ((hsame a y).mp hy_in).trans hy
  rw [hbij]
  have hbij2 : (Finset.univ.filter (fun k : Fin (m + Fintype.card (EdgeIdx m)) =>
      k.val < (cfiColorKey (f := f) x).val)).card =
      (Finset.range (cfiColorKey (f := f) x).val).card := by
    refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro n hn
      have hlt := Finset.mem_range.mp hn
      exact ⟨⟨n, lt_trans hlt (cfiColorKey (f := f) x).isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hbij2, Finset.card_range]

private theorem colorCount_cfiStruct {m i : ℕ} (hm : 2 ≤ m) (f : Fin m → ZMod (2 ^ i)) :
    colorCount (cfiStruct m i f) = m + Fintype.card (EdgeIdx m) := by
  classical
  have hsurj : ∀ k : Fin (m + Fintype.card (EdgeIdx m)),
      ∃ y : (cfiStruct m i f).A, cfiColorKey (f := f) y = k := by
    intro k
    by_cases hk : k.val < m
    · let v : Fin m := ⟨k.val, hk⟩
      obtain ⟨α⟩ := nonempty_vertGadget hm f v
      exact ⟨.inl ⟨v, α⟩, Fin.ext (by simp [cfiColorKey, v])⟩
    · let j : Fin (Fintype.card (EdgeIdx m)) := ⟨k.val - m, by omega⟩
      let e : EdgeIdx m := (Fintype.equivFin (EdgeIdx m)).symm j
      refine ⟨.inr ⟨e, 0⟩, Fin.ext ?_⟩
      simp only [cfiColorKey, Fin.val_natAdd, e, Equiv.apply_symm_apply, j]
      omega
  have hsame : ∀ a b : (cfiStruct m i f).A,
      sameColorRel (cfiStruct m i f) a b ↔ cfiColorKey (f := f) a = cfiColorKey (f := f) b := by
    intro a b
    change preordRel (cfiStruct m i f) a b ∧ preordRel (cfiStruct m i f) b a ↔ _
    rw [cfiStruct_preord_iff, cfiStruct_preord_iff]
    exact ⟨fun ⟨h1, h2⟩ => Fin.ext (le_antisymm h1 h2), fun h => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
  rw [colorCount_eq]
  let cls : (cfiStruct m i f).A → Finset (cfiStruct m i f).A := fun b =>
    Finset.univ.filter (fun c => sameColorRel (cfiStruct m i f) b c)
  have himgEq :
      (@Finset.image _ _ (Classical.decEq _)
        (fun b : (cfiStruct m i f).A =>
          @Finset.filter _ (fun c => sameColorRel (cfiStruct m i f) b c)
            (Classical.decPred _) Finset.univ)
        Finset.univ) = Finset.univ.image cls := by
    ext s; simp only [cls, Finset.mem_image, Finset.mem_univ, true_and]
  rw [himgEq]
  have hbij : (Finset.univ.image cls).card =
      (Finset.univ : Finset (Fin (m + Fintype.card (EdgeIdx m)))).card := by
    refine Finset.card_bij (fun s hs =>
        cfiColorKey (f := f) (Finset.mem_image.mp hs).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ hEq
      have h1 := (Finset.mem_image.mp hs₁).choose_spec
      have h2 := (Finset.mem_image.mp hs₂).choose_spec
      set a₁ : (cfiStruct m i f).A := (Finset.mem_image.mp hs₁).choose
      set a₂ : (cfiStruct m i f).A := (Finset.mem_image.mp hs₂).choose
      rw [← h1.2, ← h2.2]
      ext c
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsame a₁ c, hsame a₂ c, hEq]
    · intro k _
      obtain ⟨y, hy⟩ := hsurj k
      have hmem : cls y ∈ Finset.univ.image cls := Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      refine ⟨cls y, hmem, ?_⟩
      have hspec := (Finset.mem_image.mp hmem).choose_spec
      set a : (cfiStruct m i f).A := (Finset.mem_image.mp hmem).choose
      have hy_in : y ∈ cls y := by
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsame y y).mpr rfl
      rw [← hspec.2] at hy_in
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hy_in
      exact ((hsame a y).mp hy_in).trans hy
  exact hbij.trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- Every cyclic `ZMod (2 ^ i)` CFI structure over `K_m` (`m ≥ 2`) satisfies `HasAbelianColors`. -/
theorem cfiStruct_hasAbelianColors {m i : ℕ} (hm : 2 ≤ m) (f : Fin m → ZMod (2 ^ i)) :
    HasAbelianColors (cfiStruct m i f) := by
  have hraw : ∀ x : (cfiStruct m i f).A,
      rawColorIdx (cfiStruct m i f) x = (cfiColorKey (f := f) x).val :=
    rawColorIdx_cfiStruct hm f
  have hcnt : colorCount (cfiStruct m i f) = m + Fintype.card (EdgeIdx m) :=
    colorCount_cfiStruct hm f
  have hmem_v : ∀ (v : Fin m) (α : VertGadget m (2 ^ i) f v),
      (Sum.inl ⟨v, α⟩ : (cfiStruct m i f).A) ∈ colorClass (cfiStruct m i f) v.val := fun v α =>
    (hraw (.inl ⟨v, α⟩)).trans rfl
  have hmem_e : ∀ (e : EdgeIdx m) (a : ZMod (2 ^ i)),
      (Sum.inr ⟨e, a⟩ : (cfiStruct m i f).A) ∈
        colorClass (cfiStruct m i f) (m + (Fintype.equivFin (EdgeIdx m) e).val) := fun e a =>
    (hraw (.inr ⟨e, a⟩)).trans rfl
  let hclass_v : ∀ (v : Fin m), colorClass (cfiStruct m i f) v.val ≃ VertGadget m (2 ^ i) f v :=
    fun v =>
    { toFun := fun ⟨x, hx⟩ => by
        rw [mem_colorClass, hraw] at hx
        match x with
        | .inl ⟨v', α⟩ =>
          have hv : v' = v := Fin.ext (by simpa [cfiColorKey] using hx)
          exact hv ▸ α
        | .inr ⟨e, _⟩ =>
          exfalso; simp only [cfiColorKey, Fin.val_natAdd] at hx; omega
      invFun := fun α => ⟨.inl ⟨v, α⟩, hmem_v v α⟩
      left_inv := fun ⟨x, hx⟩ => by
        rw [mem_colorClass, hraw] at hx
        match x with
        | .inl ⟨v', α⟩ =>
          have hv : v' = v := Fin.ext (by simpa [cfiColorKey] using hx)
          subst hv; rfl
        | .inr ⟨e, _⟩ =>
          exfalso; simp only [cfiColorKey, Fin.val_natAdd] at hx; omega
      right_inv := fun α => rfl }
  let hclass_e : ∀ (e : EdgeIdx m),
      colorClass (cfiStruct m i f) (m + (Fintype.equivFin (EdgeIdx m) e).val) ≃ ZMod (2 ^ i) :=
    fun e =>
    { toFun := fun ⟨x, hx⟩ => by
        rw [mem_colorClass, hraw] at hx
        match x with
        | .inl ⟨v', _⟩ =>
          exfalso; simp only [cfiColorKey, Fin.val_castAdd] at hx; omega
        | .inr ⟨e', a⟩ =>
          exact a
      invFun := fun a => ⟨.inr ⟨e, a⟩, hmem_e e a⟩
      left_inv := fun ⟨x, hx⟩ => by
        rw [mem_colorClass, hraw] at hx
        match x with
        | .inl ⟨v', _⟩ =>
          exfalso; simp only [cfiColorKey, Fin.val_castAdd] at hx; omega
        | .inr ⟨e', a⟩ =>
          have he : e' = e := (Fintype.equivFin (EdgeIdx m)).injective
            (Fin.ext (by simp only [cfiColorKey, Fin.val_natAdd] at hx; omega))
          subst he; rfl
      right_inv := fun a => rfl }
  have hcard_v : ∀ (v : Fin m), Fintype.card (colorClass (cfiStruct m i f) v.val) =
      Fintype.card (VertGroup m (2 ^ i) v) := fun v =>
    (Fintype.card_congr (hclass_v v)).trans (card_vertGadget_eq hm f v)
  have hcard_e : ∀ (e : EdgeIdx m),
      Fintype.card (colorClass (cfiStruct m i f) (m + (Fintype.equivFin (EdgeIdx m) e).val)) =
        2 ^ i := fun e =>
    (Fintype.card_congr (hclass_e e)).trans (ZMod.card (2 ^ i))
  let vertShift (v : Fin m) (δ : VertGroup m (2 ^ i) v) : Equiv.Perm (VertGadget m (2 ^ i) f v) :=
    { toFun := fun α => ⟨α.val +
        δ.val, by rw [vertSum_add, α.property, δ.property, Pi.zero_apply, add_zero]⟩
      invFun := fun α => ⟨α.val - δ.val, by
        rw [sub_eq_add_neg, vertSum_add, vertSum_neg, α.property, δ.property, Pi.zero_apply,
            neg_zero, add_zero]⟩
      left_inv := fun α => Subtype.ext (by ext u; simp)
      right_inv := fun α => Subtype.ext (by ext u; simp) }
  let vertPerm (v : Fin m) (δ : VertGroup m (2 ^ i) v) :
      Equiv.Perm (colorClass (cfiStruct m i f) v.val) :=
    ((hclass_v v).trans (vertShift v δ)).trans (hclass_v v).symm
  let edgePerm (e : EdgeIdx m) (d : ZMod (2 ^ i)) :
      Equiv.Perm (colorClass (cfiStruct m i f) (m + (Fintype.equivFin (EdgeIdx m) e).val)) :=
    ((hclass_e e).trans (Equiv.addRight d)).trans (hclass_e e).symm
  have hvp : ∀ (v : Fin m) (α : VertGadget m (2 ^ i) f v) (δ : VertGroup m (2 ^ i) v),
      vertPerm v δ ⟨.inl ⟨v, α⟩, hmem_v v α⟩ =
        ⟨.inl ⟨v, ⟨α.val +
            δ.val, by rw [vertSum_add, α.property, δ.property, Pi.zero_apply, add_zero]⟩⟩,
          hmem_v v _⟩ := by
    intro v α δ
    have harg : (⟨Sum.inl ⟨v, α⟩, hmem_v v α⟩ : colorClass (cfiStruct m i f) v.val) =
        (hclass_v v).symm α := rfl
    simp only [vertPerm, Equiv.trans_apply, harg, Equiv.apply_symm_apply]; rfl
  have hep : ∀ (e : EdgeIdx m) (a d : ZMod (2 ^ i)),
      edgePerm e d ⟨.inr ⟨e, a⟩, hmem_e e a⟩ = ⟨.inr ⟨e, a + d⟩, hmem_e e (a + d)⟩ := by
    intro e a d
    have harg : (⟨Sum.inr ⟨e, a⟩, hmem_e e a⟩ :
        colorClass (cfiStruct m i f) (m + (Fintype.equivFin (EdgeIdx m) e).val)) =
        (hclass_e e).symm a := rfl
    simp only [edgePerm, Equiv.trans_apply, harg, Equiv.apply_symm_apply]; rfl
  have hphi_v : ∀ (v : Fin m) (j : ℕ) (hj : j < Fintype.card (colorClass (cfiStruct m i f) v.val))
      (h1 : v.val < Fintype.card (cfiStruct m i f).A + 1)
      (h2 : j < Fintype.card (cfiStruct m i f).A + 1),
      phiSlice (cfiStruct m i f) ⟨v.val, h1⟩ ⟨j, h2⟩ =
        {p | ∃ (ha : p.1 ∈ colorClass (cfiStruct m i f) v.val)
            (hb : p.2 ∈ colorClass (cfiStruct m i f) v.val),
          vertPerm v (vertGroupEnum m (2 ^ i) v ⟨j, (hcard_v v) ▸ hj⟩) ⟨p.1, ha⟩ = ⟨p.2, hb⟩} := by
    intro v j hj h1 h2
    ext ⟨x, y⟩
    rw [cfiStruct_phiSlice_iff]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (⟨v', α, β, hj', hv', rfl, rfl, hsum⟩ | ⟨e, a, b, hne, _⟩)
      · have hv_eq : v' = v := Fin.ext hv'.symm
        subst v'
        refine ⟨hmem_v v α, hmem_v v β, ?_⟩
        rw [hvp]
        apply Subtype.ext
        exact congrArg (fun z : VertGadget m (2 ^ i) f v => (Sum.inl ⟨v, z⟩ : CFIElem m (2 ^ i) f))
          (Subtype.ext hsum.symm)
      · omega
    · rintro ⟨ha, hb, hpeq⟩
      left
      have ha' : (cfiColorKey (f := f) x).val = v.val := by rw [← hraw x]; exact ha
      have hb' : (cfiColorKey (f := f) y).val = v.val := by rw [← hraw y]; exact hb
      rcases x with ⟨v₁, α⟩ | ⟨e₁, _⟩
      · rcases y with ⟨v₂, β⟩ | ⟨e₂, _⟩
        · have hv1 : v₁ = v := Fin.ext (by simpa [cfiColorKey] using ha')
          have hv2 : v₂ = v := Fin.ext (by simpa [cfiColorKey] using hb')
          subst v₁; subst v₂
          have hj' : j < Fintype.card (VertGroup m (2 ^ i) v) := (hcard_v v) ▸ hj
          refine ⟨v, α, β, hj', rfl, rfl, rfl, ?_⟩
          have hval := congrArg Subtype.val
            ((hvp v α (vertGroupEnum m (2 ^ i) v ⟨j, hj'⟩)).symm.trans hpeq)
          exact (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inl.inj hval)).2)).symm
        · simp only [cfiColorKey, Fin.val_natAdd] at hb'; omega
      · simp only [cfiColorKey, Fin.val_natAdd] at ha'; omega
  have hphi_e : ∀ (e : EdgeIdx m) (j : ℕ)
      (hj : j < Fintype.card (colorClass (cfiStruct m i f)
        (m + (Fintype.equivFin (EdgeIdx m) e).val)))
      (h1 : m + (Fintype.equivFin (EdgeIdx m) e).val < Fintype.card (cfiStruct m i f).A + 1)
      (h2 : j < Fintype.card (cfiStruct m i f).A + 1),
      phiSlice (cfiStruct m i f) ⟨m + (Fintype.equivFin (EdgeIdx m) e).val, h1⟩ ⟨j, h2⟩ =
        {p | ∃ (ha : p.1 ∈ colorClass (cfiStruct m i f)
              (m + (Fintype.equivFin (EdgeIdx m) e).val))
            (hb : p.2 ∈ colorClass (cfiStruct m i f)
              (m + (Fintype.equivFin (EdgeIdx m) e).val)),
          edgePerm e (j : ZMod (2 ^ i)) ⟨p.1, ha⟩ = ⟨p.2, hb⟩} := by
    intro e j hj h1 h2
    have hj' : j < 2 ^ i := (hcard_e e) ▸ hj
    ext ⟨x, y⟩
    rw [cfiStruct_phiSlice_iff]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro (⟨v', _, _, _, hv', _⟩ | ⟨e', a, b, he', _, rfl, rfl, hsum⟩)
      · omega
      · have he_eq : e' = e := (Fintype.equivFin (EdgeIdx m)).injective (Fin.ext (by omega))
        subst e'
        refine ⟨hmem_e e a, hmem_e e b, ?_⟩
        rw [hep]
        apply Subtype.ext
        exact congrArg (fun z : ZMod (2 ^ i) => (Sum.inr ⟨e, z⟩ : CFIElem m (2 ^ i) f)) hsum.symm
    · rintro ⟨ha, hb, hpeq⟩
      right
      have ha' : (cfiColorKey (f := f) x).val = m + (Fintype.equivFin (EdgeIdx m) e).val := by
        rw [← hraw x]; exact ha
      have hb' : (cfiColorKey (f := f) y).val = m + (Fintype.equivFin (EdgeIdx m) e).val := by
        rw [← hraw y]; exact hb
      rcases x with ⟨v₁, _⟩ | ⟨e₁, a⟩
      · simp only [cfiColorKey, Fin.val_castAdd] at ha'; omega
      · rcases y with ⟨v₂, _⟩ | ⟨e₂, b⟩
        · simp only [cfiColorKey, Fin.val_castAdd] at hb'; omega
        · have he1 : e₁ = e := (Fintype.equivFin (EdgeIdx m)).injective
            (Fin.ext (by simp only [cfiColorKey, Fin.val_natAdd] at ha'; omega))
          have he2 : e₂ = e := (Fintype.equivFin (EdgeIdx m)).injective
            (Fin.ext (by simp only [cfiColorKey, Fin.val_natAdd] at hb'; omega))
          subst e₁; subst e₂
          refine ⟨e, a, b, rfl, hj', rfl, rfl, ?_⟩
          have hval : (Sum.inr ⟨e, a + (j : ZMod (2 ^ i))⟩ : CFIElem m (2 ^ i) f) =
              Sum.inr ⟨e, b⟩ :=
            congrArg Subtype.val ((hep e a (j : ZMod (2 ^ i))).symm.trans hpeq)
          simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at hval
          exact hval.symm
  refine ⟨fun a => (cfiStruct_preord_iff a a).mpr le_rfl,
    fun a b c h1 h2 => (cfiStruct_preord_iff a c).mpr
      (le_trans ((cfiStruct_preord_iff a b).mp h1) ((cfiStruct_preord_iff b c).mp h2)),
    fun a b => (le_total (cfiColorKey (f := f) a).val (cfiColorKey (f := f) b).val).imp
      (cfiStruct_preord_iff a b).mpr (cfiStruct_preord_iff b a).mpr, ?_, ?_, ?_⟩
  · intro k hk j hj
    by_cases hkm : k < m
    · let v : Fin m := ⟨k, hkm⟩
      exact ⟨vertPerm v (vertGroupEnum m (2 ^ i) v ⟨j, (hcard_v v) ▸ hj⟩), hphi_v v j hj _ _⟩
    · obtain ⟨e, rfl⟩ : ∃ e : EdgeIdx m, m + (Fintype.equivFin (EdgeIdx m) e).val = k :=
        ⟨(Fintype.equivFin (EdgeIdx m)).symm ⟨k - m, by omega⟩, by simp; omega⟩
      exact ⟨edgePerm e (j : ZMod (2 ^ i)), hphi_e e j hj _ _⟩
  · intro k hk
    by_cases hkm : k < m
    · let v : Fin m := ⟨k, hkm⟩
      let G : Subgroup (Equiv.Perm (colorClass (cfiStruct m i f) v.val)) :=
        { carrier := Set.range (vertPerm v)
          one_mem' := ⟨⟨0, by simp [vertSum]⟩, by
            ext ⟨x, hx⟩; apply congrArg Subtype.val
            simp only [vertPerm, vertShift, Equiv.Perm.coe_one, id_eq, Equiv.trans_apply,
              Equiv.coe_fn_mk]
            have h1 := Equiv.symm_apply_apply (hclass_v v) ⟨x, hx⟩
            convert h1 using 2; apply Subtype.ext; ext u; simp⟩
          mul_mem' := by
            rintro _ _ ⟨δ₁, rfl⟩ ⟨δ₂, rfl⟩
            refine ⟨⟨δ₁.val + δ₂.val, by
              rw [vertSum_add, δ₁.property, δ₂.property, Pi.zero_apply, add_zero]⟩, ?_⟩
            ext ⟨x, hx⟩; apply congrArg Subtype.val
            simp only [vertPerm, vertShift, Equiv.Perm.coe_mul, Function.comp_apply,
              Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk]
            congr 1; apply Subtype.ext; ext u; simp [add_comm, add_assoc]
          inv_mem' := by
            rintro _ ⟨δ, rfl⟩
            refine ⟨⟨-δ.val, by rw [vertSum_neg, δ.property, Pi.zero_apply, neg_zero]⟩, ?_⟩
            ext ⟨x, hx⟩; apply congrArg Subtype.val
            simp only [vertPerm, vertShift, Equiv.Perm.inv_def, Equiv.symm_trans_apply,
              Equiv.trans_apply, Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
            congr 1; apply Subtype.ext; ext u; simp [sub_eq_add_neg] }
      refine ⟨G, ?_, ?_, ?_⟩
      · intro σ
        constructor
        · rintro ⟨δ, rfl⟩
          let j : Fin (Fintype.card (VertGroup m (2 ^ i) v)) :=
            (vertGroupEnum m (2 ^ i) v).symm δ
          refine ⟨j.val, (hcard_v v).symm ▸ j.isLt, ?_⟩
          rw [hphi_v v j.val ((hcard_v v).symm ▸ j.isLt)]
          have hj_eq : vertGroupEnum m (2 ^ i) v ⟨j.val, j.isLt⟩ = δ := by simp [j]
          simp only [hj_eq]; rfl
        · rintro ⟨j, hj, hslice⟩
          rw [hphi_v v j hj] at hslice
          let δ := vertGroupEnum m (2 ^ i) v ⟨j, (hcard_v v) ▸ hj⟩
          refine ⟨δ, ?_⟩
          ext x
          have hmem : (x.val, (vertPerm v δ x).val) ∈
              {p : (cfiStruct m i f).A × (cfiStruct m i f).A |
                ∃ (ha : p.1 ∈ colorClass (cfiStruct m i f) v.val)
                  (hb : p.2 ∈ colorClass (cfiStruct m i f) v.val),
                vertPerm v δ ⟨p.1, ha⟩ = ⟨p.2, hb⟩} := ⟨x.property, (vertPerm v δ x).property, rfl⟩
          rw [hslice] at hmem
          rcases hmem with ⟨ha, hb, heq⟩
          have : σ x = ⟨(vertPerm v δ x).val, hb⟩ := heq
          exact congrArg Subtype.val this.symm
      · rintro _ _ ⟨δ₁, rfl⟩ ⟨δ₂, rfl⟩
        ext ⟨x, hx⟩; apply congrArg Subtype.val
        simp only [vertPerm, vertShift, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply,
          Equiv.apply_symm_apply, Equiv.coe_fn_mk]
        congr 1; apply Subtype.ext; ext u; simp only [Pi.add_apply]; ring
      · intro x y
        let α := hclass_v v x
        let β := hclass_v v y
        let δ : VertGroup m (2 ^ i) v :=
          ⟨β.val - α.val, by
            rw [sub_eq_add_neg, vertSum_add, vertSum_neg, β.property, α.property, add_neg_cancel];
                rfl⟩
        refine ⟨vertPerm v δ, ⟨δ, rfl⟩, ?_⟩
        simp only [vertPerm, Equiv.trans_apply]
        have hstep : vertShift v δ (hclass_v v x) = hclass_v v y :=
          Subtype.ext (by ext u; simp [vertShift, δ, α, β])
        rw [hstep, Equiv.symm_apply_apply]
    · obtain ⟨e, rfl⟩ : ∃ e : EdgeIdx m, m + (Fintype.equivFin (EdgeIdx m) e).val = k :=
        ⟨(Fintype.equivFin (EdgeIdx m)).symm ⟨k - m, by omega⟩, by simp; omega⟩
      let G : Subgroup (Equiv.Perm (colorClass (cfiStruct m i f)
          (m + (Fintype.equivFin (EdgeIdx m) e).val))) :=
        { carrier := Set.range (edgePerm e)
          one_mem' := ⟨0, by ext x; simp [edgePerm]⟩
          mul_mem' := by
            rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
            refine ⟨d₁ + d₂, ?_⟩
            ext x
            simp only [edgePerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply,
              Equiv.apply_symm_apply, Equiv.coe_addRight]
            congr 2; ring
          inv_mem' := by
            rintro _ ⟨d, rfl⟩
            refine ⟨-d, ?_⟩
            ext x; simp [edgePerm] }
      refine ⟨G, ?_, ?_, ?_⟩
      · intro σ
        constructor
        · rintro ⟨d, rfl⟩
          refine ⟨d.val, (hcard_e e).symm ▸ d.val_lt, ?_⟩
          rw [hphi_e e d.val ((hcard_e e).symm ▸ d.val_lt), ZMod.natCast_zmod_val]
        · rintro ⟨j, hj, hslice⟩
          rw [hphi_e e j hj] at hslice
          refine ⟨(j : ZMod (2 ^ i)), ?_⟩
          ext x
          have hmem : (x.val, (edgePerm e (j : ZMod (2 ^ i)) x).val) ∈
              {p : (cfiStruct m i f).A × (cfiStruct m i f).A |
                ∃ (ha : p.1 ∈ colorClass (cfiStruct m i f)
                    (m + (Fintype.equivFin (EdgeIdx m) e).val))
                  (hb : p.2 ∈ colorClass (cfiStruct m i f)
                    (m + (Fintype.equivFin (EdgeIdx m) e).val)),
                edgePerm e (j : ZMod (2 ^ i)) ⟨p.1, ha⟩ = ⟨p.2, hb⟩} :=
            ⟨x.property, (edgePerm e (j : ZMod (2 ^ i)) x).property, rfl⟩
          rw [hslice] at hmem
          rcases hmem with ⟨_, _, heq⟩
          exact (congrArg Subtype.val heq).symm
      · rintro _ _ ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
        ext x
        simp only [edgePerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply,
          Equiv.apply_symm_apply, Equiv.coe_addRight]
        congr 2; ring
      · intro x y
        refine ⟨edgePerm e (hclass_e e y - hclass_e e x), ⟨_, rfl⟩, ?_⟩
        simp [edgePerm]
  · intro c j hbad
    ext ⟨x, y⟩
    rw [cfiStruct_phiSlice_iff]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro (⟨v, α, β, hj, hc, _, _, _⟩ | ⟨e, a, b, hc, hj, _, _, _⟩)
    · rcases hbad with h1 | h2
      · rw [hcnt] at h1; omega
      · rw [hc, hcard_v v] at h2; omega
    · rcases hbad with h1 | h2
      · rw [hcnt] at h1; omega
      · rw [hc, hcard_e e] at h2; omega

/-- **Non-isomorphism of cyclic CFI structures with distinct total twist**: if `m ≥ 2`, `i ≥ 1`,
and `∑ v, f v ≠ ∑ v, g v`, then `cfiStruct m i f` and `cfiStruct m i g` are non-isomorphic. -/
theorem cfiStruct_not_iso {m i : ℕ} (hm : 2 ≤ m) (hi : 1 ≤ i)
    {f g : Fin m → ZMod (2 ^ i)} (hne : ∑ v : Fin m, f v ≠ ∑ v : Fin m, g v) :
    IsEmpty (TwoSortedIso (cfiStruct m i f) (cfiStruct m i g)) := by
  refine ⟨fun iso => hne ?_⟩
  have h1lt : 1 < 2 ^ i := by
    have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    omega
  have hcard_iso : Fintype.card (cfiStruct m i f).A + 1 =
      Fintype.card (cfiStruct m i g).A + 1 := by
    rw [Fintype.card_congr iso.toEquiv]
  have hkey : ∀ x : (cfiStruct m i f).A,
      cfiColorKey (f := g) (iso.toEquiv x) = cfiColorKey (f := f) x := by
    intro x
    have hpre : ∀ a b, preordRel (cfiStruct m i f) a b ↔
        preordRel (cfiStruct m i g) (iso.toEquiv a) (iso.toEquiv b) := fun a b => by
      have h := iso.map_rel_iff' .preord ![a, b] Fin.elim0
      have h1 : iso.toEquiv ∘ ![a, b] = ![iso.toEquiv a, iso.toEquiv b] := by
        funext z; fin_cases z <;> rfl
      have h2 : Fin.cast hcard_iso ∘ (Fin.elim0 : Fin 0 → _) = Fin.elim0 :=
        funext fun z => z.elim0
      change ((iso.toEquiv ∘ ![a, b], Fin.cast hcard_iso ∘ (Fin.elim0 : Fin 0 → _)) ∈
        (cfiStruct m i g).relMap .preord) ↔ _ at h
      rw [h1, h2] at h; exact h.symm
    have hraw : rawColorIdx (cfiStruct m i g) (iso.toEquiv x) =
        rawColorIdx (cfiStruct m i f) x := by
      classical
      rw [rawColorIdx_eq, rawColorIdx_eq]
      let f₁ : (cfiStruct m i f).A → Finset (cfiStruct m i f).A := fun b =>
        Finset.univ.filter (fun c => sameColorRel (cfiStruct m i f) b c)
      let f₂ : (cfiStruct m i g).A → Finset (cfiStruct m i g).A := fun b =>
        Finset.univ.filter (fun c => sameColorRel (cfiStruct m i g) b c)
      have himg1 :
          (@Finset.image _ _ (Classical.decEq _)
            (fun b => @Finset.filter _ (fun c => sameColorRel (cfiStruct m i f) b c)
              (Classical.decPred _) Finset.univ)
            (@Finset.filter _ (fun b => strictPreordRel (cfiStruct m i f) b x)
              (Classical.decPred _) Finset.univ)) =
          (Finset.univ.filter (fun b => strictPreordRel (cfiStruct m i f) b x)).image f₁ := by
        ext s; simp only [f₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have himg2 :
          (@Finset.image _ _ (Classical.decEq _)
            (fun b => @Finset.filter _ (fun c => sameColorRel (cfiStruct m i g) b c)
              (Classical.decPred _) Finset.univ)
            (@Finset.filter _ (fun b => strictPreordRel (cfiStruct m i g) b (iso.toEquiv x))
              (Classical.decPred _) Finset.univ)) =
          (Finset.univ.filter (fun b => strictPreordRel (cfiStruct m i g) b (iso.toEquiv x))).image
            f₂ := by
        ext s; simp only [f₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [himg1, himg2]
      have hsame_iso : ∀ a b, sameColorRel (cfiStruct m i f) a b ↔
          sameColorRel (cfiStruct m i g) (iso.toEquiv a) (iso.toEquiv b) :=
        fun a b => and_congr (hpre a b) (hpre b a)
      have hstrict_iso : ∀ a b, strictPreordRel (cfiStruct m i f) a b ↔
          strictPreordRel (cfiStruct m i g) (iso.toEquiv a) (iso.toEquiv b) :=
        fun a b => and_congr (hpre a b) (not_congr (hpre b a))
      refine Finset.card_bij (fun s _ => s.map iso.toEquiv.symm.toEmbedding) ?_ ?_ ?_
      · intro s hs
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        have hb' := (Finset.mem_filter.mp hb).2
        refine Finset.mem_image.mpr ⟨iso.toEquiv.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hstrict_iso _ _).mpr (by simpa using hb')⟩, ?_⟩
        ext c
        simp only [f₁, f₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        constructor
        · intro hc
          refine ⟨iso.toEquiv c, ?_, iso.toEquiv.symm_apply_apply c⟩
          have := (hsame_iso (iso.toEquiv.symm b) c).mp hc
          simpa using this
        · rintro ⟨d, hd, rfl⟩
          exact (hsame_iso _ _).mpr (by simpa using hd)
      · intro s₁ _ s₂ _ hEq
        ext y
        have := Finset.ext_iff.mp hEq (iso.toEquiv.symm y)
        simpa [Finset.mem_map] using this
      · intro s hs
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
        have hb' := (Finset.mem_filter.mp hb).2
        refine ⟨f₂ (iso.toEquiv b), Finset.mem_image.mpr ⟨iso.toEquiv b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hstrict_iso b x).mp hb'⟩, rfl⟩, ?_⟩
        ext c
        simp only [f₁, f₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨d, hd, rfl⟩
          exact (hsame_iso b (iso.toEquiv.symm d)).mpr (by simpa using hd)
        · intro hc
          exact ⟨iso.toEquiv c, (hsame_iso b c).mp hc, iso.toEquiv.symm_apply_apply c⟩
    rw [rawColorIdx_cfiStruct hm g, rawColorIdx_cfiStruct hm f] at hraw
    exact Fin.ext hraw
  have hedge_map : ∀ (e : EdgeIdx m) (a : ZMod (2 ^ i)),
      ∃ b : ZMod (2 ^ i), iso.toEquiv (.inr ⟨e, a⟩) = .inr ⟨e, b⟩ := by
    intro e a
    have hk := hkey (.inr ⟨e, a⟩)
    rcases hy : iso.toEquiv (.inr ⟨e, a⟩) with ⟨v', _⟩ | ⟨e', b⟩
    · rw [hy] at hk
      have := congrArg Fin.val hk
      simp only [cfiColorKey, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · rw [hy] at hk
      have he : e' = e := (Fintype.equivFin (EdgeIdx m)).injective
        (Fin.ext (by
          have := congrArg Fin.val hk
          simp only [cfiColorKey, Fin.val_natAdd] at this; omega))
      subst he; exact ⟨b, rfl⟩
  let c : Chain m (2 ^ i) := fun e => (hedge_map e 0).choose
  have hcard_e_lt : ∀ (e : EdgeIdx m),
      m + (Fintype.equivFin (EdgeIdx m) e).val < Fintype.card (cfiStruct m i f).A + 1 := by
    intro e
    have hlt := (cfiColorKey (.inr ⟨e, (0 : ZMod (2 ^ i))⟩ : CFIElem m (2 ^ i) f)).isLt
    have hle : colorCount (cfiStruct m i f) ≤ Fintype.card (cfiStruct m i f).A :=
      HasAbelianColors.colorCount_le_card (S := cfiStruct m i f)
    rw [colorCount_cfiStruct hm f] at hle
    simp only [cfiColorKey, Fin.val_natAdd] at hlt
    omega
  have h1_lt_card : 1 < Fintype.card (cfiStruct m i f).A + 1 := by
    have : 0 < Fintype.card (cfiStruct m i f).A := Fintype.card_pos_iff.mpr
      ⟨.inr ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, show (0 : ℕ) < 1 by omega⟩, 0⟩⟩
    omega
  have hedge_succ : ∀ (e : EdgeIdx m) (a : ZMod (2 ^ i)),
      iso.toEquiv (.inr ⟨e, a + 1⟩) = .inr ⟨e, (hedge_map e a).choose + 1⟩ := by
    intro e a
    let n0 : NumSort (cfiStruct m i f).A := ⟨m + (Fintype.equivFin (EdgeIdx m) e).val, hcard_e_lt e⟩
    let n1 : NumSort (cfiStruct m i f).A := ⟨1, h1_lt_card⟩
    have hmem : (![(Sum.inr ⟨e, a⟩ : (cfiStruct m i f).A), .inr ⟨e, a + 1⟩], ![n0, n1]) ∈
        (cfiStruct m i f).relMap .phi :=
      (cfiStruct_phiSlice_iff n0 n1 (.inr ⟨e, a⟩) (.inr ⟨e, a + 1⟩)).mpr
        (Or.inr ⟨e, a, a + 1, rfl, h1lt, rfl, rfl, by simp [n1]⟩)
    have himg : (iso.toEquiv (.inr ⟨e, a⟩), iso.toEquiv (.inr ⟨e, a + 1⟩)) ∈
        phiSlice (cfiStruct m i g)
          (Fin.cast hcard_iso n0) (Fin.cast hcard_iso n1) := by
      have h := (iso.map_rel_iff' .phi
        ![(Sum.inr ⟨e, a⟩ : (cfiStruct m i f).A), .inr ⟨e, a + 1⟩] ![n0, n1]).mpr hmem
      have h1 : iso.toEquiv ∘ ![(Sum.inr ⟨e, a⟩ : (cfiStruct m i f).A), .inr ⟨e, a + 1⟩] =
          ![iso.toEquiv (.inr ⟨e, a⟩), iso.toEquiv (.inr ⟨e, a + 1⟩)] := by
        funext z; fin_cases z <;> rfl
      have h2 : Fin.cast hcard_iso ∘ ![n0, n1] =
          ![Fin.cast hcard_iso n0, Fin.cast hcard_iso n1] := by
        funext z; fin_cases z <;> rfl
      change (iso.toEquiv ∘ ![(Sum.inr ⟨e, a⟩ : (cfiStruct m i f).A), .inr ⟨e, a + 1⟩],
        Fin.cast hcard_iso ∘ ![n0, n1]) ∈ (cfiStruct m i g).relMap .phi at h
      rw [h1, h2] at h; exact h
    rw [cfiStruct_phiSlice_iff] at himg
    rcases himg with ⟨v', _, _, _, hv', _⟩ | ⟨e', a', b', he', _, hx0, hx1, hsum⟩
    · simp only [Fin.val_cast, n0] at hv'; omega
    · simp only [Fin.val_cast, n0, n1] at he' hsum
      have he_eq : e' = e := (Fintype.equivFin (EdgeIdx m)).injective (Fin.ext (by omega))
      subst e'
      have hx0' : (Sum.inr ⟨e, (hedge_map e a).choose⟩ : CFIElem m (2 ^ i) g) =
          Sum.inr ⟨e, a'⟩ := (hedge_map e a).choose_spec.symm.trans hx0
      have ha' : (hedge_map e a).choose = a' := (Prod.mk.inj (Sum.inr.inj hx0')).2
      rw [hx1, hsum, ← ha', Nat.cast_one]
  have hedge_shift : ∀ (e : EdgeIdx m) (a : ZMod (2 ^ i)),
      iso.toEquiv (.inr ⟨e, a⟩) = .inr ⟨e, a + c e⟩ := by
    intro e a
    have hnat : ∀ n : ℕ, iso.toEquiv (.inr ⟨e, (n : ZMod (2 ^ i))⟩) =
        .inr ⟨e, (n : ZMod (2 ^ i)) + c e⟩ := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_add]
        exact (hedge_map e 0).choose_spec
      | succ n ih =>
        rw [Nat.cast_succ, hedge_succ e (n : ZMod (2 ^ i))]
        have hch : (hedge_map e (n : ZMod (2 ^ i))).choose = (n : ZMod (2 ^ i)) + c e :=
          (Prod.mk.inj (Sum.inr.inj ((hedge_map e (n : ZMod (2 ^ i))).choose_spec.symm.trans ih))).2
        rw [hch]; congr 2; ring
    simpa [ZMod.natCast_zmod_val] using hnat a.val
  have hbd : ∀ v : Fin m, g v = f v + boundary c v := by
    intro v
    obtain ⟨α₀⟩ := nonempty_vertGadget hm f v
    have hk := hkey (.inl ⟨v, α₀⟩)
    rcases hy : iso.toEquiv (.inl ⟨v, α₀⟩) with ⟨v', β₀⟩ | ⟨e', _⟩
    · rw [hy] at hk
      have hv : v' = v := Fin.ext (by simpa [cfiColorKey] using congrArg Fin.val hk)
      subst v'
      have hβ_eq : β₀.val = α₀.val + chainAt c v := by
        funext u
        have hmem : (![(.inl ⟨v, α₀⟩ : CFIElem m (2 ^ i) f), .inr ⟨mkEdge v u, α₀.val u⟩],
            Fin.elim0) ∈ (cfiStruct m i f).relMap (.base false) :=
          ⟨u, rfl, rfl⟩
        have himg := (iso.map_rel_iff' (.base false)
          ![.inl ⟨v, α₀⟩, .inr ⟨mkEdge v u, α₀.val u⟩] Fin.elim0).mpr hmem
        change cfiEdge (iso.toEquiv (.inl ⟨v, α₀⟩))
          (iso.toEquiv (.inr ⟨mkEdge v u, α₀.val u⟩)) at himg
        rw [hy, hedge_shift] at himg
        rcases himg with ⟨u', hu', hval⟩
        have huu : u' = u := by
          apply Subtype.ext
          simp only [mkEdge] at hu'
          split_ifs at hu' with h1 h2 h2
          · exact congrArg EdgeIdx.dst hu'
          · exfalso; exact u.property (congrArg EdgeIdx.src hu').symm
          · exfalso; exact u'.property (congrArg EdgeIdx.src hu')
          · exact congrArg EdgeIdx.src hu'
        subst huu
        exact hval
      calc g v = vertSum β₀.val := β₀.property.symm
        _ = vertSum (α₀.val + chainAt c v) := by rw [hβ_eq]
        _ = vertSum α₀.val + vertSum (chainAt c v) := vertSum_add _ _
        _ = f v + boundary c v := by rw [α₀.property, vertSum_chainAt]
    · rw [hy] at hk
      have := congrArg Fin.val hk
      simp only [cfiColorKey, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  have hsum : ∑ v : Fin m, g v = ∑ v : Fin m, f v := by
    calc ∑ v : Fin m, g v = ∑ v : Fin m, (f v + boundary c v) :=
          Finset.sum_congr rfl fun v _ => hbd v
      _ = (∑ v : Fin m, f v) + ∑ v : Fin m, boundary c v := Finset.sum_add_distrib
      _ = ∑ v : Fin m, f v := by rw [sum_boundary, add_zero]
  exact hsum.symm

/-! ### 4. Single-Vertex Half-Period Twist -/

/-- Half-period twist supported at a single vertex `u₀ : Fin m`:
`twistAt i u₀ v = if v = u₀ then 2 ^ (i - 1) else 0` in `ZMod (2 ^ i)`. -/
@[expose] def twistAt {m : ℕ} (i : ℕ) (u₀ : Fin m) : Fin m → ZMod (2 ^ i) :=
  fun v => if v = u₀ then ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) else 0

/-- Evaluation of `twistAt i u₀` at `u₀`. -/
@[simp] theorem twistAt_self {m : ℕ} (i : ℕ) (u₀ : Fin m) :
    twistAt i u₀ u₀ = ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) := by
  simp [twistAt]

/-- Evaluation of `twistAt i u₀` away from `u₀`. -/
@[simp] theorem twistAt_of_ne {m : ℕ} (i : ℕ) {u₀ v : Fin m} (h : v ≠ u₀) :
    twistAt i u₀ v = 0 := by
  simp [twistAt, h]

/-- Pointwise conditional form of `twistAt i u₀`. -/
theorem twistAt_eq_ite {m : ℕ} (i : ℕ) (u₀ v : Fin m) :
    twistAt i u₀ v = if v = u₀ then ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) else 0 :=
  rfl

/-- Twice the half-period twist vanishes in `ZMod (2 ^ i)` for `i ≥ 1`. -/
theorem twistAt_add_self {m i : ℕ} (hi : 1 ≤ i) (u₀ v : Fin m) :
    twistAt i u₀ v + twistAt i u₀ v = 0 := by
  simp only [twistAt]
  split_ifs
  · rw [← Nat.cast_add, show 2 ^ (i - 1) + 2 ^ (i - 1) = 2 ^ i by
      cases i with | zero => omega | succ k => simp [pow_succ]; ring]
    exact ZMod.natCast_self (2 ^ i)
  · simp

/-- `∑ v, twistAt i u₀ v ≠ 0` whenever `i ≥ 1`. -/
theorem sum_twistAt_ne_zero {m i : ℕ} (hi : 1 ≤ i) (u₀ : Fin m) :
    ∑ v : Fin m, twistAt i u₀ v ≠ 0 := by
  have hsum : ∑ v : Fin m, twistAt i u₀ v = ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) := by
    rw [Finset.sum_eq_single u₀]
    · simp [twistAt]
    · intro v _ hne; simp [twistAt, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  intro h0
  have hdvd : 2 ^ i ∣ 2 ^ (i - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hle := Nat.le_of_dvd (Nat.two_pow_pos (i - 1)) hdvd
  have hlt : 2 ^ (i - 1) < 2 ^ i := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

end PaperLib.FiniteModelTheory
