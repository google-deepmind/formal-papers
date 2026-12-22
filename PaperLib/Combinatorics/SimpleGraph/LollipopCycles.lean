/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Lollipop Subgraphs and Extremal Lollipops in 2-Connected Graphs

This module formalizes lollipop subgraphs in simple graphs—both as an unrooted walk predicate
`SimpleGraph.Walk.IsLollipop` and as a rooted bundled structure `SimpleGraph.Lollipop` consisting
of a simple cycle and a simple stem path intersecting solely at a unique attachment vertex—and
establishes their basic cardinality, functoriality, isomorphism invariance, and lexicographic
extremality properties under standard Lean axioms.

## Main Definitions

* `SimpleGraph.Walk.IsLollipop`: unrooted predicate asserting that a closed walk `C` is a cycle, a
  walk `P` is a path, and `C` and `P` intersect exclusively at one endpoint of `P`.
* `SimpleGraph.Lollipop`: bundled lollipop rooted at the unique attachment vertex `attach` shared
  by `cycle` and `stem`, ending at `tip`.
* `SimpleGraph.Lollipop.BetterThan`: strict lexicographic preorder comparing lollipops first by
  cycle length and second by stem support length.

## Main Results

* `SimpleGraph.Walk.IsLollipop.exists_lollipop`: roots any unrooted lollipop walk pair at its
  attachment vertex.
* `SimpleGraph.Iso.lollipopEquiv`: transports bundled lollipops along graph isomorphisms while
  preserving and reflecting `BetterThan`.
* `SimpleGraph.IsVertexConnected.exists_not_betterThan_lollipop`: every finite `2`-vertex-connected
  simple graph admits a lexicographically optimal lollipop.
* `SimpleGraph.Lollipop.length_le_of_forall_not_betterThan`,
  `SimpleGraph.Lollipop.mem_cycle_or_stem_of_adj_tip`, and
  `SimpleGraph.Lollipop.one_le_length_stem_of_length_cycle_lt`: structural optimality properties of
  extremal lollipops used in Dirac-type long-cycle arguments.

## References

* Alexandr Kostochka, Ruth Luo, Grace McCourt, *On a property of $2$-connected graphs and
  Dirac's Theorem*, arXiv:2212.06897 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped List

namespace SimpleGraph

section Helpers

private lemma mem_support_cycle_iff_mem_tail {V : Type*} {G : SimpleGraph V} {u : V}
    {C : G.Walk u u} (hC : C.IsCycle) {x : V} :
    x ∈ C.support ↔ x ∈ C.support.tail := by
  rw [Walk.mem_support_iff]
  exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ C.end_mem_tail_support hC.not_nil) id, Or.inr⟩

private lemma isCycle_map_iff_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : G →g H} (hf : Function.Injective f) {u : V} {C : G.Walk u u} :
    (C.map f).IsCycle ↔ C.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isCycle_iff_isPath_tail_and_le_length,
    Walk.length_map]
  refine and_congr_left fun hlen ↦ ?_
  have hnil : ¬C.Nil := by
    rw [Walk.not_nil_iff_lt_length]
    omega
  have hmap_nil : ¬(C.map f).Nil := by simpa using hnil
  rw [Walk.isPath_def, Walk.isPath_def, Walk.support_tail_of_not_nil _ hmap_nil,
    Walk.support_tail_of_not_nil _ hnil, Walk.support_map, ← List.map_tail,
    List.nodup_map_iff hf]

private lemma isPath_map_iff_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : G →g H} (hf : Function.Injective f) {u v : V} {P : G.Walk u v} :
    (P.map f).IsPath ↔ P.IsPath := by
  rw [Walk.isPath_def, Walk.isPath_def, Walk.support_map, List.nodup_map_iff hf]

end Helpers

namespace Walk

variable {V : Type*} {G : SimpleGraph V}

/-- A closed walk `C : G.Walk u u` and a walk `P : G.Walk v w` form a *lollipop* in `G` when `C`
is a cycle, `P` is a path, and `C` and `P` intersect exclusively at one of the two endpoints of
`P`. -/
def IsLollipop {u v w : V} (C : G.Walk u u) (P : G.Walk v w) : Prop :=
  C.IsCycle ∧ P.IsPath ∧
    ((v ∈ C.support ∧ ∀ ⦃x : V⦄, x ∈ C.support → x ∈ P.support → x = v) ∨
      (w ∈ C.support ∧ ∀ ⦃x : V⦄, x ∈ C.support → x ∈ P.support → x = w))

/-- Definitional unfolding of `SimpleGraph.Walk.IsLollipop`. -/
@[grind =] theorem isLollipop_def {u v w : V} {C : G.Walk u u} {P : G.Walk v w} :
    C.IsLollipop P ↔ C.IsCycle ∧ P.IsPath ∧
      ((v ∈ C.support ∧ ∀ ⦃x : V⦄, x ∈ C.support → x ∈ P.support → x = v) ∨
        (w ∈ C.support ∧ ∀ ⦃x : V⦄, x ∈ C.support → x ∈ P.support → x = w)) := Iff.rfl

/-- Injective graph homomorphisms reflect and preserve the lollipop predicate on walks. -/
theorem isLollipop_map_iff {W : Type*} {H : SimpleGraph W} {f : G →g H}
    (hf : Function.Injective f) {u v w : V} {C : G.Walk u u} {P : G.Walk v w} :
    (C.map f).IsLollipop (P.map f) ↔ C.IsLollipop P := by
  rw [isLollipop_def, isLollipop_def, isCycle_map_iff_of_injective hf,
    isPath_map_iff_of_injective hf]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [support_map, List.mem_map_of_injective hf]
  constructor
  · rintro (⟨hv, h⟩ | ⟨hw, h⟩)
    · exact .inl ⟨hv, fun x hxC hxP ↦ hf (h (List.mem_map_of_mem hxC) (List.mem_map_of_mem hxP))⟩
    · exact .inr ⟨hw, fun x hxC hxP ↦ hf (h (List.mem_map_of_mem hxC) (List.mem_map_of_mem hxP))⟩
  · rintro (⟨hv, h⟩ | ⟨hw, h⟩)
    · refine .inl ⟨hv, fun y hyC hyP ↦ ?_⟩
      obtain ⟨x, hxC, rfl⟩ := List.mem_map.mp hyC
      exact congrArg f (h hxC ((List.mem_map_of_injective hf).mp hyP))
    · refine .inr ⟨hw, fun y hyC hyP ↦ ?_⟩
      obtain ⟨x, hxC, rfl⟩ := List.mem_map.mp hyC
      exact congrArg f (h hxC ((List.mem_map_of_injective hf).mp hyP))

/-- Injective graph homomorphisms preserve lollipops. -/
theorem IsLollipop.map {W : Type*} {H : SimpleGraph W} {u v w : V} {C : G.Walk u u}
    {P : G.Walk v w} (h : C.IsLollipop P) (f : G →g H) (hf : Function.Injective f) :
    (C.map f).IsLollipop (P.map f) :=
  (isLollipop_map_iff hf).mpr h

end Walk

namespace Iso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The lollipop predicate on walks is invariant under graph isomorphism. -/
@[simp, grind =] theorem isLollipop_iff (e : G ≃g H) {u v w : V} {C : G.Walk u u}
    {P : G.Walk v w} : (C.map e.toHom).IsLollipop (P.map e.toHom) ↔ C.IsLollipop P :=
  Walk.isLollipop_map_iff e.injective

end Iso

/-- A bundled *lollipop* in `G`, oriented from the unique attachment vertex `attach` shared by its
cycle `cycle` and its stem path `stem` out to its terminal vertex `tip`. -/
structure Lollipop {V : Type*} (G : SimpleGraph V) where
  /-- The unique vertex shared by the cycle and the stem path. -/
  attach : V
  /-- The terminal vertex of the stem path. -/
  tip : V
  /-- The cycle of the lollipop, rooted at `attach`. -/
  cycle : G.Walk attach attach
  /-- The stem path of the lollipop, running from `attach` to `tip`. -/
  stem : G.Walk attach tip
  /-- `cycle` is a simple cycle in `G`. -/
  isCycle_cycle : cycle.IsCycle
  /-- `stem` is a simple path in `G`. -/
  isPath_stem : stem.IsPath
  /-- Every vertex belonging to both `cycle` and `stem` equals `attach`. -/
  mem_cycle_and_stem : ∀ ⦃x : V⦄, x ∈ cycle.support → x ∈ stem.support → x = attach

section LollipopAPI

variable {V : Type*} {G : SimpleGraph V}

/-- Two bundled lollipops are equal when their cycles and stems have equal vertex support lists. -/
@[ext] theorem Lollipop.ext {L₁ L₂ : G.Lollipop} (hcycle : L₁.cycle.support = L₂.cycle.support)
    (hstem : L₁.stem.support = L₂.stem.support) : L₁ = L₂ := by
  have hattach : L₁.attach = L₂.attach := by
    have h₁ := L₁.cycle.head_support
    have h₂ := L₂.cycle.head_support
    simp only [hcycle] at h₁
    exact h₁.symm.trans h₂
  have htip : L₁.tip = L₂.tip := by
    have h₁ := L₁.stem.getLast_support
    have h₂ := L₂.stem.getLast_support
    simp only [hstem] at h₁
    exact h₁.symm.trans h₂
  rcases L₁ with ⟨a₁, t₁, c₁, s₁, _, _, _⟩
  rcases L₂ with ⟨a₂, t₂, c₂, s₂, _, _, _⟩
  dsimp only at hattach htip hcycle hstem
  subst hattach htip
  obtain rfl := Walk.ext_support hcycle
  obtain rfl := Walk.ext_support hstem
  rfl

/-- Every bundled `L : G.Lollipop` satisfies the unrooted predicate `L.cycle.IsLollipop L.stem`. -/
theorem Lollipop.isLollipop (L : G.Lollipop) : L.cycle.IsLollipop L.stem :=
  ⟨L.isCycle_cycle, L.isPath_stem, .inl ⟨L.cycle.start_mem_support, L.mem_cycle_and_stem⟩⟩

/-- Any walk pair `(C, P)` satisfying `C.IsLollipop P` can be rooted at its attachment vertex to
form `L : G.Lollipop` with the same cycle vertex set, stem vertex set, cycle length, and stem
support length. -/
theorem Walk.IsLollipop.exists_lollipop {u v w : V} {C : G.Walk u u} {P : G.Walk v w}
    (h : C.IsLollipop P) :
    ∃ L : G.Lollipop,
      {x : V | x ∈ L.cycle.support} = {x : V | x ∈ C.support} ∧
      {x : V | x ∈ L.stem.support} = {x : V | x ∈ P.support} ∧
      L.cycle.length = C.length ∧
      L.stem.support.length = P.support.length := by
  classical
  obtain ⟨hC, hP, ⟨hv, hinter⟩ | ⟨hw, hinter⟩⟩ := h
  · refine ⟨⟨v, w, C.rotate v hv, P, hC.rotate hv, hP, fun x hxC hxP ↦
      hinter ((C.mem_support_rotate_iff v hv).mp hxC) hxP⟩, ?_, rfl, C.length_rotate v hv, rfl⟩
    ext x
    exact C.mem_support_rotate_iff v hv
  · refine ⟨⟨w, v, C.rotate w hw, P.reverse, hC.rotate hw, hP.reverse, fun x hxC hxP ↦
      hinter ((C.mem_support_rotate_iff w hw).mp hxC) (by simpa using hxP)⟩,
      ?_, ?_, C.length_rotate w hw, by simp⟩
    · ext x
      exact C.mem_support_rotate_iff w hw
    · ext x
      simp

/-- The number of vertices in the cycle of a lollipop equals its cycle length. -/
@[simp] theorem Lollipop.ncard_mem_support_cycle (L : G.Lollipop) :
    {x : V | x ∈ L.cycle.support}.ncard = L.cycle.length := by
  classical
  have hset : {x : V | x ∈ L.cycle.support} = (L.cycle.support.tail.toFinset : Set V) := by
    ext x
    simp [mem_support_cycle_iff_mem_tail L.isCycle_cycle]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup L.isCycle_cycle.support_nodup,
    List.length_tail, Walk.length_support, Nat.add_sub_cancel]

/-- The number of vertices in the stem of a lollipop equals the length of its stem support. -/
@[simp] theorem Lollipop.ncard_mem_support_stem (L : G.Lollipop) :
    {x : V | x ∈ L.stem.support}.ncard = L.stem.support.length := by
  classical
  have hset : {x : V | x ∈ L.stem.support} = (L.stem.support.toFinset : Set V) := by
    ext x
    simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup L.isPath_stem.support_nodup]

/-- The cycle and stem of a lollipop intersect exclusively at `L.attach`. -/
@[simp] theorem Lollipop.support_cycle_inter_stem (L : G.Lollipop) :
    {x : V | x ∈ L.cycle.support ∧ x ∈ L.stem.support} = {L.attach} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hc, hs⟩ ↦ L.mem_cycle_and_stem hc hs, ?_⟩
  rintro rfl
  exact ⟨L.cycle.start_mem_support, L.stem.start_mem_support⟩

/-- Transport a bundled lollipop along an injective graph homomorphism. -/
def Lollipop.map {W : Type*} {H : SimpleGraph W} (L : G.Lollipop) (f : G →g H)
    (hf : Function.Injective f) : H.Lollipop where
  attach := f L.attach
  tip := f L.tip
  cycle := L.cycle.map f
  stem := L.stem.map f
  isCycle_cycle := (isCycle_map_iff_of_injective hf).mpr L.isCycle_cycle
  isPath_stem := (isPath_map_iff_of_injective hf).mpr L.isPath_stem
  mem_cycle_and_stem _ hxC hxP := by
    rw [Walk.support_map] at hxC hxP
    obtain ⟨x, hxC', rfl⟩ := List.mem_map.mp hxC
    exact congrArg f (L.mem_cycle_and_stem hxC' ((List.mem_map_of_injective hf).mp hxP))

/-- Mapping a bundled lollipop along `f` sends `attach` to `f L.attach`. -/
@[simp] theorem Lollipop.map_attach {W : Type*} {H : SimpleGraph W} (L : G.Lollipop) (f : G →g H)
    (hf : Function.Injective f) : (L.map f hf).attach = f L.attach := by rfl

/-- Mapping a bundled lollipop along `f` sends `tip` to `f L.tip`. -/
@[simp] theorem Lollipop.map_tip {W : Type*} {H : SimpleGraph W} (L : G.Lollipop) (f : G →g H)
    (hf : Function.Injective f) : (L.map f hf).tip = f L.tip := by rfl

/-- The support of the mapped cycle is the image of the cycle support under `f`. -/
@[simp] theorem Lollipop.support_map_cycle {W : Type*} {H : SimpleGraph W} (L : G.Lollipop)
    (f : G →g H) (hf : Function.Injective f) :
    (L.map f hf).cycle.support = L.cycle.support.map f := by
  exact Walk.support_map f L.cycle

/-- The support of the mapped stem is the image of the stem support under `f`. -/
@[simp] theorem Lollipop.support_map_stem {W : Type*} {H : SimpleGraph W} (L : G.Lollipop)
    (f : G →g H) (hf : Function.Injective f) :
    (L.map f hf).stem.support = L.stem.support.map f := by
  exact Walk.support_map f L.stem

/-- Mapping a bundled lollipop preserves its cycle length. -/
@[simp] theorem Lollipop.length_map_cycle {W : Type*} {H : SimpleGraph W} (L : G.Lollipop)
    (f : G →g H) (hf : Function.Injective f) :
    (L.map f hf).cycle.length = L.cycle.length := by
  exact Walk.length_map f L.cycle

/-- Mapping a bundled lollipop preserves its stem length. -/
@[simp] theorem Lollipop.length_map_stem {W : Type*} {H : SimpleGraph W} (L : G.Lollipop)
    (f : G →g H) (hf : Function.Injective f) :
    (L.map f hf).stem.length = L.stem.length := by
  exact Walk.length_map f L.stem

/-- Mapping a bundled lollipop along the identity homomorphism is the identity. -/
@[simp] theorem Lollipop.map_id (L : G.Lollipop)
    (hf : Function.Injective (Hom.id : G →g G) := Function.injective_id) :
    L.map Hom.id hf = L := by
  apply Lollipop.ext <;> simp

/-- Mapping a bundled lollipop along two composable injective graph homomorphisms equals mapping
along their composition. -/
theorem Lollipop.map_comp {W U : Type*} {H : SimpleGraph W} {K : SimpleGraph U}
    (L : G.Lollipop) (f : G →g H) (hf : Function.Injective f) (g : H →g K)
    (hg : Function.Injective g) :
    (L.map f hf).map g hg = L.map (g.comp f) (hg.comp hf) := by
  refine Lollipop.ext ?_ ?_
  · rw [Lollipop.support_map_cycle, Lollipop.support_map_cycle,
      L.support_map_cycle (g.comp f) (hg.comp hf), List.map_map]
    rfl
  · rw [Lollipop.support_map_stem, Lollipop.support_map_stem,
      L.support_map_stem (g.comp f) (hg.comp hf), List.map_map]
    rfl

/-- Graph isomorphisms induce an equivalence between bundled lollipops. -/
def Iso.lollipopEquiv {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    G.Lollipop ≃ H.Lollipop where
  toFun L := L.map e.toHom e.injective
  invFun L := L.map e.symm.toHom e.symm.injective
  left_inv L := by apply Lollipop.ext <;> simp
  right_inv L := by apply Lollipop.ext <;> simp

/-- Forward application of `SimpleGraph.Iso.lollipopEquiv`. -/
@[simp] theorem Iso.lollipopEquiv_apply {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (L : G.Lollipop) : e.lollipopEquiv L = L.map e.toHom e.injective := by rfl

/-- Inverse application of `SimpleGraph.Iso.lollipopEquiv`. -/
@[simp] theorem Iso.lollipopEquiv_symm_apply {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (L : H.Lollipop) : e.lollipopEquiv.symm L = L.map e.symm.toHom e.symm.injective := by rfl

/-- A lollipop `L` is *better than* `L'` when `L` has a strictly longer cycle, or cycles of equal
length and a stem path with strictly more vertices. -/
def Lollipop.BetterThan (L L' : G.Lollipop) : Prop :=
  L'.cycle.length < L.cycle.length ∨
    (L.cycle.length = L'.cycle.length ∧ L'.stem.support.length < L.stem.support.length)

/-- Definitional unfolding of `SimpleGraph.Lollipop.BetterThan`. -/
@[grind =] theorem Lollipop.betterThan_def {L L' : G.Lollipop} :
    L.BetterThan L' ↔ L'.cycle.length < L.cycle.length ∨
      (L.cycle.length = L'.cycle.length ∧ L'.stem.support.length < L.stem.support.length) :=
  Iff.rfl

/-- `L.BetterThan L'` holds if and only if `L` has strictly more cycle vertices than `L'`, or the
same number of cycle vertices and strictly more stem vertices. -/
theorem Lollipop.betterThan_iff_ncard {L L' : G.Lollipop} :
    L.BetterThan L' ↔
      {x : V | x ∈ L'.cycle.support}.ncard < {x : V | x ∈ L.cycle.support}.ncard ∨
        ({x : V | x ∈ L.cycle.support}.ncard = {x : V | x ∈ L'.cycle.support}.ncard ∧
          {x : V | x ∈ L'.stem.support}.ncard < {x : V | x ∈ L.stem.support}.ncard) := by
  simp [Lollipop.betterThan_def]

/-- No lollipop is strictly better than itself. -/
@[simp] theorem Lollipop.not_betterThan_self (L : G.Lollipop) : ¬L.BetterThan L := by
  rw [Lollipop.betterThan_def]
  omega

/-- The `BetterThan` relation on lollipops is transitive. -/
theorem Lollipop.BetterThan.trans {L₁ L₂ L₃ : G.Lollipop} (h₁₂ : L₁.BetterThan L₂)
    (h₂₃ : L₂.BetterThan L₃) : L₁.BetterThan L₃ := by
  rw [Lollipop.betterThan_def] at h₁₂ h₂₃ ⊢
  omega

/-- The `BetterThan` relation on lollipops is asymmetric. -/
theorem Lollipop.BetterThan.asymm {L L' : G.Lollipop} (h : L.BetterThan L') :
    ¬L'.BetterThan L := fun h' ↦ L.not_betterThan_self (h.trans h')

/-- Injective graph homomorphisms preserve and reflect `Lollipop.BetterThan`. -/
@[simp, grind =] theorem Lollipop.map_betterThan_iff {W : Type*} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {L L' : G.Lollipop} :
    (L.map f hf).BetterThan (L'.map f hf) ↔ L.BetterThan L' := by
  simp [Lollipop.betterThan_def]

/-- Isomorphisms preserve and reflect the `BetterThan` relation on bundled lollipops. -/
@[grind =] theorem Iso.lollipopEquiv_betterThan_iff {W : Type*} {H : SimpleGraph W}
    (e : G ≃g H) {L L' : G.Lollipop} :
    (e.lollipopEquiv L).BetterThan (e.lollipopEquiv L') ↔ L.BetterThan L' := by
  simp

/-- Every `2`-vertex-connected graph on a finite vertex type admits an optimal lollipop (one with
no strictly better lollipop). -/
theorem IsVertexConnected.exists_not_betterThan_lollipop [Finite V] (hG : G.IsVertexConnected 2) :
    ∃ L : G.Lollipop, ∀ L' : G.Lollipop, ¬L'.BetterThan L := by
  have := Fintype.ofFinite V
  have hcard : 3 ≤ Nat.card V := hG.add_one_le_natCard
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨c₀, hc₀, -⟩ := hG.exists_isCycle_mem_support huv
  let L₀ : G.Lollipop :=
    ⟨u, u, c₀, .nil, hc₀, .nil, fun _ _ hx ↦ List.mem_singleton.mp hx⟩
  let B : ℕ := Fintype.card V + 2
  let score : G.Lollipop → ℕ := fun L ↦ B * L.cycle.length + L.stem.support.length
  have hstem_lt : ∀ L' : G.Lollipop, L'.stem.support.length < B := fun L' ↦ by
    have hle : L'.stem.support.length ≤ Fintype.card V :=
      L'.isPath_stem.support_nodup.length_le_card
    dsimp only [B]
    omega
  have hcyc_le : ∀ L' : G.Lollipop, L'.cycle.length ≤ Fintype.card V := fun L' ↦ by
    have hle : L'.cycle.support.tail.length ≤ Fintype.card V :=
      L'.isCycle_cycle.support_nodup.length_le_card
    simpa using hle
  let S : Set ℕ := {n | ∃ L' : G.Lollipop, score L' = n}
  have hS_fin : S.Finite := Set.Finite.subset (Set.finite_le_nat (B * Fintype.card V + B))
    fun n ⟨L', hL'⟩ ↦ by
      subst hL'
      exact Nat.add_le_add (Nat.mul_le_mul_left B (hcyc_le L')) (Nat.le_of_lt (hstem_lt L'))
  obtain ⟨_, ⟨⟨L, rfl⟩, hmax⟩⟩ := hS_fin.exists_maximal ⟨score L₀, L₀, rfl⟩
  refine ⟨L, fun L' hbt ↦ ?_⟩
  have hlt : score L < score L' := by
    rcases Lollipop.betterThan_def.mp hbt with hclt | ⟨hceq, hslt⟩
    · calc B * L.cycle.length + L.stem.support.length
          < B * L.cycle.length + B := Nat.add_lt_add_left (hstem_lt L) _
        _ = B * (L.cycle.length + 1) := (Nat.mul_succ B _).symm
        _ ≤ B * L'.cycle.length := Nat.mul_le_mul_left B hclt
        _ ≤ B * L'.cycle.length + L'.stem.support.length := Nat.le_add_right _ _
    · dsimp only [score]
      rw [hceq]
      exact Nat.add_lt_add_left hslt _
  exact Nat.not_le_of_gt hlt (hmax ⟨L', rfl⟩ hlt.le)

/-- No cycle in `G` is strictly longer than the cycle of an optimal lollipop. -/
theorem Lollipop.length_le_of_forall_not_betterThan {L : G.Lollipop}
    (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L) {u : V} {C' : G.Walk u u} (hC' : C'.IsCycle) :
    C'.length ≤ L.cycle.length := by
  by_contra! hlt
  let L' : G.Lollipop :=
    ⟨u, u, C', .nil, hC', .nil, fun _ _ hx ↦ List.mem_singleton.mp hx⟩
  exact hopt L' (Lollipop.betterThan_def.mpr (.inl hlt))

/-- Every neighbor of the tip of an optimal lollipop belongs to the vertex support of its cycle or
its stem. -/
theorem Lollipop.mem_cycle_or_stem_of_adj_tip {L : G.Lollipop}
    (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L) {w : V} (hw : G.Adj L.tip w) :
    w ∈ L.cycle.support ∨ w ∈ L.stem.support := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hwC, hwP⟩ := hnot
  let L' : G.Lollipop :=
    { attach := L.attach
      tip := w
      cycle := L.cycle
      stem := L.stem.concat hw
      isCycle_cycle := L.isCycle_cycle
      isPath_stem := L.isPath_stem.concat hwP hw
      mem_cycle_and_stem := fun x hxC hxP ↦ by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hxP
        exact hxP.elim (L.mem_cycle_and_stem hxC) fun hxw ↦ (hwC (hxw ▸ hxC)).elim }
  refine hopt L' (Lollipop.betterThan_def.mpr (.inr ⟨rfl, ?_⟩))
  simp [L']

/-- In a connected finite graph, if the cycle of an optimal lollipop is not spanning, then its
stem has length at least `1`. -/
theorem Lollipop.one_le_length_stem_of_length_cycle_lt [Fintype V] {L : G.Lollipop}
    (hconn : G.Connected) (hopt : ∀ L' : G.Lollipop, ¬L'.BetterThan L)
    (hlt : L.cycle.length < Fintype.card V) : 1 ≤ L.stem.length := by
  classical
  by_contra! hzero
  have hlen0 : L.stem.length = 0 := by omega
  have hstem_supp : L.stem.support.length = 1 := by simp [hlen0]
  let FC : Finset V := L.cycle.support.toFinset
  have hFC_card : FC.card = L.cycle.length := by
    have hcoe : (FC : Set V) = {x : V | x ∈ L.cycle.support} := by ext; simp [FC]
    rw [← Set.ncard_coe_finset, hcoe, L.ncard_mem_support_cycle]
  obtain ⟨v₀, -, hv₀FC⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := FC) (t := Finset.univ)
    (by simpa [hFC_card] using hlt)
  have hv₀C : v₀ ∉ L.cycle.support := by simpa [FC] using hv₀FC
  obtain ⟨W⟩ := hconn.preconnected v₀ L.attach
  have haFC : L.attach ∈ FC := List.mem_toFinset.mpr L.cycle.start_mem_support
  obtain ⟨b, B, -, -, hbFC, hBFC, -⟩ :=
    Walk.exists_eq_append_of_exists_mem_support FC W ⟨L.attach, W.end_mem_support, haFC⟩
  have hbC : b ∈ L.cycle.support := List.mem_toFinset.mp hbFC
  let B' := B.bypass
  have hvb : v₀ ≠ b := fun h ↦ hv₀C (h ▸ hbC)
  have hB'_len : 1 ≤ B'.length := by
    rcases Nat.eq_zero_or_pos B'.length with h0 | hpos
    · exact (hvb (Walk.eq_of_length_eq_zero h0)).elim
    · exact hpos
  have hlol : L.cycle.IsLollipop B' := ⟨L.isCycle_cycle, B.bypass_isPath,
    .inr ⟨hbC, fun x hxC hxB' ↦ Classical.not_not.mp fun hxb ↦
      hBFC x (B.support_bypass_subset_support hxB') hxb (List.mem_toFinset.mpr hxC)⟩⟩
  obtain ⟨L', -, -, hcyc_eq, hstem_eq⟩ := hlol.exists_lollipop
  refine hopt L' (Lollipop.betterThan_def.mpr (.inr ⟨hcyc_eq, ?_⟩))
  rw [hstem_supp, hstem_eq, Walk.length_support]
  omega

end LollipopAPI

end SimpleGraph
