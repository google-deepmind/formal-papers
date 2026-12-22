/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Combinatorics.Network.MinimumCut.CutTree
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity

import TauCeti.Combinatorics.Network.MinimumCut.Symmetric

/-!
# Global Minimum Cuts, Queyranne's Pendent-Pair Theorem, and Stoer--Wagner Orderings

Global minimum cuts for set functions and undirected pair-cut capacities on finite vertex sets,
extending `TauCeti.Order.Lattice.Submodular`,
`TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity`, and
`TauCeti.Combinatorics.Network.MinimumCut`.

## Main declarations

* `TauCeti.IsGlobalCut`, `TauCeti.IsGlobalMinimum`, `TauCeti.globalMinimumValue`,
  `TauCeti.exists_ne_anchor_pairMinimumValue_eq_globalMinimumValue`,
  `TauCeti.TerminalCut.IsCutTree.exists_edgeSide_isGlobalMinimum`
* `TauCeti.expandContracted`, `TauCeti.restrictContracted`, `TauCeti.expandContractedOrderIso`,
  `TauCeti.contractSet`, `TauCeti.contractPairWeight`, `TauCeti.pairCutCapacity_contractPairWeight`,
  `TauCeti.globalMinimumValue_eq_min_pairMinimumValue_contractSet`
* `TauCeti.orderingPrefix`, `TauCeti.IsQueyranneOrdering`, `TauCeti.exists_isQueyranneOrdering`,
  `TauCeti.IsMaxAdjacencyOrdering`, `TauCeti.exists_isMaxAdjacencyOrdering`,
  `TauCeti.IsQueyranneOrdering.prefix_add_singleton_le`,
  `TauCeti.IsQueyranneOrdering.isMinimum_singleton_last`,
  `TauCeti.isQueyranneOrdering_pairCutCapacity_iff_isMaxAdjacencyOrdering`,
  `TauCeti.IsMaxAdjacencyOrdering.globalMinimumValue_pairCutCapacity_eq_min`
-/

@[expose] public section
open Finset

namespace TauCeti

/-! ### 1. Global Cuts, Global Minimum Cuts, and Pairwise Terminal Characterizations -/

section GlobalCut
variable {V K : Type*}

/-- A finite subset `S` of `V` is a global cut if it is nonempty and misses at least one vertex. -/
def IsGlobalCut (S : Finset V) : Prop := S.Nonempty ∧ ∃ v : V, v ∉ S

/-- Every admissible `{s}`--`{t}` terminal cut is a global cut. -/
theorem TerminalCut.IsAdmissible.isGlobalCut {s t : V} {S : Finset V}
    (hS : TerminalCut.IsAdmissible {s} {t} S) : IsGlobalCut S :=
  let ⟨hs, ht⟩ := TerminalCut.isAdmissible_singleton.mp hS; ⟨⟨s, hs⟩, t, ht⟩

/-- The empty subset is never a global cut. -/
@[simp] theorem not_isGlobalCut_empty : ¬ IsGlobalCut (∅ : Finset V) :=
  fun ⟨h, _⟩ ↦ not_nonempty_empty h

/-- On a finite vertex type, `S` is a global cut iff it is nonempty and distinct from `univ`. -/
@[simp, grind =] theorem isGlobalCut_iff_nonempty_and_ne_univ [Fintype V] {S : Finset V} :
    IsGlobalCut S ↔ S.Nonempty ∧ S ≠ univ :=
  and_congr_right fun _ ↦ ⟨fun ⟨v, hv⟩ hEq ↦ hv (hEq ▸ mem_univ v),
    fun hne ↦ by by_contra! hall; exact hne (eq_univ_iff_forall.mpr hall)⟩

/-- The full vertex set `univ` is never a global cut. -/
theorem not_isGlobalCut_univ [Fintype V] : ¬ IsGlobalCut (univ : Finset V) := by simp

/-- Complementing a global cut yields a global cut. -/
theorem IsGlobalCut.compl [Fintype V] [DecidableEq V] {S : Finset V} (hS : IsGlobalCut S) :
    IsGlobalCut Sᶜ := let ⟨⟨s, hs⟩, t, ht⟩ := hS; ⟨⟨t, mem_compl.mpr ht⟩, s, by simpa using hs⟩

/-- A complement `Sᶜ` is a global cut if and only if `S` is a global cut. -/
theorem isGlobalCut_compl_iff [Fintype V] [DecidableEq V] {S : Finset V} :
    IsGlobalCut Sᶜ ↔ IsGlobalCut S :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl, IsGlobalCut.compl⟩

private theorem isGlobalCut_singleton [Nontrivial V] (u : V) : IsGlobalCut ({u} : Finset V) :=
  let ⟨v, hvu⟩ := exists_ne u; ⟨⟨u, mem_singleton_self u⟩, v, mem_singleton.not.mpr hvu⟩

/-- A type admits a global cut if and only if it is nontrivial. -/
theorem exists_isGlobalCut_iff_nontrivial : (∃ S : Finset V, IsGlobalCut S) ↔ Nontrivial V :=
  ⟨fun ⟨_, ⟨s, hs⟩, t, ht⟩ ↦ ⟨⟨s, t, fun h ↦ ht (h ▸ hs)⟩⟩,
    fun ⟨u, _, _⟩ ↦ ⟨{u}, isGlobalCut_singleton u⟩⟩

/-- A global cut `S` is a global minimum cut for `f` if `f S ≤ f T` for every global cut `T`. -/
def IsGlobalMinimum [Preorder K] (f : Finset V → K) (S : Finset V) : Prop :=
  IsGlobalCut S ∧ ∀ T : Finset V, IsGlobalCut T → f S ≤ f T

/-- Definitional equality for `IsGlobalMinimum`. -/
theorem isGlobalMinimum_def [Preorder K] (f : Finset V → K) (S : Finset V) :
    IsGlobalMinimum f S = (IsGlobalCut S ∧ ∀ T : Finset V, IsGlobalCut T → f S ≤ f T) := rfl

/-- Characterization of `TauCeti.IsGlobalMinimum` as a global cut minimizing `f`. -/
@[simp, grind =] theorem isGlobalMinimum_iff [Preorder K] {f : Finset V → K} {S : Finset V} :
    IsGlobalMinimum f S ↔ IsGlobalCut S ∧ ∀ T : Finset V, IsGlobalCut T → f S ≤ f T := Iff.rfl

/-- For a symmetric set function, complementing a global minimum cut yields a global minimum cut. -/
theorem IsGlobalMinimum.compl [Fintype V] [DecidableEq V] [Preorder K] {f : Finset V → K}
    (hf : ∀ S : Finset V, f Sᶜ = f S) {S : Finset V} (hS : IsGlobalMinimum f S) :
    IsGlobalMinimum f Sᶜ := ⟨hS.1.compl, fun T hT ↦ (hf S).trans_le (hS.2 T hT)⟩

/-- On `[Finite V] [Nontrivial V] [LinearOrder K]`, `f` attains a global minimum cut. -/
theorem exists_isGlobalMinimum [Finite V] [Nontrivial V] [LinearOrder K] (f : Finset V → K) :
    ∃ S : Finset V, IsGlobalMinimum f S := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image {S | IsGlobalCut S} f (Set.toFinite _)
    (exists_isGlobalCut_iff_nontrivial.mpr ‹_›)
  exact ⟨S, hS, fun T hT ↦ hmin T hT⟩

/-- The attained minimum value of `f` over all global cuts of a finite nontrivial vertex type. -/
noncomputable def globalMinimumValue [Finite V] [Nontrivial V] [LinearOrder K]
    (f : Finset V → K) : K := f (Classical.choose (exists_isGlobalMinimum f))

/-- The global minimum cut value is at most the value of any global cut. -/
theorem globalMinimumValue_le [Finite V] [Nontrivial V] [LinearOrder K] (f : Finset V → K)
    {S : Finset V} (hS : IsGlobalCut S) : globalMinimumValue f ≤ f S :=
  (Classical.choose_spec (exists_isGlobalMinimum f)).2 S hS

/-- `S` is a global minimum cut iff it is a global cut attaining `globalMinimumValue f`. -/
theorem isGlobalMinimum_iff_value_eq [Finite V] [Nontrivial V] [LinearOrder K] (f : Finset V → K)
    {S : Finset V} : IsGlobalMinimum f S ↔ IsGlobalCut S ∧ f S = globalMinimumValue f :=
  let hmin := Classical.choose_spec (exists_isGlobalMinimum f)
  ⟨fun hS ↦ ⟨hS.1, le_antisymm (hS.2 _ hmin.1) (hmin.2 _ hS.1)⟩,
    fun ⟨hS, heq⟩ ↦ ⟨hS, fun _ hT ↦ heq.le.trans (globalMinimumValue_le f hT)⟩⟩
end GlobalCut
section FinitePairCharacterization
variable {V K : Type*} [Finite V] [Nontrivial V] [Zero K] [LinearOrder K]

/-- For distinct `s ≠ t`, `globalMinimumValue f ≤ TerminalCut.pairMinimumValue f s t`. -/
theorem globalMinimumValue_le_pairMinimumValue (f : Finset V → K) {s t : V} (hst : s ≠ t) :
    globalMinimumValue f ≤ TerminalCut.pairMinimumValue f s t :=
  let ⟨_, hS⟩ := TerminalCut.exists_minimum f (disjoint_singleton.mpr hst)
  hS.pairMinimumValue_eq ▸ globalMinimumValue_le f hS.admissible.isGlobalCut

/-- Some `s ≠ t` attains `TerminalCut.pairMinimumValue f s t = globalMinimumValue f`. -/
theorem exists_ne_pairMinimumValue_eq_globalMinimumValue (f : Finset V → K) :
    ∃ s t : V, s ≠ t ∧ TerminalCut.pairMinimumValue f s t = globalMinimumValue f := by
  obtain ⟨S, hS⟩ := exists_isGlobalMinimum f; obtain ⟨⟨s, hs⟩, t, ht⟩ := hS.1
  have hst : s ≠ t := fun h ↦ ht (h ▸ hs)
  exact ⟨s, t, hst, le_antisymm (((isGlobalMinimum_iff_value_eq f).mp hS).2 ▸
    TerminalCut.pairMinimumValue_le f hs ht) (globalMinimumValue_le_pairMinimumValue f hst)⟩
end FinitePairCharacterization

section PairCharacterization
variable {V K : Type*} [Fintype V] [Nontrivial V] [Zero K] [LinearOrder K]

/-- For symmetric `f` and any anchor `r : V`, some `t ≠ r` attains `λ_f(r, t) = λ_glob(f)`. -/
theorem exists_ne_anchor_pairMinimumValue_eq_globalMinimumValue [DecidableEq V]
    {f : Finset V → K} (hf : ∀ S : Finset V, f Sᶜ = f S) (r : V) :
    ∃ t ≠ r, TerminalCut.pairMinimumValue f r t = globalMinimumValue f := by
  obtain ⟨S, hS⟩ := exists_isGlobalMinimum f
  have hval := ((isGlobalMinimum_iff_value_eq f).mp hS).2
  by_cases hr : r ∈ S
  · obtain ⟨t, ht⟩ := hS.1.2; have htr : t ≠ r := fun h ↦ ht (h ▸ hr)
    exact ⟨t, htr, le_antisymm (hval ▸ TerminalCut.pairMinimumValue_le f hr ht)
      (globalMinimumValue_le_pairMinimumValue f htr.symm)⟩
  · obtain ⟨t, ht⟩ := hS.1.1; have htr : t ≠ r := fun h ↦ hr (h ▸ ht)
    refine ⟨t, htr, le_antisymm ?_ (globalMinimumValue_le_pairMinimumValue f htr.symm)⟩
    rw [← hval, ← hf S]; exact TerminalCut.pairMinimumValue_le f (mem_compl.mpr hr) (by simpa)

/-- Anchored formula `min_{t ∈ V \ {r}} λ_f(r, t) = λ_glob(f)` for symmetric `f`. -/
theorem inf'_erase_pairMinimumValue_eq_globalMinimumValue [DecidableEq V]
    {f : Finset V → K} (hf : ∀ S : Finset V, f Sᶜ = f S) (r : V) :
    (univ.erase r).inf' (let ⟨t, htr⟩ := exists_ne r; ⟨t, mem_erase.mpr ⟨htr, mem_univ t⟩⟩)
      (fun t ↦ TerminalCut.pairMinimumValue f r t) = globalMinimumValue f := by
  obtain ⟨t, htr, heq⟩ := exists_ne_anchor_pairMinimumValue_eq_globalMinimumValue hf r
  exact le_antisymm ((inf'_le _ (mem_erase.mpr ⟨htr, mem_univ t⟩)).trans_eq heq)
    (le_inf' _ _ fun _ hu ↦ globalMinimumValue_le_pairMinimumValue f (mem_erase.mp hu).1.symm)

/-- **Gomory--Hu cut-tree bridge for global minimum cuts.** -/
theorem TerminalCut.IsCutTree.exists_edgeSide_isGlobalMinimum
    {f : Finset V → K} {T : SimpleGraph V} {w : Sym2 V → K} (hT : TerminalCut.IsCutTree f T w) :
    ∃ u v : V, T.Adj u v ∧ IsGlobalMinimum f (T.edgeSide u v) ∧
      w s(u, v) = globalMinimumValue f := by
  obtain ⟨u, v, huv, hmin⟩ := hT.exists_edgeSide_apply_le
  have hglob : IsGlobalMinimum f (T.edgeSide u v) :=
    ⟨(hT.isMinimum_edgeSide huv).admissible.isGlobalCut, fun S hS ↦
      let ⟨hne, hnu⟩ := isGlobalCut_iff_nonempty_and_ne_univ.mp hS; hmin S hne hnu⟩
  exact ⟨u, v, huv, hglob, (hT.apply_edgeSide huv).symm.trans
    ((isGlobalMinimum_iff_value_eq f).mp hglob).2⟩
end PairCharacterization

/-! ### 2. Vertex-Pair Contraction and the Stoer--Wagner Contraction Dichotomy -/

section Contraction
variable {V K : Type*} [DecidableEq V]

/-- Contraction expansion `ι_{s, t}` mapping `U : Finset {v : V // v ≠ t}` to `Finset V`. -/
def expandContracted {s t : V} (hst : s ≠ t) (U : Finset {v : V // v ≠ t}) : Finset V :=
  if ⟨s, hst⟩ ∈ U then insert t (U.map (Function.Embedding.subtype (· ≠ t)))
  else U.map (Function.Embedding.subtype (· ≠ t))

/-- Definitional unfolding of `TauCeti.expandContracted`. -/
theorem expandContracted_def {s t : V} (hst : s ≠ t) (U : Finset {v : V // v ≠ t}) :
    expandContracted hst U = if ⟨s, hst⟩ ∈ U then
      insert t (U.map (Function.Embedding.subtype (· ≠ t)))
    else U.map (Function.Embedding.subtype (· ≠ t)) := rfl

/-- Membership characterization for `expandContracted`. -/
theorem mem_expandContracted_iff {s t : V} (hst : s ≠ t) {U : Finset {v : V // v ≠ t}} {v : V} :
    v ∈ expandContracted hst U ↔ if hv : v = t then ⟨s, hst⟩ ∈ U else ⟨v, hv⟩ ∈ U := by
  rw [expandContracted_def]
  by_cases hs : ⟨s, hst⟩ ∈ U <;> by_cases hv : v = t <;> [subst hv; skip; subst hv; skip] <;>
    simp_all

/-- A vertex `x : {v : V // v ≠ t}` lies in `expandContracted hst U` iff `x ∈ U`. -/
@[simp, grind =] theorem coe_mem_expandContracted_iff {s t : V} (hst : s ≠ t)
    {U : Finset {v : V // v ≠ t}} {x : {v : V // v ≠ t}} :
    (x : V) ∈ expandContracted hst U ↔ x ∈ U := by simp [mem_expandContracted_iff, x.property]

/-- The deleted vertex `t` lies in `expandContracted hst U` iff `⟨s, hst⟩ ∈ U`. -/
@[simp, grind =] theorem t_mem_expandContracted_iff {s t : V} (hst : s ≠ t)
    {U : Finset {v : V // v ≠ t}} : t ∈ expandContracted hst U ↔ ⟨s, hst⟩ ∈ U := by
  simp [mem_expandContracted_iff]

/-- Every expanded set contains `s` iff it contains `t`. -/
theorem s_mem_expandContracted_iff_t_mem {s t : V} (hst : s ≠ t) (U : Finset {v : V // v ≠ t}) :
    s ∈ expandContracted hst U ↔ t ∈ expandContracted hst U := by
  simpa using (coe_mem_expandContracted_iff hst (U := U) (x := ⟨s, hst⟩)).trans
    (t_mem_expandContracted_iff hst).symm

/-- Expanding the empty contracted subset yields `∅`. -/
@[simp] theorem expandContracted_empty {s t : V} (hst : s ≠ t) :
    expandContracted hst ∅ = ∅ := by ext v; simp [mem_expandContracted_iff]

/-- Expanding the full contracted subset `univ` yields `univ`. -/
@[simp] theorem expandContracted_univ [Fintype V] {s t : V} (hst : s ≠ t) :
    expandContracted hst univ = univ := by ext v; simp [mem_expandContracted_iff]

/-- `TauCeti.expandContracted` preserves binary unions. -/
@[simp] theorem expandContracted_union {s t : V} (hst : s ≠ t) (U₁ U₂ : Finset {v : V // v ≠ t}) :
    expandContracted hst (U₁ ∪ U₂) = expandContracted hst U₁ ∪ expandContracted hst U₂ := by
  ext v; by_cases hv : v = t <;> simp [mem_expandContracted_iff, hv]

/-- `TauCeti.expandContracted` preserves binary intersections. -/
@[simp] theorem expandContracted_inter {s t : V} (hst : s ≠ t) (U₁ U₂ : Finset {v : V // v ≠ t}) :
    expandContracted hst (U₁ ∩ U₂) = expandContracted hst U₁ ∩ expandContracted hst U₂ := by
  ext v; by_cases hv : v = t <;> simp [mem_expandContracted_iff, hv]

/-- `TauCeti.expandContracted` commutes with complements on a finite vertex type. -/
@[simp] theorem expandContracted_compl [Fintype V] {s t : V} (hst : s ≠ t)
    (U : Finset {v : V // v ≠ t}) : expandContracted hst Uᶜ = (expandContracted hst U)ᶜ := by
  ext v; by_cases hv : v = t <;> simp [mem_expandContracted_iff, hv]

/-- Restriction `S ↦ S ∩ (V \ {t})` sending `S : Finset V` to `{v : V // v ≠ t}`. -/
def restrictContracted (t : V) (S : Finset V) : Finset {v : V // v ≠ t} := S.subtype (· ≠ t)

/-- Membership characterization for `TauCeti.restrictContracted`. -/
@[simp, grind =] theorem mem_restrictContracted_iff {t : V} {S : Finset V}
    {x : {v : V // v ≠ t}} : x ∈ restrictContracted t S ↔ (x : V) ∈ S := Finset.mem_subtype

/-- Restricting after `expandContracted` recovers the original contracted subset. -/
@[simp] theorem restrictContracted_expandContracted {s t : V} (hst : s ≠ t)
    (U : Finset {v : V // v ≠ t}) : restrictContracted t (expandContracted hst U) = U := by
  ext x; simp

/-- Restricting and re-expanding recovers any set `S` not separating `s` and `t`. -/
theorem expandContracted_restrictContracted {s t : V} (hst : s ≠ t)
    {S : Finset V} (hST : s ∈ S ↔ t ∈ S) :
    expandContracted hst (restrictContracted t S) = S := by
  ext v; by_cases hv : v = t <;> [subst hv; skip] <;> simp [mem_expandContracted_iff, *]

/-- `TauCeti.expandContracted` is injective. -/
@[simp] theorem expandContracted_inj {s t : V} (hst : s ≠ t) {U₁ U₂ : Finset {v : V // v ≠ t}} :
    expandContracted hst U₁ = expandContracted hst U₂ ↔ U₁ = U₂ :=
  (Function.LeftInverse.injective (restrictContracted_expandContracted hst)).eq_iff

private def toContracted {s t : V} (hst : s ≠ t) (v : V) : {u : V // u ≠ t} :=
  if hv : v = t then ⟨s, hst⟩ else ⟨v, hv⟩

private theorem toContracted_mem_iff {s t : V} (hst : s ≠ t) (U : Finset {u : V // u ≠ t}) (v : V) :
    toContracted hst v ∈ U ↔ v ∈ expandContracted hst U := by
  by_cases hv : v = t <;> [subst hv; skip] <;> simp [toContracted, mem_expandContracted_iff, *]

private theorem toContracted_eq_iff {s t : V} (hst : s ≠ t) (v : V) (x : {u : V // u ≠ t}) :
    toContracted hst v = x ↔ v = x.val ∨ (x = ⟨s, hst⟩ ∧ v = t) := by
  by_cases hv : v = t
  · subst hv; simp [toContracted, Ne.symm x.property, eq_comm]
  · simp [toContracted, hv, Subtype.ext_iff]

/-- Order isomorphism between subsets of `{v // v ≠ t}` and subsets of `V` not separating `s, t`. -/
def expandContractedOrderIso {s t : V} (hst : s ≠ t) :
    Finset {v : V // v ≠ t} ≃o {S : Finset V // s ∈ S ↔ t ∈ S} where
  toFun U := ⟨expandContracted hst U, s_mem_expandContracted_iff_t_mem hst U⟩
  invFun S := restrictContracted t S.val
  left_inv := restrictContracted_expandContracted hst
  right_inv S := Subtype.ext (expandContracted_restrictContracted hst S.property)
  map_rel_iff' {U₁ U₂} := by
    change expandContracted hst U₁ ⊆ expandContracted hst U₂ ↔ U₁ ⊆ U₂
    refine ⟨fun h x hx ↦ (coe_mem_expandContracted_iff hst).mp
      (h ((coe_mem_expandContracted_iff hst).mpr hx)), fun h v hv ↦ ?_⟩
    by_cases hvt : v = t <;> [subst hvt; skip]
    · exact (t_mem_expandContracted_iff hst).mpr (h ((t_mem_expandContracted_iff hst).mp hv))
    · exact (coe_mem_expandContracted_iff hst (x := ⟨v, hvt⟩)).mpr
        (h (by simpa [mem_expandContracted_iff, hvt] using hv))

/-- Coercion of `expandContractedOrderIso hst U` is `expandContracted hst U`. -/
@[simp] theorem coe_expandContractedOrderIso_apply {s t : V} (hst : s ≠ t)
    (U : Finset {v : V // v ≠ t}) :
    (expandContractedOrderIso hst U : Finset V) = expandContracted hst U := rfl

/-- The inverse of `expandContractedOrderIso hst` restricts via `restrictContracted t`. -/
@[simp] theorem expandContractedOrderIso_symm_apply {s t : V} (hst : s ≠ t)
    (S : {S : Finset V // s ∈ S ↔ t ∈ S}) :
    (expandContractedOrderIso hst).symm S = restrictContracted t S.val := rfl

/-- `expandContracted hst U` is a global cut of `V` iff `U` is a global cut of `{v // v ≠ t}`. -/
@[simp] theorem isGlobalCut_expandContracted_iff {s t : V} (hst : s ≠ t)
    {U : Finset {v : V // v ≠ t}} : IsGlobalCut (expandContracted hst U) ↔ IsGlobalCut U :=
  ⟨fun ⟨⟨u, hu⟩, v, hv⟩ ↦ ⟨⟨toContracted hst u, (toContracted_mem_iff hst U u).mpr hu⟩,
      toContracted hst v, (toContracted_mem_iff hst U v).not.mpr hv⟩,
    fun ⟨⟨x, hx⟩, y, hy⟩ ↦ ⟨⟨x.val, (coe_mem_expandContracted_iff hst).mpr hx⟩,
      y.val, (coe_mem_expandContracted_iff hst).not.mpr hy⟩⟩

/-- Contraction `f_{/(s, t)}` of a set function `f : Finset V → K` along `hst : s ≠ t`. -/
def contractSet {s t : V} (hst : s ≠ t) (f : Finset V → K) : Finset {v : V // v ≠ t} → K :=
  fun U ↦ f (expandContracted hst U)

/-- Evaluation of `contractSet hst f` at a contracted subset `U`. -/
@[simp, grind =] theorem contractSet_apply {s t : V} (hst : s ≠ t) (f : Finset V → K)
    (U : Finset {v : V // v ≠ t}) : contractSet hst f U = f (expandContracted hst U) := rfl

/-- Contracting a submodular set function preserves submodularity. -/
theorem IsSubmodular.contractSet [Add K] [LE K] {s t : V} (hst : s ≠ t)
    {f : Finset V → K} (hf : IsSubmodular f) : IsSubmodular (TauCeti.contractSet hst f) :=
  (isSubmodular_def _).mpr fun U₁ U₂ ↦ by
    simpa only [contractSet_apply, expandContracted_union, expandContracted_inter] using
      hf.apply (expandContracted hst U₁) (expandContracted hst U₂)

/-- Contracting a symmetric submodular set function preserves symmetric submodularity. -/
theorem IsSymmSubmodular.contractSet [Fintype V] [Add K] [LE K] {s t : V} (hst : s ≠ t)
    {f : Finset V → K} (hf : IsSymmSubmodular f) : IsSymmSubmodular (TauCeti.contractSet hst f) :=
  ⟨fun U ↦ by simp [contractSet_apply, hf.symm], hf.submodular.contractSet hst⟩

/-- Contracted unordered pair-weight function `c_{/(s, t)}` on `{v : V // v ≠ t}`. -/
def contractPairWeight [AddCommMonoid K] {s t : V} (hst : s ≠ t) (c : Sym2 V → K) :
    Sym2 {v : V // v ≠ t} → K :=
  Sym2.lift ⟨fun x y ↦ if x = y then 0 else if x = ⟨s, hst⟩ then c s(s, y.val) + c s(t, y.val)
      else if y = ⟨s, hst⟩ then c s(s, x.val) + c s(t, x.val) else c s(x.val, y.val),
    fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy; rfl
      · by_cases hx : x = ⟨s, hst⟩
        · subst hx; simp [hxy, Ne.symm hxy]
        · by_cases hy : y = ⟨s, hst⟩
          · subst hy; simp [hxy, Ne.symm hxy]
          · simp [hxy, Ne.symm hxy, hx, hy, Sym2.eq_swap]⟩

/-- Explicit piecewise formula for `contractPairWeight` on `s(x, y)`. -/
theorem contractPairWeight_mk [AddCommMonoid K] {s t : V} (hst : s ≠ t) (c : Sym2 V → K)
    (x y : {v : V // v ≠ t}) : contractPairWeight hst c s(x, y) =
      if x = y then 0 else if x = ⟨s, hst⟩ then c s(s, y.val) + c s(t, y.val)
      else if y = ⟨s, hst⟩ then c s(s, x.val) + c s(t, x.val) else c s(x.val, y.val) := rfl

/-- Diagonal entries of `contractPairWeight` vanish. -/
@[simp] theorem contractPairWeight_self [AddCommMonoid K] {s t : V} (hst : s ≠ t) (c : Sym2 V → K)
    (x : {v : V // v ≠ t}) : contractPairWeight hst c s(x, x) = 0 := by simp [contractPairWeight_mk]

/-- Weight between the merged vertex `⟨s, hst⟩` and any distinct `x` sums weights to `s` and `t`. -/
@[simp] theorem contractPairWeight_left_of_ne [AddCommMonoid K] {s t : V} (hst : s ≠ t)
    (c : Sym2 V → K) {x : {v : V // v ≠ t}} (hx : x ≠ ⟨s, hst⟩) :
    contractPairWeight hst c s(⟨s, hst⟩, x) = c s(s, x.val) + c s(t, x.val) := by
  simp [contractPairWeight_mk, Ne.symm hx]

/-- Symmetric form of `contractPairWeight_left_of_ne` with `⟨s, hst⟩` in the second slot. -/
@[simp] theorem contractPairWeight_right_of_ne [AddCommMonoid K] {s t : V} (hst : s ≠ t)
    (c : Sym2 V → K) {x : {v : V // v ≠ t}} (hx : x ≠ ⟨s, hst⟩) :
    contractPairWeight hst c s(x, ⟨s, hst⟩) = c s(s, x.val) + c s(t, x.val) := by
  simp [contractPairWeight_mk, hx]

/-- Off-diagonal evaluation of `contractPairWeight` away from `⟨s, hst⟩`. -/
theorem contractPairWeight_of_ne [AddCommMonoid K] {s t : V} (hst : s ≠ t) (c : Sym2 V → K)
    {x y : {v : V // v ≠ t}} (hxy : x ≠ y) (hx : x ≠ ⟨s, hst⟩) (hy : y ≠ ⟨s, hst⟩) :
    contractPairWeight hst c s(x, y) = c s(x.val, y.val) := by
      simp [contractPairWeight_mk, hxy, hx, hy]

/-- **Commutation of pair-cut capacity with vertex-pair contraction.** -/
theorem pairCutCapacity_contractPairWeight [Fintype V] [AddCommMonoid K] {s t : V} (hst : s ≠ t)
    (c : Sym2 V → K) (U : Finset {v : V // v ≠ t}) :
    pairCutCapacity (contractPairWeight hst c) U =
      pairCutCapacity c (expandContracted hst U) := by
  classical
  have hcr : ∀ p : Sym2 V, (p.map (toContracted hst)).Crosses (U : Set {u : V // u ≠ t}) ↔
      p.Crosses (expandContracted hst U : Set V) := fun p ↦ by
    induction p using Sym2.inductionOn with | _ a b => simp [toContracted_mem_iff]
  rw [pairCutCapacity_def, pairCutCapacity_def]; simp_rw [← hcr]
  rw [← Finset.sum_fiberwise univ (Sym2.map (toContracted hst))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using Sym2.inductionOn with | _ x y =>
    by_cases hq : s(x, y).Crosses (U : Set {v : V // v ≠ t})
    · have hxy : x ≠ y := by rintro rfl; exact Sym2.not_crosses_diag x _ hq
      have hc : (∑ p ∈ univ with p.map (toContracted hst) = s(x, y),
          if (p.map (toContracted hst)).Crosses (U : Set {v : V // v ≠ t}) then c p else 0) =
          ∑ p ∈ univ with p.map (toContracted hst) = s(x, y), c p :=
        sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]; simp [hq]
      simp only [hq, ↓reduceIte, hc]
      have hside : ∀ z : {v : V // v ≠ t}, z ≠ ⟨s, hst⟩ →
          (univ.filter fun p : Sym2 V ↦ p.map (toContracted hst) = s(⟨s, hst⟩, z)) =
            {s(s, z.val), s(t, z.val)} := fun z hz ↦ by
        ext p; induction p using Sym2.inductionOn with | _ a b =>
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          change (s(toContracted hst a, toContracted hst b) = s(⟨s, hst⟩, z)) ↔ _
          simp only [Sym2.eq_iff, toContracted_eq_iff, hz, false_and, or_false, true_and]; tauto
      by_cases hx : x = ⟨s, hst⟩
      · subst hx; rw [hside y (Ne.symm hxy),
          sum_pair (by simp [hst, Subtype.coe_ne_coe.mpr hxy]), contractPairWeight_mk]; simp [hxy]
      · by_cases hy : y = ⟨s, hst⟩
        · subst hy
          have hsw : (univ.filter fun p : Sym2 V ↦ p.map (toContracted hst) = s(x, ⟨s, hst⟩)) =
              univ.filter fun p : Sym2 V ↦ p.map (toContracted hst) = s(⟨s, hst⟩, x) := by
            simp_rw [Sym2.eq_swap (a := x)]
          rw [hsw, hside x hx, sum_pair (by simp [hst, Subtype.coe_ne_coe.mpr (Ne.symm hx)]),
            contractPairWeight_mk]; simp [hx]
        · rw [show (univ.filter fun p : Sym2 V ↦ p.map (toContracted hst) = s(x, y)) =
              {s(x.val, y.val)} by
            ext p; induction p using Sym2.inductionOn with | _ a b =>
              simp only [mem_filter, mem_univ, true_and, mem_singleton]
              change (s(toContracted hst a, toContracted hst b) = s(x, y)) ↔
                s(a, b) = s(x.val, y.val)
              simp [toContracted_eq_iff, hx, hy], sum_singleton, contractPairWeight_mk]
          simp [hxy, hx, hy]
    · simp only [hq, ↓reduceIte]; symm
      exact sum_eq_zero fun p hp ↦ by rw [(mem_filter.mp hp).2]; simp [hq]
end Contraction
section ContractionDichotomy
variable {V K : Type*} [Fintype V] [DecidableEq V] [LinearOrder K]

private theorem compl_singleton_of_univ_pair {s t : V} (hst : s ≠ t)
    (huniv : ({s, t} : Finset V) = univ) : ({t} : Finset V)ᶜ = {s} := by
  ext v; rcases mem_insert.mp (huniv ▸ mem_univ v) with rfl | hvt <;>
    [simp [hst]; (rw [mem_singleton.mp hvt]; simp [Ne.symm hst])]

/-- On `V = {s, t}` (`s ≠ t`), `λ_f(s, t) = f {t}` for symmetric `f`. -/
theorem pairMinimumValue_eq_singleton_of_card_two [Zero K] {s t : V} (hst : s ≠ t)
    (hcard : Fintype.card V = 2) {f : Finset V → K} (hf : ∀ S : Finset V, f Sᶜ = f S) :
    TerminalCut.pairMinimumValue f s t = f {t} := by
  have huniv : ({s, t} : Finset V) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [hst, hcard])
  have hmin : TerminalCut.IsMinimum f {s} {t} {s} := TerminalCut.isMinimum_singleton_iff.mpr
    ⟨mem_singleton_self s, mem_singleton.not.mpr (Ne.symm hst), fun T hsT htT ↦ by
      rw [show T = {s} by ext v; rcases mem_insert.mp (huniv ▸ mem_univ v) with rfl | hvt <;>
        [simp [hsT]; (rw [mem_singleton.mp hvt]; simp [htT, Ne.symm hst])]]⟩
  rw [hmin.pairMinimumValue_eq, ← compl_singleton_of_univ_pair hst huniv, hf]

/-- On `V = {s, t}` (`s ≠ t`), `globalMinimumValue f = f {t}` for symmetric `f`. -/
theorem globalMinimumValue_eq_singleton_of_card_two [Nontrivial V] {s t : V} (hst : s ≠ t)
    (hcard : Fintype.card V = 2) {f : Finset V → K} (hf : ∀ S : Finset V, f Sᶜ = f S) :
    globalMinimumValue f = f {t} := by
  have huniv : ({s, t} : Finset V) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [hst, hcard])
  refine le_antisymm (globalMinimumValue_le f (isGlobalCut_singleton t)) ?_
  obtain ⟨S, hS⟩ := exists_isGlobalMinimum f; rw [← ((isGlobalMinimum_iff_value_eq f).mp hS).2]
  obtain ⟨hSne, hSu⟩ := isGlobalCut_iff_nonempty_and_ne_univ.mp hS.1
  have hcardS : S.card = 1 := by
    have := card_pos.mpr hSne; have := card_lt_card (ssubset_univ_iff.mpr hSu)
    rw [card_univ, hcard] at this; omega
  obtain ⟨u, rfl⟩ := card_eq_one.mp hcardS
  rcases mem_insert.mp (huniv ▸ mem_univ u) with rfl | hut
  · rw [← compl_singleton_of_univ_pair hst huniv, hf]
  · rw [mem_singleton.mp hut]

/-- Two-vertex Stoer--Wagner base case when `Fintype.card V = 2`. -/
theorem globalMinimumValue_eq_pairMinimumValue_of_card_two [Nontrivial V] [Zero K] {s t : V}
    (hst : s ≠ t) (hcard : Fintype.card V = 2) {f : Finset V → K}
    (hf : ∀ S : Finset V, f Sᶜ = f S) :
    globalMinimumValue f = TerminalCut.pairMinimumValue f s t := by
  rw [globalMinimumValue_eq_singleton_of_card_two hst hcard hf,
    pairMinimumValue_eq_singleton_of_card_two hst hcard hf]

/-- Deleting a single vertex from a type of cardinality `≥ 3` leaves a nontrivial subtype. -/
theorem nontrivial_subtype_ne_of_three_le_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) (t : α) : Nontrivial {v : α // v ≠ t} := by
  classical
  apply Fintype.one_lt_card_iff_nontrivial.mp
  have h1 : Fintype.card {x : α // x = t} = 1 := Fintype.card_ofSubsingleton ⟨t, rfl⟩
  have hsub : Fintype.card {v : α // v ≠ t} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, h1]
  omega

/-- **Stoer--Wagner Contraction Dichotomy.** -/
theorem globalMinimumValue_eq_min_pairMinimumValue_contractSet [Nontrivial V] [Zero K]
    {s t : V} (hst : s ≠ t) [Nontrivial {v : V // v ≠ t}]
    {f : Finset V → K} (hf : ∀ S : Finset V, f Sᶜ = f S) :
    globalMinimumValue f =
      min (TerminalCut.pairMinimumValue f s t) (globalMinimumValue (contractSet hst f)) := by
  apply le_antisymm
  · refine le_min (globalMinimumValue_le_pairMinimumValue f hst) ?_
    obtain ⟨U, hU⟩ := exists_isGlobalMinimum (contractSet hst f)
    rw [← ((isGlobalMinimum_iff_value_eq _).mp hU).2, contractSet_apply]
    exact globalMinimumValue_le f ((isGlobalCut_expandContracted_iff hst).mpr hU.1)
  · obtain ⟨S, hS⟩ := exists_isGlobalMinimum f; rw [← ((isGlobalMinimum_iff_value_eq f).mp hS).2]
    by_cases hiff : s ∈ S ↔ t ∈ S
    · have hUcut : IsGlobalCut (restrictContracted t S) := by
        rw [← isGlobalCut_expandContracted_iff hst, expandContracted_restrictContracted hst hiff]
        exact hS.1
      exact (min_le_right _ _).trans ((globalMinimumValue_le _ hUcut).trans_eq
        (by rw [contractSet_apply, expandContracted_restrictContracted hst hiff]))
    · by_cases hs : s ∈ S
      · exact (min_le_left _ _).trans
          (TerminalCut.pairMinimumValue_le f hs fun ht ↦ hiff ⟨fun _ ↦ ht, fun _ ↦ hs⟩)
      · have ht : t ∈ S := by by_contra hnt; exact hiff ⟨fun h ↦ absurd h hs, fun h ↦ absurd h hnt⟩
        exact (min_le_left _ _).trans ((TerminalCut.pairMinimumValue_le f (mem_compl.mpr hs)
          (by simpa using ht)).trans_eq (hf S))
end ContractionDichotomy

/-! ### 3. Queyranne's Pendent-Pair Theorem and Maximum-Adjacency Orderings -/

section Orderings
variable {V K : Type*}

/-- The prefix subset `W_k = {v 0, …, v (k - 1)}` of an enumeration `v : Fin n ≃ V`. -/
def orderingPrefix {n : ℕ} (v : Fin n ≃ V) (k : ℕ) : Finset V :=
  (univ.filter fun i : Fin n ↦ i.val < k).map v.toEmbedding

/-- Definitional unfolding of `TauCeti.orderingPrefix`. -/
theorem orderingPrefix_def {n : ℕ} (v : Fin n ≃ V) (k : ℕ) :
    orderingPrefix v k = (univ.filter fun i : Fin n ↦ i.val < k).map v.toEmbedding := rfl

/-- Membership characterization of `TauCeti.orderingPrefix` via `v.symm`. -/
@[simp, grind =] theorem mem_orderingPrefix_iff {n : ℕ} (v : Fin n ≃ V) {k : ℕ} {x : V} :
    x ∈ orderingPrefix v k ↔ (v.symm x).val < k := by
  simp only [orderingPrefix_def, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, hvi⟩ ↦ hvi ▸ by simpa using hi, fun hx ↦ ⟨v.symm x, hx, v.apply_symm_apply x⟩⟩

/-- The length-`0` prefix `orderingPrefix v 0` is empty. -/
@[simp] theorem orderingPrefix_zero {n : ℕ} (v : Fin n ≃ V) :
    orderingPrefix v 0 = ∅ := by ext x; simp

private theorem orderingPrefix_succ [DecidableEq V] {n : ℕ} (v : Fin n ≃ V) {k : ℕ} (hk : k < n) :
    orderingPrefix v (k + 1) = insert (v ⟨k, hk⟩) (orderingPrefix v k) := by
  ext x; simp only [mem_orderingPrefix_iff, mem_insert]
  refine ⟨fun hx ↦ (Nat.lt_succ_iff_lt_or_eq.mp hx).elim Or.inr fun heq ↦
      Or.inl ((v.apply_symm_apply x).symm.trans (congrArg v (Fin.ext heq))), ?_⟩
  rintro (rfl | hlt); exacts [by simp, Nat.lt_succ_of_lt hlt]

private theorem orderingPrefix_one {n : ℕ} (v : Fin n ≃ V) (hn : 0 < n) :
    orderingPrefix v 1 = {v ⟨0, hn⟩} := by
  classical rw [orderingPrefix_succ v hn, orderingPrefix_zero, insert_empty_eq]

private theorem orderingPrefix_pred_eq_compl_singleton [Fintype V] [DecidableEq V] {n : ℕ}
    (v : Fin n ≃ V) (hn : 1 ≤ n) :
    orderingPrefix v (n - 1) = ({v ⟨n - 1, by omega⟩} : Finset V)ᶜ := by
  ext x; simp only [mem_orderingPrefix_iff, mem_compl, mem_singleton]; have := (v.symm x).isLt
  refine ⟨fun hx hEq ↦ by subst hEq; simp only [Equiv.symm_apply_apply] at hx; omega, fun hne ↦ ?_⟩
  have : (v.symm x).val ≠ n - 1 := fun heq ↦
    hne ((v.apply_symm_apply x).symm.trans (congrArg v (Fin.ext heq))); omega

/-- An enumeration `v : Fin n ≃ V` is a **Queyranne ordering** for `f : Finset V → K`. -/
def IsQueyranneOrdering [DecidableEq V] [Add K] [LE K] (f : Finset V → K) {n : ℕ}
    (v : Fin n ≃ V) : Prop := ∀ i j : Fin n, 0 < i.val → i ≤ j →
  f (insert (v i) (orderingPrefix v i.val)) + f {v j} ≤
    f (insert (v j) (orderingPrefix v i.val)) + f {v i}

/-- Characterization of `TauCeti.IsQueyranneOrdering` by its greedy prefix inequality. -/
@[simp, grind =] theorem isQueyranneOrdering_iff [DecidableEq V] [Add K] [LE K]
    {f : Finset V → K} {n : ℕ} {v : Fin n ≃ V} :
    IsQueyranneOrdering f v ↔ ∀ i j : Fin n, 0 < i.val → i ≤ j →
      f (insert (v i) (orderingPrefix v i.val)) + f {v j} ≤
        f (insert (v j) (orderingPrefix v i.val)) + f {v i} := Iff.rfl

/-- An enumeration `v : Fin n ≃ V` is a **maximum-adjacency ordering** for `c : Sym2 V → K`. -/
def IsMaxAdjacencyOrdering [AddCommMonoid K] [LE K] (c : Sym2 V → K) {n : ℕ}
    (v : Fin n ≃ V) : Prop := ∀ i j : Fin n, 0 < i.val → i ≤ j →
  ∑ u ∈ orderingPrefix v i.val, c s(u, v j) ≤ ∑ u ∈ orderingPrefix v i.val, c s(u, v i)

/-- Characterization of `TauCeti.IsMaxAdjacencyOrdering` by prefix adjacency-weight sums. -/
@[simp, grind =] theorem isMaxAdjacencyOrdering_iff [AddCommMonoid K] [LE K] {c : Sym2 V → K}
    {n : ℕ} {v : Fin n ≃ V} : IsMaxAdjacencyOrdering c v ↔ ∀ i j : Fin n, 0 < i.val → i ≤ j →
      ∑ u ∈ orderingPrefix v i.val, c s(u, v j) ≤ ∑ u ∈ orderingPrefix v i.val, c s(u, v i) :=
        Iff.rfl

private theorem exists_greedy_equiv [Fintype V]
    (r : Finset V → V → V → Prop) (htot : ∀ W x y, r W x y ∨ r W y x)
    (htrans : ∀ W ⦃x y z⦄, r W x y → r W y z → r W x z) (v₀ : V) :
    ∃ v : Fin (Fintype.card V) ≃ V, v ⟨0, Fintype.card_pos_iff.mpr ⟨v₀⟩⟩ = v₀ ∧
      ∀ i j : Fin (Fintype.card V), 0 < i.val → i ≤ j → r (orderingPrefix v i.val) (v i) (v j) := by
  classical
  have hmin : ∀ W : Finset V, ∀ {s : Finset V}, s.Nonempty → ∃ m ∈ s, ∀ y ∈ s, r W m y := by
    intro W s hs; induction hs using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, mem_singleton_self a, fun y hy ↦ by
        rw [mem_singleton.mp hy]; exact (htot W a a).elim id id⟩
    | cons a t _ _ ih =>
      obtain ⟨m, hm, hm0⟩ := ih; rcases htot W a m with ham | hma
      · exact ⟨a, mem_cons_self a t, fun y hy ↦ (mem_cons.mp hy).elim
          (fun hEq ↦ by rw [hEq]; exact (htot W a a).elim id id) fun hyt ↦ htrans W ham (hm0 y hyt)⟩
      · exact ⟨m, mem_cons.mpr (Or.inr hm), fun y hy ↦
          (mem_cons.mp hy).elim (fun hEq ↦ hEq ▸ hma) (hm0 y)⟩
  let embP : ∀ {k : ℕ}, (Fin k ↪ V) → ℕ → Finset V := fun {k} f m ↦
    (univ.filter fun i : Fin k ↦ i.val < m).map f
  have hstep : ∀ k : ℕ, (hk1 : 1 ≤ k) → k ≤ Fintype.card V → ∃ f : Fin k ↪ V, f ⟨0, hk1⟩ = v₀ ∧
      ∀ (i : Fin k), 0 < i.val → ∀ z ∉ embP f i.val, r (embP f i.val) (f i) z := by
    intro k hk1; induction k with
    | zero => omega
    | succ k ih =>
      intro hk_le; by_cases hk0 : k = 0
      · subst hk0
        exact ⟨⟨fun _ ↦ v₀, fun i j _ ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩, rfl,
          fun i hi ↦ absurd hi (by have := i.isLt; omega)⟩
      · obtain ⟨f, hf0, hfinv⟩ := ih (by omega) (by omega); let W : Finset V := univ.map f
        have hrem : (univ \ W).Nonempty :=
          sdiff_nonempty.mpr fun hs ↦ not_le_of_gt (by simpa [W] using hk_le) (card_le_card hs)
        obtain ⟨x, hx_mem, hxmin⟩ := hmin W hrem
        have hxW : x ∉ W := (mem_sdiff.mp hx_mem).2
        let gFun : Fin (k + 1) → V := fun a ↦ if ha : a.val < k then f ⟨a.val, ha⟩ else x
        have hgi : Function.Injective gFun := fun a b hab ↦ by
          by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
            simp only [gFun, ha, hb, ↓reduceDIte] at hab
          · have heq := congrArg Fin.val (f.injective hab); exact Fin.ext heq
          · exact absurd (hab ▸ mem_map.mpr ⟨⟨a.val, ha⟩, mem_univ _, rfl⟩) hxW
          · exact absurd (hab.symm ▸ mem_map.mpr ⟨⟨b.val, hb⟩, mem_univ _, rfl⟩) hxW
          · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
        let g : Fin (k + 1) ↪ V := ⟨gFun, hgi⟩
        have hpref : ∀ m ≤ k, embP g m = embP f m := fun m hm ↦ by
          ext u; simp only [embP, mem_map, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨a, ha, hga⟩ ↦ ⟨⟨a.val, lt_of_lt_of_le ha hm⟩, ha,
              by simpa [g, gFun, lt_of_lt_of_le ha hm] using hga⟩,
            fun ⟨i, hi, hfi⟩ ↦ ⟨⟨i.val, by omega⟩, hi, by simpa [g, gFun, i.isLt] using hfi⟩⟩
        refine ⟨g, by simpa [g, gFun, show 0 < k by omega] using hf0, fun i hi z hz ↦ ?_⟩
        by_cases hik : i.val < k
        · rw [hpref i.val (le_of_lt hik)] at hz ⊢; simpa [g, gFun, hik] using hfinv ⟨i.val,
          hik⟩ hi z hz
        · have hpk : embP f k = W := by ext u; simp [embP, W]
          rw [show i.val = k by have := i.isLt; omega, hpref k le_rfl, hpk] at hz ⊢
          simpa [g, gFun, hik] using hxmin z (mem_sdiff.mpr ⟨mem_univ z, hz⟩)
  obtain ⟨f, hf0, hfinv⟩ := hstep (Fintype.card V) (Fintype.card_pos_iff.mpr ⟨v₀⟩) le_rfl
  let v : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, Fintype.card_fin _⟩)
  have hpeq : ∀ m, orderingPrefix v m = embP f m := fun m ↦ by
    ext u; simp only [orderingPrefix_def, embP, mem_map, mem_filter, mem_univ, true_and]; rfl
  exact ⟨v, hf0, fun i j hi hij ↦ hpeq i.val ▸
    hfinv i hi (v j) (by rw [← hpeq]; simp [not_lt.mpr hij])⟩

/-- **Greedy existence of Queyranne orderings** from any seed vertex `v₀ : V`. -/
theorem exists_isQueyranneOrdering [Fintype V] [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] (f : Finset V → K) (v₀ : V) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      v ⟨0, Fintype.card_pos_iff.mpr ⟨v₀⟩⟩ = v₀ ∧ IsQueyranneOrdering f v := by
  refine exists_greedy_equiv (fun W x y ↦ f (insert x W) + f {y} ≤ f (insert y W) + f {x})
    (fun _ _ _ ↦ le_total _ _) (fun W x y z hxy hyz ↦ ?_) v₀
  refine le_of_add_le_add_right (a := f (insert y W) + f {y}) ?_
  calc (f (insert x W) + f {z}) + (f (insert y W) + f {y})
      = (f (insert x W) + f {y}) + (f (insert y W) + f {z}) := by ac_rfl
    _ ≤ (f (insert y W) + f {x}) + (f (insert z W) + f {y}) := add_le_add hxy hyz
    _ = (f (insert z W) + f {x}) + (f (insert y W) + f {y}) := by ac_rfl

/-- **Greedy existence of maximum-adjacency orderings** from any seed vertex `v₀ : V`. -/
theorem exists_isMaxAdjacencyOrdering [Fintype V] [AddCommMonoid K]
    [LinearOrder K] (c : Sym2 V → K) (v₀ : V) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      v ⟨0, Fintype.card_pos_iff.mpr ⟨v₀⟩⟩ = v₀ ∧ IsMaxAdjacencyOrdering c v :=
  exists_greedy_equiv (fun W x y ↦ ∑ u ∈ W, c s(u, y) ≤ ∑ u ∈ W, c s(u, x))
    (fun _ _ _ ↦ le_total _ _) (fun _ _ _ _ hxy hyz ↦ hyz.trans hxy) v₀
end Orderings
section QueyrannePrefix
variable {V K : Type*} [DecidableEq V] [AddCommMonoid K] [Preorder K]

private theorem submodular_insert_sdiff_le {f : Finset V → K} (hf : IsSubmodular f)
    {W A : Finset V} (hA : A ⊆ W) {y : V} (hy : y ∉ W) :
    f (insert y W) + f A ≤ f W + f (A ∪ {y}) := by
  have hun : W ∪ (A ∪ {y}) = insert y W := by
    rw [← union_assoc, union_eq_left.mpr hA, union_comm, singleton_union]
  have hint : W ∩ (A ∪ {y}) = A := by
    ext u; simp only [mem_inter, mem_union, mem_singleton]
    exact ⟨fun ⟨huW, h⟩ ↦ h.elim id fun hEq ↦ absurd (hEq ▸ huW) hy, fun huA ↦ ⟨hA huA, Or.inl huA⟩⟩
  simpa only [hun, hint] using hf.apply W (A ∪ {y})

/-- **Queyranne's Prefix Separation Inequality.** -/
theorem IsQueyranneOrdering.prefix_add_singleton_le [IsOrderedCancelAddMonoid K]
    {f : Finset V → K} {n : ℕ} {v : Fin n ≃ V}
    (hv : IsQueyranneOrdering f v) (hf : IsSubmodular f)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {x : Fin n} (hkx : k ≤ x.val)
    {C : Finset V} (hC : C ⊆ orderingPrefix v k) (hlast : v ⟨k - 1, by omega⟩ ∈ C) :
    f (orderingPrefix v k) + f {v x} ≤ f C + f ((orderingPrefix v k \ C) ∪ {v x}) := by
  induction k generalizing x C with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp [Subset.antisymm hC
        (by rw [orderingPrefix_one v (by omega), singleton_subset_iff]; exact hlast)]
    · have hm1 : 1 ≤ m := by omega
      have hmn : m < n := by omega
      let vm : V := v ⟨m, hmn⟩; let W : Finset V := orderingPrefix v m
      have hWm1 : orderingPrefix v (m + 1) = insert vm W := orderingPrefix_succ v hmn
      let C' : Finset V := C.erase vm
      have hC_ins : insert vm C' = C := insert_erase hlast
      have hC_un : C' ∪ {vm} = C := by rw [union_comm, singleton_union, hC_ins]
      have hC'_sub : C' ⊆ W := fun u hu ↦
        let ⟨hne, huC⟩ := mem_erase.mp hu; (mem_insert.mp (hWm1 ▸ hC huC)).resolve_left hne
      have hsdiff : orderingPrefix v (m + 1) \ C = W \ C' := by
        rw [hWm1, ← hC_ins]; ext u; by_cases huv : u = vm
        · subst huv; simp [W, vm]
        · simp [huv]
      rw [hsdiff]
      by_cases hprev : v ⟨m - 1, by omega⟩ ∈ C'
      · have h1 := ih hm1 hmn (x := x) (by omega) hC'_sub hprev
        have h2 : f (orderingPrefix v (m + 1)) + f C' ≤ f W + f C := by
          rw [hWm1, ← hC_un]; exact submodular_insert_sdiff_le hf hC'_sub (by simp [W, vm])
        refine le_of_add_le_add_right (a := f W + f C') ?_
        exact (by ac_rfl : _ = (f (orderingPrefix v (m + 1)) + f C') + (f W + f {v x})).trans_le
          ((add_le_add h2 h1).trans_eq (by ac_rfl))
      · let D : Finset V := W \ C'
        have hsdiff_D : (W \ D) ∪ {vm} = C := by rw [Finset.sdiff_sdiff_eq_self hC'_sub, hC_un]
        have h1 : f W + f {vm} ≤ f D + f C := by
          simpa only [D, W, vm, hsdiff_D] using ih hm1 hmn (x := ⟨m, hmn⟩) (le_refl m) sdiff_subset
            (mem_sdiff.mpr ⟨by simp [show m - 1 < m by omega], hprev⟩)
        have h2 : f (insert (v x) W) + f D ≤ f W + f (D ∪ {v x}) :=
          submodular_insert_sdiff_le hf sdiff_subset (by simp [W, show ¬ x.val < m by omega])
        have h3 : f (orderingPrefix v (m + 1)) + f {v x} ≤ f (insert (v x) W) + f {vm} :=
          hWm1 ▸ hv ⟨m, hmn⟩ x hm1 (Fin.le_def.mpr (by dsimp; omega))
        refine le_of_add_le_add_right (a := f (insert (v x) W) + f D + f W + f {vm}) ?_
        exact (by ac_rfl : _ = (f (orderingPrefix v (m + 1)) + f {v x}) +
            (f (insert (v x) W) + f D) + (f W + f {vm})).trans_le
          ((add_le_add (add_le_add h3 h2) h1).trans_eq (by ac_rfl))
end QueyrannePrefix
section QueyrannePendentPair
variable {V K : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
  [IsOrderedCancelAddMonoid K]

/-- Distinctness of the pendent pair `v (n - 2) ≠ v (n - 1)` for `2 ≤ n`. -/
theorem pendentPair_ne {α : Type*} {n : ℕ} (hn : 2 ≤ n) (v : Fin n ≃ α) :
    v ⟨n - 2, by omega⟩ ≠ v ⟨n - 1, by omega⟩ := fun h ↦ by
  have := congrArg Fin.val (v.injective h); dsimp at this; omega

private theorem singleton_last_le_aux {f : Finset V → K} (hf : IsSymmSubmodular f)
    {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V} (hv : IsQueyranneOrdering f v) {S : Finset V}
    (hs : v ⟨n - 2, by omega⟩ ∈ S) (ht : v ⟨n - 1, by omega⟩ ∉ S) :
    f {v ⟨n - 1, by omega⟩} ≤ f S := by
  have hpref := orderingPrefix_pred_eq_compl_singleton v (by omega : 1 ≤ n)
  have hS_sub : S ⊆ orderingPrefix v (n - 1) :=
    hpref ▸ fun u hu ↦ mem_compl.mpr (mem_singleton.not.mpr fun hEq ↦ ht (hEq ▸ hu))
  have hidx : (⟨(n - 1) - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have hineq := hv.prefix_add_singleton_le hf.submodular (k := n - 1) (by omega) (by omega)
    (x := ⟨n - 1, by omega⟩) (le_refl (n - 1)) hS_sub (hidx ▸ hs)
  have hcompl_S : (({v ⟨n - 1, by omega⟩} : Finset V)ᶜ \ S) ∪ {v ⟨n - 1, by omega⟩} = Sᶜ := by
    ext u; by_cases hut : u = v ⟨n - 1, by omega⟩ <;> [subst hut; skip] <;> simp [*]
  rw [hpref, hf.symm {v ⟨n - 1, by omega⟩}, hcompl_S, hf.symm S] at hineq
  exact le_of_nsmul_le_nsmul_right (n := 2) (by decide) (by simpa [two_nsmul] using hineq)

/-- Every subset `S` separating `v (n - 2)` and `v (n - 1)` satisfies `f {v (n - 1)} ≤ f S`. -/
theorem IsQueyranneOrdering.singleton_last_le_of_separates {f : Finset V → K}
    (hf : IsSymmSubmodular f) {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V}
    (hv : IsQueyranneOrdering f v) {S : Finset V}
    (hsep : (v ⟨n - 2, by omega⟩ ∈ S ∧ v ⟨n - 1, by omega⟩ ∉ S) ∨
      (v ⟨n - 1, by omega⟩ ∈ S ∧ v ⟨n - 2, by omega⟩ ∉ S)) :
    f {v ⟨n - 1, by omega⟩} ≤ f S :=
  hsep.elim (fun ⟨hs, ht⟩ ↦ singleton_last_le_aux hf hn hv hs ht) fun ⟨ht, hs⟩ ↦
    hf.symm S ▸ singleton_last_le_aux hf hn hv (mem_compl.mpr hs) (by simpa using ht)

/-- **Queyranne's Pendent-Pair Theorem.** `{v (n - 1)}` is a minimum `{v (n - 1)}`--`{v (n - 2)}`
terminal cut. -/
theorem IsQueyranneOrdering.isMinimum_singleton_last {f : Finset V → K} (hf : IsSymmSubmodular f)
    {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V} (hv : IsQueyranneOrdering f v) :
    TerminalCut.IsMinimum f {v ⟨n - 1, by omega⟩} {v ⟨n - 2, by omega⟩}
      {v ⟨n - 1, by omega⟩} :=
  TerminalCut.isMinimum_singleton_iff.mpr ⟨mem_singleton_self _,
    mem_singleton.not.mpr (pendentPair_ne hn v),
    fun _ htT hsT ↦ hv.singleton_last_le_of_separates hf hn (Or.inr ⟨htT, hsT⟩)⟩

/-- Complement form: `orderingPrefix v (n - 1)` is a minimum `{v (n - 2)}`--`{v (n - 1)}` cut. -/
theorem IsQueyranneOrdering.isMinimum_orderingPrefix_penultimate {f : Finset V → K}
    (hf : IsSymmSubmodular f) {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V} (hv : IsQueyranneOrdering f v) :
    TerminalCut.IsMinimum f {v ⟨n - 2, by omega⟩} {v ⟨n - 1, by omega⟩}
      (orderingPrefix v (n - 1)) :=
  orderingPrefix_pred_eq_compl_singleton v (by omega) ▸
    (hv.isMinimum_singleton_last hf hn).compl hf.symm

/-- Pairwise minimum-cut value formula `λ_f(v (n - 2), v (n - 1)) = f {v (n - 1)}`. -/
theorem IsQueyranneOrdering.pairMinimumValue_penultimate_last {f : Finset V → K}
    (hf : IsSymmSubmodular f) {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V} (hv : IsQueyranneOrdering f v) :
    TerminalCut.pairMinimumValue f (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) =
      f {v ⟨n - 1, by omega⟩} :=
  (TerminalCut.pairMinimumValue_comm hf.symm _ _).trans
    (hv.isMinimum_singleton_last hf hn).pairMinimumValue_eq

/-- Contraction recurrence for global minimum cuts along a Queyranne ordering. -/
theorem IsQueyranneOrdering.globalMinimumValue_eq_min_contractSet [Nontrivial V] {f : Finset V → K}
    (hf : IsSymmSubmodular f) {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V} (hv : IsQueyranneOrdering f v)
    [Nontrivial {u : V // u ≠ v ⟨n - 1, by omega⟩}] :
    globalMinimumValue f =
      min (f {v ⟨n - 1, by omega⟩}) (globalMinimumValue (contractSet (pendentPair_ne hn v) f)) := by
  rw [globalMinimumValue_eq_min_pairMinimumValue_contractSet (pendentPair_ne hn v) hf.symm,
    hv.pairMinimumValue_penultimate_last hf hn]

/-- Contraction recurrence for global minimum cuts along a Queyranne ordering when `3 ≤ n`. -/
theorem IsQueyranneOrdering.globalMinimumValue_eq_min_of_three_le [Nontrivial V] {f : Finset V → K}
    (hf : IsSymmSubmodular f) {n : ℕ} (hn : 3 ≤ n) {v : Fin n ≃ V} (hv : IsQueyranneOrdering f v) :
    have : Nontrivial {u : V // u ≠ v ⟨n - 1, by omega⟩} := nontrivial_subtype_ne_of_three_le_card
      (by rw [← Fintype.card_congr v, Fintype.card_fin]; omega) (v ⟨n - 1, by omega⟩)
    globalMinimumValue f = min (f {v ⟨n - 1, by omega⟩})
      (globalMinimumValue (contractSet (pendentPair_ne (by omega) v) f)) := by
  have : Nontrivial {u : V // u ≠ v ⟨n - 1, by omega⟩} := nontrivial_subtype_ne_of_three_le_card
    (by rw [← Fintype.card_congr v, Fintype.card_fin]; omega) (v ⟨n - 1, by omega⟩)
  exact hv.globalMinimumValue_eq_min_contractSet hf (by omega)
end QueyrannePendentPair

/-! ### 4. Stoer--Wagner Maximum-Adjacency Equivalence and Pendent-Pair Corollaries -/

section StoerWagnerIdentities
variable {V K : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid K]

private theorem sum_sym2_of_incident {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (g : Sym2 α → K) (hzero : ∀ x y : α, x ≠ a → y ≠ a → g s(x, y) = 0) (hdiag : g s(a, a) = 0) :
    ∑ p : Sym2 α, g p = ∑ x ∈ univ.erase a, g s(a, x) := by
  let emb : α ↪ Sym2 α :=
    ⟨fun b ↦ s(a, b), fun _ _ h ↦ by rcases Sym2.eq_iff.mp h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
  have hsub : ∑ p : Sym2 α, g p = ∑ p ∈ (univ.erase a).map emb, g p := by
    refine (sum_subset (subset_univ _) fun p _ hp ↦ ?_).symm
    induction p using Sym2.inductionOn with | _ x y =>
      by_cases hxa : x = a
      · subst hxa; by_cases hya : y = x
        · subst hya; exact hdiag
        · exact absurd (mem_map.mpr ⟨y, mem_erase.mpr ⟨hya, mem_univ y⟩, rfl⟩) hp
      · by_cases hya : y = a
        · subst hya
          exact absurd (mem_map.mpr ⟨x, mem_erase.mpr ⟨hxa, mem_univ x⟩, Sym2.eq_swap⟩) hp
        · exact hzero x y hxa hya
  rw [hsub, sum_map]; rfl

/-- The pair-cut capacity of `{z}` equals `∑ u ∈ univ.erase z, c s(u, z)`. -/
theorem pairCutCapacity_singleton (c : Sym2 V → K) (z : V) :
    pairCutCapacity c {z} = ∑ u ∈ univ.erase z, c s(u, z) := by
  classical rw [pairCutCapacity_def, sum_sym2_of_incident z _
    (fun x y hx hy ↦ by simp [hx, hy]) (by simp)]
  exact sum_congr rfl fun u hu ↦ by simp [(mem_erase.mp hu).1, Sym2.eq_swap]

/-- **Pair-cut capacity insertion identity.** -/
theorem pairCutCapacity_insert_add_two_sum (c : Sym2 V → K) {W : Finset V} {z : V} (hz : z ∉ W) :
    pairCutCapacity c (insert z W) + (∑ u ∈ W, c s(u, z) + ∑ u ∈ W, c s(u, z)) =
      pairCutCapacity c W + pairCutCapacity c {z} := by
  classical
  have hcs : ∑ u ∈ W, c s(u, z) + ∑ u ∈ W, c s(u, z) = ∑ p : Sym2 V,
      if p.Crosses (W : Set V) ∧ p.Crosses (({z} : Finset V) : Set V) then c p + c p else 0 := by
    rw [sum_sym2_of_incident z _ (fun x y hx hy ↦ by simp [hx, hy]) (by simp), ← sum_add_distrib]
    refine (sum_congr rfl fun u hu ↦ ?_).trans (sum_subset
      (fun u hu ↦ mem_erase.mpr ⟨fun h ↦ hz (h ▸ hu), mem_univ u⟩) fun u _ huW ↦ by simp [huW, hz])
    simp [hu, hz, show u ≠ z from fun h ↦ hz (h ▸ hu), Sym2.eq_swap]
  rw [hcs, pairCutCapacity_def, pairCutCapacity_def, pairCutCapacity_def,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.inductionOn with | _ a b =>
    by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W <;>
      by_cases haz : a = z <;> by_cases hbz : b = z <;> simp_all [add_comm]

private theorem pairCutCapacity_ordering_balance (c : Sym2 V → K) {n : ℕ} (v : Fin n ≃ V)
    {i j : Fin n} (hij : i ≤ j) :
    (pairCutCapacity c (insert (v i) (orderingPrefix v i.val)) + pairCutCapacity c {v j}) +
      ((∑ u ∈ orderingPrefix v i.val, c s(u, v i)) + ∑ u ∈ orderingPrefix v i.val, c s(u, v i)) =
    (pairCutCapacity c (insert (v j) (orderingPrefix v i.val)) + pairCutCapacity c {v i}) +
      ((∑ u ∈ orderingPrefix v i.val, c s(u, v j)) +
        ∑ u ∈ orderingPrefix v i.val, c s(u, v j)) := by
  let W : Finset V := orderingPrefix v i.val
  have h1 := pairCutCapacity_insert_add_two_sum c (z := v i) (W := W) (by simp [W])
  have h2 := pairCutCapacity_insert_add_two_sum c (z := v j) (W := W) (by simp [W, not_lt.mpr hij])
  calc (pairCutCapacity c (insert (v i) W) + pairCutCapacity c {v j}) +
        ((∑ u ∈ W, c s(u, v i)) + ∑ u ∈ W, c s(u, v i))
      = (pairCutCapacity c W + pairCutCapacity c {v i}) + pairCutCapacity c {v j} := by
          rw [← h1]; ac_rfl
    _ = (pairCutCapacity c W + pairCutCapacity c {v j}) + pairCutCapacity c {v i} := by ac_rfl
    _ = (pairCutCapacity c (insert (v j) W) + pairCutCapacity c {v i}) +
          ((∑ u ∈ W, c s(u, v j)) + ∑ u ∈ W, c s(u, v j)) := by rw [← h2]; ac_rfl
end StoerWagnerIdentities
section StoerWagnerMaxAdjacency
variable {V K : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
  [IsOrderedCancelAddMonoid K]

private theorem isQueyranneOrdering_of_isMaxAdjacencyOrdering {c : Sym2 V → K} {n : ℕ}
    {v : Fin n ≃ V} (hv : IsMaxAdjacencyOrdering c v) :
    IsQueyranneOrdering (pairCutCapacity c) v := fun i j hi hij ↦
  le_of_add_le_add_right
    (a := (∑ u ∈ orderingPrefix v i.val, c s(u, v j)) + ∑ u ∈ orderingPrefix v i.val, c s(u, v j))
    ((add_le_add_right (add_le_add (hv i j hi hij) (hv i j hi hij)) _).trans_eq
      (pairCutCapacity_ordering_balance c v hij))

/-- **Stoer--Wagner Maximum-Adjacency Equivalence.** -/
theorem isQueyranneOrdering_pairCutCapacity_iff_isMaxAdjacencyOrdering (c : Sym2 V → K) {n : ℕ}
    (v : Fin n ≃ V) : IsQueyranneOrdering (pairCutCapacity c) v ↔ IsMaxAdjacencyOrdering c v :=
  ⟨fun hq i j hi hij ↦ le_of_nsmul_le_nsmul_right (n := 2) (by decide) (by
    simpa [two_nsmul] using le_of_add_le_add_left
      ((pairCutCapacity_ordering_balance c v hij).symm.trans_le
        (add_le_add_left (hq i j hi hij) _))),
    isQueyranneOrdering_of_isMaxAdjacencyOrdering⟩

omit [DecidableEq V] in
/-- **Stoer--Wagner Maximum-Adjacency Pendent-Pair Theorem.** -/
theorem IsMaxAdjacencyOrdering.isMinimum_pairCutCapacity_singleton_last {c : Sym2 V → K}
    (hc : ∀ x y : V, x ≠ y → 0 ≤ c s(x, y)) {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V}
    (hv : IsMaxAdjacencyOrdering c v) :
    TerminalCut.IsMinimum (pairCutCapacity c)
      {v ⟨n - 1, by omega⟩} {v ⟨n - 2, by omega⟩} {v ⟨n - 1, by omega⟩} := by
  classical
  exact (isQueyranneOrdering_of_isMaxAdjacencyOrdering hv).isMinimum_singleton_last
    (isSymmSubmodular_pairCutCapacity c hc) hn

/-- Pairwise minimum-cut value formula for a Stoer--Wagner maximum-adjacency ordering. -/
theorem IsMaxAdjacencyOrdering.pairMinimumValue_pairCutCapacity_penultimate_last {c : Sym2 V → K}
    (hc : ∀ x y : V, x ≠ y → 0 ≤ c s(x, y)) {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V}
    (hv : IsMaxAdjacencyOrdering c v) :
    TerminalCut.pairMinimumValue (pairCutCapacity c)
        (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) =
      ∑ u ∈ univ.erase (v ⟨n - 1, by omega⟩), c s(u, v ⟨n - 1, by omega⟩) := by
  rw [(isQueyranneOrdering_of_isMaxAdjacencyOrdering hv).pairMinimumValue_penultimate_last
    (isSymmSubmodular_pairCutCapacity c hc) hn, pairCutCapacity_singleton]

/-- Stoer--Wagner global minimum cut contraction step for `pairCutCapacity c`. -/
theorem IsMaxAdjacencyOrdering.globalMinimumValue_pairCutCapacity_eq_min [Nontrivial V]
    {c : Sym2 V → K} (hc : ∀ x y : V, x ≠ y → 0 ≤ c s(x, y)) {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n ≃ V} (hv : IsMaxAdjacencyOrdering c v)
    [Nontrivial {u : V // u ≠ v ⟨n - 1, by omega⟩}] :
    globalMinimumValue (pairCutCapacity c) = min (pairCutCapacity c {v ⟨n - 1, by omega⟩})
        (globalMinimumValue (pairCutCapacity (contractPairWeight (pendentPair_ne hn v) c))) := by
  have hcap : contractSet (pendentPair_ne hn v) (pairCutCapacity c) =
      pairCutCapacity (contractPairWeight (pendentPair_ne hn v) c) :=
    funext fun U ↦ (pairCutCapacity_contractPairWeight (pendentPair_ne hn v) c U).symm
  rw [(isQueyranneOrdering_of_isMaxAdjacencyOrdering hv).globalMinimumValue_eq_min_contractSet
    (isSymmSubmodular_pairCutCapacity c hc) hn, hcap]

/-- Cardinality-indexed Stoer--Wagner global minimum cut recurrence when `3 ≤ n`. -/
theorem IsMaxAdjacencyOrdering.globalMinimumValue_pairCutCapacity_eq_min_of_three_le [Nontrivial V]
    {c : Sym2 V → K} (hc : ∀ x y : V, x ≠ y → 0 ≤ c s(x, y)) {n : ℕ} (hn : 3 ≤ n)
    {v : Fin n ≃ V} (hv : IsMaxAdjacencyOrdering c v) :
    have : Nontrivial {u : V // u ≠ v ⟨n - 1, by omega⟩} := nontrivial_subtype_ne_of_three_le_card
      (by rw [← Fintype.card_congr v, Fintype.card_fin]; omega) (v ⟨n - 1, by omega⟩)
    globalMinimumValue (pairCutCapacity c) = min (pairCutCapacity c {v ⟨n - 1, by omega⟩})
        (globalMinimumValue
          (pairCutCapacity (contractPairWeight (pendentPair_ne (by omega) v) c))) := by
  have : Nontrivial {u : V // u ≠ v ⟨n - 1, by omega⟩} := nontrivial_subtype_ne_of_three_le_card
    (by rw [← Fintype.card_congr v, Fintype.card_fin]; omega) (v ⟨n - 1, by omega⟩)
  exact hv.globalMinimumValue_pairCutCapacity_eq_min hc (by omega)
end StoerWagnerMaxAdjacency

/-! ### 5. Nontrivial Separation Witnesses on `Fin 4` -/

section Witnesses
/-- `ℤ`-valued pair-weight function on the `4`-vertex path `0 --(3)-- 1 --(2)-- 2 --(1)-- 3`. -/
def pathFourPairWeight (p : Sym2 (Fin 4)) : ℤ :=
  if p = s(0, 1) then 3 else if p = s(1, 2) then 2 else if p = s(2, 3) then 1 else 0

private theorem pathFourPairWeight_nonneg (x y : Fin 4) : 0 ≤ pathFourPairWeight s(x, y) := by
  fin_cases x <;> fin_cases y <;> decide

private theorem eval_pairCutCapacity_pathFour (S : Finset (Fin 4)) :
    pairCutCapacity pathFourPairWeight S = (if (0 ∈ S ↔ 1 ∈ S) then 0 else 3) +
      (if (1 ∈ S ↔ 2 ∈ S) then 0 else 2) + (if (2 ∈ S ↔ 3 ∈ S) then 0 else 1) := by
  classical rw [pairCutCapacity_def,
    ← sum_subset (subset_univ ({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4)))) fun p _ hp ↦
      by rcases by simpa using hp with ⟨h1, h2, h3⟩; simp [pathFourPairWeight, h1, h2, h3],
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
    simp [pathFourPairWeight, h0, h1, h2, h3]

/-- The identity ordering `0, 1, 2, 3` is a maximum-adjacency ordering for `pathFourPairWeight`. -/
theorem isMaxAdjacencyOrdering_refl_pathFourPairWeight :
    IsMaxAdjacencyOrdering pathFourPairWeight (Equiv.refl (Fin 4)) := by
  rw [isMaxAdjacencyOrdering_iff]
  decide

/-- The identity ordering `0, 1, 2, 3` is a Queyranne ordering for
`pairCutCapacity pathFourPairWeight`. -/
theorem isQueyranneOrdering_refl_pathFourPairWeight :
    IsQueyranneOrdering (pairCutCapacity pathFourPairWeight) (Equiv.refl (Fin 4)) :=
  (isQueyranneOrdering_pairCutCapacity_iff_isMaxAdjacencyOrdering _ _).mpr
    isMaxAdjacencyOrdering_refl_pathFourPairWeight

/-- Under `Equiv.refl (Fin 4)`, `{3}` is a minimum `{3}`--`{2}` terminal cut. -/
theorem isMinimum_singleton_three_pathFourPairWeight :
    TerminalCut.IsMinimum (pairCutCapacity pathFourPairWeight) {(3 : Fin 4)} {(2 : Fin 4)}
      {(3 : Fin 4)} :=
  isMaxAdjacencyOrdering_refl_pathFourPairWeight.isMinimum_pairCutCapacity_singleton_last
    (fun x y _ ↦ pathFourPairWeight_nonneg x y) (by decide)

/-- `{3}` is a global minimum cut of `pairCutCapacity pathFourPairWeight` with capacity `1`. -/
theorem isGlobalMinimum_singleton_three_pathFourPairWeight :
    IsGlobalMinimum (pairCutCapacity pathFourPairWeight) {(3 : Fin 4)} := by
  refine ⟨isGlobalCut_singleton (3 : Fin 4), fun T ⟨⟨u, hu⟩, v, hv⟩ ↦ ?_⟩
  rw [eval_pairCutCapacity_pathFour {(3 : Fin 4)}, eval_pairCutCapacity_pathFour T]
  fin_cases u <;> fin_cases v <;>
    by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;> simp_all

/-- `{0}` is a global cut of `Fin 4` that is not a global minimum cut (`3 > 1`). -/
theorem not_isGlobalMinimum_singleton_zero_pathFourPairWeight :
    ¬ IsGlobalMinimum (pairCutCapacity pathFourPairWeight) {(0 : Fin 4)} := by
  intro hmin; have hle := hmin.2 _ (isGlobalCut_singleton (3 : Fin 4))
  rw [eval_pairCutCapacity_pathFour, eval_pairCutCapacity_pathFour] at hle; revert hle; decide

/-- Non-Queyranne enumeration `0, 3, 2, 1` (`Equiv.swap 1 3`) on `Fin 4`. -/
def badOrderingFinFour : Fin 4 ≃ Fin 4 := Equiv.swap (1 : Fin 4) (3 : Fin 4)

/-- `badOrderingFinFour` is not a maximum-adjacency ordering for `pathFourPairWeight`. -/
theorem not_isMaxAdjacencyOrdering_badOrderingFinFour :
    ¬ IsMaxAdjacencyOrdering pathFourPairWeight badOrderingFinFour := by
  intro hma; have h := hma 1 3 (by decide) (by decide)
  have hW1 : orderingPrefix badOrderingFinFour 1 = {0} := by
    rw [orderingPrefix_one badOrderingFinFour (by decide)]; decide
  change _ ≤ ∑ u ∈ orderingPrefix badOrderingFinFour 1, _ at h; rw [hW1] at h; revert h; decide

/-- `badOrderingFinFour` is not a Queyranne ordering for `pairCutCapacity pathFourPairWeight`. -/
theorem not_isQueyranneOrdering_badOrderingFinFour :
    ¬ IsQueyranneOrdering (pairCutCapacity pathFourPairWeight) badOrderingFinFour :=
  (isQueyranneOrdering_pairCutCapacity_iff_isMaxAdjacencyOrdering _ _).not.mpr
    not_isMaxAdjacencyOrdering_badOrderingFinFour

/-- Under `badOrderingFinFour`, `{v 3} = {1}` fails to be a minimum `{v 3}`--`{v 2}` cut. -/
theorem not_isMinimum_singleton_last_badOrderingFinFour :
    ¬ TerminalCut.IsMinimum (pairCutCapacity pathFourPairWeight)
      {badOrderingFinFour 3} {badOrderingFinFour 2} {badOrderingFinFour 3} := by
  intro hmin; have hle := hmin.le (by rw [TerminalCut.isAdmissible_singleton]; decide :
    TerminalCut.IsAdmissible {badOrderingFinFour 3} {badOrderingFinFour 2} {(0 : Fin 4), 1})
  rw [eval_pairCutCapacity_pathFour, eval_pairCutCapacity_pathFour] at hle; revert hle; decide

/-- Combined witness on `Fin 4` separating maximum-adjacency and non-Queyranne orderings. -/
theorem exists_isMaxAdjacencyOrdering_and_not_fin_four :
    ∃ (c : Sym2 (Fin 4) → ℤ) (v₁ v₂ : Fin 4 ≃ Fin 4),
      (∀ x y : Fin 4, x ≠ y → 0 ≤ c s(x, y)) ∧ IsMaxAdjacencyOrdering c v₁ ∧
      TerminalCut.IsMinimum (pairCutCapacity c) {v₁ 3} {v₁ 2} {v₁ 3} ∧
      ¬ IsQueyranneOrdering (pairCutCapacity c) v₂ ∧
      ¬ TerminalCut.IsMinimum (pairCutCapacity c) {v₂ 3} {v₂ 2} {v₂ 3} :=
  ⟨pathFourPairWeight, Equiv.refl (Fin 4), badOrderingFinFour,
    fun x y _ ↦ pathFourPairWeight_nonneg x y, isMaxAdjacencyOrdering_refl_pathFourPairWeight,
    isMinimum_singleton_three_pathFourPairWeight, not_isQueyranneOrdering_badOrderingFinFour,
    not_isMinimum_singleton_last_badOrderingFinFour⟩
end Witnesses

end TauCeti
