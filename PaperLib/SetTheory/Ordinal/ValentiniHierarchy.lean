/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.SetTheory.Ordinal.Family

/-!
# Valentini's Cumulative Ordinal Powerset Hierarchy and Raja's Chain-Free Set

For an arbitrary type `A : Type u` and map `F : A → Set A`, this module formalizes Valentini's
cumulative ordinal-indexed powerset hierarchy `Set.valentiniStage F : Ordinal.{u} → Set A`,
defined by transfinite recursion via `B_γ = {x : A | F x ⊆ ⋃ i < γ, B_i}`, its transfinite union
`Set.valentiniSet F = ⋃ γ, B_γ`, its least closure ordinal
`Set.valentiniClosureOrdinal F`, and Raja's chain-free set `Set.rajaSet F`,
proving under standard Lean axioms that `Set.valentiniSet F = Set.rajaSet F` and
neither set lies in `Set.range F`.

## Main definitions

* `Set.valentiniStage`: cumulative transfinite stages
  `B_γ = {x : A | F x ⊆ ⋃ i < γ, B_i}`.
* `Set.valentiniSet`: the transfinite union `⋃ γ : Ordinal.{u}, B_γ`.
* `Set.valentiniClosureOrdinal`: the least closure ordinal `γ₀ : Ordinal.{u}` at which
  `B_{γ₀} ⊆ ⋃ i < γ₀, B_i`.
* `Set.rajaSet`: Raja's chain-free set consisting of elements from which no infinite
  `F`-membership sequence starts.

## Main results

* `Set.valentiniStage_apply`, `Set.mem_valentiniStage_iff`,
  `Set.valentiniStage_zero`, `Set.valentiniStage_mono`,
  `Set.valentiniStage_add_one`: unfolding, zero-stage, monotonicity, and successor-stage
  characterizations of `Set.valentiniStage`.
* `Set.mem_valentiniSet_iff`, `Set.subset_valentiniSet_valentiniStage`:
  membership and stage-inclusion lemmas for `Set.valentiniSet`.
* `Set.valentiniSet_notMem_range`, `Set.not_surjective_powerset_valentini`:
  Cantor's powerset theorem via `Set.valentiniSet F ∉ Set.range F`.
* `Set.valentiniClosureOrdinal_spec`,
  `Set.not_valentiniStage_subset_of_lt_valentiniClosureOrdinal`,
  `Set.valentiniClosureOrdinal_le`,
  `Set.valentiniSet_eq_biUnion_valentiniClosureOrdinal`,
  `Set.valentiniStage_valentiniClosureOrdinal`,
  `Set.valentiniStage_nat_Iio`, `Set.valentiniClosureOrdinal_nat_Iio`:
  minimality and stabilization at the closure ordinal, together with `ω`-closure evaluation on `ℕ`.
* `Set.mem_rajaSet_iff`, `Set.mem_rajaSet_iff_pnat`,
  `Set.rajaSet_notMem_range`, `Set.not_surjective_powerset_raja`,
  `Set.valentiniSet_eq_rajaSet`: direct sequence-shift range avoidance for
  `Set.rajaSet` and the identity `Set.valentiniSet F = Set.rajaSet F`.

## References

* D. Maguolo and S. Valentini, *An Intuitionistic Version of Cantor's Theorem*,
  Mathematical Logic Quarterly **42** (1996), doi:10.1002/malq.19960420136.
* N. Raja, *A Negation-free Proof of Cantor's Theorem*,
  Notre Dame Journal of Formal Logic **46** (2005), doi:10.1305/ndjfl/1117755152.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin (2003),
  doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
* Saeed Salehi, *Cantor's Non-Equinumerosity Theorems, Inductively*, arXiv:2510.15321 (2025)
  (source licensed under CC BY 4.0).

## Tags

set theory, ordinals, Cantor's theorem, Valentini hierarchy, Raja set
-/

public section

universe u

namespace Set

/-! ### Valentini's transfinite hierarchy and Cantor's powerset theorem -/

section ValentiniHierarchy

variable {A : Type u}

/-- Cumulative transfinite stage `B_γ` associated with `F : A → Set A`, defined by well-founded
recursion on `Ordinal.{u}` via `B_γ = {x : A | F x ⊆ ⋃ i < γ, B_i}`. -/
@[expose] def valentiniStage (F : A → Set A) : Ordinal.{u} → Set A :=
  WellFoundedLT.fix fun γ rec ↦ {x : A | F x ⊆ ⋃ (i : Ordinal.{u}) (hi : i < γ), rec i hi}

/-- Definitional unfolding equation for `Set.valentiniStage`. -/
theorem valentiniStage_def (F : A → Set A) :
    valentiniStage F =
      WellFoundedLT.fix fun γ rec ↦
        {x : A | F x ⊆ ⋃ (i : Ordinal.{u}) (hi : i < γ), rec i hi} :=
  rfl

/-- Unfolding equation `B_γ = {x : A | F x ⊆ ⋃ i < γ, B_i}` for `Set.valentiniStage`. -/
theorem valentiniStage_apply (F : A → Set A) (γ : Ordinal.{u}) :
    valentiniStage F γ = {x : A | F x ⊆ ⋃ i < γ, valentiniStage F i} :=
  WellFoundedLT.fix_eq _ γ

/-- Membership in `Set.valentiniStage F γ` holds iff `F x` is contained in the union of
strictly earlier stages. -/
theorem mem_valentiniStage_iff {F : A → Set A} {γ : Ordinal.{u}} {x : A} :
    x ∈ valentiniStage F γ ↔ F x ⊆ ⋃ i < γ, valentiniStage F i := by
  rw [valentiniStage_apply]
  rfl

/-- At stage `0`, `Set.valentiniStage F 0` consists of all `x : A` with `F x = ∅`. -/
@[simp, grind =]
theorem valentiniStage_zero (F : A → Set A) :
    valentiniStage F 0 = {x : A | F x = ∅} := by
  ext x
  simp [mem_valentiniStage_iff]

/-- The stages `Set.valentiniStage F` form a monotone family with respect to ordinal order. -/
@[gcongr]
theorem valentiniStage_mono (F : A → Set A) {α β : Ordinal.{u}} (h : α ≤ β) :
    valentiniStage F α ⊆ valentiniStage F β := by
  intro x hx
  rw [mem_valentiniStage_iff] at hx ⊢
  exact hx.trans <| iUnion₂_mono' fun i hi ↦ ⟨i, hi.trans_le h, Subset.rfl⟩

/-- At a successor ordinal `γ + 1`, `Set.valentiniStage F (γ + 1)` consists of those
`x : A` with `F x ⊆ valentiniStage F γ`. -/
theorem valentiniStage_add_one (F : A → Set A) (γ : Ordinal.{u}) :
    valentiniStage F (γ + 1) = {x : A | F x ⊆ valentiniStage F γ} := by
  have hUnion : (⋃ i < γ + 1, valentiniStage F i) = valentiniStage F γ := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun i hi ↦
        valentiniStage_mono F (Order.lt_add_one_iff.mp hi)
    · exact fun x hx ↦ mem_iUnion₂.mpr ⟨γ, Order.lt_add_one_iff.mpr le_rfl, hx⟩
  rw [valentiniStage_apply, hUnion]

/-- Union `⋃ γ : Ordinal.{u}, valentiniStage F γ` of all transfinite stages for
`F : A → Set A`. -/
@[expose] def valentiniSet (F : A → Set A) : Set A :=
  ⋃ γ : Ordinal.{u}, valentiniStage F γ

/-- Definitional unfolding equation for `Set.valentiniSet`. -/
theorem valentiniSet_def (F : A → Set A) :
    valentiniSet F = ⋃ γ : Ordinal.{u}, valentiniStage F γ :=
  rfl

/-- Membership in `Set.valentiniSet F` holds iff `x` belongs to some ordinal stage
`Set.valentiniStage F γ`. -/
theorem mem_valentiniSet_iff {F : A → Set A} {x : A} :
    x ∈ valentiniSet F ↔ ∃ γ : Ordinal.{u}, x ∈ valentiniStage F γ :=
  mem_iUnion

/-- Every ordinal stage `Set.valentiniStage F γ` is contained in `Set.valentiniSet F`. -/
theorem subset_valentiniSet_valentiniStage (F : A → Set A) (γ : Ordinal.{u}) :
    valentiniStage F γ ⊆ valentiniSet F :=
  subset_iUnion (valentiniStage F) γ

private lemma mem_valentiniStage_sInf {F : A → Set A} {y : A} (hy : y ∈ valentiniSet F) :
    y ∈ valentiniStage F (sInf {δ : Ordinal.{u} | y ∈ valentiniStage F δ}) := by
  obtain ⟨δ₀, hδ₀⟩ := mem_valentiniSet_iff.mp hy
  exact csInf_mem (s := {δ : Ordinal.{u} | y ∈ valentiniStage F δ}) ⟨δ₀, hδ₀⟩

/-- For any `F : A → Set A`, the transfinite union `Set.valentiniSet F` does not belong
to `Set.range F`. -/
theorem valentiniSet_notMem_range (F : A → Set A) :
    valentiniSet F ∉ Set.range F := by
  rintro ⟨a, ha⟩
  have ha_notMem : a ∉ valentiniSet F := by
    intro haB
    have hμ : a ∈ valentiniStage F (sInf {γ : Ordinal.{u} | a ∈ valentiniStage F γ}) :=
      mem_valentiniStage_sInf haB
    have ha_in_Fa : a ∈ F a := ha.symm ▸ haB
    have hsub : a ∈ ⋃ i < sInf {γ : Ordinal.{u} | a ∈ valentiniStage F γ}, valentiniStage F i :=
      (mem_valentiniStage_iff.mp hμ) ha_in_Fa
    rcases mem_iUnion₂.mp hsub with ⟨i, hi_lt, hi_mem⟩
    exact notMem_of_lt_csInf' hi_lt hi_mem
  let μ : ↥(F a) → Ordinal.{u} := fun c ↦ sInf {δ : Ordinal.{u} | c.val ∈ valentiniStage F δ}
  let γ : Ordinal.{u} := ⨆ c : ↥(F a), μ c
  have ha_succ : a ∉ valentiniStage F (γ + 1) := fun h ↦
    ha_notMem (subset_valentiniSet_valentiniStage F (γ + 1) h)
  rw [mem_valentiniStage_iff] at ha_succ
  obtain ⟨c, hc_Fa, hc_not⟩ := not_subset.mp ha_succ
  have hδ_mem : c ∈ valentiniStage F (μ ⟨c, hc_Fa⟩) :=
    mem_valentiniStage_sInf (ha ▸ hc_Fa)
  have h_not_lt : ¬ μ ⟨c, hc_Fa⟩ < γ + 1 := fun hlt ↦
    hc_not (mem_iUnion₂.mpr ⟨μ ⟨c, hc_Fa⟩, hlt, hδ_mem⟩)
  have h_gt : γ < μ ⟨c, hc_Fa⟩ := by
    rw [Order.lt_add_one_iff, not_le] at h_not_lt
    exact h_not_lt
  exact h_gt.not_ge (Ordinal.le_iSup μ ⟨c, hc_Fa⟩)

/-- Cantor's powerset theorem proved via `Set.valentiniSet`: no map `F : A → Set A` is
surjective. -/
theorem not_surjective_powerset_valentini (F : A → Set A) : ¬ Function.Surjective F :=
  fun hF ↦ valentiniSet_notMem_range F (hF (valentiniSet F))

/-! ### Least closure ordinal of `valentiniStage` -/

private lemma exists_valentiniStage_closure (F : A → Set A) :
    ∃ γ : Ordinal.{u}, valentiniStage F γ ⊆ ⋃ i < γ, valentiniStage F i := by
  by_contra! h
  have hne : ∀ β : Ordinal.{u},
      (valentiniStage F β \ ⋃ i < β, valentiniStage F i).Nonempty :=
    fun β ↦ sdiff_nonempty.mpr (h β)
  let g : Ordinal.{u} → A := fun β ↦ (hne β).some
  have hg_inj : Function.Injective g := by
    intro β₁ β₂ hEq
    rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
    · have h₁ : g β₁ ∈ valentiniStage F β₁ := ((hne β₁).some_mem).1
      have h₂ : g β₂ ∉ ⋃ i < β₂, valentiniStage F i := ((hne β₂).some_mem).2
      exact False.elim <| h₂ <| hEq ▸ mem_iUnion₂.mpr ⟨β₁, hlt, h₁⟩
    · rfl
    · have h₂ : g β₂ ∈ valentiniStage F β₂ := ((hne β₂).some_mem).1
      have h₁ : g β₁ ∉ ⋃ i < β₁, valentiniStage F i := ((hne β₁).some_mem).2
      exact False.elim <| h₁ <| hEq.symm ▸ mem_iUnion₂.mpr ⟨β₂, hgt, h₂⟩
  exact not_injective_of_ordinal g hg_inj

/-- The least ordinal `γ₀ : Ordinal.{u}` at which `valentiniStage F γ₀` is already contained in
`⋃ i < γ₀, valentiniStage F i`. -/
@[expose] noncomputable def valentiniClosureOrdinal (F : A → Set A) : Ordinal.{u} :=
  sInf {γ : Ordinal.{u} | valentiniStage F γ ⊆ ⋃ i < γ, valentiniStage F i}

/-- Definitional unfolding equation for `Set.valentiniClosureOrdinal`. -/
theorem valentiniClosureOrdinal_def (F : A → Set A) :
    valentiniClosureOrdinal F =
      sInf {γ : Ordinal.{u} | valentiniStage F γ ⊆ ⋃ i < γ, valentiniStage F i} :=
  rfl

/-- At `Set.valentiniClosureOrdinal F`, `valentiniStage F` adds no new elements beyond
strictly earlier stages. -/
theorem valentiniClosureOrdinal_spec (F : A → Set A) :
    valentiniStage F (valentiniClosureOrdinal F) ⊆
      ⋃ i < valentiniClosureOrdinal F, valentiniStage F i := by
  obtain ⟨γ, hγ⟩ := exists_valentiniStage_closure F
  exact csInf_mem
    (s := {δ : Ordinal.{u} | valentiniStage F δ ⊆ ⋃ i < δ, valentiniStage F i}) ⟨γ, hγ⟩

/-- Every ordinal strictly below `Set.valentiniClosureOrdinal F` contributes at least one
new element to `Set.valentiniStage F`. -/
theorem not_valentiniStage_subset_of_lt_valentiniClosureOrdinal (F : A → Set A)
    {β : Ordinal.{u}} (hβ : β < valentiniClosureOrdinal F) :
    ¬ valentiniStage F β ⊆ ⋃ i < β, valentiniStage F i :=
  notMem_of_lt_csInf' hβ

/-- `Set.valentiniClosureOrdinal F` is the least ordinal `γ` satisfying
`valentiniStage F γ ⊆ ⋃ i < γ, valentiniStage F i`. -/
theorem valentiniClosureOrdinal_le (F : A → Set A) {γ : Ordinal.{u}}
    (hγ : valentiniStage F γ ⊆ ⋃ i < γ, valentiniStage F i) :
    valentiniClosureOrdinal F ≤ γ :=
  csInf_le' hγ

private lemma valentiniStage_subset_of_closure (F : A → Set A) {γ : Ordinal.{u}}
    (hγ : valentiniStage F γ ⊆ ⋃ i < γ, valentiniStage F i) (α : Ordinal.{u}) :
    valentiniStage F α ⊆ ⋃ i < γ, valentiniStage F i := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro x hx
    rw [mem_valentiniStage_iff] at hx
    have hFx : F x ⊆ ⋃ i < γ, valentiniStage F i :=
      hx.trans <| iUnion₂_subset fun δ hδ ↦ ih δ hδ
    exact hγ (mem_valentiniStage_iff.mpr hFx)

/-- The full ordinal union `Set.valentiniSet F` already stabilizes as the bounded union
below `Set.valentiniClosureOrdinal F`. -/
theorem valentiniSet_eq_biUnion_valentiniClosureOrdinal (F : A → Set A) :
    valentiniSet F = ⋃ i < valentiniClosureOrdinal F, valentiniStage F i := by
  apply Subset.antisymm
  · exact iUnion_subset <|
      valentiniStage_subset_of_closure F (valentiniClosureOrdinal_spec F)
  · exact iUnion₂_subset fun i _ ↦ subset_valentiniSet_valentiniStage F i

/-- At `Set.valentiniClosureOrdinal F`, `Set.valentiniStage F` equals
`Set.valentiniSet F`. -/
theorem valentiniStage_valentiniClosureOrdinal (F : A → Set A) :
    valentiniStage F (valentiniClosureOrdinal F) = valentiniSet F := by
  apply Subset.antisymm (subset_valentiniSet_valentiniStage F _)
  rw [valentiniSet_eq_biUnion_valentiniClosureOrdinal F]
  exact iUnion₂_subset fun i hi ↦ valentiniStage_mono F hi.le

end ValentiniHierarchy

section NatClosureBenchmark

/-- On `ℕ` with `F n = {k : ℕ | k < n}`, finite ordinal stage `m` of
`Set.valentiniStage` equals `{k : ℕ | k ≤ m}`. -/
theorem valentiniStage_nat_Iio (m : ℕ) :
    valentiniStage (fun n : ℕ ↦ {k : ℕ | k < n}) (m : Ordinal.{0}) = {k : ℕ | k ≤ m} := by
  induction m with
  | zero =>
    ext k
    simp only [Nat.cast_zero, valentiniStage_zero, mem_ofPred_eq,
      eq_empty_iff_forall_notMem, Nat.le_zero]
    exact ⟨fun hk ↦ by_contra fun hne ↦ hk 0 (Nat.pos_of_ne_zero hne), fun hk j hj ↦ by omega⟩
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, valentiniStage_add_one, ih]
    ext k
    simp only [mem_ofPred_eq]
    constructor
    · intro hk
      by_contra! hgt
      exact Nat.lt_irrefl (m + 1) <| Nat.lt_of_le_of_lt (hk hgt) (Nat.lt_succ_self m)
    · intro hk j hj
      exact Nat.le_of_lt_succ (lt_of_lt_of_le hj hk)

/-- On `ℕ` with `F n = {k : ℕ | k < n}`, the closure ordinal
`Set.valentiniClosureOrdinal` is `Ordinal.omega0` (`ω`). -/
theorem valentiniClosureOrdinal_nat_Iio :
    valentiniClosureOrdinal (fun n : ℕ ↦ {k : ℕ | k < n}) = Ordinal.omega0 := by
  let F : ℕ → Set ℕ := fun n ↦ {k : ℕ | k < n}
  apply le_antisymm
  · apply valentiniClosureOrdinal_le F
    intro k _
    refine mem_iUnion₂.mpr ⟨(k : Ordinal.{0}), Ordinal.natCast_lt_omega0 k, ?_⟩
    rw [valentiniStage_nat_Iio k, mem_ofPred_eq]
  · by_contra! hlt
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hlt
    have hspec := valentiniClosureOrdinal_spec F
    rw [hm, valentiniStage_nat_Iio m] at hspec
    have hm_in : m ∈ ⋃ i < (m : Ordinal.{0}), valentiniStage F i :=
      hspec (mem_ofPred_eq.mpr le_rfl)
    rcases mem_iUnion₂.mp hm_in with ⟨i, hi_lt, hi_mem⟩
    obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hi_lt.trans (Ordinal.natCast_lt_omega0 m))
    have hjm : j < m := Nat.cast_lt.mp hi_lt
    rw [valentiniStage_nat_Iio j, mem_ofPred_eq] at hi_mem
    exact (not_le_of_gt hjm) hi_mem

end NatClosureBenchmark

/-! ### Raja's chain-free set and equality with the Valentini union -/

section RajaSet

variable {A : Type u}

/-- Raja's chain-free set associated with `F : A → Set A`, consisting of those `a : A` from which
no infinite `F`-membership sequence `x 0 ∈ F a`, `∀ n : ℕ, x (n + 1) ∈ F (x n)` starts. -/
@[expose] def rajaSet (F : A → Set A) : Set A :=
  {a : A | ¬ ∃ x : ℕ → A, x 0 ∈ F a ∧ ∀ n : ℕ, x (n + 1) ∈ F (x n)}

/-- Definitional unfolding equation for `Set.rajaSet`. -/
theorem rajaSet_def (F : A → Set A) :
    rajaSet F = {a : A | ¬ ∃ x : ℕ → A, x 0 ∈ F a ∧ ∀ n : ℕ, x (n + 1) ∈ F (x n)} :=
  rfl

/-- Membership in `Set.rajaSet F` holds iff no infinite `F`-membership sequence starts at
`a`. -/
theorem mem_rajaSet_iff {F : A → Set A} {a : A} :
    a ∈ rajaSet F ↔ ¬ ∃ x : ℕ → A, x 0 ∈ F a ∧ ∀ n : ℕ, x (n + 1) ∈ F (x n) :=
  Iff.rfl

/-- Equivalence between the `0`-indexed `ℕ` definition of `Set.rajaSet F` and the
`1`-indexed `ℕ+` formulation `¬ ∃ x : ℕ+ → A, x 1 ∈ F a ∧ ∀ n : ℕ+, x (n + 1) ∈ F (x n)`. -/
theorem mem_rajaSet_iff_pnat {F : A → Set A} {a : A} :
    a ∈ rajaSet F ↔ ¬ ∃ x : ℕ+ → A, x 1 ∈ F a ∧ ∀ n : ℕ+, x (n + 1) ∈ F (x n) := by
  rw [mem_rajaSet_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨x, hx0, hstep⟩
    refine ⟨fun n ↦ x ((n : ℕ) - 1), hx0, fun n ↦ ?_⟩
    dsimp only
    have hn : ((n + 1 : ℕ+) : ℕ) - 1 = (n : ℕ) - 1 + 1 := by
      have hpos : 1 ≤ (n : ℕ) := n.property
      rw [PNat.add_coe, PNat.val_ofNat]
      omega
    rw [hn]
    exact hstep ((n : ℕ) - 1)
  · rintro ⟨y, hy1, hstep⟩
    refine ⟨fun n ↦ y ⟨n + 1, Nat.succ_pos n⟩, ?_, fun n ↦ ?_⟩
    · exact hy1
    · exact hstep ⟨n + 1, Nat.succ_pos n⟩

/-- Direct sequence-shift proof that `Set.rajaSet F` does not belong to `Set.range F`. -/
theorem rajaSet_notMem_range (F : A → Set A) : rajaSet F ∉ Set.range F := by
  rintro ⟨a, ha⟩
  have ha_notMem : a ∉ rajaSet F := by
    intro haR
    have ha_Fa : a ∈ F a := ha.symm ▸ haR
    exact (mem_rajaSet_iff.mp haR) ⟨fun _ ↦ a, ha_Fa, fun _ ↦ ha_Fa⟩
  rw [mem_rajaSet_iff, not_not] at ha_notMem
  obtain ⟨x, hx0, hstep⟩ := ha_notMem
  have hx0_R : x 0 ∈ rajaSet F := ha ▸ hx0
  exact (mem_rajaSet_iff.mp hx0_R) ⟨fun n ↦ x (n + 1), hstep 0, fun n ↦ hstep (n + 1)⟩

/-- Cantor's powerset theorem proved directly from `Set.rajaSet_notMem_range`. -/
theorem not_surjective_powerset_raja (F : A → Set A) : ¬ Function.Surjective F :=
  fun hF ↦ rajaSet_notMem_range F (hF (rajaSet F))

/-- The transfinite union `Set.valentiniSet F` equals Raja's chain-free set
`Set.rajaSet F`. -/
theorem valentiniSet_eq_rajaSet (F : A → Set A) : valentiniSet F = rajaSet F := by
  apply Subset.antisymm
  · refine iUnion_subset fun α ↦ ?_
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro z hz
      rw [mem_rajaSet_iff]
      rintro ⟨x, hx0, hstep⟩
      have hx0_stage : x 0 ∈ ⋃ β < α, valentiniStage F β :=
        (mem_valentiniStage_iff.mp hz) hx0
      rcases mem_iUnion₂.mp hx0_stage with ⟨β, hβα, hβ_mem⟩
      have hx0_raja : x 0 ∈ rajaSet F := ih β hβα hβ_mem
      exact (mem_rajaSet_iff.mp hx0_raja) ⟨fun n ↦ x (n + 1), hstep 0, fun n ↦ hstep (n + 1)⟩
  · intro x₀ hx₀
    by_contra hx₀_notB
    have hstep_compl : ∀ z : A, z ∉ valentiniSet F → ∃ w ∈ F z, w ∉ valentiniSet F := by
      intro z hz
      by_contra! hsub
      let α : ↥(F z) → Ordinal.{u} := fun y ↦
        sInf {δ : Ordinal.{u} | y.val ∈ valentiniStage F δ}
      let γ : Ordinal.{u} := ⨆ y : ↥(F z), (α y + 1)
      have hz_stage : z ∈ valentiniStage F γ := by
        rw [mem_valentiniStage_iff]
        intro y hy
        have hy_mem : y ∈ valentiniStage F (α ⟨y, hy⟩) :=
          mem_valentiniStage_sInf (hsub y hy)
        exact mem_iUnion₂.mpr ⟨α ⟨y, hy⟩, Ordinal.lt_iSup_add_one α ⟨y, hy⟩, hy_mem⟩
      exact hz (subset_valentiniSet_valentiniStage F γ hz_stage)
    let next : {z : A // z ∉ valentiniSet F} → {z : A // z ∉ valentiniSet F} := fun z ↦
      ⟨(hstep_compl z.val z.property).choose, (hstep_compl z.val z.property).choose_spec.2⟩
    have hnext_mem : ∀ z : {z : A // z ∉ valentiniSet F}, (next z).val ∈ F z.val :=
      fun z ↦ (hstep_compl z.val z.property).choose_spec.1
    let seq : ℕ → {z : A // z ∉ valentiniSet F} := fun n ↦
      Nat.rec (next ⟨x₀, hx₀_notB⟩) (fun _ s ↦ next s) n
    exact (mem_rajaSet_iff.mp hx₀)
      ⟨fun n ↦ (seq n).val, hnext_mem ⟨x₀, hx₀_notB⟩, fun n ↦ hnext_mem (seq n)⟩

end RajaSet

end Set
