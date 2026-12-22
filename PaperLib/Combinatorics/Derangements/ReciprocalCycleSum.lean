/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CyclicPermanent
public import Mathlib.GroupTheory.Perm.Cycle.Factors

import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Full-Cycle Reciprocal Sums and Cycle-Cover Partitions of Derangements

Combinatorics of full cycles (`Equiv.Perm.fullCyclesFinset`) and cycle-cover partitions
(`Equiv.Perm.IsCycleCoverPartition`) of derangements on finite types, and vanishing of
reciprocal-difference cycle sums over fields.

## Main declarations

- `Equiv.Perm.fullCyclesFinset`, `Equiv.Perm.fullCyclesFinset_def`,
  `Equiv.Perm.mem_fullCyclesFinset_iff`, `Equiv.Perm.mem_fullCyclesFinset_iff_isSpanningCycle`,
  `Equiv.Perm.fullCyclesFinset_eq_filter_isSpanningCycle`
- `Equiv.Perm.cycle_inv_diff_sum_eq_zero`, `Equiv.Perm.spanningCycle_inv_diff_sum_eq_zero`,
  `Matrix.cyclicSum_inv_diff_eq_zero`
- `Equiv.Perm.IsCycleCoverPartition`, `Equiv.Perm.isCycleCoverPartition_def`,
  `Equiv.Perm.isCycleCoverPartition_iff`, `Equiv.Perm.instDecidablePredIsCycleCoverPartition`,
  `Equiv.Perm.cycleSumOnFinset`, `Equiv.Perm.cycleSumOnFinset_def`,
  `Equiv.Perm.cycleSumOnFinset_apply`
- `Equiv.Perm.derangements_sign_inv_diff_sum_eq_sum_cycleCoverPartitions`,
  `Equiv.Perm.prod_sign_cycleCoverPartition_eq_one_iff_odd_card`,
  `Equiv.Perm.derangements_sign_one_inv_diff_sum_eq_sum_odd_cycleCoverPartitions`,
  `Equiv.Perm.derangements_sign_inv_diff_sum_eq_zero`

## References

* Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei, *The eigenvectors-eigenvalues identity and Sun's
  conjectures on determinants and permanents*, arXiv:2206.02592 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators

namespace Equiv.Perm

/-- The `Finset` of full cycles on `α`, i.e., cyclic permutations with no fixed points. -/
@[expose]
noncomputable def fullCyclesFinset (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Perm α) :=
  @Finset.filter (Perm α) (fun τ ↦ τ.IsCycle ∧ ∀ j : α, τ j ≠ j)
    (Classical.decPred _) Finset.univ

/-- Definitional equality for `fullCyclesFinset`. -/
theorem fullCyclesFinset_def (α : Type*) [Fintype α] [DecidableEq α] :
    fullCyclesFinset α = @Finset.filter (Perm α) (fun τ ↦ τ.IsCycle ∧ ∀ j : α, τ j ≠ j)
      (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `fullCyclesFinset`. -/
@[simp]
theorem mem_fullCyclesFinset_iff {α : Type*} [Fintype α] [DecidableEq α] {τ : Perm α} :
    τ ∈ fullCyclesFinset α ↔ τ.IsCycle ∧ ∀ j : α, τ j ≠ j := by
  classical
  simp [fullCyclesFinset_def]

/-- On a finite type of cardinality at least `2`, membership in `fullCyclesFinset α` is equivalent
to `Equiv.Perm.IsSpanningCycle`. -/
theorem mem_fullCyclesFinset_iff_isSpanningCycle {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {τ : Perm α} :
    τ ∈ fullCyclesFinset α ↔ τ.IsSpanningCycle := by
  rw [mem_fullCyclesFinset_iff, isSpanningCycle_iff_isCycle_and_support_eq_univ hcard,
    Finset.ext_iff]
  simp

/-- On a finite type of cardinality at least `2`, `fullCyclesFinset α` equals the filter of
`Finset.univ` by `Equiv.Perm.IsSpanningCycle`. -/
theorem fullCyclesFinset_eq_filter_isSpanningCycle {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    fullCyclesFinset α = Finset.univ.filter IsSpanningCycle := by
  ext τ
  simp [mem_fullCyclesFinset_iff_isSpanningCycle hcard]

private lemma insertCycle_apply_left {α : Type*} [DecidableEq α] (u₀ : α)
    (c : Perm {u : α // u ≠ u₀}) (y : {u : α // u ≠ u₀}) :
    (ofSubtype c * Equiv.swap u₀ y.val) u₀ = (c y).val := by
  rw [mul_apply, Equiv.swap_apply_left, ofSubtype_apply_coe]

private lemma insertCycle_apply_right {α : Type*} [DecidableEq α] (u₀ : α)
    (c : Perm {u : α // u ≠ u₀}) (y : {u : α // u ≠ u₀}) :
    (ofSubtype c * Equiv.swap u₀ y.val) y.val = u₀ := by
  rw [mul_apply, Equiv.swap_apply_right, ofSubtype_apply_of_not_mem _ (by simp)]

private lemma insertCycle_apply_of_ne {α : Type*} [DecidableEq α] (u₀ : α)
    (c : Perm {u : α // u ≠ u₀}) {y w : {u : α // u ≠ u₀}} (hwy : w ≠ y) :
    (ofSubtype c * Equiv.swap u₀ y.val) w.val = (c w).val := by
  rw [mul_apply, Equiv.swap_apply_of_ne_of_ne w.property (fun h ↦ hwy (Subtype.ext h)),
    ofSubtype_apply_coe]

private lemma insertCycle_mem_fullCyclesFinset {α : Type*} [Fintype α] [DecidableEq α] (u₀ : α)
    {c : Perm {u : α // u ≠ u₀}} (hc : c ∈ fullCyclesFinset {u : α // u ≠ u₀})
    (y : {u : α // u ≠ u₀}) : ofSubtype c * Equiv.swap u₀ y.val ∈ fullCyclesFinset α := by
  set τ : Perm α := ofSubtype c * Equiv.swap u₀ y.val
  obtain ⟨hc_cycle, hc_ne⟩ := mem_fullCyclesFinset_iff.mp hc
  have hτ_ne : ∀ j : α, τ j ≠ j := fun j ↦ by
    by_cases hju : j = u₀
    · subst hju; rw [insertCycle_apply_left]; exact (c y).property
    · by_cases hwy : (⟨j, hju⟩ : {u : α // u ≠ u₀}) = y
      · rw [show j = y.val from congrArg Subtype.val hwy, insertCycle_apply_right]
        exact y.property.symm
      · change τ (⟨j, hju⟩ : {u : α // u ≠ u₀}).val ≠ (⟨j, hju⟩ : {u : α // u ≠ u₀}).val
        rw [insertCycle_apply_of_ne u₀ c hwy]; exact fun h ↦ hc_ne ⟨j, hju⟩ (Subtype.ext h)
  rw [mem_fullCyclesFinset_iff]; refine ⟨⟨u₀, hτ_ne u₀, fun a _ ↦ ?_⟩, hτ_ne⟩
  by_cases hau : a = u₀
  · rw [hau]
  · obtain ⟨k, hk_lt, hk_eq⟩ := (hc_cycle.sameCycle (hc_ne (c y))
      (hc_ne ⟨a, hau⟩)).exists_pow_eq_of_mem_supportFinset (mem_supportFinset_iff.mpr (hc_ne (c y)))
    rw [hc_cycle.cycleOf_eq (hc_ne (c y))] at hk_lt
    have hpow : ∀ i : ℕ, i ≤ k → (τ ^ (i + 1)) u₀ = ((c ^ i) (c y)).val := fun i hi ↦ by
      induction i with
      | zero => rw [Nat.zero_add, pow_one, pow_zero]; exact insertCycle_apply_left u₀ c y
      | succ i ih =>
        have hne_y : (c ^ i) (c y) ≠ y := fun heq ↦ by
          have hp1 : c ^ (i + 1) = 1 :=
            (hc_cycle.pow_eq_one_iff' (hc_ne y)).mpr (by simpa [pow_succ] using heq)
          have hle := Nat.le_of_dvd (Nat.succ_pos i) (orderOf_dvd_iff_pow_eq_one.mpr hp1)
          rw [hc_cycle.orderOf] at hle; omega
        rw [pow_succ', mul_apply, ih (Nat.le_of_lt hi),
          insertCycle_apply_of_ne u₀ c hne_y, ← mul_apply, ← pow_succ']
    exact ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, hpow k le_rfl, hk_eq]⟩

private lemma extractCycle_data {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 < Fintype.card α) (u₀ : α) {τ : Perm α} (hτ : τ ∈ fullCyclesFinset α) :
    let y : {u : α // u ≠ u₀} :=
      ⟨τ⁻¹ u₀, fun h ↦ (mem_fullCyclesFinset_iff.mp hτ).2 u₀ (inv_eq_iff_eq.mp h).symm⟩
    let σ : Perm α := τ * Equiv.swap u₀ y.val
    (∀ a : α, σ a ≠ u₀ ↔ a ≠ u₀) ∧
      subtypePerm σ (fun a ↦ σ.injective.ne_iff' (by simp [σ, y])) ∈
        fullCyclesFinset {u : α // u ≠ u₀} := by
  intro y σ; obtain ⟨hτ_cycle, hτ_ne⟩ := mem_fullCyclesFinset_iff.mp hτ
  have hσ_inv : ∀ a : α, σ a ≠ u₀ ↔ a ≠ u₀ := fun a ↦ σ.injective.ne_iff' (by simp [σ, y])
  refine ⟨hσ_inv, ?_⟩; let c : Perm {u : α // u ≠ u₀} := subtypePerm σ hσ_inv
  have hττ : τ (τ u₀) ≠ u₀ := fun h ↦ by
    have hcs : τ.supportFinset.card = 2 := by
      rw [hτ_cycle.eq_swap_of_apply_apply_eq_self (hτ_ne u₀) h,
        card_supportFinset_swap (hτ_ne u₀).symm]
    have hsupp : τ.supportFinset = Finset.univ := Finset.ext fun j ↦ by simp [hτ_ne j]
    rw [hsupp, Finset.card_univ] at hcs; omega
  have hc_ne : ∀ w : {u : α // u ≠ u₀}, c w ≠ w := fun w heq ↦ by
    have hval : σ w.val = w.val := congrArg Subtype.val heq
    by_cases hwy : w = y
    · subst hwy
      have h0 : τ u₀ = y.val := by simpa [σ, mul_apply, Equiv.swap_apply_right] using hval
      exact hττ (by simpa [y] using congrArg τ h0)
    · have hsw := Equiv.swap_apply_of_ne_of_ne w.property (fun h ↦ hwy (Subtype.ext h))
      exact hτ_ne w.val (by simpa [σ, mul_apply, hsw] using hval)
  rw [mem_fullCyclesFinset_iff]; refine ⟨⟨y, hc_ne y, fun w _ ↦ ?_⟩, hc_ne⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := (hτ_cycle.sameCycle (hτ_ne (τ u₀))
    (hτ_ne w.val)).exists_pow_eq_of_mem_supportFinset (mem_supportFinset_iff.mpr (hτ_ne (τ u₀)))
  rw [hτ_cycle.cycleOf_eq (hτ_ne (τ u₀))] at hk_lt
  have hpow : ∀ i : ℕ, i ≤ k → ((c ^ i) (c y)).val = (τ ^ i) (τ u₀) := fun i hi ↦ by
    induction i with
    | zero => simp [c, σ, mul_apply, Equiv.swap_apply_right]
    | succ i ih =>
      have hne_u₀ : (τ ^ i) (τ u₀) ≠ u₀ := fun heq ↦ by
        have hp1 : τ ^ (i + 1) = 1 :=
          (hτ_cycle.pow_eq_one_iff' (hτ_ne u₀)).mpr (by simpa [pow_succ] using heq)
        have hle := Nat.le_of_dvd (Nat.succ_pos i) (orderOf_dvd_iff_pow_eq_one.mpr hp1)
        rw [hτ_cycle.orderOf] at hle; omega
      have hne_y : (τ ^ i) (τ u₀) ≠ y.val := fun heq ↦ by
        have hap : τ ((τ ^ i) (τ u₀)) = u₀ := by simpa [y] using congrArg τ heq
        by_cases hlt : i + 1 < k
        · have hp1 : τ ^ (i + 2) = 1 := (hτ_cycle.pow_eq_one_iff' (hτ_ne u₀)).mpr (by
            rw [pow_succ', mul_apply, pow_succ, mul_apply]; exact hap)
          have hle := Nat.le_of_dvd (Nat.succ_pos (i + 1)) (orderOf_dvd_iff_pow_eq_one.mpr hp1)
          rw [hτ_cycle.orderOf] at hle; omega
        · have heqk : i + 1 = k := by omega
          exact w.property (hk_eq ▸ (by rw [← heqk, pow_succ', mul_apply]; exact hap))
      rw [pow_succ', mul_apply]; change σ ((c ^ i) (c y)).val = (τ ^ (i + 1)) (τ u₀)
      rw [ih (Nat.le_of_lt hi)]; dsimp only [σ]
      rw [mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u₀ hne_y, ← mul_apply, ← pow_succ']
  exact ⟨((k + 1 : ℕ) : ℤ), Subtype.ext (by
    rw [zpow_natCast, pow_succ, mul_apply, hpow k le_rfl, hk_eq])⟩

/-- Vanishing of the sum over all full cycles on `α` of `∏ j, (x (τ j) - x j)⁻¹` when
`2 < Fintype.card α` and `x : α → K` is injective into a field `K`. -/
theorem cycle_inv_diff_sum_eq_zero {K α : Type*} [Field K] [Fintype α] [DecidableEq α]
    (hcard : 2 < Fintype.card α) (x : α → K) (hx : Function.Injective x) :
    ∑ τ ∈ fullCyclesFinset α, ∏ j : α, (x (τ j) - x j)⁻¹ = 0 := by
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  let β := {u : α // u ≠ u₀}
  obtain ⟨y₀_val, _, hy₀_ne⟩ :=
    Finset.exists_mem_ne (show 1 < (Finset.univ : Finset α).card by simpa using by omega) u₀
  let fwd : Perm β × β → Perm α := fun p ↦ ofSubtype p.1 * Equiv.swap u₀ p.2.val
  let bwd : Perm α → Perm β × β := fun τ ↦
    if hτ : τ ∈ fullCyclesFinset α then
      let y : β := ⟨τ⁻¹ u₀, fun h ↦ (mem_fullCyclesFinset_iff.mp hτ).2 u₀
        (inv_eq_iff_eq.mp h).symm⟩
      (subtypePerm (τ * Equiv.swap u₀ y.val) (extractCycle_data hcard u₀ hτ).1, y)
    else (1, ⟨y₀_val, hy₀_ne⟩)
  have hsum_eq : ∑ τ ∈ fullCyclesFinset α, ∏ j : α, (x (τ j) - x j)⁻¹ =
      ∑ p ∈ (fullCyclesFinset β) ×ˢ (Finset.univ : Finset β), ∏ j : α, (x (fwd p j) - x j)⁻¹ := by
    refine (Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_).symm
    · rintro ⟨c, y⟩ hp; exact insertCycle_mem_fullCyclesFinset u₀ (Finset.mem_product.mp hp).1 y
    · intro τ hτ; rw [Finset.mem_product]; dsimp only [bwd]
      rw [dite_eq_left_of_eq_true (eq_true hτ)]; exact ⟨(extractCycle_data hcard u₀ hτ).2, by simp⟩
    · rintro ⟨c, y⟩ hp
      have hmem := insertCycle_mem_fullCyclesFinset u₀ (Finset.mem_product.mp hp).1 y
      have hy_eq : (fwd (c, y))⁻¹ u₀ = y.val := by
        simp only [fwd, mul_inv_rev, mul_apply, Equiv.swap_inv, ← MonoidHom.map_inv]
        rw [ofSubtype_apply_of_not_mem _ (by simp), Equiv.swap_apply_left]
      dsimp only [bwd]; rw [dite_eq_left_of_eq_true (eq_true hmem)]
      refine Prod.ext (Perm.ext fun w ↦ Subtype.ext ?_) (Subtype.ext hy_eq)
      rw [subtypePerm_apply]
      change (fwd (c, y) * Equiv.swap u₀ ((fwd (c, y))⁻¹ u₀)) w.val = (c w).val
      rw [hy_eq, mul_apply]
      by_cases hwy : w = y
      · subst hwy; rw [Equiv.swap_apply_right, insertCycle_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne w.property (fun h ↦ hwy (Subtype.ext h)),
          insertCycle_apply_of_ne u₀ c hwy]
    · intro τ hτ; dsimp only [bwd, fwd]; rw [dite_eq_left_of_eq_true (eq_true hτ)]
      let y : β := ⟨τ⁻¹ u₀, fun h ↦ (mem_fullCyclesFinset_iff.mp hτ).2 u₀
        (inv_eq_iff_eq.mp h).symm⟩
      dsimp only
      have hof : ofSubtype (p := fun u ↦ u ≠ u₀)
          (subtypePerm (τ * Equiv.swap u₀ y.val)
            (extractCycle_data hcard u₀ hτ).1) = τ * Equiv.swap u₀ y.val :=
        ofSubtype_subtypePerm _ fun a ha heq ↦ ha (by rw [heq]; simp [y])
      change ofSubtype (subtypePerm (τ * Equiv.swap u₀ y.val) _) * Equiv.swap u₀ y.val = τ
      rw [hof, mul_assoc, Equiv.swap_mul_self, mul_one]
    · intro _ _; rfl
  rw [hsum_eq, Finset.sum_product]; refine Finset.sum_eq_zero fun c hc ↦ ?_
  have hc_ne := (mem_fullCyclesFinset_iff.mp hc).2
  let P : K := ∏ w : β, (x (c w).val - x w.val)⁻¹
  have hterm : ∀ y : β, ∏ j : α, (x (fwd (c, y) j) - x j)⁻¹ =
      P * ((x u₀ - x y.val)⁻¹ - (x u₀ - x (c y).val)⁻¹) := fun y ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
      Finset.prod_subtype (p := fun u : α ↦ u ≠ u₀) (Finset.univ.erase u₀) (fun _ ↦ by simp)
        (fun j ↦ (x (fwd (c, y) j) - x j)⁻¹),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)]
    have hcongr : ∏ w ∈ Finset.univ.erase y, (x (fwd (c, y) w.val) - x w.val)⁻¹ =
        ∏ w ∈ Finset.univ.erase y, (x (c w).val - x w.val)⁻¹ :=
      Finset.prod_congr rfl fun w hw ↦ by
        simp only [fwd, insertCycle_apply_of_ne u₀ c (Finset.mem_erase.mp hw).1]
    have hP : (x (c y).val - x y.val)⁻¹ * ∏ w ∈ Finset.univ.erase y, (x (c w).val - x w.val)⁻¹ =
        P :=
      Finset.mul_prod_erase Finset.univ (fun w : β ↦ (x (c w).val - x w.val)⁻¹) (Finset.mem_univ y)
    have hcy_ne : x (c y).val - x y.val ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (fun h ↦ hc_ne y (Subtype.ext h)))
    have hQ : ∏ w ∈ Finset.univ.erase y, (x (c w).val - x w.val)⁻¹ = (x (c y).val - x y.val) * P :=
      by rw [← hP, ← mul_assoc, mul_inv_cancel₀ hcy_ne, one_mul]
    rw [hcongr, hQ]; simp only [fwd, insertCycle_apply_left, insertCycle_apply_right]
    have h1 : x u₀ - x y.val ≠ 0 := sub_ne_zero.mpr (hx.ne y.property.symm)
    have h2 : x u₀ - x (c y).val ≠ 0 := sub_ne_zero.mpr (hx.ne (c y).property.symm)
    have h3 : x (c y).val - x u₀ ≠ 0 := sub_ne_zero.mpr (hx.ne (c y).property)
    field_simp; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv c (fun y : β ↦ (x u₀ - x (c y).val)⁻¹) (fun y : β ↦ (x u₀ - x y.val)⁻¹)
    (fun _ ↦ rfl), sub_self, mul_zero]

/-- Vanishing of the reciprocal difference sum over all spanning cycles
(`Equiv.Perm.IsSpanningCycle`) on `α` when `2 < Fintype.card α` and `x : α → K` is injective. -/
theorem spanningCycle_inv_diff_sum_eq_zero {K α : Type*} [Field K] [Fintype α] [DecidableEq α]
    (hcard : 2 < Fintype.card α) (x : α → K) (hx : Function.Injective x) :
    ∑ τ ∈ Finset.univ.filter IsSpanningCycle, ∏ j : α, (x (τ j) - x j)⁻¹ = 0 := by
  rw [← fullCyclesFinset_eq_filter_isSpanningCycle (by omega)]
  exact cycle_inv_diff_sum_eq_zero hcard x hx

/-- A finset `P` of subsets of `β` is a cycle-cover partition if every block in `P` has cardinality
at least `2`, the blocks in `P` are pairwise disjoint, and their union is `Finset.univ`. -/
@[expose]
def IsCycleCoverPartition {β : Type*} [Fintype β] [DecidableEq β] (P : Finset (Finset β)) :
    Prop :=
  (∀ S ∈ P, 2 ≤ S.card) ∧ (P : Set (Finset β)).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ

/-- Definitional equality for `IsCycleCoverPartition`. -/
theorem isCycleCoverPartition_def {β : Type*} [Fintype β] [DecidableEq β]
    (P : Finset (Finset β)) :
    IsCycleCoverPartition P = ((∀ S ∈ P, 2 ≤ S.card) ∧
      (P : Set (Finset β)).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ) :=
  rfl

/-- Logical characterization of `IsCycleCoverPartition`. -/
theorem isCycleCoverPartition_iff {β : Type*} [Fintype β] [DecidableEq β]
    {P : Finset (Finset β)} :
    IsCycleCoverPartition P ↔ (∀ S ∈ P, 2 ≤ S.card) ∧
      (P : Set (Finset β)).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ :=
  Iff.rfl

/-- Computational decidability of `IsCycleCoverPartition` on finite types with decidable
equality. -/
instance instDecidablePredIsCycleCoverPartition {β : Type*} [Fintype β] [DecidableEq β] :
    DecidablePred (IsCycleCoverPartition (β := β)) := fun P ↦
  decidable_of_iff ((∀ S ∈ P, 2 ≤ S.card) ∧ (∀ S ∈ P, ∀ T ∈ P, S ≠ T → _root_.Disjoint S T) ∧
    P.biUnion id = Finset.univ) <| by
    simp [isCycleCoverPartition_iff, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]

/-- The full-cycle reciprocal difference sum restricted to a subset `S : Finset β`. -/
@[expose]
noncomputable def cycleSumOnFinset {K β : Type*} [Field K] [DecidableEq β]
    (x : β → K) (S : Finset β) : K :=
  ∑ c ∈ fullCyclesFinset S, ∏ j : S, (x (c j).val - x j.val)⁻¹

/-- Definitional equality for `cycleSumOnFinset`. -/
theorem cycleSumOnFinset_def {K β : Type*} [Field K] [DecidableEq β]
    (x : β → K) (S : Finset β) :
    cycleSumOnFinset x S = ∑ c ∈ fullCyclesFinset S, ∏ j : S, (x (c j).val - x j.val)⁻¹ :=
  rfl

/-- Applied evaluation of `cycleSumOnFinset`. -/
theorem cycleSumOnFinset_apply {K β : Type*} [Field K] [DecidableEq β]
    (x : β → K) (S : Finset β) :
    cycleSumOnFinset x S = ∑ c ∈ fullCyclesFinset S, ∏ j : S, (x (c j).val - x j.val)⁻¹ :=
  rfl

section CyclePartition

private def cyclePartition {β : Type*} [Fintype β] [DecidableEq β] (τ : Perm β) :
    Finset (Finset β) :=
  τ.cycleFactorsFinset.image Perm.supportFinset

private lemma support_injOn_cycleFactorsFinset {β : Type*} [Fintype β] [DecidableEq β]
    (τ : Perm β) : Set.InjOn Perm.supportFinset (τ.cycleFactorsFinset : Set (Perm β)) :=
  fun _ hc₁ _ hc₂ heq ↦ by
    by_contra hne
    have hdisj := (τ.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ hne).disjoint_supportFinset
    rw [heq, disjoint_self, Finset.bot_eq_empty] at hdisj
    exact (mem_cycleFactorsFinset_iff.mp hc₂).1.ne_one (supportFinset_eq_empty_iff.mp hdisj)

private lemma sign_eq_prod_cyclePartition {β : Type*} [Fintype β] [DecidableEq β]
    (τ : Perm β) : τ.sign = ∏ S ∈ cyclePartition τ, -(-1 : ℤˣ) ^ S.card := by
  rw [sign_of_cycleType', cycleType_def, Multiset.map_map]
  exact (Finset.prod_image (f := fun S : Finset β ↦ -(-1 : ℤˣ) ^ S.card)
    fun c₁ hc₁ c₂ hc₂ h ↦ support_injOn_cycleFactorsFinset τ hc₁ hc₂ h).symm

private lemma mem_support_iff_mem_biUnion_cyclePartition {β : Type*} [Fintype β]
    [DecidableEq β] (τ : Perm β) (j : β) :
    j ∈ τ.supportFinset ↔ ∃ S ∈ cyclePartition τ, j ∈ S := by
  rw [mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset]; simp [cyclePartition]

private lemma isCycleCoverPartition_cyclePartition {β : Type*} [Fintype β] [DecidableEq β]
    {τ : Perm β} (hder : ∀ j, τ j ≠ j) : IsCycleCoverPartition (cyclePartition τ) := by
  rw [isCycleCoverPartition_iff]; refine ⟨fun S hS ↦ ?_, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hS
    exact (mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_supportFinset
  · obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
    exact (τ.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂
      (fun h ↦ hne (congrArg Perm.supportFinset h))).disjoint_supportFinset
  · ext j; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    rw [← mem_support_iff_mem_biUnion_cyclePartition, mem_supportFinset_iff]; exact hder j

private lemma der_and_sign_of_cyclePartition_eq {β : Type*} [Fintype β] [DecidableEq β]
    {P : Finset (Finset β)} (hP : IsCycleCoverPartition P) {ε : ℤˣ}
    (hsign : ∏ S ∈ P, -(-1 : ℤˣ) ^ S.card = ε) {τ : Perm β} (hpart : cyclePartition τ = P) :
    (∀ j, τ j ≠ j) ∧ τ.sign = ε := by
  refine ⟨fun j ↦ ?_, by rw [sign_eq_prod_cyclePartition, hpart, hsign]⟩
  rw [← mem_supportFinset_iff, mem_support_iff_mem_biUnion_cyclePartition, hpart]
  have hj : j ∈ P.biUnion id := by rw [(isCycleCoverPartition_iff.mp hP).2.2]; apply Finset.mem_univ
  simpa using Finset.mem_biUnion.mp hj

private lemma support_ofSubtype_fullCycle {β : Type*} [Fintype β] [DecidableEq β]
    {S : Finset β} {c₀ : Perm S} (hc₀ : c₀ ∈ fullCyclesFinset S) :
    (ofSubtype c₀).supportFinset = S := by
  ext a; rw [mem_supportFinset_ofSubtype]; exact ⟨Exists.fst, fun ha ↦ ⟨ha, by
    convert mem_supportFinset_iff.mpr ((mem_fullCyclesFinset_iff.mp hc₀).2 ⟨a, ha⟩)⟩⟩

private noncomputable def sigmaBlockEquiv {β : Type*} [Fintype β] [DecidableEq β]
    {P : Finset (Finset β)} (hP : IsCycleCoverPartition P) : (Σ S : P, S.val) ≃ β :=
  Equiv.ofBijective (fun p ↦ p.snd.val) ⟨fun ⟨S₁, a₁⟩ ⟨S₂, a₂⟩ heq ↦ by
      dsimp only at heq
      have hSub : S₁ = S₂ := Subtype.ext <| by
        by_contra hne; exact Finset.disjoint_left.mp
          ((isCycleCoverPartition_iff.mp hP).2.1 S₁.property S₂.property hne)
          a₁.property (heq ▸ a₂.property)
      subst hSub; exact Sigma.ext rfl (heq_of_eq (Subtype.ext heq)),
    fun b ↦ by
      have hb : b ∈ P.biUnion id := by
        rw [(isCycleCoverPartition_iff.mp hP).2.2]; exact Finset.mem_univ b
      obtain ⟨S, hS, hbS⟩ := Finset.mem_biUnion.mp hb; exact ⟨⟨⟨S, hS⟩, ⟨b, hbS⟩⟩, rfl⟩⟩

private lemma gluePerm_apply_coe {β : Type*} [Fintype β] [DecidableEq β]
    {P : Finset (Finset β)} (hP : IsCycleCoverPartition P) (f : ∀ S : P, Perm S.val)
    (S : P) (a : S.val) :
    ((sigmaBlockEquiv hP).permCongr (Equiv.sigmaCongrRight f)) a.val = (f S a).val := by
  have hsymm : (sigmaBlockEquiv hP).symm a.val = ⟨S, a⟩ :=
    (sigmaBlockEquiv hP).symm_apply_eq.mpr rfl
  rw [Equiv.permCongr_apply, hsymm, Equiv.sigmaCongrRight_apply]; rfl

private lemma gluePerm_cyclePartition {β : Type*} [Fintype β] [DecidableEq β]
    {P : Finset (Finset β)} (hP : IsCycleCoverPartition P) {f : ∀ S : P, Perm S.val}
    (hf : ∀ S : P, f S ∈ fullCyclesFinset S.val) :
    cyclePartition ((sigmaBlockEquiv hP).permCongr (Equiv.sigmaCongrRight f)) = P := by
  let τ := (sigmaBlockEquiv hP).permCongr (Equiv.sigmaCongrRight f)
  have hcf_mem : ∀ S : P, ofSubtype (f S) ∈ τ.cycleFactorsFinset := fun S ↦ by
    obtain ⟨⟨x₀, hx₀_ne, hx₀⟩, _⟩ := mem_fullCyclesFinset_iff.mp (hf S)
    have hcyc : (ofSubtype (f S)).IsCycle := by
      refine ⟨x₀.val, fun h ↦ hx₀_ne (Subtype.ext (by simpa using h)), fun y hy ↦ ?_⟩
      have hyS : y ∈ S.val := by
        by_contra hnot; exact hy (ofSubtype_apply_of_not_mem (f S) hnot)
      obtain ⟨k, hk⟩ := hx₀ fun heq ↦
        hy ((ofSubtype_apply_of_mem (f S) hyS).trans (congrArg Subtype.val heq))
      exact ⟨k, by rw [← MonoidHom.map_zpow, ofSubtype_apply_coe, hk]⟩
    rw [mem_cycleFactorsFinset_iff]; refine ⟨hcyc, fun b hb ↦ ?_⟩
    have hbS : b ∈ S.val := by rwa [support_ofSubtype_fullCycle (hf S)] at hb
    rw [ofSubtype_apply_of_mem (f S) hbS]
    exact (gluePerm_apply_coe hP f S ⟨b, hbS⟩).symm
  ext T; simp only [cyclePartition, Finset.mem_image]
  refine ⟨?_, fun hTP ↦ ⟨ofSubtype (f ⟨T, hTP⟩), hcf_mem ⟨T, hTP⟩,
    support_ofSubtype_fullCycle (hf ⟨T, hTP⟩)⟩⟩
  rintro ⟨c, hc_mem, rfl⟩
  obtain ⟨b, hb_ne, _⟩ := (mem_cycleFactorsFinset_iff.mp hc_mem).1
  obtain ⟨⟨S, a⟩, rfl⟩ := (sigmaBlockEquiv hP).surjective b
  have hb_of : (sigmaBlockEquiv hP ⟨S, a⟩) ∈ (ofSubtype (f S)).supportFinset := by
    rw [support_ofSubtype_fullCycle (hf S)]; exact a.property
  rw [cycle_is_cycleOf (mem_supportFinset_iff.mpr hb_ne) hc_mem,
    ← cycle_is_cycleOf hb_of (hcf_mem S), support_ofSubtype_fullCycle (hf S)]; exact S.property

private lemma fiber_sum_eq_prod_cycleSumOnFinset {K β : Type*} [Field K] [Fintype β]
    [DecidableEq β] (x : β → K) {P : Finset (Finset β)} (hP : IsCycleCoverPartition P) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Perm β ↦ cyclePartition τ = P),
        ∏ j : β, (x (τ j) - x j)⁻¹ = ∏ S ∈ P, cycleSumOnFinset x S := by
  classical
  let e := sigmaBlockEquiv hP
  let fwd : (∀ S : P, Perm S.val) → Perm β := fun f ↦ e.permCongr (Equiv.sigmaCongrRight f)
  have hinv_block : ∀ {τ : Perm β}, cyclePartition τ = P → ∀ S : P, ∀ b : β,
      τ b ∈ S.val ↔ b ∈ S.val := fun {τ} hpart S ↦ by
    obtain ⟨c, hc_mem, hc_supp⟩ :=
      Finset.mem_image.mp (hpart ▸ S.property : S.val ∈ cyclePartition τ)
    refine mem_invariant_iff_of_subset fun b hb ↦ ?_
    have hb' : b ∈ c.supportFinset := hc_supp.symm ▸ hb
    rw [← (mem_cycleFactorsFinset_iff.mp hc_mem).2 b hb', ← hc_supp]
    exact apply_mem_supportFinset.mpr hb'
  let bwd : Perm β → ∀ S : P, Perm S.val := fun τ ↦
    if hpart : cyclePartition τ = P then fun S ↦ τ.subtypePerm (hinv_block hpart S) else fun _ ↦ 1
  have hbij : ∑ τ ∈ Finset.univ.filter (fun τ : Perm β ↦ cyclePartition τ = P),
        ∏ j : β, (x (τ j) - x j)⁻¹ =
      ∑ f ∈ Fintype.piFinset (fun S : P ↦ fullCyclesFinset S.val),
        ∏ j : β, (x (fwd f j) - x j)⁻¹ := by
    refine (Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_).symm
    · intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        gluePerm_cyclePartition hP (Fintype.mem_piFinset.mp hf)⟩
    · intro τ hτ
      have hpart : cyclePartition τ = P := (Finset.mem_filter.mp hτ).2
      dsimp only [bwd]; rw [dite_eq_left_of_eq_true (eq_true hpart), Fintype.mem_piFinset]; intro S
      obtain ⟨c, hc_mem, hc_supp⟩ :=
        Finset.mem_image.mp (hpart ▸ S.property : S.val ∈ cyclePartition τ)
      obtain ⟨⟨x₀, hx₀_ne, hx₀⟩, hc_eq⟩ := mem_cycleFactorsFinset_iff.mp hc_mem
      have hsub_eq : τ.subtypePerm (hinv_block hpart S) =
          c.subtypePerm (isInvariant_of_supportFinset_subset (le_of_eq hc_supp)) := by
        ext a; simp only [subtypePerm_apply]; exact (hc_eq a.val (hc_supp.symm ▸ a.property)).symm
      rw [hsub_eq, mem_fullCyclesFinset_iff]
      refine ⟨⟨⟨x₀, hc_supp ▸ mem_supportFinset_iff.mpr hx₀_ne⟩,
        fun heq ↦ hx₀_ne (congrArg Subtype.val heq), fun y hy ↦ ?_⟩, fun a heq ↦ ?_⟩
      · obtain ⟨k, hk⟩ := hx₀ (fun h ↦ hy (Subtype.ext h))
        exact ⟨k, Subtype.ext (by simpa [subtypePerm_zpow] using hk)⟩
      · exact (hc_supp ▸ notMem_supportFinset_iff.mpr (congrArg Subtype.val heq)) a.property
    · intro f hf
      have hpart := gluePerm_cyclePartition hP (Fintype.mem_piFinset.mp hf)
      dsimp only [bwd]; rw [dite_eq_left_of_eq_true (eq_true hpart)]
      ext S a; simp only [subtypePerm_apply]; exact gluePerm_apply_coe hP f S a
    · intro τ hτ
      have hpart : cyclePartition τ = P := (Finset.mem_filter.mp hτ).2
      dsimp only [bwd]; rw [dite_eq_left_of_eq_true (eq_true hpart)]
      ext b; obtain ⟨⟨S, a⟩, rfl⟩ := e.surjective b
      change fwd (fun S' ↦ τ.subtypePerm (hinv_block hpart S')) a.val = τ a.val
      rw [gluePerm_apply_coe hP _ S a, subtypePerm_apply]
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ f ∈ Fintype.piFinset (fun S : P ↦ fullCyclesFinset S.val),
      ∏ j : β, (x (fwd f j) - x j)⁻¹ = ∏ S : P, ∏ a : S.val, (x (f S a).val - x a.val)⁻¹ :=
    fun f _ ↦ by
      rw [← Fintype.prod_equiv e (fun p ↦ (x (fwd f (e p)) - x (e p))⁻¹)
        (fun j ↦ (x (fwd f j) - x j)⁻¹) (fun _ ↦ rfl), Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun S _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
      change (x (fwd f a.val) - x a.val)⁻¹ = (x (f S a).val - x a.val)⁻¹
      rw [gluePerm_apply_coe hP f S a]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.prod_univ_sum (fun S : P ↦ fullCyclesFinset S.val)
      (fun S c ↦ ∏ a : S.val, (x (c a).val - x a.val)⁻¹),
    ← Finset.prod_coe_sort P (cycleSumOnFinset x)]; rfl

end CyclePartition

/-- Disjoint-cycle-partition factorization of the signed derangement reciprocal difference sum
across all cycle-cover partitions `P` of matching sign. -/
theorem derangements_sign_inv_diff_sum_eq_sum_cycleCoverPartitions {K β : Type*} [Field K]
    [Fintype β] [DecidableEq β] (x : β → K) (ε : ℤˣ) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Perm β ↦ (∀ j, τ j ≠ j) ∧ τ.sign = ε),
        ∏ j : β, (x (τ j) - x j)⁻¹ =
      ∑ P ∈ Finset.univ.filter (fun P : Finset (Finset β) ↦
          IsCycleCoverPartition P ∧ ∏ S ∈ P, -(-1 : ℤˣ) ^ S.card = ε),
        ∏ S ∈ P, cycleSumOnFinset x S := by
  classical
  let D := Finset.univ.filter fun τ : Perm β ↦ (∀ j, τ j ≠ j) ∧ τ.sign = ε
  let Parts := Finset.univ.filter fun P : Finset (Finset β) ↦
    IsCycleCoverPartition P ∧ ∏ S ∈ P, -(-1 : ℤˣ) ^ S.card = ε
  have hmaps : ∀ τ ∈ D, cyclePartition τ ∈ Parts := fun τ hτ ↦ by
    obtain ⟨hder, hsign⟩ := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCycleCoverPartition_cyclePartition hder, ?_⟩
    rw [← sign_eq_prod_cyclePartition, hsign]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨hP_cov, hP_sign⟩ := (Finset.mem_filter.mp hP).2
  have hfib_eq : D.filter (fun τ ↦ cyclePartition τ = P) =
      Finset.univ.filter (fun τ : Perm β ↦ cyclePartition τ = P) := by
    ext τ; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hpart ↦ ⟨der_and_sign_of_cyclePartition_eq hP_cov hP_sign hpart, hpart⟩⟩
  rw [hfib_eq, fiber_sum_eq_prod_cycleSumOnFinset x hP_cov]

/-- On a finite type `β` of odd cardinality, a cycle-cover partition `P` has cycle-sign product
`1` if and only if `P.card` is odd. -/
theorem prod_sign_cycleCoverPartition_eq_one_iff_odd_card {β : Type*} [Fintype β] [DecidableEq β]
    (hodd : Odd (Fintype.card β)) {P : Finset (Finset β)} (hP : IsCycleCoverPartition P) :
    (∏ S ∈ P, -(-1 : ℤˣ) ^ S.card = 1) ↔ Odd P.card := by
  obtain ⟨_, hdisj, hcov⟩ := isCycleCoverPartition_iff.mp hP
  have hsum_card : ∑ S ∈ P, S.card = Fintype.card β := by
    have hbi := Finset.card_biUnion hdisj; rw [hcov, Finset.card_univ] at hbi; simpa using hbi.symm
  have hprod : ∏ S ∈ P, -(-1 : ℤˣ) ^ S.card = (-1 : ℤˣ) ^ (Fintype.card β + P.card) := by
    rw [Finset.prod_congr rfl (fun S (_ : S ∈ P) ↦ (by simp : -(-1 : ℤˣ) ^ S.card =
      (-1 : ℤˣ) ^ S.card * (-1 : ℤˣ))), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, hsum_card, ← pow_add]
  have hpow1 : ∀ m : ℕ, ((-1 : ℤˣ) ^ m = 1) ↔ Even m := fun m ↦ by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;> simp [pow_add, pow_mul]
  rw [hprod, hpow1, Nat.even_add']; simp [hodd]

/-- When `Fintype.card β` is odd, the even-derangement (`sign = 1`) reciprocal difference sum
equals the sum over all cycle-cover partitions `P` into an odd number of blocks. -/
theorem derangements_sign_one_inv_diff_sum_eq_sum_odd_cycleCoverPartitions {K β : Type*}
    [Field K] [Fintype β] [DecidableEq β] (hodd : Odd (Fintype.card β)) (x : β → K) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Perm β ↦ (∀ j, τ j ≠ j) ∧ τ.sign = 1),
        ∏ j : β, (x (τ j) - x j)⁻¹ =
      ∑ P ∈ Finset.univ.filter (fun P : Finset (Finset β) ↦ IsCycleCoverPartition P ∧ Odd P.card),
        ∏ S ∈ P, cycleSumOnFinset x S := by
  rw [derangements_sign_inv_diff_sum_eq_sum_cycleCoverPartitions x 1]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hP ↦ prod_sign_cycleCoverPartition_eq_one_iff_odd_card hodd hP

/-- Vanishing of the signed derangement reciprocal difference sum whenever every derangement of
sign `ε` possesses a cycle of length greater than `2`. -/
theorem derangements_sign_inv_diff_sum_eq_zero {K β : Type*} [Field K] [Fintype β]
    [DecidableEq β] (x : β → K) (hx : Function.Injective x) (ε : ℤˣ)
    (hgt : ∀ τ : Perm β, (∀ j, τ j ≠ j) → τ.sign = ε →
      ∃ c ∈ τ.cycleFactorsFinset, 2 < c.supportFinset.card) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Perm β ↦ (∀ j, τ j ≠ j) ∧ τ.sign = ε),
      ∏ j : β, (x (τ j) - x j)⁻¹ = 0 := by
  classical
  rw [derangements_sign_inv_diff_sum_eq_sum_cycleCoverPartitions x ε]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  obtain ⟨hP_cov, hP_sign⟩ := (Finset.mem_filter.mp hP).2
  rcases (Finset.univ.filter fun τ : Perm β ↦ cyclePartition τ = P).eq_empty_or_nonempty
      with hemp | ⟨τ₀, hτ₀⟩
  · rw [← fiber_sum_eq_prod_cycleSumOnFinset x hP_cov, hemp, Finset.sum_empty]
  · have hpart : cyclePartition τ₀ = P := (Finset.mem_filter.mp hτ₀).2
    obtain ⟨hder, hsign⟩ := der_and_sign_of_cyclePartition_eq hP_cov hP_sign hpart
    obtain ⟨c₀, hc₀_mem, hc₀_card⟩ := hgt τ₀ hder hsign
    have hS₀_mem : c₀.supportFinset ∈ P :=
      hpart ▸ Finset.mem_image_of_mem Perm.supportFinset hc₀_mem
    refine Finset.prod_eq_zero hS₀_mem ?_; rw [cycleSumOnFinset_def]
    have hcard_coe : 2 < Fintype.card c₀.supportFinset := by rwa [Fintype.card_coe]
    exact cycle_inv_diff_sum_eq_zero hcard_coe (fun a : c₀.supportFinset ↦ x a.val)
      (hx.comp Subtype.val_injective)

end Equiv.Perm

namespace Matrix

/-- Vanishing of `Matrix.cyclicSum` for the Cauchy reciprocal-difference matrix when
`2 < Fintype.card α` and `x : α → K` is injective. -/
theorem cyclicSum_inv_diff_eq_zero {K α : Type*} [Field K] [Fintype α]
    (hcard : 2 < Fintype.card α) (x : α → K) (hx : Function.Injective x) :
    (Matrix.of fun i j : α ↦ (x i - x j)⁻¹).cyclicSum = 0 := by
  classical
  rw [Matrix.cyclicSum_eq_sum_apply_left]
  simpa [Finset.sum_filter] using Equiv.Perm.spanningCycle_inv_diff_sum_eq_zero hcard x hx

end Matrix
