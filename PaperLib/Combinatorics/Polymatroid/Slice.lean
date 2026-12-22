module

public import PaperLib.Combinatorics.Polymatroid.Basic
public import PaperLib.Combinatorics.Polymatroid.BasePolymatroid

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coordinate Slices, Upper Truncations, Minors, and Bridges for Base Polymatroids

This module develops coordinate slices, upper truncations, deletion/contraction minors, and
canonical embeddings from classical nonnegative `Polymatroid` and `Matroid` into signed integer
`BasePolymatroid`:

* **Coordinate slices and upper truncations**: `BasePolymatroid.slice`,
  `BasePolymatroid.eraseSlice`, `BasePolymatroid.upperTruncate`, and the projected-slice rank
  formula `BasePolymatroid.eraseSlice_rk_of_subset` together with its `minCoord` / `maxCoord`
  specializations.
* **Deletion, contraction, minors, and duality**: `BasePolymatroid.delete`,
  `BasePolymatroid.contract`, endpoint slice identities (`eraseSlice_minCoord_eq_delete`,
  `eraseSlice_maxCoord_eq_contract`, `isBase_delete_singleton_iff`,
  `isBase_contract_singleton_iff`), `BasePolymatroid.slice_delete_singleton`,
  `BasePolymatroid.IsMinor`, and minor/duality identities (`delete_delete`, `contract_contract`,
  `delete_contract_comm`, `neg_delete`, `neg_contract`).
* **Bridges**: `Polymatroid.toBasePolymatroid` (injectivity and commutation with `delete` and
  `contract`) and `Matroid.toBasePolymatroid` (injectivity and `{0, 1}`-indicator base
  characterization `Matroid.isBase_toBasePolymatroid_iff`).

## Main declarations

* `BasePolymatroid.slice`, `BasePolymatroid.eraseSlice`, `BasePolymatroid.upperTruncate`,
  `BasePolymatroid.eraseSlice_rk_of_subset`, `BasePolymatroid.eraseSlice_minCoord_eq_delete`,
  `BasePolymatroid.eraseSlice_maxCoord_eq_contract`, `BasePolymatroid.slice_delete_singleton`.
* `BasePolymatroid.delete`, `BasePolymatroid.contract`, `BasePolymatroid.delete_delete`,
  `BasePolymatroid.contract_contract`, `BasePolymatroid.delete_contract_comm`,
  `BasePolymatroid.IsMinor`, `BasePolymatroid.isMinor_iff_contract_delete`,
  `BasePolymatroid.IsMinor.refl`, `BasePolymatroid.IsMinor.trans`,
  `BasePolymatroid.neg_delete`, `BasePolymatroid.neg_contract`.
* `Polymatroid.toBasePolymatroid`, `Polymatroid.toBasePolymatroid_injective`,
  `Polymatroid.eq_of_toBasePolymatroid_basesFinset_eq`, `Polymatroid.toBasePolymatroid_delete`,
  `Polymatroid.toBasePolymatroid_contract`, `Matroid.toBasePolymatroid`,
  `Matroid.eq_of_toBasePolymatroid_eq`, `Matroid.isBase_toBasePolymatroid_iff`.

## References

* Xiaxia Guan, Xian'an Jin, Tamás Kálmán, *A deletion-contraction formula and monotonicity
  properties for the polymatroid Tutte polynomial*, arXiv:2309.13639 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace BasePolymatroid

/-! ### 1. Coordinate Slices, Deletion, Contraction, and Minors -/

section SlicesAndMinors
variable {α : Type*}

/-- Coordinate-fixing preserves Herzog–Hibi's base polymatroid axioms (`IsBasePolymatroidSet`). -/
theorem isBasePolymatroidSet_slice {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) :
    IsBasePolymatroidSet P.E
      (@Finset.filter (α → ℤ) (fun a ↦ a t = j) (Classical.decPred _) P.basesFinset) := by
  classical
  have hflt : @Finset.filter (α → ℤ) (fun a ↦ a t = j) (Classical.decPred _) P.basesFinset =
      P.basesFinset.filter (fun a ↦ a t = j) := by congr
  rw [hflt]
  have hHP := P.isBasePolymatroidSet_basesFinset
  obtain ⟨a₀, ha₀, ha₀t⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange ht j).mpr hj
  refine ⟨⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ha₀t⟩⟩,
    fun a ha ↦ hHP.support a (Finset.mem_filter.mp ha).1,
    fun a ha b hb ↦ hHP.sum_eq a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1,
    fun a ha b hb i hi hbi ↦ ?_⟩
  obtain ⟨haP, hat⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbP, hbt⟩ := Finset.mem_filter.mp hb
  have hit : i ≠ t := fun h ↦ by subst h; omega
  obtain ⟨u, huE, hau, ha'P, hb'P⟩ := hHP.exchange a haP b hbP i hi hbi
  have hut : u ≠ t := fun h ↦ by subst h; omega
  exact ⟨u, huE, hau,
    Finset.mem_filter.mpr ⟨ha'P, by rw [elemStep_apply_of_ne a hit.symm hut.symm, hat]⟩,
    Finset.mem_filter.mpr ⟨hb'P, by rw [elemStep_apply_of_ne b hut.symm hit.symm, hbt]⟩⟩

/-- Coordinate slice `P^t_j = {a ∈ P | a t = j}` on ground set `P.E` for `t ∈ P.E` and
`j ∈ P.coordRange t`. -/
noncomputable def slice (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) : BasePolymatroid α :=
  ofBaseSet P.E (@Finset.filter (α → ℤ) (fun a ↦ a t = j) (Classical.decPred _) P.basesFinset)
    (isBasePolymatroidSet_slice ht hj)

/-- Ground set of `P.slice ht hj`. -/
@[simp, grind =] theorem slice_E (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) : (P.slice ht hj).E = P.E := rfl

/-- Base characterization for `P.slice ht hj`. -/
@[simp, grind =] theorem isBase_slice_iff {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) {a : α → ℤ} :
    (P.slice ht hj).IsBase a ↔ P.IsBase a ∧ a t = j := by
  rw [← mem_basesFinset_iff, slice, ofBaseSet_basesFinset,
    @Finset.mem_filter _ _ (Classical.decPred _), mem_basesFinset_iff]

/-- Integer base finset of `P.slice ht hj`. -/
theorem slice_basesFinset (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) :
    (P.slice ht hj).basesFinset = P.basesFinset.filter (fun a ↦ a t = j) := by
  ext a; simp

/-- Rank of `P.slice ht hj` on `I ⊆ P.E`. -/
theorem slice_rk_of_subset (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) {I : Finset α} (hI : I ⊆ P.E) :
    (P.slice ht hj).rk I =
      (P.basesFinset.filter (fun a ↦ a t = j)).sup'
        (by
          obtain ⟨a, ha, hat⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange ht j).mpr hj
          exact ⟨a, Finset.mem_filter.mpr ⟨ha, hat⟩⟩)
        (fun a ↦ ∑ e ∈ I, a e) := by
  rw [(P.slice ht hj).rk_eq_sup'_sum hI]
  exact Finset.sup'_congr (P.slice ht hj).basesFinset_nonempty (P.slice_basesFinset ht hj)
    fun _ _ ↦ rfl

/-- Restriction / deletion `P \ D` of `D : Finset α` from `P`, on ground set `P.E \ D` with rank
`I ↦ P.rk (I \ D)`. -/
noncomputable def delete (P : BasePolymatroid α) (D : Finset α) : BasePolymatroid α :=
  ofClassicalRank (P.E.filter (fun e ↦ @Decidable.decide (e ∉ D) (Classical.dec _))) P.rk
    P.rk_empty fun _ _ _ _ hXE hYE hI hU ↦
      P.rk_submod' (hXE.trans (Finset.filter_subset _ P.E))
        (hYE.trans (Finset.filter_subset _ P.E)) hI hU

/-- Ground set of `P.delete D`. -/
@[simp, grind =] theorem delete_E [DecidableEq α] (P : BasePolymatroid α) (D : Finset α) :
    (P.delete D).E = P.E \ D := by
  change P.E.filter _ = P.E \ D; ext e; simp

/-- Rank of `P.delete D` on subsets of `(P.delete D).E`. -/
theorem delete_rk_of_subset (P : BasePolymatroid α) (D : Finset α) {I : Finset α}
    (hI : I ⊆ (P.delete D).E) : (P.delete D).rk I = P.rk I :=
  ofClassicalRank_rk_of_subset _ _ _ _ hI

/-- Clamped rank evaluation of `P.delete D`. -/
@[simp, grind =] theorem delete_rk [DecidableEq α] (P : BasePolymatroid α) (D X : Finset α) :
    (P.delete D).rk X = P.rk (X \ D) := by
  rw [delete, ofClassicalRank_rk]
  refine P.rk_eq_of_inter_eq fun e he ↦ ?_
  simp [he]

/-- Deleting `∅` leaves `P` unchanged. -/
@[simp, grind =] theorem delete_empty (P : BasePolymatroid α) : P.delete ∅ = P := by
  classical exact ext (by simp) fun I _ ↦ by simp

/-- Iterated deletion merges deleted sets: `(P \ D₁) \ D₂ = P \ (D₁ ∪ D₂)`. -/
@[simp] theorem delete_delete [DecidableEq α] (P : BasePolymatroid α) (D₁ D₂ : Finset α) :
    (P.delete D₁).delete D₂ = P.delete (D₁ ∪ D₂) :=
  ext (by ext e; simp; tauto) fun I _ ↦ by
    simp only [delete_rk]
    congr 1; ext e; simp; tauto

/-- Contraction `P / C` of `C : Finset α` in `P`, on ground set `P.E \ C` with rank
`I ↦ P.rk (I ∪ C) - P.rk C`. -/
noncomputable def contract (P : BasePolymatroid α) (C : Finset α) : BasePolymatroid α :=
  let _ : DecidableEq α := Classical.decEq α
  ofClassicalRank (P.E.filter (fun e ↦ @Decidable.decide (e ∉ C) (Classical.dec _)))
    (fun I ↦ P.rk (I ∪ C) - P.rk C)
    (by simp)
    fun X Y I U _ _ hI hU ↦ by
      obtain rfl : I = X ∩ Y := by ext e; simp [hI]
      obtain rfl : U = X ∪ Y := by ext e; simp [hU]
      have h1 : (X ∩ Y) ∪ C = (X ∪ C) ∩ (Y ∪ C) := Finset.inter_union_distrib_right X Y C
      have h2 : (X ∪ Y) ∪ C = (X ∪ C) ∪ (Y ∪ C) := Finset.union_union_distrib_right X Y C
      rw [h1, h2]
      have hsub := P.rk_submod (X ∪ C) (Y ∪ C)
      omega

/-- Ground set of `P.contract C`. -/
@[simp, grind =] theorem contract_E [DecidableEq α] (P : BasePolymatroid α) (C : Finset α) :
    (P.contract C).E = P.E \ C := by
  change P.E.filter _ = P.E \ C; ext e; simp

/-- Clamped rank evaluation of `P.contract C`. -/
@[simp, grind =] theorem contract_rk [DecidableEq α] (P : BasePolymatroid α) (C X : Finset α) :
    (P.contract C).rk X = P.rk (X ∪ C) - P.rk C := by
  rw [contract, ofClassicalRank_rk, Subsingleton.elim (Classical.decEq α) inferInstance]
  have h : (X ∩ P.E.filter (fun e ↦ @Decidable.decide (e ∉ C) (Classical.dec _))) ∪ C =
      (X ∩ P.E) ∪ C := by
    ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, decide_eq_true_eq]
    grind
  rw [h, ← P.rk_inter_E ((X ∩ P.E) ∪ C), ← P.rk_inter_E (X ∪ C)]
  congr 2; ext e; simp; tauto

/-- Contracting `∅` leaves `P` unchanged. -/
@[simp, grind =] theorem contract_empty (P : BasePolymatroid α) : P.contract ∅ = P := by
  classical exact ext (by simp) fun I _ ↦ by simp

/-- Iterated contraction merges contracted sets: `(P / C₁) / C₂ = P / (C₁ ∪ C₂)`. -/
@[simp] theorem contract_contract [DecidableEq α] (P : BasePolymatroid α) (C₁ C₂ : Finset α) :
    (P.contract C₁).contract C₂ = P.contract (C₁ ∪ C₂) :=
  ext (by ext e; simp; tauto) fun I _ ↦ by
    simp only [contract_rk, Finset.union_assoc, Finset.union_comm C₂ C₁]; omega

/-- Deletion and contraction commute on disjoint subsets `D` and `C`. -/
theorem delete_contract_comm (P : BasePolymatroid α) {D C : Finset α}
    (hDC : Disjoint D C) : (P.delete D).contract C = (P.contract C).delete D := by
  classical
  refine ext (by ext e; simp; tauto) fun I hI ↦ ?_
  rw [contract_E, delete_E] at hI
  have hID : Disjoint I D :=
    Finset.disjoint_left.mpr fun e heI heD ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hI heI)).1).2 heD
  rw [contract_rk, delete_rk, delete_rk, delete_rk, contract_rk, Finset.union_sdiff_distrib,
    Finset.sdiff_eq_self_of_disjoint hID, Finset.sdiff_eq_self_of_disjoint hDC.symm]

/-- Duality swaps deletion and contraction: `-(P.delete D) = (-P).contract D`. -/
@[simp] theorem neg_delete (P : BasePolymatroid α) (D : Finset α) :
    -(P.delete D) = (-P).contract D := by
  classical
  refine ext (by simp) fun I _ ↦ ?_
  have h1 : ((P.E \ D) \ I) \ D = P.E \ (I ∪ D) := by ext e; simp; tauto
  have h2 : (P.E \ D) \ D = P.E \ D := by ext e; simp
  rw [neg_rk, delete_E, delete_rk, delete_rk, contract_rk, neg_rk, neg_rk, h1, h2]
  omega

/-- Duality swaps contraction and deletion: `-(P.contract C) = (-P).delete C`. -/
@[simp] theorem neg_contract (P : BasePolymatroid α) (C : Finset α) :
    -(P.contract C) = (-P).delete C := by
  classical
  refine ext (by simp) fun I _ ↦ ?_
  rw [neg_rk, contract_E, contract_rk, contract_rk, delete_rk, neg_rk,
    Finset.sdiff_union_self_eq_union]
  have hE : P.rk (P.E ∪ C) = P.rk P.E :=
    P.rk_eq_of_inter_eq fun e he ↦ by simp [he]
  have hI : P.rk ((P.E \ C) \ I ∪ C) = P.rk (P.E \ (I \ C)) :=
    P.rk_eq_of_inter_eq fun e he ↦ by
      simp only [Finset.mem_union, Finset.mem_sdiff, he]
      tauto
  rw [hI, hE]
  omega

/-- `Q` is a minor of `P` if `Q = (P.delete D).contract C` for disjoint `C, D ⊆ P.E`. -/
def IsMinor (Q P : BasePolymatroid α) : Prop :=
  ∃ C D : Finset α, C ⊆ P.E ∧ D ⊆ P.E ∧ Disjoint C D ∧ Q = (P.delete D).contract C

/-- Definitional unfolding of `IsMinor`. -/
theorem isMinor_def (Q P : BasePolymatroid α) :
    Q.IsMinor P ↔
      ∃ C D : Finset α, C ⊆ P.E ∧ D ⊆ P.E ∧ Disjoint C D ∧ Q = (P.delete D).contract C := Iff.rfl

/-- Equivalent contraction-before-deletion characterization of `IsMinor`. -/
theorem isMinor_iff_contract_delete (Q P : BasePolymatroid α) :
    Q.IsMinor P ↔
      ∃ C D : Finset α, C ⊆ P.E ∧ D ⊆ P.E ∧ Disjoint C D ∧ Q = (P.contract C).delete D := by
  rw [isMinor_def]
  exact ⟨fun ⟨C, D, hC, hD, hCD, hQ⟩ ↦
      ⟨C, D, hC, hD, hCD, hQ.trans (P.delete_contract_comm hCD.symm)⟩,
    fun ⟨C, D, hC, hD, hCD, hQ⟩ ↦
      ⟨C, D, hC, hD, hCD, hQ.trans (P.delete_contract_comm hCD.symm).symm⟩⟩

/-- Reflexivity of `IsMinor`. -/
@[refl] theorem IsMinor.refl (P : BasePolymatroid α) : P.IsMinor P :=
  ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, disjoint_bot_left, by simp⟩

/-- Transitivity of `IsMinor`. -/
@[trans] theorem IsMinor.trans {P Q R : BasePolymatroid α} (hRQ : R.IsMinor Q)
    (hQP : Q.IsMinor P) : R.IsMinor P := by
  classical
  obtain ⟨C₁, D₁, hC₁, hD₁, hCD₁, rfl⟩ := hQP
  obtain ⟨C₂, D₂, hC₂, hD₂, hCD₂, rfl⟩ := hRQ
  rw [contract_E, delete_E] at hC₂ hD₂
  have hD₂C₁ : Disjoint D₂ C₁ :=
    Finset.disjoint_left.mpr fun _ hD hC ↦ (Finset.mem_sdiff.mp (hD₂ hD)).2 hC
  have hC₂D₁ : Disjoint C₂ D₁ :=
    Finset.disjoint_left.mpr fun _ hC hD ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hC₂ hC)).1).2 hD
  have hsub : (P.E \ D₁) \ C₁ ⊆ P.E := Finset.sdiff_subset.trans Finset.sdiff_subset
  refine ⟨C₁ ∪ C₂, D₁ ∪ D₂, Finset.union_subset hC₁ (hC₂.trans hsub),
    Finset.union_subset hD₁ (hD₂.trans hsub), ?_,
    by rw [← delete_contract_comm (P.delete D₁) hD₂C₁, delete_delete, contract_contract]⟩
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨hCD₁, hD₂C₁.symm⟩, ⟨hC₂D₁, hCD₂⟩⟩

/-! ### 2. Projected Slices, Upper Truncations, and Slice Rank Formula -/

/-- Projected coordinate slice `P̂^t_j = (P^t_j) \ {t}` on ground set `P.E \ {t}`. -/
noncomputable def eraseSlice (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) : BasePolymatroid α :=
  (P.slice ht hj).delete {t}

/-- Ground set of `P.eraseSlice ht hj`. -/
@[simp, grind =] theorem eraseSlice_E [DecidableEq α] (P : BasePolymatroid α) {t : α}
    (ht : t ∈ P.E) {j : ℤ} (hj : j ∈ P.coordRange t) :
    (P.eraseSlice ht hj).E = P.E.erase t := by
  rw [eraseSlice, delete_E, slice_E, Finset.sdiff_singleton_eq_erase]

/-- Upper truncation of a monotone nonnegative base polymatroid `P` at level `0 ≤ c`, with rank
`I ↦ min (P.rk I) c` for nonempty `I ⊆ P.E` and `0` on `∅`. -/
noncomputable def upperTruncate (P : BasePolymatroid α) (c : ℤ)
    (hmono : ∀ ⦃I J⦄, I ⊆ J → J ⊆ P.E → P.rk I ≤ P.rk J) (hc_nonneg : 0 ≤ c) :
    BasePolymatroid α :=
  ofClassicalRank P.E (fun I ↦ @ite ℤ (I = ∅) (Classical.dec _) 0 (min (P.rk I) c))
    (by simp)
    fun X Y I U hXE hYE hI hU ↦ by
      classical
      obtain rfl : I = X ∩ Y := by ext e; simp [hI]
      obtain rfl : U = X ∪ Y := by ext e; simp [hU]
      have eval_f : ∀ S : Finset α,
          @ite ℤ (S = ∅) (Classical.dec _) 0 (min (P.rk S) c) =
            if S = ∅ then 0 else min (P.rk S) c := fun S ↦ by congr
      rw [eval_f, eval_f, eval_f, eval_f]
      by_cases hX : X = ∅
      · subst hX; simp
      by_cases hY : Y = ∅
      · subst hY; simp
      have hUne : (X ∪ Y).Nonempty :=
        (Finset.ne_empty_iff_nonempty.mp hX).mono Finset.subset_union_left
      have hUE : ¬ X ∪ Y = ∅ := Finset.ne_empty_iff_nonempty.mpr hUne
      have hX0 : 0 ≤ P.rk X := P.rk_empty ▸ hmono (Finset.empty_subset X) hXE
      have hY0 : 0 ≤ P.rk Y := P.rk_empty ▸ hmono (Finset.empty_subset Y) hYE
      have hsub := P.rk_submod X Y
      by_cases hI0 : X ∩ Y = ∅
      · simp only [hI0, hUE, hX, hY, ↓reduceIte, zero_add]
        rw [hI0, P.rk_empty, zero_add] at hsub
        omega
      · simp only [hI0, hUE, hX, hY, ↓reduceIte]
        have hIX : P.rk (X ∩ Y) ≤ P.rk X := hmono Finset.inter_subset_left hXE
        have hIY : P.rk (X ∩ Y) ≤ P.rk Y := hmono Finset.inter_subset_right hYE
        have hI0' : 0 ≤ P.rk (X ∩ Y) :=
          P.rk_empty ▸ hmono (Finset.empty_subset _) (Finset.inter_subset_left.trans hXE)
        omega

/-- Ground set of `P.upperTruncate c hmono hc_nonneg`. -/
@[simp, grind =] theorem upperTruncate_E (P : BasePolymatroid α) (c : ℤ)
    (hmono : ∀ ⦃I J⦄, I ⊆ J → J ⊆ P.E → P.rk I ≤ P.rk J) (hc_nonneg : 0 ≤ c) :
    (P.upperTruncate c hmono hc_nonneg).E = P.E := rfl

/-- Rank of `P.upperTruncate` on nonempty subsets `I ⊆ P.E`. -/
theorem upperTruncate_rk_of_nonempty (P : BasePolymatroid α) (c : ℤ)
    (hmono : ∀ ⦃I J⦄, I ⊆ J → J ⊆ P.E → P.rk I ≤ P.rk J) (hc_nonneg : 0 ≤ c) {I : Finset α}
    (hIE : I ⊆ P.E) (hIne : I.Nonempty) :
    (P.upperTruncate c hmono hc_nonneg).rk I = min (P.rk I) c := by
  rw [upperTruncate, ofClassicalRank_rk_of_subset _ _ _ _ hIE]
  have hne : I ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr hIne
  simp [hne]

private lemma exists_base_apply_eq_isTight_of_ge {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) {j : ℤ} (hj_ge : P.minCoord t ≤ j) {I : Finset α} (hIE : I ⊆ P.E)
    (htI : t ∉ I) :
    ∀ (m : ℕ) (d : α → ℤ), d ∈ P.basesFinset → P.IsTight d I → d t - j = m →
      ∃ c ∈ P.basesFinset, c t = j ∧ P.IsTight c I
  | 0, d, hd, hdt, hdj => ⟨d, hd, by omega, hdt⟩
  | m + 1, d, hd, hdt, hdj => by
    classical
    have hdB := mem_basesFinset_iff.mp hd
    have hnt : ¬ P.IsTight d (P.E.erase t) := by
      rintro ⟨_, hsum⟩
      have htot := hdB.sum_ground_eq_rk
      rw [← Finset.add_sum_erase P.E d ht, hsum] at htot
      rw [minCoord_eq] at hj_ge
      omega
    obtain ⟨u, hu, k, hk, hkB⟩ :=
      exists_elemStep_of_not_isTight hdB (Finset.erase_subset t P.E) hnt
    have hkt : k = t := by
      rcases Finset.mem_sdiff.mp hk with ⟨hkE, hkErase⟩
      by_contra hne
      exact hkErase (Finset.mem_erase.mpr ⟨hne, hkE⟩)
    rw [hkt] at hkB
    have hut : u ≠ t := (Finset.mem_erase.mp hu).1
    have huI : u ∉ I := by
      intro huI_mem
      have hle := hkB.sum_le_rk_of_subset hIE
      rw [sum_elemStep, hdt.2] at hle
      simp only [htI, huI_mem, ↓reduceIte] at hle
      omega
    refine exists_base_apply_eq_isTight_of_ge ht hj_ge hIE htI m
      (elemStep d t u) (mem_basesFinset_iff.mpr hkB) ⟨hIE, ?_⟩ ?_
    · rw [sum_elemStep, hdt.2]; simp [htI, huI]
    · rw [elemStep_apply_left d hut.symm]; push_cast at hdj; omega

private lemma exists_base_apply_eq_isTight_insert_of_le [DecidableEq α] {P : BasePolymatroid α}
    {t : α} (ht : t ∈ P.E) {j : ℤ} (hj_le : j ≤ P.maxCoord t) {I : Finset α}
    (hinsE : insert t I ⊆ P.E) :
    ∀ (m : ℕ) (d : α → ℤ), d ∈ P.basesFinset → P.IsTight d (insert t I) → j - d t = m →
      ∃ c ∈ P.basesFinset, c t = j ∧ P.IsTight c (insert t I)
  | 0, d, hd, hdt, hdj => ⟨d, hd, by omega, hdt⟩
  | m + 1, d, hd, hdt, hdj => by
    have hdB := mem_basesFinset_iff.mp hd
    have hnt : ¬ P.IsTight d ({t} : Finset α) := by
      rintro ⟨_, hsum⟩
      rw [Finset.sum_singleton] at hsum
      rw [maxCoord_def] at hj_le
      omega
    obtain ⟨u, hu, k, hk, hkB⟩ :=
      exists_elemStep_of_not_isTight hdB (Finset.singleton_subset_iff.mpr ht) hnt
    rw [Finset.mem_singleton] at hu
    subst hu
    have hkt : k ≠ u := fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr h)
    have htIns : u ∈ insert u I := Finset.mem_insert_self u I
    have hkIns : k ∈ insert u I := by
      by_contra hkNot
      have hle := hkB.sum_le_rk_of_subset hinsE
      rw [sum_elemStep, hdt.2] at hle
      simp only [hkNot, htIns, ↓reduceIte] at hle
      omega
    refine exists_base_apply_eq_isTight_insert_of_le ht hj_le hinsE m
      (elemStep d k u) (mem_basesFinset_iff.mpr hkB) ⟨hinsE, ?_⟩ ?_
    · rw [sum_elemStep, hdt.2]; simp [hkIns, htIns]
    · rw [elemStep_apply_right d hkt]; push_cast at hdj; omega

/-- **Slice Rank Formula**: for `t ∈ P.E`, `j ∈ P.coordRange t`, and `I ⊆ P.E.erase t`, the
projected slice rank is `min (P.rk I) (P.rk (insert t I) - j)`. -/
theorem eraseSlice_rk_of_subset [DecidableEq α] (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) {I : Finset α} (hI : I ⊆ P.E.erase t) :
    (P.eraseSlice ht hj).rk I = min (P.rk I) (P.rk (insert t I) - j) := by
  have htI : t ∉ I := fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl
  have hIE : I ⊆ P.E := hI.trans (Finset.erase_subset t P.E)
  have hinsE : insert t I ⊆ P.E := Finset.insert_subset ht hIE
  have hdel : (P.eraseSlice ht hj).rk I = (P.slice ht hj).rk I := by
    rw [eraseSlice, delete_rk, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem htI]
  rw [hdel, P.slice_rk_of_subset ht hj hIE]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a ha ↦ ?_
    obtain ⟨haB, hat⟩ := Finset.mem_filter.mp ha
    have haBase := mem_basesFinset_iff.mp haB
    refine le_min (haBase.sum_le_rk_of_subset hIE) ?_
    have hins := haBase.sum_le_rk_of_subset hinsE
    rw [Finset.sum_insert htI, hat] at hins
    omega
  · obtain ⟨a, haB, htIa, htInsa⟩ := P.exists_isBase_isTight_chain (Finset.subset_insert t I) hinsE
    have hat : a t = P.rk (insert t I) - P.rk I := by
      have h1 := htInsa.2
      rw [Finset.sum_insert htI, htIa.2] at h1
      omega
    by_cases hcase : j ≤ a t
    · have hmin_eq : min (P.rk I) (P.rk (insert t I) - j) = P.rk I := min_eq_left (by omega)
      obtain ⟨c, hcB, hct, hctight⟩ :=
        exists_base_apply_eq_isTight_of_ge ht (mem_coordRange_iff.mp hj).1 hIE htI
          (a t - j).toNat a haB htIa (Int.toNat_of_nonneg (by omega)).symm
      have hcSlice : c ∈ P.basesFinset.filter (fun x ↦ x t = j) :=
        Finset.mem_filter.mpr ⟨hcB, hct⟩
      rw [hmin_eq, ← hctight.2]
      exact Finset.le_sup' (fun x : α → ℤ ↦ ∑ e ∈ I, x e) hcSlice
    · push Not at hcase
      have hmin_eq : min (P.rk I) (P.rk (insert t I) - j) = P.rk (insert t I) - j :=
        min_eq_right (by omega)
      obtain ⟨c, hcB, hct, hctight⟩ :=
        exists_base_apply_eq_isTight_insert_of_le ht (mem_coordRange_iff.mp hj).2 hinsE
          (j - a t).toNat a haB htInsa (Int.toNat_of_nonneg (by omega)).symm
      have hcSlice : c ∈ P.basesFinset.filter (fun x ↦ x t = j) :=
        Finset.mem_filter.mpr ⟨hcB, hct⟩
      have hcsum : ∑ e ∈ I, c e = P.rk (insert t I) - j := by
        have h1 := hctight.2
        rw [Finset.sum_insert htI, hct] at h1
        omega
      rw [hmin_eq, ← hcsum]
      exact Finset.le_sup' (fun x : α → ℤ ↦ ∑ e ∈ I, x e) hcSlice

/-- At the lower bound `j = P.minCoord t`, the projected slice has the deletion rank `P.rk I`. -/
theorem eraseSlice_minCoord_rk_of_subset [DecidableEq α] (P : BasePolymatroid α) {t : α}
    (ht : t ∈ P.E) {I : Finset α} (hI : I ⊆ P.E.erase t) :
    (P.eraseSlice ht (mem_coordRange_iff.mpr ⟨le_rfl, P.minCoord_le_maxCoord ht⟩)).rk I =
      P.rk I := by
  rw [eraseSlice_rk_of_subset P ht _ hI, minCoord_eq]
  have hsub := P.rk_submod (insert t I) (P.E.erase t)
  have hU : insert t I ∪ P.E.erase t = P.E := by
    ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; grind
  have hInt : insert t I ∩ P.E.erase t = I := by
    ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]; grind
  rw [hU, hInt] at hsub
  exact min_eq_left (by omega)

/-- At the upper bound `j = P.maxCoord t`, the projected slice has the contraction rank
`P.rk (insert t I) - P.rk {t}`. -/
theorem eraseSlice_maxCoord_rk_of_subset [DecidableEq α] (P : BasePolymatroid α) {t : α}
    (ht : t ∈ P.E) {I : Finset α} (hI : I ⊆ P.E.erase t) :
    (P.eraseSlice ht (mem_coordRange_iff.mpr ⟨P.minCoord_le_maxCoord ht, le_rfl⟩)).rk I =
      P.rk (insert t I) - P.rk {t} := by
  rw [eraseSlice_rk_of_subset P ht _ hI, maxCoord_def]
  have hsub := P.rk_submod {t} I
  have htI : t ∉ I := fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl
  have hInt : ({t} : Finset α) ∩ I = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_singleton_left.mpr htI)
  rw [hInt, P.rk_empty, zero_add, Finset.singleton_union] at hsub
  exact min_eq_right (by omega)

/-- At the lower endpoint `j = P.minCoord t`, `P.eraseSlice` coincides with `P.delete {t}`. -/
theorem eraseSlice_minCoord_eq_delete (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    P.eraseSlice ht (mem_coordRange_iff.mpr ⟨le_rfl, P.minCoord_le_maxCoord ht⟩) =
      P.delete {t} := by
  classical
  refine ext (by simp [Finset.sdiff_singleton_eq_erase]) fun I hI ↦ ?_
  rw [eraseSlice_E] at hI
  have htI : t ∉ I := fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl
  rw [eraseSlice_minCoord_rk_of_subset P ht hI, delete_rk, Finset.sdiff_singleton_eq_erase,
    Finset.erase_eq_of_notMem htI]

/-- At the upper endpoint `j = P.maxCoord t`, `P.eraseSlice` coincides with `P.contract {t}`. -/
theorem eraseSlice_maxCoord_eq_contract (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    P.eraseSlice ht (mem_coordRange_iff.mpr ⟨P.minCoord_le_maxCoord ht, le_rfl⟩) =
      P.contract {t} := by
  classical
  refine ext (by simp [Finset.sdiff_singleton_eq_erase]) fun I hI ↦ ?_
  rw [eraseSlice_E] at hI
  rw [eraseSlice_maxCoord_rk_of_subset P ht hI, contract_rk, Finset.union_comm,
    Finset.singleton_union]

/-- Bases of `P.delete {t}` are the coordinate-zero projections of bases in the `minCoord` slice. -/
theorem isBase_delete_singleton_iff [DecidableEq α] {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E)
    {b : α → ℤ} :
    (P.delete {t}).IsBase b ↔
      b t = 0 ∧ P.IsBase (Function.update b t (P.minCoord t)) := by
  refine ⟨fun hb ↦ ?_, fun ⟨hbt, hupd⟩ ↦ ?_⟩
  · have hbt : b t = 0 := hb.apply_eq_zero_of_notMem (by simp)
    refine ⟨hbt, fun e he ↦ ?_, fun I hI ↦ ?_, ?_⟩
    · have het : e ≠ t := fun (h : e = t) ↦ he (h ▸ ht)
      rw [Function.update_of_ne het]
      exact hb.apply_eq_zero_of_notMem (by simp [he, het])
    · by_cases htI : t ∈ I
      · rw [← Finset.add_sum_erase I _ htI, Function.update_self]
        have hsum_eq : ∑ x ∈ I.erase t, Function.update b t (P.minCoord t) x =
            ∑ x ∈ I.erase t, b x :=
          Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
        have hIsub : I.erase t ⊆ P.E.erase t := Finset.erase_subset_erase t hI
        have hsub : P.rk (I.erase t) + P.rk P.E ≤ P.rk I + P.rk (P.E.erase t) := by
          have h := P.rk_submod I (P.E.erase t)
          have h1 : I ∩ P.E.erase t = I.erase t := by
            ext x; simp only [Finset.mem_inter, Finset.mem_erase]; grind
          have h2 : I ∪ P.E.erase t = P.E := by
            ext x; simp only [Finset.mem_union, Finset.mem_erase]; grind
          rwa [h1, h2] at h
        have hIe : ∑ x ∈ I.erase t, b x ≤ P.rk (I.erase t) := by
          have h := hb.sum_le_rk_of_subset (I := I.erase t)
            (by rw [delete_E, Finset.sdiff_singleton_eq_erase]; exact hIsub)
          rwa [delete_rk, Finset.sdiff_singleton_eq_erase, Finset.erase_idem] at h
        rw [hsum_eq, minCoord_eq]
        omega
      · have hsum_eq : ∑ x ∈ I, Function.update b t (P.minCoord t) x = ∑ x ∈ I, b x :=
          Finset.sum_congr rfl fun x hx ↦
            Function.update_of_ne (fun (h : x = t) ↦ htI (h ▸ hx)) _ _
        have hIsubD : I ⊆ (P.delete {t}).E := by
          rw [delete_E]
          exact fun x hx ↦
            Finset.mem_sdiff.mpr ⟨hI hx, Finset.notMem_singleton.mpr fun (h : x = t) ↦ htI (h ▸ hx)⟩
        have hle := hb.sum_le_rk_of_subset hIsubD
        rw [delete_rk, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem htI] at hle
        exact hsum_eq.trans_le hle
    · have htot := hb.sum_ground_eq_rk
      rw [delete_E, delete_rk, Finset.sdiff_idem, Finset.sdiff_singleton_eq_erase] at htot
      rw [← Finset.add_sum_erase P.E _ ht, Function.update_self]
      have hsum_eq : ∑ x ∈ P.E.erase t, Function.update b t (P.minCoord t) x =
          ∑ x ∈ P.E.erase t, b x :=
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
      rw [hsum_eq, htot, minCoord_eq]
      omega
  · refine ⟨fun e he ↦ ?_, fun I hI ↦ ?_, ?_⟩
    · rw [delete_E, Finset.mem_sdiff, Finset.mem_singleton, not_and, not_not] at he
      by_cases het : e = t
      · exact het ▸ hbt
      · have h0 := hupd.apply_eq_zero_of_notMem fun h ↦ het (he h)
        rwa [Function.update_of_ne het] at h0
    · rw [delete_E, Finset.sdiff_singleton_eq_erase] at hI
      have htI : t ∉ I := fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl
      rw [delete_rk, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem htI]
      have hsum_eq : ∑ e ∈ I, b e = ∑ e ∈ I, Function.update b t (P.minCoord t) e :=
        Finset.sum_congr rfl fun e he ↦
          (Function.update_of_ne (fun (h : e = t) ↦ htI (h ▸ he)) _ _).symm
      exact hsum_eq.trans_le (hupd.sum_le_rk_of_subset (hI.trans (Finset.erase_subset t P.E)))
    · rw [delete_E, delete_rk, Finset.sdiff_idem, Finset.sdiff_singleton_eq_erase]
      have htot := hupd.sum_ground_eq_rk
      rw [← Finset.add_sum_erase P.E _ ht, Function.update_self] at htot
      have hsum_eq : ∑ e ∈ P.E.erase t, Function.update b t (P.minCoord t) e =
          ∑ e ∈ P.E.erase t, b e :=
        Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (Finset.mem_erase.mp he).1 _ _
      rw [hsum_eq, minCoord_eq] at htot
      omega

/-- Bases of `P.contract {t}` are the coordinate-zero projections of bases in the `maxCoord`
slice. -/
theorem isBase_contract_singleton_iff [DecidableEq α] {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) {b : α → ℤ} :
    (P.contract {t}).IsBase b ↔
      b t = 0 ∧ P.IsBase (Function.update b t (P.maxCoord t)) := by
  have hcon : P.contract {t} = -((-P).delete {t}) := by rw [neg_delete, neg_neg]
  rw [hcon, isBase_neg_iff, isBase_delete_singleton_iff (show t ∈ (-P).E from ht),
    neg_minCoord P ht]
  have hupd : Function.update (-b) t (-P.maxCoord t) =
      -Function.update b t (P.maxCoord t) := by
    ext x; by_cases hx : x = t <;> simp [hx]
  rw [hupd, isBase_neg_iff, neg_neg]
  simp

/-- Projected coordinate slices commute with disjoint single-element deletions. -/
theorem slice_delete_singleton (P : BasePolymatroid α) {s t : α}
    (htD : t ∈ (P.delete {s}).E) (ht : t ∈ P.E) {j : ℤ}
    (hjD : j ∈ (P.delete {s}).coordRange t) (hjP : j ∈ P.coordRange t) :
    (P.delete {s}).eraseSlice htD hjD = (P.eraseSlice ht hjP).delete {s} := by
  classical
  have hst : s ≠ t := fun h ↦ by
    subst h
    rw [delete_E] at htD
    exact (Finset.mem_sdiff.mp htD).2 (Finset.mem_singleton_self s)
  refine ext (by simp [Finset.erase_right_comm, Finset.sdiff_singleton_eq_erase]) fun I hI ↦ ?_
  rw [eraseSlice_E] at hI
  have htI : t ∉ I := fun h ↦ (Finset.mem_erase.mp (hI h)).1 rfl
  have hsI : s ∉ I := fun h ↦ by
    have hm := (Finset.mem_erase.mp (hI h)).2
    rw [delete_E] at hm
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self s)
  have hsIns : s ∉ insert t I := fun h ↦ by
    rcases Finset.mem_insert.mp h with rfl | hsI'
    · exact hst rfl
    · exact hsI hsI'
  have hIE : I ⊆ P.E.erase t := fun x hx ↦ by
    obtain ⟨hxt, hxD⟩ := Finset.mem_erase.mp (hI hx)
    rw [delete_E] at hxD
    exact Finset.mem_erase.mpr ⟨hxt, (Finset.mem_sdiff.mp hxD).1⟩
  rw [eraseSlice_rk_of_subset (P.delete {s}) htD hjD hI, delete_rk, delete_rk, delete_rk]
  simp only [Finset.sdiff_singleton_eq_erase]
  rw [Finset.erase_eq_of_notMem hsI, Finset.erase_eq_of_notMem hsIns,
    eraseSlice_rk_of_subset P ht hjP hIE]

end SlicesAndMinors

end BasePolymatroid

/-! ### 3. Bridges to Classical `Polymatroid` and `Matroid` -/

namespace Polymatroid

/-- Canonical embedding of a classical nonnegative `Polymatroid α` (whose ground set `P.E : Set α`
is finite by `P.finite_ground`) into `BasePolymatroid α`. -/
noncomputable def toBasePolymatroid {α : Type*} (P : Polymatroid α) : BasePolymatroid α :=
  BasePolymatroid.ofClassicalRank P.finite_ground.toFinset (fun I ↦ (P.rk (I : Set α) : ℤ))
    (by simp)
    fun X Y I U _ _ hI hU ↦ by
      classical
      obtain rfl : I = X ∩ Y := by ext e; simp [hI]
      obtain rfl : U = X ∪ Y := by ext e; simp [hU]
      simpa only [Finset.coe_inter, Finset.coe_union, ← Nat.cast_add, Nat.cast_le] using
        P.rk_submod (X : Set α) (Y : Set α)

/-- Ground set of `P.toBasePolymatroid`. -/
@[simp, grind =] theorem toBasePolymatroid_E {α : Type*} (P : Polymatroid α) :
    P.toBasePolymatroid.E = P.finite_ground.toFinset := rfl

/-- Rank function of `P.toBasePolymatroid` on all `X : Finset α`. -/
@[simp, grind =] theorem toBasePolymatroid_rk {α : Type*} (P : Polymatroid α) (X : Finset α) :
    P.toBasePolymatroid.rk X = (P.rk (X : Set α) : ℤ) := by
  classical
  rw [toBasePolymatroid, BasePolymatroid.ofClassicalRank_rk, Finset.coe_inter,
    Set.Finite.coe_toFinset, P.rk_inter_ground]

/-- Every integer base of `P.toBasePolymatroid` has nonnegative coordinates. -/
theorem toBasePolymatroid_isBase_nonneg {α : Type*} {P : Polymatroid α} {a : α → ℤ}
    (ha : P.toBasePolymatroid.IsBase a) (e : α) : 0 ≤ a e := by
  by_cases he : e ∈ P.toBasePolymatroid.E
  · have hmin := ha.minCoord_le he
    classical
    rw [BasePolymatroid.minCoord_eq, toBasePolymatroid_rk, toBasePolymatroid_rk,
      toBasePolymatroid_E] at hmin
    have hmono : P.rk ((P.finite_ground.toFinset.erase e : Finset α) : Set α) ≤
        P.rk (P.finite_ground.toFinset : Set α) :=
      P.rk_mono (Finset.coe_subset.mpr (Finset.erase_subset e _))
    omega
  · simp [ha.apply_eq_zero_of_notMem he]

/-- Deletion commutes with `Polymatroid.toBasePolymatroid`. -/
@[simp] theorem toBasePolymatroid_delete {α : Type*} (P : Polymatroid α) (D : Finset α) :
    (P.delete (D : Set α)).toBasePolymatroid = P.toBasePolymatroid.delete D := by
  classical
  refine BasePolymatroid.ext (by ext e; simp) fun I _ ↦ ?_
  rw [toBasePolymatroid_rk, BasePolymatroid.delete_rk, toBasePolymatroid_rk,
    Polymatroid.delete_rk_eq_sdiff, Finset.coe_sdiff]

/-- Contraction commutes with `Polymatroid.toBasePolymatroid`. -/
@[simp] theorem toBasePolymatroid_contract {α : Type*} (P : Polymatroid α) (C : Finset α) :
    (P.contract (C : Set α)).toBasePolymatroid = P.toBasePolymatroid.contract C := by
  classical
  refine BasePolymatroid.ext (by ext e; simp) fun I _ ↦ ?_
  rw [toBasePolymatroid_rk, BasePolymatroid.contract_rk, toBasePolymatroid_rk,
    toBasePolymatroid_rk, Polymatroid.contract_rk, ← Finset.coe_union]
  have hmono : P.rk (C : Set α) ≤ P.rk ((I ∪ C : Finset α) : Set α) :=
    P.rk_mono (by simp)
  omega

/-- The canonical embedding `Polymatroid.toBasePolymatroid` is injective. -/
theorem toBasePolymatroid_injective {α : Type*} :
    Function.Injective (@Polymatroid.toBasePolymatroid α) := fun P₁ P₂ h ↦ by
  refine Polymatroid.ext ?_ fun X hX ↦ ?_
  · ext e
    simpa only [toBasePolymatroid_E, Set.Finite.mem_toFinset] using
      Finset.ext_iff.mp (congrArg BasePolymatroid.E h) e
  · have hXfin : X.Finite := P₁.finite_ground.subset hX
    have hrk := congrArg (fun Q : BasePolymatroid α ↦ Q.rk hXfin.toFinset) h
    simpa only [toBasePolymatroid_rk, Set.Finite.coe_toFinset, Nat.cast_inj] using hrk

/-- Two classical polymatroids on the same ground set with the same integer bases are equal. -/
theorem eq_of_toBasePolymatroid_basesFinset_eq {α : Type*} {P₁ P₂ : Polymatroid α}
    (hE : P₁.E = P₂.E)
    (hB : P₁.toBasePolymatroid.basesFinset = P₂.toBasePolymatroid.basesFinset) : P₁ = P₂ :=
  toBasePolymatroid_injective <| BasePolymatroid.ext_basesFinset (by ext e; simp [hE]) hB

end Polymatroid

namespace Matroid

/-- Canonical embedding of a finite `Matroid α` into `BasePolymatroid α` via
`Polymatroid.ofMatroid`. -/
noncomputable def toBasePolymatroid {α : Type*} (M : Matroid α) [M.Finite] : BasePolymatroid α :=
  (Polymatroid.ofMatroid M).toBasePolymatroid

/-- Definitional unfolding of `Matroid.toBasePolymatroid`. -/
theorem toBasePolymatroid_def {α : Type*} (M : Matroid α) [M.Finite] :
    M.toBasePolymatroid = (Polymatroid.ofMatroid M).toBasePolymatroid := rfl

/-- Ground set of `M.toBasePolymatroid`. -/
@[simp, grind =] theorem toBasePolymatroid_E {α : Type*} (M : Matroid α) [M.Finite] :
    M.toBasePolymatroid.E = M.ground_finite.toFinset := rfl

/-- Rank function of `M.toBasePolymatroid`. -/
@[simp, grind =] theorem toBasePolymatroid_rk {α : Type*} (M : Matroid α) [M.Finite]
    (X : Finset α) : M.toBasePolymatroid.rk X = (M.rk (X : Set α) : ℤ) := by
  rw [toBasePolymatroid, Polymatroid.toBasePolymatroid_rk, Polymatroid.ofMatroid_rk]

/-- Finite matroids are uniquely determined by their base polymatroids `M.toBasePolymatroid`. -/
theorem eq_of_toBasePolymatroid_eq {α : Type*} {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (h : M₁.toBasePolymatroid = M₂.toBasePolymatroid) : M₁ = M₂ := by
  have hof : Polymatroid.ofMatroid M₁ = Polymatroid.ofMatroid M₂ :=
    Polymatroid.toBasePolymatroid_injective h
  have hto : ∀ {P₁ P₂ : Polymatroid α} (h₁ : P₁.IsKPolymatroid 1) (h₂ : P₂.IsKPolymatroid 1),
      P₁ = P₂ → P₁.toMatroid h₁ = P₂.toMatroid h₂ := by rintro P _ _ _ rfl; rfl
  rw [← Polymatroid.toMatroid_ofMatroid M₁, ← Polymatroid.toMatroid_ofMatroid M₂]
  exact hto _ _ hof

/-- Integer bases of `M.toBasePolymatroid` are precisely `{0, 1}`-indicator vectors of matroid bases
`B : Finset α` of `M`. -/
theorem isBase_toBasePolymatroid_iff {α : Type*} [DecidableEq α] (M : Matroid α) [M.Finite]
    {a : α → ℤ} :
    M.toBasePolymatroid.IsBase a ↔
      ∃ B : Finset α, M.IsBase (B : Set α) ∧ a = fun e ↦ if e ∈ B then 1 else 0 := by
  refine ⟨fun ha ↦ ?_, fun ⟨B, hB, ha_eq⟩ ↦ ?_⟩
  · have h01 : ∀ e, a e = 0 ∨ a e = 1 := fun e ↦ by
      have h0 : 0 ≤ a e := Polymatroid.toBasePolymatroid_isBase_nonneg ha e
      have h1 : a e ≤ 1 := by
        have hle := ha.le_maxCoord e
        rw [BasePolymatroid.maxCoord_def, toBasePolymatroid_rk, Finset.coe_singleton] at hle
        have hrk1 : M.rk ({e} : Set α) ≤ 1 := by
          simpa using M.rk_le_ncard (Set.finite_singleton e)
        omega
      omega
    let B : Finset α := M.toBasePolymatroid.E.filter (fun e ↦ a e = 1)
    have ha_eq : a = fun e ↦ if e ∈ B then 1 else 0 := by
      ext e
      by_cases heE : e ∈ M.toBasePolymatroid.E
      · rcases h01 e with h0 | h1
        · have hnot : e ∉ B := fun hm ↦ by have := (Finset.mem_filter.mp hm).2; omega
          simp [h0, hnot]
        · have hmem : e ∈ B := Finset.mem_filter.mpr ⟨heE, h1⟩
          simp [h1, hmem]
      · have h0 := ha.apply_eq_zero_of_notMem heE
        have hnot : e ∉ B := fun hm ↦ heE (Finset.mem_filter.mp hm).1
        simp [h0, hnot]
    have hBE : (B : Set α) ⊆ M.E := by
      intro e heB
      have he := (Finset.mem_filter.mp heB).1
      rwa [toBasePolymatroid_E, Set.Finite.mem_toFinset] at he
    have hBE_fin : B ⊆ M.ground_finite.toFinset := Finset.filter_subset _ _
    have hflt_B : M.ground_finite.toFinset.filter (· ∈ B) = B := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, heB⟩ ↦ heB, fun heB ↦ ⟨hBE_fin heB, heB⟩⟩
    have hsum_ind : ∀ S : Finset α,
        (∑ e ∈ S, if e ∈ B then (1 : ℤ) else 0) = (S.filter (· ∈ B)).card := fun S ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have hcard_le : ∀ I ⊆ B, I.card ≤ M.rk (I : Set α) := fun I hIB ↦ by
      have hle := ha.sum_le_rk I
      rw [toBasePolymatroid_rk, ha_eq, hsum_ind I,
        Finset.filter_eq_self.mpr fun e he ↦ hIB he] at hle
      exact Nat.cast_le.mp hle
    have hB_rk : B.card = M.rk (B : Set α) :=
      le_antisymm (hcard_le B Finset.Subset.rfl)
        ((M.rk_le_ncard B.finite_toSet).trans_eq (Set.ncard_coe_finset B))
    have hBindep : M.Indep (B : Set α) := by
      rw [indep_iff_eRk_eq_encard_of_finite B.finite_toSet, ← M.cast_rk_eq
        (M.isRkFinite_of_finite B.finite_toSet), Set.encard_coe_eq_coe_finsetCard,
        Nat.cast_inj, hB_rk]
    have hBtot : B.card = M.rk M.E := by
      have htot := ha.sum_ground_eq_rk
      rw [toBasePolymatroid_rk, toBasePolymatroid_E, Set.Finite.coe_toFinset, ha_eq,
        hsum_ind, hflt_B] at htot
      exact Nat.cast_injective htot
    have hBase : M.IsBase (B : Set α) :=
      hBindep.isBase_of_eRk_ge B.finite_toSet (by
        rw [hBindep.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, hBtot,
          M.cast_rk_eq (M.isRkFinite_set M.E), M.eRk_ground])
    exact ⟨B, hBase, ha_eq⟩
  · subst ha_eq
    have hsum_ind : ∀ S : Finset α,
        (∑ e ∈ S, if e ∈ B then (1 : ℤ) else 0) = (S.filter (· ∈ B)).card := fun S ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have hBE : B ⊆ M.toBasePolymatroid.E := fun e heB ↦ by
      rw [toBasePolymatroid_E, Set.Finite.mem_toFinset]
      exact hB.subset_ground heB
    have hflt_B : M.ground_finite.toFinset.filter (· ∈ B) = B := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, heB⟩ ↦ heB, fun heB ↦ ⟨hBE heB, heB⟩⟩
    refine ⟨fun e he ↦ ite_eq_right_iff.mpr fun heB ↦ (he (hBE heB)).elim, fun I _ ↦ ?_, ?_⟩
    · rw [toBasePolymatroid_rk, hsum_ind I]
      have hsub : I.filter (· ∈ B) = I ∩ B := by ext e; simp
      rw [hsub]
      have hInd : M.Indep ((I ∩ B : Finset α) : Set α) :=
        hB.indep.subset (by simp)
      have hrk : M.rk ((I ∩ B : Finset α) : Set α) = (I ∩ B).card :=
        hInd.rk_eq_ncard.trans (Set.ncard_coe_finset _)
      have hmono : M.rk ((I ∩ B : Finset α) : Set α) ≤ M.rk (I : Set α) :=
        M.rk_mono (by simp)
      omega
    · rw [toBasePolymatroid_rk, toBasePolymatroid_E, Set.Finite.coe_toFinset, hsum_ind,
        hflt_B]
      have hrk : M.rk M.E = B.card :=
        hB.isBasis_ground.rk_eq_ncard.trans (Set.ncard_coe_finset B)
      omega

end Matroid

namespace BasePolymatroid

/-! ### 4. Separating Witnesses for Minors and Slices -/

section Witnesses
variable {α : Type*}

/-- Positive and negative witnesses on `[Nontrivial α]` for `IsMinor`: a proper deletion minor on a
two-element ground set, together with a non-minor witness (`¬ P.IsMinor (empty α)`). -/
theorem exists_proper_isMinor_and_non_isMinor [Nontrivial α] :
    ∃ P Q : BasePolymatroid α,
      Q.IsMinor P ∧ Q ≠ P ∧ ¬ P.IsMinor (empty α) := by
  obtain ⟨x, y, _⟩ := exists_pair_ne α
  classical
  let P := uniformTop ({x, y} : Finset α) 1 zero_le_one
  let Q := P.delete {y}
  refine ⟨P, Q, ⟨∅, {y}, Finset.empty_subset _, by simp [P], disjoint_bot_left, by simp [Q]⟩,
    fun hQP ↦ ?_, ?_⟩
  · have hE : Q.E = P.E := congrArg E hQP
    change (P.delete {y}).E = P.E at hE
    rw [delete_E] at hE
    have hy : y ∈ P.E := by simp [P]
    rw [← hE] at hy
    simp at hy
  · rintro ⟨C, D, hC, hD, _, hEq⟩
    have hC0 : C = ∅ := Finset.subset_empty.mp hC
    have hD0 : D = ∅ := Finset.subset_empty.mp hD
    subst hC0; subst hD0
    have hE := congrArg E hEq
    simp [P] at hE

end Witnesses

end BasePolymatroid

