module

public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Combinatorics.Polymatroid.Slice
public import PaperLib.Combinatorics.Polymatroid.Tutte
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FieldSimp

/-!
# Slice Deletion–Contraction and Matroid Specialization of Polymatroid Tutte Polynomials

This module establishes the coordinate-slice deletion–contraction recurrences for the order-free
polymatroid Tutte polynomial `BasePolymatroid.tuttePoly`, interior polynomial
`BasePolymatroid.interiorPoly`, and exterior polynomial `BasePolymatroid.exteriorPoly` on signed
integer base polymatroids `BasePolymatroid α`, together with the rational-function, polynomial,
Laurent-polynomial, and coefficient specializations recovering the classical matroid Tutte
polynomial `Matroid.tuttePoly` along `Matroid.toBasePolymatroid`.

## Main declarations
* **Coordinate-slice helpers and degenerate deletion–contraction**:
  `BasePolymatroid.minCoord_mem_coordRange`, `BasePolymatroid.maxCoord_mem_coordRange`,
  `BasePolymatroid.mem_coordRange_of_mem_Ioo`, `BasePolymatroid.mem_coordRange_of_mem_Ioc`,
  `BasePolymatroid.mem_coordRange_of_mem_Ico`, `BasePolymatroid.slice_rk_singleton`,
  `BasePolymatroid.slice_minCoord_self`, `BasePolymatroid.slice_maxCoord_self`,
  `BasePolymatroid.eraseSlice_eq_slice_delete`, `BasePolymatroid.isBase_eraseSlice_iff`,
  `BasePolymatroid.delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord`,
  `BasePolymatroid.tuttePoly_eq_mul_eraseSlice_of_maxCoord_eq_minCoord`,
  `BasePolymatroid.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord`,
  `BasePolymatroid.tuttePoly_eq_mul_contract_of_maxCoord_eq_minCoord`,
  `BasePolymatroid.interiorPoly_eq_delete_of_maxCoord_eq_minCoord`,
  `BasePolymatroid.interiorPoly_eq_contract_of_maxCoord_eq_minCoord`,
  `BasePolymatroid.exteriorPoly_eq_delete_of_maxCoord_eq_minCoord`,
  `BasePolymatroid.exteriorPoly_eq_contract_of_maxCoord_eq_minCoord`.
* **Slice identities, non-degenerate deletion–contraction, and unconditional recurrences**:
  `BasePolymatroid.slice_tuttePoly`, `BasePolymatroid.slice_interiorPoly`,
  `BasePolymatroid.slice_exteriorPoly`, `BasePolymatroid.slice_minCoord_tuttePoly`,
  `BasePolymatroid.slice_maxCoord_tuttePoly`, `BasePolymatroid.slice_minCoord_interiorPoly`,
  `BasePolymatroid.slice_maxCoord_interiorPoly`, `BasePolymatroid.slice_minCoord_exteriorPoly`,
  `BasePolymatroid.slice_maxCoord_exteriorPoly`,
  `BasePolymatroid.tuttePoly_eq_of_minCoord_lt_maxCoord`,
  `BasePolymatroid.tuttePoly_eq_of_maxCoord_sub_minCoord_eq_one`,
  `BasePolymatroid.interiorPoly_eq_of_minCoord_lt_maxCoord`,
  `BasePolymatroid.interiorPoly_eq_of_maxCoord_sub_minCoord_eq_one`,
  `BasePolymatroid.exteriorPoly_eq_of_minCoord_lt_maxCoord`,
  `BasePolymatroid.exteriorPoly_eq_of_maxCoord_sub_minCoord_eq_one`,
  `BasePolymatroid.interiorPoly_eq_delete_add_sum`,
  `BasePolymatroid.exteriorPoly_eq_contract_add_sum`.
* **Matroid Tutte polynomial specialization**:
  `Matroid.toBasePolymatroid_delete`, `Matroid.toBasePolymatroid_deleteElem`,
  `Matroid.toBasePolymatroid_contract`, `Matroid.toBasePolymatroid_contractElem`,
  `Matroid.dual_toBasePolymatroid`, `Matroid.dual_toBasePolymatroid_interiorPoly`,
  `Matroid.dual_toBasePolymatroid_exteriorPoly`,
  `Matroid.aeval_tuttePoly_eq_toBasePolymatroid`,
  `Matroid.tuttePoly_fractionRing_denoms_ne_zero`,
  `Matroid.tuttePoly_eq_toBasePolymatroid_tuttePoly`,
  `Matroid.tuttePoly_fractionRing_rat_denoms_ne_zero`,
  `Matroid.tuttePoly_eq_toBasePolymatroid_tuttePoly_rat`,
  `Matroid.X_pow_rank_mul_aeval_one_X_tuttePoly`,
  `Matroid.X_pow_corank_mul_aeval_X_one_tuttePoly`,
  `Matroid.toLaurent_exteriorPoly_toBasePolymatroid`,
  `Matroid.toLaurent_interiorPoly_toBasePolymatroid`,
  `Matroid.toLaurent_aeval_one_X_tuttePoly_apply`,
  `Matroid.toLaurent_aeval_X_one_tuttePoly_apply`,
  `Matroid.coeff_aeval_one_X_tuttePoly_eq_coeff_exteriorPoly`,
  `Matroid.coeff_aeval_X_one_tuttePoly_eq_coeff_interiorPoly`,
  `Matroid.natDegree_exteriorPoly_toBasePolymatroid_le`,
  `Matroid.natDegree_interiorPoly_toBasePolymatroid_le`.

## References

* Xiaxia Guan, Xian'an Jin, Tamás Kálmán, *A deletion-contraction formula and monotonicity
  properties for the polymatroid Tutte polynomial*, arXiv:2309.13639 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

/-! ### 1. Slice Deletion–Contraction Formulas -/

namespace BasePolymatroid

section TopAtOrder

@[instance_reducible]
private noncomputable def baseOrder (γ : Type*) : LinearOrder γ :=
  @linearOrderOfSTO γ WellOrderingRel inferInstance (Classical.decRel _)

private noncomputable def topAtEmbed {α : Type*} (t x : α) : WithTop α :=
  @ite _ (x = t) (Classical.dec _) ⊤ (WithTop.some x)

private lemma topAtEmbed_injective {α : Type*} (t : α) :
    Function.Injective (topAtEmbed t) := fun x y h ↦ by
  classical
  have hx_eq : ∀ z, topAtEmbed t z = if z = t then (⊤ : WithTop α) else (z : WithTop α) :=
    fun z ↦ by dsimp [topAtEmbed]
  rw [hx_eq x, hx_eq y] at h
  by_cases hx : x = t <;> by_cases hy : y = t
  · exact hx.trans hy.symm
  · simp [hx, hy] at h
  · simp [hx, hy] at h
  · simpa [hx, hy] using h

@[instance_reducible]
private noncomputable def topAtOrder (α : Type*) (t : α) : LinearOrder α :=
  @LinearOrder.lift' α (WithTop α) (@WithTop.linearOrder α (baseOrder α))
    (topAtEmbed t) (topAtEmbed_injective t)

private lemma topAtOrder_lt_top_iff {α : Type*} (t x : α) :
    @LT.lt α (topAtOrder α t).toLT x t ↔ x ≠ t := by
  classical
  let _ : LinearOrder α := baseOrder α
  change (topAtEmbed t x : WithTop α) < topAtEmbed t t ↔ _
  have h1 : topAtEmbed t t = ⊤ := by simp [topAtEmbed]
  rw [h1]
  by_cases hxt : x = t
  · subst hxt; simp [h1]
  · have h2 : topAtEmbed t x = (x : WithTop α) := by simp [topAtEmbed, hxt]
    rw [h2]; simp [hxt, WithTop.coe_lt_top]

private lemma topAtOrder_ne_of_lt {α : Type*} {t x y : α}
    (h : @LT.lt α (topAtOrder α t).toLT x y) : x ≠ t := fun hxt ↦ by
  subst hxt
  let _ : LinearOrder α := baseOrder α
  change (topAtEmbed x x : WithTop α) < topAtEmbed x y at h
  have h1 : topAtEmbed x x = ⊤ := by simp [topAtEmbed]
  rw [h1] at h
  exact not_top_lt h

end TopAtOrder

section SliceDeletionContraction
variable {α : Type*}

/-- For every `t ∈ P.E`, the lower coordinate bound `P.minCoord t` belongs to `P.coordRange t`. -/
theorem minCoord_mem_coordRange (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    P.minCoord t ∈ P.coordRange t :=
  mem_coordRange_iff.mpr ⟨le_rfl, P.minCoord_le_maxCoord ht⟩

/-- For every `t ∈ P.E`, the upper coordinate bound `P.maxCoord t` belongs to `P.coordRange t`. -/
theorem maxCoord_mem_coordRange (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    P.maxCoord t ∈ P.coordRange t :=
  mem_coordRange_iff.mpr ⟨P.minCoord_le_maxCoord ht, le_rfl⟩

/-- Every open-interval integer coordinate `j ∈ Finset.Ioo (P.minCoord t) (P.maxCoord t)` belongs
to `P.coordRange t`. -/
theorem mem_coordRange_of_mem_Ioo (P : BasePolymatroid α) {t : α} {j : ℤ}
    (hj : j ∈ Finset.Ioo (P.minCoord t) (P.maxCoord t)) : j ∈ P.coordRange t := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hj
  exact mem_coordRange_iff.mpr ⟨h1.le, h2.le⟩

/-- Every half-open integer coordinate `j ∈ Finset.Ioc (P.minCoord t) (P.maxCoord t)` belongs to
`P.coordRange t`. -/
theorem mem_coordRange_of_mem_Ioc (P : BasePolymatroid α) {t : α} {j : ℤ}
    (hj : j ∈ Finset.Ioc (P.minCoord t) (P.maxCoord t)) : j ∈ P.coordRange t := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hj
  exact mem_coordRange_iff.mpr ⟨h1.le, h2⟩

/-- Every half-open integer coordinate `j ∈ Finset.Ico (P.minCoord t) (P.maxCoord t)` belongs to
`P.coordRange t`. -/
theorem mem_coordRange_of_mem_Ico (P : BasePolymatroid α) {t : α} {j : ℤ}
    (hj : j ∈ Finset.Ico (P.minCoord t) (P.maxCoord t)) : j ∈ P.coordRange t := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
  exact mem_coordRange_iff.mpr ⟨h1, h2.le⟩

/-- Singleton rank at `t` of the coordinate slice `P.slice ht hj` equals `j`. -/
@[simp, grind =] theorem slice_rk_singleton (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) : (P.slice ht hj).rk {t} = j := by
  rw [slice_rk_of_subset P ht hj (Finset.singleton_subset_iff.mpr ht)]
  refine le_antisymm (Finset.sup'_le _ _ fun a ha ↦ ?_) ?_
  · rw [Finset.sum_singleton, (Finset.mem_filter.mp ha).2]
  · obtain ⟨a, ha, hat⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange ht j).mpr hj
    have haS : a ∈ P.basesFinset.filter (fun x ↦ x t = j) := Finset.mem_filter.mpr ⟨ha, hat⟩
    exact (by simp [hat] : j ≤ ∑ e ∈ ({t} : Finset α), a e).trans
      (Finset.le_sup' (fun x : α → ℤ ↦ ∑ e ∈ ({t} : Finset α), x e) haS)

/-- Lower coordinate bound at `t` of the coordinate slice `P.slice ht hj` equals `j`. -/
theorem slice_minCoord_self (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) : (P.slice ht hj).minCoord t = j := by
  have ht' : t ∈ (P.slice ht hj).E := by rwa [slice_E]
  obtain ⟨a₀, ha₀B, ha₀t⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange ht j).mpr hj
  have ha₀P : P.IsBase a₀ := mem_basesFinset_iff.mp ha₀B
  have ha₀S : (P.slice ht hj).IsBase a₀ := (isBase_slice_iff ht hj).mpr ⟨ha₀P, ha₀t⟩
  obtain ⟨a₁, ha₁B, ha₁t⟩ := ((P.slice ht hj).exists_isBase_apply_eq_iff_mem_coordRange ht'
    ((P.slice ht hj).minCoord t)).mpr ((P.slice ht hj).minCoord_mem_coordRange ht')
  have ha₁S : (P.slice ht hj).IsBase a₁ := mem_basesFinset_iff.mp ha₁B
  have ha₁j : a₁ t = j := ((isBase_slice_iff ht hj).mp ha₁S).2
  have hle := ha₀S.minCoord_le ht'
  omega

/-- Upper coordinate bound at `t` of the coordinate slice `P.slice ht hj` equals `j`. -/
theorem slice_maxCoord_self (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) : (P.slice ht hj).maxCoord t = j := by
  rw [maxCoord_def, slice_rk_singleton]

/-- The projected slice `P.eraseSlice ht hj` equals the deletion `(P.slice ht hj).delete {t}`. -/
theorem eraseSlice_eq_slice_delete (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) : P.eraseSlice ht hj = (P.slice ht hj).delete {t} := rfl

/-- Base characterization for the projected coordinate slice `P.eraseSlice ht hj`. -/
@[simp, grind =] theorem isBase_eraseSlice_iff [DecidableEq α] {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) {j : ℤ} (hj : j ∈ P.coordRange t) {b : α → ℤ} :
    (P.eraseSlice ht hj).IsBase b ↔ b t = 0 ∧ P.IsBase (Function.update b t j) := by
  have ht' : t ∈ (P.slice ht hj).E := by rwa [slice_E]
  rw [eraseSlice_eq_slice_delete P ht hj, isBase_delete_singleton_iff ht', slice_minCoord_self,
    isBase_slice_iff ht hj, Function.update_self]
  tauto

/-- When `P.maxCoord t = P.minCoord t`, single-element deletion and contraction at `t` coincide. -/
theorem delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord {P : BasePolymatroid α}
    {t : α} (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.delete {t} = P.contract {t} := by
  rw [← eraseSlice_minCoord_eq_delete P ht, ← eraseSlice_maxCoord_eq_contract P ht]
  congr 1
  exact hdeg.symm

private lemma elemStep_update_of_ne [DecidableEq α] (b : α → ℤ) {t : α} (j : ℤ) {u v : α}
    (hut : u ≠ t) (hvt : v ≠ t) :
    elemStep (Function.update b t j) u v = Function.update (elemStep b u v) t j := by
  ext x
  rcases eq_or_ne x t with rfl | hxt
  · simp [elemStep_apply, hut.symm, hvt.symm]
  · simp [elemStep_apply, hxt]

private lemma eraseSlice_act_iff [DecidableEq α] {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) {a : α → ℤ} (hat : a t = j) {k : α}
    (hkt : k ≠ t) :
    (@IsInternallyActive α (topAtOrder α t) P a k ↔
      @IsInternallyActive α (topAtOrder α t) (P.eraseSlice ht hj) (Function.update a t 0) k) ∧
    (@IsExternallyActive α (topAtOrder α t) P a k ↔
      @IsExternallyActive α (topAtOrder α t) (P.eraseSlice ht hj) (Function.update a t 0) k) := by
  let l := topAtOrder α t
  let b := Function.update a t 0
  have hbj : Function.update b t j = a := by
    ext x
    rcases eq_or_ne x t with rfl | hxt
    · simp [b, hat]
    · simp [b, hxt]
  have step_iff {u v : α} (hut : u ≠ t) (hvt : v ≠ t) :
      P.IsBase (elemStep a u v) ↔ (P.eraseSlice ht hj).IsBase (elemStep b u v) := by
    have hb0 : b t = 0 := Function.update_self t 0 a
    simp only [isBase_eraseSlice_iff ht hj, elemStep_apply_of_ne b hut.symm hvt.symm, hb0,
      true_and, ← elemStep_update_of_ne b j hut hvt, hbj]
  have mem_iff {x : α} (hxt : x ≠ t) : x ∈ P.E ↔ x ∈ (P.eraseSlice ht hj).E := by
    rw [eraseSlice_E, Finset.mem_erase, and_iff_right hxt]
  refine ⟨?_, ?_⟩
  · rw [@isInternallyActive_iff α l, @isInternallyActive_iff α l, ← mem_iff hkt]
    refine and_congr_right fun _ ↦ ⟨fun h u huE hlt ↦ ?_, fun h u huE hlt ↦ ?_⟩
    · have hut : u ≠ t := topAtOrder_ne_of_lt hlt
      exact (step_iff hkt hut).not.mp (h u ((mem_iff hut).mpr huE) hlt)
    · have hut : u ≠ t := topAtOrder_ne_of_lt hlt
      exact (step_iff hkt hut).not.mpr (h u ((mem_iff hut).mp huE) hlt)
  · rw [@isExternallyActive_iff α l, @isExternallyActive_iff α l, ← mem_iff hkt]
    refine and_congr_right fun _ ↦ ⟨fun h u huE hlt ↦ ?_, fun h u huE hlt ↦ ?_⟩
    · have hut : u ≠ t := topAtOrder_ne_of_lt hlt
      exact (step_iff hut hkt).not.mp (h u ((mem_iff hut).mpr huE) hlt)
    · have hut : u ≠ t := topAtOrder_ne_of_lt hlt
      exact (step_iff hut hkt).not.mpr (h u ((mem_iff hut).mp huE) hlt)

private lemma erase_actFinsets_eq [DecidableEq α] {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E)
    {j : ℤ} (hj : j ∈ P.coordRange t) {a : α → ℤ} (hat : a t = j) :
    (@intActFinset α (topAtOrder α t) P a).erase t =
      @intActFinset α (topAtOrder α t) (P.eraseSlice ht hj) (Function.update a t 0) ∧
    (@extActFinset α (topAtOrder α t) P a).erase t =
      @extActFinset α (topAtOrder α t) (P.eraseSlice ht hj) (Function.update a t 0) := by
  let l := topAtOrder α t
  have ht_not : t ∉ (P.eraseSlice ht hj).E := by
    rw [eraseSlice_E]; exact Finset.notMem_erase t P.E
  refine ⟨Finset.ext fun k ↦ ?_, Finset.ext fun k ↦ ?_⟩
  · rcases eq_or_ne k t with rfl | hkt
    · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]
      exact fun h ↦ ht_not ((@intActFinset_subset_E α l (P.eraseSlice ht hj) _) h)
    · rw [Finset.mem_erase, and_iff_right hkt, @mem_intActFinset_iff α l, @mem_intActFinset_iff α l]
      exact (eraseSlice_act_iff ht hj hat hkt).1
  · rcases eq_or_ne k t with rfl | hkt
    · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]
      exact fun h ↦ ht_not ((@extActFinset_subset_E α l (P.eraseSlice ht hj) _) h)
    · rw [Finset.mem_erase, and_iff_right hkt, @mem_extActFinset_iff α l, @mem_extActFinset_iff α l]
      exact (eraseSlice_act_iff ht hj hat hkt).2

private lemma sum_slice_eq_sum_eraseSlice [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ} (hj : j ∈ P.coordRange t)
    (f : (α → ℤ) → M) (g : (α → ℤ) → M)
    (hfg : ∀ a ∈ (P.slice ht hj).basesFinset, f a = g (Function.update a t 0)) :
    ∑ a ∈ (P.slice ht hj).basesFinset, f a = ∑ b ∈ (P.eraseSlice ht hj).basesFinset, g b := by
  refine Finset.sum_bij (fun a _ ↦ Function.update a t 0)
    (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun b hb ↦ ?_) hfg
  · have haS : (P.slice ht hj).IsBase a := mem_basesFinset_iff.mp ha
    obtain ⟨haP, hat⟩ := (isBase_slice_iff ht hj).mp haS
    refine mem_basesFinset_iff.mpr
      ((isBase_eraseSlice_iff ht hj).mpr ⟨Function.update_self t 0 a, ?_⟩)
    convert haP using 1
    ext x
    rcases eq_or_ne x t with rfl | hxt
    · simp [hat]
    · simp [hxt]
  · have haS₁ : (P.slice ht hj).IsBase a₁ := mem_basesFinset_iff.mp ha₁
    have haS₂ : (P.slice ht hj).IsBase a₂ := mem_basesFinset_iff.mp ha₂
    obtain ⟨_, hat₁⟩ := (isBase_slice_iff ht hj).mp haS₁
    obtain ⟨_, hat₂⟩ := (isBase_slice_iff ht hj).mp haS₂
    ext x
    rcases eq_or_ne x t with rfl | hxt
    · omega
    · simpa [Function.update_apply, hxt] using congrFun h x
  · have hbE : (P.eraseSlice ht hj).IsBase b := mem_basesFinset_iff.mp hb
    obtain ⟨hbt, hbP⟩ := (isBase_eraseSlice_iff ht hj).mp hbE
    refine ⟨Function.update b t j, mem_basesFinset_iff.mpr
      ((isBase_slice_iff ht hj).mpr ⟨hbP, Function.update_self t j b⟩), ?_⟩
    ext x
    rcases eq_or_ne x t with rfl | hxt
    · simp [hbt]
    · simp [hxt]

private lemma tuttePoly_eq_mul_eraseSlice_of_mem_coordRange {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) {j : ℤ} (hj : j ∈ P.coordRange t) :
    P.tuttePoly =
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * (P.eraseSlice ht hj).tuttePoly := by
  classical
  have hjeq : j = P.minCoord t := by have := mem_coordRange_iff.mp hj; omega
  let l := topAtOrder α t
  have hslice_eq : (P.slice ht hj).basesFinset = P.basesFinset := Finset.ext fun a ↦ by
    rw [mem_basesFinset_iff, mem_basesFinset_iff, isBase_slice_iff ht hj]
    exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, by
      have := ha.minCoord_le ht; have := ha.le_maxCoord t; omega⟩⟩
  rw [@tuttePoly_eq_tuttePolyOrd α l P, @tuttePoly_eq_tuttePolyOrd α l (P.eraseSlice ht hj),
    @tuttePolyOrd_def α l, @tuttePolyOrd_def α l, ← hslice_eq, Finset.mul_sum]
  refine sum_slice_eq_sum_eraseSlice P ht hj _ _ fun a ha ↦ ?_
  have haS : (P.slice ht hj).IsBase a := mem_basesFinset_iff.mp ha
  obtain ⟨_, hat⟩ := (isBase_slice_iff ht hj).mp haS
  obtain ⟨hI_er, hE_er⟩ := erase_actFinsets_eq ht hj hat
  let b := Function.update a t 0
  have htI : t ∈ @intActFinset α l P a := by
    rw [@mem_intActFinset_iff α l, @isInternallyActive_iff α l]
    refine ⟨ht, fun u _ hlt hstep ↦ ?_⟩
    have hut : u ≠ t := topAtOrder_ne_of_lt hlt
    have := hstep.minCoord_le ht
    rw [elemStep_apply_left a hut.symm] at this; omega
  have htE : t ∈ @extActFinset α l P a := by
    rw [@mem_extActFinset_iff α l, @isExternallyActive_iff α l]
    refine ⟨ht, fun u _ hlt hstep ↦ ?_⟩
    have hut : u ≠ t := topAtOrder_ne_of_lt hlt
    have := hstep.le_maxCoord t
    rw [elemStep_apply_right a hut] at this; omega
  have ht_notI : t ∉ @intActFinset α l (P.eraseSlice ht hj) b := fun h ↦
    (Finset.notMem_erase t P.E)
      (eraseSlice_E P ht hj ▸ (@intActFinset_subset_E α l (P.eraseSlice ht hj) b) h)
  have hI_ins : @intActFinset α l P a = insert t (@intActFinset α l (P.eraseSlice ht hj) b) := by
    rw [← hI_er, Finset.insert_erase htI]
  have hE_ins : @extActFinset α l P a = insert t (@extActFinset α l (P.eraseSlice ht hj) b) := by
    rw [← hE_er, Finset.insert_erase htE]
  have hoi : @onlyIntAct α l P a = @onlyIntAct α l (P.eraseSlice ht hj) b := by
    rw [@onlyIntAct_def α l, @onlyIntAct_def α l, hI_ins, hE_ins]
    congr 1; ext x; by_cases hxt : x = t <;> simp [hxt]
  have hoe : @onlyExtAct α l P a = @onlyExtAct α l (P.eraseSlice ht hj) b := by
    rw [@onlyExtAct_def α l, @onlyExtAct_def α l, hI_ins, hE_ins]
    congr 1; ext x; by_cases hxt : x = t <;> simp [hxt]
  have hie : @bothAct α l P a = @bothAct α l (P.eraseSlice ht hj) b + 1 := by
    rw [@bothAct_def α l, @bothAct_def α l, hI_ins, hE_ins]
    have hins : insert t (@intActFinset α l (P.eraseSlice ht hj) b) ∩
        insert t (@extActFinset α l (P.eraseSlice ht hj) b) =
        insert t (@intActFinset α l (P.eraseSlice ht hj) b ∩
          @extActFinset α l (P.eraseSlice ht hj) b) := by
      ext x; by_cases hxt : x = t <;> simp [hxt]
    rw [hins, Finset.card_insert_of_notMem (by simp [ht_notI])]
  rw [@tutteTermOrd_def α l, @tutteTermOrd_def α l, hoi, hoe, hie, pow_succ]
  ring

/-- Degenerate projected-slice formula for `tuttePoly`: when `P.maxCoord t = P.minCoord t`,
`P.tuttePoly` equals `(X 0 + X 1 - 1)` times the Tutte polynomial of the projected slice at
`P.minCoord t`. -/
theorem tuttePoly_eq_mul_eraseSlice_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.tuttePoly =
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) *
        (P.eraseSlice ht (P.minCoord_mem_coordRange ht)).tuttePoly :=
  tuttePoly_eq_mul_eraseSlice_of_mem_coordRange ht hdeg (P.minCoord_mem_coordRange ht)

/-- Degenerate deletion formula for `tuttePoly`: when `P.maxCoord t = P.minCoord t`,
`P.tuttePoly = (X 0 + X 1 - 1) * (P.delete {t}).tuttePoly`. -/
theorem tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.tuttePoly = (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * (P.delete {t}).tuttePoly := by
  rw [← eraseSlice_minCoord_eq_delete P ht]
  exact tuttePoly_eq_mul_eraseSlice_of_maxCoord_eq_minCoord ht hdeg

/-- Degenerate contraction formula for `tuttePoly`: when `P.maxCoord t = P.minCoord t`,
`P.tuttePoly = (X 0 + X 1 - 1) * (P.contract {t}).tuttePoly`. -/
theorem tuttePoly_eq_mul_contract_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.tuttePoly = (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * (P.contract {t}).tuttePoly := by
  rw [← delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord ht hdeg]
  exact tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht hdeg

/-- Degenerate deletion formula for `interiorPoly`: when `P.maxCoord t = P.minCoord t`,
`P.interiorPoly = (P.delete {t}).interiorPoly`. -/
theorem interiorPoly_eq_delete_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.interiorPoly = (P.delete {t}).interiorPoly := by
  classical
  apply Polynomial.toLaurent_injective
  have hcard : (P.E.card : ℤ) = ((P.delete {t}).E.card : ℤ) + 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]
    have := Finset.card_pos.mpr ⟨t, ht⟩; omega
  rw [← toLaurent_interiorPoly, ← toLaurent_interiorPoly,
    tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht hdeg, map_mul]
  simp only [map_sub, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_one, add_sub_cancel_right]
  rw [← mul_assoc, ← LaurentPolynomial.T_add, hcard, add_neg_cancel_right]

/-- Degenerate contraction formula for `interiorPoly`: when `P.maxCoord t = P.minCoord t`,
`P.interiorPoly = (P.contract {t}).interiorPoly`. -/
theorem interiorPoly_eq_contract_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.interiorPoly = (P.contract {t}).interiorPoly := by
  rw [← delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord ht hdeg]
  exact interiorPoly_eq_delete_of_maxCoord_eq_minCoord ht hdeg

/-- Degenerate deletion formula for `exteriorPoly`: when `P.maxCoord t = P.minCoord t`,
`P.exteriorPoly = (P.delete {t}).exteriorPoly`. -/
theorem exteriorPoly_eq_delete_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.exteriorPoly = (P.delete {t}).exteriorPoly := by
  classical
  apply Polynomial.toLaurent_injective
  have hcard : (P.E.card : ℤ) = ((P.delete {t}).E.card : ℤ) + 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]
    have := Finset.card_pos.mpr ⟨t, ht⟩; omega
  rw [← toLaurent_exteriorPoly, ← toLaurent_exteriorPoly,
    tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht hdeg, map_mul]
  simp only [map_sub, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_one, add_comm (1 : LaurentPolynomial ℤ), add_sub_cancel_right]
  rw [← mul_assoc, ← LaurentPolynomial.T_add, hcard, add_neg_cancel_right]

/-- Degenerate contraction formula for `exteriorPoly`: when `P.maxCoord t = P.minCoord t`,
`P.exteriorPoly = (P.contract {t}).exteriorPoly`. -/
theorem exteriorPoly_eq_contract_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.exteriorPoly = (P.contract {t}).exteriorPoly := by
  rw [← delete_singleton_eq_contract_singleton_of_maxCoord_eq_minCoord ht hdeg]
  exact exteriorPoly_eq_delete_of_maxCoord_eq_minCoord ht hdeg

/-- For every `j ∈ P.coordRange t`, the Tutte polynomial of the slice `P.slice ht hj` equals
`(X 0 + X 1 - 1)` times the Tutte polynomial of the projected slice `P.eraseSlice ht hj`. -/
theorem slice_tuttePoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) :
    (P.slice ht hj).tuttePoly =
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * (P.eraseSlice ht hj).tuttePoly := by
  have ht' : t ∈ (P.slice ht hj).E := by rwa [slice_E]
  have hdeg : (P.slice ht hj).maxCoord t = (P.slice ht hj).minCoord t := by
    rw [slice_maxCoord_self, slice_minCoord_self]
  rw [eraseSlice_eq_slice_delete P ht hj]
  exact tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht' hdeg

/-- The coordinate slice `P.slice ht hj` and its projection `P.eraseSlice ht hj` have equal
interior polynomials. -/
@[simp] theorem slice_interiorPoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) :
    (P.slice ht hj).interiorPoly = (P.eraseSlice ht hj).interiorPoly := by
  have ht' : t ∈ (P.slice ht hj).E := by rwa [slice_E]
  have hdeg : (P.slice ht hj).maxCoord t = (P.slice ht hj).minCoord t := by
    rw [slice_maxCoord_self, slice_minCoord_self]
  rw [eraseSlice_eq_slice_delete P ht hj]
  exact interiorPoly_eq_delete_of_maxCoord_eq_minCoord ht' hdeg

/-- The coordinate slice `P.slice ht hj` and its projection `P.eraseSlice ht hj` have equal
exterior polynomials. -/
@[simp] theorem slice_exteriorPoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {j : ℤ}
    (hj : j ∈ P.coordRange t) :
    (P.slice ht hj).exteriorPoly = (P.eraseSlice ht hj).exteriorPoly := by
  have ht' : t ∈ (P.slice ht hj).E := by rwa [slice_E]
  have hdeg : (P.slice ht hj).maxCoord t = (P.slice ht hj).minCoord t := by
    rw [slice_maxCoord_self, slice_minCoord_self]
  rw [eraseSlice_eq_slice_delete P ht hj]
  exact exteriorPoly_eq_delete_of_maxCoord_eq_minCoord ht' hdeg

/-- Lower-endpoint slice Tutte polynomial: at `j = P.minCoord t`, `(P.slice ht _).tuttePoly`
equals `(X 0 + X 1 - 1) * (P.delete {t}).tuttePoly`. -/
theorem slice_minCoord_tuttePoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (P.slice ht (P.minCoord_mem_coordRange ht)).tuttePoly =
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * (P.delete {t}).tuttePoly := by
  rw [slice_tuttePoly, eraseSlice_minCoord_eq_delete]

/-- Upper-endpoint slice Tutte polynomial: at `j = P.maxCoord t`, `(P.slice ht _).tuttePoly`
equals `(X 0 + X 1 - 1) * (P.contract {t}).tuttePoly`. -/
theorem slice_maxCoord_tuttePoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (P.slice ht (P.maxCoord_mem_coordRange ht)).tuttePoly =
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * (P.contract {t}).tuttePoly := by
  rw [slice_tuttePoly, eraseSlice_maxCoord_eq_contract]

/-- Lower-endpoint slice interior polynomial: at `P.minCoord t`, `(P.slice ht _).interiorPoly`
equals `(P.delete {t}).interiorPoly`. -/
theorem slice_minCoord_interiorPoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (P.slice ht (P.minCoord_mem_coordRange ht)).interiorPoly = (P.delete {t}).interiorPoly := by
  rw [slice_interiorPoly, eraseSlice_minCoord_eq_delete]

/-- Upper-endpoint slice interior polynomial: at `P.maxCoord t`, `(P.slice ht _).interiorPoly`
equals `(P.contract {t}).interiorPoly`. -/
theorem slice_maxCoord_interiorPoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (P.slice ht (P.maxCoord_mem_coordRange ht)).interiorPoly = (P.contract {t}).interiorPoly := by
  rw [slice_interiorPoly, eraseSlice_maxCoord_eq_contract]

/-- Lower-endpoint slice exterior polynomial: at `P.minCoord t`, `(P.slice ht _).exteriorPoly`
equals `(P.delete {t}).exteriorPoly`. -/
theorem slice_minCoord_exteriorPoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (P.slice ht (P.minCoord_mem_coordRange ht)).exteriorPoly = (P.delete {t}).exteriorPoly := by
  rw [slice_exteriorPoly, eraseSlice_minCoord_eq_delete]

/-- Upper-endpoint slice exterior polynomial: at `P.maxCoord t`, `(P.slice ht _).exteriorPoly`
equals `(P.contract {t}).exteriorPoly`. -/
theorem slice_maxCoord_exteriorPoly (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) :
    (P.slice ht (P.maxCoord_mem_coordRange ht)).exteriorPoly = (P.contract {t}).exteriorPoly := by
  rw [slice_exteriorPoly, eraseSlice_maxCoord_eq_contract]

private lemma not_intAct_top_of_minCoord_lt {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E)
    {a : α → ℤ} (ha : P.IsBase a) (hlt : P.minCoord t < a t) :
    t ∉ @intActFinset α (topAtOrder α t) P a := by
  let l := topAtOrder α t
  obtain ⟨c, hcB, hct⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange ht (P.minCoord t)).mpr
    (P.minCoord_mem_coordRange ht)
  obtain ⟨k, hkE, hakt, hstep, _⟩ := P.isBasePolymatroidSet_basesFinset.exchange
    a (mem_basesFinset_iff.mpr ha) c hcB t ht (by omega)
  have hkt : k ≠ t := fun h ↦ by subst h; omega
  rw [@mem_intActFinset_iff α l, @isInternallyActive_iff α l]
  exact fun h ↦ h.2 k hkE ((topAtOrder_lt_top_iff t k).mpr hkt) (mem_basesFinset_iff.mp hstep)

private lemma not_extAct_top_of_lt_maxCoord {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E)
    {a : α → ℤ} (ha : P.IsBase a) (hlt : a t < P.maxCoord t) :
    t ∉ @extActFinset α (topAtOrder α t) P a := by
  let l := topAtOrder α t
  obtain ⟨c, hcB, hct⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange ht (P.maxCoord t)).mpr
    (P.maxCoord_mem_coordRange ht)
  obtain ⟨k, hkE, hckt, _, hstep⟩ := P.isBasePolymatroidSet_basesFinset.exchange
    c hcB a (mem_basesFinset_iff.mpr ha) t ht (by omega)
  have hkt : k ≠ t := fun h ↦ by subst h; omega
  rw [@mem_extActFinset_iff α l, @isExternallyActive_iff α l]
  exact fun h ↦ h.2 k hkE ((topAtOrder_lt_top_iff t k).mpr hkt) (mem_basesFinset_iff.mp hstep)

/-- Non-degenerate slice deletion–contraction formula for `tuttePoly`: when
`P.minCoord t < P.maxCoord t`, `P.tuttePoly` decomposes into `X 0 * (P.delete {t}).tuttePoly`,
`X 1 * (P.contract {t}).tuttePoly`, and the sum of `(P.eraseSlice ht _).tuttePoly` over interior
integer coordinates `j ∈ Finset.Ioo (P.minCoord t) (P.maxCoord t)`. -/
theorem tuttePoly_eq_of_minCoord_lt_maxCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hlt : P.minCoord t < P.maxCoord t) :
    P.tuttePoly =
      MvPolynomial.X 0 * (P.delete {t}).tuttePoly +
        MvPolynomial.X 1 * (P.contract {t}).tuttePoly +
        ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.property)).tuttePoly := by
  classical
  let l := topAtOrder α t
  have hmin_mem : P.minCoord t ∈ P.coordRange t := P.minCoord_mem_coordRange ht
  have hmax_mem : P.maxCoord t ∈ P.coordRange t := P.maxCoord_mem_coordRange ht
  rw [@tuttePoly_eq_tuttePolyOrd α l P, @tuttePolyOrd_def α l,
    ← Finset.sum_fiberwise_of_maps_to (g := fun a ↦ a t) (t := P.coordRange t)
      (fun a ha ↦ (IsBase.mem_coordRange (mem_basesFinset_iff.mp ha) ht))]
  have hsplit : P.coordRange t =
      insert (P.minCoord t) (insert (P.maxCoord t) (Finset.Ioo (P.minCoord t) (P.maxCoord t))) := by
    ext j; simp only [coordRange_def, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hmin_not : P.minCoord t ∉
      insert (P.maxCoord t) (Finset.Ioo (P.minCoord t) (P.maxCoord t)) := by
    rw [Finset.mem_insert, Finset.mem_Ioo]; omega
  have hmax_not : P.maxCoord t ∉ Finset.Ioo (P.minCoord t) (P.maxCoord t) := by simp
  have hfib_eq (j : ℤ) (hj : j ∈ P.coordRange t) :
      P.basesFinset.filter (fun a ↦ a t = j) = (P.slice ht hj).basesFinset :=
    (P.slice_basesFinset ht hj).symm
  rw [hsplit, Finset.sum_insert hmin_not, Finset.sum_insert hmax_not, ← add_assoc,
    ← Finset.sum_attach (Finset.Ioo (P.minCoord t) (P.maxCoord t)),
    hfib_eq (P.minCoord t) hmin_mem, hfib_eq (P.maxCoord t) hmax_mem]
  congr 1
  · congr 1
    · rw [← eraseSlice_minCoord_eq_delete P ht,
        @tuttePoly_eq_tuttePolyOrd α l (P.eraseSlice ht hmin_mem), @tuttePolyOrd_def α l,
        Finset.mul_sum]
      refine sum_slice_eq_sum_eraseSlice P ht hmin_mem _ _ fun a ha ↦ ?_
      have haS : (P.slice ht hmin_mem).IsBase a := mem_basesFinset_iff.mp ha
      obtain ⟨haP, hat⟩ := (isBase_slice_iff ht hmin_mem).mp haS
      obtain ⟨hI_er, hE_er⟩ := erase_actFinsets_eq ht hmin_mem hat
      let b := Function.update a t 0
      have htI : t ∈ @intActFinset α l P a := by
        rw [@mem_intActFinset_iff α l, @isInternallyActive_iff α l]
        refine ⟨ht, fun u _ hult hstep ↦ ?_⟩
        have hut : u ≠ t := topAtOrder_ne_of_lt hult
        have := hstep.minCoord_le ht; rw [elemStep_apply_left a hut.symm] at this; omega
      have ht_notE : t ∉ @extActFinset α l P a :=
        not_extAct_top_of_lt_maxCoord ht haP (by omega)
      have hI_ins : @intActFinset α l P a =
          insert t (@intActFinset α l (P.eraseSlice ht hmin_mem) b) := by
        rw [← hI_er, Finset.insert_erase htI]
      have hE_eq : @extActFinset α l P a =
          @extActFinset α l (P.eraseSlice ht hmin_mem) b := by
        rw [← hE_er, Finset.erase_eq_of_notMem ht_notE]
      have ht_notEb : t ∉ @extActFinset α l (P.eraseSlice ht hmin_mem) b := hE_eq ▸ ht_notE
      have hoi : @onlyIntAct α l P a = @onlyIntAct α l (P.eraseSlice ht hmin_mem) b + 1 := by
        rw [@onlyIntAct_def α l, @onlyIntAct_def α l, hI_ins, hE_eq,
          Finset.insert_sdiff_of_notMem _ ht_notEb, Finset.card_insert_of_notMem (by simp)]
      have hoe : @onlyExtAct α l P a = @onlyExtAct α l (P.eraseSlice ht hmin_mem) b := by
        rw [@onlyExtAct_def α l, @onlyExtAct_def α l, hI_ins, hE_eq,
          Finset.sdiff_insert_of_notMem ht_notEb]
      have hie : @bothAct α l P a = @bothAct α l (P.eraseSlice ht hmin_mem) b := by
        rw [@bothAct_def α l, @bothAct_def α l, hI_ins, hE_eq,
          Finset.insert_inter_of_notMem ht_notEb]
      rw [@tutteTermOrd_def α l, @tutteTermOrd_def α l, hoi, hoe, hie, pow_succ]; ring
    · rw [← eraseSlice_maxCoord_eq_contract P ht,
        @tuttePoly_eq_tuttePolyOrd α l (P.eraseSlice ht hmax_mem), @tuttePolyOrd_def α l,
        Finset.mul_sum]
      refine sum_slice_eq_sum_eraseSlice P ht hmax_mem _ _ fun a ha ↦ ?_
      have haS : (P.slice ht hmax_mem).IsBase a := mem_basesFinset_iff.mp ha
      obtain ⟨haP, hat⟩ := (isBase_slice_iff ht hmax_mem).mp haS
      obtain ⟨hI_er, hE_er⟩ := erase_actFinsets_eq ht hmax_mem hat
      let b := Function.update a t 0
      have htE : t ∈ @extActFinset α l P a := by
        rw [@mem_extActFinset_iff α l, @isExternallyActive_iff α l]
        refine ⟨ht, fun u _ hult hstep ↦ ?_⟩
        have hut : u ≠ t := topAtOrder_ne_of_lt hult
        have := hstep.le_maxCoord t; rw [elemStep_apply_right a hut] at this; omega
      have ht_notI : t ∉ @intActFinset α l P a :=
        not_intAct_top_of_minCoord_lt ht haP (by omega)
      have hI_eq : @intActFinset α l P a =
          @intActFinset α l (P.eraseSlice ht hmax_mem) b := by
        rw [← hI_er, Finset.erase_eq_of_notMem ht_notI]
      have hE_ins : @extActFinset α l P a =
          insert t (@extActFinset α l (P.eraseSlice ht hmax_mem) b) := by
        rw [← hE_er, Finset.insert_erase htE]
      have ht_notIb : t ∉ @intActFinset α l (P.eraseSlice ht hmax_mem) b := hI_eq ▸ ht_notI
      have hoi : @onlyIntAct α l P a = @onlyIntAct α l (P.eraseSlice ht hmax_mem) b := by
        rw [@onlyIntAct_def α l, @onlyIntAct_def α l, hI_eq, hE_ins,
          Finset.sdiff_insert_of_notMem ht_notIb]
      have hoe : @onlyExtAct α l P a = @onlyExtAct α l (P.eraseSlice ht hmax_mem) b + 1 := by
        rw [@onlyExtAct_def α l, @onlyExtAct_def α l, hI_eq, hE_ins,
          Finset.insert_sdiff_of_notMem _ ht_notIb, Finset.card_insert_of_notMem (by simp)]
      have hie : @bothAct α l P a = @bothAct α l (P.eraseSlice ht hmax_mem) b := by
        rw [@bothAct_def α l, @bothAct_def α l, hI_eq, hE_ins, Finset.inter_comm,
          Finset.insert_inter_of_notMem ht_notIb, Finset.inter_comm]
      rw [@tutteTermOrd_def α l, @tutteTermOrd_def α l, hoi, hoe, hie, pow_succ]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_mem : j.val ∈ P.coordRange t := P.mem_coordRange_of_mem_Ioo j.property
    obtain ⟨hj_gt, hj_lt⟩ := Finset.mem_Ioo.mp j.property
    rw [hfib_eq j.val hj_mem, @tuttePoly_eq_tuttePolyOrd α l (P.eraseSlice ht hj_mem),
      @tuttePolyOrd_def α l]
    refine sum_slice_eq_sum_eraseSlice P ht hj_mem _ _ fun a ha ↦ ?_
    have haS : (P.slice ht hj_mem).IsBase a := mem_basesFinset_iff.mp ha
    obtain ⟨haP, hat⟩ := (isBase_slice_iff ht hj_mem).mp haS
    obtain ⟨hI_er, hE_er⟩ := erase_actFinsets_eq ht hj_mem hat
    have ht_notI : t ∉ @intActFinset α l P a :=
      not_intAct_top_of_minCoord_lt ht haP (by omega)
    have ht_notE : t ∉ @extActFinset α l P a :=
      not_extAct_top_of_lt_maxCoord ht haP (by omega)
    have hI_eq : @intActFinset α l P a =
        @intActFinset α l (P.eraseSlice ht hj_mem) (Function.update a t 0) := by
      rw [← hI_er, Finset.erase_eq_of_notMem ht_notI]
    have hE_eq : @extActFinset α l P a =
        @extActFinset α l (P.eraseSlice ht hj_mem) (Function.update a t 0) := by
      rw [← hE_er, Finset.erase_eq_of_notMem ht_notE]
    simp only [@tutteTermOrd_def α l, @onlyIntAct_def α l, @onlyExtAct_def α l, @bothAct_def α l,
      hI_eq, hE_eq]

/-- Unit-width deletion–contraction formula for `tuttePoly`: when
`P.maxCoord t - P.minCoord t = 1`, `P.tuttePoly` equals
`X 0 * (P.delete {t}).tuttePoly + X 1 * (P.contract {t}).tuttePoly`. -/
theorem tuttePoly_eq_of_maxCoord_sub_minCoord_eq_one {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (h1 : P.maxCoord t - P.minCoord t = 1) :
    P.tuttePoly =
      MvPolynomial.X 0 * (P.delete {t}).tuttePoly +
        MvPolynomial.X 1 * (P.contract {t}).tuttePoly := by
  rw [tuttePoly_eq_of_minCoord_lt_maxCoord ht (by omega)]
  have hemp : (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach = ∅ := by
    rw [Finset.attach_eq_empty_iff]
    ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
  rw [hemp, Finset.sum_empty, add_zero]

/-- Non-degenerate slice deletion–contraction formula for `interiorPoly`: when
`P.minCoord t < P.maxCoord t`, `P.interiorPoly` equals `(P.delete {t}).interiorPoly` plus
`X * (P.contract {t}).interiorPoly` plus `X` times each interior slice polynomial. -/
theorem interiorPoly_eq_of_minCoord_lt_maxCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hlt : P.minCoord t < P.maxCoord t) :
    P.interiorPoly =
      (P.delete {t}).interiorPoly + Polynomial.X * (P.contract {t}).interiorPoly +
        ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          Polynomial.X * (P.eraseSlice ht
              (P.mem_coordRange_of_mem_Ioo j.property)).interiorPoly := by
  classical
  apply Polynomial.toLaurent_injective
  have hpos := Finset.card_pos.mpr ⟨t, ht⟩
  have hdel_c : (P.E.card : ℤ) = ((P.delete {t}).E.card : ℤ) + 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
  have hcon_c : (P.E.card : ℤ) = ((P.contract {t}).E.card : ℤ) + 1 := by
    rw [contract_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
  rw [← toLaurent_interiorPoly, tuttePoly_eq_of_minCoord_lt_maxCoord ht hlt,
    map_add, map_add, map_mul, map_mul, map_sum, mul_add, mul_add, Finset.mul_sum]
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, map_add, map_mul, map_sum, Polynomial.toLaurent_X]
  congr 1
  · congr 1
    · rw [← mul_assoc, ← LaurentPolynomial.T_add, hdel_c, add_neg_cancel_right,
        toLaurent_interiorPoly]
    · rw [hcon_c, add_comm ((P.contract {t}).E.card : ℤ) 1, LaurentPolynomial.T_add, mul_assoc,
        toLaurent_interiorPoly]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have her_c : (P.E.card : ℤ) =
        ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.property)).E.card : ℤ) + 1 := by
      rw [eraseSlice_E, Finset.card_erase_of_mem ht]; omega
    rw [her_c, add_comm ((P.eraseSlice ht _).E.card : ℤ) 1, LaurentPolynomial.T_add, mul_assoc,
      toLaurent_interiorPoly]

/-- Unit-width deletion–contraction formula for `interiorPoly`: when
`P.maxCoord t - P.minCoord t = 1`, `P.interiorPoly` equals
`(P.delete {t}).interiorPoly + X * (P.contract {t}).interiorPoly`. -/
theorem interiorPoly_eq_of_maxCoord_sub_minCoord_eq_one {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (h1 : P.maxCoord t - P.minCoord t = 1) :
    P.interiorPoly =
      (P.delete {t}).interiorPoly + Polynomial.X * (P.contract {t}).interiorPoly := by
  rw [interiorPoly_eq_of_minCoord_lt_maxCoord ht (by omega)]
  have hemp : (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach = ∅ := by
    rw [Finset.attach_eq_empty_iff]
    ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
  rw [hemp, Finset.sum_empty, add_zero]

/-- Non-degenerate slice deletion–contraction formula for `exteriorPoly`: when
`P.minCoord t < P.maxCoord t`, `P.exteriorPoly` equals `X * (P.delete {t}).exteriorPoly` plus
`(P.contract {t}).exteriorPoly` plus `X` times each interior slice polynomial. -/
theorem exteriorPoly_eq_of_minCoord_lt_maxCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hlt : P.minCoord t < P.maxCoord t) :
    P.exteriorPoly =
      Polynomial.X * (P.delete {t}).exteriorPoly + (P.contract {t}).exteriorPoly +
        ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          Polynomial.X * (P.eraseSlice ht
              (P.mem_coordRange_of_mem_Ioo j.property)).exteriorPoly := by
  classical
  apply Polynomial.toLaurent_injective
  have hpos := Finset.card_pos.mpr ⟨t, ht⟩
  have hdel_c : (P.E.card : ℤ) = ((P.delete {t}).E.card : ℤ) + 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
  have hcon_c : (P.E.card : ℤ) = ((P.contract {t}).E.card : ℤ) + 1 := by
    rw [contract_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
  rw [← toLaurent_exteriorPoly, tuttePoly_eq_of_minCoord_lt_maxCoord ht hlt,
    map_add, map_add, map_mul, map_mul, map_sum, mul_add, mul_add, Finset.mul_sum]
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, map_add, map_mul, map_sum, Polynomial.toLaurent_X]
  congr 1
  · congr 1
    · rw [hdel_c, add_comm ((P.delete {t}).E.card : ℤ) 1, LaurentPolynomial.T_add, mul_assoc,
        toLaurent_exteriorPoly]
    · rw [← mul_assoc, ← LaurentPolynomial.T_add, hcon_c, add_neg_cancel_right,
        toLaurent_exteriorPoly]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have her_c : (P.E.card : ℤ) =
        ((P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.property)).E.card : ℤ) + 1 := by
      rw [eraseSlice_E, Finset.card_erase_of_mem ht]; omega
    rw [her_c, add_comm ((P.eraseSlice ht _).E.card : ℤ) 1, LaurentPolynomial.T_add, mul_assoc,
      toLaurent_exteriorPoly]

/-- Unit-width deletion–contraction formula for `exteriorPoly`: when
`P.maxCoord t - P.minCoord t = 1`, `P.exteriorPoly` equals
`X * (P.delete {t}).exteriorPoly + (P.contract {t}).exteriorPoly`. -/
theorem exteriorPoly_eq_of_maxCoord_sub_minCoord_eq_one {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (h1 : P.maxCoord t - P.minCoord t = 1) :
    P.exteriorPoly =
      Polynomial.X * (P.delete {t}).exteriorPoly + (P.contract {t}).exteriorPoly := by
  rw [exteriorPoly_eq_of_minCoord_lt_maxCoord ht (by omega)]
  have hemp : (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach = ∅ := by
    rw [Finset.attach_eq_empty_iff]
    ext j; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
  rw [hemp, Finset.sum_empty, add_zero]

private lemma sum_attach_eraseSlice_eq {M : Type*} [AddCommMonoid M] (P : BasePolymatroid α)
    {t : α} (ht : t ∈ P.E) (φ : BasePolymatroid α → M) (s : Finset ℤ)
    (hs : ∀ {j}, j ∈ s → j ∈ P.coordRange t) :
    ∑ j ∈ s.attach, φ (P.eraseSlice ht (hs j.property)) =
      ∑ j ∈ s, if hj : j ∈ P.coordRange t then φ (P.eraseSlice ht hj) else 0 := by
  rw [← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rfl
  · exact (h (hs j.property)).elim

private lemma dite_eraseSlice_eq {M : Type*} [Zero M] (P : BasePolymatroid α)
    {t : α} (ht : t ∈ P.E) (φ : BasePolymatroid α → M) {j : ℤ} (hj : j ∈ P.coordRange t) :
    (if h : j ∈ P.coordRange t then φ (P.eraseSlice ht h) else 0) =
      φ (P.eraseSlice ht hj) := by
  split_ifs; rfl

/-- Unconditional slice recurrence for `interiorPoly`: for every `t ∈ P.E`, `P.interiorPoly`
equals `(P.delete {t}).interiorPoly` plus `X` times the sum of `(P.eraseSlice ht _).interiorPoly`
over `Finset.Ioc (P.minCoord t) (P.maxCoord t)`. -/
theorem interiorPoly_eq_delete_add_sum {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) :
    P.interiorPoly =
      (P.delete {t}).interiorPoly +
        Polynomial.X * ∑ j ∈ (Finset.Ioc (P.minCoord t) (P.maxCoord t)).attach,
          (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioc j.property)).interiorPoly := by
  rw [sum_attach_eraseSlice_eq P ht interiorPoly _ (fun hj ↦ P.mem_coordRange_of_mem_Ioc hj)]
  rcases eq_or_lt_of_le (P.minCoord_le_maxCoord ht) with h_eq | h_lt
  · have hemp : Finset.Ioc (P.minCoord t) (P.maxCoord t) = ∅ := by
      ext j; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, mul_zero, add_zero,
      interiorPoly_eq_delete_of_maxCoord_eq_minCoord ht h_eq.symm]
  · rw [interiorPoly_eq_of_minCoord_lt_maxCoord ht h_lt, ← Finset.mul_sum, add_assoc, ← mul_add]
    congr 2
    have hsplit : Finset.Ioc (P.minCoord t) (P.maxCoord t) =
        insert (P.maxCoord t) (Finset.Ioo (P.minCoord t) (P.maxCoord t)) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hmax_not : P.maxCoord t ∉ Finset.Ioo (P.minCoord t) (P.maxCoord t) := by simp
    have hmax_mem : P.maxCoord t ∈ P.coordRange t := P.maxCoord_mem_coordRange ht
    rw [hsplit, Finset.sum_insert hmax_not, dite_eraseSlice_eq P ht interiorPoly hmax_mem,
      eraseSlice_maxCoord_eq_contract P ht]
    congr 1
    rw [← Finset.sum_attach (Finset.Ioo (P.minCoord t) (P.maxCoord t))]
    exact Finset.sum_congr rfl fun j _ ↦
      (dite_eraseSlice_eq P ht interiorPoly (P.mem_coordRange_of_mem_Ioo j.property)).symm

/-- Unconditional slice recurrence for `exteriorPoly`: for every `t ∈ P.E`, `P.exteriorPoly`
equals `(P.contract {t}).exteriorPoly` plus `X` times the sum of `(P.eraseSlice ht _).exteriorPoly`
over `Finset.Ico (P.minCoord t) (P.maxCoord t)`. -/
theorem exteriorPoly_eq_contract_add_sum {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E) :
    P.exteriorPoly =
      (P.contract {t}).exteriorPoly +
        Polynomial.X * ∑ j ∈ (Finset.Ico (P.minCoord t) (P.maxCoord t)).attach,
          (P.eraseSlice ht (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly := by
  rw [sum_attach_eraseSlice_eq P ht exteriorPoly _ (fun hj ↦ P.mem_coordRange_of_mem_Ico hj)]
  rcases eq_or_lt_of_le (P.minCoord_le_maxCoord ht) with h_eq | h_lt
  · have hemp : Finset.Ico (P.minCoord t) (P.maxCoord t) = ∅ := by
      ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, mul_zero, add_zero,
      exteriorPoly_eq_contract_of_maxCoord_eq_minCoord ht h_eq.symm]
  · rw [exteriorPoly_eq_of_minCoord_lt_maxCoord ht h_lt,
      add_comm (Polynomial.X * (P.delete {t}).exteriorPoly) (P.contract {t}).exteriorPoly,
      ← Finset.mul_sum, add_assoc, ← mul_add]
    congr 2
    have hsplit : Finset.Ico (P.minCoord t) (P.maxCoord t) =
        insert (P.minCoord t) (Finset.Ioo (P.minCoord t) (P.maxCoord t)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hmin_not : P.minCoord t ∉ Finset.Ioo (P.minCoord t) (P.maxCoord t) := by simp
    have hmin_mem : P.minCoord t ∈ P.coordRange t := P.minCoord_mem_coordRange ht
    rw [hsplit, Finset.sum_insert hmin_not, dite_eraseSlice_eq P ht exteriorPoly hmin_mem,
      eraseSlice_minCoord_eq_delete P ht]
    congr 1
    rw [← Finset.sum_attach (Finset.Ioo (P.minCoord t) (P.maxCoord t))]
    exact Finset.sum_congr rfl fun j _ ↦
      (dite_eraseSlice_eq P ht exteriorPoly (P.mem_coordRange_of_mem_Ioo j.property)).symm

end SliceDeletionContraction

end BasePolymatroid

/-! ### 2. Matroid Tutte Polynomial Specialization -/

namespace Matroid

section Specialization
variable {α : Type*}

/-- `Matroid.toBasePolymatroid` commutes with finite deletion. -/
@[simp] theorem toBasePolymatroid_delete (M : Matroid α) [M.Finite] (D : Finset α) :
    (M ＼ (D : Set α)).toBasePolymatroid = M.toBasePolymatroid.delete D := by
  classical
  refine BasePolymatroid.ext ?_ fun I _ ↦ ?_
  · ext e; simp [Matroid.delete_ground]
  · rw [toBasePolymatroid_rk, BasePolymatroid.delete_rk, toBasePolymatroid_rk,
      Matroid.delete_rk_eq, Finset.coe_sdiff]

/-- `Matroid.toBasePolymatroid` commutes with single-element deletion. -/
@[simp] theorem toBasePolymatroid_deleteElem (M : Matroid α) [M.Finite] (e : α) :
    (M ＼ ({e} : Set α)).toBasePolymatroid = M.toBasePolymatroid.delete {e} := by
  rw [← Finset.coe_singleton, toBasePolymatroid_delete]

/-- `Matroid.toBasePolymatroid` commutes with finite contraction. -/
@[simp] theorem toBasePolymatroid_contract (M : Matroid α) [M.Finite] (C : Finset α) :
    (M ／ (C : Set α)).toBasePolymatroid = M.toBasePolymatroid.contract C := by
  classical
  refine BasePolymatroid.ext ?_ fun I _ ↦ ?_
  · ext e; simp [Matroid.contract_ground]
  · rw [toBasePolymatroid_rk, BasePolymatroid.contract_rk, toBasePolymatroid_rk,
      toBasePolymatroid_rk, Finset.coe_union]
    have h := M.contract_rk_add_rk_eq (C : Set α) (I : Set α)
    omega

/-- `Matroid.toBasePolymatroid` commutes with single-element contraction. -/
@[simp] theorem toBasePolymatroid_contractElem (M : Matroid α) [M.Finite] (e : α) :
    (M ／ ({e} : Set α)).toBasePolymatroid = M.toBasePolymatroid.contract {e} := by
  rw [← Finset.coe_singleton, toBasePolymatroid_contract]

/-- The base polymatroid of the dual matroid `M✶` equals the unit translate of
`-M.toBasePolymatroid`. -/
theorem dual_toBasePolymatroid (M : Matroid α) [M.Finite] :
    M✶.toBasePolymatroid = (-M.toBasePolymatroid).translate 1 := by
  classical
  refine BasePolymatroid.ext ?_ fun I hI ↦ ?_
  · ext e; simp [Matroid.dual_ground]
  · have hIE : (I : Set α) ⊆ M.E := by
      intro x hx
      have hx' : x ∈ M✶.toBasePolymatroid.E := hI hx
      simpa [Matroid.dual_ground] using hx'
    have hIsb : I ⊆ (-M.toBasePolymatroid).E := by
      intro x hx
      simpa using hIE hx
    rw [toBasePolymatroid_rk, BasePolymatroid.translate_rk_of_subset _ _ hIsb,
      BasePolymatroid.neg_rk, toBasePolymatroid_rk, toBasePolymatroid_rk, toBasePolymatroid_E,
      Finset.coe_sdiff, M.ground_finite.coe_toFinset, Matroid.rk_ground]
    have hdual := M.dual_rk_add_rank hIE
    have hcard : ((I : Set α).ncard : ℤ) = I.card := by simp [Set.ncard_coe_finset]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    omega

/-- The interior polynomial of `M✶.toBasePolymatroid` equals the exterior polynomial of
`M.toBasePolymatroid`. -/
@[simp] theorem dual_toBasePolymatroid_interiorPoly (M : Matroid α) [M.Finite] :
    M✶.toBasePolymatroid.interiorPoly = M.toBasePolymatroid.exteriorPoly := by
  rw [dual_toBasePolymatroid, BasePolymatroid.translate_interiorPoly,
    BasePolymatroid.neg_interiorPoly]

/-- The exterior polynomial of `M✶.toBasePolymatroid` equals the interior polynomial of
`M.toBasePolymatroid`. -/
@[simp] theorem dual_toBasePolymatroid_exteriorPoly (M : Matroid α) [M.Finite] :
    M✶.toBasePolymatroid.exteriorPoly = M.toBasePolymatroid.interiorPoly := by
  rw [dual_toBasePolymatroid, BasePolymatroid.translate_exteriorPoly,
    BasePolymatroid.neg_exteriorPoly]

private lemma toBasePolymatroid_maxCoord (M : Matroid α) [M.Finite] (e : α) :
    M.toBasePolymatroid.maxCoord e = (M.rk {e} : ℤ) := by
  rw [BasePolymatroid.maxCoord_def, toBasePolymatroid_rk, Finset.coe_singleton]

private lemma toBasePolymatroid_minCoord (M : Matroid α) [M.Finite] (e : α) :
    M.toBasePolymatroid.minCoord e = (M.rank : ℤ) - ((M ＼ ({e} : Set α)).rank : ℤ) := by
  classical
  have herase_coe : ((M.ground_finite.toFinset.erase e : Finset α) : Set α) = M.E \ {e} := by
    ext z; simp
  have hrk_del : (M ＼ ({e} : Set α)).rank = M.rk (M.E \ {e}) := by
    rw [← Matroid.rk_ground, Matroid.delete_ground, Matroid.delete_rk_eq, sdiff_idem]
  rw [BasePolymatroid.minCoord_eq, toBasePolymatroid_E, toBasePolymatroid_rk,
    toBasePolymatroid_rk, M.ground_finite.coe_toFinset, herase_coe, Matroid.rk_ground, hrk_del]

private lemma rat_step_loop {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y - x * y ≠ 0) (m a b : ℕ) (A : K) :
    y * ((x + y - x * y) ^ m / (x ^ a * y ^ b) * A) =
      (x + y - x * y) ^ (m + 1) / (x ^ (a + 1) * y ^ b) *
        ((x / (x + y - x * y) + y / (x + y - x * y) - 1) * A) := by
  have hw : x / (x + y - x * y) + y / (x + y - x * y) - 1 = (x * y) / (x + y - x * y) := by
    field_simp [hxy]; ring
  rw [hw]
  generalize x + y - x * y = w at hxy ⊢
  field_simp [hx, hy, hxy]
  ring

private lemma rat_step_coloop {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y - x * y ≠ 0) (m a b : ℕ) (A : K) :
    x * ((x + y - x * y) ^ m / (x ^ a * y ^ b) * A) =
      (x + y - x * y) ^ (m + 1) / (x ^ a * y ^ (b + 1)) *
        ((x / (x + y - x * y) + y / (x + y - x * y) - 1) * A) := by
  have hw : x / (x + y - x * y) + y / (x + y - x * y) - 1 = (x * y) / (x + y - x * y) := by
    field_simp [hxy]; ring
  rw [hw]
  generalize x + y - x * y = w at hxy ⊢
  field_simp [hx, hy, hxy]
  ring

private lemma rat_step_add {K : Type*} [Field K] {x y w : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hw : w ≠ 0) (m a b : ℕ) (A B : K) :
    w ^ m / (x ^ a * y ^ (b + 1)) * A + w ^ m / (x ^ (a + 1) * y ^ b) * B =
      w ^ (m + 1) / (x ^ (a + 1) * y ^ (b + 1)) * (x / w * A + y / w * B) := by
  field_simp [hx, hy, hw]
  ring

/-- Over any field `K` and nonzero `x, y : K` with `x + y - x * y ≠ 0`, evaluating the classical
matroid Tutte polynomial `M.tuttePoly` at `(x, y)` agrees with the rational-function specialization
of `M.toBasePolymatroid.tuttePoly`. -/
theorem aeval_tuttePoly_eq_toBasePolymatroid {K : Type*} [Field K] (M : Matroid α) [M.Finite]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y - x * y ≠ 0) :
    MvPolynomial.aeval ![x, y] M.tuttePoly =
      (x + y - x * y) ^ M.E.ncard / (x ^ (M.E.ncard - M.rank) * y ^ M.rank) *
        MvPolynomial.aeval ![x / (x + y - x * y), y / (x + y - x * y)]
          M.toBasePolymatroid.tuttePoly := by
  suffices ∀ (n : ℕ) (M : Matroid α) [M.Finite], M.E.ncard = n →
      MvPolynomial.aeval ![x, y] M.tuttePoly =
        (x + y - x * y) ^ M.E.ncard / (x ^ (M.E.ncard - M.rank) * y ^ M.rank) *
          MvPolynomial.aeval ![x / (x + y - x * y), y / (x + y - x * y)]
            M.toBasePolymatroid.tuttePoly from this M.E.ncard M rfl
  intro n
  induction n with
  | zero =>
    intro M _ hn
    have hE : M.E = ∅ := (Set.ncard_eq_zero (hs := M.ground_finite)).mp hn
    obtain rfl : M = Matroid.emptyOn α := Matroid.ground_eq_empty_iff.mp hE
    have hPE : (Matroid.emptyOn α).toBasePolymatroid.E = ∅ := by simp
    have hrank : (Matroid.emptyOn α).rank = 0 := by rw [← Matroid.rk_ground]; simp
    simp [Matroid.emptyOn_tuttePoly, hrank, BasePolymatroid.tuttePoly_of_E_eq_empty hPE]
  | succ m ih =>
    intro M _ hn
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
    have heP : e ∈ M.toBasePolymatroid.E := by simp [he]
    have hn_del : (M ＼ ({e} : Set α)).E.ncard = m := by
      rw [Matroid.delete_ground, Set.ncard_sdiff_singleton_of_mem he]; omega
    have hn_con : (M ／ ({e} : Set α)).E.ncard = m := by
      rw [Matroid.contract_ground, Set.ncard_sdiff_singleton_of_mem he]; omega
    by_cases hl : M.IsLoop e
    · have hrk_e : M.rk {e} = 0 := by
        simpa using (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set ∅) hl.mem_ground).mp
          (hl.mem_closure ∅)
      have hrk_del : (M ＼ ({e} : Set α)).rank = M.rank :=
        Matroid.deleteElem_rank_eq_of_not_isColoop hl.not_isColoop
      have hrk_le : M.rank ≤ m := by
        rw [← hrk_del, ← Matroid.rk_ground, ← hn_del]
        exact (M ＼ ({e} : Set α)).rk_le_ncard (M ＼ ({e} : Set α)).ground_finite
      have hdeg : M.toBasePolymatroid.maxCoord e = M.toBasePolymatroid.minCoord e := by
        rw [toBasePolymatroid_maxCoord, toBasePolymatroid_minCoord, hrk_e, hrk_del]; omega
      rw [hl.tuttePoly_eq, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ih (M ＼ ({e} : Set α)) hn_del,
        BasePolymatroid.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord heP hdeg,
        ← toBasePolymatroid_deleteElem, map_mul, hn, hn_del, hrk_del,
        show m + 1 - M.rank = (m - M.rank) + 1 by omega]
      simp only [map_sub, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one]
      exact rat_step_loop hx hy hxy m (m - M.rank) M.rank _
    · by_cases hc : M.IsColoop e
      · have hrk_e : M.rk {e} = 1 := by
          rw [hc.isNonloop.indep.rk_eq_ncard, Set.ncard_singleton]
        have hrk_con : (M ／ ({e} : Set α)).rank + 1 = M.rank :=
          hc.isNonloop.contractElem_rank_add_one_eq
        have hrk_con_le : (M ／ ({e} : Set α)).rank ≤ m := by
          rw [← Matroid.rk_ground, ← hn_con]
          exact (M ／ ({e} : Set α)).rk_le_ncard (M ／ ({e} : Set α)).ground_finite
        have hrk_del_add : (M ＼ ({e} : Set α)).rank + 1 = M.rank := by
          rw [← Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hc),
            hrk_con]
        have hdeg : M.toBasePolymatroid.maxCoord e = M.toBasePolymatroid.minCoord e := by
          rw [toBasePolymatroid_maxCoord, toBasePolymatroid_minCoord, hrk_e]; omega
        rw [hc.tuttePoly_eq, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          ih (M ／ ({e} : Set α)) hn_con,
          BasePolymatroid.tuttePoly_eq_mul_contract_of_maxCoord_eq_minCoord heP hdeg,
          ← toBasePolymatroid_contractElem, map_mul, hn, hn_con, ← hrk_con,
          show m + 1 - ((M ／ ({e} : Set α)).rank + 1) = m - (M ／ ({e} : Set α)).rank by omega]
        simp only [map_sub, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one]
        exact rat_step_coloop hx hy hxy m (m - (M ／ ({e} : Set α)).rank)
          (M ／ ({e} : Set α)).rank _
      · have hnl : M.IsNonloop e := Matroid.isNonloop_of_not_isLoop he hl
        have hrk_e : M.rk {e} = 1 := by rw [hnl.indep.rk_eq_ncard, Set.ncard_singleton]
        have hrk_del : (M ＼ ({e} : Set α)).rank = M.rank :=
          Matroid.deleteElem_rank_eq_of_not_isColoop hc
        have hrk_con : (M ／ ({e} : Set α)).rank + 1 = M.rank :=
          hnl.contractElem_rank_add_one_eq
        have hrk_le : M.rank ≤ m := by
          rw [← hrk_del, ← Matroid.rk_ground, ← hn_del]
          exact (M ＼ ({e} : Set α)).rk_le_ncard (M ＼ ({e} : Set α)).ground_finite
        have hwidth : M.toBasePolymatroid.maxCoord e - M.toBasePolymatroid.minCoord e = 1 := by
          rw [toBasePolymatroid_maxCoord, toBasePolymatroid_minCoord, hrk_e, hrk_del]; omega
        rw [Matroid.tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc, map_add,
          ih (M ＼ ({e} : Set α)) hn_del, ih (M ／ ({e} : Set α)) hn_con,
          BasePolymatroid.tuttePoly_eq_of_maxCoord_sub_minCoord_eq_one heP hwidth,
          ← toBasePolymatroid_deleteElem, ← toBasePolymatroid_contractElem,
          map_add, map_mul, map_mul, hn, hn_del, hn_con, hrk_del, ← hrk_con,
          show m - (M ／ ({e} : Set α)).rank = (m - ((M ／ ({e} : Set α)).rank + 1)) + 1 by omega,
          show m + 1 - ((M ／ ({e} : Set α)).rank + 1) =
            (m - ((M ／ ({e} : Set α)).rank + 1)) + 1 by omega]
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact rat_step_add hx hy hxy m (m - ((M ／ ({e} : Set α)).rank + 1))
          (M ／ ({e} : Set α)).rank _ _

/-- Non-vanishing in `FractionRing (MvPolynomial (Fin 2) ℤ)` of the indeterminate images `x`, `y`,
the factor `w = x + y - x * y`, and the monomial denominator `x ^ (M.E.ncard - M.rank) * y ^ M.rank`
appearing in the matroid Tutte specialization. -/
theorem tuttePoly_fractionRing_denoms_ne_zero (M : Matroid α) :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1)
    let w : K := x + y - x * y
    x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧ x ^ (M.E.ncard - M.rank) * y ^ M.rank ≠ 0 := by
  intro K x y w
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) K
  have hx : x ≠ 0 := fun h ↦ by
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) = 0 := hinj (h.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval ![(1 : ℤ), 0]) h0
    simp at hev
  have hy : y ≠ 0 := fun h ↦ by
    have h0 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) = 0 := hinj (h.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval ![(0 : ℤ), 1]) h0
    simp at hev
  have hw : w ≠ 0 := fun h ↦ by
    have h0 : (MvPolynomial.X 0 + MvPolynomial.X 1 -
        MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) = 0 :=
      hinj (by simpa [w, x, y, map_sub, map_add, map_mul] using h)
    have hev := congrArg (MvPolynomial.eval ![(1 : ℤ), 1]) h0
    simp at hev
  exact ⟨hx, hy, hw, mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)⟩

private lemma aeval_int_alg_congr {R : Type*} [CommRing R] {σ : Type*}
    (alg₁ alg₂ : Algebra ℤ R) (v : σ → R) (f : MvPolynomial σ ℤ) :
    @MvPolynomial.aeval ℤ R σ _ _ alg₁ v f = @MvPolynomial.aeval ℤ R σ _ _ alg₂ v f := by
  rw [@MvPolynomial.aeval_def ℤ R σ _ _ alg₁, @MvPolynomial.aeval_def ℤ R σ _ _ alg₂]
  congr 1
  exact Subsingleton.elim _ _

/-- Exact rational-function specialization in `FractionRing (MvPolynomial (Fin 2) ℤ)` expressing
the classical matroid Tutte polynomial `M.tuttePoly` in terms of `M.toBasePolymatroid.tuttePoly`. -/
theorem tuttePoly_eq_toBasePolymatroid_tuttePoly (M : Matroid α) [M.Finite] :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1)
    let w : K := x + y - x * y
    algebraMap (MvPolynomial (Fin 2) ℤ) K M.tuttePoly =
      w ^ M.E.ncard / (x ^ (M.E.ncard - M.rank) * y ^ M.rank) *
        MvPolynomial.aeval ![x / w, y / w] M.toBasePolymatroid.tuttePoly := by
  intro K x y w
  obtain ⟨hx, hy, hw, _⟩ := M.tuttePoly_fractionRing_denoms_ne_zero
  have hlhs : algebraMap (MvPolynomial (Fin 2) ℤ) K M.tuttePoly =
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x, y] M.tuttePoly := by
    rw [← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
    induction M.tuttePoly using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [hp, x, y]
  rw [hlhs, aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
  exact aeval_tuttePoly_eq_toBasePolymatroid M hx hy hw

/-- Non-vanishing in `FractionRing (MvPolynomial (Fin 2) ℚ)` of the indeterminate images `x`, `y`,
the factor `w = x + y - x * y`, and the monomial denominator `x ^ (M.E.ncard - M.rank) * y ^ M.rank`
appearing in the rational-field matroid Tutte specialization. -/
theorem tuttePoly_fractionRing_rat_denoms_ne_zero (M : Matroid α) :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)
    let w : K := x + y - x * y
    x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 ∧ x ^ (M.E.ncard - M.rank) * y ^ M.rank ≠ 0 := by
  intro K x y w
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  have hx : x ≠ 0 := fun h ↦ by
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 0 := hinj (h.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval ![(1 : ℚ), 0]) h0
    simp at hev
  have hy : y ≠ 0 := fun h ↦ by
    have h0 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 0 := hinj (h.trans (map_zero _).symm)
    have hev := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) h0
    simp at hev
  have hw : w ≠ 0 := fun h ↦ by
    have h0 : (MvPolynomial.X 0 + MvPolynomial.X 1 -
        MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 0 :=
      hinj (by simpa [w, x, y, map_sub, map_add, map_mul] using h)
    have hev := congrArg (MvPolynomial.eval ![(1 : ℚ), 1]) h0
    simp at hev
  exact ⟨hx, hy, hw, mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)⟩

/-- Exact rational-function specialization in `FractionRing (MvPolynomial (Fin 2) ℚ)` (`ℚ(x, y)`)
expressing `M.tuttePoly` in terms of `M.toBasePolymatroid.tuttePoly`. -/
theorem tuttePoly_eq_toBasePolymatroid_tuttePoly_rat (M : Matroid α) [M.Finite] :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)
    let w : K := x + y - x * y
    MvPolynomial.aeval ![x, y] M.tuttePoly =
      w ^ M.E.ncard / (x ^ (M.E.ncard - M.rank) * y ^ M.rank) *
        MvPolynomial.aeval ![x / w, y / w] M.toBasePolymatroid.tuttePoly := by
  intro K x y w
  obtain ⟨hx, hy, hw, _⟩ := M.tuttePoly_fractionRing_rat_denoms_ne_zero
  rw [aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K),
    aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
  exact aeval_tuttePoly_eq_toBasePolymatroid M hx hy hw

/-- Univariate specialization at `(1, X)` in `Polynomial ℤ`:
`X ^ M.rank * T_M(1, X) = 𝒯_{P(M)}(1, X)`. -/
theorem X_pow_rank_mul_aeval_one_X_tuttePoly (M : Matroid α) [M.Finite] :
    Polynomial.X ^ M.rank * MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly =
      MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.toBasePolymatroid.tuttePoly := by
  let K := FractionRing (Polynomial ℤ)
  have hinj := IsFractionRing.injective (Polynomial ℤ) K
  let y : K := algebraMap (Polynomial ℤ) K Polynomial.X
  have hy : y ≠ 0 := fun h ↦ Polynomial.X_ne_zero (hinj (h.trans (map_zero _).symm))
  have hw : (1 : K) + y - 1 * y = 1 := by ring
  have hrat := aeval_tuttePoly_eq_toBasePolymatroid (K := K) M one_ne_zero hy
    (by rw [hw]; exact one_ne_zero)
  rw [hw, one_pow, one_pow, one_mul, div_one, div_one, one_div] at hrat
  have hmul : y ^ M.rank *
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![1, y] M.tuttePoly =
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![1, y]
        M.toBasePolymatroid.tuttePoly := by
    rw [hrat, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy), one_mul]
  have haeval (f : MvPolynomial (Fin 2) ℤ) :
      algebraMap (Polynomial ℤ) K (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] f) =
        @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![1, y] f := by
    rw [← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [hp, y]
  apply hinj
  rw [map_mul, map_pow, haeval, haeval]
  exact hmul

/-- Univariate specialization at `(X, 1)` in `Polynomial ℤ`:
`X ^ (M.E.ncard - M.rank) * T_M(X, 1) = 𝒯_{P(M)}(X, 1)`. -/
theorem X_pow_corank_mul_aeval_X_one_tuttePoly (M : Matroid α) [M.Finite] :
    Polynomial.X ^ (M.E.ncard - M.rank) *
        MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly =
      MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.toBasePolymatroid.tuttePoly := by
  let K := FractionRing (Polynomial ℤ)
  have hinj := IsFractionRing.injective (Polynomial ℤ) K
  let x : K := algebraMap (Polynomial ℤ) K Polynomial.X
  have hx : x ≠ 0 := fun h ↦ Polynomial.X_ne_zero (hinj (h.trans (map_zero _).symm))
  have hw : x + (1 : K) - x * 1 = 1 := by ring
  have hrat := aeval_tuttePoly_eq_toBasePolymatroid (K := K) M hx one_ne_zero
    (by rw [hw]; exact one_ne_zero)
  rw [hw, one_pow, one_pow, mul_one, div_one, div_one, one_div] at hrat
  have hmul : x ^ (M.E.ncard - M.rank) *
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x, 1] M.tuttePoly =
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x, 1]
        M.toBasePolymatroid.tuttePoly := by
    rw [hrat, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), one_mul]
  have haeval (f : MvPolynomial (Fin 2) ℤ) :
      algebraMap (Polynomial ℤ) K (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] f) =
        @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x, 1] f := by
    rw [← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [hp, x]
  apply hinj
  rw [map_mul, map_pow, haeval, haeval]
  exact hmul

private lemma aeval_T_neg_one_comp_one_X (f : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
        (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] f) =
      MvPolynomial.aeval ![1, LaurentPolynomial.T (-1)] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private lemma aeval_T_neg_one_comp_X_one (f : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)
        (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] f) =
      MvPolynomial.aeval ![LaurentPolynomial.T (-1), 1] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Laurent-polynomial specialization recovering `M.toBasePolymatroid.exteriorPoly` from
`M.tuttePoly`: `T (|E| - r) * T_M(1, T (-1)) = toLaurent X_{P(M)}`. -/
theorem toLaurent_exteriorPoly_toBasePolymatroid (M : Matroid α) [M.Finite] :
    LaurentPolynomial.T ((M.E.ncard : ℤ) - (M.rank : ℤ)) *
        MvPolynomial.aeval ![1, LaurentPolynomial.T (-1)] M.tuttePoly =
      Polynomial.toLaurent M.toBasePolymatroid.exteriorPoly := by
  have hcard : M.toBasePolymatroid.E.card = M.E.ncard := by
    rw [toBasePolymatroid_E, Set.ncard_eq_toFinset_card M.E M.ground_finite]
  have hspec := congrArg (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ))
    (M.X_pow_rank_mul_aeval_one_X_tuttePoly)
  rw [map_mul, map_pow, Polynomial.aeval_X, LaurentPolynomial.T_pow,
    aeval_T_neg_one_comp_one_X, aeval_T_neg_one_comp_one_X] at hspec
  rw [← BasePolymatroid.toLaurent_exteriorPoly, hcard, ← hspec, ← mul_assoc,
    ← LaurentPolynomial.T_add]
  congr 2
  ring

/-- Laurent-polynomial specialization recovering `M.toBasePolymatroid.interiorPoly` from
`M.tuttePoly`: `T r * T_M(T (-1), 1) = toLaurent I_{P(M)}`. -/
theorem toLaurent_interiorPoly_toBasePolymatroid (M : Matroid α) [M.Finite] :
    LaurentPolynomial.T (M.rank : ℤ) *
        MvPolynomial.aeval ![LaurentPolynomial.T (-1), 1] M.tuttePoly =
      Polynomial.toLaurent M.toBasePolymatroid.interiorPoly := by
  have hcard : M.toBasePolymatroid.E.card = M.E.ncard := by
    rw [toBasePolymatroid_E, Set.ncard_eq_toFinset_card M.E M.ground_finite]
  have hrk_le : M.rank ≤ M.E.ncard := by
    rw [← Matroid.rk_ground]; exact M.rk_le_ncard M.ground_finite
  have hspec := congrArg (Polynomial.aeval (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ))
    (M.X_pow_corank_mul_aeval_X_one_tuttePoly)
  rw [map_mul, map_pow, Polynomial.aeval_X, LaurentPolynomial.T_pow,
    aeval_T_neg_one_comp_X_one, aeval_T_neg_one_comp_X_one] at hspec
  rw [← BasePolymatroid.toLaurent_interiorPoly, hcard, ← hspec, ← mul_assoc,
    ← LaurentPolynomial.T_add]
  congr 2
  omega

private lemma coeff_toLaurent_natCast (f : Polynomial ℤ) (k : ℕ) :
    (Polynomial.toLaurent f).coeff (k : ℤ) = f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
      Polynomial.coeff_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    simp [Nat.cast_inj, Finsupp.single_apply]

private lemma coeff_T_mul_aeval_T_neg_one (f : Polynomial ℤ) (s m : ℤ) :
    (LaurentPolynomial.T s * Polynomial.aeval (LaurentPolynomial.T (-1)) f).coeff m =
      (Polynomial.toLaurent f).coeff (s - m) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
      map_add, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.T_pow,
      Polynomial.toLaurent_C_mul_T, ← mul_assoc, LaurentPolynomial.T_mul s (LaurentPolynomial.C c),
      mul_assoc, ← LaurentPolynomial.T_add]
    have hexp : s + (n : ℤ) * -1 = s - (n : ℤ) := by ring
    rw [hexp, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have heq : (m = s - (n : ℤ)) ↔ (s - m = (n : ℤ)) := by omega
    simp [heq]

/-- Laurent-coefficient extraction of `T_M(1, X)` at `M.E.ncard - M.rank - j` recovers the `j`-th
coefficient of `M.toBasePolymatroid.exteriorPoly` for every `j : ℕ`. -/
theorem toLaurent_aeval_one_X_tuttePoly_apply (M : Matroid α) [M.Finite] (j : ℕ) :
    (Polynomial.toLaurent (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X]
        M.tuttePoly)).coeff ((M.E.ncard : ℤ) - (M.rank : ℤ) - (j : ℤ)) =
      M.toBasePolymatroid.exteriorPoly.coeff j := by
  have hL := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff (j : ℤ))
    M.toLaurent_exteriorPoly_toBasePolymatroid
  rw [← aeval_T_neg_one_comp_one_X, coeff_T_mul_aeval_T_neg_one, coeff_toLaurent_natCast] at hL
  exact hL

/-- Laurent-coefficient extraction of `T_M(X, 1)` at `M.rank - j` recovers the `j`-th coefficient
of `M.toBasePolymatroid.interiorPoly` for every `j : ℕ`. -/
theorem toLaurent_aeval_X_one_tuttePoly_apply (M : Matroid α) [M.Finite] (j : ℕ) :
    (Polynomial.toLaurent (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)]
        M.tuttePoly)).coeff ((M.rank : ℤ) - (j : ℤ)) =
      M.toBasePolymatroid.interiorPoly.coeff j := by
  have hL := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff (j : ℤ))
    M.toLaurent_interiorPoly_toBasePolymatroid
  rw [← aeval_T_neg_one_comp_X_one, coeff_T_mul_aeval_T_neg_one, coeff_toLaurent_natCast] at hL
  exact hL

/-- For `j ≤ M.E.ncard - M.rank`, the `(M.E.ncard - M.rank - j)`-th coefficient of `T_M(1, X)`
equals the `j`-th coefficient of `M.toBasePolymatroid.exteriorPoly`. -/
theorem coeff_aeval_one_X_tuttePoly_eq_coeff_exteriorPoly (M : Matroid α) [M.Finite] {j : ℕ}
    (hj : j ≤ M.E.ncard - M.rank) :
    (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly).coeff
        (M.E.ncard - M.rank - j) =
      M.toBasePolymatroid.exteriorPoly.coeff j := by
  have hrk_le : M.rank ≤ M.E.ncard := by
    rw [← Matroid.rk_ground]; exact M.rk_le_ncard M.ground_finite
  rw [← coeff_toLaurent_natCast,
    show ((M.E.ncard - M.rank - j : ℕ) : ℤ) = (M.E.ncard : ℤ) - (M.rank : ℤ) - (j : ℤ) by omega,
    toLaurent_aeval_one_X_tuttePoly_apply]

/-- For `j ≤ M.rank`, the `(M.rank - j)`-th coefficient of `T_M(X, 1)` equals the `j`-th
coefficient of `M.toBasePolymatroid.interiorPoly`. -/
theorem coeff_aeval_X_one_tuttePoly_eq_coeff_interiorPoly (M : Matroid α) [M.Finite] {j : ℕ}
    (hj : j ≤ M.rank) :
    (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly).coeff (M.rank - j) =
      M.toBasePolymatroid.interiorPoly.coeff j := by
  rw [← coeff_toLaurent_natCast,
    show ((M.rank - j : ℕ) : ℤ) = (M.rank : ℤ) - (j : ℤ) by omega,
    toLaurent_aeval_X_one_tuttePoly_apply]

private lemma coeff_toLaurent_eq_zero_of_neg (f : Polynomial ℤ) {z : ℤ} (hz : z < 0) :
    (Polynomial.toLaurent f).coeff z = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, hp, hq, add_zero]
  | monomial n c =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · omega
    · rfl

/-- Degree bound for the exterior polynomial of `M.toBasePolymatroid`: its `natDegree` is at most
the corank `M.E.ncard - M.rank`. -/
theorem natDegree_exteriorPoly_toBasePolymatroid_le (M : Matroid α) [M.Finite] :
    M.toBasePolymatroid.exteriorPoly.natDegree ≤ M.E.ncard - M.rank := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  have hrk_le : M.rank ≤ M.E.ncard := by
    rw [← Matroid.rk_ground]; exact M.rk_le_ncard M.ground_finite
  rw [← M.toLaurent_aeval_one_X_tuttePoly_apply j]
  exact coeff_toLaurent_eq_zero_of_neg _ (by omega)

/-- Degree bound for the interior polynomial of `M.toBasePolymatroid`: its `natDegree` is at most
`M.rank`. -/
theorem natDegree_interiorPoly_toBasePolymatroid_le (M : Matroid α) [M.Finite] :
    M.toBasePolymatroid.interiorPoly.natDegree ≤ M.rank := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  rw [← M.toLaurent_aeval_X_one_tuttePoly_apply j]
  exact coeff_toLaurent_eq_zero_of_neg _ (by omega)

end Specialization

end Matroid
