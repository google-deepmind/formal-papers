module

public import Mathlib.Order.Hom.PowersetCard

import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Sort

/-!
# Strictly Increasing Multi-Indices and Koszul Signs

This module develops the combinatorics of strictly increasing multi-indices (`β ↪o α` and
`Fin k ↪o α`) and Koszul insertion and deletion signs on finite subsets of linear orders:

1. **Strictly increasing multi-indices (`OrderEmbedding`)**: decidable equality on `β ↪o α` for
   finite `β`, the image finset `OrderEmbedding.rangeFinset`, bridges to
   `Set.powersetCard.ofFinEmbEquiv` and `Finset.powersetCard`, binomial cardinality formulas
   `Nat.card (Fin k ↪o α) = (Nat.card α).choose k` and
   `Fintype.card (Fin k ↪o α) = (Fintype.card α).choose k`, and index omission
   `OrderEmbedding.omitIndex` with unique-extension (`∃!`) and rank-count identities.
2. **Koszul signs (`Finset.koszulSign`)**: multiplicative sign `(-1) ^ #{x ∈ s | x < i}` valued in
   any `[Monoid R] [HasDistribNeg R]`, insertion and deletion laws, orientation-separation
   witnesses, and the three ring-valued Koszul anticommutation identities for insertion-deletion,
   double insertion, and double deletion.

## Main declarations

- `OrderEmbedding.instDecidableEqOfFintype`, `OrderEmbedding.rangeFinset`,
  `OrderEmbedding.orderEmbPowersetCardEquiv`, `OrderEmbedding.natCard_orderEmb_fin`,
  `OrderEmbedding.card_orderEmb_fin`, `OrderEmbedding.omitIndex`,
  `OrderEmbedding.existsUnique_omitIndex_eq_of_notMem`: finite-image finsets, fixed-cardinality
  subset equivalences, binomial cardinalities, and entry omission with unique extension.
- `Finset.koszulSign`, `Finset.koszulSign_eq_neg_one_pow_of_omitIndex_eq`,
  `Finset.koszulSign_singleton_ne_of_lt`, `Finset.koszulSign_anticomm`,
  `Finset.koszulSign_insert_insert_anticomm`, `Finset.koszulSign_erase_erase_anticomm`: Koszul
  signs, orientation separation, and the three anticommutation identities.
-/
@[expose] public section

open scoped Finset

namespace OrderEmbedding

section DecidableEq

/-- Decidable equality on order embeddings `β ↪o α` from a finite preorder `β` into a preorder `α`
with decidable equality, decided by pointwise equality on `β`. -/
instance instDecidableEqOfFintype {β α : Type*} [Fintype β] [Preorder β] [Preorder α]
    [DecidableEq α] : DecidableEq (β ↪o α) :=
  fun σ τ ↦ decidable_of_iff (∀ i, σ i = τ i) DFunLike.ext_iff.symm

end DecidableEq

section RangeFinsetPreorder

variable {β α : Type*} [Fintype β] [Preorder β] [Preorder α]

/-- The image of an order embedding `σ : β ↪o α` from a finite preorder `β` into a preorder `α` as
a finite subset of `α`. -/
def rangeFinset (σ : β ↪o α) : Finset α :=
  Finset.univ.map σ.toEmbedding

/-- Definitional unfolding of `OrderEmbedding.rangeFinset` as `Finset.univ.map σ.toEmbedding`. -/
lemma rangeFinset_def (σ : β ↪o α) : σ.rangeFinset = Finset.univ.map σ.toEmbedding := rfl

/-- The range finset of `σ : β ↪o α` has cardinality `Fintype.card β`. -/
@[simp, grind =]
lemma card_rangeFinset (σ : β ↪o α) :
    #σ.rangeFinset = Fintype.card β := by
  simp [rangeFinset_def]

/-- An element `a : α` belongs to `σ.rangeFinset` if and only if `σ i = a` for some `i : β`. -/
@[simp, grind =]
lemma mem_rangeFinset_iff (σ : β ↪o α) (a : α) :
    a ∈ σ.rangeFinset ↔ ∃ i : β, σ i = a := by
  simp [rangeFinset_def]

end RangeFinsetPreorder

section FinPreorder

variable {α : Type*} [Preorder α]

/-- The range finset of an order embedding `σ : Fin k ↪o α` has cardinality `k`. -/
@[grind =]
lemma card_rangeFinset_fin {k : ℕ} (σ : Fin k ↪o α) :
    #σ.rangeFinset = k := by
  simp

/-- Existence of an order embedding `σ : Fin k ↪o α` into a finite preorder `α` implies
`k ≤ Fintype.card α`. -/
theorem card_le_of_orderEmb [Fintype α] {k : ℕ} (σ : Fin k ↪o α) :
    k ≤ Fintype.card α := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective σ σ.injective

/-- The order embedding `Fin k ↪o α` obtained from `σ : Fin (k + 1) ↪o α` by omitting its `j`-th
entry. -/
def omitIndex {k : ℕ} (σ : Fin (k + 1) ↪o α) (j : Fin (k + 1)) : Fin k ↪o α :=
  (Fin.succAboveOrderEmb j).trans σ

/-- Definitional unfolding of `OrderEmbedding.omitIndex` via `Fin.succAboveOrderEmb`. -/
lemma omitIndex_def {k : ℕ} (σ : Fin (k + 1) ↪o α) (j : Fin (k + 1)) :
    σ.omitIndex j = (Fin.succAboveOrderEmb j).trans σ := rfl

/-- Pointwise evaluation of `OrderEmbedding.omitIndex`: `(σ.omitIndex j) i = σ (j.succAbove i)`. -/
@[simp, grind =]
lemma omitIndex_apply {k : ℕ} (σ : Fin (k + 1) ↪o α) (j : Fin (k + 1)) (i : Fin k) :
    σ.omitIndex j i = σ (j.succAbove i) :=
  rfl

/-- The omitted entry `σ j` does not belong to `(σ.omitIndex j).rangeFinset`. -/
lemma apply_notMem_rangeFinset_omitIndex {k : ℕ} (σ : Fin (k + 1) ↪o α) (j : Fin (k + 1)) :
    σ j ∉ (σ.omitIndex j).rangeFinset := by
  rw [mem_rangeFinset_iff]
  rintro ⟨i, hi⟩
  exact Fin.succAbove_ne j i (σ.injective hi)

end FinPreorder

section OmitIndexDecidableEq

variable {α : Type*} [Preorder α] [DecidableEq α]

/-- Omitting the `j`-th entry of `σ : Fin (k + 1) ↪o α` erases `σ j` from `σ.rangeFinset`. -/
lemma rangeFinset_omitIndex {k : ℕ} (σ : Fin (k + 1) ↪o α) (j : Fin (k + 1)) :
    (σ.omitIndex j).rangeFinset = σ.rangeFinset.erase (σ j) := by
  ext x
  simp only [mem_rangeFinset_iff, omitIndex_apply, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σ.injective.ne (Fin.succAbove_ne j i), j.succAbove i, rfl⟩
  · rintro ⟨hne, l, rfl⟩
    have hlj : l ≠ j := fun h ↦ hne (congrArg σ h)
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hlj
    exact ⟨i, rfl⟩

/-- Reinserting the omitted `j`-th entry `σ j` into `(σ.omitIndex j).rangeFinset` recovers
`σ.rangeFinset`. -/
lemma insert_apply_rangeFinset_omitIndex {k : ℕ} (σ : Fin (k + 1) ↪o α) (j : Fin (k + 1)) :
    insert (σ j) (σ.omitIndex j).rangeFinset = σ.rangeFinset := by
  rw [rangeFinset_omitIndex, Finset.insert_erase ((mem_rangeFinset_iff σ (σ j)).mpr ⟨j, rfl⟩)]

end OmitIndexDecidableEq

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- Sorting a `k`-element finset `s : Finset α` via `Finset.orderEmbOfFin` has range finset `s`. -/
@[simp, grind =]
lemma rangeFinset_orderEmbOfFin {k : ℕ} (s : Finset α) (h : #s = k) :
    (s.orderEmbOfFin h).rangeFinset = s := by
  ext a
  simp [rangeFinset_def]

/-- Two strictly increasing multi-indices `σ, τ : Fin k ↪o α` into a linear order `α` have the
same range finset if and only if `σ = τ`. -/
@[simp, grind =]
lemma rangeFinset_eq_iff {k : ℕ} (σ τ : Fin k ↪o α) :
    σ.rangeFinset = τ.rangeFinset ↔ σ = τ := by
  constructor
  · intro h
    have hσ := Finset.orderEmbOfFin_unique' (card_rangeFinset_fin σ)
      fun x ↦ (mem_rangeFinset_iff σ (σ x)).mpr ⟨x, rfl⟩
    have hτ := Finset.orderEmbOfFin_unique' (card_rangeFinset_fin σ)
      fun x ↦ h.symm ▸ (mem_rangeFinset_iff τ (τ x)).mpr ⟨x, rfl⟩
    exact hσ.trans hτ.symm
  · rintro rfl
    rfl

/-- The underlying finset of `Set.powersetCard.ofFinEmbEquiv σ` coincides with `σ.rangeFinset`. -/
@[simp]
lemma val_ofFinEmbEquiv_eq_rangeFinset {k : ℕ} (σ : Fin k ↪o α) :
    (Set.powersetCard.ofFinEmbEquiv σ).val = σ.rangeFinset := by
  rw [Set.powersetCard.ofFinEmbEquiv_apply, Set.powersetCard.val_ofFinEmb, rangeFinset_def]

end LinearOrder

/-- For any linearly ordered type `α`, the `Nat.card`-cardinality of `Fin k ↪o α` equals
`(Nat.card α).choose k` (taking value `1` when `k = 0`, and `0` when `α` is infinite and
`1 ≤ k`). -/
theorem natCard_orderEmb_fin (α : Type*) [LinearOrder α] (k : ℕ) :
    Nat.card (Fin k ↪o α) = (Nat.card α).choose k := by
  rw [Nat.card_congr Set.powersetCard.ofFinEmbEquiv, Set.powersetCard.card]

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- For any `τ : Fin k ↪o α` into a linear order `α` and any `a ∉ τ.rangeFinset`, there exist
`σ : Fin (k + 1) ↪o α` and `j : Fin (k + 1)` such that `σ.omitIndex j = τ` and `σ j = a`. -/
lemma exists_omitIndex_eq_of_notMem {k : ℕ} (τ : Fin k ↪o α) {a : α}
    (ha : a ∉ τ.rangeFinset) :
    ∃ (σ : Fin (k + 1) ↪o α) (j : Fin (k + 1)), σ.omitIndex j = τ ∧ σ j = a := by
  have hcard : #(insert a τ.rangeFinset) = k + 1 := by
    rw [Finset.card_insert_of_notMem ha, card_rangeFinset_fin]
  let σ : Fin (k + 1) ↪o α := (insert a τ.rangeFinset).orderEmbOfFin hcard
  have hrange : σ.rangeFinset = insert a τ.rangeFinset := rangeFinset_orderEmbOfFin _ _
  have ha_mem : a ∈ σ.rangeFinset := hrange ▸ Finset.mem_insert_self a τ.rangeFinset
  obtain ⟨j, hj⟩ := (mem_rangeFinset_iff σ a).mp ha_mem
  refine ⟨σ, j, ?_, hj⟩
  apply (rangeFinset_eq_iff _ _).mp
  rw [rangeFinset_omitIndex, hj, hrange, Finset.erase_insert ha]

/-- Uniqueness of decomposing a strictly increasing multi-index `σ : Fin (k + 1) ↪o α` into an
omitted entry `σ j` and the remaining multi-index `σ.omitIndex j`. -/
lemma omitIndex_apply_eq_iff {k : ℕ} {σ₁ σ₂ : Fin (k + 1) ↪o α} {j₁ j₂ : Fin (k + 1)} :
    σ₁.omitIndex j₁ = σ₂.omitIndex j₂ ∧ σ₁ j₁ = σ₂ j₂ ↔ σ₁ = σ₂ ∧ j₁ = j₂ := by
  constructor
  · rintro ⟨homit, hval⟩
    have hr : σ₁.rangeFinset = σ₂.rangeFinset := by
      rw [← insert_apply_rangeFinset_omitIndex σ₁ j₁,
        ← insert_apply_rangeFinset_omitIndex σ₂ j₂, homit, hval]
    have hσ : σ₁ = σ₂ := (rangeFinset_eq_iff σ₁ σ₂).mp hr
    subst hσ
    exact ⟨rfl, σ₁.injective hval⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- If `σ.omitIndex j = τ` and `σ j = a`, then `σ.rangeFinset = insert a τ.rangeFinset`. -/
lemma rangeFinset_eq_insert_of_omitIndex_eq {k : ℕ} {σ : Fin (k + 1) ↪o α} {j : Fin (k + 1)}
    {τ : Fin k ↪o α} {a : α} (hτ : σ.omitIndex j = τ) (ha : σ j = a) :
    σ.rangeFinset = insert a τ.rangeFinset := by
  rw [← insert_apply_rangeFinset_omitIndex σ j, hτ, ha]

/-- For every `τ : Fin k ↪o α` into a linear order `α` and every `a ∉ τ.rangeFinset`, there exists
a unique pair `(σ, j) : (Fin (k + 1) ↪o α) × Fin (k + 1)` with `σ.omitIndex j = τ` and
`σ j = a`. -/
theorem existsUnique_omitIndex_eq_of_notMem {k : ℕ} (τ : Fin k ↪o α) {a : α}
    (ha : a ∉ τ.rangeFinset) :
    ∃! p : (Fin (k + 1) ↪o α) × Fin (k + 1), p.1.omitIndex p.2 = τ ∧ p.1 p.2 = a := by
  obtain ⟨σ, j, hτ, hj⟩ := exists_omitIndex_eq_of_notMem τ ha
  refine ⟨(σ, j), ⟨hτ, hj⟩, ?_⟩
  rintro ⟨σ', j'⟩ ⟨hτ', hj'⟩
  obtain ⟨rfl, rfl⟩ := omitIndex_apply_eq_iff.mp ⟨hτ'.trans hτ.symm, hj'.trans hj.symm⟩
  rfl

/-- For a strictly increasing multi-index `σ : Fin k ↪o α` into a linear order `α` and position
`j : Fin k`, exactly `j` elements of `σ.rangeFinset` are strictly less than `σ j`. -/
@[simp]
lemma card_filter_lt_rangeFinset_apply {k : ℕ} (σ : Fin k ↪o α) (j : Fin k) :
    #{x ∈ σ.rangeFinset | x < σ j} = j.val := by
  have hσ := Finset.orderEmbOfFin_unique' (card_rangeFinset_fin σ)
    fun x ↦ (mem_rangeFinset_iff σ (σ x)).mpr ⟨x, rfl⟩
  have hσj : σ j = σ.rangeFinset.orderEmbOfFin (card_rangeFinset_fin σ) j :=
    DFunLike.congr_fun hσ j
  rw [hσj]
  exact σ.rangeFinset.card_filter_lt_orderEmbOfFin (card_rangeFinset_fin σ) j

end LinearOrder

section FintypeLinearOrder

/-- Canonical equivalence between strictly increasing multi-indices `Fin k ↪o α` and `k`-element
finsets in `(Finset.univ : Finset α).powersetCard k` for a finite linear order `α`. -/
def orderEmbPowersetCardEquiv (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    (Fin k ↪o α) ≃ {s : Finset α // s ∈ (Finset.univ : Finset α).powersetCard k} where
  toFun σ := ⟨σ.rangeFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
  invFun s := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
  left_inv σ := (rangeFinset_eq_iff _ _).mp (rangeFinset_orderEmbOfFin _ _)
  right_inv s := Subtype.ext (rangeFinset_orderEmbOfFin _ _)

/-- Forward evaluation of `OrderEmbedding.orderEmbPowersetCardEquiv` sends `σ` to
`σ.rangeFinset`. -/
@[simp, grind =]
lemma orderEmbPowersetCardEquiv_apply {α : Type*} [Fintype α] [LinearOrder α] {k : ℕ}
    (σ : Fin k ↪o α) :
    orderEmbPowersetCardEquiv α k σ =
      ⟨σ.rangeFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩ :=
  rfl

/-- Inverse evaluation of `OrderEmbedding.orderEmbPowersetCardEquiv` sorts a `k`-element finset via
`Finset.orderEmbOfFin`. -/
@[simp, grind =]
lemma orderEmbPowersetCardEquiv_symm_apply {α : Type*} [Fintype α] [LinearOrder α] {k : ℕ}
    (s : {s : Finset α // s ∈ (Finset.univ : Finset α).powersetCard k}) :
    (orderEmbPowersetCardEquiv α k).symm s =
      s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 :=
  rfl

/-- The number of strictly increasing multi-indices `Fin k ↪o α` into a finite linear order `α` is
`(Fintype.card α).choose k`. -/
@[grind =]
theorem card_orderEmb_fin (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    Fintype.card (Fin k ↪o α) = (Fintype.card α).choose k := by
  rw [Fintype.card_congr (orderEmbPowersetCardEquiv α k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ]

/-- The number of strictly increasing multi-indices `Fin k ↪o Fin m` is `m.choose k`. -/
@[simp, grind =]
theorem card_orderEmb_fin_fin (m k : ℕ) :
    Fintype.card (Fin k ↪o Fin m) = m.choose k := by
  rw [card_orderEmb_fin, Fintype.card_fin]

end FintypeLinearOrder

end OrderEmbedding

namespace Finset

section Monoid

variable {α R : Type*} [LinearOrder α] [Monoid R] [HasDistribNeg R]

/-- The Koszul sign `(-1) ^ #{x ∈ s | x < i} ∈ R` associated to inserting or deleting `i : α` in
a finite subset `s : Finset α` of a linear order. -/
def koszulSign (s : Finset α) (i : α) : R :=
  (-1 : R) ^ #{x ∈ s | x < i}

/-- Definitional unfolding of `Finset.koszulSign`. -/
lemma koszulSign_def (s : Finset α) :
    (s.koszulSign : α → R) = fun i ↦ (-1 : R) ^ #{x ∈ s | x < i} := rfl

/-- Pointwise formula `(s.koszulSign i : R) = (-1 : R) ^ #{x ∈ s | x < i}`. -/
@[grind =]
lemma koszulSign_apply (s : Finset α) (i : α) :
    (s.koszulSign i : R) = (-1 : R) ^ #{x ∈ s | x < i} := rfl

/-- The Koszul sign of any element relative to the empty finset `∅` is `1`. -/
@[simp, grind =]
lemma koszulSign_empty (i : α) :
    ((∅ : Finset α).koszulSign i : R) = 1 := by
  simp [koszulSign_apply]

/-- For `σ : Fin k ↪o α` and `j : Fin k`, the Koszul sign of `σ j` relative to `σ.rangeFinset`
equals `(-1) ^ j.1`. -/
@[simp, grind =]
lemma koszulSign_rangeFinset_apply {k : ℕ} (σ : Fin k ↪o α) (j : Fin k) :
    (σ.rangeFinset.koszulSign (σ j) : R) = (-1 : R) ^ j.val := by
  rw [koszulSign_apply, OrderEmbedding.card_filter_lt_rangeFinset_apply]

/-- Erasing `i` from `s` leaves the Koszul sign at `i` unchanged. -/
@[simp, grind =]
lemma koszulSign_erase_self (s : Finset α) (i : α) :
    ((s.erase i).koszulSign i : R) = s.koszulSign i := by
  have hi : i ∉ {x ∈ s | x < i} := fun h ↦ lt_irrefl i (mem_filter.mp h).2
  rw [koszulSign_apply, koszulSign_apply, filter_erase, erase_eq_of_notMem hi]

/-- Inserting `i` into `s` leaves the Koszul sign at `i` unchanged. -/
@[simp, grind =]
lemma koszulSign_insert_self (s : Finset α) (i : α) :
    ((insert i s).koszulSign i : R) = s.koszulSign i := by
  rw [koszulSign_apply, koszulSign_apply, filter_insert, ite_eq_right (lt_irrefl i)]

/-- If `σ.omitIndex j = τ` and `σ j = a`, then the Koszul sign of `a` relative to `τ.rangeFinset`
equals `(-1) ^ j.1`. -/
lemma koszulSign_eq_neg_one_pow_of_omitIndex_eq {k : ℕ} {σ : Fin (k + 1) ↪o α}
    {j : Fin (k + 1)} {τ : Fin k ↪o α} {a : α} (hτ : σ.omitIndex j = τ) (ha : σ j = a) :
    (τ.rangeFinset.koszulSign a : R) = (-1 : R) ^ j.val := by
  rw [← hτ, ← ha, OrderEmbedding.rangeFinset_omitIndex, koszulSign_erase_self,
    koszulSign_rangeFinset_apply]

/-- Every Koszul sign has self-product `1`. -/
@[simp, grind =]
lemma koszulSign_mul_self (s : Finset α) (i : α) :
    (s.koszulSign i : R) * s.koszulSign i = 1 := by
  have hsq : (-1 : R) ^ 2 = 1 := by simp [sq]
  rw [koszulSign_apply, ← pow_add, ← two_mul, pow_mul, hsq, one_pow]

/-- Every Koszul sign squares to `1`. -/
@[simp, grind =]
lemma koszulSign_sq (s : Finset α) (i : α) :
    (s.koszulSign i : R) ^ 2 = 1 := by
  rw [sq, koszulSign_mul_self]

/-- Inserting an element `i ∉ s` strictly below `j` negates the Koszul sign at `j`. -/
lemma koszulSign_insert_of_lt (s : Finset α) {i j : α} (hi : i ∉ s) (hij : i < j) :
    ((insert i s).koszulSign j : R) = -s.koszulSign j := by
  have hi' : i ∉ {x ∈ s | x < j} := fun h ↦ hi (mem_filter.mp h).1
  rw [koszulSign_apply, koszulSign_apply, filter_insert, ite_eq_left hij, card_insert_of_notMem hi',
    pow_succ]
  simp only [mul_neg, mul_one]

/-- Inserting an element `i` strictly above `j` leaves the Koszul sign at `j` unchanged. -/
lemma koszulSign_insert_of_gt (s : Finset α) {i j : α} (hij : j < i) :
    ((insert i s).koszulSign j : R) = s.koszulSign j := by
  rw [koszulSign_apply, koszulSign_apply, filter_insert, ite_eq_right hij.not_gt]

/-- Erasing an element `j` strictly above `i` leaves the Koszul sign at `i` unchanged. -/
lemma koszulSign_erase_of_lt (s : Finset α) {i j : α} (hij : i < j) :
    ((s.erase j).koszulSign i : R) = s.koszulSign i := by
  have hj : j ∉ {x ∈ s | x < i} := fun h ↦ hij.not_gt (mem_filter.mp h).2
  rw [koszulSign_apply, koszulSign_apply, filter_erase, erase_eq_of_notMem hj]

/-- Erasing an element `j ∈ s` strictly below `i` negates the Koszul sign at `i`. -/
lemma koszulSign_erase_of_gt (s : Finset α) {i j : α} (hj : j ∈ s) (hij : j < i) :
    ((s.erase j).koszulSign i : R) = -s.koszulSign i := by
  have h := koszulSign_insert_of_lt (R := R) (s.erase j) (notMem_erase j s) hij
  rw [insert_erase hj] at h
  rw [h, neg_neg]

/-- For `a < b`, the Koszul sign of `b` relative to the singleton `{a}` is `-1`. -/
lemma koszulSign_singleton_of_lt {a b : α} (hab : a < b) :
    (({a} : Finset α).koszulSign b : R) = -1 := by
  rw [← insert_empty, koszulSign_insert_of_lt ∅ (notMem_empty a) hab, koszulSign_empty]

/-- For `b < a`, the Koszul sign of `b` relative to the singleton `{a}` is `1`. -/
lemma koszulSign_singleton_of_gt {a b : α} (hab : b < a) :
    (({a} : Finset α).koszulSign b : R) = 1 := by
  rw [← insert_empty, koszulSign_insert_of_gt ∅ hab, koszulSign_empty]

/-- When `a < b` and `(-1 : R) ≠ 1`, the Koszul sign of `b` relative to `{a}` is distinct from its
Koszul sign relative to `∅`. -/
lemma koszulSign_singleton_ne_koszulSign_empty {a b : α} (hab : a < b) (hneg : (-1 : R) ≠ 1) :
    (({a} : Finset α).koszulSign b : R) ≠ (∅ : Finset α).koszulSign b := by
  rw [koszulSign_singleton_of_lt hab, koszulSign_empty]
  exact hneg

/-- Orientation separation for Koszul signs: when `a < b` and `(-1 : R) ≠ 1`,
`({a} : Finset α).koszulSign b ≠ ({b} : Finset α).koszulSign a`. -/
lemma koszulSign_singleton_ne_of_lt {a b : α} (hab : a < b) (hneg : (-1 : R) ≠ 1) :
    (({a} : Finset α).koszulSign b : R) ≠ ({b} : Finset α).koszulSign a := by
  rw [koszulSign_singleton_of_lt hab, koszulSign_singleton_of_gt hab]
  exact hneg

/-- On any nontrivial linear order `α`, there exist `s : Finset α` and `i : α` with
`s.koszulSign i = -1`. -/
lemma exists_koszulSign_eq_neg_one [Nontrivial α] :
    ∃ (s : Finset α) (i : α), (s.koszulSign i : R) = -1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  rcases hab.lt_or_gt with hlt | hgt
  · exact ⟨{a}, b, koszulSign_singleton_of_lt hlt⟩
  · exact ⟨{b}, a, koszulSign_singleton_of_lt hgt⟩

/-- On any nontrivial linear order `α`, there exist distinct elements `a, b : α` realizing opposite
singleton Koszul signs `({a}).koszulSign b = -1` and `({b}).koszulSign a = 1`. -/
theorem exists_koszulSign_eq_neg_one_and_eq_one [Nontrivial α] :
    ∃ a b : α, a < b ∧ (({a} : Finset α).koszulSign b : R) = -1 ∧
      (({b} : Finset α).koszulSign a : R) = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  rcases hab.lt_or_gt with hlt | hgt
  · exact ⟨a, b, hlt, koszulSign_singleton_of_lt hlt, koszulSign_singleton_of_gt hlt⟩
  · exact ⟨b, a, hgt, koszulSign_singleton_of_lt hgt, koszulSign_singleton_of_gt hgt⟩

end Monoid

section Ring

variable {α R : Type*} [LinearOrder α] [Ring R]

/-- Koszul sign anticommutation identity for inserting `a ∉ s` and deleting `b ∈ s`. -/
theorem koszulSign_anticomm {s : Finset α} {a b : α} (ha : a ∉ s) (hb : b ∈ s) :
    (s.koszulSign a : R) * (insert a s).koszulSign b +
      s.koszulSign b * (s.erase b).koszulSign a = 0 := by
  simp only [koszulSign_apply]
  rw [neg_one_pow_card_filter_lt_mul_insert ha hb, neg_add_cancel]

/-- Koszul sign anticommutation identity for inserting two distinct new elements `a, b ∉ s`. -/
theorem koszulSign_insert_insert_anticomm {s : Finset α} {a b : α} (ha : a ∉ s) (hb : b ∉ s)
    (hab : a ≠ b) :
    (s.koszulSign a : R) * (insert a s).koszulSign b +
      s.koszulSign b * (insert b s).koszulSign a = 0 := by
  simp only [koszulSign_apply]
  rw [neg_one_pow_card_filter_lt_mul_insert_insert ha hb hab, neg_add_cancel]

/-- Koszul sign anticommutation identity for deleting two distinct elements `a, b ∈ s`. -/
theorem koszulSign_erase_erase_anticomm {s : Finset α} {a b : α} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) :
    (s.koszulSign a : R) * (s.erase a).koszulSign b +
      s.koszulSign b * (s.erase b).koszulSign a = 0 := by
  simp only [koszulSign_apply]
  rw [neg_one_pow_card_filter_lt_mul_erase ha hb hab, neg_add_cancel]

end Ring

end Finset
