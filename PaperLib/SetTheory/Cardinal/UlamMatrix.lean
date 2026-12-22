module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.Filter.CardinalInter
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ulam Matrices, Banach–Kuratowski–Ulam Vanishing, and Countable Dirac Representations

This module develops Ulam matrices on sets of cardinality at most `ℵ₁`, proves the
Banach–Kuratowski–Ulam measure-vanishing theorem and its countably complete ultrafilter
non-existence corollary, and establishes countable Dirac probability representations and bounded
series integration on discrete measurable spaces of cardinality at most `ℵ₁`, together with Borel
sharpness on `ℝ`.

## Main declarations

- `Set.IsUlamMatrix`, `Set.ulamMatrixAlephOne`, `Set.ulamMatrixOfCardEqAlephOne`,
  `Set.ulamMatrixOfCardLeAlephOne`: Ulam matrix predicate and explicit constructions up to `ℵ₁`.
- `Set.IsUlamMatrix.exists_forall_measure_eq_zero`,
  `Set.IsUlamMatrix.measure_eq_zero_of_uncountable`,
  `MeasureTheory.Measure.eq_zero_of_card_le_aleph_one`: Banach–Kuratowski–Ulam measure vanishing.
- `Set.IsUlamMatrix.not_countableInterFilter_ultrafilter`,
  `Ultrafilter.not_countableInterFilter_of_card_le_aleph_one`,
  `Ultrafilter.not_cardinalInterFilter_aleph_one_of_card_le_aleph_one`: non-existence of countably
  complete nonprincipal ultrafilters on carriers of cardinality at most `ℵ₁`.
- `MeasureTheory.Measure.IsCountableDiracProbRep`,
  `MeasureTheory.Measure.exists_isCountableDiracProbRep_of_card_le_aleph_one`,
  `MeasureTheory.Measure.exists_diracProbRep_and_integral_of_card_le_aleph_one`,
  `MeasureTheory.Measure.borel_sharpness_volume_restrict_Icc_zero_one`: countable Dirac probability
  representations, bounded Bochner series integration, and Borel sharpness on `ℝ`.
-/

public section

open scoped ENNReal NNReal
open Cardinal Filter MeasureTheory

universe u

private lemma uncountable_aleph_one_toType : Uncountable (ℵ₁ : Cardinal.{u}).ord.ToType := by
  rw [← aleph0_lt_mk_iff, mk_ord_toType]
  exact aleph0_lt_aleph_one

/-! ### Part 1: Ulam matrices, functoriality, and constructions up to `ℵ₁` -/

namespace Set

/-- An Ulam matrix on a carrier type `Ω` indexed by `ℕ × I` is a family `A : ℕ → I → Set Ω` such
that each row `n : ℕ` consists of pairwise disjoint subsets and each column `i : I` has countable
complement `Set.univ \ ⋃ n : ℕ, A n i`. -/
def IsUlamMatrix {I Ω : Type*} (A : ℕ → I → Set Ω) : Prop :=
  (∀ n : ℕ, Pairwise fun i j ↦ Disjoint (A n i) (A n j)) ∧
    ∀ i : I, (Set.univ \ ⋃ n : ℕ, A n i).Countable

lemma isUlamMatrix_def {I Ω : Type*} (A : ℕ → I → Set Ω) :
    IsUlamMatrix A =
      ((∀ n : ℕ, Pairwise fun i j ↦ Disjoint (A n i) (A n j)) ∧
        ∀ i : I, (Set.univ \ ⋃ n : ℕ, A n i).Countable) := by rfl

@[simp, grind =]
lemma isUlamMatrix_iff {I Ω : Type*} {A : ℕ → I → Set Ω} :
    IsUlamMatrix A ↔
      (∀ n : ℕ, Pairwise fun i j ↦ Disjoint (A n i) (A n j)) ∧
        ∀ i : I, (Set.univ \ ⋃ n : ℕ, A n i).Countable := by rfl

/-- Equivalent characterization of `Set.IsUlamMatrix` using set complements `(⋃ n, A n i)ᶜ`. -/
theorem isUlamMatrix_iff_compl {I Ω : Type*} {A : ℕ → I → Set Ω} :
    IsUlamMatrix A ↔
      (∀ n : ℕ, Pairwise fun i j ↦ Disjoint (A n i) (A n j)) ∧
        ∀ i : I, (⋃ n : ℕ, A n i)ᶜ.Countable := by
  simp only [isUlamMatrix_iff, compl_eq_univ_sdiff]

lemma IsUlamMatrix.pairwise_disjoint {I Ω : Type*} {A : ℕ → I → Set Ω}
    (hA : IsUlamMatrix A) (n : ℕ) : Pairwise fun i j ↦ Disjoint (A n i) (A n j) :=
  hA.1 n

lemma IsUlamMatrix.disjoint {I Ω : Type*} {A : ℕ → I → Set Ω}
    (hA : IsUlamMatrix A) (n : ℕ) {i j : I} (hij : i ≠ j) : Disjoint (A n i) (A n j) :=
  hA.1 n hij

lemma IsUlamMatrix.countable_univ_diff_iUnion {I Ω : Type*} {A : ℕ → I → Set Ω}
    (hA : IsUlamMatrix A) (i : I) : (Set.univ \ ⋃ n : ℕ, A n i).Countable :=
  hA.2 i

lemma IsUlamMatrix.countable_compl_iUnion {I Ω : Type*} {A : ℕ → I → Set Ω}
    (hA : IsUlamMatrix A) (i : I) : (⋃ n : ℕ, A n i)ᶜ.Countable := by
  rw [compl_eq_univ_sdiff]
  exact hA.2 i

/-- Pulling back the column index of an Ulam matrix along an injection preserves
`Set.IsUlamMatrix`. -/
theorem IsUlamMatrix.comp_injective {I J Ω : Type*} {A : ℕ → I → Set Ω}
    (hA : IsUlamMatrix A) {g : J → I} (hg : Function.Injective g) :
    IsUlamMatrix fun n j ↦ A n (g j) :=
  ⟨fun n _ _ hij ↦ hA.disjoint n (hg.ne hij), fun j ↦ hA.countable_univ_diff_iUnion (g j)⟩

/-- Reindexing columns of `A : ℕ → I → Set Ω` along an equivalence `J ≃ I` preserves and reflects
`Set.IsUlamMatrix`. -/
theorem isUlamMatrix_comp_equiv_iff {I J Ω : Type*} (e : J ≃ I) {A : ℕ → I → Set Ω} :
    IsUlamMatrix (fun n j ↦ A n (e j)) ↔ IsUlamMatrix A :=
  ⟨fun h ↦ by simpa [e.apply_symm_apply] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Pulling back carrier subsets along a bijection `Ω' ≃ Ω` preserves `Set.IsUlamMatrix`. -/
theorem IsUlamMatrix.preimage_equiv {I Ω Ω' : Type*} {A : ℕ → I → Set Ω}
    (hA : IsUlamMatrix A) (e : Ω' ≃ Ω) :
    IsUlamMatrix fun n i ↦ e ⁻¹' A n i := by
  refine ⟨fun n _ _ hij ↦ (hA.disjoint n hij).preimage e, fun i ↦ ?_⟩
  have hpre : Set.univ \ (⋃ n : ℕ, e ⁻¹' A n i) = e.symm '' (Set.univ \ ⋃ n : ℕ, A n i) := by
    ext x
    simp
  rw [hpre]
  exact (hA.countable_univ_diff_iUnion i).image e.symm

/-- Pulling back carrier subsets along a bijection `Ω' ≃ Ω` preserves and reflects
`Set.IsUlamMatrix`. -/
theorem isUlamMatrix_preimage_equiv_iff {I Ω Ω' : Type*} (e : Ω' ≃ Ω) {A : ℕ → I → Set Ω} :
    IsUlamMatrix (fun n i ↦ e ⁻¹' A n i) ↔ IsUlamMatrix A :=
  ⟨fun h ↦ by simpa [e.apply_symm_apply] using h.preimage_equiv e.symm,
    fun h ↦ h.preimage_equiv e⟩

/-- Every strict initial segment `Set.Iio β` of `(ℵ₁ : Cardinal.{u}).ord.ToType` is countable. -/
theorem countable_Iio_aleph_one_toType (β : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    (Iio β).Countable := by
  have hlt : #(Iio β) < (ℵ₁ : Cardinal.{u}) := by
    have h := Cardinal.mk_Iio_lt β (by rw [mk_ord_toType, Ordinal.type_toType])
    rwa [mk_ord_toType] at h
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp hlt)

private lemma countable_Iic_aleph_one_toType (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    (Iic α).Countable := by
  have heq : Iic α = insert α (Iio α) := by ext β; simp [le_iff_eq_or_lt, eq_comm]
  exact heq ▸ (countable_Iio_aleph_one_toType α).insert α

private lemma nontrivial_aleph_one_toType : Nontrivial (ℵ₁ : Cardinal.{u}).ord.ToType := by
  rw [← one_lt_iff_nontrivial, mk_ord_toType]
  exact one_lt_aleph0.trans aleph0_lt_aleph_one

/-- Chosen injective enumeration of the strict predecessors `Iio β` of
`β : (ℵ₁ : Cardinal.{u}).ord.ToType` into `ℕ`. -/
noncomputable def ulamPredecessorInj (β : (ℵ₁ : Cardinal.{u}).ord.ToType) : ↥(Iio β) → ℕ :=
  have : Countable ↥(Iio β) := (countable_Iio_aleph_one_toType β).to_subtype
  (exists_injective_nat ↥(Iio β)).choose

lemma ulamPredecessorInj_def (β : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    ulamPredecessorInj β =
      have : Countable ↥(Iio β) := (countable_Iio_aleph_one_toType β).to_subtype
      (exists_injective_nat ↥(Iio β)).choose := by rfl

/-- For every `β : (ℵ₁ : Cardinal.{u}).ord.ToType`, `Set.ulamPredecessorInj β` is injective. -/
theorem injective_ulamPredecessorInj (β : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    Function.Injective (ulamPredecessorInj β) := by
  let : Countable ↥(Iio β) := (countable_Iio_aleph_one_toType β).to_subtype
  exact (exists_injective_nat ↥(Iio β)).choose_spec

@[simp, grind =]
lemma ulamPredecessorInj_eq_iff {β : (ℵ₁ : Cardinal.{u}).ord.ToType} {x y : ↥(Iio β)} :
    ulamPredecessorInj β x = ulamPredecessorInj β y ↔ x = y :=
  (injective_ulamPredecessorInj β).eq_iff

/-- Canonical Ulam matrix on `(ℵ₁ : Cardinal.{u}).ord.ToType`, with entry `(n, α)` equal to
`{β | ∃ h : α < β, ulamPredecessorInj β ⟨α, h⟩ = n}`. -/
noncomputable def ulamMatrixAlephOne (n : ℕ) (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    Set (ℵ₁ : Cardinal.{u}).ord.ToType :=
  {β | ∃ h : α < β, ulamPredecessorInj β ⟨α, h⟩ = n}

lemma ulamMatrixAlephOne_def (n : ℕ) (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    ulamMatrixAlephOne.{u} n α = {β | ∃ h : α < β, ulamPredecessorInj β ⟨α, h⟩ = n} := by rfl

@[simp, grind =]
lemma mem_ulamMatrixAlephOne_iff {n : ℕ} {α β : (ℵ₁ : Cardinal.{u}).ord.ToType} :
    β ∈ ulamMatrixAlephOne.{u} n α ↔ ∃ h : α < β, ulamPredecessorInj β ⟨α, h⟩ = n := by rfl

/-- For each column `α : (ℵ₁ : Cardinal.{u}).ord.ToType`, the relative complement
`Set.univ \ ⋃ n, ulamMatrixAlephOne n α` equals `{β | β ≤ α}`. -/
@[simp]
theorem univ_diff_iUnion_ulamMatrixAlephOne (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    Set.univ \ (⋃ n : ℕ, ulamMatrixAlephOne.{u} n α) = {β | β ≤ α} := by
  ext β
  simp only [mem_sdiff, mem_univ, true_and, mem_iUnion, mem_ulamMatrixAlephOne_iff, not_exists,
    mem_ofPred_eq]
  exact ⟨fun h ↦ not_lt.mp fun hlt ↦ h (ulamPredecessorInj β ⟨α, hlt⟩) hlt rfl,
    fun hle _ hlt _ ↦ (not_lt_of_ge hle hlt).elim⟩

/-- For each column `α : (ℵ₁ : Cardinal.{u}).ord.ToType`, the complement
`(⋃ n, ulamMatrixAlephOne n α)ᶜ` equals `{β | β ≤ α}`. -/
theorem compl_iUnion_ulamMatrixAlephOne (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    (⋃ n : ℕ, ulamMatrixAlephOne.{u} n α)ᶜ = {β | β ≤ α} := by
  rw [compl_eq_univ_sdiff, univ_diff_iUnion_ulamMatrixAlephOne]

/-- In each row `n : ℕ`, the sets `ulamMatrixAlephOne n α` are pairwise disjoint across `α`. -/
theorem pairwise_disjoint_ulamMatrixAlephOne (n : ℕ) :
    Pairwise fun α₁ α₂ ↦ Disjoint (ulamMatrixAlephOne.{u} n α₁) (ulamMatrixAlephOne.{u} n α₂) := by
  intro α₁ α₂ hne
  rw [Set.disjoint_left]
  rintro β ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩
  exact hne (congrArg Subtype.val (injective_ulamPredecessorInj β (heq₁.trans heq₂.symm)))

/-- The canonical family `Set.ulamMatrixAlephOne` on `(ℵ₁ : Cardinal.{u}).ord.ToType` is an Ulam
matrix. -/
theorem isUlamMatrix_ulamMatrixAlephOne : IsUlamMatrix ulamMatrixAlephOne.{u} :=
  ⟨pairwise_disjoint_ulamMatrixAlephOne, fun α ↦ by
    rw [univ_diff_iUnion_ulamMatrixAlephOne]
    exact countable_Iic_aleph_one_toType α⟩

/-- Explicit `ℕ × Ω`-indexed Ulam matrix on any carrier `Ω : Type u` with `#Ω = ℵ₁`, transported
from `Set.ulamMatrixAlephOne`. -/
noncomputable def ulamMatrixOfCardEqAlephOne {Ω : Type u} (hΩ : #Ω = ℵ₁) : ℕ → Ω → Set Ω :=
  let e : Ω ≃ (ℵ₁ : Cardinal.{u}).ord.ToType :=
    (Cardinal.eq.mp (hΩ.trans (mk_ord_toType ℵ₁).symm)).some
  fun n x ↦ e ⁻¹' ulamMatrixAlephOne.{u} n (e x)

lemma ulamMatrixOfCardEqAlephOne_def {Ω : Type u} (hΩ : #Ω = ℵ₁) :
    ulamMatrixOfCardEqAlephOne hΩ =
      let e : Ω ≃ (ℵ₁ : Cardinal.{u}).ord.ToType :=
        (Cardinal.eq.mp (hΩ.trans (mk_ord_toType ℵ₁).symm)).some
      fun n x ↦ e ⁻¹' ulamMatrixAlephOne.{u} n (e x) := by rfl

@[simp, grind =]
lemma mem_ulamMatrixOfCardEqAlephOne_iff {Ω : Type u} {hΩ : #Ω = ℵ₁} {n : ℕ} {x y : Ω} :
    y ∈ ulamMatrixOfCardEqAlephOne hΩ n x ↔
      let e : Ω ≃ (ℵ₁ : Cardinal.{u}).ord.ToType :=
        (Cardinal.eq.mp (hΩ.trans (mk_ord_toType ℵ₁).symm)).some
      ∃ h : e x < e y, ulamPredecessorInj (e y) ⟨e x, h⟩ = n := by rfl

/-- For every `Ω : Type u` with `#Ω = ℵ₁`, `Set.ulamMatrixOfCardEqAlephOne hΩ` is an Ulam matrix. -/
theorem isUlamMatrix_ulamMatrixOfCardEqAlephOne {Ω : Type u} (hΩ : #Ω = ℵ₁) :
    IsUlamMatrix (ulamMatrixOfCardEqAlephOne hΩ) := by
  let e : Ω ≃ (ℵ₁ : Cardinal.{u}).ord.ToType :=
    (Cardinal.eq.mp (hΩ.trans (mk_ord_toType ℵ₁).symm)).some
  rw [ulamMatrixOfCardEqAlephOne_def]
  refine (isUlamMatrix_preimage_equiv_iff e
    (A := fun n x ↦ ulamMatrixAlephOne.{u} n (e x))).mpr ?_
  exact (isUlamMatrix_comp_equiv_iff e (A := ulamMatrixAlephOne.{u})).mpr
    isUlamMatrix_ulamMatrixAlephOne

/-- Every carrier `Ω : Type u` with `#Ω = ℵ₁` admits an Ulam matrix indexed by `ℕ × Ω`. -/
theorem exists_isUlamMatrix_of_card_eq_aleph_one {Ω : Type u} (hΩ : #Ω = ℵ₁) :
    ∃ A : ℕ → Ω → Set Ω, IsUlamMatrix A :=
  ⟨ulamMatrixOfCardEqAlephOne hΩ, isUlamMatrix_ulamMatrixOfCardEqAlephOne hΩ⟩

/-- Uniform Ulam matrix indexed by `ℕ × (ℵ₁ : Cardinal.{u}).ord.ToType` on any carrier `Ω : Type u`
with `#Ω ≤ ℵ₁`: identically `∅` when `#Ω ≤ ℵ₀` and pulled back from `Set.ulamMatrixAlephOne` when
`¬ #Ω ≤ ℵ₀`. -/
noncomputable def ulamMatrixOfCardLeAlephOne {Ω : Type u} (hΩ : #Ω ≤ ℵ₁) :
    ℕ → (ℵ₁ : Cardinal.{u}).ord.ToType → Set Ω := by
  classical
  exact if hc : #Ω ≤ ℵ₀ then fun _ _ ↦ ∅
  else
    let e : Ω ≃ (ℵ₁ : Cardinal.{u}).ord.ToType :=
      (Cardinal.eq.mp
        ((le_antisymm hΩ (aleph_one_le_iff.mpr (not_le.mp hc))).trans
          (mk_ord_toType ℵ₁).symm)).some
    fun n α ↦ e ⁻¹' ulamMatrixAlephOne.{u} n α

lemma ulamMatrixOfCardLeAlephOne_def {Ω : Type u} (hΩ : #Ω ≤ ℵ₁) :
    ulamMatrixOfCardLeAlephOne hΩ =
      have : Decidable (#Ω ≤ ℵ₀) := Classical.propDecidable _
      if hc : #Ω ≤ ℵ₀ then fun _ _ ↦ ∅
      else
        let e : Ω ≃ (ℵ₁ : Cardinal.{u}).ord.ToType :=
          (Cardinal.eq.mp
            ((le_antisymm hΩ (aleph_one_le_iff.mpr (not_le.mp hc))).trans
              (mk_ord_toType ℵ₁).symm)).some
        fun n α ↦ e ⁻¹' ulamMatrixAlephOne.{u} n α := by
  classical
  exact congrArg (fun d ↦ @dite _ (#Ω ≤ ℵ₀) d _ _) (Subsingleton.elim _ _)

@[simp, grind =]
lemma ulamMatrixOfCardLeAlephOne_of_le_aleph0 {Ω : Type u} {hΩ : #Ω ≤ ℵ₁} (hc : #Ω ≤ ℵ₀)
    (n : ℕ) (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    ulamMatrixOfCardLeAlephOne hΩ n α = ∅ := by
  classical
  simp [ulamMatrixOfCardLeAlephOne, hc]

lemma ulamMatrixOfCardLeAlephOne_of_not_le_aleph0 {Ω : Type u} {hΩ : #Ω ≤ ℵ₁} (hc : ¬ #Ω ≤ ℵ₀) :
    ulamMatrixOfCardLeAlephOne hΩ =
      let e : Ω ≃ (ℵ₁ : Cardinal.{u}).ord.ToType :=
        (Cardinal.eq.mp
          ((le_antisymm hΩ (aleph_one_le_iff.mpr (not_le.mp hc))).trans
            (mk_ord_toType ℵ₁).symm)).some
      fun n α ↦ e ⁻¹' ulamMatrixAlephOne.{u} n α := by
  classical
  simp [ulamMatrixOfCardLeAlephOne, hc]

/-- For every `Ω : Type u` with `#Ω ≤ ℵ₁`, `Set.ulamMatrixOfCardLeAlephOne hΩ` is an Ulam matrix. -/
theorem isUlamMatrix_ulamMatrixOfCardLeAlephOne {Ω : Type u} (hΩ : #Ω ≤ ℵ₁) :
    IsUlamMatrix (ulamMatrixOfCardLeAlephOne hΩ) := by
  by_cases hc : #Ω ≤ ℵ₀
  · have : Countable Ω := mk_le_aleph0_iff.mp hc
    exact ⟨fun _ _ _ _ ↦ by simp [hc], fun _ ↦ by simp [hc, countable_univ]⟩
  · rw [ulamMatrixOfCardLeAlephOne_of_not_le_aleph0 hc]
    let e : Ω ≃ (ℵ₁ : Cardinal.{u}).ord.ToType :=
      (Cardinal.eq.mp
        ((le_antisymm hΩ (aleph_one_le_iff.mpr (not_le.mp hc))).trans
          (mk_ord_toType ℵ₁).symm)).some
    exact (isUlamMatrix_preimage_equiv_iff e).mpr isUlamMatrix_ulamMatrixAlephOne

/-- Every carrier `Ω : Type u` with `#Ω ≤ ℵ₁` admits an Ulam matrix indexed by
`ℕ × (ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem exists_isUlamMatrix_of_card_le_aleph_one {Ω : Type u} (hΩ : #Ω ≤ ℵ₁) :
    ∃ A : ℕ → (ℵ₁ : Cardinal.{u}).ord.ToType → Set Ω, IsUlamMatrix A :=
  ⟨ulamMatrixOfCardLeAlephOne hΩ, isUlamMatrix_ulamMatrixOfCardLeAlephOne hΩ⟩

/-- Nontrivial positive witness: there exists an uncountable nontrivial type admitting an Ulam
matrix. -/
theorem exists_nontrivial_isUlamMatrix :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : Uncountable Ω) (A : ℕ → Ω → Set Ω), IsUlamMatrix A :=
  ⟨(ℵ₁ : Cardinal.{0}).ord.ToType, nontrivial_aleph_one_toType, uncountable_aleph_one_toType,
    ulamMatrixAlephOne.{0}, isUlamMatrix_ulamMatrixAlephOne⟩

/-- Negative witness on `ℕ`: the constant `Set.univ` matrix fails rowwise pairwise disjointness. -/
theorem not_isUlamMatrix_const_univ_nat :
    ¬ IsUlamMatrix fun (_ : ℕ) (_ : ℕ) ↦ (Set.univ : Set ℕ) := by
  intro h
  have hd : Disjoint (Set.univ : Set ℕ) Set.univ := h.disjoint 0 (by decide : (0 : ℕ) ≠ 1)
  exact Set.disjoint_left.mp hd (mem_univ 0) (mem_univ 0)

/-- Negative witness on `ℝ`: the constant `∅` matrix fails column complement countability. -/
theorem not_isUlamMatrix_const_empty_real :
    ¬ IsUlamMatrix fun (_ : ℕ) (_ : ℕ) ↦ (∅ : Set ℝ) := by
  intro h
  have hc : (Set.univ : Set ℝ).Countable := by simpa using h.countable_univ_diff_iUnion 0
  have hle : #ℝ ≤ ℵ₀ := mk_le_aleph0_iff.mpr (countable_univ_iff.mp hc)
  rw [Cardinal.mk_real] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

/-- Nontrivial negative witness for `Set.IsUlamMatrix`. -/
theorem exists_nontrivial_not_isUlamMatrix :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (A : ℕ → Ω → Set Ω), ¬ IsUlamMatrix A :=
  ⟨ℕ, inferInstance, fun _ _ ↦ Set.univ, not_isUlamMatrix_const_univ_nat⟩

/-! ### Part 2: Abstract Ulam-matrix measure vanishing and ultrafilter obstructions -/

/-- If `A : ℕ → I → Set Ω` is an Ulam matrix with `[Uncountable I]`, every subset of `Ω` is
measurable, and `μ` is an `s`-finite measure on `Ω`, then some column `i₀ : I` satisfies
`μ (A n i₀) = 0` for all `n : ℕ`. -/
theorem IsUlamMatrix.exists_forall_measure_eq_zero {I Ω : Type*} [Uncountable I]
    [MeasurableSpace Ω] (hSigma : ∀ S : Set Ω, MeasurableSet S)
    {A : ℕ → I → Set Ω} (hA : IsUlamMatrix A) (μ : Measure Ω) [SFinite μ] :
    ∃ i₀ : I, ∀ n : ℕ, μ (A n i₀) = 0 := by
  by_contra! hall
  have hcnt : ∀ n : ℕ, {i : I | 0 < μ (A n i)}.Countable := fun n ↦
    Measure.countable_meas_pos_of_disjoint_iUnion (fun i ↦ hSigma (A n i)) (hA.pairwise_disjoint n)
  have huniv : (⋃ n : ℕ, {i : I | 0 < μ (A n i)}) = Set.univ :=
    eq_univ_of_forall fun i ↦ mem_iUnion.mpr (by simpa [pos_iff_ne_zero] using hall i)
  exact not_countable (countable_univ_iff.mp (huniv ▸ countable_iUnion hcnt))

/-- Abstract Banach–Kuratowski–Ulam vanishing theorem: if `Ω` carries an Ulam matrix indexed by an
uncountable type `I` and every subset of `Ω` is measurable, then every `s`-finite measure `μ` on
`Ω` vanishing on singletons equals `0`. -/
theorem IsUlamMatrix.measure_eq_zero_of_uncountable {I Ω : Type*} [Uncountable I]
    [MeasurableSpace Ω] (hSigma : ∀ S : Set Ω, MeasurableSet S)
    {A : ℕ → I → Set Ω} (hA : IsUlamMatrix A) (μ : Measure Ω) [SFinite μ]
    (hsingle : ∀ x : Ω, μ {x} = 0) : μ = 0 := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_forall_measure_eq_zero hSigma μ
  have : NullSingletonClass μ := ⟨hsingle⟩
  have h₁ : μ (⋃ n : ℕ, A n i₀) = 0 := measure_iUnion_null hi₀
  have h₂ : μ (⋃ n : ℕ, A n i₀)ᶜ = 0 := (hA.countable_compl_iUnion i₀).measure_zero μ
  rw [← Measure.measure_univ_eq_zero, ← union_compl_self (⋃ n : ℕ, A n i₀)]
  exact measure_union_null h₁ h₂

/-- Abstract Ulam-matrix ultrafilter obstruction: if `Ω` carries an Ulam matrix indexed by an
uncountable type `I`, then no ultrafilter `U` on `Ω` containing every co-singleton `{x}ᶜ` satisfies
`CountableInterFilter (U : Filter Ω)`. -/
theorem IsUlamMatrix.not_countableInterFilter_ultrafilter {I Ω : Type*} [Uncountable I]
    {A : ℕ → I → Set Ω} (hA : IsUlamMatrix A) (U : Ultrafilter Ω)
    (hsingle : ∀ x : Ω, ({x}ᶜ : Set Ω) ∈ U) :
    ¬ CountableInterFilter (U : Filter Ω) := by
  intro hcif
  have hrow : ∀ i : I, ∃ n : ℕ, A n i ∈ U := by
    intro i
    have hcompl_mem :
        (⋂ x, ⋂ (_ : x ∈ Set.univ \ ⋃ n : ℕ, A n i), ({x}ᶜ : Set Ω)) ∈ (U : Filter Ω) :=
      (countable_bInter_mem (hA.countable_univ_diff_iUnion i)).mpr fun x _ ↦ hsingle x
    have hunion_eq :
        (⋂ x, ⋂ (_ : x ∈ Set.univ \ ⋃ n : ℕ, A n i), ({x}ᶜ : Set Ω)) = ⋃ n : ℕ, A n i := by
      ext y
      simp only [mem_iInter, mem_sdiff, mem_univ, true_and, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun hy ↦ by_contra fun hny ↦ hy y hny rfl, fun hy x hnx hxy ↦ hnx (hxy ▸ hy)⟩
    have hunion_mem : (⋃ n : ℕ, A n i) ∈ (U : Filter Ω) := hunion_eq ▸ hcompl_mem
    by_contra! hnone
    have hall_compl : (⋂ n : ℕ, (A n i)ᶜ) ∈ (U : Filter Ω) :=
      countable_iInter_mem.mpr fun n ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hnone n)
    rw [← compl_iUnion] at hall_compl
    exact U.empty_notMem (inter_compl_self (⋃ n : ℕ, A n i) ▸ inter_mem hunion_mem hall_compl)
  choose f hf using hrow
  have hnot_inj : ¬ Function.Injective f := not_injective_uncountable_countable f
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hfij, hij⟩ := hnot_inj
  have hinter : A (f i) i ∩ A (f i) j ∈ (U : Filter Ω) := inter_mem (hf i) (hfij ▸ hf j)
  rw [(hA.disjoint (f i) hij).eq_bot] at hinter
  exact U.empty_notMem hinter

/-- Cardinal-intersection form of `Set.IsUlamMatrix.not_countableInterFilter_ultrafilter`: under an
Ulam matrix with uncountable column index, no ultrafilter `U` on `Ω` containing all `{x}ᶜ`
satisfies `CardinalInterFilter (U : Filter Ω) ℵ₁`. -/
theorem IsUlamMatrix.not_cardinalInterFilter_aleph_one_ultrafilter {I Ω : Type u} [Uncountable I]
    {A : ℕ → I → Set Ω} (hA : IsUlamMatrix A) (U : Ultrafilter Ω)
    (hsingle : ∀ x : Ω, ({x}ᶜ : Set Ω) ∈ U) :
    ¬ CardinalInterFilter (U : Filter Ω) ℵ₁ := by
  rw [cardinalInterFilter_aleph_one_iff]
  exact hA.not_countableInterFilter_ultrafilter U hsingle

end Set

/-! ### Ultrafilter non-existence up to `ℵ₁` -/

namespace Ultrafilter

/-- On any carrier `Ω : Type u` with `#Ω ≤ ℵ₁`, no ultrafilter `U` on `Ω` containing `{x}ᶜ` for
every `x : Ω` satisfies `CountableInterFilter (U : Filter Ω)`. -/
theorem not_countableInterFilter_of_card_le_aleph_one {Ω : Type u} (hcard : #Ω ≤ ℵ₁)
    (U : Ultrafilter Ω) (hsingle : ∀ x : Ω, ({x}ᶜ : Set Ω) ∈ U) :
    ¬ CountableInterFilter (U : Filter Ω) := by
  have : Uncountable (ℵ₁ : Cardinal.{u}).ord.ToType := uncountable_aleph_one_toType
  exact (Set.isUlamMatrix_ulamMatrixOfCardLeAlephOne hcard).not_countableInterFilter_ultrafilter
    U hsingle

/-- On any carrier `Ω : Type u` with `#Ω ≤ ℵ₁`, there exists no countably complete ultrafilter `U`
satisfying `{x}ᶜ ∈ U` for every `x : Ω`. -/
theorem not_exists_countableInterFilter_of_card_le_aleph_one {Ω : Type u} (hcard : #Ω ≤ ℵ₁) :
    ¬ ∃ U : Ultrafilter Ω,
      CountableInterFilter (U : Filter Ω) ∧ ∀ x : Ω, ({x}ᶜ : Set Ω) ∈ U := by
  rintro ⟨U, hcif, hsingle⟩
  exact U.not_countableInterFilter_of_card_le_aleph_one hcard hsingle hcif

/-- On any carrier `Ω : Type u` with `#Ω ≤ ℵ₁`, no ultrafilter `U` on `Ω` containing `{x}ᶜ` for
every `x : Ω` satisfies `CardinalInterFilter (U : Filter Ω) ℵ₁`. -/
theorem not_cardinalInterFilter_aleph_one_of_card_le_aleph_one {Ω : Type u} (hcard : #Ω ≤ ℵ₁)
    (U : Ultrafilter Ω) (hsingle : ∀ x : Ω, ({x}ᶜ : Set Ω) ∈ U) :
    ¬ CardinalInterFilter (U : Filter Ω) ℵ₁ := by
  rw [cardinalInterFilter_aleph_one_iff]
  exact U.not_countableInterFilter_of_card_le_aleph_one hcard hsingle

/-- On any carrier `Ω : Type u` with `#Ω ≤ ℵ₁`, there exists no `ℵ₁`-complete ultrafilter `U`
satisfying `{x}ᶜ ∈ U` for every `x : Ω`. -/
theorem not_exists_cardinalInterFilter_aleph_one_of_card_le_aleph_one {Ω : Type u}
    (hcard : #Ω ≤ ℵ₁) :
    ¬ ∃ U : Ultrafilter Ω,
      CardinalInterFilter (U : Filter Ω) ℵ₁ ∧ ∀ x : Ω, ({x}ᶜ : Set Ω) ∈ U := by
  rintro ⟨U, hcif, hsingle⟩
  exact U.not_cardinalInterFilter_aleph_one_of_card_le_aleph_one hcard hsingle hcif

end Ultrafilter

/-! ### Part 3: Banach–Kuratowski–Ulam measure vanishing, Dirac representations, and sharpness -/

namespace MeasureTheory.Measure

/-- **Banach–Kuratowski–Ulam theorem**: if `#Ω ≤ ℵ₁`, every subset of `Ω` is measurable, and `μ` is
an `s`-finite measure on `Ω` vanishing on all singletons, then `μ = 0`. -/
theorem eq_zero_of_card_le_aleph_one {Ω : Type u} [MeasurableSpace Ω]
    (hcard : #Ω ≤ ℵ₁) (hSigma : ∀ S : Set Ω, MeasurableSet S)
    (μ : Measure Ω) [SFinite μ] (hsingle : ∀ x : Ω, μ {x} = 0) : μ = 0 := by
  have : Uncountable (ℵ₁ : Cardinal.{u}).ord.ToType := uncountable_aleph_one_toType
  exact (Set.isUlamMatrix_ulamMatrixOfCardLeAlephOne hcard).measure_eq_zero_of_uncountable
    hSigma μ hsingle

/-- Typeclass formulation of `MeasureTheory.Measure.eq_zero_of_card_le_aleph_one` for
`[DiscreteMeasurableSpace Ω]` and `[NullSingletonClass μ]`. -/
theorem eq_zero_of_card_le_aleph_one_of_discrete {Ω : Type u} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (hcard : #Ω ≤ ℵ₁)
    (μ : Measure Ω) [SFinite μ] [NullSingletonClass μ] : μ = 0 :=
  eq_zero_of_card_le_aleph_one hcard (fun _ ↦ MeasurableSet.of_discrete) μ measure_singleton

/-- Finite-measure specialization of the Banach–Kuratowski–Ulam theorem: if `#Ω ≤ ℵ₁`, every subset
of `Ω` is measurable, and `μ` is a finite measure vanishing on singletons, then `μ = 0`. -/
theorem eq_zero_of_isFiniteMeasure_of_card_le_aleph_one {Ω : Type u} [MeasurableSpace Ω]
    (hcard : #Ω ≤ ℵ₁) (hSigma : ∀ S : Set Ω, MeasurableSet S)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hsingle : ∀ x : Ω, μ {x} = 0) : μ = 0 :=
  eq_zero_of_card_le_aleph_one hcard hSigma μ hsingle

/-- If `#Ω ≤ ℵ₁` and every subset of `Ω` is measurable, no probability measure on `Ω` vanishes on
all singletons. -/
theorem not_isProbabilityMeasure_of_card_le_aleph_one {Ω : Type u} [MeasurableSpace Ω]
    (hcard : #Ω ≤ ℵ₁) (hSigma : ∀ S : Set Ω, MeasurableSet S) (μ : Measure Ω)
    (hsingle : ∀ x : Ω, μ {x} = 0) : ¬ IsProbabilityMeasure μ := by
  intro hprob
  have hzero : μ = 0 := eq_zero_of_isFiniteMeasure_of_card_le_aleph_one hcard hSigma μ hsingle
  exact one_ne_zero (hprob.measure_univ.symm.trans (by simp [hzero]))

/-- On `(Ω, ⊤)` with `#Ω ≤ ℵ₁`, there exists no probability measure vanishing on all singletons. -/
theorem not_exists_isProbabilityMeasure_top_of_card_le_aleph_one {Ω : Type u} (hcard : #Ω ≤ ℵ₁) :
    ¬ ∃ μ : @Measure Ω ⊤, @IsProbabilityMeasure Ω ⊤ μ ∧ ∀ x : Ω, μ {x} = 0 := by
  let : MeasurableSpace Ω := ⊤
  rintro ⟨μ, hprob, hsingle⟩
  exact not_isProbabilityMeasure_of_card_le_aleph_one hcard (fun _ ↦ trivial) μ hsingle hprob

/-- On `(Ω, Σ)` with `#Ω ≤ ℵ₁` and every subset measurable, the diffuse part `μ.diffusePart` of
every `s`-finite measure `μ` vanishes. -/
theorem diffusePart_eq_zero_of_card_le_aleph_one {Ω : Type u} [MeasurableSpace Ω]
    (hcard : #Ω ≤ ℵ₁) (hSigma : ∀ S : Set Ω, MeasurableSet S) (μ : Measure Ω) [SFinite μ] :
    μ.diffusePart = 0 := by
  have : DiscreteMeasurableSpace Ω := ⟨hSigma⟩
  have : SFinite μ.diffusePart := by rw [μ.diffusePart_def]; infer_instance
  exact eq_zero_of_card_le_aleph_one_of_discrete hcard μ.diffusePart

/-- On `(Ω, Σ)` with `#Ω ≤ ℵ₁` and every subset measurable, every `s`-finite measure `μ` coincides
with its atomic part `μ.atomicPart`. -/
theorem eq_atomicPart_of_card_le_aleph_one {Ω : Type u} [MeasurableSpace Ω]
    (hcard : #Ω ≤ ℵ₁) (hSigma : ∀ S : Set Ω, MeasurableSet S) (μ : Measure Ω) [SFinite μ] :
    μ = μ.atomicPart := by
  have : DiscreteMeasurableSpace Ω := ⟨hSigma⟩
  calc
    μ = μ.atomicPart + μ.diffusePart := (μ.atomicPart_add_diffusePart).symm
    _ = μ.atomicPart := by rw [diffusePart_eq_zero_of_card_le_aleph_one hcard hSigma μ, add_zero]

/-- On `(Ω, Σ)` with `#Ω ≤ ℵ₁` and every subset measurable, every `s`-finite measure `μ` equals the
weighted Dirac sum over `{x : Ω | μ {x} ≠ 0}`. -/
theorem eq_sum_dirac_of_card_le_aleph_one {Ω : Type u} [MeasurableSpace Ω]
    (hcard : #Ω ≤ ℵ₁) (hSigma : ∀ S : Set Ω, MeasurableSet S) (μ : Measure Ω) [SFinite μ] :
    μ = Measure.sum fun x : {x : Ω | μ {x} ≠ 0} ↦ μ {x.val} • Measure.dirac x.val := by
  have : DiscreteMeasurableSpace Ω := ⟨hSigma⟩
  conv_lhs => rw [eq_atomicPart_of_card_le_aleph_one hcard hSigma μ, μ.atomicPart_eq_sum_dirac]
  let e : μ.positiveSingletons ≃ {x : Ω | μ {x} ≠ 0} :=
    { toFun := fun x ↦ ⟨x.val, (μ.mem_positiveSingletons_iff x.val).mp x.property⟩
      invFun := fun x ↦ ⟨x.val, (μ.mem_positiveSingletons_iff x.val).mpr x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact e.tsum_eq fun x : {x : Ω | μ {x} ≠ 0} ↦ (μ {x.val} • Measure.dirac x.val) s

/-- A countable Dirac probability representation of a measure `μ` on `Ω` consists of a sequence of
points `ω : ℕ → Ω` and nonnegative weights `w : ℕ → ℝ≥0` with `HasSum w 1` such that
`μ = Measure.sum fun n ↦ (w n : ℝ≥0∞) • Measure.dirac (ω n)`. -/
def IsCountableDiracProbRep {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ω : ℕ → Ω) (w : ℕ → ℝ≥0) : Prop :=
  HasSum w 1 ∧ μ = Measure.sum fun n : ℕ ↦ (w n : ℝ≥0∞) • Measure.dirac (ω n)

lemma isCountableDiracProbRep_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ω : ℕ → Ω) (w : ℕ → ℝ≥0) :
    μ.IsCountableDiracProbRep ω w =
      (HasSum w 1 ∧ μ = Measure.sum fun n : ℕ ↦ (w n : ℝ≥0∞) • Measure.dirac (ω n)) := by rfl

@[simp, grind =]
lemma isCountableDiracProbRep_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} :
    μ.IsCountableDiracProbRep ω w ↔
      HasSum w 1 ∧ μ = Measure.sum fun n : ℕ ↦ (w n : ℝ≥0∞) • Measure.dirac (ω n) := by rfl

/-- Equivalence between `MeasureTheory.Measure.IsCountableDiracProbRep` and `Summable w` together
with `(∑' n, w n) = 1` and the Dirac sum decomposition. -/
theorem isCountableDiracProbRep_iff_summable_and_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} :
    μ.IsCountableDiracProbRep ω w ↔
      Summable w ∧ (∑' n : ℕ, w n) = 1 ∧
        μ = Measure.sum fun n : ℕ ↦ (w n : ℝ≥0∞) • Measure.dirac (ω n) :=
  ⟨fun ⟨hsum, hμ⟩ ↦ ⟨hsum.summable, hsum.tsum_eq, hμ⟩,
    fun ⟨hs, htsum, hμ⟩ ↦ ⟨htsum ▸ hs.hasSum, hμ⟩⟩

lemma IsCountableDiracProbRep.hasSum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} (h : μ.IsCountableDiracProbRep ω w) :
    HasSum w 1 :=
  h.1

lemma IsCountableDiracProbRep.summable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} (h : μ.IsCountableDiracProbRep ω w) :
    Summable w :=
  h.hasSum.summable

lemma IsCountableDiracProbRep.tsum_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} (h : μ.IsCountableDiracProbRep ω w) :
    (∑' n : ℕ, w n) = 1 :=
  h.hasSum.tsum_eq

lemma IsCountableDiracProbRep.hasSum_coe_real {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} (h : μ.IsCountableDiracProbRep ω w) :
    HasSum (fun n : ℕ ↦ (w n : ℝ)) 1 := by
  simpa using NNReal.hasSum_coe.mpr h.hasSum

lemma IsCountableDiracProbRep.measure_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} (h : μ.IsCountableDiracProbRep ω w) :
    μ = Measure.sum fun n : ℕ ↦ (w n : ℝ≥0∞) • Measure.dirac (ω n) :=
  h.2

/-- Every measure admitting a countable Dirac probability representation is a probability
measure. -/
theorem IsCountableDiracProbRep.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} (h : μ.IsCountableDiracProbRep ω w) :
    IsProbabilityMeasure μ :=
  h.measure_eq ▸ h.hasSum.isProbabilityMeasure_sum_dirac_nnreal

lemma IsCountableDiracProbRep.summable_norm_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} (h : μ.IsCountableDiracProbRep ω w)
    {f : Ω → ℝ} (hf : ∃ C : ℝ, ∀ x : Ω, |f x| ≤ C) :
    Summable fun n : ℕ ↦ (w n : ℝ) * ‖f (ω n)‖ := by
  obtain ⟨C, hC⟩ := hf
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (w n).coe_nonneg (norm_nonneg _))
    (fun n ↦ ?_) (h.hasSum_coe_real.summable.mul_right (max C 0))
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC (ω n)).trans (le_max_left C 0)) (w n).coe_nonneg

/-- Under `IsCountableDiracProbRep` on a space with measurable singletons, every bounded function
`f : Ω → ℝ` (`∃ C, ∀ x, |f x| ≤ C`) is Bochner integrable with respect to `μ`. -/
theorem IsCountableDiracProbRep.integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0}
    (h : μ.IsCountableDiracProbRep ω w) {f : Ω → ℝ} (hf : ∃ C : ℝ, ∀ x : Ω, |f x| ≤ C) :
    Integrable f μ := by
  rw [h.measure_eq]
  refine integrable_sum_dirac (fun _ ↦ ENNReal.coe_ne_top) ?_
  simpa using h.summable_norm_mul hf

/-- Under `IsCountableDiracProbRep`, for every bounded function `f : Ω → ℝ`
(`∃ C, ∀ x, |f x| ≤ C`), the series `∑' n, (w n : ℝ) * f (ω n)` is summable. -/
theorem IsCountableDiracProbRep.summable_mul_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0} (h : μ.IsCountableDiracProbRep ω w)
    {f : Ω → ℝ} (hf : ∃ C : ℝ, ∀ x : Ω, |f x| ≤ C) :
    Summable fun n : ℕ ↦ (w n : ℝ) * f (ω n) := by
  refine Summable.of_norm ?_
  simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)] using
    h.summable_norm_mul hf

/-- Under `IsCountableDiracProbRep` on a space with measurable singletons, for every bounded
`f : Ω → ℝ` (`∃ C, ∀ x, |f x| ≤ C`), `HasSum (fun n ↦ (w n : ℝ) * f (ω n)) (∫ x, f x ∂μ)`. -/
theorem IsCountableDiracProbRep.hasSum_mul_integral_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0}
    (h : μ.IsCountableDiracProbRep ω w) {f : Ω → ℝ} (hf : ∃ C : ℝ, ∀ x : Ω, |f x| ≤ C) :
    HasSum (fun n : ℕ ↦ (w n : ℝ) * f (ω n)) (∫ x, f x ∂μ) := by
  rw [h.measure_eq]
  have hsum := hasSum_integral_sum_dirac (x := ω) (f := f) (c := fun n ↦ (w n : ℝ≥0∞))
    (fun _ ↦ ENNReal.coe_ne_top) (by simpa using h.summable_norm_mul hf)
  simpa [smul_eq_mul] using hsum

/-- Under `IsCountableDiracProbRep` on a space with measurable singletons, for every bounded
`f : Ω → ℝ` (`∃ C, ∀ x, |f x| ≤ C`), the Bochner integral equals `∑' n, (w n : ℝ) * f (ω n)`. -/
theorem IsCountableDiracProbRep.integral_eq_tsum_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} {ω : ℕ → Ω} {w : ℕ → ℝ≥0}
    (h : μ.IsCountableDiracProbRep ω w) {f : Ω → ℝ} (hf : ∃ C : ℝ, ∀ x : Ω, |f x| ≤ C) :
    ∫ x, f x ∂μ = ∑' n : ℕ, (w n : ℝ) * f (ω n) :=
  (h.hasSum_mul_integral_of_bounded hf).tsum_eq.symm

private noncomputable def positiveSingletonsInj {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [SFinite μ] : ↥μ.positiveSingletons → ℕ :=
  have : Countable ↥μ.positiveSingletons := μ.countable_positiveSingletons.to_subtype
  (exists_injective_nat ↥μ.positiveSingletons).choose

private lemma injective_positiveSingletonsInj {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [SFinite μ] :
    Function.Injective (positiveSingletonsInj μ) := by
  let : Countable ↥μ.positiveSingletons := μ.countable_positiveSingletons.to_subtype
  exact (exists_injective_nat ↥μ.positiveSingletons).choose_spec

private noncomputable def countableDiracPoint {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) : Ω := by
  classical
  exact if h : ∃ a : ↥μ.positiveSingletons, positiveSingletonsInj μ a = n then (h.choose : Ω)
    else (nonempty_of_isProbabilityMeasure μ).some

private noncomputable def countableDiracWeight {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (n : ℕ) : ℝ≥0 := by
  classical
  exact if h : ∃ a : ↥μ.positiveSingletons, positiveSingletonsInj μ a = n then
    (μ {(h.choose : Ω)}).toNNReal
  else 0

/-- Every probability measure `μ` on a space with measurable singletons satisfying
`μ.diffusePart = 0` admits a countable Dirac probability representation. -/
theorem exists_isCountableDiracProbRep_of_diffusePart_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hdiff : μ.diffusePart = 0) :
    ∃ (ω : ℕ → Ω) (w : ℕ → ℝ≥0), μ.IsCountableDiracProbRep ω w := by
  refine ⟨countableDiracPoint μ, countableDiracWeight μ, ?_⟩
  have hinj := injective_positiveSingletonsInj μ
  have hpt : ∀ a : ↥μ.positiveSingletons,
      countableDiracPoint μ (positiveSingletonsInj μ a) = a.val := fun a ↦ by
    classical
    have hex : ∃ b : ↥μ.positiveSingletons, positiveSingletonsInj μ b = positiveSingletonsInj μ a :=
      ⟨a, rfl⟩
    simp [countableDiracPoint, hex, hinj hex.choose_spec]
  have hwt : ∀ a : ↥μ.positiveSingletons,
      countableDiracWeight μ (positiveSingletonsInj μ a) = (μ {a.val}).toNNReal := fun a ↦ by
    classical
    have hex : ∃ b : ↥μ.positiveSingletons, positiveSingletonsInj μ b = positiveSingletonsInj μ a :=
      ⟨a, rfl⟩
    simp [countableDiracWeight, hex, hinj hex.choose_spec]
  have hwt0 : ∀ {n : ℕ}, n ∉ Set.range (positiveSingletonsInj μ) →
      countableDiracWeight μ n = 0 := fun hn ↦ by
    classical
    have hn' : ¬ ∃ a : ↥μ.positiveSingletons, positiveSingletonsInj μ a = _ := hn
    simp [countableDiracWeight, hn']
  have hmeq : μ = Measure.sum fun n : ℕ ↦
      (countableDiracWeight μ n : ℝ≥0∞) • Measure.dirac (countableDiracPoint μ n) := by
    have hatom : μ = μ.atomicPart := by
      calc
        μ = μ.atomicPart + μ.diffusePart := (μ.atomicPart_add_diffusePart).symm
        _ = μ.atomicPart := by rw [hdiff, add_zero]
    conv_lhs => rw [hatom, μ.atomicPart_eq_sum_dirac]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    have hsupp : Function.support
        (fun n : ℕ ↦ ((countableDiracWeight μ n : ℝ≥0∞) •
          Measure.dirac (countableDiracPoint μ n)) s) ⊆
        Set.range (positiveSingletonsInj μ) := by
      intro n hn
      rw [Function.mem_support] at hn
      by_contra hnot
      exact hn (by simp [hwt0 hnot])
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun a ↦ ?_
    rw [hpt a, hwt a, ENNReal.coe_toNNReal (measure_ne_top μ {a.val})]
  refine ⟨?_, hmeq⟩
  have huniv : (∑' n : ℕ, (countableDiracWeight μ n : ℝ≥0∞)) = 1 := by
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hmeq, Measure.sum_apply _ MeasurableSet.univ] at h1
    simpa using h1
  have hne_top : (∑' n : ℕ, (countableDiracWeight μ n : ℝ≥0∞)) ≠ ⊤ :=
    huniv ▸ ENNReal.one_ne_top
  have hsum : Summable (countableDiracWeight μ) := ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
  rw [← ENNReal.coe_tsum hsum, ENNReal.coe_eq_one] at huniv
  exact huniv ▸ hsum.hasSum

/-- If `#Ω ≤ ℵ₁` and every subset of `Ω` is measurable, then every probability measure `μ` on `Ω`
admits a countable Dirac probability representation. -/
theorem exists_isCountableDiracProbRep_of_card_le_aleph_one {Ω : Type u} [MeasurableSpace Ω]
    (hcard : #Ω ≤ ℵ₁) (hSigma : ∀ S : Set Ω, MeasurableSet S)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ (ω : ℕ → Ω) (w : ℕ → ℝ≥0), μ.IsCountableDiracProbRep ω w := by
  have : DiscreteMeasurableSpace Ω := ⟨hSigma⟩
  exact exists_isCountableDiracProbRep_of_diffusePart_eq_zero
    (diffusePart_eq_zero_of_card_le_aleph_one hcard hSigma μ)

/-- **Countable Dirac probability and bounded series integration theorem**: if `#Ω ≤ ℵ₁`, every
subset of `Ω` is measurable, and `μ` is a probability measure on `Ω`, then `μ` admits `(ω, w)`
satisfying `IsCountableDiracProbRep μ ω w` such that every bounded `f : Ω → ℝ`
(`∃ C, ∀ x, |f x| ≤ C`) is Bochner integrable, `(w n : ℝ) * f (ω n)` is summable, and
`∫ x, f x ∂μ = ∑' n, (w n : ℝ) * f (ω n)`. -/
theorem exists_diracProbRep_and_integral_of_card_le_aleph_one {Ω : Type u} [MeasurableSpace Ω]
    (hcard : #Ω ≤ ℵ₁) (hSigma : ∀ S : Set Ω, MeasurableSet S)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ (ω : ℕ → Ω) (w : ℕ → ℝ≥0),
      μ.IsCountableDiracProbRep ω w ∧
      ∀ f : Ω → ℝ, (∃ C : ℝ, ∀ x : Ω, |f x| ≤ C) →
        Integrable f μ ∧
        Summable (fun n : ℕ ↦ (w n : ℝ) * f (ω n)) ∧
        ∫ x, f x ∂μ = ∑' n : ℕ, (w n : ℝ) * f (ω n) := by
  have : DiscreteMeasurableSpace Ω := ⟨hSigma⟩
  obtain ⟨ω, w, hrep⟩ := exists_isCountableDiracProbRep_of_card_le_aleph_one hcard hSigma μ
  exact ⟨ω, w, hrep, fun f hf ↦
    ⟨hrep.integrable_of_bounded hf, hrep.summable_mul_of_bounded hf,
      hrep.integral_eq_tsum_of_bounded hf⟩⟩

/-! ### Borel sharpness on `ℝ` and nontrivial witnesses for `IsCountableDiracProbRep` -/

/-- No atomless measure (`[NullSingletonClass μ]`) on a measurable space with measurable singletons
admits a countable Dirac probability representation. -/
theorem not_isCountableDiracProbRep_of_nullSingletonClass {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [NullSingletonClass μ]
    (ω : ℕ → Ω) (w : ℕ → ℝ≥0) :
    ¬ μ.IsCountableDiracProbRep ω w := by
  intro hrep
  have hzero : μ (Set.range ω) = 0 := (Set.countable_range ω).measure_zero μ
  have hm : MeasurableSet (Set.range ω) := (Set.countable_range ω).measurableSet
  have hone : μ (Set.range ω) = 1 := by
    calc
      μ (Set.range ω)
          = ∑' n : ℕ, ((w n : ℝ≥0∞) • Measure.dirac (ω n)) (Set.range ω) := by
            conv_lhs => rw [hrep.measure_eq]
            exact Measure.sum_apply _ hm
      _ = ∑' n : ℕ, (w n : ℝ≥0∞) := by
            refine tsum_congr fun n ↦ ?_
            rw [smul_apply, smul_eq_mul,
              Measure.dirac_apply_of_mem (Set.mem_range_self n), mul_one]
      _ = ((∑' n : ℕ, w n : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_tsum hrep.summable).symm
      _ = 1 := by rw [hrep.tsum_eq, ENNReal.coe_one]
  exact zero_ne_one (hzero.symm.trans hone)

/-- Borel Lebesgue measure on `ℝ` restricted to `Set.Icc (0 : ℝ) 1` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Borel Lebesgue measure on `ℝ` restricted to `Set.Icc (0 : ℝ) 1` admits no countable Dirac
probability representation. -/
theorem not_isCountableDiracProbRep_volume_restrict_Icc_zero_one (ω : ℕ → ℝ) (w : ℕ → ℝ≥0) :
    ¬ ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).IsCountableDiracProbRep ω w :=
  not_isCountableDiracProbRep_of_nullSingletonClass
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) ω w

/-- **Borel sharpness on `ℝ`**: `volume.restrict (Set.Icc (0 : ℝ) 1)` is a Borel probability
measure on `ℝ` vanishing on every singleton that admits no countable Dirac probability
representation. -/
theorem borel_sharpness_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ x : ℝ, (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) {x} = 0) ∧
      ¬ ∃ (ω : ℕ → ℝ) (w : ℕ → ℝ≥0),
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).IsCountableDiracProbRep ω w :=
  ⟨isProbabilityMeasure_volume_restrict_Icc_zero_one, fun x ↦ measure_singleton x,
    fun ⟨ω, w, h⟩ ↦ not_isCountableDiracProbRep_volume_restrict_Icc_zero_one ω w h⟩

/-- Geometric weight sequence `w n = 2⁻¹ ^ (n + 1)` in `ℝ≥0`. -/
noncomputable def geometricHalfWeight (n : ℕ) : ℝ≥0 :=
  (2⁻¹ : ℝ≥0) ^ (n + 1)

lemma geometricHalfWeight_def (n : ℕ) : geometricHalfWeight n = (2⁻¹ : ℝ≥0) ^ (n + 1) := by rfl

@[simp, grind =]
lemma geometricHalfWeight_apply (n : ℕ) : geometricHalfWeight n = (2 : ℝ≥0)⁻¹ ^ (n + 1) := by rfl

/-- The geometric weight sequence `geometricHalfWeight` sums to `1` in `ℝ≥0`. -/
theorem hasSum_geometricHalfWeight : HasSum geometricHalfWeight 1 := by
  rw [← NNReal.hasSum_coe, NNReal.coe_one]
  convert hasSum_geometric_two' 1 using 1
  ext n
  simp [pow_succ, div_eq_mul_inv, mul_comm]

/-- Dyadic point sequence `ω n = 2⁻¹ ^ (n + 1)` in `Set.Icc (0 : ℝ) 1`. -/
noncomputable def dyadicIccPoint (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(2⁻¹ : ℝ) ^ (n + 1), ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩⟩

lemma dyadicIccPoint_def (n : ℕ) :
    dyadicIccPoint n =
      ⟨(2⁻¹ : ℝ) ^ (n + 1), ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩⟩ := by rfl

@[simp, grind =]
lemma coe_dyadicIccPoint (n : ℕ) : (dyadicIccPoint n : ℝ) = (2 : ℝ)⁻¹ ^ (n + 1) := by rfl

/-- Concrete countable Dirac probability measure `∑' n, 2^{-(n+1)} • dirac (2^{-(n+1)})` on
`Set.Icc (0 : ℝ) 1`. -/
noncomputable def dyadicIccMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.sum fun n : ℕ ↦ (geometricHalfWeight n : ℝ≥0∞) • Measure.dirac (dyadicIccPoint n)

lemma dyadicIccMeasure_def :
    dyadicIccMeasure =
      Measure.sum fun n : ℕ ↦
        (geometricHalfWeight n : ℝ≥0∞) • Measure.dirac (dyadicIccPoint n) := by rfl

@[simp, grind =]
lemma dyadicIccMeasure_apply {s : Set (Set.Icc (0 : ℝ) 1)} (hs : MeasurableSet s) :
    dyadicIccMeasure s =
      ∑' n : ℕ, s.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) (dyadicIccPoint n) := by
  rw [dyadicIccMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (dyadicIccPoint n) hs]
  by_cases h : dyadicIccPoint n ∈ s <;> simp [h, ENNReal.inv_pow]

/-- `dyadicIccMeasure` satisfies `IsCountableDiracProbRep` with `dyadicIccPoint` and
`geometricHalfWeight`. -/
theorem isCountableDiracProbRep_dyadicIccMeasure :
    dyadicIccMeasure.IsCountableDiracProbRep dyadicIccPoint geometricHalfWeight :=
  ⟨hasSum_geometricHalfWeight, rfl⟩

/-- `dyadicIccMeasure` is a probability measure on `Set.Icc (0 : ℝ) 1`. -/
theorem isProbabilityMeasure_dyadicIccMeasure : IsProbabilityMeasure dyadicIccMeasure :=
  isCountableDiracProbRep_dyadicIccMeasure.isProbabilityMeasure

/-- Nontrivial positive witness: there exists a nontrivial measurable space carrying a measure that
admits `IsCountableDiracProbRep`. -/
theorem exists_nontrivial_isCountableDiracProbRep :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m : MeasurableSpace Ω)
      (μ : @Measure Ω m) (ω : ℕ → Ω) (w : ℕ → ℝ≥0),
      @IsCountableDiracProbRep Ω m μ ω w :=
  ⟨Set.Icc (0 : ℝ) 1, ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, Subtype.coe_ne_coe.mp zero_ne_one⟩,
    inferInstance, dyadicIccMeasure, dyadicIccPoint, geometricHalfWeight,
    isCountableDiracProbRep_dyadicIccMeasure⟩

/-- Negative witness on `Set.Icc (0 : ℝ) 1`: zero weights fail `IsCountableDiracProbRep` for
`dyadicIccMeasure`. -/
theorem not_isCountableDiracProbRep_dyadicIccMeasure_zero :
    ¬ dyadicIccMeasure.IsCountableDiracProbRep dyadicIccPoint 0 := by
  intro h
  have h0 : HasSum (0 : ℕ → ℝ≥0) 0 := hasSum_zero
  exact zero_ne_one (h0.unique h.hasSum)

/-- Nontrivial negative witness for `IsCountableDiracProbRep`. -/
theorem exists_nontrivial_not_isCountableDiracProbRep :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m : MeasurableSpace Ω)
      (μ : @Measure Ω m) (_ : @IsProbabilityMeasure Ω m μ) (ω : ℕ → Ω) (w : ℕ → ℝ≥0),
      ¬ @IsCountableDiracProbRep Ω m μ ω w :=
  ⟨Set.Icc (0 : ℝ) 1, ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, Subtype.coe_ne_coe.mp zero_ne_one⟩,
    inferInstance, dyadicIccMeasure, isProbabilityMeasure_dyadicIccMeasure, dyadicIccPoint, 0,
    not_isCountableDiracProbRep_dyadicIccMeasure_zero⟩

end MeasureTheory.Measure

end
