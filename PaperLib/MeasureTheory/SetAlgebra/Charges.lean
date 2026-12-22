module

public import PaperLib.MeasureTheory.SetAlgebra.Decompositions
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Set-Algebra Charges, Upper and Lower Bounding Charges

This module formalizes finitely additive signed and nonnegative set functions (charges) on a set
algebra `(α, ℬ)`, the upper bounding charge `upperCharge` ($\overbracket{\varphi}$), strong
boundedness `IsStronglyBoundedOn`, the generalized matroid duality `etaDual` and canonical dual
`canonDual`, and the lower bounding charge `lowerChargeOn` ($\underbracket{\varphi}$):

- **Charges and nonnegative charges**: `MeasureTheory.IsChargeOn` and
  `MeasureTheory.IsNonnegChargeOn`, closure under algebraic operations, restriction, and partition
  quotients, equivalence with modularity vanishing at `∅`
  (`MeasureTheory.isChargeOn_iff_isModularOn`), complement and difference laws, and monotonicity /
  submodularity of nonnegative charges.
- **Upper bounding charge**: `MeasureTheory.upperChargeENNReal`,
  `MeasureTheory.IsStronglyBoundedOn`, and `MeasureTheory.upperCharge`, proving finite additivity
  for nonnegative submodular functions vanishing at `∅`
  (`MeasureTheory.upperChargeENNReal_disjoint_union`), minimality among majorizing nonnegative
  charges, and the canonical sum-decomposition `upperCharge_spec` together with finite-domain
  singleton evaluation (`MeasureTheory.upperCharge_eq_sum_singletons`).
- **Duality and lower bounding charge**: `MeasureTheory.IsMSF`, `MeasureTheory.etaDual`,
  `MeasureTheory.canonDual`, `MeasureTheory.lowerChargeOn`, and `MeasureTheory.IsDivergingOn`,
  proving involution and `IsMSF` invariance of `etaDual`, the representation
  `lowerChargeOn_eq_sub_upperCharge`, and the strongly bounded characterization
  `MeasureTheory.lowerChargeOn_spec`.
- **Non-strongly-bounded separation and positive witnesses**:
  `MeasureTheory.natIndicatorNonempty` and
  `MeasureTheory.not_isChargeOn_lowerChargeOn_natIndicatorNonempty` on `ℕ`, together with
  nontrivial finite (`MeasureTheory.finThreeCapTwo`, `MeasureTheory.finThreeCapTwo_witness`) and
  infinite (`MeasureTheory.natTwoPlusOne`, `MeasureTheory.natTwoPlusOne_witness`) positive
  witnesses.

## Main declarations

- `MeasureTheory.IsChargeOn`, `MeasureTheory.isChargeOn_def`, `MeasureTheory.isChargeOn_iff`,
  `MeasureTheory.isChargeOn_iff_isModularOn`, `MeasureTheory.IsNonnegChargeOn`,
  `MeasureTheory.isNonnegChargeOn_def`, `MeasureTheory.isNonnegChargeOn_iff`.
- `MeasureTheory.upperChargeENNReal`, `MeasureTheory.upperChargeENNReal_def`,
  `MeasureTheory.upperChargeENNReal_disjoint_union`, `MeasureTheory.IsStronglyBoundedOn`,
  `MeasureTheory.isStronglyBoundedOn_def`, `MeasureTheory.isStronglyBoundedOn_iff`,
  `MeasureTheory.upperCharge`, `MeasureTheory.upperCharge_def`,
  `MeasureTheory.upperCharge_singleton_eq_max`, `MeasureTheory.upperCharge_spec`,
  `MeasureTheory.upperCharge_le_of_isSumDecompOn`, `MeasureTheory.eq_upperCharge_of_minimal`,
  `MeasureTheory.upperCharge_eq_self_of_isNonnegChargeOn`,
  `MeasureTheory.upperCharge_eq_sum_singletons`.
- `MeasureTheory.IsMSF`, `MeasureTheory.isMSF_def`, `MeasureTheory.isMSF_iff`,
  `MeasureTheory.etaDual`, `MeasureTheory.etaDual_def`, `MeasureTheory.etaDual_apply`,
  `MeasureTheory.etaDual.isMSF`, `MeasureTheory.etaDual_etaDual`,
  `MeasureTheory.canonDual`, `MeasureTheory.canonDual_def`, `MeasureTheory.canonDual_apply`,
  `MeasureTheory.lowerChargeOn`, `MeasureTheory.lowerChargeOn_def`,
  `MeasureTheory.lowerChargeOn_apply`, `MeasureTheory.lowerChargeOn_eq_sub_upperCharge`,
  `MeasureTheory.monotoneOn_sub_charge_iff_le_univ`, `MeasureTheory.lowerChargeOn_spec`,
  `MeasureTheory.eq_lowerChargeOn_of_maximal`, `MeasureTheory.IsDivergingOn`,
  `MeasureTheory.isDivergingOn_def`, `MeasureTheory.isDivergingOn_iff`.
- `MeasureTheory.finThreeCapTwo`, `MeasureTheory.finThreeCapTwo_witness`,
  `MeasureTheory.natTwoPlusOne`, `MeasureTheory.natTwoPlusOne_witness`.

## Formalization notes

None.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open Set Finset
open scoped ENNReal

/-! ### 1. Charges and Nonnegative Charges -/

section Charges

variable {α : Type*}

/-- A set function `μ : Set α → ℝ` is a *charge on `ℬ`* if `μ ∅ = 0` and `μ` is finitely additive
on disjoint sets in `ℬ`. -/
def IsChargeOn (ℬ : Set (Set α)) (μ : Set α → ℝ) : Prop :=
  μ ∅ = 0 ∧ ∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → Disjoint A B → μ (A ∪ B) = μ A + μ B

/-- Definitional unfolding of `MeasureTheory.IsChargeOn`. -/
theorem isChargeOn_def (ℬ : Set (Set α)) (μ : Set α → ℝ) :
    IsChargeOn ℬ μ =
      (μ ∅ = 0 ∧ ∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → Disjoint A B → μ (A ∪ B) = μ A + μ B) := rfl

/-- Logical characterization of `MeasureTheory.IsChargeOn`. -/
@[simp, grind =]
theorem isChargeOn_iff (ℬ : Set (Set α)) (μ : Set α → ℝ) :
    IsChargeOn ℬ μ ↔
      μ ∅ = 0 ∧ ∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → Disjoint A B → μ (A ∪ B) = μ A + μ B := Iff.rfl

/-- A charge on `ℬ` vanishes at `∅`. -/
theorem IsChargeOn.empty_eq_zero {ℬ : Set (Set α)} {μ : Set α → ℝ} (h : IsChargeOn ℬ μ) :
    μ ∅ = 0 := h.1

/-- Finite additivity of a charge on disjoint sets in `ℬ`. -/
theorem IsChargeOn.disjoint_union {ℬ : Set (Set α)} {μ : Set α → ℝ} (h : IsChargeOn ℬ μ)
    {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ) (hdj : Disjoint A B) :
    μ (A ∪ B) = μ A + μ B := h.2 hA hB hdj

/-- Being a charge restricts to subfamilies. -/
theorem IsChargeOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {μ : Set α → ℝ}
    (h : IsChargeOn ℬ₂ μ) : IsChargeOn ℬ₁ μ :=
  ⟨h.empty_eq_zero, fun _ hA _ hB hdj ↦ h.disjoint_union (hsub hA) (hsub hB) hdj⟩

/-- On a set algebra `ℬ`, agreement with a charge on `ℬ` preserves `MeasureTheory.IsChargeOn`. -/
theorem IsChargeOn.congr {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ ν : Set α → ℝ}
    (hν : IsChargeOn ℬ ν) (heq : ∀ X ∈ ℬ, μ X = ν X) : IsChargeOn ℬ μ := by
  refine ⟨(heq ∅ hℬ.empty_mem).trans hν.empty_eq_zero, fun A hA B hB hdj ↦ ?_⟩
  rw [heq (A ∪ B) (hℬ.union_mem hA hB), heq A hA, heq B hB]
  exact hν.disjoint_union hA hB hdj

/-- The zero set function is a charge on every family. -/
theorem isChargeOn_zero (ℬ : Set (Set α)) : IsChargeOn ℬ (0 : Set α → ℝ) :=
  ⟨rfl, fun _ _ _ _ _ ↦ by simp⟩

/-- Negation preserves charges on `ℬ`. -/
theorem IsChargeOn.neg {ℬ : Set (Set α)} {μ : Set α → ℝ} (h : IsChargeOn ℬ μ) :
    IsChargeOn ℬ (-μ) :=
  ⟨by simp [h.empty_eq_zero], fun _ hA _ hB hdj ↦ by
    simp only [Pi.neg_apply, h.disjoint_union hA hB hdj]; ring⟩

/-- Pointwise sums of charges on `ℬ` are charges on `ℬ`. -/
theorem IsChargeOn.add {ℬ : Set (Set α)} {μ ν : Set α → ℝ}
    (hμ : IsChargeOn ℬ μ) (hν : IsChargeOn ℬ ν) : IsChargeOn ℬ (μ + ν) :=
  ⟨by simp [hμ.empty_eq_zero, hν.empty_eq_zero], fun _ hA _ hB hdj ↦ by
    simp only [Pi.add_apply, hμ.disjoint_union hA hB hdj, hν.disjoint_union hA hB hdj]; ring⟩

/-- Pointwise differences of charges on `ℬ` are charges on `ℬ`. -/
theorem IsChargeOn.sub {ℬ : Set (Set α)} {μ ν : Set α → ℝ}
    (hμ : IsChargeOn ℬ μ) (hν : IsChargeOn ℬ ν) : IsChargeOn ℬ (μ - ν) := by
  simpa only [sub_eq_add_neg] using hμ.add hν.neg

/-- Arbitrary scalar multiples of charges on `ℬ` are charges on `ℬ`. -/
theorem IsChargeOn.smul {ℬ : Set (Set α)} (c : ℝ) {μ : Set α → ℝ} (h : IsChargeOn ℬ μ) :
    IsChargeOn ℬ (c • μ) :=
  ⟨by simp [h.empty_eq_zero], fun _ hA _ hB hdj ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, h.disjoint_union hA hB hdj, mul_add]⟩

/-- Pulling back a charge along a measurable partition yields a charge on `Set.univ`. -/
theorem IsChargeOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {μ : Set α → ℝ}
    (hμ : IsChargeOn ℬ μ) : IsChargeOn Set.univ (partitionQuotient P μ) := by
  refine ⟨partitionQuotient_empty P hμ.empty_eq_zero, fun A _ B _ hdj ↦ ?_⟩
  have hdj' : Disjoint (partitionLift P A) (partitionLift P B) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← partitionLift_inter, hdj.inter_eq, partitionLift_empty]
  simp only [partitionQuotient_apply, partitionLift_union]
  exact hμ.disjoint_union (partitionLift_mem hℬ hP A) (partitionLift_mem hℬ hP B) hdj'

/-- On a set algebra `ℬ`, a set function is a charge iff it is modular on `ℬ` and vanishes at
`∅`. -/
theorem isChargeOn_iff_isModularOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (μ : Set α → ℝ) :
    IsChargeOn ℬ μ ↔ IsModularOn ℬ μ ∧ μ ∅ = 0 := by
  constructor
  · intro h
    refine ⟨?_, h.empty_eq_zero⟩
    rw [isModularOn_iff]
    intro A hA B hB
    have hAeq : A = (A \ B) ∪ (A ∩ B) := by ext x; simp
    have hABeq : A ∪ B = (A \ B) ∪ B := by ext x; simp
    have hdj1 : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.2
    have hdj2 : Disjoint (A \ B) B := Set.disjoint_sdiff_left
    have h1 := h.disjoint_union (hℬ.sdiff_mem hA hB) (hℬ.inter_mem hA hB) hdj1
    have h2 := h.disjoint_union (hℬ.sdiff_mem hA hB) hB hdj2
    rw [← hAeq] at h1
    rw [← hABeq] at h2
    linarith
  · rintro ⟨hmod, h0⟩
    exact ⟨h0, fun _ hA _ hB hdj ↦ hmod.disjoint_union_eq h0 hA hB hdj⟩

/-- A charge on a set algebra `ℬ` is modular on `ℬ`. -/
theorem IsChargeOn.isModularOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ : Set α → ℝ}
    (h : IsChargeOn ℬ μ) : IsModularOn ℬ μ :=
  ((isChargeOn_iff_isModularOn hℬ μ).mp h).1

/-- Summing a charge over any measurable partition of `S` recovers `μ S`. -/
theorem IsChargeOn.partitionSum_eq {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ : Set α → ℝ}
    (h : IsChargeOn ℬ μ) {S : Set α} {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) :
    partitionSum P μ = μ S :=
  (h.isModularOn hℬ).partitionSum_eq hℬ h.empty_eq_zero hP

/-- Complement formula `μ Xᶜ = μ Set.univ - μ X` for a charge on a set algebra `ℬ`. -/
theorem IsChargeOn.compl {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ : Set α → ℝ}
    (h : IsChargeOn ℬ μ) {X : Set α} (hX : X ∈ ℬ) : μ Xᶜ = μ Set.univ - μ X := by
  have hsum := h.disjoint_union hX (hℬ.compl_mem hX) disjoint_compl_right
  rw [Set.union_compl_self] at hsum
  linarith

/-- Difference formula `μ (Y \ X) = μ Y - μ X` for nested sets `X ⊆ Y` in `ℬ`. -/
theorem IsChargeOn.sdiff {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ : Set α → ℝ}
    (h : IsChargeOn ℬ μ) {X Y : Set α} (hX : X ∈ ℬ) (hY : Y ∈ ℬ) (hXY : X ⊆ Y) :
    μ (Y \ X) = μ Y - μ X := by
  have hsum := h.disjoint_union hX (hℬ.sdiff_mem hY hX) disjoint_sdiff_self_right
  rw [Set.union_sdiff_cancel hXY] at hsum
  linarith

/-- A set function `μ : Set α → ℝ` is a *nonnegative charge on `ℬ`* if it is a charge on `ℬ` and
takes nonnegative values on `ℬ`. -/
def IsNonnegChargeOn (ℬ : Set (Set α)) (μ : Set α → ℝ) : Prop :=
  IsChargeOn ℬ μ ∧ ∀ X ∈ ℬ, 0 ≤ μ X

/-- Definitional unfolding of `MeasureTheory.IsNonnegChargeOn`. -/
theorem isNonnegChargeOn_def (ℬ : Set (Set α)) (μ : Set α → ℝ) :
    IsNonnegChargeOn ℬ μ = (IsChargeOn ℬ μ ∧ ∀ X ∈ ℬ, 0 ≤ μ X) := rfl

/-- Logical characterization of `MeasureTheory.IsNonnegChargeOn`. -/
@[simp, grind =]
theorem isNonnegChargeOn_iff (ℬ : Set (Set α)) (μ : Set α → ℝ) :
    IsNonnegChargeOn ℬ μ ↔ IsChargeOn ℬ μ ∧ ∀ X ∈ ℬ, 0 ≤ μ X := Iff.rfl

/-- Underlying charge of a nonnegative charge. -/
theorem IsNonnegChargeOn.isChargeOn {ℬ : Set (Set α)} {μ : Set α → ℝ}
    (h : IsNonnegChargeOn ℬ μ) : IsChargeOn ℬ μ := h.1

/-- Nonnegativity on `ℬ` for a nonnegative charge. -/
theorem IsNonnegChargeOn.nonneg {ℬ : Set (Set α)} {μ : Set α → ℝ}
    (h : IsNonnegChargeOn ℬ μ) {X : Set α} (hX : X ∈ ℬ) : 0 ≤ μ X := h.2 X hX

/-- A nonnegative charge on a set algebra `ℬ` is increasing on `ℬ`. -/
theorem IsNonnegChargeOn.monotoneOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ : Set α → ℝ}
    (h : IsNonnegChargeOn ℬ μ) : MonotoneOn μ ℬ := fun _ hX _ hY hXY ↦ by
  have hs := h.isChargeOn.sdiff hℬ hX hY hXY
  have hnn := h.nonneg (hℬ.sdiff_mem hY hX)
  linarith

/-- A nonnegative charge on a set algebra `ℬ` is submodular on `ℬ`. -/
theorem IsNonnegChargeOn.isSubmodularOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ : Set α → ℝ}
    (h : IsNonnegChargeOn ℬ μ) : IsSubmodularOn ℬ μ :=
  (h.isChargeOn.isModularOn hℬ).isSubmodularOn

/-- The zero set function is a nonnegative charge on every family. -/
theorem isNonnegChargeOn_zero (ℬ : Set (Set α)) : IsNonnegChargeOn ℬ (0 : Set α → ℝ) :=
  ⟨isChargeOn_zero ℬ, fun _ _ ↦ le_rfl⟩

/-- Sums of nonnegative charges on `ℬ` are nonnegative charges on `ℬ`. -/
theorem IsNonnegChargeOn.add {ℬ : Set (Set α)} {μ ν : Set α → ℝ}
    (hμ : IsNonnegChargeOn ℬ μ) (hν : IsNonnegChargeOn ℬ ν) : IsNonnegChargeOn ℬ (μ + ν) :=
  ⟨hμ.isChargeOn.add hν.isChargeOn, fun _ hX ↦ add_nonneg (hμ.nonneg hX) (hν.nonneg hX)⟩

/-- Nonnegative scalar multiples preserve nonnegative charges on `ℬ`. -/
theorem IsNonnegChargeOn.smul {ℬ : Set (Set α)} {c : ℝ} (hc : 0 ≤ c) {μ : Set α → ℝ}
    (h : IsNonnegChargeOn ℬ μ) : IsNonnegChargeOn ℬ (c • μ) :=
  ⟨h.isChargeOn.smul c, fun _ hX ↦ mul_nonneg hc (h.nonneg hX)⟩

/-- Nonnegative charges restrict to subfamilies. -/
theorem IsNonnegChargeOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {μ : Set α → ℝ}
    (h : IsNonnegChargeOn ℬ₂ μ) : IsNonnegChargeOn ℬ₁ μ :=
  ⟨h.isChargeOn.mono hsub, fun _ hX ↦ h.nonneg (hsub hX)⟩

/-- On a set algebra `ℬ`, agreement on `ℬ` preserves `MeasureTheory.IsNonnegChargeOn`. -/
theorem IsNonnegChargeOn.congr {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {μ ν : Set α → ℝ}
    (hν : IsNonnegChargeOn ℬ ν) (heq : ∀ X ∈ ℬ, μ X = ν X) : IsNonnegChargeOn ℬ μ :=
  ⟨hν.isChargeOn.congr hℬ heq, fun X hX ↦ (heq X hX).symm ▸ hν.nonneg hX⟩

/-- Pulling back a nonnegative charge along a measurable partition yields a nonnegative charge on
`Set.univ`. -/
theorem IsNonnegChargeOn.partitionQuotient {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {S : Set α}
    {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) {μ : Set α → ℝ}
    (hμ : IsNonnegChargeOn ℬ μ) : IsNonnegChargeOn Set.univ (partitionQuotient P μ) :=
  ⟨hμ.isChargeOn.partitionQuotient hℬ hP,
    fun A _ ↦ hμ.nonneg (partitionLift_mem hℬ hP A)⟩

end Charges

/-! ### 2. Upper Bounding Charge and Strong Boundedness -/

section UpperCharge

variable {α : Type*}

/-- Extended nonnegative upper bounding functional
`obt φ X := sup { ENNReal.ofReal (partitionSum P φ) | P measurable partition of X }`. -/
noncomputable def upperChargeENNReal (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) : ℝ≥0∞ :=
  ⨆ (P : Finpartition X) (_ : IsAlgebraPartition ℬ P), ENNReal.ofReal (partitionSum P φ)

/-- Definitional unfolding of `MeasureTheory.upperChargeENNReal`. -/
theorem upperChargeENNReal_def (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) :
    upperChargeENNReal ℬ φ X =
      ⨆ (P : Finpartition X) (_ : IsAlgebraPartition ℬ P), ENNReal.ofReal (partitionSum P φ) :=
  rfl

/-- `upperChargeENNReal` vanishes at `∅`. -/
@[simp]
theorem upperChargeENNReal_empty (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    upperChargeENNReal ℬ φ ∅ = 0 := by
  rw [upperChargeENNReal_def]
  refine le_antisymm (iSup₂_le fun P _ ↦ ?_) zero_le
  have hpe : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
  simp [partitionSum_def, hpe]

/-- Every measurable partition `P` of `S` bounds `upperChargeENNReal ℬ φ S` from below. -/
theorem le_upperChargeENNReal_of_isAlgebraPartition {ℬ : Set (Set α)} {φ : Set α → ℝ}
    {S : Set α} {P : Finpartition S} (hP : IsAlgebraPartition ℬ P) :
    ENNReal.ofReal (partitionSum P φ) ≤ upperChargeENNReal ℬ φ S := by
  rw [upperChargeENNReal_def]
  exact le_iSup_of_le P (le_iSup_of_le hP le_rfl)

/-- For `X ∈ ℬ` and `φ ∅ = 0`, `ENNReal.ofReal (φ X) ≤ upperChargeENNReal ℬ φ X`. -/
theorem ofReal_le_upperChargeENNReal {ℬ : Set (Set α)} {φ : Set α → ℝ} {X : Set α}
    (hX : X ∈ ℬ) (h0 : φ ∅ = 0) :
    ENNReal.ofReal (φ X) ≤ upperChargeENNReal ℬ φ X := by
  by_cases hXe : X = ∅
  · subst hXe
    rw [h0, ENNReal.ofReal_zero, upperChargeENNReal_empty]
  · let P := Finpartition.indiscrete hXe
    have hP : IsAlgebraPartition ℬ P := isAlgebraPartition_indiscrete hXe hX
    have hsum : partitionSum P φ = φ X := by simp [partitionSum_def, P]
    rw [← hsum]
    exact le_upperChargeENNReal_of_isAlgebraPartition hP

/-- On a singleton `{x} ∈ ℬ`, `upperChargeENNReal ℬ φ {x} = ENNReal.ofReal (φ {x})`. -/
theorem upperChargeENNReal_singleton {ℬ : Set (Set α)} {φ : Set α → ℝ} {x : α}
    (hx : ({x} : Set α) ∈ ℬ) :
    upperChargeENNReal ℬ φ {x} = ENNReal.ofReal (φ {x}) := by
  apply le_antisymm
  · rw [upperChargeENNReal_def]
    refine iSup₂_le fun P _ ↦ ?_
    have hne : P.parts.Nonempty := P.parts_nonempty (Set.singleton_nonempty x).ne_empty
    have hsub : P.parts = {{x}} := by
      ext A
      rw [Finset.mem_singleton]
      constructor
      · intro hA
        exact (Set.subset_singleton_iff_eq.mp (P.le hA)).resolve_left (P.ne_bot hA)
      · rintro rfl
        obtain ⟨B, hB⟩ := hne
        have hBx : B = {x} := (Set.subset_singleton_iff_eq.mp (P.le hB)).resolve_left (P.ne_bot hB)
        exact hBx ▸ hB
    simp [partitionSum_def, hsub]
  · let P := Finpartition.indiscrete (Set.singleton_nonempty x).ne_empty
    have hP : IsAlgebraPartition ℬ P :=
      isAlgebraPartition_indiscrete (Set.singleton_nonempty x).ne_empty hx
    have hsum : partitionSum P φ = φ {x} := by simp [partitionSum_def, P]
    rw [← hsum]
    exact le_upperChargeENNReal_of_isAlgebraPartition hP

/-- Any charge `μ` majorizing `φ` on `ℬ` bounds `upperChargeENNReal ℬ φ X` by
`ENNReal.ofReal (μ X)`. -/
theorem upperChargeENNReal_le_of_le_charge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ φ : Set α → ℝ} (hμ : IsChargeOn ℬ μ) (hle : ∀ Y ∈ ℬ, φ Y ≤ μ Y)
    {X : Set α} (_hX : X ∈ ℬ) :
    upperChargeENNReal ℬ φ X ≤ ENNReal.ofReal (μ X) := by
  rw [upperChargeENNReal_def]
  refine iSup₂_le fun P hP ↦ ENNReal.ofReal_le_ofReal ?_
  calc partitionSum P φ = ∑ A ∈ P.parts, φ A := partitionSum_def P φ
    _ ≤ ∑ A ∈ P.parts, μ A := Finset.sum_le_sum fun A hA ↦ hle A (hP.mem hA)
    _ = partitionSum P μ := (partitionSum_def P μ).symm
    _ = μ X := hμ.partitionSum_eq hℬ hP

/-- For a nonnegative submodular function `φ` on a set algebra `ℬ` with `φ ∅ = 0`,
`upperChargeENNReal ℬ φ` is finitely additive on disjoint sets in `ℬ`. -/
theorem upperChargeENNReal_disjoint_union {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ Y ∈ ℬ, 0 ≤ φ Y)
    {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ) (hdj : Disjoint A B) :
    upperChargeENNReal ℬ φ (A ∪ B) = upperChargeENNReal ℬ φ A + upperChargeENNReal ℬ φ B := by
  classical
  apply le_antisymm
  · rw [upperChargeENNReal_def]
    refine iSup₂_le fun P hP ↦ ?_
    let PA := P.restrict (Set.subset_union_left : A ⊆ A ∪ B)
    let PB := P.restrict (Set.subset_union_right : B ⊆ A ∪ B)
    have hPA : IsAlgebraPartition ℬ PA := hP.restrict hℬ hA Set.subset_union_left
    have hPB : IsAlgebraPartition ℬ PB := hP.restrict hℬ hB Set.subset_union_right
    have hsumA : partitionSum PA φ = ∑ p ∈ P.parts, φ (p ∩ A) := by
      rw [partitionSum_def]
      exact Finpartition.sum_restrict P Set.subset_union_left φ h0
    have hsumB : partitionSum PB φ = ∑ p ∈ P.parts, φ (p ∩ B) := by
      rw [partitionSum_def]
      exact Finpartition.sum_restrict P Set.subset_union_right φ h0
    have hle_sum : partitionSum P φ ≤ partitionSum PA φ + partitionSum PB φ := by
      rw [partitionSum_def, hsumA, hsumB, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_eq : (p ∩ A) ∪ (p ∩ B) = p := by
        rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr (P.le hp)]
      have hp_inter : (p ∩ A) ∩ (p ∩ B) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hxA⟩, _, hxB⟩
        exact Set.disjoint_left.mp hdj hxA hxB
      have hs := hsub (hℬ.inter_mem (hP.mem hp) hA) (hℬ.inter_mem (hP.mem hp) hB)
      rw [hp_eq, hp_inter, h0, add_zero] at hs
      exact hs
    calc ENNReal.ofReal (partitionSum P φ)
        ≤ ENNReal.ofReal (partitionSum PA φ + partitionSum PB φ) := ENNReal.ofReal_le_ofReal hle_sum
      _ ≤ ENNReal.ofReal (partitionSum PA φ) + ENNReal.ofReal (partitionSum PB φ) :=
          ENNReal.ofReal_add_le
      _ ≤ upperChargeENNReal ℬ φ A + upperChargeENNReal ℬ φ B :=
          add_le_add (le_upperChargeENNReal_of_isAlgebraPartition hPA)
            (le_upperChargeENNReal_of_isAlgebraPartition hPB)
  · rw [upperChargeENNReal_def, upperChargeENNReal_def]
    refine ENNReal.biSup_add_biSup_le'
      ⟨⊤, isAlgebraPartition_top hA⟩ ⟨⊤, isAlgebraPartition_top hB⟩ fun PA hPA PB hPB ↦ ?_
    let s : Fin 2 → Set α
      | 0 => A
      | 1 => B
    let Ps : ∀ i : Fin 2, Finpartition (s i)
      | 0 => PA
      | 1 => PB
    have hsup : (Finset.univ : Finset (Fin 2)).SupIndep s := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro i _ j _ hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hdj
      · exact hdj.symm
      · exact (hij rfl).elim
    have hcov : (Finset.univ : Finset (Fin 2)).sup s = A ∪ B := by
      rw [Finset.sup_set_eq_biUnion]
      ext x
      simp [s, Fin.exists_fin_two]
    let P : Finpartition (A ∪ B) := (Finpartition.combine Ps hsup).copy hcov
    have hP : IsAlgebraPartition ℬ P := by
      intro C hC
      rw [Finpartition.copy_parts, Finpartition.combine_parts, Finset.mem_biUnion] at hC
      obtain ⟨i, _, hiC⟩ := hC
      fin_cases i
      · exact hPA.mem hiC
      · exact hPB.mem hiC
    have hsumP : partitionSum P φ = partitionSum PA φ + partitionSum PB φ := by
      rw [partitionSum_def, Finpartition.copy_parts, Finpartition.sum_combine Ps hsup φ,
        Fin.sum_univ_two, partitionSum_def, partitionSum_def]
    have hnnA : 0 ≤ partitionSum PA φ := by
      rw [partitionSum_def]
      exact Finset.sum_nonneg fun C hC ↦ hnn C (hPA.mem hC)
    have hnnB : 0 ≤ partitionSum PB φ := by
      rw [partitionSum_def]
      exact Finset.sum_nonneg fun C hC ↦ hnn C (hPB.mem hC)
    rw [← ENNReal.ofReal_add hnnA hnnB, ← hsumP]
    exact le_upperChargeENNReal_of_isAlgebraPartition hP

/-- A set function `φ` is *strongly bounded on `ℬ`* if `upperChargeENNReal ℬ φ X ≠ ⊤` for every
`X ∈ ℬ`. -/
def IsStronglyBoundedOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Prop :=
  ∀ X ∈ ℬ, upperChargeENNReal ℬ φ X ≠ ⊤

/-- Definitional unfolding of `MeasureTheory.IsStronglyBoundedOn`. -/
theorem isStronglyBoundedOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsStronglyBoundedOn ℬ φ = (∀ X ∈ ℬ, upperChargeENNReal ℬ φ X ≠ ⊤) := rfl

/-- Logical characterization of `MeasureTheory.IsStronglyBoundedOn`. -/
@[simp, grind =]
theorem isStronglyBoundedOn_iff (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    IsStronglyBoundedOn ℬ φ ↔ ∀ X ∈ ℬ, upperChargeENNReal ℬ φ X ≠ ⊤ := Iff.rfl

/-- Strong boundedness restricts to subfamilies. -/
theorem IsStronglyBoundedOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ : Set α → ℝ}
    (h : IsStronglyBoundedOn ℬ₂ φ) : IsStronglyBoundedOn ℬ₁ φ := by
  intro X hX
  have hle : upperChargeENNReal ℬ₁ φ X ≤ upperChargeENNReal ℬ₂ φ X := by
    rw [upperChargeENNReal_def, upperChargeENNReal_def]
    exact iSup₂_le fun P hP ↦ le_iSup_of_le P (le_iSup_of_le (hP.mono hsub) le_rfl)
  exact ne_top_of_le_ne_top (h X (hsub hX)) hle

/-- Real-valued upper bounding charge `obt φ`. Guarded by `IsStronglyBoundedOn ℬ φ`. -/
noncomputable def upperCharge (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) : ℝ :=
  (upperChargeENNReal ℬ φ X).toReal

/-- Definitional unfolding of `MeasureTheory.upperCharge`. -/
theorem upperCharge_def (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) :
    upperCharge ℬ φ X = (upperChargeENNReal ℬ φ X).toReal := rfl

/-- `upperCharge` vanishes at `∅`. -/
@[simp]
theorem upperCharge_empty (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    upperCharge ℬ φ ∅ = 0 := by
  rw [upperCharge_def, upperChargeENNReal_empty, ENNReal.toReal_zero]

/-- `upperCharge` takes nonnegative values everywhere. -/
theorem upperCharge_nonneg (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) :
    0 ≤ upperCharge ℬ φ X :=
  ENNReal.toReal_nonneg

/-- On a singleton `{x} ∈ ℬ`, `upperCharge ℬ φ {x} = max (φ {x}) 0`. -/
theorem upperCharge_singleton_eq_max {ℬ : Set (Set α)} {φ : Set α → ℝ} {x : α}
    (hx : ({x} : Set α) ∈ ℬ) :
    upperCharge ℬ φ {x} = max (φ {x}) 0 := by
  rw [upperCharge_def, upperChargeENNReal_singleton hx, ENNReal.toReal_ofReal']

/-- On a singleton `{x} ∈ ℬ` with `0 ≤ φ {x}`, `upperCharge ℬ φ {x} = φ {x}`. -/
theorem upperCharge_singleton {ℬ : Set (Set α)} {φ : Set α → ℝ} {x : α}
    (hx : ({x} : Set α) ∈ ℬ) (hnn : 0 ≤ φ {x}) :
    upperCharge ℬ φ {x} = φ {x} := by
  rw [upperCharge_def, upperChargeENNReal_singleton hx, ENNReal.toReal_ofReal hnn]

/-- For a strongly bounded function on `ℬ` with `φ ∅ = 0`, `φ X ≤ upperCharge ℬ φ X` for all
`X ∈ ℬ`. -/
theorem le_upperCharge {ℬ : Set (Set α)} {φ : Set α → ℝ} (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) {X : Set α} (hX : X ∈ ℬ) :
    φ X ≤ upperCharge ℬ φ X :=
  (ENNReal.ofReal_le_iff_le_toReal (hsb X hX)).mp (ofReal_le_upperChargeENNReal hX h0)

/-- For a strongly bounded function on `ℬ`, any measurable partition sum over `S ∈ ℬ` is bounded
above by `upperCharge ℬ φ S`. -/
theorem partitionSum_le_upperCharge {ℬ : Set (Set α)} {φ : Set α → ℝ}
    (hsb : IsStronglyBoundedOn ℬ φ) {S : Set α} (hS : S ∈ ℬ) {P : Finpartition S}
    (hP : IsAlgebraPartition ℬ P) :
    partitionSum P φ ≤ upperCharge ℬ φ S :=
  (ENNReal.ofReal_le_iff_le_toReal (hsb S hS)).mp
    (le_upperChargeENNReal_of_isAlgebraPartition hP)

/-- Every function on `ℬ` majorized by a charge on a set algebra `ℬ` is strongly bounded on `ℬ`. -/
theorem isStronglyBoundedOn_of_le_charge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ φ : Set α → ℝ} (hμ : IsChargeOn ℬ μ) (hle : ∀ Y ∈ ℬ, φ Y ≤ μ Y) :
    IsStronglyBoundedOn ℬ φ := fun _ hX ↦
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upperChargeENNReal_le_of_le_charge hℬ hμ hle hX)

/-- If a charge `μ` majorizes `φ` on `ℬ` and `0 ≤ μ X` at `X ∈ ℬ` (in particular if `μ` is a
nonnegative charge), then `upperCharge ℬ φ X ≤ μ X`. Note: the guard `0 ≤ μ X` is required because
`upperCharge` truncates negative values at `0` via `ENNReal.ofReal`. -/
theorem upperCharge_le_of_le_charge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ φ : Set α → ℝ} (hμ : IsChargeOn ℬ μ) (hle : ∀ Y ∈ ℬ, φ Y ≤ μ Y)
    {X : Set α} (hX : X ∈ ℬ) (hXnn : 0 ≤ μ X) :
    upperCharge ℬ φ X ≤ μ X :=
  ENNReal.toReal_le_of_le_ofReal hXnn (upperChargeENNReal_le_of_le_charge hℬ hμ hle hX)

/-- Minimality against a nonnegative charge: if `IsNonnegChargeOn ℬ μ` and `φ ≤ μ` on `ℬ`, then
`upperCharge ℬ φ ≤ μ` on `ℬ`. -/
theorem upperCharge_le_of_le_nonnegCharge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ φ : Set α → ℝ} (hμ : IsNonnegChargeOn ℬ μ) (hle : ∀ Y ∈ ℬ, φ Y ≤ μ Y)
    {X : Set α} (hX : X ∈ ℬ) :
    upperCharge ℬ φ X ≤ μ X :=
  upperCharge_le_of_le_charge hℬ hμ.isChargeOn hle hX (hμ.nonneg hX)

/-- Finite disjoint additivity of `upperCharge` for strongly bounded nonnegative submodular
functions vanishing at `∅`. -/
theorem upperCharge_disjoint_union {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ Y ∈ ℬ, 0 ≤ φ Y)
    (hsb : IsStronglyBoundedOn ℬ φ) {A B : Set α} (hA : A ∈ ℬ) (hB : B ∈ ℬ) (hdj : Disjoint A B) :
    upperCharge ℬ φ (A ∪ B) = upperCharge ℬ φ A + upperCharge ℬ φ B := by
  simp_rw [upperCharge_def]
  rw [upperChargeENNReal_disjoint_union hℬ hsub h0 hnn hA hB hdj,
    ENNReal.toReal_add (hsb A hA) (hsb B hB)]

/-- `upperCharge ℬ φ` is a nonnegative charge on `ℬ` when `φ` is strongly bounded, nonnegative,
submodular on `ℬ`, and vanishes at `∅`. -/
theorem isNonnegChargeOn_upperCharge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ X ∈ ℬ, 0 ≤ φ X)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsNonnegChargeOn ℬ (upperCharge ℬ φ) :=
  ⟨⟨upperCharge_empty ℬ φ, fun _ hA _ hB hdj ↦
      upperCharge_disjoint_union hℬ hsub h0 hnn hsb hA hB hdj⟩,
    fun X _ ↦ upperCharge_nonneg ℬ φ X⟩

/-- Characterization of `MeasureTheory.upperCharge`: for a strongly bounded nonnegative submodular
function `φ` on `ℬ` with `φ ∅ = 0`, `upperCharge ℬ φ` is a nonnegative charge giving the canonical
monotonic sum-decomposition `φ = upperCharge ℬ φ + (φ - upperCharge ℬ φ)` and is the unique
smallest nonnegative charge majorizing `φ` on `ℬ`. -/
theorem upperCharge_spec {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ X ∈ ℬ, 0 ≤ φ X)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsNonnegChargeOn ℬ (upperCharge ℬ φ) ∧
      MonotoneOn (upperCharge ℬ φ - φ) ℬ ∧
      AntitoneOn (φ - upperCharge ℬ φ) ℬ ∧
      IsSumDecompOn ℬ φ (upperCharge ℬ φ) (φ - upperCharge ℬ φ) ∧
      ∀ μ : Set α → ℝ, IsNonnegChargeOn ℬ μ → (∀ X ∈ ℬ, φ X ≤ μ X) →
        ∀ X ∈ ℬ, upperCharge ℬ φ X ≤ μ X := by
  have huc : IsNonnegChargeOn ℬ (upperCharge ℬ φ) :=
    isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have hmono_diff : MonotoneOn (upperCharge ℬ φ - φ) ℬ := by
    intro X hX Y hY hXY
    have hs := hsub hX (hℬ.sdiff_mem hY hX)
    rw [Set.union_sdiff_cancel hXY, Set.inter_sdiff_self, h0, add_zero] at hs
    have hle := le_upperCharge h0 hsb (hℬ.sdiff_mem hY hX)
    have hsd := huc.isChargeOn.sdiff hℬ hX hY hXY
    simp only [Pi.sub_apply]
    linarith
  have hanti_diff : AntitoneOn (φ - upperCharge ℬ φ) ℬ := by
    rw [show φ - upperCharge ℬ φ = -(upperCharge ℬ φ - φ) by ext X; simp]
    exact (antitoneOn_neg_iff (upperCharge ℬ φ - φ) ℬ).mpr hmono_diff
  have hsum : IsSumDecompOn ℬ φ (upperCharge ℬ φ) (φ - upperCharge ℬ φ) := by
    rw [isSumDecompOn_iff]
    refine ⟨huc.isSubmodularOn hℬ, ?_, huc.monotoneOn hℬ, hanti_diff,
      upperCharge_empty ℬ φ, by simp [h0], fun X _ ↦ by simp⟩
    have hmod : IsModularOn ℬ (upperCharge ℬ φ) := huc.isChargeOn.isModularOn hℬ
    simpa only [sub_eq_add_neg] using hsub.add hmod.neg.isSubmodularOn
  exact ⟨huc, hmono_diff, hanti_diff, hsum,
    fun μ hμ hle X hX ↦ upperCharge_le_of_le_nonnegCharge hℬ hμ hle hX⟩

/-- Any monotonic sum-decomposition `φ = μ + ψ` on `ℬ` whose increasing component `μ` is a
nonnegative charge majorizes `upperCharge ℬ φ` on `ℬ`. -/
theorem upperCharge_le_of_isSumDecompOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ μ ψ : Set α → ℝ} (hμ : IsNonnegChargeOn ℬ μ) (hdec : IsSumDecompOn ℬ φ μ ψ)
    {X : Set α} (hX : X ∈ ℬ) :
    upperCharge ℬ φ X ≤ μ X :=
  upperCharge_le_of_le_nonnegCharge hℬ hμ (fun _ hY ↦ hdec.le_fst hℬ.empty_mem hY) hX

/-- Uniqueness of `MeasureTheory.upperCharge`: any nonnegative charge `μ` on `ℬ` that majorizes
`φ` on `ℬ` and is minimal among such nonnegative charges coincides with `upperCharge ℬ φ` on
`ℬ`. -/
theorem eq_upperCharge_of_minimal {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ μ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ X ∈ ℬ, 0 ≤ φ X)
    (hsb : IsStronglyBoundedOn ℬ φ) (hμ : IsNonnegChargeOn ℬ μ) (hle : ∀ X ∈ ℬ, φ X ≤ μ X)
    (hmin : ∀ ν : Set α → ℝ, IsNonnegChargeOn ℬ ν → (∀ X ∈ ℬ, φ X ≤ ν X) →
      ∀ X ∈ ℬ, μ X ≤ ν X)
    {X : Set α} (hX : X ∈ ℬ) :
    μ X = upperCharge ℬ φ X := by
  obtain ⟨huc, -, -, -, hmin_uc⟩ := upperCharge_spec hℬ hsub h0 hnn hsb
  exact le_antisymm (hmin (upperCharge ℬ φ) huc (fun _ hY ↦ le_upperCharge h0 hsb hY) X hX)
    (hmin_uc μ hμ hle X hX)

/-- Every nonnegative charge on a set algebra `ℬ` is strongly bounded and coincides with its own
`upperCharge` on `ℬ`. -/
theorem upperCharge_eq_self_of_isNonnegChargeOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set α → ℝ} (hμ : IsNonnegChargeOn ℬ μ) :
    IsStronglyBoundedOn ℬ μ ∧ ∀ X ∈ ℬ, upperCharge ℬ μ X = μ X := by
  have hsb : IsStronglyBoundedOn ℬ μ :=
    isStronglyBoundedOn_of_le_charge hℬ hμ.isChargeOn (fun _ _ ↦ le_rfl)
  refine ⟨hsb, fun X hX ↦ le_antisymm ?_ (le_upperCharge hμ.isChargeOn.empty_eq_zero hsb hX)⟩
  exact upperCharge_le_of_le_nonnegCharge hℬ hμ (fun _ _ ↦ le_rfl) hX

/-- On any finite subset `s : Finset α`, `upperChargeENNReal Set.univ φ (s : Set α)` equals
`ENNReal.ofReal (∑ x ∈ s, φ {x})` when `φ` is submodular on `Set.univ` with `φ ∅ = 0`. -/
theorem upperChargeENNReal_finset_eq_sum_singletons {φ : Set α → ℝ}
    (hsub : IsSubmodularOn Set.univ φ) (h0 : φ ∅ = 0) (s : Finset α) :
    upperChargeENNReal Set.univ φ (s : Set α) = ENNReal.ofReal (∑ x ∈ s, φ {x}) := by
  classical
  apply le_antisymm
  · rw [upperChargeENNReal_def]
    refine iSup₂_le fun P _ ↦ ENNReal.ofReal_le_ofReal ?_
    have hpart_le : ∀ A ∈ P.parts, φ A ≤ ∑ x ∈ s.filter (· ∈ A), φ {x} := by
      intro A hA
      let F : Finset (Set α) := (s.filter (· ∈ A)).image singleton
      have hU : (⋃ B ∈ F, B) = A := by
        ext y
        simp only [F, Set.mem_iUnion, Finset.mem_image, Finset.mem_filter, exists_prop]
        constructor
        · rintro ⟨B, ⟨x, ⟨_, hxA⟩, rfl⟩, hyB⟩
          simpa [Set.mem_singleton_iff.mp hyB] using hxA
        · intro hyA
          exact ⟨{y}, ⟨y, ⟨P.le hA hyA, hyA⟩, rfl⟩, rfl⟩
      have hdisj : (F : Set (Set α)).PairwiseDisjoint id := by
        intro B₁ hB₁ B₂ hB₂ hne
        rw [Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
        obtain ⟨x₁, _, rfl⟩ := hB₁
        obtain ⟨x₂, _, rfl⟩ := hB₂
        exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg singleton h)
      have hle := le_sum_of_pairwiseDisjoint_of_isSubmodularOn isSetAlgebra_univ hsub h0 F
        (fun _ _ ↦ Set.mem_univ _) hdisj
      rw [hU] at hle
      have hsumF : ∑ B ∈ F, φ B = ∑ x ∈ s.filter (· ∈ A), φ {x} :=
        Finset.sum_image fun _ _ _ _ h ↦ Set.singleton_eq_singleton_iff.mp h
      exact hsumF ▸ hle
    have hdisj_parts : (P.parts : Set (Set α)).PairwiseDisjoint (fun A ↦ s.filter (· ∈ A)) := by
      intro A₁ hA₁ A₂ hA₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      exact Set.disjoint_left.mp (P.disjoint hA₁ hA₂ hne) hx₁.2 hx₂.2
    have hbiUnion : P.parts.biUnion (fun A ↦ s.filter (· ∈ A)) = s := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨A, _, hx, _⟩; exact hx
      · intro hx
        have hx' : x ∈ (s : Set α) := hx
        rw [← P.sup_parts, Finset.sup_set_eq_biUnion] at hx'
        obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp hx'
        exact ⟨A, hA, hx, hxA⟩
    rw [partitionSum_def]
    calc ∑ A ∈ P.parts, φ A
        ≤ ∑ A ∈ P.parts, ∑ x ∈ s.filter (· ∈ A), φ {x} := Finset.sum_le_sum hpart_le
      _ = ∑ x ∈ P.parts.biUnion (fun A ↦ s.filter (· ∈ A)), φ {x} :=
          (Finset.sum_biUnion hdisj_parts).symm
      _ = ∑ x ∈ s, φ {x} := by rw [hbiUnion]
  · have hdisj : (s : Set α).PairwiseDisjoint (fun x ↦ ({x} : Set α)) :=
      fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    have hcov : (⋃ x ∈ s, ({x} : Set α)) = (s : Set α) := by ext y; simp
    let P := Finpartition.ofIndexed s (fun x ↦ ({x} : Set α)) hdisj hcov
    have hP : IsAlgebraPartition Set.univ P := fun _ _ ↦ Set.mem_univ _
    have hsum : partitionSum P φ = ∑ x ∈ s, φ {x} := by
      rw [partitionSum_def]
      exact Finpartition.sum_parts_ofIndexed s (fun x ↦ ({x} : Set α)) hdisj hcov h0
    rw [← hsum]
    exact le_upperChargeENNReal_of_isAlgebraPartition hP

/-- On any finite subset `s : Finset α`, `upperCharge Set.univ φ (s : Set α)` equals
`∑ x ∈ s, φ {x}` for nonnegative submodular `φ` with `φ ∅ = 0`. -/
theorem upperCharge_finset_eq_sum_singletons {φ : Set α → ℝ}
    (hsub : IsSubmodularOn Set.univ φ) (h0 : φ ∅ = 0) (hnn : ∀ X, 0 ≤ φ X) (s : Finset α) :
    upperCharge Set.univ φ (s : Set α) = ∑ x ∈ s, φ {x} := by
  rw [upperCharge_def, upperChargeENNReal_finset_eq_sum_singletons hsub h0 s]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hnn {x})

/-- On a finite ground type, every nonnegative submodular set function `φ` with `φ ∅ = 0` is
strongly bounded on `Set.univ` and satisfies `upperCharge Set.univ φ X = ∑ x ∈ X, φ {x}`. -/
theorem upperCharge_eq_sum_singletons [Finite α] {φ : Set α → ℝ}
    (hsub : IsSubmodularOn Set.univ φ) (h0 : φ ∅ = 0) (hnn : ∀ X, 0 ≤ φ X) :
    IsStronglyBoundedOn Set.univ φ ∧
      ∀ X : Set α, upperCharge Set.univ φ X = ∑ x ∈ (Set.toFinite X).toFinset, φ {x} := by
  refine ⟨fun X _ ↦ ?_, fun X ↦ ?_⟩
  · have hcoe : ((Set.toFinite X).toFinset : Set α) = X := (Set.toFinite X).coe_toFinset
    rw [← hcoe, upperChargeENNReal_finset_eq_sum_singletons hsub h0]
    exact ENNReal.ofReal_ne_top
  · have hcoe : ((Set.toFinite X).toFinset : Set α) = X := (Set.toFinite X).coe_toFinset
    have h := upperCharge_finset_eq_sum_singletons hsub h0 hnn (Set.toFinite X).toFinset
    rwa [hcoe] at h

end UpperCharge

/-! ### 3. Duality and Lower Bounding Charges -/

section Duality

variable {α : Type*}

/-- The class `msf(η)` of increasing submodular functions on `ℬ` vanishing at `∅` and bounded
above by `η` on `ℬ`. -/
def IsMSF (ℬ : Set (Set α)) (η φ : Set α → ℝ) : Prop :=
  IsSubmodularOn ℬ φ ∧ MonotoneOn φ ℬ ∧ φ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X ≤ η X

/-- Definitional unfolding of `MeasureTheory.IsMSF`. -/
theorem isMSF_def (ℬ : Set (Set α)) (η φ : Set α → ℝ) :
    IsMSF ℬ η φ =
      (IsSubmodularOn ℬ φ ∧ MonotoneOn φ ℬ ∧ φ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X ≤ η X) := rfl

/-- Logical characterization of `MeasureTheory.IsMSF`. -/
@[simp, grind =]
theorem isMSF_iff (ℬ : Set (Set α)) (η φ : Set α → ℝ) :
    IsMSF ℬ η φ ↔
      IsSubmodularOn ℬ φ ∧ MonotoneOn φ ℬ ∧ φ ∅ = 0 ∧ ∀ X ∈ ℬ, φ X ≤ η X := Iff.rfl

/-- Submodularity projection for `MeasureTheory.IsMSF`. -/
theorem IsMSF.isSubmodularOn {ℬ : Set (Set α)} {η φ : Set α → ℝ} (h : IsMSF ℬ η φ) :
    IsSubmodularOn ℬ φ := h.1

/-- Monotonicity projection for `MeasureTheory.IsMSF`. -/
theorem IsMSF.monotoneOn {ℬ : Set (Set α)} {η φ : Set α → ℝ} (h : IsMSF ℬ η φ) :
    MonotoneOn φ ℬ := h.2.1

/-- Empty-set vanishing projection for `MeasureTheory.IsMSF`. -/
theorem IsMSF.empty_eq_zero {ℬ : Set (Set α)} {η φ : Set α → ℝ} (h : IsMSF ℬ η φ) :
    φ ∅ = 0 := h.2.2.1

/-- Majorization projection for `MeasureTheory.IsMSF`. -/
theorem IsMSF.le {ℬ : Set (Set α)} {η φ : Set α → ℝ} (h : IsMSF ℬ η φ) {X : Set α}
    (hX : X ∈ ℬ) : φ X ≤ η X := h.2.2.2 X hX

/-- Nonnegativity on `ℬ` for `MeasureTheory.IsMSF` when `∅ ∈ ℬ`. -/
theorem IsMSF.nonneg {ℬ : Set (Set α)} {η φ : Set α → ℝ} (h : IsMSF ℬ η φ) (hmem : ∅ ∈ ℬ)
    {X : Set α} (hX : X ∈ ℬ) : 0 ≤ φ X :=
  MonotoneOn.nonneg_of_empty_eq_zero h.monotoneOn hmem h.empty_eq_zero hX

/-- `MeasureTheory.IsMSF` restricts to subfamilies. -/
theorem IsMSF.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {η φ : Set α → ℝ}
    (h : IsMSF ℬ₂ η φ) : IsMSF ℬ₁ η φ :=
  ⟨h.isSubmodularOn.mono hsub, h.monotoneOn.mono hsub, h.empty_eq_zero,
    fun _ hX ↦ h.le (hsub hX)⟩

/-- Every nonnegative charge on a set algebra `ℬ` belongs to `IsMSF ℬ η η`. -/
theorem IsNonnegChargeOn.isMSF {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {η : Set α → ℝ}
    (hη : IsNonnegChargeOn ℬ η) : IsMSF ℬ η η :=
  ⟨hη.isSubmodularOn hℬ, hη.monotoneOn hℬ, hη.isChargeOn.empty_eq_zero, fun _ _ ↦ le_rfl⟩

/-- Generalized matroid dual of `φ` with respect to `η`:
`etaDual η φ X = φ Xᶜ + η X - φ Set.univ`. -/
def etaDual (η φ : Set α → ℝ) (X : Set α) : ℝ :=
  φ Xᶜ + η X - φ Set.univ

/-- Definitional unfolding of `MeasureTheory.etaDual`. -/
theorem etaDual_def (η φ : Set α → ℝ) :
    etaDual η φ = fun X ↦ φ Xᶜ + η X - φ Set.univ := rfl

/-- Evaluation formula for `MeasureTheory.etaDual`. -/
@[simp, grind =]
theorem etaDual_apply (η φ : Set α → ℝ) (X : Set α) :
    etaDual η φ X = φ Xᶜ + η X - φ Set.univ := rfl

/-- On a set algebra `ℬ`, a charge `η` is self-dual (`etaDual η η X = 0` for `X ∈ ℬ`). -/
theorem etaDual_self {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {η : Set α → ℝ}
    (hη : IsChargeOn ℬ η) {X : Set α} (hX : X ∈ ℬ) : etaDual η η X = 0 := by
  rw [etaDual_apply, hη.compl hℬ hX]
  ring

/-- `etaDual η` preserves `IsMSF ℬ η` whenever `ℬ` is a set algebra and `η` is a charge on
`ℬ`. -/
theorem etaDual.isMSF {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {η φ : Set α → ℝ}
    (hη : IsChargeOn ℬ η) (hφ : IsMSF ℬ η φ) : IsMSF ℬ η (etaDual η φ) := by
  rw [isMSF_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSubmodularOn_iff]
    intro A hA B hB
    have hs := hφ.isSubmodularOn (hℬ.compl_mem hA) (hℬ.compl_mem hB)
    have hm := hη.isModularOn hℬ hA hB
    rw [← Set.compl_inter, ← Set.compl_union] at hs
    simp only [etaDual_apply]
    linarith
  · intro X hX Y hY hXY
    have hs := hφ.isSubmodularOn (hℬ.compl_mem hY) (hℬ.sdiff_mem hY hX)
    have hU : Yᶜ ∪ (Y \ X) = Xᶜ := by
      ext z
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hzY hzX ↦ hzY (hXY hzX)) fun h ↦ h.2,
        fun hzX ↦ by
          by_cases hzY : z ∈ Y
          · exact Or.inr ⟨hzY, hzX⟩
          · exact Or.inl hzY⟩
    have hI : Yᶜ ∩ (Y \ X) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff,
        Set.mem_empty_iff_false, iff_false]; tauto
    rw [hU, hI, hφ.empty_eq_zero, add_zero] at hs
    have hle := hφ.le (hℬ.sdiff_mem hY hX)
    have hsd := hη.sdiff hℬ hX hY hXY
    simp only [etaDual_apply]
    linarith
  · simp [etaDual_apply, hη.empty_eq_zero]
  · intro X hX
    have hm := hφ.monotoneOn (hℬ.compl_mem hX) hℬ.univ_mem (Set.subset_univ Xᶜ)
    simp only [etaDual_apply]
    linarith

/-- `etaDual η` is an involution on `ℬ` for functions vanishing at `∅`. -/
theorem etaDual_etaDual {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {η φ : Set α → ℝ}
    (hη : IsChargeOn ℬ η) (h0 : φ ∅ = 0) {X : Set α} (hX : X ∈ ℬ) :
    etaDual η (etaDual η φ) X = φ X := by
  simp only [etaDual_apply, compl_compl, Set.compl_univ, h0, hη.compl hℬ hX]
  ring

/-- Canonical dual of `φ` on `ℬ`: `canonDual ℬ φ := etaDual (upperCharge ℬ φ) φ`. -/
noncomputable def canonDual (ℬ : Set (Set α)) (φ : Set α → ℝ) : Set α → ℝ :=
  etaDual (upperCharge ℬ φ) φ

/-- Definitional unfolding of `MeasureTheory.canonDual`. -/
theorem canonDual_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    canonDual ℬ φ = etaDual (upperCharge ℬ φ) φ := rfl

/-- Evaluation formula for `MeasureTheory.canonDual`. -/
@[simp, grind =]
theorem canonDual_apply (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) :
    canonDual ℬ φ X = φ Xᶜ + upperCharge ℬ φ X - φ Set.univ := rfl

/-- For a strongly bounded increasing submodular function `φ` on `ℬ` with `φ ∅ = 0`, its
canonical dual `canonDual ℬ φ` belongs to `IsMSF ℬ (upperCharge ℬ φ)`. -/
theorem canonDual.isMSF {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsMSF ℬ (upperCharge ℬ φ) (canonDual ℬ φ) := by
  have hnn : ∀ X ∈ ℬ, 0 ≤ φ X :=
    fun _ hX ↦ MonotoneOn.nonneg_of_empty_eq_zero hmono hℬ.empty_mem h0 hX
  have huc := isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have hφ : IsMSF ℬ (upperCharge ℬ φ) φ :=
    ⟨hsub, hmono, h0, fun _ hX ↦ le_upperCharge h0 hsb hX⟩
  exact etaDual.isMSF hℬ huc.isChargeOn hφ

/-- Strong boundedness of `canonDual ℬ φ` under strong boundedness of increasing submodular `φ`. -/
theorem canonDual.isStronglyBoundedOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsStronglyBoundedOn ℬ (canonDual ℬ φ) := by
  have hnn : ∀ X ∈ ℬ, 0 ≤ φ X :=
    fun _ hX ↦ MonotoneOn.nonneg_of_empty_eq_zero hmono hℬ.empty_mem h0 hX
  have huc := isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have hmsf := canonDual.isMSF hℬ hsub hmono h0 hsb
  exact isStronglyBoundedOn_of_le_charge hℬ huc.isChargeOn (fun _ hX ↦ hmsf.le hX)

/-- `upperCharge ℬ (canonDual ℬ φ) ≤ upperCharge ℬ φ` on `ℬ`. -/
theorem canonDual.upperCharge_le {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) {X : Set α} (hX : X ∈ ℬ) :
    upperCharge ℬ (canonDual ℬ φ) X ≤ upperCharge ℬ φ X := by
  have hnn : ∀ Y ∈ ℬ, 0 ≤ φ Y :=
    fun _ hY ↦ MonotoneOn.nonneg_of_empty_eq_zero hmono hℬ.empty_mem h0 hY
  have huc := isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have hmsf := canonDual.isMSF hℬ hsub hmono h0 hsb
  exact upperCharge_le_of_le_nonnegCharge hℬ huc (fun _ hY ↦ hmsf.le hY) hX

/-- The canonical dual of a nonnegative charge on a set algebra `ℬ` vanishes identically on
`ℬ`. -/
theorem canonDual_eq_zero_of_isNonnegChargeOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set α → ℝ} (hμ : IsNonnegChargeOn ℬ μ) {X : Set α} (hX : X ∈ ℬ) :
    canonDual ℬ μ X = 0 := by
  have heq := (upperCharge_eq_self_of_isNonnegChargeOn hℬ hμ).2 X hX
  rw [canonDual_apply, heq, hμ.isChargeOn.compl hℬ hX]
  ring

/-- Lower bounding charge `ubt φ := φ - φ**`. Guarded by `IsStronglyBoundedOn ℬ φ`. -/
noncomputable def lowerChargeOn (ℬ : Set (Set α)) (φ : Set α → ℝ) : Set α → ℝ :=
  φ - canonDual ℬ (canonDual ℬ φ)

/-- Definitional unfolding of `MeasureTheory.lowerChargeOn`. -/
theorem lowerChargeOn_def (ℬ : Set (Set α)) (φ : Set α → ℝ) :
    lowerChargeOn ℬ φ = φ - canonDual ℬ (canonDual ℬ φ) := rfl

/-- Evaluation formula for `MeasureTheory.lowerChargeOn`. -/
@[simp, grind =]
theorem lowerChargeOn_apply (ℬ : Set (Set α)) (φ : Set α → ℝ) (X : Set α) :
    lowerChargeOn ℬ φ X = φ X - canonDual ℬ (canonDual ℬ φ) X := rfl

/-- On `ℬ`, `lowerChargeOn ℬ φ X = upperCharge ℬ φ X - upperCharge ℬ (canonDual ℬ φ) X` when `φ`
is strongly bounded, increasing, submodular, and vanishes at `∅`. -/
theorem lowerChargeOn_eq_sub_upperCharge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) {X : Set α} (hX : X ∈ ℬ) :
    lowerChargeOn ℬ φ X = upperCharge ℬ φ X - upperCharge ℬ (canonDual ℬ φ) X := by
  have hnn : ∀ Y ∈ ℬ, 0 ≤ φ Y :=
    fun _ hY ↦ MonotoneOn.nonneg_of_empty_eq_zero hmono hℬ.empty_mem h0 hY
  have huc := isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  rw [lowerChargeOn_apply, canonDual_apply, canonDual_apply, canonDual_apply]
  rw [compl_compl, Set.compl_univ, h0, huc.isChargeOn.compl hℬ hX]
  ring

/-- For submodular `φ` and a charge `μ` on a set algebra `ℬ`, `φ - μ` is increasing on `ℬ` iff
`(φ - μ) X ≤ (φ - μ) Set.univ` for every `X ∈ ℬ`. -/
theorem monotoneOn_sub_charge_iff_le_univ {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ μ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (hμ : IsChargeOn ℬ μ) :
    MonotoneOn (φ - μ) ℬ ↔ ∀ X ∈ ℬ, φ X - μ X ≤ φ Set.univ - μ Set.univ := by
  constructor
  · intro hm X hX
    exact hm hX hℬ.univ_mem (Set.subset_univ X)
  · intro hle X hX Y hY hXY
    have hZ : X ∪ Yᶜ ∈ ℬ := hℬ.union_mem hX (hℬ.compl_mem hY)
    have hU : (X ∪ Yᶜ) ∪ Y = Set.univ := by
      ext z
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      tauto
    have hI : (X ∪ Yᶜ) ∩ Y = X := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      exact ⟨fun ⟨hz, hzY⟩ ↦ hz.elim id fun h ↦ (h hzY).elim,
        fun hzX ↦ ⟨Or.inl hzX, hXY hzX⟩⟩
    have hs := hsub hZ hY
    have hm := hμ.isModularOn hℬ hZ hY
    rw [hU, hI] at hs hm
    have hz := hle (X ∪ Yᶜ) hZ
    simp only [Pi.sub_apply]
    linarith

/-- Under strong boundedness on `ℬ`, `lowerChargeOn ℬ φ` is a nonnegative charge on `ℬ`. -/
theorem isNonnegChargeOn_lowerChargeOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsNonnegChargeOn ℬ (lowerChargeOn ℬ φ) := by
  have hnn : ∀ X ∈ ℬ, 0 ≤ φ X :=
    fun _ hX ↦ MonotoneOn.nonneg_of_empty_eq_zero hmono hℬ.empty_mem h0 hX
  have huc := isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have hmsf := canonDual.isMSF hℬ hsub hmono h0 hsb
  have hsb_d := canonDual.isStronglyBoundedOn hℬ hsub hmono h0 hsb
  have hnn_d : ∀ X ∈ ℬ, 0 ≤ canonDual ℬ φ X := fun _ hX ↦ hmsf.nonneg hℬ.empty_mem hX
  have huc_d := isNonnegChargeOn_upperCharge hℬ hmsf.isSubmodularOn hmsf.empty_eq_zero hnn_d hsb_d
  have hsub_chg : IsNonnegChargeOn ℬ (upperCharge ℬ φ - upperCharge ℬ (canonDual ℬ φ)) := by
    refine ⟨huc.isChargeOn.sub huc_d.isChargeOn, fun X hX ↦ ?_⟩
    simp only [Pi.sub_apply]
    linarith [canonDual.upperCharge_le hℬ hsub hmono h0 hsb hX]
  exact hsub_chg.congr hℬ fun X hX ↦ lowerChargeOn_eq_sub_upperCharge hℬ hsub hmono h0 hsb hX

/-- Under strong boundedness on `ℬ`, `φ - lowerChargeOn ℬ φ` is increasing on `ℬ`. -/
theorem monotoneOn_sub_lowerChargeOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    MonotoneOn (φ - lowerChargeOn ℬ φ) ℬ := by
  have hmsf := canonDual.isMSF hℬ hsub hmono h0 hsb
  have hsb_d := canonDual.isStronglyBoundedOn hℬ hsub hmono h0 hsb
  have hnn_d : ∀ X ∈ ℬ, 0 ≤ canonDual ℬ φ X := fun _ hX ↦ hmsf.nonneg hℬ.empty_mem hX
  have huc_d :=
    isNonnegChargeOn_upperCharge hℬ hmsf.isSubmodularOn hmsf.empty_eq_zero hnn_d hsb_d
  have hmsf_d : IsMSF ℬ (upperCharge ℬ (canonDual ℬ φ)) (canonDual ℬ φ) :=
    ⟨hmsf.isSubmodularOn, hmsf.monotoneOn, hmsf.empty_eq_zero,
      fun _ hX ↦ le_upperCharge hmsf.empty_eq_zero hsb_d hX⟩
  have hdd := etaDual.isMSF hℬ huc_d.isChargeOn hmsf_d
  have heq : φ - lowerChargeOn ℬ φ = etaDual (upperCharge ℬ (canonDual ℬ φ)) (canonDual ℬ φ) := by
    ext X
    simp [lowerChargeOn_apply, canonDual_def]
  rw [heq]
  exact hdd.monotoneOn

/-- Maximality of `lowerChargeOn ℬ φ`: any charge `μ` on `ℬ` with `φ - μ` increasing on `ℬ`
satisfies `μ ≤ lowerChargeOn ℬ φ` on `ℬ`, provided `φ` is strongly bounded on `ℬ`. -/
theorem le_lowerChargeOn_of_monotoneOn_sub {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ : Set α → ℝ} (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) {μ : Set α → ℝ} (hμ : IsChargeOn ℬ μ)
    (hmonoμ : MonotoneOn (φ - μ) ℬ) {X : Set α} (hX : X ∈ ℬ) :
    μ X ≤ lowerChargeOn ℬ φ X := by
  have hnn : ∀ Y ∈ ℬ, 0 ≤ φ Y :=
    fun _ hY ↦ MonotoneOn.nonneg_of_empty_eq_zero hmono hℬ.empty_mem h0 hY
  have huc := isNonnegChargeOn_upperCharge hℬ hsub h0 hnn hsb
  have hmsf := canonDual.isMSF hℬ hsub hmono h0 hsb
  have hle_univ := (monotoneOn_sub_charge_iff_le_univ hℬ hsub hμ).mp hmonoμ
  have hdual_le : ∀ Y ∈ ℬ, canonDual ℬ φ Y ≤ (upperCharge ℬ φ - μ) Y := by
    intro Y hY
    have hYc := hle_univ Yᶜ (hℬ.compl_mem hY)
    rw [hμ.compl hℬ hY] at hYc
    simp only [canonDual_apply, Pi.sub_apply]
    linarith
  have hdiff_chg : IsNonnegChargeOn ℬ (upperCharge ℬ φ - μ) :=
    ⟨huc.isChargeOn.sub hμ,
      fun Y hY ↦ (hmsf.nonneg hℬ.empty_mem hY).trans (hdual_le Y hY)⟩
  have huc_le := upperCharge_le_of_le_nonnegCharge hℬ hdiff_chg hdual_le hX
  have hlow := lowerChargeOn_eq_sub_upperCharge hℬ hsub hmono h0 hsb hX
  simp only [Pi.sub_apply] at huc_le
  linarith

/-- Characterization of `MeasureTheory.lowerChargeOn`: for a strongly bounded increasing
submodular function `φ` on a set algebra `ℬ` with `φ ∅ = 0`, `lowerChargeOn ℬ φ` is a nonnegative
charge on `ℬ`, `φ - lowerChargeOn ℬ φ` is increasing on `ℬ`, and `lowerChargeOn ℬ φ` is the
unique largest charge on `ℬ` with this property. -/
theorem lowerChargeOn_spec {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsNonnegChargeOn ℬ (lowerChargeOn ℬ φ) ∧
      MonotoneOn (φ - lowerChargeOn ℬ φ) ℬ ∧
      ∀ μ : Set α → ℝ, IsChargeOn ℬ μ → MonotoneOn (φ - μ) ℬ →
        ∀ X ∈ ℬ, μ X ≤ lowerChargeOn ℬ φ X :=
  ⟨isNonnegChargeOn_lowerChargeOn hℬ hsub hmono h0 hsb,
    monotoneOn_sub_lowerChargeOn hℬ hsub hmono h0 hsb,
    fun _ hμ hmonoμ _ hX ↦ le_lowerChargeOn_of_monotoneOn_sub hℬ hsub hmono h0 hsb hμ hmonoμ hX⟩

/-- Uniqueness of `MeasureTheory.lowerChargeOn`: any charge `μ` on `ℬ` such that `φ - μ` is
increasing on `ℬ` and `μ` is maximal among such charges coincides with `lowerChargeOn ℬ φ` on
`ℬ`, provided `φ` is strongly bounded on `ℬ`. -/
theorem eq_lowerChargeOn_of_maximal {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ μ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) (hμ : IsChargeOn ℬ μ) (hmonoμ : MonotoneOn (φ - μ) ℬ)
    (hmax : ∀ ν : Set α → ℝ, IsChargeOn ℬ ν → MonotoneOn (φ - ν) ℬ →
      ∀ X ∈ ℬ, ν X ≤ μ X)
    {X : Set α} (hX : X ∈ ℬ) :
    μ X = lowerChargeOn ℬ φ X := by
  obtain ⟨hlow, hm_low, hmax_low⟩ := lowerChargeOn_spec hℬ hsub hmono h0 hsb
  exact le_antisymm (hmax_low μ hμ hmonoμ X hX)
    (hmax (lowerChargeOn ℬ φ) hlow.isChargeOn hm_low X hX)

/-- A pair `(φ, ψ)` of submodular functions on `ℬ` is *diverging* (equivalently, the identity map
`φ → ψ` is a strong map) if `φ - ψ` is increasing on `ℬ`. -/
def IsDivergingOn (ℬ : Set (Set α)) (φ ψ : Set α → ℝ) : Prop :=
  IsSubmodularOn ℬ φ ∧ IsSubmodularOn ℬ ψ ∧ MonotoneOn (φ - ψ) ℬ

/-- Definitional unfolding of `MeasureTheory.IsDivergingOn`. -/
theorem isDivergingOn_def (ℬ : Set (Set α)) (φ ψ : Set α → ℝ) :
    IsDivergingOn ℬ φ ψ =
      (IsSubmodularOn ℬ φ ∧ IsSubmodularOn ℬ ψ ∧ MonotoneOn (φ - ψ) ℬ) := rfl

/-- Logical characterization of `MeasureTheory.IsDivergingOn`. -/
@[simp, grind =]
theorem isDivergingOn_iff (ℬ : Set (Set α)) (φ ψ : Set α → ℝ) :
    IsDivergingOn ℬ φ ψ ↔
      IsSubmodularOn ℬ φ ∧ IsSubmodularOn ℬ ψ ∧ MonotoneOn (φ - ψ) ℬ := Iff.rfl

/-- First submodularity projection for `MeasureTheory.IsDivergingOn`. -/
theorem IsDivergingOn.isSubmodularOn_fst {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (h : IsDivergingOn ℬ φ ψ) : IsSubmodularOn ℬ φ := h.1

/-- Second submodularity projection for `MeasureTheory.IsDivergingOn`. -/
theorem IsDivergingOn.isSubmodularOn_snd {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (h : IsDivergingOn ℬ φ ψ) : IsSubmodularOn ℬ ψ := h.2.1

/-- Difference-monotonicity projection for `MeasureTheory.IsDivergingOn`. -/
theorem IsDivergingOn.monotoneOn_sub {ℬ : Set (Set α)} {φ ψ : Set α → ℝ}
    (h : IsDivergingOn ℬ φ ψ) : MonotoneOn (φ - ψ) ℬ := h.2.2

/-- Divergence restricts to subfamilies. -/
theorem IsDivergingOn.mono {ℬ₁ ℬ₂ : Set (Set α)} (hsub : ℬ₁ ⊆ ℬ₂) {φ ψ : Set α → ℝ}
    (h : IsDivergingOn ℬ₂ φ ψ) : IsDivergingOn ℬ₁ φ ψ :=
  ⟨h.isSubmodularOn_fst.mono hsub, h.isSubmodularOn_snd.mono hsub, h.monotoneOn_sub.mono hsub⟩

/-- `(upperCharge ℬ φ, φ)` is diverging when `φ` is strongly bounded, nonnegative, submodular on
`ℬ`, and vanishes at `∅`. -/
theorem isDivergingOn_upperCharge {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (h0 : φ ∅ = 0) (hnn : ∀ X ∈ ℬ, 0 ≤ φ X)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsDivergingOn ℬ (upperCharge ℬ φ) φ := by
  obtain ⟨huc, hm, -⟩ := upperCharge_spec hℬ hsub h0 hnn hsb
  exact ⟨huc.isSubmodularOn hℬ, hsub, hm⟩

/-- `(φ, lowerChargeOn ℬ φ)` is diverging when `φ` is strongly bounded, increasing, submodular on
`ℬ`, and vanishes at `∅`. -/
theorem isDivergingOn_lowerChargeOn {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ}
    (hsub : IsSubmodularOn ℬ φ) (hmono : MonotoneOn φ ℬ) (h0 : φ ∅ = 0)
    (hsb : IsStronglyBoundedOn ℬ φ) :
    IsDivergingOn ℬ φ (lowerChargeOn ℬ φ) := by
  obtain ⟨hlow, hm, -⟩ := lowerChargeOn_spec hℬ hsub hmono h0 hsb
  exact ⟨hsub, hlow.isSubmodularOn hℬ, hm⟩

end Duality

/-! ### 4. Positive Intended-Domain Witnesses -/

section Witnesses

/-- Rank function of the uniform matroid `U_{2,3}` on `Fin 3`: `X ↦ min |X| 2`. -/
noncomputable def finThreeCapTwo (X : Set (Fin 3)) : ℝ :=
  by classical exact min ((Finset.univ.filter (· ∈ X)).card : ℝ) 2

private lemma finThreeCapTwo_eq (X : Set (Fin 3)) [DecidablePred (· ∈ X)] :
    finThreeCapTwo X = min ((Finset.univ.filter (· ∈ X)).card : ℝ) 2 := by
  dsimp only [finThreeCapTwo]
  refine congrArg (min · (2 : ℝ)) (congrArg Nat.cast (congrArg Finset.card ?_))
  ext x
  simp

/-- Positive finite intended-domain witness: `finThreeCapTwo` is increasing, submodular,
non-modular, strongly bounded, vanishes at `∅`, and satisfies `lowerChargeOn_spec`. -/
theorem finThreeCapTwo_witness :
    IsSubmodularOn Set.univ finThreeCapTwo ∧
      MonotoneOn finThreeCapTwo Set.univ ∧
      finThreeCapTwo ∅ = 0 ∧
      ¬ IsModularOn Set.univ finThreeCapTwo ∧
      IsStronglyBoundedOn Set.univ finThreeCapTwo ∧
      IsNonnegChargeOn Set.univ (lowerChargeOn Set.univ finThreeCapTwo) ∧
      MonotoneOn (finThreeCapTwo - lowerChargeOn Set.univ finThreeCapTwo) Set.univ := by
  classical
  have hsub : IsSubmodularOn Set.univ finThreeCapTwo := by
    rw [isSubmodularOn_univ_iff_singleton_insert]
    intro X u hu v hv huv
    let sX : Finset (Fin 3) := Finset.univ.filter (· ∈ X)
    have huX : u ∉ sX := by simp [sX, hu]
    have hvX : v ∉ sX := by simp [sX, hv]
    have h1 : Finset.univ.filter (· ∈ insert u X) = insert u sX := by ext x; simp [sX]
    have h2 : Finset.univ.filter (· ∈ insert v X) = insert v sX := by ext x; simp [sX]
    have h12 : Finset.univ.filter (· ∈ insert u (insert v X)) = insert u (insert v sX) := by
      ext x; simp [sX]
    have hcu : (insert u sX).card = sX.card + 1 := Finset.card_insert_of_notMem huX
    have hcv : (insert v sX).card = sX.card + 1 := Finset.card_insert_of_notMem hvX
    have hcuv : (insert u (insert v sX)).card = sX.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [huX, huv]), hcv]
    rw [finThreeCapTwo_eq, finThreeCapTwo_eq, finThreeCapTwo_eq, finThreeCapTwo_eq,
      h12, h1, h2, hcuv, hcu, hcv]
    push_cast
    rcases (by omega : sX.card = 0 ∨ sX.card = 1 ∨ 2 ≤ sX.card) with hc0 | hc1 | hc2
    · rw [hc0]; norm_num
    · rw [hc1]; norm_num
    · have hR : (2 : ℝ) ≤ sX.card := by exact_mod_cast hc2
      rw [min_eq_right (by linarith), min_eq_right hR, min_eq_right (by linarith)]
  have hmono : MonotoneOn finThreeCapTwo Set.univ := fun A _ B _ hAB ↦ by
    rw [finThreeCapTwo_eq, finThreeCapTwo_eq]
    refine min_le_min_right 2 ?_
    exact_mod_cast Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hAB hx
  have h0 : finThreeCapTwo ∅ = 0 := by simp [finThreeCapTwo]
  have hnn : ∀ X : Set (Fin 3), 0 ≤ finThreeCapTwo X := fun X ↦ by
    dsimp only [finThreeCapTwo]; exact le_min (Nat.cast_nonneg _) (by norm_num)
  have hsb : IsStronglyBoundedOn Set.univ finThreeCapTwo :=
    (upperCharge_eq_sum_singletons hsub h0 hnn).1
  have hnmod : ¬ IsModularOn Set.univ finThreeCapTwo := by
    intro hm
    have heq := hm.apply (Set.mem_univ ({0} : Set (Fin 3))) (Set.mem_univ ({1, 2} : Set (Fin 3)))
    have hU : ({0} : Set (Fin 3)) ∪ {1, 2} = Set.univ := by ext x; fin_cases x <;> simp
    have hI : ({0} : Set (Fin 3)) ∩ {1, 2} = ∅ := by ext x; fin_cases x <;> simp
    rw [hU, hI, h0, add_zero, finThreeCapTwo_eq, finThreeCapTwo_eq, finThreeCapTwo_eq] at heq
    have hA : (Finset.univ.filter (· ∈ ({0} : Set (Fin 3)))).card = 1 := by decide
    have hB : (Finset.univ.filter (· ∈ ({1, 2} : Set (Fin 3)))).card = 2 := by decide
    have hUc : (Finset.univ.filter (· ∈ (Set.univ : Set (Fin 3)))).card = 3 := by decide
    rw [hA, hB, hUc] at heq
    norm_num at heq
  obtain ⟨hlow, hm_sub, -⟩ := lowerChargeOn_spec isSetAlgebra_univ hsub hmono h0 hsb
  exact ⟨hsub, hmono, h0, hnmod, hsb, hlow, hm_sub⟩

/-- Non-modular increasing submodular set function on `ℕ`:
`X ↦ (if 0 ∈ X ∨ 1 ∈ X then 1 else 0) + (if 2 ∈ X then 1 else 0)`. -/
noncomputable def natTwoPlusOne (X : Set ℕ) : ℝ :=
  by classical exact (if (0 : ℕ) ∈ X ∨ 1 ∈ X then (1 : ℝ) else 0) + (if 2 ∈ X then 1 else 0)

/-- Positive infinite intended-domain witness on `(ℕ, Set.univ)` with nontrivial nonzero lower
bounding charge (`lowerChargeOn Set.univ natTwoPlusOne {2} = 1`). -/
theorem natTwoPlusOne_witness :
    IsSubmodularOn Set.univ natTwoPlusOne ∧
      MonotoneOn natTwoPlusOne Set.univ ∧
      natTwoPlusOne ∅ = 0 ∧
      IsStronglyBoundedOn Set.univ natTwoPlusOne ∧
      ¬ IsModularOn Set.univ natTwoPlusOne ∧
      upperCharge Set.univ natTwoPlusOne {0} = 1 ∧
      lowerChargeOn Set.univ natTwoPlusOne {2} = 1 ∧
      IsNonnegChargeOn Set.univ (lowerChargeOn Set.univ natTwoPlusOne) := by
  classical
  let dirac : ℕ → Set ℕ → ℝ := fun k X ↦ if k ∈ X then 1 else 0
  have hdirac_chg : ∀ k : ℕ, IsNonnegChargeOn Set.univ (dirac k) := fun k ↦
    ⟨⟨by simp [dirac], fun A _ B _ hdj ↦ by
        dsimp only [dirac]
        by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B
        · exact (Set.disjoint_left.mp hdj hkA hkB).elim
        · simp [hkA, hkB]
        · simp [hkA, hkB]
        · simp [hkA, hkB]⟩,
      fun X _ ↦ by dsimp only [dirac]; split_ifs <;> norm_num⟩
  let f01 : Set ℕ → ℝ := fun X ↦ if (0 : ℕ) ∈ X ∨ 1 ∈ X then 1 else 0
  have hf01_sub : IsSubmodularOn Set.univ f01 := by
    rw [isSubmodularOn_iff]
    intro A _ B _
    dsimp only [f01]
    by_cases a0 : (0 : ℕ) ∈ A <;> by_cases a1 : (1 : ℕ) ∈ A <;>
      by_cases b0 : (0 : ℕ) ∈ B <;> by_cases b1 : (1 : ℕ) ∈ B <;>
      simp only [Set.mem_union, Set.mem_inter_iff, a0, a1, b0, b1] <;> norm_num
  have hf01_mono : MonotoneOn f01 Set.univ := fun A _ B _ hAB ↦ by
    dsimp only [f01]
    by_cases hA : (0 : ℕ) ∈ A ∨ 1 ∈ A
    · have hB : (0 : ℕ) ∈ B ∨ 1 ∈ B := hA.elim (fun h ↦ Or.inl (hAB h)) (fun h ↦ Or.inr (hAB h))
      simp [hA, hB]
    · simp only [hA, ↓reduceIte]; split_ifs <;> norm_num
  have hsum_eq : natTwoPlusOne = f01 + dirac 2 := by
    ext X; simp [natTwoPlusOne, f01, dirac]
  have hsub : IsSubmodularOn Set.univ natTwoPlusOne := by
    rw [hsum_eq]
    exact hf01_sub.add ((hdirac_chg 2).isSubmodularOn isSetAlgebra_univ)
  have hmono : MonotoneOn natTwoPlusOne Set.univ := by
    rw [hsum_eq]
    exact monotoneOn_add hf01_mono ((hdirac_chg 2).monotoneOn isSetAlgebra_univ)
  have h0 : natTwoPlusOne ∅ = 0 := by simp [natTwoPlusOne]
  let μ : Set ℕ → ℝ := dirac 0 + dirac 1 + dirac 2
  have hμ : IsNonnegChargeOn Set.univ μ :=
    ((hdirac_chg 0).add (hdirac_chg 1)).add (hdirac_chg 2)
  have hle_μ : ∀ X ∈ Set.univ, natTwoPlusOne X ≤ μ X := fun X _ ↦ by
    dsimp only [natTwoPlusOne, μ, dirac, Pi.add_apply]
    by_cases h0X : (0 : ℕ) ∈ X <;> by_cases h1X : (1 : ℕ) ∈ X <;>
      by_cases h2X : (2 : ℕ) ∈ X <;> simp [h0X, h1X, h2X]
  have hsb : IsStronglyBoundedOn Set.univ natTwoPlusOne :=
    isStronglyBoundedOn_of_le_charge isSetAlgebra_univ hμ.isChargeOn hle_μ
  have hnmod : ¬ IsModularOn Set.univ natTwoPlusOne := by
    intro hm
    have heq := hm.apply (Set.mem_univ ({0} : Set ℕ)) (Set.mem_univ ({1} : Set ℕ))
    have hU : ({0} : Set ℕ) ∪ {1} = {0, 1} := by ext x; simp [or_comm]
    have hI : ({0} : Set ℕ) ∩ {1} = ∅ := by ext x; simp
    rw [hU, hI] at heq
    simp only [natTwoPlusOne, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_empty_iff_false,
      or_self, ↓reduceIte, one_ne_zero] at heq
    norm_num at heq
  have huc0 : upperCharge Set.univ natTwoPlusOne {0} = 1 := by
    have hnn0 : 0 ≤ natTwoPlusOne {0} := by simp [natTwoPlusOne]
    rw [upperCharge_singleton (Set.mem_univ ({0} : Set ℕ)) hnn0]
    simp [natTwoPlusOne]
  obtain ⟨hlow, hm_low, hmax⟩ := lowerChargeOn_spec isSetAlgebra_univ hsub hmono h0 hsb
  have hlow2 : lowerChargeOn Set.univ natTwoPlusOne {2} = 1 := by
    apply le_antisymm
    · have hle_diff := hm_low (Set.mem_univ (∅ : Set ℕ)) (Set.mem_univ ({2} : Set ℕ))
        (Set.empty_subset _)
      simp only [Pi.sub_apply, h0, hlow.isChargeOn.empty_eq_zero, sub_zero] at hle_diff
      have hv2 : natTwoPlusOne {2} = 1 := by simp [natTwoPlusOne]
      linarith
    · have hm_d2 : MonotoneOn (natTwoPlusOne - dirac 2) Set.univ := by
        simpa [hsum_eq] using hf01_mono
      have hge := hmax (dirac 2) (hdirac_chg 2).isChargeOn hm_d2 {2} (Set.mem_univ _)
      simpa [dirac] using hge
  exact ⟨hsub, hmono, h0, hsb, hnmod, huc0, hlow2, hlow⟩

end Witnesses

end MeasureTheory
