module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.SetAlgebra

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Set Capacities on Set Families and Measurable Spaces

This module develops general real-valued set capacities on arbitrary families `𝒮 : Set (Set Ω)` of
subsets and their specializations to measurable spaces `[MeasurableSpace Ω]`.

We formulate unbundled predicates (`IsCapacityOn`, `IsMonotoneOn`, `IsSubadditiveOn`,
`IsSubmodularOn`, `IsSuperadditiveOn`, `IsSupermodularOn`, `IsAdditiveOn`,
`IsContinuousFromBelowOn`, `IsContinuousFromAboveOn`, `IsContinuousOn`, `IsNullOn`,
`IsNullAdditiveOn`) together with measurable-space counterparts (`IsCapacity`, `IsMonotone`,
`IsSubadditive`, `IsSubmodular`, `IsSuperadditive`, `IsSupermodular`, `IsAdditive`,
`IsContinuousFromBelow`, `IsContinuousFromAbove`, `IsContinuous`, `IsNull`, `IsNullAdditive`).

Beyond basic closure properties under nonnegative linear combinations, we establish:
1. implications from submodularity and supermodularity to subadditivity and superadditivity,
   unconditional binary union bounds, symmetric-difference Lipschitz estimates, null-additivity of
   monotone subadditive capacities, and upgrading continuity from above to full continuity under
   subadditivity on rings of sets and measurable spaces;
2. duality under the conjugate capacity `conjugate ν A = ν Set.univ - ν Aᶜ`, exchanging
   submodularity with supermodularity and continuity from above with continuity from below;
3. the outer capacity extension `outerExtension ν S = sInf (ν '' {A | MeasurableSet A ∧ S ⊆ A})`
   from measurable sets to `Set.univ`, preserving monotonicity, subadditivity, submodularity, and
   vanishing along decreasing measurable sequences shrinking to `∅`;
4. compatibility with finite measures via `Measure.real`, and three concrete non-additive or
   discontinuous benchmark capacities (`supWeightCapacity`, `unanimityBoolCapacity`,
   `cofiniteIndicatorCapacity`) separating the structural axioms.

## Main declarations

- `MeasureTheory.SetCapacity.IsCapacityOn`, `MeasureTheory.SetCapacity.IsMonotoneOn`,
  `MeasureTheory.SetCapacity.IsSubadditiveOn`, `MeasureTheory.SetCapacity.IsSubmodularOn`,
  `MeasureTheory.SetCapacity.IsSuperadditiveOn`, `MeasureTheory.SetCapacity.IsSupermodularOn`,
  `MeasureTheory.SetCapacity.IsAdditiveOn`, `MeasureTheory.SetCapacity.IsContinuousFromBelowOn`,
  `MeasureTheory.SetCapacity.IsContinuousFromAboveOn`, `MeasureTheory.SetCapacity.IsContinuousOn`,
  `MeasureTheory.SetCapacity.IsNullOn`, `MeasureTheory.SetCapacity.IsNullAdditiveOn`: capacity
  predicates on an arbitrary set family `𝒮 : Set (Set Ω)`.
- `MeasureTheory.SetCapacity.measurableSets`, `MeasureTheory.SetCapacity.IsCapacity`,
  `MeasureTheory.SetCapacity.IsMonotone`, `MeasureTheory.SetCapacity.IsSubadditive`,
  `MeasureTheory.SetCapacity.IsSubmodular`, `MeasureTheory.SetCapacity.IsSuperadditive`,
  `MeasureTheory.SetCapacity.IsSupermodular`, `MeasureTheory.SetCapacity.IsAdditive`,
  `MeasureTheory.SetCapacity.IsContinuousFromBelow`,
  `MeasureTheory.SetCapacity.IsContinuousFromAbove`, `MeasureTheory.SetCapacity.IsContinuous`,
  `MeasureTheory.SetCapacity.IsNull`, `MeasureTheory.SetCapacity.IsNullAdditive`,
  `MeasureTheory.SetCapacity.isNull_iff_apply_eq_zero`: measurable-space capacity predicates.
- `MeasureTheory.SetCapacity.IsMonotone.union_le_of_isSubadditive`,
  `MeasureTheory.SetCapacity.IsMonotone.abs_sub_le_symmDiff`,
  `MeasureTheory.SetCapacity.IsMonotone.isNullAdditive_of_isSubadditive`,
  `IsMonotone.isContinuousFromBelow_of_isSubadditive_of_isContinuousFromAbove`,
  `IsMonotone.isContinuous_of_isSubadditive_of_isContinuousFromAbove`:
  structural consequences of monotonicity and subadditivity.
- `MeasureTheory.SetCapacity.conjugate`, `MeasureTheory.SetCapacity.conjugate_conjugate`,
  `MeasureTheory.SetCapacity.IsMonotone.conjugate`,
  `MeasureTheory.SetCapacity.IsSubmodular.conjugate`,
  `MeasureTheory.SetCapacity.IsSupermodular.conjugate`,
  `MeasureTheory.SetCapacity.IsContinuousFromAbove.conjugate_below`,
  `MeasureTheory.SetCapacity.IsContinuousFromBelow.conjugate_above`: conjugate capacity duality.
- `MeasureTheory.SetCapacity.outerExtension`,
  `MeasureTheory.SetCapacity.outerExtension_eq_of_measurableSet`,
  `MeasureTheory.SetCapacity.monotone_outerExtension`,
  `MeasureTheory.SetCapacity.isMonotoneOn_univ_outerExtension`,
  `MeasureTheory.SetCapacity.isSubadditiveOn_univ_outerExtension`,
  `MeasureTheory.SetCapacity.tendsto_outerExtension_inter_of_antitone_empty`: outer capacity
  extension to all subsets of `Ω`.
- `MeasureTheory.SetCapacity.isMonotone_measureReal`,
  `MeasureTheory.SetCapacity.isSubmodular_measureReal`,
  `MeasureTheory.SetCapacity.isSupermodular_measureReal`,
  `MeasureTheory.SetCapacity.isContinuous_measureReal`,
  `MeasureTheory.SetCapacity.isNullAdditive_measureReal`: finite measures as capacities.
- `MeasureTheory.SetCapacity.supWeightCapacity`,
  `MeasureTheory.SetCapacity.unanimityBoolCapacity`,
  `MeasureTheory.SetCapacity.cofiniteIndicatorCapacity`: concrete non-additive and discontinuous
  capacity witnesses on `ℕ` and `Bool`.

## References

* Youcef Askoura, *The Dunford-Choquet integral*, arXiv:2606.15170 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology symmDiff

namespace MeasureTheory.SetCapacity

/-! ### Unbundled Predicates on a Set Family -/

section SetFamily

variable {Ω : Type*} {𝒮 𝒯 : Set (Set Ω)} {ν ν₁ ν₂ : Set Ω → ℝ} {A B E Z : Set Ω} {c : ℝ}

/-- A real-valued set function `ν` is a *capacity* on `𝒮` if it is nonnegative on `𝒮` and assigns
`0` to `∅`. -/
@[expose] def IsCapacityOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  (∀ A ∈ 𝒮, 0 ≤ ν A) ∧ ν ∅ = 0

theorem isCapacityOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsCapacityOn 𝒮 ν ↔ (∀ A ∈ 𝒮, 0 ≤ ν A) ∧ ν ∅ = 0 := Iff.rfl
@[simp, grind =] theorem isCapacityOn_iff : IsCapacityOn 𝒮 ν ↔ (∀ A ∈ 𝒮, 0 ≤ ν A) ∧ ν ∅ = 0 :=
  Iff.rfl
/-- Nonnegativity of a capacity `ν` on any member of `𝒮`. -/
theorem IsCapacityOn.nonneg (h : IsCapacityOn 𝒮 ν) (hA : A ∈ 𝒮) : 0 ≤ ν A := h.1 A hA
/-- Vanishing of a capacity `ν` on `∅`. -/
theorem IsCapacityOn.empty (h : IsCapacityOn 𝒮 ν) : ν ∅ = 0 := h.2
/-- Restricting `IsCapacityOn` to a smaller set family. -/
theorem IsCapacityOn.mono_set (h : IsCapacityOn 𝒯 ν) (h𝒮𝒯 : 𝒮 ⊆ 𝒯) : IsCapacityOn 𝒮 ν :=
  ⟨fun A hA ↦ h.1 A (h𝒮𝒯 hA), h.2⟩
/-- The zero set function is a capacity on every set family. -/
theorem isCapacityOn_zero (𝒮 : Set (Set Ω)) : IsCapacityOn 𝒮 0 := ⟨fun _ _ ↦ le_rfl, rfl⟩
/-- Pointwise sum of two capacities on `𝒮`. -/
theorem IsCapacityOn.add (h₁ : IsCapacityOn 𝒮 ν₁) (h₂ : IsCapacityOn 𝒮 ν₂) :
    IsCapacityOn 𝒮 (ν₁ + ν₂) :=
  ⟨fun _ hA ↦ add_nonneg (h₁.nonneg hA) (h₂.nonneg hA), by simp [h₁.empty, h₂.empty]⟩
/-- Nonnegative scalar multiple of a capacity on `𝒮`. -/
theorem IsCapacityOn.smul (hc : 0 ≤ c) (h : IsCapacityOn 𝒮 ν) : IsCapacityOn 𝒮 (c • ν) :=
  ⟨fun _ hA ↦ mul_nonneg hc (h.nonneg hA), by simp [h.empty]⟩

/-- A set function `ν` is a *monotone capacity* on `𝒮` if it is a capacity on `𝒮` and preserves
inclusion among members of `𝒮`. -/
@[expose] def IsMonotoneOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  IsCapacityOn 𝒮 ν ∧ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → A ⊆ B → ν A ≤ ν B

theorem isMonotoneOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsMonotoneOn 𝒮 ν ↔ IsCapacityOn 𝒮 ν ∧ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → A ⊆ B → ν A ≤ ν B := Iff.rfl
@[simp, grind =] theorem isMonotoneOn_iff :
    IsMonotoneOn 𝒮 ν ↔ IsCapacityOn 𝒮 ν ∧ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → A ⊆ B → ν A ≤ ν B := Iff.rfl
/-- Underlying capacity predicate of a monotone capacity on `𝒮`. -/
theorem IsMonotoneOn.isCapacityOn (h : IsMonotoneOn 𝒮 ν) : IsCapacityOn 𝒮 ν := h.1
/-- Nonnegativity of a monotone capacity on any member of `𝒮`. -/
theorem IsMonotoneOn.nonneg (h : IsMonotoneOn 𝒮 ν) (hA : A ∈ 𝒮) : 0 ≤ ν A := h.1.nonneg hA
/-- Vanishing of a monotone capacity on `∅`. -/
theorem IsMonotoneOn.empty (h : IsMonotoneOn 𝒮 ν) : ν ∅ = 0 := h.1.empty
/-- Inclusion monotonicity of `ν` across members of `𝒮`. -/
theorem IsMonotoneOn.mono (h : IsMonotoneOn 𝒮 ν) (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) (hAB : A ⊆ B) :
    ν A ≤ ν B := h.2 hA hB hAB
/-- Restricting `IsMonotoneOn` to a smaller set family. -/
theorem IsMonotoneOn.mono_set (h : IsMonotoneOn 𝒯 ν) (h𝒮𝒯 : 𝒮 ⊆ 𝒯) : IsMonotoneOn 𝒮 ν :=
  ⟨h.1.mono_set h𝒮𝒯, fun _ _ hA hB hAB ↦ h.2 (h𝒮𝒯 hA) (h𝒮𝒯 hB) hAB⟩
/-- The zero set function is a monotone capacity on every set family. -/
theorem isMonotoneOn_zero (𝒮 : Set (Set Ω)) : IsMonotoneOn 𝒮 0 :=
  ⟨isCapacityOn_zero 𝒮, fun _ _ _ _ _ ↦ le_rfl⟩
/-- Pointwise sum of two monotone capacities on `𝒮`. -/
theorem IsMonotoneOn.add (h₁ : IsMonotoneOn 𝒮 ν₁) (h₂ : IsMonotoneOn 𝒮 ν₂) :
    IsMonotoneOn 𝒮 (ν₁ + ν₂) :=
  ⟨h₁.1.add h₂.1, fun _ _ hA hB hAB ↦ add_le_add (h₁.mono hA hB hAB) (h₂.mono hA hB hAB)⟩
/-- Nonnegative scalar multiple of a monotone capacity on `𝒮`. -/
theorem IsMonotoneOn.smul (hc : 0 ≤ c) (h : IsMonotoneOn 𝒮 ν) : IsMonotoneOn 𝒮 (c • ν) :=
  ⟨h.1.smul hc, fun _ _ hA hB hAB ↦ mul_le_mul_of_nonneg_left (h.mono hA hB hAB) hc⟩

/-- A set function `ν` is *subadditive* on `𝒮` if `ν (A ∪ B) ≤ ν A + ν B` for disjoint
`A, B ∈ 𝒮`. -/
@[expose] def IsSubadditiveOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν (A ∪ B) ≤ ν A + ν B

theorem isSubadditiveOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsSubadditiveOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν (A ∪ B) ≤ ν A + ν B := Iff.rfl
@[simp, grind =] theorem isSubadditiveOn_iff :
    IsSubadditiveOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν (A ∪ B) ≤ ν A + ν B := Iff.rfl
/-- Pointwise sum of two subadditive set functions on `𝒮`. -/
theorem IsSubadditiveOn.add (h₁ : IsSubadditiveOn 𝒮 ν₁) (h₂ : IsSubadditiveOn 𝒮 ν₂) :
    IsSubadditiveOn 𝒮 (ν₁ + ν₂) := fun _ _ hA hB hd ↦ by
  simpa only [Pi.add_apply, add_add_add_comm] using add_le_add (h₁ hA hB hd) (h₂ hA hB hd)
/-- Nonnegative scalar multiple of a subadditive set function on `𝒮`. -/
theorem IsSubadditiveOn.smul (hc : 0 ≤ c) (h : IsSubadditiveOn 𝒮 ν) : IsSubadditiveOn 𝒮 (c • ν) :=
  fun _ _ hA hB hd ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_add] using mul_le_mul_of_nonneg_left (h hA hB hd) hc

/-- A set function `ν` is *submodular* (strongly subadditive) on `𝒮` if
`ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B` for all `A, B ∈ 𝒮`. -/
@[expose] def IsSubmodularOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B

theorem isSubmodularOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsSubmodularOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B := Iff.rfl
@[simp, grind =] theorem isSubmodularOn_iff :
    IsSubmodularOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B := Iff.rfl
/-- Pointwise sum of two submodular set functions on `𝒮`. -/
theorem IsSubmodularOn.add (h₁ : IsSubmodularOn 𝒮 ν₁) (h₂ : IsSubmodularOn 𝒮 ν₂) :
    IsSubmodularOn 𝒮 (ν₁ + ν₂) := fun _ _ hA hB ↦ by
  simpa only [Pi.add_apply, add_add_add_comm] using add_le_add (h₁ hA hB) (h₂ hA hB)
/-- Nonnegative scalar multiple of a submodular set function on `𝒮`. -/
theorem IsSubmodularOn.smul (hc : 0 ≤ c) (h : IsSubmodularOn 𝒮 ν) : IsSubmodularOn 𝒮 (c • ν) :=
  fun _ _ hA hB ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_add] using mul_le_mul_of_nonneg_left (h hA hB) hc

/-- A set function `ν` is *superadditive* on `𝒮` if `ν A + ν B ≤ ν (A ∪ B)` for disjoint
`A, B ∈ 𝒮`. -/
@[expose] def IsSuperadditiveOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν A + ν B ≤ ν (A ∪ B)

theorem isSuperadditiveOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsSuperadditiveOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν A + ν B ≤ ν (A ∪ B) := Iff.rfl
@[simp, grind =] theorem isSuperadditiveOn_iff :
    IsSuperadditiveOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν A + ν B ≤ ν (A ∪ B) := Iff.rfl
/-- Pointwise sum of two superadditive set functions on `𝒮`. -/
theorem IsSuperadditiveOn.add (h₁ : IsSuperadditiveOn 𝒮 ν₁) (h₂ : IsSuperadditiveOn 𝒮 ν₂) :
    IsSuperadditiveOn 𝒮 (ν₁ + ν₂) := fun _ _ hA hB hd ↦ by
  simpa only [Pi.add_apply, add_add_add_comm] using add_le_add (h₁ hA hB hd) (h₂ hA hB hd)
/-- Nonnegative scalar multiple of a superadditive set function on `𝒮`. -/
theorem IsSuperadditiveOn.smul (hc : 0 ≤ c) (h : IsSuperadditiveOn 𝒮 ν) :
    IsSuperadditiveOn 𝒮 (c • ν) := fun _ _ hA hB hd ↦ by
  simpa only [Pi.smul_apply, smul_eq_mul, mul_add] using mul_le_mul_of_nonneg_left (h hA hB hd) hc

/-- A set function `ν` is *supermodular* (2-monotone) on `𝒮` if
`ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B)` for all `A, B ∈ 𝒮`. -/
@[expose] def IsSupermodularOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B)

theorem isSupermodularOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsSupermodularOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B) := Iff.rfl
@[simp, grind =] theorem isSupermodularOn_iff :
    IsSupermodularOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B) := Iff.rfl
/-- Pointwise sum of two supermodular set functions on `𝒮`. -/
theorem IsSupermodularOn.add (h₁ : IsSupermodularOn 𝒮 ν₁) (h₂ : IsSupermodularOn 𝒮 ν₂) :
    IsSupermodularOn 𝒮 (ν₁ + ν₂) := fun _ _ hA hB ↦ by
  simpa only [Pi.add_apply, add_add_add_comm] using add_le_add (h₁ hA hB) (h₂ hA hB)
/-- Nonnegative scalar multiple of a supermodular set function on `𝒮`. -/
theorem IsSupermodularOn.smul (hc : 0 ≤ c) (h : IsSupermodularOn 𝒮 ν) :
    IsSupermodularOn 𝒮 (c • ν) := fun _ _ hA hB ↦ by
  simpa only [Pi.smul_apply, smul_eq_mul, mul_add] using mul_le_mul_of_nonneg_left (h hA hB) hc

/-- A set function `ν` is *finitely additive* on `𝒮` if `ν (A ∪ B) = ν A + ν B` for disjoint
`A, B ∈ 𝒮`. -/
@[expose] def IsAdditiveOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν (A ∪ B) = ν A + ν B

theorem isAdditiveOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsAdditiveOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν (A ∪ B) = ν A + ν B := Iff.rfl
@[simp, grind =] theorem isAdditiveOn_iff :
    IsAdditiveOn 𝒮 ν ↔ ∀ ⦃A B⦄, A ∈ 𝒮 → B ∈ 𝒮 → Disjoint A B → ν (A ∪ B) = ν A + ν B := Iff.rfl
/-- Finite additivity on `𝒮` is equivalent to joint subadditivity and superadditivity on `𝒮`. -/
theorem isAdditiveOn_iff_isSubadditiveOn_and_isSuperadditiveOn :
    IsAdditiveOn 𝒮 ν ↔ IsSubadditiveOn 𝒮 ν ∧ IsSuperadditiveOn 𝒮 ν :=
  ⟨fun h ↦ ⟨fun _ _ hA hB hd ↦ (h hA hB hd).le, fun _ _ hA hB hd ↦ (h hA hB hd).ge⟩,
    fun ⟨h₁, h₂⟩ _ _ hA hB hd ↦ le_antisymm (h₁ hA hB hd) (h₂ hA hB hd)⟩

/-- A set function `ν` is *continuous from below* on `𝒮` if `ν (A n) → ν (⋃ n, A n)` along every
increasing sequence in `𝒮` whose union belongs to `𝒮`. -/
@[expose] def IsContinuousFromBelowOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  ∀ A : ℕ → Set Ω, (∀ n, A n ∈ 𝒮) → Monotone A → (⋃ n, A n) ∈ 𝒮 →
    Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋃ n, A n)))

theorem isContinuousFromBelowOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsContinuousFromBelowOn 𝒮 ν ↔ ∀ A : ℕ → Set Ω, (∀ n, A n ∈ 𝒮) → Monotone A → (⋃ n, A n) ∈ 𝒮 →
      Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋃ n, A n))) := Iff.rfl
@[simp, grind =] theorem isContinuousFromBelowOn_iff :
    IsContinuousFromBelowOn 𝒮 ν ↔ ∀ A : ℕ → Set Ω, (∀ n, A n ∈ 𝒮) → Monotone A → (⋃ n, A n) ∈ 𝒮 →
      Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋃ n, A n))) := Iff.rfl
/-- Pointwise sum of two set functions continuous from below on `𝒮`. -/
theorem IsContinuousFromBelowOn.add (h₁ : IsContinuousFromBelowOn 𝒮 ν₁)
    (h₂ : IsContinuousFromBelowOn 𝒮 ν₂) : IsContinuousFromBelowOn 𝒮 (ν₁ + ν₂) :=
  fun A hA hmono hU ↦ (h₁ A hA hmono hU).add (h₂ A hA hmono hU)
/-- Scalar multiple of a set function continuous from below on `𝒮`. -/
theorem IsContinuousFromBelowOn.smul (c : ℝ) (h : IsContinuousFromBelowOn 𝒮 ν) :
    IsContinuousFromBelowOn 𝒮 (c • ν) := fun A hA hmono hU ↦ (h A hA hmono hU).const_smul c

/-- A set function `ν` is *continuous from above* on `𝒮` if `ν (A n) → ν (⋂ n, A n)` along every
decreasing sequence in `𝒮` whose intersection belongs to `𝒮`. -/
@[expose] def IsContinuousFromAboveOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  ∀ A : ℕ → Set Ω, (∀ n, A n ∈ 𝒮) → Antitone A → (⋂ n, A n) ∈ 𝒮 →
    Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋂ n, A n)))

theorem isContinuousFromAboveOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsContinuousFromAboveOn 𝒮 ν ↔ ∀ A : ℕ → Set Ω, (∀ n, A n ∈ 𝒮) → Antitone A → (⋂ n, A n) ∈ 𝒮 →
      Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋂ n, A n))) := Iff.rfl
@[simp, grind =] theorem isContinuousFromAboveOn_iff :
    IsContinuousFromAboveOn 𝒮 ν ↔ ∀ A : ℕ → Set Ω, (∀ n, A n ∈ 𝒮) → Antitone A → (⋂ n, A n) ∈ 𝒮 →
      Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋂ n, A n))) := Iff.rfl
/-- Pointwise sum of two set functions continuous from above on `𝒮`. -/
theorem IsContinuousFromAboveOn.add (h₁ : IsContinuousFromAboveOn 𝒮 ν₁)
    (h₂ : IsContinuousFromAboveOn 𝒮 ν₂) : IsContinuousFromAboveOn 𝒮 (ν₁ + ν₂) :=
  fun A hA hanti hI ↦ (h₁ A hA hanti hI).add (h₂ A hA hanti hI)
/-- Scalar multiple of a set function continuous from above on `𝒮`. -/
theorem IsContinuousFromAboveOn.smul (c : ℝ) (h : IsContinuousFromAboveOn 𝒮 ν) :
    IsContinuousFromAboveOn 𝒮 (c • ν) := fun A hA hanti hI ↦ (h A hA hanti hI).const_smul c

/-- A set function `ν` is *order-continuous* on `𝒮` if it is continuous both from below and from
above on `𝒮`. -/
@[expose] def IsContinuousOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  IsContinuousFromBelowOn 𝒮 ν ∧ IsContinuousFromAboveOn 𝒮 ν

theorem isContinuousOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsContinuousOn 𝒮 ν ↔ IsContinuousFromBelowOn 𝒮 ν ∧ IsContinuousFromAboveOn 𝒮 ν := Iff.rfl
@[simp, grind =] theorem isContinuousOn_iff :
    IsContinuousOn 𝒮 ν ↔ IsContinuousFromBelowOn 𝒮 ν ∧ IsContinuousFromAboveOn 𝒮 ν := Iff.rfl
/-- Continuity from below extracted from `IsContinuousOn`. -/
theorem IsContinuousOn.below (h : IsContinuousOn 𝒮 ν) : IsContinuousFromBelowOn 𝒮 ν := h.1
/-- Continuity from above extracted from `IsContinuousOn`. -/
theorem IsContinuousOn.above (h : IsContinuousOn 𝒮 ν) : IsContinuousFromAboveOn 𝒮 ν := h.2
/-- Pointwise sum of two continuous set functions on `𝒮`. -/
theorem IsContinuousOn.add (h₁ : IsContinuousOn 𝒮 ν₁) (h₂ : IsContinuousOn 𝒮 ν₂) :
    IsContinuousOn 𝒮 (ν₁ + ν₂) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
/-- Scalar multiple of a continuous set function on `𝒮`. -/
theorem IsContinuousOn.smul (c : ℝ) (h : IsContinuousOn 𝒮 ν) : IsContinuousOn 𝒮 (c • ν) :=
  ⟨h.1.smul c, h.2.smul c⟩

/-- A set `E` is *hereditarily `ν`-null* on `𝒮` if `E ∈ 𝒮` and `ν (Z ∩ E) = 0` for all `Z ∈ 𝒮`. -/
@[expose] def IsNullOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) (E : Set Ω) : Prop :=
  E ∈ 𝒮 ∧ ∀ Z ∈ 𝒮, ν (Z ∩ E) = 0

theorem isNullOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) (E : Set Ω) :
    IsNullOn 𝒮 ν E ↔ E ∈ 𝒮 ∧ ∀ Z ∈ 𝒮, ν (Z ∩ E) = 0 := Iff.rfl
@[simp, grind =] theorem isNullOn_iff : IsNullOn 𝒮 ν E ↔ E ∈ 𝒮 ∧ ∀ Z ∈ 𝒮, ν (Z ∩ E) = 0 := Iff.rfl
/-- Membership in `𝒮` extracted from `IsNullOn`. -/
theorem IsNullOn.mem (h : IsNullOn 𝒮 ν E) : E ∈ 𝒮 := h.1
/-- Vanishing on intersections extracted from `IsNullOn`. -/
theorem IsNullOn.inter_eq_zero (h : IsNullOn 𝒮 ν E) (hZ : Z ∈ 𝒮) : ν (Z ∩ E) = 0 := h.2 Z hZ
/-- Every `IsNullOn 𝒮 ν E` satisfies `ν E = 0` directly via `E ∩ E = E`. -/
theorem IsNullOn.apply_eq_zero (h : IsNullOn 𝒮 ν E) : ν E = 0 := by
  simpa only [inter_self] using h.2 E h.1
/-- On an intersection-closed family `𝒮`, a monotone capacity `ν` makes `E` hereditarily null on
`𝒮` if and only if `E ∈ 𝒮` and `ν E = 0`. -/
theorem IsMonotoneOn.isNullOn_iff_apply_eq_zero (hν : IsMonotoneOn 𝒮 ν) (hinter : InfClosed 𝒮) :
    IsNullOn 𝒮 ν E ↔ E ∈ 𝒮 ∧ ν E = 0 :=
  ⟨fun h ↦ ⟨h.1, h.apply_eq_zero⟩, fun ⟨hE, h0⟩ ↦ ⟨hE, fun _ hZ ↦
    le_antisymm ((hν.mono (hinter hZ hE) hE inter_subset_right).trans_eq h0)
      (hν.nonneg (hinter hZ hE))⟩⟩

/-- A set function `ν` is *null-additive* on `𝒮` if adjoining a hereditarily null set `Z` leaves
`ν E` unchanged for every `E ∈ 𝒮`. -/
@[expose] def IsNullAdditiveOn (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) : Prop :=
  ∀ ⦃E Z⦄, E ∈ 𝒮 → IsNullOn 𝒮 ν Z → ν (E ∪ Z) = ν E

theorem isNullAdditiveOn_def (𝒮 : Set (Set Ω)) (ν : Set Ω → ℝ) :
    IsNullAdditiveOn 𝒮 ν ↔ ∀ ⦃E Z⦄, E ∈ 𝒮 → IsNullOn 𝒮 ν Z → ν (E ∪ Z) = ν E := Iff.rfl
@[simp, grind =] theorem isNullAdditiveOn_iff :
    IsNullAdditiveOn 𝒮 ν ↔ ∀ ⦃E Z⦄, E ∈ 𝒮 → IsNullOn 𝒮 ν Z → ν (E ∪ Z) = ν E := Iff.rfl

end SetFamily

/-! ### Measurable-Space Specializations -/

/-- The family of measurable subsets of a measurable space `Ω`. -/
@[expose] def measurableSets (Ω : Type*) [MeasurableSpace Ω] : Set (Set Ω) := {s | MeasurableSet s}

theorem measurableSets_def (Ω : Type*) [MeasurableSpace Ω] :
    measurableSets Ω = {s | MeasurableSet s} := rfl

section MeasurableSpace

variable {Ω : Type*} [MeasurableSpace Ω] {ν ν₁ ν₂ : Set Ω → ℝ} {A B E Z : Set Ω} {c : ℝ}

@[simp, grind =] theorem mem_measurableSets {s : Set Ω} : s ∈ measurableSets Ω ↔ MeasurableSet s :=
  Iff.rfl
/-- `measurableSets Ω` forms an algebra of sets. -/
theorem isSetAlgebra_measurableSets : IsSetAlgebra (measurableSets Ω) :=
  ⟨MeasurableSet.empty, fun _ hs ↦ hs.compl, fun _ _ hs ht ↦ hs.union ht⟩
/-- `measurableSets Ω` forms a ring of sets. -/
theorem isSetRing_measurableSets : IsSetRing (measurableSets Ω) :=
  isSetAlgebra_measurableSets.isSetRing
/-- `measurableSets Ω` is closed under binary intersections. -/
theorem infClosed_measurableSets : InfClosed (measurableSets Ω) := fun _ hA _ hB ↦ hA.inter hB

/-- A real-valued set function `ν` is a *capacity* on a measurable space `Ω` if it is nonnegative
on measurable sets and satisfies `ν ∅ = 0`. -/
@[expose] def IsCapacity (ν : Set Ω → ℝ) : Prop := IsCapacityOn (measurableSets Ω) ν

theorem isCapacity_def (ν : Set Ω → ℝ) : IsCapacity ν ↔ IsCapacityOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isCapacity_iff :
    IsCapacity ν ↔ (∀ A, MeasurableSet A → 0 ≤ ν A) ∧ ν ∅ = 0 := Iff.rfl
/-- Nonnegativity of a capacity `ν` on measurable sets. -/
theorem IsCapacity.nonneg (h : IsCapacity ν) (hA : MeasurableSet A) : 0 ≤ ν A := h.1 A hA
/-- Vanishing of a capacity `ν` on `∅`. -/
theorem IsCapacity.empty (h : IsCapacity ν) : ν ∅ = 0 := h.2
/-- Pointwise sum of two capacities. -/
theorem IsCapacity.add (h₁ : IsCapacity ν₁) (h₂ : IsCapacity ν₂) : IsCapacity (ν₁ + ν₂) :=
  IsCapacityOn.add h₁ h₂
/-- Nonnegative scalar multiple of a capacity. -/
theorem IsCapacity.smul (hc : 0 ≤ c) (h : IsCapacity ν) : IsCapacity (c • ν) :=
  IsCapacityOn.smul hc h

/-- A set function `ν` is a *monotone capacity* on `Ω` if it is a capacity and preserves inclusion
among measurable sets. -/
@[expose] def IsMonotone (ν : Set Ω → ℝ) : Prop := IsMonotoneOn (measurableSets Ω) ν

theorem isMonotone_def (ν : Set Ω → ℝ) : IsMonotone ν ↔ IsMonotoneOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isMonotone_iff :
    IsMonotone ν ↔ IsCapacity ν ∧ ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B :=
  Iff.rfl
/-- Underlying capacity predicate of a monotone capacity. -/
theorem IsMonotone.isCapacity (h : IsMonotone ν) : IsCapacity ν := h.1
/-- Nonnegativity of a monotone capacity on measurable sets. -/
theorem IsMonotone.nonneg (h : IsMonotone ν) (hA : MeasurableSet A) : 0 ≤ ν A := h.1.nonneg hA
/-- Vanishing of a monotone capacity on `∅`. -/
theorem IsMonotone.empty (h : IsMonotone ν) : ν ∅ = 0 := h.1.empty
/-- Inclusion monotonicity of `ν` across measurable sets. -/
theorem IsMonotone.mono (h : IsMonotone ν) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) : ν A ≤ ν B := h.2 hA hB hAB
/-- Every measurable set has capacity bounded above by `ν Set.univ`. -/
theorem IsMonotone.le_univ (h : IsMonotone ν) (hA : MeasurableSet A) : ν A ≤ ν Set.univ :=
  h.mono hA MeasurableSet.univ (subset_univ A)
/-- The zero set function is a monotone capacity. -/
theorem isMonotone_zero : IsMonotone (0 : Set Ω → ℝ) := isMonotoneOn_zero _
/-- Pointwise sum of two monotone capacities. -/
theorem IsMonotone.add (h₁ : IsMonotone ν₁) (h₂ : IsMonotone ν₂) : IsMonotone (ν₁ + ν₂) :=
  IsMonotoneOn.add h₁ h₂
/-- Nonnegative scalar multiple of a monotone capacity. -/
theorem IsMonotone.smul (hc : 0 ≤ c) (h : IsMonotone ν) : IsMonotone (c • ν) :=
  IsMonotoneOn.smul hc h

/-- A set function `ν` is *subadditive* on measurable sets if `ν (A ∪ B) ≤ ν A + ν B` for disjoint
measurable `A, B`. -/
@[expose] def IsSubadditive (ν : Set Ω → ℝ) : Prop := IsSubadditiveOn (measurableSets Ω) ν

theorem isSubadditive_def (ν : Set Ω → ℝ) :
    IsSubadditive ν ↔ IsSubadditiveOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isSubadditive_iff : IsSubadditive ν ↔
    ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → Disjoint A B → ν (A ∪ B) ≤ ν A + ν B := Iff.rfl
/-- Pointwise sum of two subadditive set functions. -/
theorem IsSubadditive.add (h₁ : IsSubadditive ν₁) (h₂ : IsSubadditive ν₂) :
    IsSubadditive (ν₁ + ν₂) := IsSubadditiveOn.add h₁ h₂
/-- Nonnegative scalar multiple of a subadditive set function. -/
theorem IsSubadditive.smul (hc : 0 ≤ c) (h : IsSubadditive ν) : IsSubadditive (c • ν) :=
  IsSubadditiveOn.smul hc h

/-- A set function `ν` is *submodular* on measurable sets if `ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B`
for all measurable `A, B`. -/
@[expose] def IsSubmodular (ν : Set Ω → ℝ) : Prop := IsSubmodularOn (measurableSets Ω) ν

theorem isSubmodular_def (ν : Set Ω → ℝ) : IsSubmodular ν ↔ IsSubmodularOn (measurableSets Ω) ν :=
  Iff.rfl
@[simp, grind =] theorem isSubmodular_iff : IsSubmodular ν ↔
    ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → ν (A ∪ B) + ν (A ∩ B) ≤ ν A + ν B := Iff.rfl
/-- Pointwise sum of two submodular set functions. -/
theorem IsSubmodular.add (h₁ : IsSubmodular ν₁) (h₂ : IsSubmodular ν₂) : IsSubmodular (ν₁ + ν₂) :=
  IsSubmodularOn.add h₁ h₂
/-- Nonnegative scalar multiple of a submodular set function. -/
theorem IsSubmodular.smul (hc : 0 ≤ c) (h : IsSubmodular ν) : IsSubmodular (c • ν) :=
  IsSubmodularOn.smul hc h

/-- A set function `ν` is *superadditive* on measurable sets if `ν A + ν B ≤ ν (A ∪ B)` for
disjoint measurable `A, B`. -/
@[expose] def IsSuperadditive (ν : Set Ω → ℝ) : Prop := IsSuperadditiveOn (measurableSets Ω) ν

theorem isSuperadditive_def (ν : Set Ω → ℝ) :
    IsSuperadditive ν ↔ IsSuperadditiveOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isSuperadditive_iff : IsSuperadditive ν ↔
    ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → Disjoint A B → ν A + ν B ≤ ν (A ∪ B) := Iff.rfl
/-- Pointwise sum of two superadditive set functions. -/
theorem IsSuperadditive.add (h₁ : IsSuperadditive ν₁) (h₂ : IsSuperadditive ν₂) :
    IsSuperadditive (ν₁ + ν₂) := IsSuperadditiveOn.add h₁ h₂
/-- Nonnegative scalar multiple of a superadditive set function. -/
theorem IsSuperadditive.smul (hc : 0 ≤ c) (h : IsSuperadditive ν) : IsSuperadditive (c • ν) :=
  IsSuperadditiveOn.smul hc h

/-- A set function `ν` is *supermodular* on measurable sets if `ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B)`
for all measurable `A, B`. -/
@[expose] def IsSupermodular (ν : Set Ω → ℝ) : Prop := IsSupermodularOn (measurableSets Ω) ν

theorem isSupermodular_def (ν : Set Ω → ℝ) :
    IsSupermodular ν ↔ IsSupermodularOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isSupermodular_iff : IsSupermodular ν ↔
    ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → ν A + ν B ≤ ν (A ∪ B) + ν (A ∩ B) := Iff.rfl
/-- Pointwise sum of two supermodular set functions. -/
theorem IsSupermodular.add (h₁ : IsSupermodular ν₁) (h₂ : IsSupermodular ν₂) :
    IsSupermodular (ν₁ + ν₂) := IsSupermodularOn.add h₁ h₂
/-- Nonnegative scalar multiple of a supermodular set function. -/
theorem IsSupermodular.smul (hc : 0 ≤ c) (h : IsSupermodular ν) : IsSupermodular (c • ν) :=
  IsSupermodularOn.smul hc h

/-- A set function `ν` is *finitely additive* on measurable sets if `ν (A ∪ B) = ν A + ν B` for
disjoint measurable `A, B`. -/
@[expose] def IsAdditive (ν : Set Ω → ℝ) : Prop := IsAdditiveOn (measurableSets Ω) ν

theorem isAdditive_def (ν : Set Ω → ℝ) : IsAdditive ν ↔ IsAdditiveOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isAdditive_iff : IsAdditive ν ↔
    ∀ ⦃A B⦄, MeasurableSet A → MeasurableSet B → Disjoint A B → ν (A ∪ B) = ν A + ν B := Iff.rfl
/-- Finite additivity on measurable sets is equivalent to subadditivity and superadditivity. -/
theorem isAdditive_iff_isSubadditive_and_isSuperadditive :
    IsAdditive ν ↔ IsSubadditive ν ∧ IsSuperadditive ν :=
  isAdditiveOn_iff_isSubadditiveOn_and_isSuperadditiveOn
/-- A finitely additive set function is subadditive. -/
theorem IsAdditive.isSubadditive (h : IsAdditive ν) : IsSubadditive ν :=
  (isAdditive_iff_isSubadditive_and_isSuperadditive.mp h).1
/-- A finitely additive set function is superadditive. -/
theorem IsAdditive.isSuperadditive (h : IsAdditive ν) : IsSuperadditive ν :=
  (isAdditive_iff_isSubadditive_and_isSuperadditive.mp h).2

/-- A set function `ν` is *continuous from below* on measurable sets if `ν (A n) → ν (⋃ n, A n)`
along every increasing sequence of measurable sets. -/
@[expose] def IsContinuousFromBelow (ν : Set Ω → ℝ) : Prop :=
  IsContinuousFromBelowOn (measurableSets Ω) ν

theorem isContinuousFromBelow_def (ν : Set Ω → ℝ) :
    IsContinuousFromBelow ν ↔ IsContinuousFromBelowOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isContinuousFromBelow_iff :
    IsContinuousFromBelow ν ↔ ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Monotone A →
      Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋃ n, A n))) :=
  ⟨fun h A hA hmono ↦ h A hA hmono (MeasurableSet.iUnion hA), fun h A hA hmono _ ↦ h A hA hmono⟩
/-- Apply `IsContinuousFromBelow` to an increasing sequence of measurable sets. -/
theorem IsContinuousFromBelow.tendsto (h : IsContinuousFromBelow ν) {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A) :
    Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋃ n, A n))) :=
  isContinuousFromBelow_iff.mp h A hA hmono

/-- A set function `ν` is *continuous from above* on measurable sets if `ν (A n) → ν (⋂ n, A n)`
along every decreasing sequence of measurable sets. -/
@[expose] def IsContinuousFromAbove (ν : Set Ω → ℝ) : Prop :=
  IsContinuousFromAboveOn (measurableSets Ω) ν

theorem isContinuousFromAbove_def (ν : Set Ω → ℝ) :
    IsContinuousFromAbove ν ↔ IsContinuousFromAboveOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isContinuousFromAbove_iff :
    IsContinuousFromAbove ν ↔ ∀ A : ℕ → Set Ω, (∀ n, MeasurableSet (A n)) → Antitone A →
      Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋂ n, A n))) :=
  ⟨fun h A hA hanti ↦ h A hA hanti (MeasurableSet.iInter hA), fun h A hA hanti _ ↦ h A hA hanti⟩
/-- Apply `IsContinuousFromAbove` to a decreasing sequence of measurable sets. -/
theorem IsContinuousFromAbove.tendsto (h : IsContinuousFromAbove ν) {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet (A n)) (hanti : Antitone A) :
    Tendsto (fun n ↦ ν (A n)) atTop (𝓝 (ν (⋂ n, A n))) :=
  isContinuousFromAbove_iff.mp h A hA hanti

/-- A set function `ν` is *order-continuous* on measurable sets if it is continuous both from below
and from above. -/
@[expose] def IsContinuous (ν : Set Ω → ℝ) : Prop := IsContinuousOn (measurableSets Ω) ν

theorem isContinuous_def (ν : Set Ω → ℝ) : IsContinuous ν ↔ IsContinuousOn (measurableSets Ω) ν :=
  Iff.rfl
@[simp, grind =] theorem isContinuous_iff :
    IsContinuous ν ↔ IsContinuousFromBelow ν ∧ IsContinuousFromAbove ν := Iff.rfl
/-- Continuity from below extracted from `IsContinuous`. -/
theorem IsContinuous.below (h : IsContinuous ν) : IsContinuousFromBelow ν := h.1
/-- Continuity from above extracted from `IsContinuous`. -/
theorem IsContinuous.above (h : IsContinuous ν) : IsContinuousFromAbove ν := h.2
/-- Pointwise sum of two continuous set functions. -/
theorem IsContinuous.add (h₁ : IsContinuous ν₁) (h₂ : IsContinuous ν₂) : IsContinuous (ν₁ + ν₂) :=
  IsContinuousOn.add h₁ h₂
/-- Scalar multiple of a continuous set function. -/
theorem IsContinuous.smul (c : ℝ) (h : IsContinuous ν) : IsContinuous (c • ν) :=
  IsContinuousOn.smul c h

/-- A set `E` is *hereditarily `ν`-null* if `E` is measurable and `ν (Z ∩ E) = 0` for every
measurable set `Z`. -/
@[expose] def IsNull (ν : Set Ω → ℝ) (E : Set Ω) : Prop := IsNullOn (measurableSets Ω) ν E

theorem isNull_def (ν : Set Ω → ℝ) (E : Set Ω) : IsNull ν E ↔ IsNullOn (measurableSets Ω) ν E :=
  Iff.rfl
@[simp, grind =] theorem isNull_iff :
    IsNull ν E ↔ MeasurableSet E ∧ ∀ Z, MeasurableSet Z → ν (Z ∩ E) = 0 := Iff.rfl
/-- Measurability extracted from `IsNull`. -/
theorem IsNull.measurableSet (h : IsNull ν E) : MeasurableSet E := h.1
/-- Vanishing on measurable intersections extracted from `IsNull`. -/
theorem IsNull.inter_eq_zero (h : IsNull ν E) (hZ : MeasurableSet Z) : ν (Z ∩ E) = 0 := h.2 Z hZ
/-- Vanishing on `E` extracted from `IsNull`. -/
theorem IsNull.apply_eq_zero (h : IsNull ν E) : ν E = 0 := IsNullOn.apply_eq_zero h
/-- For any set function vanishing at `∅`, the empty set is hereditarily null. -/
theorem isNull_empty (h0 : ν ∅ = 0) : IsNull ν ∅ :=
  ⟨MeasurableSet.empty, fun Z _ ↦ by simpa only [inter_empty] using h0⟩
/-- For a monotone capacity on a measurable space, hereditary nullity `IsNull ν E` is equivalent to
`MeasurableSet E ∧ ν E = 0`. -/
theorem isNull_iff_apply_eq_zero (hν : IsMonotone ν) : IsNull ν E ↔ MeasurableSet E ∧ ν E = 0 :=
  IsMonotoneOn.isNullOn_iff_apply_eq_zero hν infClosed_measurableSets

/-- A set function `ν` is *null-additive* on measurable sets if `ν (E ∪ Z) = ν E` for every
measurable `E` and hereditarily null `Z`. -/
@[expose] def IsNullAdditive (ν : Set Ω → ℝ) : Prop := IsNullAdditiveOn (measurableSets Ω) ν

theorem isNullAdditive_def (ν : Set Ω → ℝ) :
    IsNullAdditive ν ↔ IsNullAdditiveOn (measurableSets Ω) ν := Iff.rfl
@[simp, grind =] theorem isNullAdditive_iff :
    IsNullAdditive ν ↔ ∀ ⦃E Z⦄, MeasurableSet E → IsNull ν Z → ν (E ∪ Z) = ν E := Iff.rfl
/-- Apply `IsNullAdditive` to measurable `E` and `IsNull ν Z`. -/
theorem IsNullAdditive.union_eq (h : IsNullAdditive ν) (hE : MeasurableSet E) (hZ : IsNull ν Z) :
    ν (E ∪ Z) = ν E := h hE hZ

end MeasurableSpace

/-! ### Core Structural Implications -/

section Structural

variable {Ω : Type*}

/-- Every submodular set function on `𝒮` vanishing at `∅` is subadditive on `𝒮`. -/
theorem IsSubmodularOn.isSubadditiveOn {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (hsub : IsSubmodularOn 𝒮 ν) (h0 : ν ∅ = 0) : IsSubadditiveOn 𝒮 ν := by
  intro A B hA hB hd; have h := hsub hA hB; rwa [hd.inter_eq, h0, add_zero] at h
/-- Every submodular set function on a measurable space vanishing at `∅` is subadditive. -/
theorem IsSubmodular.isSubadditive [MeasurableSpace Ω] {ν : Set Ω → ℝ} (hsub : IsSubmodular ν)
    (h0 : ν ∅ = 0) : IsSubadditive ν := IsSubmodularOn.isSubadditiveOn hsub h0
/-- Every supermodular set function on `𝒮` vanishing at `∅` is superadditive on `𝒮`. -/
theorem IsSupermodularOn.isSuperadditiveOn {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (hsup : IsSupermodularOn 𝒮 ν) (h0 : ν ∅ = 0) : IsSuperadditiveOn 𝒮 ν := by
  intro A B hA hB hd; have h := hsup hA hB; rwa [hd.inter_eq, h0, add_zero] at h
/-- Every supermodular set function on a measurable space vanishing at `∅` is superadditive. -/
theorem IsSupermodular.isSuperadditive [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hsup : IsSupermodular ν) (h0 : ν ∅ = 0) : IsSuperadditive ν :=
  IsSupermodularOn.isSuperadditiveOn hsup h0

/-- On a ring of sets `𝒮`, a monotone subadditive capacity satisfies `ν (A ∪ B) ≤ ν A + ν B` for
all (not necessarily disjoint) `A, B ∈ 𝒮`. -/
theorem IsMonotoneOn.union_le_of_isSubadditiveOn {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (h𝒮 : IsSetRing 𝒮) (hν : IsMonotoneOn 𝒮 ν) (hsub : IsSubadditiveOn 𝒮 ν) {A B : Set Ω}
    (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) : ν (A ∪ B) ≤ ν A + ν B := by
  have hBA : B \ A ∈ 𝒮 := h𝒮.sdiff_mem hB hA
  calc ν (A ∪ B) = ν (A ∪ (B \ A)) := by rw [union_sdiff_self]
    _ ≤ ν A + ν (B \ A) := hsub hA hBA disjoint_sdiff_self_right
    _ ≤ ν A + ν B := add_le_add le_rfl (hν.mono hBA hB sdiff_subset)

/-- For a monotone subadditive capacity on a measurable space, `ν (A ∪ B) ≤ ν A + ν B` holds for
all measurable `A, B` (not necessarily disjoint). -/
theorem IsMonotone.union_le_of_isSubadditive [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hν : IsMonotone ν) (hsub : IsSubadditive ν) {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : ν (A ∪ B) ≤ ν A + ν B :=
  IsMonotoneOn.union_le_of_isSubadditiveOn isSetRing_measurableSets hν hsub hA hB

/-- Finite subadditivity of a monotone subadditive capacity across an arbitrary finite union of
measurable sets. -/
theorem IsMonotone.biUnion_finset_le_of_isSubadditive {ι : Type*} [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : IsMonotone ν) (hsub : IsSubadditive ν) (I : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ I, MeasurableSet (A i)) : ν (⋃ i ∈ I, A i) ≤ ∑ i ∈ I, ν (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [hν.empty]
  | insert i s hi ih =>
    have hi_m : MeasurableSet (A i) := hA i (Finset.mem_insert_self i s)
    have hs_m : ∀ j ∈ s, MeasurableSet (A j) := fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (hν.union_le_of_isSubadditive hsub hi_m
      (MeasurableSet.biUnion s.countable_toSet hs_m)).trans (add_le_add le_rfl (ih hs_m))

/-- On a ring of sets `𝒮`, a monotone subadditive capacity satisfies the symmetric-difference
Lipschitz estimate `|ν A - ν B| ≤ ν (symmDiff A B)` for all `A, B ∈ 𝒮`. -/
theorem IsMonotoneOn.abs_sub_le_symmDiff {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ} (h𝒮 : IsSetRing 𝒮)
    (hν : IsMonotoneOn 𝒮 ν) (hsub : IsSubadditiveOn 𝒮 ν) {A B : Set Ω} (hA : A ∈ 𝒮)
    (hB : B ∈ 𝒮) : |ν A - ν B| ≤ ν (symmDiff A B) := by
  classical
  have hsymm : ∀ {X Y : Set Ω}, X ∈ 𝒮 → Y ∈ 𝒮 → ν X - ν Y ≤ ν (symmDiff X Y) :=
    fun {X Y} hX hY ↦ by
      have hsd : symmDiff X Y ∈ 𝒮 := h𝒮.union_mem (h𝒮.sdiff_mem hX hY) (h𝒮.sdiff_mem hY hX)
      have hsub_u : X ⊆ Y ∪ symmDiff X Y := fun ω hω ↦
        if hωY : ω ∈ Y then Or.inl hωY else Or.inr (Or.inl ⟨hω, hωY⟩)
      linarith [(hν.mono hX (h𝒮.union_mem hY hsd) hsub_u).trans
        (hν.union_le_of_isSubadditiveOn h𝒮 hsub hY hsd)]
  exact abs_sub_le_iff.mpr ⟨hsymm hA hB, (hsymm hB hA).trans_eq (congrArg ν (symmDiff_comm B A))⟩

/-- For a monotone subadditive capacity on a measurable space, `|ν A - ν B| ≤ ν (symmDiff A B)`
for all measurable `A, B`. -/
theorem IsMonotone.abs_sub_le_symmDiff [MeasurableSpace Ω] {ν : Set Ω → ℝ} (hν : IsMonotone ν)
    (hsub : IsSubadditive ν) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |ν A - ν B| ≤ ν (symmDiff A B) :=
  IsMonotoneOn.abs_sub_le_symmDiff isSetRing_measurableSets hν hsub hA hB

/-- On a ring of sets `𝒮`, every monotone subadditive capacity is null-additive on `𝒮`. -/
theorem IsMonotoneOn.isNullAdditiveOn_of_isSubadditiveOn {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (h𝒮 : IsSetRing 𝒮) (hν : IsMonotoneOn 𝒮 ν) (hsub : IsSubadditiveOn 𝒮 ν) :
    IsNullAdditiveOn 𝒮 ν := fun E Z hE hZ ↦
  le_antisymm
    ((hν.union_le_of_isSubadditiveOn h𝒮 hsub hE hZ.1).trans_eq (by rw [hZ.apply_eq_zero, add_zero]))
    (hν.mono hE (h𝒮.union_mem hE hZ.1) subset_union_left)

/-- Every monotone subadditive capacity on a measurable space is null-additive. -/
theorem IsMonotone.isNullAdditive_of_isSubadditive [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hν : IsMonotone ν) (hsub : IsSubadditive ν) : IsNullAdditive ν :=
  IsMonotoneOn.isNullAdditiveOn_of_isSubadditiveOn isSetRing_measurableSets hν hsub

/-- On a ring of sets `𝒮`, a monotone subadditive capacity that is continuous from above on `𝒮` is
automatically continuous from below on `𝒮`. -/
theorem IsMonotoneOn.isContinuousFromBelowOn_of_isSubadditiveOn {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (h𝒮 : IsSetRing 𝒮) (hν : IsMonotoneOn 𝒮 ν) (hsub : IsSubadditiveOn 𝒮 ν)
    (habove : IsContinuousFromAboveOn 𝒮 ν) : IsContinuousFromBelowOn 𝒮 ν := by
  intro B hB hmono hU
  let D : ℕ → Set Ω := fun n ↦ (⋃ m, B m) \ B n
  have hD : ∀ n, D n ∈ 𝒮 := fun n ↦ h𝒮.sdiff_mem hU (hB n)
  have hanti : Antitone D := fun _ _ hmn ↦ sdiff_subset_sdiff_right (hmono hmn)
  have hInter : (⋂ n, D n) = ∅ := eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hω 0).1
    exact (mem_iInter.mp hω m).2 hm
  have hD_lim : Tendsto (fun n ↦ ν (D n)) atTop (𝓝 0) := by
    have h := habove D hD hanti (hInter ▸ h𝒮.empty_mem)
    rwa [hInter, hν.empty] at h
  have hlower : Tendsto (fun n ↦ ν (⋃ m, B m) - ν (D n)) atTop (𝓝 (ν (⋃ m, B m))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hD_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ hν.mono (hB n) hU (subset_iUnion B n))
  have hU_le : ν (⋃ m, B m) ≤ ν (B n) + ν (D n) := by
    rw [← union_sdiff_cancel (subset_iUnion B n)]
    exact hsub (hB n) (hD n) disjoint_sdiff_self_right
  linarith

/-- On a ring of sets `𝒮`, a monotone subadditive capacity that is continuous from above on `𝒮` is
order-continuous on `𝒮`. -/
theorem IsMonotoneOn.isContinuousOn_of_isSubadditiveOn {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (h𝒮 : IsSetRing 𝒮) (hν : IsMonotoneOn 𝒮 ν) (hsub : IsSubadditiveOn 𝒮 ν)
    (habove : IsContinuousFromAboveOn 𝒮 ν) : IsContinuousOn 𝒮 ν :=
  ⟨hν.isContinuousFromBelowOn_of_isSubadditiveOn h𝒮 hsub habove, habove⟩

/-- For a monotone subadditive capacity on a measurable space, continuity from above implies
continuity from below. -/
theorem IsMonotone.isContinuousFromBelow_of_isSubadditive_of_isContinuousFromAbove
    [MeasurableSpace Ω] {ν : Set Ω → ℝ} (hν : IsMonotone ν) (hsub : IsSubadditive ν)
    (habove : IsContinuousFromAbove ν) : IsContinuousFromBelow ν :=
  IsMonotoneOn.isContinuousFromBelowOn_of_isSubadditiveOn isSetRing_measurableSets hν hsub habove

/-- For a monotone subadditive capacity on a measurable space, continuity from above implies full
order-continuity. -/
theorem IsMonotone.isContinuous_of_isSubadditive_of_isContinuousFromAbove [MeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : IsMonotone ν) (hsub : IsSubadditive ν)
    (habove : IsContinuousFromAbove ν) : IsContinuous ν :=
  ⟨hν.isContinuousFromBelow_of_isSubadditive_of_isContinuousFromAbove hsub habove, habove⟩

end Structural

/-! ### Conjugate Capacity -/

section Conjugate

variable {Ω : Type*}

/-- The *conjugate* (or dual) set function of `ν`, defined by
`conjugate ν A = ν Set.univ - ν Aᶜ`. -/
@[expose] def conjugate (ν : Set Ω → ℝ) (A : Set Ω) : ℝ := ν Set.univ - ν Aᶜ

theorem conjugate_def (ν : Set Ω → ℝ) : conjugate ν = fun A ↦ ν Set.univ - ν Aᶜ := rfl
@[simp, grind =] theorem conjugate_apply (ν : Set Ω → ℝ) (A : Set Ω) :
    conjugate ν A = ν Set.univ - ν Aᶜ := rfl
/-- The conjugate of any set function vanishes on `∅`. -/
theorem conjugate_empty (ν : Set Ω → ℝ) : conjugate ν ∅ = 0 := by simp
/-- Evaluating `conjugate ν` at `Set.univ` when `ν ∅ = 0` recovers `ν Set.univ`. -/
theorem conjugate_univ_of_empty {ν : Set Ω → ℝ} (h0 : ν ∅ = 0) :
    conjugate ν Set.univ = ν Set.univ := by simp [h0]
/-- Pointwise double conjugate formula: `conjugate (conjugate ν) A = ν A - ν ∅`. -/
theorem conjugate_conjugate_apply (ν : Set Ω → ℝ) (A : Set Ω) :
    conjugate (conjugate ν) A = ν A - ν ∅ := by
  simp only [conjugate_apply, compl_univ, compl_compl]; ring
/-- Involution of `conjugate` on set functions vanishing at `∅`. -/
theorem conjugate_conjugate {ν : Set Ω → ℝ} (h0 : ν ∅ = 0) : conjugate (conjugate ν) = ν := by
  ext A; simp [h0]

/-- Involution of `conjugate` for any capacity on `𝒮`. -/
theorem IsCapacityOn.conjugate_conjugate {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (hν : IsCapacityOn 𝒮 ν) : conjugate (conjugate ν) = ν :=
  SetCapacity.conjugate_conjugate hν.empty

/-- Involution of `conjugate` for any capacity on a measurable space. -/
theorem IsCapacity.conjugate_conjugate [MeasurableSpace Ω] {ν : Set Ω → ℝ} (hν : IsCapacity ν) :
    conjugate (conjugate ν) = ν := SetCapacity.conjugate_conjugate hν.empty

/-- On an algebra of sets `𝒮`, the conjugate of a monotone capacity is a monotone capacity on
`𝒮`. -/
theorem IsMonotoneOn.conjugate {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ} (h𝒮 : IsSetAlgebra 𝒮)
    (hν : IsMonotoneOn 𝒮 ν) : IsMonotoneOn 𝒮 (SetCapacity.conjugate ν) :=
  ⟨⟨fun A hA ↦ sub_nonneg.mpr (hν.mono (h𝒮.compl_mem hA) h𝒮.univ_mem (subset_univ Aᶜ)), by simp⟩,
    fun _ _ hA hB hAB ↦
      sub_le_sub_left (hν.mono (h𝒮.compl_mem hB) (h𝒮.compl_mem hA) (compl_subset_compl.mpr hAB)) _⟩
/-- The conjugate of a monotone capacity on a measurable space is a monotone capacity. -/
theorem IsMonotone.conjugate [MeasurableSpace Ω] {ν : Set Ω → ℝ} (hν : IsMonotone ν) :
    IsMonotone (SetCapacity.conjugate ν) :=
  IsMonotoneOn.conjugate isSetAlgebra_measurableSets hν
/-- For `ν ∅ = 0`, monotonicity of `conjugate ν` is equivalent to monotonicity of `ν`. -/
theorem isMonotone_conjugate_iff [MeasurableSpace Ω] {ν : Set Ω → ℝ} (h0 : ν ∅ = 0) :
    IsMonotone (SetCapacity.conjugate ν) ↔ IsMonotone ν :=
  ⟨fun h ↦ SetCapacity.conjugate_conjugate h0 ▸ h.conjugate, fun h ↦ h.conjugate⟩

/-- On a complement-closed family `𝒮`, the conjugate of a submodular set function is supermodular
on `𝒮`. -/
theorem IsSubmodularOn.conjugate {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (hcompl : ∀ ⦃A⦄, A ∈ 𝒮 → Aᶜ ∈ 𝒮) (hsub : IsSubmodularOn 𝒮 ν) :
    IsSupermodularOn 𝒮 (SetCapacity.conjugate ν) := fun A B hA hB ↦ by
  have h := hsub (hcompl hA) (hcompl hB)
  simp only [conjugate_apply, compl_union, compl_inter]; linarith
/-- The conjugate of a submodular set function on a measurable space is supermodular. -/
theorem IsSubmodular.conjugate [MeasurableSpace Ω] {ν : Set Ω → ℝ} (hsub : IsSubmodular ν) :
    IsSupermodular (SetCapacity.conjugate ν) :=
  IsSubmodularOn.conjugate (fun _ hA ↦ hA.compl) hsub

/-- On a complement-closed family `𝒮`, the conjugate of a supermodular set function is submodular
on `𝒮`. -/
theorem IsSupermodularOn.conjugate {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (hcompl : ∀ ⦃A⦄, A ∈ 𝒮 → Aᶜ ∈ 𝒮) (hsup : IsSupermodularOn 𝒮 ν) :
    IsSubmodularOn 𝒮 (SetCapacity.conjugate ν) := fun A B hA hB ↦ by
  have h := hsup (hcompl hA) (hcompl hB)
  simp only [conjugate_apply, compl_union, compl_inter]; linarith
/-- The conjugate of a supermodular set function on a measurable space is submodular. -/
theorem IsSupermodular.conjugate [MeasurableSpace Ω] {ν : Set Ω → ℝ} (hsup : IsSupermodular ν) :
    IsSubmodular (SetCapacity.conjugate ν) :=
  IsSupermodularOn.conjugate (fun _ hA ↦ hA.compl) hsup
/-- Submodularity of `conjugate ν` is equivalent to supermodularity of `ν`. -/
theorem isSubmodular_conjugate_iff [MeasurableSpace Ω] {ν : Set Ω → ℝ} :
    IsSubmodular (SetCapacity.conjugate ν) ↔ IsSupermodular ν :=
  ⟨fun h A B hA hB ↦ by
    have hc := h.conjugate hA hB
    simp only [conjugate_conjugate_apply] at hc
    linarith,
  fun h ↦ h.conjugate⟩
/-- Supermodularity of `conjugate ν` is equivalent to submodularity of `ν`. -/
theorem isSupermodular_conjugate_iff [MeasurableSpace Ω] {ν : Set Ω → ℝ} :
    IsSupermodular (SetCapacity.conjugate ν) ↔ IsSubmodular ν :=
  ⟨fun h A B hA hB ↦ by
    have hc := h.conjugate hA hB
    simp only [conjugate_conjugate_apply] at hc
    linarith,
  fun h ↦ h.conjugate⟩

/-- On a complement-closed family `𝒮`, continuity from above of `ν` transfers to continuity from
below of `conjugate ν`. -/
theorem IsContinuousFromAboveOn.conjugate_below {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (hcompl : ∀ ⦃A⦄, A ∈ 𝒮 → Aᶜ ∈ 𝒮) (habove : IsContinuousFromAboveOn 𝒮 ν) :
    IsContinuousFromBelowOn 𝒮 (SetCapacity.conjugate ν) := fun A hA hmono hU ↦ by
  simpa only [conjugate_apply, compl_iUnion] using tendsto_const_nhds.sub
    (habove (fun n ↦ (A n)ᶜ) (fun n ↦ hcompl (hA n))
      (fun _ _ hmn ↦ compl_subset_compl.mpr (hmono hmn)) (compl_iUnion A ▸ hcompl hU))
/-- Continuity from above of `ν` implies continuity from below of `conjugate ν`. -/
theorem IsContinuousFromAbove.conjugate_below [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (habove : IsContinuousFromAbove ν) : IsContinuousFromBelow (SetCapacity.conjugate ν) :=
  IsContinuousFromAboveOn.conjugate_below (fun _ hA ↦ hA.compl) habove

/-- On a complement-closed family `𝒮`, continuity from below of `ν` transfers to continuity from
above of `conjugate ν`. -/
theorem IsContinuousFromBelowOn.conjugate_above {𝒮 : Set (Set Ω)} {ν : Set Ω → ℝ}
    (hcompl : ∀ ⦃A⦄, A ∈ 𝒮 → Aᶜ ∈ 𝒮) (hbelow : IsContinuousFromBelowOn 𝒮 ν) :
    IsContinuousFromAboveOn 𝒮 (SetCapacity.conjugate ν) := fun A hA hanti hI ↦ by
  simpa only [conjugate_apply, compl_iInter] using tendsto_const_nhds.sub
    (hbelow (fun n ↦ (A n)ᶜ) (fun n ↦ hcompl (hA n))
      (fun _ _ hmn ↦ compl_subset_compl.mpr (hanti hmn)) (compl_iInter A ▸ hcompl hI))
/-- Continuity from below of `ν` implies continuity from above of `conjugate ν`. -/
theorem IsContinuousFromBelow.conjugate_above [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbelow : IsContinuousFromBelow ν) : IsContinuousFromAbove (SetCapacity.conjugate ν) :=
  IsContinuousFromBelowOn.conjugate_above (fun _ hA ↦ hA.compl) hbelow
/-- Full order-continuity on measurable sets is preserved under `conjugate`. -/
theorem IsContinuous.conjugate [MeasurableSpace Ω] {ν : Set Ω → ℝ} (hcont : IsContinuous ν) :
    IsContinuous (SetCapacity.conjugate ν) :=
  ⟨hcont.above.conjugate_below, hcont.below.conjugate_above⟩

end Conjugate

/-! ### Outer Capacity Extension -/

section OuterExtension

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}

/-- Outer capacity extension of `ν` from measurable subsets of `Ω` to arbitrary subsets `S ⊆ Ω`,
defined as the infimum of `ν A` over measurable supersets `A ⊇ S`. -/
@[expose] noncomputable def outerExtension (ν : Set Ω → ℝ) (S : Set Ω) : ℝ :=
  sInf (ν '' {A : Set Ω | MeasurableSet A ∧ S ⊆ A})

theorem outerExtension_def (ν : Set Ω → ℝ) (S : Set Ω) :
    outerExtension ν S = sInf (ν '' {A : Set Ω | MeasurableSet A ∧ S ⊆ A}) := rfl

private lemma nonempty_measurableSuperset_image (ν : Set Ω → ℝ) (S : Set Ω) :
    (ν '' {A : Set Ω | MeasurableSet A ∧ S ⊆ A}).Nonempty :=
  ⟨ν Set.univ, Set.univ, ⟨MeasurableSet.univ, subset_univ S⟩, rfl⟩

private lemma bddBelow_measurableSuperset_image (hν : IsCapacity ν) (S : Set Ω) :
    BddBelow (ν '' {A : Set Ω | MeasurableSet A ∧ S ⊆ A}) :=
  ⟨0, by rintro _ ⟨A, ⟨hA, _⟩, rfl⟩; exact hν.nonneg hA⟩

/-- Every measurable superset `A ⊇ S` bounds `outerExtension ν S` from above when `ν` is a
capacity. -/
theorem outerExtension_le_of_subset (hν : IsCapacity ν) {S A : Set Ω} (hA : MeasurableSet A)
    (hSA : S ⊆ A) : outerExtension ν S ≤ ν A :=
  csInf_le (bddBelow_measurableSuperset_image hν S) ⟨A, ⟨hA, hSA⟩, rfl⟩

/-- On measurable sets, `outerExtension ν` agrees with any monotone capacity `ν`. -/
theorem outerExtension_eq_of_measurableSet (hν : IsMonotone ν) {A : Set Ω} (hA : MeasurableSet A) :
    outerExtension ν A = ν A :=
  le_antisymm (outerExtension_le_of_subset hν.isCapacity hA Subset.rfl)
    (le_csInf (nonempty_measurableSuperset_image ν A) <| by
      rintro _ ⟨B, ⟨hB, hAB⟩, rfl⟩; exact hν.mono hA hB hAB)

/-- Global monotonicity of `outerExtension ν` across all subsets of `Ω` for any capacity `ν`. -/
theorem monotone_outerExtension (hν : IsCapacity ν) : Monotone (outerExtension ν) :=
  fun S T hST ↦ csInf_le_csInf (bddBelow_measurableSuperset_image hν S)
    (nonempty_measurableSuperset_image ν T) (image_mono fun _ ⟨hA, hTA⟩ ↦ ⟨hA, hST.trans hTA⟩)

/-- Nonnegativity of `outerExtension ν` on all subsets of `Ω`. -/
theorem outerExtension_nonneg (hν : IsCapacity ν) (S : Set Ω) : 0 ≤ outerExtension ν S :=
  le_csInf (nonempty_measurableSuperset_image ν S) <| by
    rintro _ ⟨A, ⟨hA, _⟩, rfl⟩; exact hν.nonneg hA
/-- The outer capacity extension of a capacity vanishes on `∅`. -/
theorem outerExtension_empty (hν : IsCapacity ν) : outerExtension ν (∅ : Set Ω) = 0 :=
  le_antisymm
    ((outerExtension_le_of_subset hν MeasurableSet.empty Subset.rfl).trans_eq hν.empty)
    (outerExtension_nonneg hν ∅)
/-- The outer capacity extension of `S` is at most `ν Set.univ`. -/
theorem outerExtension_le_univ (hν : IsCapacity ν) (S : Set Ω) : outerExtension ν S ≤ ν Set.univ :=
  outerExtension_le_of_subset hν MeasurableSet.univ (subset_univ S)
/-- Evaluating `outerExtension ν` at `Set.univ` for a monotone capacity recovers `ν Set.univ`. -/
theorem outerExtension_univ (hν : IsMonotone ν) :
    outerExtension ν (Set.univ : Set Ω) = ν Set.univ :=
  outerExtension_eq_of_measurableSet hν MeasurableSet.univ
/-- `outerExtension ν` is a monotone capacity on the full power set `Set.univ`. -/
theorem isMonotoneOn_univ_outerExtension (hν : IsCapacity ν) :
    IsMonotoneOn Set.univ (outerExtension ν) :=
  ⟨⟨fun S _ ↦ outerExtension_nonneg hν S, outerExtension_empty hν⟩,
    fun _ _ _ _ hST ↦ monotone_outerExtension hν hST⟩

private lemma exists_measurableSet_superset_lt (S : Set Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ A, MeasurableSet A ∧ S ⊆ A ∧ ν A < outerExtension ν S + ε := by
  obtain ⟨y, ⟨A, ⟨hA, hSA⟩, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt (nonempty_measurableSuperset_image ν S)
      (lt_add_of_pos_right (outerExtension ν S) hε)
  exact ⟨A, hA, hSA, hy⟩

/-- Binary union subadditivity of `outerExtension ν` across arbitrary subsets of `Ω`. -/
theorem outerExtension_union_le (hν : IsMonotone ν) (hsub : IsSubadditive ν) (S₁ S₂ : Set Ω) :
    outerExtension ν (S₁ ∪ S₂) ≤ outerExtension ν S₁ + outerExtension ν S₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨A₁, hA₁, hS₁, hlt₁⟩ := exists_measurableSet_superset_lt (ν := ν) S₁ (half_pos hε)
  obtain ⟨A₂, hA₂, hS₂, hlt₂⟩ := exists_measurableSet_superset_lt (ν := ν) S₂ (half_pos hε)
  have hunion : outerExtension ν (S₁ ∪ S₂) ≤ ν A₁ + ν A₂ :=
    (outerExtension_le_of_subset hν.isCapacity (hA₁.union hA₂) (union_subset_union hS₁ hS₂)).trans
      (hν.union_le_of_isSubadditive hsub hA₁ hA₂)
  linarith

/-- If `ν` is monotone and subadditive on measurable sets, then `outerExtension ν` is subadditive
on `Set.univ`. -/
theorem isSubadditiveOn_univ_outerExtension (hν : IsMonotone ν) (hsub : IsSubadditive ν) :
    IsSubadditiveOn Set.univ (outerExtension ν) :=
  fun S₁ S₂ _ _ _ ↦ outerExtension_union_le hν hsub S₁ S₂

/-- If `ν` is monotone and submodular on measurable sets, then `outerExtension ν` is submodular on
`Set.univ`. -/
theorem isSubmodularOn_univ_outerExtension (hν : IsMonotone ν) (hsub : IsSubmodular ν) :
    IsSubmodularOn Set.univ (outerExtension ν) := by
  intro S₁ S₂ _ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨A₁, hA₁, hS₁, hlt₁⟩ := exists_measurableSet_superset_lt (ν := ν) S₁ (half_pos hε)
  obtain ⟨A₂, hA₂, hS₂, hlt₂⟩ := exists_measurableSet_superset_lt (ν := ν) S₂ (half_pos hε)
  have hle : outerExtension ν (S₁ ∪ S₂) + outerExtension ν (S₁ ∩ S₂) ≤ ν A₁ + ν A₂ :=
    (add_le_add
      (outerExtension_le_of_subset hν.isCapacity (hA₁.union hA₂) (union_subset_union hS₁ hS₂))
      (outerExtension_le_of_subset hν.isCapacity (hA₁.inter hA₂)
        (inter_subset_inter hS₁ hS₂))).trans (hsub hA₁ hA₂)
  linarith

/-- If `ν` is monotone and continuous from above on measurable sets and `B : ℕ → Set Ω` is a
decreasing sequence of measurable sets with empty intersection, then `outerExtension ν (S ∩ B n)`
converges to `0` for every subset `S : Set Ω`. -/
theorem tendsto_outerExtension_inter_of_antitone_empty (hν : IsMonotone ν)
    (habove : IsContinuousFromAbove ν) {B : ℕ → Set Ω} (hB : ∀ n, MeasurableSet (B n))
    (hanti : Antitone B) (hempty : (⋂ n, B n) = ∅) (S : Set Ω) :
    Tendsto (fun n ↦ outerExtension ν (S ∩ B n)) atTop (𝓝 0) := by
  have hB_lim : Tendsto (fun n ↦ ν (B n)) atTop (𝓝 0) := by
    have h := habove.tendsto hB hanti; rwa [hempty, hν.empty] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
    (fun n ↦ outerExtension_nonneg hν.isCapacity (S ∩ B n))
    (fun n ↦ outerExtension_le_of_subset hν.isCapacity (hB n) inter_subset_right)

end OuterExtension

/-! ### Finite Measures as Capacities -/

section MeasureReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For any measure `μ`, the real-valued set function `μ.real` is a capacity. -/
theorem isCapacity_measureReal (μ : Measure Ω) : IsCapacity μ.real :=
  ⟨fun _ _ ↦ measureReal_nonneg, measureReal_empty⟩
/-- For any measure `μ`, `μ.real` is subadditive on measurable sets. -/
theorem isSubadditive_measureReal (μ : Measure Ω) : IsSubadditive μ.real :=
  fun A B _ _ _ ↦ measureReal_union_le A B
/-- For a finite measure `μ`, `μ.real` is a monotone capacity. -/
theorem isMonotone_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] : IsMonotone μ.real :=
  ⟨isCapacity_measureReal μ, fun _ _ _ _ hAB ↦ measureReal_mono hAB⟩
/-- For a finite measure `μ`, `μ.real` is submodular on measurable sets. -/
theorem isSubmodular_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] : IsSubmodular μ.real :=
  fun _ _ _ hB ↦ (measureReal_union_add_inter hB).le
/-- For a finite measure `μ`, `μ.real` is supermodular on measurable sets. -/
theorem isSupermodular_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] : IsSupermodular μ.real :=
  fun _ _ _ hB ↦ (measureReal_union_add_inter hB).ge
/-- For a finite measure `μ`, `μ.real` is superadditive on measurable sets. -/
theorem isSuperadditive_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] : IsSuperadditive μ.real :=
  (isSupermodular_measureReal μ).isSuperadditive measureReal_empty
/-- For a finite measure `μ`, `μ.real` is finitely additive on measurable sets. -/
theorem isAdditive_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] : IsAdditive μ.real :=
  fun _ _ _ hB hd ↦ measureReal_union hd hB
/-- For a finite measure `μ`, `μ.real` is continuous from below on measurable sets. -/
theorem isContinuousFromBelow_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsContinuousFromBelow μ.real :=
  isContinuousFromBelow_iff.mpr fun A _ hmono ↦
    (ENNReal.continuousAt_toReal (measure_ne_top μ (⋃ n, A n))).tendsto.comp
      (tendsto_measure_iUnion_atTop hmono)
/-- For a finite measure `μ`, `μ.real` is continuous from above on measurable sets. -/
theorem isContinuousFromAbove_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsContinuousFromAbove μ.real :=
  isContinuousFromAbove_iff.mpr fun A hA hanti ↦
    (ENNReal.continuousAt_toReal (measure_ne_top μ (⋂ n, A n))).tendsto.comp
      (tendsto_measure_iInter_atTop (fun n ↦ (hA n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ (A 0)⟩)
/-- For a finite measure `μ`, `μ.real` is order-continuous on measurable sets. -/
theorem isContinuous_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] : IsContinuous μ.real :=
  ⟨isContinuousFromBelow_measureReal μ, isContinuousFromAbove_measureReal μ⟩
/-- Hereditary nullity for `μ.real` of a finite measure `μ` coincides with measurability and
measure zero. -/
theorem isNull_measureReal_iff (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω} :
    IsNull μ.real E ↔ MeasurableSet E ∧ μ E = 0 := by
  rw [isNull_iff_apply_eq_zero (isMonotone_measureReal μ), measureReal_eq_zero_iff]
/-- For a finite measure `μ`, `μ.real` is null-additive on measurable sets. -/
theorem isNullAdditive_measureReal (μ : Measure Ω) [IsFiniteMeasure μ] : IsNullAdditive μ.real :=
  (isMonotone_measureReal μ).isNullAdditive_of_isSubadditive (isSubadditive_measureReal μ)

end MeasureReal

/-! ### Concrete Non-Additive and Discontinuous Capacity Witnesses -/

section SupWeightCapacity

/-- Supremal weight capacity on `ℕ`: `sSup (w '' A)` on nonempty sets and `0` on `∅`. -/
@[expose] noncomputable def supWeightCapacity (w : ℕ → ℝ) (A : Set ℕ) : ℝ := by
  classical exact if A.Nonempty then sSup (w '' A) else 0

theorem supWeightCapacity_def (w : ℕ → ℝ) (A : Set ℕ) :
    supWeightCapacity w A = @ite ℝ A.Nonempty (Classical.propDecidable _) (sSup (w '' A)) 0 := rfl

@[simp, grind =] theorem supWeightCapacity_empty (w : ℕ → ℝ) : supWeightCapacity w ∅ = 0 := by
  classical simp [supWeightCapacity_def]

/-- Evaluation of `supWeightCapacity` on a nonempty subset of `ℕ`. -/
theorem supWeightCapacity_of_nonempty (w : ℕ → ℝ) {A : Set ℕ} (hA : A.Nonempty) :
    supWeightCapacity w A = sSup (w '' A) := by
  classical dsimp only [supWeightCapacity]; exact ite_eq_left_iff.mpr fun h ↦ absurd hA h

@[simp, grind =] theorem supWeightCapacity_singleton (w : ℕ → ℝ) (n : ℕ) :
    supWeightCapacity w {n} = w n := by
  rw [supWeightCapacity_of_nonempty w (singleton_nonempty n), image_singleton, csSup_singleton]

private lemma bddAbove_weight_image {w : ℕ → ℝ} (hbdd : BddAbove (Set.range w)) (A : Set ℕ) :
    BddAbove (w '' A) := hbdd.mono (image_subset_range w A)

/-- For nonnegative bounded-above weights `w`, `supWeightCapacity w` is a monotone capacity on
`ℕ`. -/
theorem isMonotone_supWeightCapacity {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hbdd : BddAbove (Set.range w)) : IsMonotone (supWeightCapacity w) := by
  refine ⟨⟨fun A _ ↦ ?_, supWeightCapacity_empty w⟩, fun A B _ _ hAB ↦ ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp
    · rw [supWeightCapacity_of_nonempty w ⟨k, hk⟩]
      exact (hw0 k).trans (le_csSup (bddAbove_weight_image hbdd A) ⟨k, hk, rfl⟩)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [supWeightCapacity_empty]
      rcases B.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
      · simp
      · rw [supWeightCapacity_of_nonempty w ⟨k, hk⟩]
        exact (hw0 k).trans (le_csSup (bddAbove_weight_image hbdd B) ⟨k, hk, rfl⟩)
    · rw [supWeightCapacity_of_nonempty w hA, supWeightCapacity_of_nonempty w (hA.mono hAB)]
      exact csSup_le_csSup (bddAbove_weight_image hbdd B) (hA.image w) (image_mono hAB)

/-- Maxitivity of `supWeightCapacity w` for nonnegative bounded-above weights `w`. -/
theorem supWeightCapacity_union {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hbdd : BddAbove (Set.range w)) (A B : Set ℕ) :
    supWeightCapacity w (A ∪ B) = max (supWeightCapacity w A) (supWeightCapacity w B) := by
  have hmono := isMonotone_supWeightCapacity hw0 hbdd
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [max_eq_right (hmono.nonneg trivial)]
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [max_eq_left (hmono.nonneg trivial)]
    · rw [supWeightCapacity_of_nonempty w (hA.mono subset_union_left),
        supWeightCapacity_of_nonempty w hA, supWeightCapacity_of_nonempty w hB, image_union]
      exact csSup_union (bddAbove_weight_image hbdd A) (hA.image w)
        (bddAbove_weight_image hbdd B) (hB.image w)

/-- For nonnegative bounded-above weights `w`, `supWeightCapacity w` is submodular on `ℕ`. -/
theorem isSubmodular_supWeightCapacity {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hbdd : BddAbove (Set.range w)) : IsSubmodular (supWeightCapacity w) := by
  have hmono := isMonotone_supWeightCapacity hw0 hbdd
  intro A B _ _
  rw [supWeightCapacity_union hw0 hbdd A B]
  have hle_min : supWeightCapacity w (A ∩ B) ≤
      min (supWeightCapacity w A) (supWeightCapacity w B) :=
    le_min (hmono.mono trivial trivial inter_subset_left)
      (hmono.mono trivial trivial inter_subset_right)
  linarith [max_add_min (supWeightCapacity w A) (supWeightCapacity w B)]

private lemma bddAbove_range_of_tendsto_zero {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) :
    BddAbove (Set.range w) := hw.bddAbove_range

/-- When `w` is nonnegative and converges to `0` at `atTop`, `supWeightCapacity w` is continuous
from above on `ℕ`. -/
theorem isContinuousFromAbove_supWeightCapacity {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw_lim : Tendsto w atTop (𝓝 0)) : IsContinuousFromAbove (supWeightCapacity w) := by
  have hbdd := bddAbove_range_of_tendsto_zero hw_lim
  have hmono := isMonotone_supWeightCapacity hw0 hbdd
  rw [isContinuousFromAbove_iff]
  intro A _ hanti
  let I : Set ℕ := ⋂ n, A n
  let L : ℝ := supWeightCapacity w I
  have hL_nonneg : 0 ≤ L := hmono.nonneg trivial
  have hL_le : ∀ n, L ≤ supWeightCapacity w (A n) := fun n ↦
    hmono.mono trivial trivial (iInter_subset A n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hw_lim) (ε / 2) (half_pos hε)
  classical
  have hex : ∀ k, k ∉ I → ∃ n, k ∉ A n := fun k hk ↦ by
    simpa only [I, mem_iInter, not_forall] using hk
  let bad : Finset ℕ := (Finset.range K).filter (· ∉ I)
  let stage : ℕ → ℕ := fun k ↦ if hk : k ∉ I then (hex k hk).choose else 0
  refine ⟨bad.sup stage, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_le n))]
  have h_upper : supWeightCapacity w (A n) ≤ L + ε / 2 := by
    rcases (A n).eq_empty_or_nonempty with hAn | hAn
    · rw [hAn, supWeightCapacity_empty]; linarith
    · rw [supWeightCapacity_of_nonempty w hAn]
      refine csSup_le (hAn.image w) ?_
      rintro _ ⟨k, hkAn, rfl⟩
      by_cases hkK : k < K
      · have hkI : k ∈ I := by
          by_contra hk_notI
          have hk_bad : k ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkK, hk_notI⟩
          have hst_le : stage k ≤ n := (Finset.le_sup hk_bad).trans hn
          have hchoose : k ∉ A (stage k) := by
            simp only [stage, hk_notI]
            exact (hex k hk_notI).choose_spec
          exact hchoose (hanti hst_le hkAn)
        have hwk_le_L : w k ≤ L := by
          dsimp only [L]
          rw [supWeightCapacity_of_nonempty w ⟨k, hkI⟩]
          exact le_csSup (bddAbove_weight_image hbdd I) ⟨k, hkI, rfl⟩
        linarith
      · have hwk_lt := hK k (not_lt.mp hkK)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw0 k)] at hwk_lt
        linarith
  linarith

/-- When `w` is nonnegative and converges to `0` at `atTop`, `supWeightCapacity w` is
order-continuous on `ℕ`. -/
theorem isContinuous_supWeightCapacity {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw_lim : Tendsto w atTop (𝓝 0)) : IsContinuous (supWeightCapacity w) := by
  have hbdd := bddAbove_range_of_tendsto_zero hw_lim
  have hmono := isMonotone_supWeightCapacity hw0 hbdd
  exact hmono.isContinuous_of_isSubadditive_of_isContinuousFromAbove
    ((isSubmodular_supWeightCapacity hw0 hbdd).isSubadditive (supWeightCapacity_empty w))
    (isContinuousFromAbove_supWeightCapacity hw0 hw_lim)

private lemma half_pow_nonneg (k : ℕ) : 0 ≤ ((2 : ℝ)⁻¹) ^ k := by positivity

private lemma tendsto_half_pow : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Geometric supremal capacity `supWeightCapacity (fun k ↦ (2 : ℝ)⁻¹ ^ k)` is monotone on `ℕ`. -/
theorem isMonotone_supWeightCapacity_half_pow :
    IsMonotone (supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k)) :=
  isMonotone_supWeightCapacity half_pow_nonneg (bddAbove_range_of_tendsto_zero tendsto_half_pow)

/-- Geometric supremal capacity `supWeightCapacity (fun k ↦ (2 : ℝ)⁻¹ ^ k)` is submodular on
`ℕ`. -/
theorem isSubmodular_supWeightCapacity_half_pow :
    IsSubmodular (supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k)) :=
  isSubmodular_supWeightCapacity half_pow_nonneg (bddAbove_range_of_tendsto_zero tendsto_half_pow)

/-- Geometric supremal capacity `supWeightCapacity (fun k ↦ (2 : ℝ)⁻¹ ^ k)` is order-continuous on
`ℕ`. -/
theorem isContinuous_supWeightCapacity_half_pow :
    IsContinuous (supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k)) :=
  isContinuous_supWeightCapacity half_pow_nonneg tendsto_half_pow

/-- Geometric supremal capacity `supWeightCapacity (fun k ↦ (2 : ℝ)⁻¹ ^ k)` is not superadditive on
`ℕ`. -/
theorem not_isSuperadditive_supWeightCapacity_half_pow :
    ¬ IsSuperadditive (supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k)) := by
  intro hsup
  let w : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹) ^ k
  have hle := hsup (A := {0}) (B := {1}) trivial trivial (by simp)
  rw [supWeightCapacity_union half_pow_nonneg (bddAbove_range_of_tendsto_zero tendsto_half_pow),
    supWeightCapacity_singleton, supWeightCapacity_singleton] at hle
  norm_num [w] at hle

/-- Geometric supremal capacity `supWeightCapacity (fun k ↦ (2 : ℝ)⁻¹ ^ k)` is not additive on
`ℕ`. -/
theorem not_isAdditive_supWeightCapacity_half_pow :
    ¬ IsAdditive (supWeightCapacity (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k)) :=
  fun h ↦ not_isSuperadditive_supWeightCapacity_half_pow h.isSuperadditive

end SupWeightCapacity

section UnanimityBoolCapacity

/-- Unanimity capacity on `Bool`: assigns `1` to `Set.univ` and `0` to every proper subset. -/
@[expose] noncomputable def unanimityBoolCapacity (A : Set Bool) : ℝ := by
  classical exact if A = Set.univ then 1 else 0

theorem unanimityBoolCapacity_def (A : Set Bool) :
    unanimityBoolCapacity A = @ite ℝ (A = Set.univ) (Classical.propDecidable _) 1 0 := rfl
/-- Evaluating `unanimityBoolCapacity` at `Set.univ` yields `1`. -/
theorem unanimityBoolCapacity_univ : unanimityBoolCapacity Set.univ = 1 := by
  classical dsimp only [unanimityBoolCapacity]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
/-- `unanimityBoolCapacity` vanishes on every proper subset of `Bool`. -/
theorem unanimityBoolCapacity_of_ne_univ {A : Set Bool} (hA : A ≠ Set.univ) :
    unanimityBoolCapacity A = 0 := by
  classical dsimp only [unanimityBoolCapacity]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hA
@[simp, grind =] theorem unanimityBoolCapacity_empty : unanimityBoolCapacity ∅ = 0 :=
  unanimityBoolCapacity_of_ne_univ empty_ne_univ

/-- `unanimityBoolCapacity` is a monotone capacity on `Bool`. -/
theorem isMonotone_unanimityBoolCapacity : IsMonotone unanimityBoolCapacity := by
  refine ⟨⟨fun A _ ↦ ?_, unanimityBoolCapacity_empty⟩, fun A B _ _ hAB ↦ ?_⟩
  · by_cases hA : A = Set.univ
    · rw [hA, unanimityBoolCapacity_univ]; norm_num
    · rw [unanimityBoolCapacity_of_ne_univ hA]
  · by_cases hA : A = Set.univ
    · subst hA; rw [univ_subset_iff.mp hAB]
    · rw [unanimityBoolCapacity_of_ne_univ hA]
      by_cases hB : B = Set.univ
      · rw [hB, unanimityBoolCapacity_univ]; norm_num
      · rw [unanimityBoolCapacity_of_ne_univ hB]

/-- `unanimityBoolCapacity` is supermodular on `Bool`. -/
theorem isSupermodular_unanimityBoolCapacity : IsSupermodular unanimityBoolCapacity := by
  intro A B _ _
  have hnonneg : ∀ S : Set Bool, 0 ≤ unanimityBoolCapacity S :=
    fun _ ↦ isMonotone_unanimityBoolCapacity.nonneg trivial
  by_cases hA : A = Set.univ <;> by_cases hB : B = Set.univ
  · rw [hA, hB, union_self, inter_self]
  · rw [hA, unanimityBoolCapacity_univ, unanimityBoolCapacity_of_ne_univ hB, univ_union,
      univ_inter, unanimityBoolCapacity_univ, unanimityBoolCapacity_of_ne_univ hB]
  · rw [unanimityBoolCapacity_of_ne_univ hA, hB, unanimityBoolCapacity_univ, union_univ,
      inter_univ, unanimityBoolCapacity_univ, unanimityBoolCapacity_of_ne_univ hA]; linarith
  · rw [unanimityBoolCapacity_of_ne_univ hA, unanimityBoolCapacity_of_ne_univ hB, add_zero]
    exact add_nonneg (hnonneg (A ∪ B)) (hnonneg (A ∩ B))

/-- `unanimityBoolCapacity` is continuous from below on `Bool`. -/
theorem isContinuousFromBelow_unanimityBoolCapacity :
    IsContinuousFromBelow unanimityBoolCapacity := by
  rw [isContinuousFromBelow_iff]
  intro A _ hmono
  by_cases hU : (⋃ n, A n) = Set.univ
  · rw [hU, unanimityBoolCapacity_univ]
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp (hU ▸ mem_univ true)
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp (hU ▸ mem_univ false)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max n₁ n₂, fun n hn ↦ ?_⟩)
    dsimp only
    have hAn : A n = Set.univ := by
      ext b; cases b
      · simp [hmono ((le_max_right n₁ n₂).trans hn) hn₂]
      · simp [hmono ((le_max_left n₁ n₂).trans hn) hn₁]
    rw [hAn, unanimityBoolCapacity_univ]
  · rw [unanimityBoolCapacity_of_ne_univ hU]
    exact tendsto_const_nhds.congr fun n ↦ (unanimityBoolCapacity_of_ne_univ fun hAn ↦
      hU (univ_subset_iff.mp (hAn ▸ subset_iUnion A n))).symm

/-- `unanimityBoolCapacity` is continuous from above on `Bool`. -/
theorem isContinuousFromAbove_unanimityBoolCapacity :
    IsContinuousFromAbove unanimityBoolCapacity := by
  rw [isContinuousFromAbove_iff]
  intro A _ hanti
  by_cases hI : (⋂ n, A n) = Set.univ
  · rw [hI, unanimityBoolCapacity_univ]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hAn : A n = Set.univ := univ_subset_iff.mp (hI ▸ iInter_subset A n)
    rw [hAn, unanimityBoolCapacity_univ]
  · rw [unanimityBoolCapacity_of_ne_univ hI]
    have hex : ∃ b : Bool, b ∉ ⋂ n, A n := by by_contra! hall; exact hI (eq_univ_of_forall hall)
    obtain ⟨b, hb⟩ := hex
    obtain ⟨N, hN⟩ := by simpa only [mem_iInter, not_forall] using hb
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    dsimp only
    exact (unanimityBoolCapacity_of_ne_univ fun hAn ↦ hN (hanti hn (by rw [hAn]; trivial))).symm

/-- `unanimityBoolCapacity` is order-continuous on `Bool`. -/
theorem isContinuous_unanimityBoolCapacity : IsContinuous unanimityBoolCapacity :=
  ⟨isContinuousFromBelow_unanimityBoolCapacity, isContinuousFromAbove_unanimityBoolCapacity⟩

/-- `unanimityBoolCapacity` is not subadditive on `Bool`. -/
theorem not_isSubadditive_unanimityBoolCapacity : ¬ IsSubadditive unanimityBoolCapacity := by
  intro hsub
  have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
  have ht_ne : ({true} : Set Bool) ≠ Set.univ := fun h ↦ by
    have hf : false ∈ ({true} : Set Bool) := h ▸ mem_univ false; simp at hf
  have hf_ne : ({false} : Set Bool) ≠ Set.univ := fun h ↦ by
    have ht : true ∈ ({false} : Set Bool) := h ▸ mem_univ true; simp at ht
  have hle := hsub (A := {true}) (B := {false}) trivial trivial (by simp)
  rw [hunion, unanimityBoolCapacity_univ, unanimityBoolCapacity_of_ne_univ ht_ne,
    unanimityBoolCapacity_of_ne_univ hf_ne] at hle
  norm_num at hle

/-- `unanimityBoolCapacity` is not null-additive on `Bool`. -/
theorem not_isNullAdditive_unanimityBoolCapacity : ¬ IsNullAdditive unanimityBoolCapacity := by
  intro hna
  have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
  have ht_ne : ({true} : Set Bool) ≠ Set.univ := fun h ↦ by
    have hf : false ∈ ({true} : Set Bool) := h ▸ mem_univ false; simp at hf
  have hnull_false : IsNull unanimityBoolCapacity {false} :=
    ⟨trivial, fun Z _ ↦ unanimityBoolCapacity_of_ne_univ fun h ↦ by
      have ht : true ∈ Z ∩ ({false} : Set Bool) := h ▸ mem_univ true; simp at ht⟩
  have heq := hna (E := {true}) (Z := {false}) trivial hnull_false
  rw [hunion, unanimityBoolCapacity_univ, unanimityBoolCapacity_of_ne_univ ht_ne] at heq
  norm_num at heq

end UnanimityBoolCapacity

section CofiniteIndicatorCapacity

/-- Three-valued capacity on `ℕ`: `0` if `A.Finite`, `1` if `A.Infinite ∧ Aᶜ.Infinite`, and `2` if
`Aᶜ.Finite`. -/
@[expose] noncomputable def cofiniteIndicatorCapacity (A : Set ℕ) : ℝ := by
  classical exact if A.Finite then 0 else if Aᶜ.Finite then 2 else 1

theorem cofiniteIndicatorCapacity_def (A : Set ℕ) :
    cofiniteIndicatorCapacity A =
      @ite ℝ A.Finite (Classical.propDecidable _) 0
        (@ite ℝ Aᶜ.Finite (Classical.propDecidable _) 2 1) := rfl

/-- `cofiniteIndicatorCapacity` vanishes on finite subsets of `ℕ`. -/
theorem cofiniteIndicatorCapacity_of_finite {A : Set ℕ} (hA : A.Finite) :
    cofiniteIndicatorCapacity A = 0 := by
  classical dsimp only [cofiniteIndicatorCapacity]; exact ite_eq_left_iff.mpr fun h ↦ absurd hA h

/-- `cofiniteIndicatorCapacity` equals `1` on infinite coinfinite subsets of `ℕ`. -/
theorem cofiniteIndicatorCapacity_of_infinite_of_compl_infinite {A : Set ℕ} (hA : A.Infinite)
    (hAc : Aᶜ.Infinite) : cofiniteIndicatorCapacity A = 1 := by
  classical
  dsimp only [cofiniteIndicatorCapacity]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA, ite_eq_right_iff.mpr fun h ↦ absurd h hAc]

/-- `cofiniteIndicatorCapacity` equals `2` on cofinite subsets of `ℕ`. -/
theorem cofiniteIndicatorCapacity_of_compl_finite {A : Set ℕ} (hAc : Aᶜ.Finite) :
    cofiniteIndicatorCapacity A = 2 := by
  classical
  have hA_inf : ¬ A.Finite := fun hA ↦
    Set.infinite_univ (by simpa only [union_compl_self] using hA.union hAc)
  dsimp only [cofiniteIndicatorCapacity]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA_inf, ite_eq_left_iff.mpr fun h ↦ absurd hAc h]

@[simp, grind =] theorem cofiniteIndicatorCapacity_empty : cofiniteIndicatorCapacity ∅ = 0 :=
  cofiniteIndicatorCapacity_of_finite finite_empty

@[simp, grind =] theorem cofiniteIndicatorCapacity_univ : cofiniteIndicatorCapacity Set.univ = 2 :=
  cofiniteIndicatorCapacity_of_compl_finite (by simp)

/-- `cofiniteIndicatorCapacity` is a monotone capacity on `ℕ`. -/
theorem isMonotone_cofiniteIndicatorCapacity : IsMonotone cofiniteIndicatorCapacity := by
  refine ⟨⟨fun A _ ↦ ?_, cofiniteIndicatorCapacity_empty⟩, fun A B _ _ hAB ↦ ?_⟩
  · by_cases hA : A.Finite
    · simp [cofiniteIndicatorCapacity_of_finite hA]
    · by_cases hAc : Aᶜ.Finite
      · simp [cofiniteIndicatorCapacity_of_compl_finite hAc]
      · simp [cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hA hAc]
  · by_cases hA : A.Finite
    · rw [cofiniteIndicatorCapacity_of_finite hA]
      by_cases hB : B.Finite
      · simp [cofiniteIndicatorCapacity_of_finite hB]
      · by_cases hBc : Bᶜ.Finite
        · simp [cofiniteIndicatorCapacity_of_compl_finite hBc]
        · simp [cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hB hBc]
    · have hB : ¬ B.Finite := fun hBf ↦ hA (hBf.subset hAB)
      by_cases hBc : Bᶜ.Finite
      · rw [cofiniteIndicatorCapacity_of_compl_finite hBc]
        by_cases hAc : Aᶜ.Finite
        · simp [cofiniteIndicatorCapacity_of_compl_finite hAc]
        · norm_num [cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hA hAc]
      · have hAc : ¬ Aᶜ.Finite := fun hAcf ↦ hBc (hAcf.subset (compl_subset_compl.mpr hAB))
        rw [cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hA hAc,
          cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hB hBc]

/-- Hereditary nullity for `cofiniteIndicatorCapacity` coincides with finiteness. -/
theorem isNull_cofiniteIndicatorCapacity_iff {Z : Set ℕ} :
    IsNull cofiniteIndicatorCapacity Z ↔ Z.Finite := by
  rw [isNull_iff_apply_eq_zero isMonotone_cofiniteIndicatorCapacity]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun hZ ↦ ⟨trivial, cofiniteIndicatorCapacity_of_finite hZ⟩⟩
  by_contra hZ
  by_cases hZc : Zᶜ.Finite
  · rw [cofiniteIndicatorCapacity_of_compl_finite hZc] at h0; norm_num at h0
  · rw [cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hZ hZc] at h0; norm_num at h0

/-- `cofiniteIndicatorCapacity` is null-additive on `ℕ`. -/
theorem isNullAdditive_cofiniteIndicatorCapacity : IsNullAdditive cofiniteIndicatorCapacity := by
  intro E Z _ hZ
  have hZf : Z.Finite := isNull_cofiniteIndicatorCapacity_iff.mp hZ
  have hfin_iff : (E ∪ Z).Finite ↔ E.Finite :=
    ⟨fun h ↦ h.subset subset_union_left, fun h ↦ h.union hZf⟩
  have hcompl_fin_iff : (E ∪ Z)ᶜ.Finite ↔ Eᶜ.Finite := by
    rw [compl_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.subset inter_subset_left⟩
    classical
    exact (h.union hZf).subset fun x hx ↦ if hxZ : x ∈ Z then Or.inr hxZ else Or.inl ⟨hx, hxZ⟩
  by_cases hE : E.Finite
  · rw [cofiniteIndicatorCapacity_of_finite (hfin_iff.mpr hE),
      cofiniteIndicatorCapacity_of_finite hE]
  · by_cases hEc : Eᶜ.Finite
    · rw [cofiniteIndicatorCapacity_of_compl_finite (hcompl_fin_iff.mpr hEc),
        cofiniteIndicatorCapacity_of_compl_finite hEc]
    · rw [cofiniteIndicatorCapacity_of_infinite_of_compl_infinite (mt hfin_iff.mp hE)
          (mt hcompl_fin_iff.mp hEc),
        cofiniteIndicatorCapacity_of_infinite_of_compl_infinite hE hEc]

/-- `cofiniteIndicatorCapacity` fails continuity from below along `n ↦ Set.Iio n`. -/
theorem not_isContinuousFromBelow_cofiniteIndicatorCapacity :
    ¬ IsContinuousFromBelow cofiniteIndicatorCapacity := by
  intro hbelow
  let A : ℕ → Set ℕ := Set.Iio
  have hU : (⋃ n, A n) = Set.univ := by
    ext k; simp only [A, mem_iUnion, mem_Iio, mem_univ, iff_true]; exact ⟨k + 1, Nat.lt_succ_self k⟩
  have hlim := hbelow.tendsto (fun _ ↦ trivial) (fun _ _ hmn ↦ Iio_subset_Iio hmn)
  have hzero : (fun n ↦ cofiniteIndicatorCapacity (A n)) = fun _ ↦ 0 :=
    funext fun n ↦ cofiniteIndicatorCapacity_of_finite (finite_Iio n)
  rw [hzero, hU, cofiniteIndicatorCapacity_univ] at hlim
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim]

/-- `cofiniteIndicatorCapacity` fails continuity from above along `n ↦ Set.Ici n`. -/
theorem not_isContinuousFromAbove_cofiniteIndicatorCapacity :
    ¬ IsContinuousFromAbove cofiniteIndicatorCapacity := by
  intro habove
  let A : ℕ → Set ℕ := Set.Ici
  have hI : (⋂ n, A n) = ∅ := by
    ext k; simp only [A, mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨k + 1, Nat.lt_succ_self k⟩
  have hlim := habove.tendsto (fun _ ↦ trivial) (fun _ _ hmn ↦ Ici_subset_Ici.mpr hmn)
  have htwo : (fun n ↦ cofiniteIndicatorCapacity (A n)) = fun _ ↦ 2 :=
    funext fun _ ↦ cofiniteIndicatorCapacity_of_compl_finite (by simp [A, compl_Ici, finite_Iio])
  rw [htwo, hI, cofiniteIndicatorCapacity_empty] at hlim
  linarith [tendsto_nhds_unique tendsto_const_nhds hlim]

end CofiniteIndicatorCapacity

end MeasureTheory.SetCapacity
