module

public import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountable
public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

import PaperLib.SetTheory.Ordinal.CocountableMeasure
import Mathlib.Analysis.Real.Cardinality

/-!
# Set-Family Ultrafilters, $\{0, 1\}$-Valued Measures, and Measurable Cardinals

This module develops filter-bases, filters, and ultrafilters inside an arbitrary family of subsets
$\mathcal{S} \subseteq \mathcal{P}(X)$, their specialization to measurable spaces
$(X, \mathscr{B})$, their canonical bijection with $\{0, 1\}$-valued probability measures on
$(X, \mathscr{B})$, and Ulam's equivalence between two-valued measurable cardinals and
$\kappa$-complete measurable cardinals (`Cardinal.IsMeasurable`).

## Main declarations

- **Set-family filters and ultrafilters** (`Set`):
  `Set.IsSetFilterBase`, `Set.IsSetFilter`, `Set.IsSetUltrafilter`, `Set.IsFreeSetFilter`,
  `Set.IsFixedSetFilter`, `Set.HasCountableIntersectionProperty`, `Set.IsSigmaCompleteSetFilter`,
  `Set.HasNoFreeCIPSetUltrafilter`, `Set.principalSetUltrafilter`,
  `Set.IsSetFilterBase.exists_isSetUltrafilter_superset`,
  `Set.isSetUltrafilter_iff_forall_inter_nonempty`,
  `Set.isSetUltrafilter_principalSetUltrafilter`, and
  `Set.IsSetUltrafilter.hasCountableIntersectionProperty_iff_isSigmaCompleteSetFilter`.
- **Measurable ultrafilters and $\{0, 1\}$-valued probability measures** (`MeasureTheory`):
  `MeasureTheory.measurableSetFamily`, `MeasureTheory.IsSetUltrafilter.mem_or_compl_mem`,
  `MeasureTheory.IsSetUltrafilter.compl_mem_iff_notMem`,
  `MeasureTheory.IsSetUltrafilter.iUnion_mem_iff_exists_mem`,
  `MeasureTheory.measureOfUltrafilter`, `MeasureTheory.ultrafilterOfMeasure`,
  `MeasureTheory.measurableCIPUltrafilterEquivZeroOneProb`, `MeasureTheory.NullSetsCover`,
  `MeasureTheory.isFreeSetFilter_ultrafilterOfMeasure_iff_nullSetsCover`,
  `MeasureTheory.nullSetsCover_measureOfUltrafilter_iff_isFreeSetFilter`, and
  `MeasureTheory.hasNoFreeCIPSetUltrafilter_measurableSetFamily_tfae`.
- **Ulam's measurable cardinal equivalence and witnesses** (`Cardinal`, `MeasureTheory`):
  `Cardinal.IsTwoValuedMeasurable`,
  `Cardinal.isTwoValuedMeasurable_iff_exists_le_isMeasurable`,
  `MeasureTheory.hasNoFreeCIPSetUltrafilter_top_iff_not_isTwoValuedMeasurable`,
  `MeasureTheory.hasNoFreeCIPSetUltrafilter_top_iff_forall_le_not_isMeasurable`,
  `MeasureTheory.hasNoFreeCIPSetUltrafilter_of_countable`,
  `MeasureTheory.hasNoFreeCIPSetUltrafilter_nat`, and
  `MeasureTheory.not_hasNoFreeCIPSetUltrafilter_countableCocountable_real`.
-/

@[expose] public section

open scoped Cardinal ENNReal Ordinal

/-! ### 1. Filter-bases, filters, and ultrafilters inside a set family -/

namespace Set

section SetFamilyDefs

variable {X : Type*}

/-- A nonempty subfamily $\mathcal{A} \subseteq \mathcal{S}$ of subsets of $X$ is a *filter-base
in $\mathcal{S}$* if for all $A, B \in \mathcal{A}$ there exists a nonempty $C \in \mathcal{A}$
with $C \subseteq A \cap B$. -/
def IsSetFilterBase (𝒮 𝒜 : Set (Set X)) : Prop :=
  𝒜.Nonempty ∧ 𝒜 ⊆ 𝒮 ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∃ C ∈ 𝒜, C.Nonempty ∧ C ⊆ A ∩ B

theorem isSetFilterBase_def (𝒮 𝒜 : Set (Set X)) :
    IsSetFilterBase 𝒮 𝒜 =
      (𝒜.Nonempty ∧ 𝒜 ⊆ 𝒮 ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∃ C ∈ 𝒜, C.Nonempty ∧ C ⊆ A ∩ B) := rfl

@[simp, grind =]
theorem isSetFilterBase_iff {𝒮 𝒜 : Set (Set X)} :
    IsSetFilterBase 𝒮 𝒜 ↔
      𝒜.Nonempty ∧ 𝒜 ⊆ 𝒮 ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∃ C ∈ 𝒜, C.Nonempty ∧ C ⊆ A ∩ B := Iff.rfl

/-- A subfamily $\mathcal{F} \subseteq \mathcal{S}$ is a *filter in $\mathcal{S}$* if it is a
filter-base in $\mathcal{S}$ that is upward closed inside $\mathcal{S}$. -/
def IsSetFilter (𝒮 ℱ : Set (Set X)) : Prop :=
  IsSetFilterBase 𝒮 ℱ ∧ ∀ F ∈ ℱ, ∀ B ∈ 𝒮, F ⊆ B → B ∈ ℱ

theorem isSetFilter_def (𝒮 ℱ : Set (Set X)) :
    IsSetFilter 𝒮 ℱ = (IsSetFilterBase 𝒮 ℱ ∧ ∀ F ∈ ℱ, ∀ B ∈ 𝒮, F ⊆ B → B ∈ ℱ) := rfl

@[simp, grind =]
theorem isSetFilter_iff {𝒮 ℱ : Set (Set X)} :
    IsSetFilter 𝒮 ℱ ↔ IsSetFilterBase 𝒮 ℱ ∧ ∀ F ∈ ℱ, ∀ B ∈ 𝒮, F ⊆ B → B ∈ ℱ := Iff.rfl

/-- A subfamily $\mathcal{U} \subseteq \mathcal{S}$ is an *ultrafilter in $\mathcal{S}$* if it is
a maximal filter in $\mathcal{S}$ under inclusion. -/
def IsSetUltrafilter (𝒮 𝒰 : Set (Set X)) : Prop :=
  IsSetFilter 𝒮 𝒰 ∧ ∀ ℱ, IsSetFilter 𝒮 ℱ → 𝒰 ⊆ ℱ → ℱ = 𝒰

theorem isSetUltrafilter_def (𝒮 𝒰 : Set (Set X)) :
    IsSetUltrafilter 𝒮 𝒰 = (IsSetFilter 𝒮 𝒰 ∧ ∀ ℱ, IsSetFilter 𝒮 ℱ → 𝒰 ⊆ ℱ → ℱ = 𝒰) := rfl

@[simp, grind =]
theorem isSetUltrafilter_iff {𝒮 𝒰 : Set (Set X)} :
    IsSetUltrafilter 𝒮 𝒰 ↔ IsSetFilter 𝒮 𝒰 ∧ ∀ ℱ, IsSetFilter 𝒮 ℱ → 𝒰 ⊆ ℱ → ℱ = 𝒰 := Iff.rfl

/-- A family $\mathcal{F}$ of subsets of $X$ is *free* if $\bigcap \mathcal{F} = \emptyset$. -/
def IsFreeSetFilter (ℱ : Set (Set X)) : Prop := ⋂₀ ℱ = ∅

theorem isFreeSetFilter_def (ℱ : Set (Set X)) : IsFreeSetFilter ℱ = (⋂₀ ℱ = ∅) := rfl

@[simp, grind =]
theorem isFreeSetFilter_iff {ℱ : Set (Set X)} : IsFreeSetFilter ℱ ↔ ⋂₀ ℱ = ∅ := Iff.rfl

/-- A family $\mathcal{F}$ of subsets of $X$ is *fixed* if $\bigcap \mathcal{F}$ is nonempty. -/
def IsFixedSetFilter (ℱ : Set (Set X)) : Prop := (⋂₀ ℱ).Nonempty

theorem isFixedSetFilter_def (ℱ : Set (Set X)) : IsFixedSetFilter ℱ = (⋂₀ ℱ).Nonempty := rfl

@[simp, grind =]
theorem isFixedSetFilter_iff {ℱ : Set (Set X)} : IsFixedSetFilter ℱ ↔ (⋂₀ ℱ).Nonempty := Iff.rfl

theorem not_isFreeSetFilter_iff_isFixedSetFilter {ℱ : Set (Set X)} :
    ¬ IsFreeSetFilter ℱ ↔ IsFixedSetFilter ℱ := Set.ne_empty_iff_nonempty

theorem not_isFixedSetFilter_iff_isFreeSetFilter {ℱ : Set (Set X)} :
    ¬ IsFixedSetFilter ℱ ↔ IsFreeSetFilter ℱ := Set.not_nonempty_iff_eq_empty

/-- A family $\mathcal{F}$ of subsets of $X$ has the *countable intersection property* (c.i.p.) if
every countable sequence of elements of $\mathcal{F}$ has nonempty intersection. -/
def HasCountableIntersectionProperty (ℱ : Set (Set X)) : Prop :=
  ∀ F : ℕ → Set X, (∀ n, F n ∈ ℱ) → (⋂ n, F n).Nonempty

theorem hasCountableIntersectionProperty_def (ℱ : Set (Set X)) :
    HasCountableIntersectionProperty ℱ =
      (∀ F : ℕ → Set X, (∀ n, F n ∈ ℱ) → (⋂ n, F n).Nonempty) := rfl

@[simp, grind =]
theorem hasCountableIntersectionProperty_iff {ℱ : Set (Set X)} :
    HasCountableIntersectionProperty ℱ ↔
      ∀ F : ℕ → Set X, (∀ n, F n ∈ ℱ) → (⋂ n, F n).Nonempty := Iff.rfl

/-- A family $\mathcal{F}$ of subsets of $X$ is *$\sigma$-complete* if it is closed under countable
intersections. -/
def IsSigmaCompleteSetFilter (ℱ : Set (Set X)) : Prop :=
  ∀ F : ℕ → Set X, (∀ n, F n ∈ ℱ) → (⋂ n, F n) ∈ ℱ

theorem isSigmaCompleteSetFilter_def (ℱ : Set (Set X)) :
    IsSigmaCompleteSetFilter ℱ = (∀ F : ℕ → Set X, (∀ n, F n ∈ ℱ) → (⋂ n, F n) ∈ ℱ) := rfl

@[simp, grind =]
theorem isSigmaCompleteSetFilter_iff {ℱ : Set (Set X)} :
    IsSigmaCompleteSetFilter ℱ ↔ ∀ F : ℕ → Set X, (∀ n, F n ∈ ℱ) → (⋂ n, F n) ∈ ℱ := Iff.rfl

/-- A family $\mathcal{S} \subseteq \mathcal{P}(X)$ has *no free ultrafilter with c.i.p.* if every
ultrafilter in $\mathcal{S}$ with the countable intersection property is fixed. -/
def HasNoFreeCIPSetUltrafilter (𝒮 : Set (Set X)) : Prop :=
  ∀ 𝒰, IsSetUltrafilter 𝒮 𝒰 → HasCountableIntersectionProperty 𝒰 → ¬ IsFreeSetFilter 𝒰

theorem hasNoFreeCIPSetUltrafilter_def (𝒮 : Set (Set X)) :
    HasNoFreeCIPSetUltrafilter 𝒮 =
      (∀ 𝒰, IsSetUltrafilter 𝒮 𝒰 → HasCountableIntersectionProperty 𝒰 → ¬ IsFreeSetFilter 𝒰) := rfl

@[simp, grind =]
theorem hasNoFreeCIPSetUltrafilter_iff {𝒮 : Set (Set X)} :
    HasNoFreeCIPSetUltrafilter 𝒮 ↔
      ∀ 𝒰, IsSetUltrafilter 𝒮 𝒰 → HasCountableIntersectionProperty 𝒰 → ¬ IsFreeSetFilter 𝒰 :=
  Iff.rfl

/-- The principal family $\{B \in \mathcal{S} \mid x \in B\}$ in a set family $\mathcal{S}$
generated by a point $x \in X$. -/
def principalSetUltrafilter (𝒮 : Set (Set X)) (x : X) : Set (Set X) := {B ∈ 𝒮 | x ∈ B}

theorem principalSetUltrafilter_def (𝒮 : Set (Set X)) (x : X) :
    principalSetUltrafilter 𝒮 x = {B ∈ 𝒮 | x ∈ B} := rfl

@[simp, grind =]
theorem mem_principalSetUltrafilter_iff {𝒮 : Set (Set X)} {x : X} {B : Set X} :
    B ∈ principalSetUltrafilter 𝒮 x ↔ B ∈ 𝒮 ∧ x ∈ B := Iff.rfl

end SetFamilyDefs

section SetFamilyTheory

variable {X : Type*} {𝒮 𝒜 ℱ 𝒰 : Set (Set X)}

/-- Every element of a set filter-base is nonempty. -/
theorem IsSetFilterBase.nonempty_of_mem (h𝒜 : IsSetFilterBase 𝒮 𝒜) {A : Set X} (hA : A ∈ 𝒜) :
    A.Nonempty := by
  obtain ⟨_, _, hCne, hCA⟩ := h𝒜.2.2 A hA A hA; exact hCne.mono (hCA.trans inter_subset_left)

/-- The empty set never belongs to a set filter-base. -/
theorem IsSetFilterBase.not_empty_mem (h𝒜 : IsSetFilterBase 𝒮 𝒜) : ∅ ∉ 𝒜 :=
  fun h ↦ (h𝒜.nonempty_of_mem h).ne_empty rfl

/-- Any two elements of a set filter-base have nonempty intersection. -/
theorem IsSetFilterBase.inter_nonempty (h𝒜 : IsSetFilterBase 𝒮 𝒜) {A B : Set X}
    (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) : (A ∩ B).Nonempty := by
  obtain ⟨_, _, hCne, hCAB⟩ := h𝒜.2.2 A hA B hB; exact hCne.mono hCAB

/-- `Set.univ` belongs to every filter in $\mathcal{S}$ whenever `Set.univ ∈ 𝒮`. -/
theorem IsSetFilter.univ_mem (hℱ : IsSetFilter 𝒮 ℱ) (huniv : Set.univ ∈ 𝒮) : Set.univ ∈ ℱ := by
  obtain ⟨F, hF⟩ := hℱ.1.1; exact hℱ.2 F hF Set.univ huniv (subset_univ F)

/-- A filter in a binary-intersection-closed family $\mathcal{S}$ is closed under binary
intersections. -/
theorem IsSetFilter.inter_mem (hℱ : IsSetFilter 𝒮 ℱ) (h𝒮 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ∩ B ∈ 𝒮)
    {A B : Set X} (hA : A ∈ ℱ) (hB : B ∈ ℱ) : A ∩ B ∈ ℱ := by
  obtain ⟨C, hC, _, hCAB⟩ := hℱ.1.2.2 A hA B hB
  exact hℱ.2 C hC (A ∩ B) (h𝒮 A (hℱ.1.2.1 hA) B (hℱ.1.2.1 hB)) hCAB

/-- A filter in a binary-intersection-closed family $\mathcal{S}$ with `Set.univ ∈ 𝒮` is closed
under finite `Finset` intersections. -/
theorem IsSetFilter.biInter_mem (hℱ : IsSetFilter 𝒮 ℱ)
    (h𝒮 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ∩ B ∈ 𝒮) (huniv : Set.univ ∈ 𝒮)
    {ι : Type*} {s : Finset ι} {f : ι → Set X} (hf : ∀ i ∈ s, f i ∈ ℱ) :
    (⋂ i ∈ s, f i) ∈ ℱ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hℱ.univ_mem huniv
  | insert a t _ ih =>
    rw [show (⋂ i ∈ insert a t, f i) = f a ∩ ⋂ i ∈ t, f i by ext x; simp]
    exact hℱ.inter_mem h𝒮 (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isSetFilter_upwardClosure (h𝒜 : IsSetFilterBase 𝒮 𝒜) :
    IsSetFilter 𝒮 {B ∈ 𝒮 | ∃ A ∈ 𝒜, A ⊆ B} := by
  refine ⟨⟨?_, fun _ h ↦ h.1, ?_⟩, fun _ ⟨_, A, hA, hAF⟩ B hB hFB ↦ ⟨hB, A, hA, hAF.trans hFB⟩⟩
  · obtain ⟨A, hA⟩ := h𝒜.1; exact ⟨A, h𝒜.2.1 hA, A, hA, Subset.rfl⟩
  · rintro _ ⟨_, A₁, hA₁, h₁⟩ _ ⟨_, A₂, hA₂, h₂⟩
    obtain ⟨C, hC, hCne, hCsub⟩ := h𝒜.2.2 A₁ hA₁ A₂ hA₂
    exact ⟨C, ⟨h𝒜.2.1 hC, C, hC, Subset.rfl⟩, hCne, hCsub.trans (inter_subset_inter h₁ h₂)⟩

/-- **Zorn extension theorem**: every filter-base in a set family $\mathcal{S}$ is contained in an
ultrafilter in $\mathcal{S}$. -/
theorem IsSetFilterBase.exists_isSetUltrafilter_superset (h𝒜 : IsSetFilterBase 𝒮 𝒜) :
    ∃ 𝒰, IsSetUltrafilter 𝒮 𝒰 ∧ 𝒜 ⊆ 𝒰 := by
  let ℱ₀ : Set (Set X) := {B ∈ 𝒮 | ∃ A ∈ 𝒜, A ⊆ B}
  have hℱ₀ : IsSetFilter 𝒮 ℱ₀ := isSetFilter_upwardClosure h𝒜
  have h𝒜ℱ₀ : 𝒜 ⊆ ℱ₀ := fun A hA ↦ ⟨h𝒜.2.1 hA, A, hA, Subset.rfl⟩
  let P : Set (Set (Set X)) := {ℱ | IsSetFilter 𝒮 ℱ ∧ ℱ₀ ⊆ ℱ}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ ℱ ∈ c, ℱ ⊆ ub := by
    intro c hc hch hce
    refine ⟨⋃₀ c, ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, fun ℱ hℱ ↦ subset_sUnion_of_mem hℱ⟩
    · obtain ⟨ℱ, hℱc⟩ := hce; obtain ⟨A, hA⟩ := (hc hℱc).1.1.1
      exact ⟨A, mem_sUnion_of_mem hA hℱc⟩
    · rintro A ⟨ℱ, hℱc, hA⟩; exact (hc hℱc).1.1.2.1 hA
    · rintro A ⟨ℱ₁, hℱ₁, hA⟩ B ⟨ℱ₂, hℱ₂, hB⟩
      rcases hch.total hℱ₁ hℱ₂ with h12 | h21
      · obtain ⟨C, hC, hCne, hCAB⟩ := (hc hℱ₂).1.1.2.2 A (h12 hA) B hB
        exact ⟨C, mem_sUnion_of_mem hC hℱ₂, hCne, hCAB⟩
      · obtain ⟨C, hC, hCne, hCAB⟩ := (hc hℱ₁).1.1.2.2 A hA B (h21 hB)
        exact ⟨C, mem_sUnion_of_mem hC hℱ₁, hCne, hCAB⟩
    · rintro F ⟨ℱ, hℱc, hF⟩ B hB hFB
      exact mem_sUnion_of_mem ((hc hℱc).1.2 F hF B hB hFB) hℱc
    · obtain ⟨ℱ, hℱc⟩ := hce; exact (hc hℱc).2.trans (subset_sUnion_of_mem hℱc)
  obtain ⟨𝒰, hℱ₀𝒰, hmax⟩ := zorn_subset_nonempty P hchain ℱ₀ ⟨hℱ₀, Subset.rfl⟩
  exact ⟨𝒰, ⟨hmax.prop.1, fun ℱ hℱ h𝒰ℱ ↦
    (hmax.eq_of_subset ⟨hℱ, hℱ₀𝒰.trans h𝒰ℱ⟩ h𝒰ℱ).symm⟩, h𝒜ℱ₀.trans hℱ₀𝒰⟩

/-- **Intersection criterion for set ultrafilters**: when $\mathcal{S}$ is closed under binary
intersections, a filter-base $\mathcal{A}$ in $\mathcal{S}$ is an ultrafilter in $\mathcal{S}$ if
and only if every $B \in \mathcal{S}$ meeting every element of $\mathcal{A}$ belongs to
$\mathcal{A}$. -/
theorem isSetUltrafilter_iff_forall_inter_nonempty
    (h𝒮 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ∩ B ∈ 𝒮) (h𝒜 : IsSetFilterBase 𝒮 𝒜) :
    IsSetUltrafilter 𝒮 𝒜 ↔ ∀ B ∈ 𝒮, (∀ A ∈ 𝒜, (B ∩ A).Nonempty) → B ∈ 𝒜 := by
  refine ⟨fun hU B hB hmeet ↦ ?_, fun hcrit ↦ ?_⟩
  · let ℬ : Set (Set X) := {C ∈ 𝒮 | ∃ A ∈ 𝒜, B ∩ A ⊆ C}
    have hℬ : IsSetFilter 𝒮 ℬ := by
      refine ⟨⟨?_, fun _ h ↦ h.1, ?_⟩, fun _ ⟨_, A, hA, hsub⟩ C hC hFC ↦
        ⟨hC, A, hA, hsub.trans hFC⟩⟩
      · obtain ⟨A, hA⟩ := h𝒜.1; exact ⟨B ∩ A, h𝒮 B hB A (h𝒜.2.1 hA), A, hA, Subset.rfl⟩
      · rintro _ ⟨_, A₁, hA₁, h₁⟩ _ ⟨_, A₂, hA₂, h₂⟩
        obtain ⟨D, hD, _, hDsub⟩ := h𝒜.2.2 A₁ hA₁ A₂ hA₂
        refine ⟨B ∩ D, ⟨h𝒮 B hB D (h𝒜.2.1 hD), D, hD, Subset.rfl⟩, hmeet D hD, ?_⟩
        exact fun x ⟨hxB, hxD⟩ ↦ ⟨h₁ ⟨hxB, (hDsub hxD).1⟩, h₂ ⟨hxB, (hDsub hxD).2⟩⟩
    have hEq : ℬ = 𝒜 := hU.2 ℬ hℬ fun A hA ↦ ⟨h𝒜.2.1 hA, A, hA, inter_subset_right⟩
    obtain ⟨A, hA⟩ := h𝒜.1; rw [← hEq]; exact ⟨hB, A, hA, inter_subset_left⟩
  · have hfilt : IsSetFilter 𝒮 𝒜 :=
      ⟨h𝒜, fun F hF B hB hFB ↦ hcrit B hB fun A hA ↦
        (h𝒜.inter_nonempty hF hA).mono (inter_subset_inter_left A hFB)⟩
    exact ⟨hfilt, fun ℱ hℱ h𝒜ℱ ↦ Subset.antisymm (fun B hB ↦
      hcrit B (hℱ.1.2.1 hB) fun A hA ↦ hℱ.1.inter_nonempty hB (h𝒜ℱ hA)) h𝒜ℱ⟩

/-- The principal family `Set.principalSetUltrafilter 𝒮 x` is a filter in $\mathcal{S}$ whenever
$\mathcal{S}$ is closed under binary intersections and contains `Set.univ`. -/
theorem isSetFilter_principalSetUltrafilter
    (h𝒮 : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ∩ B ∈ 𝒮) (huniv : Set.univ ∈ 𝒮) (x : X) :
    IsSetFilter 𝒮 (principalSetUltrafilter 𝒮 x) :=
  ⟨⟨⟨Set.univ, huniv, trivial⟩, fun _ h ↦ h.1, fun A hA B hB ↦
    ⟨A ∩ B, ⟨h𝒮 A hA.1 B hB.1, hA.2, hB.2⟩, ⟨x, hA.2, hB.2⟩, Subset.rfl⟩⟩,
    fun _ hF _ hB hFB ↦ ⟨hB, hFB hF.2⟩⟩

/-- When $\mathcal{S}$ is closed under binary intersections and complements and contains
`Set.univ`, `Set.principalSetUltrafilter 𝒮 x` is an ultrafilter in $\mathcal{S}$. -/
theorem isSetUltrafilter_principalSetUltrafilter
    (h𝒮_inter : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ∩ B ∈ 𝒮) (h𝒮_compl : ∀ A ∈ 𝒮, Aᶜ ∈ 𝒮)
    (huniv : Set.univ ∈ 𝒮) (x : X) :
    IsSetUltrafilter 𝒮 (principalSetUltrafilter 𝒮 x) := by
  rw [isSetUltrafilter_iff_forall_inter_nonempty h𝒮_inter
    (isSetFilter_principalSetUltrafilter h𝒮_inter huniv x).1]
  exact fun B hB hmeet ↦ ⟨hB, by_contra fun hxB ↦ by
    obtain ⟨_, hyB, hyBc⟩ := hmeet Bᶜ ⟨h𝒮_compl B hB, hxB⟩; exact hyBc hyB⟩

/-- Every principal set ultrafilter is fixed. -/
theorem isFixedSetFilter_principalSetUltrafilter (𝒮 : Set (Set X)) (x : X) :
    IsFixedSetFilter (principalSetUltrafilter 𝒮 x) := ⟨x, fun _ h ↦ h.2⟩

/-- Every principal set ultrafilter has the countable intersection property. -/
theorem hasCountableIntersectionProperty_principalSetUltrafilter (𝒮 : Set (Set X)) (x : X) :
    HasCountableIntersectionProperty (principalSetUltrafilter 𝒮 x) :=
  fun _ hF ↦ ⟨x, mem_iInter.mpr fun n ↦ (hF n).2⟩

/-- Every $\sigma$-complete set filter-base has the countable intersection property. -/
theorem IsSetFilterBase.hasCountableIntersectionProperty_of_isSigmaCompleteSetFilter
    (h𝒜 : IsSetFilterBase 𝒮 𝒜) (hσ : IsSigmaCompleteSetFilter 𝒜) :
    HasCountableIntersectionProperty 𝒜 :=
  fun F hF ↦ h𝒜.nonempty_of_mem (hσ F hF)

/-- When $\mathcal{S}$ is closed under binary and countable intersections, an ultrafilter
$\mathcal{U}$ in $\mathcal{S}$ has the countable intersection property if and only if it is
$\sigma$-complete. -/
theorem IsSetUltrafilter.hasCountableIntersectionProperty_iff_isSigmaCompleteSetFilter
    (h𝒮_inter : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ∩ B ∈ 𝒮)
    (h𝒮_iInter : ∀ F : ℕ → Set X, (∀ n, F n ∈ 𝒮) → (⋂ n, F n) ∈ 𝒮)
    (h𝒰 : IsSetUltrafilter 𝒮 𝒰) :
    HasCountableIntersectionProperty 𝒰 ↔ IsSigmaCompleteSetFilter 𝒰 := by
  refine ⟨fun hcip F hF ↦ ?_, h𝒰.1.1.hasCountableIntersectionProperty_of_isSigmaCompleteSetFilter⟩
  have hcrit := (isSetUltrafilter_iff_forall_inter_nonempty h𝒮_inter h𝒰.1.1).mp h𝒰
  refine hcrit (⋂ n, F n) (h𝒮_iInter F fun n ↦ h𝒰.1.1.2.1 (hF n)) fun A hA ↦ ?_
  obtain ⟨x, hx⟩ := hcip (Nat.casesOn · A F) fun | 0 => hA | n + 1 => hF n
  exact ⟨x, mem_iInter.mpr fun n ↦ mem_iInter.mp hx (n + 1), mem_iInter.mp hx 0⟩

end SetFamilyTheory

end Set

/-! ### 2. Measurable-set ultrafilters and $\{0, 1\}$-valued probability measures -/

namespace MeasureTheory

open Set

section MeasurableSetFamilyDef

/-- The family $\mathscr{B} = \{B \subseteq X \mid \mathrm{MeasurableSet}\ B\}$ of measurable
subsets of a measurable space $(X, \mathscr{B})$. -/
def measurableSetFamily (X : Type*) [MeasurableSpace X] : Set (Set X) := {B | MeasurableSet B}

theorem measurableSetFamily_def (X : Type*) [MeasurableSpace X] :
    measurableSetFamily X = {B | MeasurableSet B} := rfl

@[simp, grind =]
theorem mem_measurableSetFamily_iff {X : Type*} [MeasurableSpace X] {B : Set X} :
    B ∈ measurableSetFamily X ↔ MeasurableSet B := Iff.rfl

end MeasurableSetFamilyDef

section MeasurableSetFamily

variable {X : Type*} [MeasurableSpace X]

/-- Intersection criterion specialized to measurable ultrafilters. -/
theorem isSetUltrafilter_measurableSetFamily_iff {𝒜 : Set (Set X)}
    (h𝒜 : IsSetFilterBase (measurableSetFamily X) 𝒜) :
    IsSetUltrafilter (measurableSetFamily X) 𝒜 ↔
      ∀ B, MeasurableSet B → (∀ A ∈ 𝒜, (B ∩ A).Nonempty) → B ∈ 𝒜 :=
  isSetUltrafilter_iff_forall_inter_nonempty (fun _ hA _ hB ↦ hA.inter hB) h𝒜

/-- For every point $x \in X$, the principal family of measurable sets containing $x$ is a
measurable ultrafilter. -/
theorem isSetUltrafilter_principalSetUltrafilter_measurable (x : X) :
    IsSetUltrafilter (measurableSetFamily X) (principalSetUltrafilter (measurableSetFamily X) x) :=
  isSetUltrafilter_principalSetUltrafilter
    (fun _ hA _ hB ↦ MeasurableSet.inter hA hB) (fun _ hA ↦ MeasurableSet.compl hA)
    MeasurableSet.univ x

/-- A measurable ultrafilter has the countable intersection property if and only if it is
$\sigma$-complete. -/
theorem hasCountableIntersectionProperty_iff_isSigmaCompleteSetFilter_measurable
    {𝒰 : Set (Set X)} (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰) :
    HasCountableIntersectionProperty 𝒰 ↔ IsSigmaCompleteSetFilter 𝒰 :=
  h𝒰.hasCountableIntersectionProperty_iff_isSigmaCompleteSetFilter
    (fun _ hA _ hB ↦ MeasurableSet.inter hA hB) (fun _ hF ↦ MeasurableSet.iInter hF)

/-- For any measurable ultrafilter $\mathcal{U}$ and any measurable set $B \subseteq X$, either
$B \in \mathcal{U}$ or $B^c \in \mathcal{U}$. -/
theorem IsSetUltrafilter.mem_or_compl_mem {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰) {B : Set X} (hB : MeasurableSet B) :
    B ∈ 𝒰 ∨ Bᶜ ∈ 𝒰 := by
  by_cases hBm : B ∈ 𝒰
  · exact Or.inl hBm
  · refine Or.inr ?_
    have hnot : ¬ ∀ A ∈ 𝒰, (B ∩ A).Nonempty := fun h ↦
      hBm ((isSetUltrafilter_measurableSetFamily_iff h𝒰.1.1).mp h𝒰 B hB h)
    push Not at hnot; obtain ⟨U, hU, hBU⟩ := hnot
    exact h𝒰.1.2 U hU Bᶜ hB.compl fun x hxU hxB ↦
      Set.notMem_empty x (hBU ▸ (⟨hxB, hxU⟩ : x ∈ B ∩ U))

/-- For any measurable ultrafilter $\mathcal{U}$ and any measurable set $B \subseteq X$,
$B^c \in \mathcal{U}$ if and only if $B \notin \mathcal{U}$. -/
theorem IsSetUltrafilter.compl_mem_iff_notMem {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰) {B : Set X} (hB : MeasurableSet B) :
    Bᶜ ∈ 𝒰 ↔ B ∉ 𝒰 :=
  ⟨fun hBc hBmem ↦ by obtain ⟨_, hxB, hxBc⟩ := h𝒰.1.1.inter_nonempty hBmem hBc; exact hxBc hxB,
    fun hnot ↦ (IsSetUltrafilter.mem_or_compl_mem h𝒰 hB).resolve_left hnot⟩

/-- For a measurable ultrafilter $\mathcal{U}$ with the countable intersection property and a
countable sequence of measurable sets $(B_n)_{n \in \mathbb{N}}$, the union $\bigcup_n B_n$ belongs
to $\mathcal{U}$ if and only if some $B_n$ belongs to $\mathcal{U}$. -/
theorem IsSetUltrafilter.iUnion_mem_iff_exists_mem {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰)
    {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n)) :
    (⋃ n, B n) ∈ 𝒰 ↔ ∃ n, B n ∈ 𝒰 := by
  refine ⟨fun hU ↦ ?_, fun ⟨n, hn⟩ ↦
    h𝒰.1.2 (B n) hn (⋃ k, B k) (MeasurableSet.iUnion hB) (subset_iUnion B n)⟩
  by_contra hnone; push Not at hnone
  obtain ⟨x, hx⟩ := hcip (Nat.casesOn · (⋃ k, B k) fun k ↦ (B k)ᶜ) fun
    | 0 => hU
    | k + 1 => (IsSetUltrafilter.compl_mem_iff_notMem h𝒰 (hB k)).mpr (hnone k)
  obtain ⟨k, hxk⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
  exact (mem_iInter.mp hx (k + 1)) hxk

end MeasurableSetFamily

section UltrafilterMeasureBijection

variable {X : Type*} [MeasurableSpace X]

/-- The $\{0, 1\}$-valued probability measure on $(X, \mathscr{B})$ associated to a measurable
ultrafilter $\mathcal{U}$ with the countable intersection property: $\mu(B) = 1$ if
$B \in \mathcal{U}$ and $\mu(B) = 0$ if $B \notin \mathcal{U}$ for measurable $B$. -/
noncomputable def measureOfUltrafilter {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) : Measure X :=
  Measure.ofMeasurable (fun s _ ↦ @ite ℝ≥0∞ (s ∈ 𝒰) (Classical.propDecidable _) 1 0)
    (by simp [h𝒰.1.1.not_empty_mem]) fun f hf hdisj ↦ by
      classical
      by_cases hU : (⋃ i, f i) ∈ 𝒰
      · obtain ⟨n₀, hn₀⟩ := (IsSetUltrafilter.iUnion_mem_iff_exists_mem h𝒰 hcip hf).mp hU
        rw [tsum_eq_single n₀ fun n hne ↦ by
          have hnot : f n ∉ 𝒰 := fun hfn ↦ by
            obtain ⟨x, hx1, hx2⟩ := h𝒰.1.1.inter_nonempty hfn hn₀
            exact Set.disjoint_left.mp (hdisj hne) hx1 hx2
          simp [hnot]]
        simp [hU, hn₀]
      · have hall : ∀ n, f n ∉ 𝒰 := fun n hfn ↦
          hU ((IsSetUltrafilter.iUnion_mem_iff_exists_mem h𝒰 hcip hf).mpr ⟨n, hfn⟩)
        simp [hU, hall]

/-- Explicit measurable-set evaluation formula for `MeasureTheory.measureOfUltrafilter`. -/
theorem measureOfUltrafilter_def {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) {B : Set X} (hB : MeasurableSet B)
    [Decidable (B ∈ 𝒰)] :
    measureOfUltrafilter h𝒰 hcip B = if B ∈ 𝒰 then 1 else 0 := by
  unfold measureOfUltrafilter; rw [Measure.ofMeasurable_apply B hB]; split_ifs <;> simp

/-- On every set $B \in \mathcal{U}$, `MeasureTheory.measureOfUltrafilter` evaluates to $1$. -/
@[simp, grind =]
theorem measureOfUltrafilter_apply_of_mem {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) {B : Set X} (hB : B ∈ 𝒰) :
    measureOfUltrafilter h𝒰 hcip B = 1 := by
  classical rw [measureOfUltrafilter_def h𝒰 hcip (h𝒰.1.1.2.1 hB)]; simp [hB]

/-- On every measurable set $B \notin \mathcal{U}$, `MeasureTheory.measureOfUltrafilter`
evaluates to $0$. -/
theorem measureOfUltrafilter_apply_of_notMem {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) {B : Set X} (hB : MeasurableSet B)
    (hnot : B ∉ 𝒰) : measureOfUltrafilter h𝒰 hcip B = 0 := by
  classical rw [measureOfUltrafilter_def h𝒰 hcip hB]; simp [hnot]

/-- `MeasureTheory.measureOfUltrafilter` is a $\{0, 1\}$-valued measure. -/
theorem isZeroOneMeasure_measureOfUltrafilter {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) :
    IsZeroOneMeasure (measureOfUltrafilter h𝒰 hcip) where
  zero_one₀ B hB := by
    classical exact if hBm : B ∈ 𝒰 then Or.inr (measureOfUltrafilter_apply_of_mem h𝒰 hcip hBm)
      else Or.inl (measureOfUltrafilter_apply_of_notMem h𝒰 hcip hB hBm)

/-- `MeasureTheory.measureOfUltrafilter` is a probability measure. -/
theorem isProbabilityMeasure_measureOfUltrafilter {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) :
    IsProbabilityMeasure (measureOfUltrafilter h𝒰 hcip) :=
  ⟨measureOfUltrafilter_apply_of_mem h𝒰 hcip (h𝒰.1.univ_mem MeasurableSet.univ)⟩

@[simp, grind =]
theorem measureOfUltrafilter_eq_one_iff {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) {B : Set X} (hB : MeasurableSet B) :
    measureOfUltrafilter h𝒰 hcip B = 1 ↔ B ∈ 𝒰 :=
  ⟨fun h1 ↦ by_contra fun hnot ↦
      zero_ne_one ((measureOfUltrafilter_apply_of_notMem h𝒰 hcip hB hnot).symm.trans h1),
    measureOfUltrafilter_apply_of_mem h𝒰 hcip⟩

@[simp, grind =]
theorem measureOfUltrafilter_eq_zero_iff {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) {B : Set X} (hB : MeasurableSet B) :
    measureOfUltrafilter h𝒰 hcip B = 0 ↔ B ∉ 𝒰 :=
  ⟨fun h0 hmem ↦ one_ne_zero ((measureOfUltrafilter_apply_of_mem h𝒰 hcip hmem).symm.trans h0),
    measureOfUltrafilter_apply_of_notMem h𝒰 hcip hB⟩

/-- The family $\{B \in \mathscr{B} \mid \mu(B) = 1\}$ of measurable sets of full measure associated
to a measure $\mu$ on $(X, \mathscr{B})$. -/
def ultrafilterOfMeasure (μ : Measure X) : Set (Set X) := {B | MeasurableSet B ∧ μ B = 1}

theorem ultrafilterOfMeasure_def (μ : Measure X) :
    ultrafilterOfMeasure μ = {B | MeasurableSet B ∧ μ B = 1} := rfl

@[simp, grind =]
theorem mem_ultrafilterOfMeasure_iff {μ : Measure X} {B : Set X} :
    B ∈ ultrafilterOfMeasure μ ↔ MeasurableSet B ∧ μ B = 1 := Iff.rfl

/-- For any $\{0, 1\}$-valued probability measure $\mu$, `MeasureTheory.ultrafilterOfMeasure μ`
is a measurable ultrafilter. -/
theorem isSetUltrafilter_ultrafilterOfMeasure (μ : Measure X)
    [IsZeroOneMeasure μ] [IsProbabilityMeasure μ] :
    IsSetUltrafilter (measurableSetFamily X) (ultrafilterOfMeasure μ) := by
  have hbase : IsSetFilterBase (measurableSetFamily X) (ultrafilterOfMeasure μ) := by
    refine ⟨⟨Set.univ, MeasurableSet.univ, measure_univ⟩, fun _ h ↦ h.1, ?_⟩
    rintro A ⟨hAm, hA1⟩ B ⟨hBm, hB1⟩
    have hAB1 : μ (A ∩ B) = 1 := IsZeroOneMeasure.measure_inter_eq_one hAm hBm hA1 hB1
    refine ⟨A ∩ B, ⟨hAm.inter hBm, hAB1⟩,
      Set.ne_empty_iff_nonempty.mp fun h ↦ zero_ne_one (by rwa [h, measure_empty] at hAB1),
      Subset.rfl⟩
  rw [isSetUltrafilter_measurableSetFamily_iff hbase]
  intro B hBm hmeet
  refine ⟨hBm, (μ.zero_one B).resolve_left fun h0 ↦ ?_⟩
  have hBc1 : μ Bᶜ = 1 := by rw [prob_compl_eq_one_sub hBm, h0, tsub_zero]
  obtain ⟨_, hxB, hxBc⟩ := hmeet Bᶜ ⟨hBm.compl, hBc1⟩; exact hxBc hxB

/-- For any $\{0, 1\}$-valued probability measure $\mu$, `MeasureTheory.ultrafilterOfMeasure μ`
is $\sigma$-complete. -/
theorem isSigmaCompleteSetFilter_ultrafilterOfMeasure (μ : Measure X)
    [IsZeroOneMeasure μ] [IsProbabilityMeasure μ] :
    IsSigmaCompleteSetFilter (ultrafilterOfMeasure μ) := by
  intro F hF
  have hFm : ∀ n, MeasurableSet (F n) := fun n ↦ (hF n).1
  refine ⟨MeasurableSet.iInter hFm, (μ.zero_one (⋂ n, F n)).resolve_left fun h0 ↦ ?_⟩
  have hnull : μ (⋂ n, F n)ᶜ = 0 := by
    rw [Set.compl_iInter]
    exact measure_iUnion_null fun n ↦ by rw [prob_compl_eq_one_sub (hFm n), (hF n).2, tsub_self]
  have hEq := prob_compl_eq_one_sub (μ := μ) (MeasurableSet.iInter hFm)
  rw [hnull, h0, tsub_zero] at hEq; exact zero_ne_one hEq

/-- For any $\{0, 1\}$-valued probability measure $\mu$, `MeasureTheory.ultrafilterOfMeasure μ`
has the countable intersection property. -/
theorem hasCountableIntersectionProperty_ultrafilterOfMeasure (μ : Measure X)
    [IsZeroOneMeasure μ] [IsProbabilityMeasure μ] :
    HasCountableIntersectionProperty (ultrafilterOfMeasure μ) :=
  (isSetUltrafilter_ultrafilterOfMeasure
    μ).1.1.hasCountableIntersectionProperty_of_isSigmaCompleteSetFilter
    (isSigmaCompleteSetFilter_ultrafilterOfMeasure μ)

/-- Round-trip identity: recovering the measurable ultrafilter from
`MeasureTheory.measureOfUltrafilter`. -/
@[simp]
theorem ultrafilterOfMeasure_measureOfUltrafilter {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) :
    ultrafilterOfMeasure (measureOfUltrafilter h𝒰 hcip) = 𝒰 :=
  Set.ext fun _ ↦ ⟨fun ⟨hBm, h1⟩ ↦ (measureOfUltrafilter_eq_one_iff h𝒰 hcip hBm).mp h1,
    fun hB ↦ ⟨h𝒰.1.1.2.1 hB, measureOfUltrafilter_apply_of_mem h𝒰 hcip hB⟩⟩

/-- Round-trip identity: recovering a $\{0, 1\}$-valued probability measure from
`MeasureTheory.ultrafilterOfMeasure`. -/
@[simp]
theorem measureOfUltrafilter_ultrafilterOfMeasure (μ : Measure X)
    [IsZeroOneMeasure μ] [IsProbabilityMeasure μ] :
    measureOfUltrafilter (isSetUltrafilter_ultrafilterOfMeasure μ)
      (hasCountableIntersectionProperty_ultrafilterOfMeasure μ) = μ := by
  ext B hBm
  rcases μ.zero_one B with h0 | h1
  · rw [measureOfUltrafilter_apply_of_notMem (isSetUltrafilter_ultrafilterOfMeasure μ) _ hBm
      fun h ↦ zero_ne_one (h0.symm.trans h.2), h0]
  · rw [measureOfUltrafilter_apply_of_mem (isSetUltrafilter_ultrafilterOfMeasure μ) _ ⟨hBm, h1⟩, h1]

/-- The measurable null sets of a measure $\mu$ *cover $X$* if every point $x \in X$ belongs to
some measurable set $B$ with $\mu(B) = 0$. -/
def NullSetsCover (μ : Measure X) : Prop :=
  ∀ x : X, ∃ B : Set X, MeasurableSet B ∧ x ∈ B ∧ μ B = 0

theorem nullSetsCover_def (μ : Measure X) :
    NullSetsCover μ = (∀ x : X, ∃ B : Set X, MeasurableSet B ∧ x ∈ B ∧ μ B = 0) := rfl

@[simp, grind =]
theorem nullSetsCover_iff {μ : Measure X} :
    NullSetsCover μ ↔ ∀ x : X, ∃ B : Set X, MeasurableSet B ∧ x ∈ B ∧ μ B = 0 := Iff.rfl

/-- When singletons are measurable, every measure vanishing on singletons has null sets covering
the whole space. -/
theorem NullSetsCover.of_nullSingletonClass (μ : Measure X)
    [MeasurableSingletonClass X] [NullSingletonClass μ] : NullSetsCover μ :=
  fun x ↦ ⟨{x}, measurableSet_singleton x, rfl, measure_singleton x⟩

/-- Conversely, if the measurable null sets of $\mu$ cover $X$, then $\mu$ vanishes on every
singleton. -/
theorem NullSetsCover.nullSingletonClass {μ : Measure X} (h : NullSetsCover μ) :
    NullSingletonClass μ :=
  ⟨fun x ↦ by obtain ⟨B, _, hxB, hB0⟩ := h x; exact measure_mono_null (by simpa) hB0⟩

/-- Under `[MeasurableSingletonClass X]`, `MeasureTheory.NullSetsCover μ` is equivalent to
`MeasureTheory.NullSingletonClass μ`. -/
theorem nullSetsCover_iff_nullSingletonClass (μ : Measure X) [MeasurableSingletonClass X] :
    NullSetsCover μ ↔ NullSingletonClass μ :=
  ⟨NullSetsCover.nullSingletonClass, fun _ ↦ NullSetsCover.of_nullSingletonClass μ⟩

/-- For any probability measure $\mu$, `ultrafilterOfMeasure μ` is free if and only if the
measurable null sets of $\mu$ cover $X$. -/
theorem isFreeSetFilter_ultrafilterOfMeasure_iff_nullSetsCover (μ : Measure X)
    [IsProbabilityMeasure μ] :
    IsFreeSetFilter (ultrafilterOfMeasure μ) ↔ NullSetsCover μ := by
  refine ⟨fun hfree x ↦ ?_, fun hcov ↦ ?_⟩
  · have hx : x ∉ ⋂₀ ultrafilterOfMeasure μ := by rw [hfree]; exact Set.notMem_empty x
    simp only [Set.mem_sInter, not_forall] at hx; obtain ⟨F, hF, hxF⟩ := hx
    exact ⟨Fᶜ, hF.1.compl, hxF, by rw [prob_compl_eq_one_sub hF.1, hF.2, tsub_self]⟩
  · rw [isFreeSetFilter_iff, Set.eq_empty_iff_forall_notMem]
    intro x hx; obtain ⟨B, hBm, hxB, hB0⟩ := hcov x
    have hBc1 : μ Bᶜ = 1 := by rw [prob_compl_eq_one_sub hBm, hB0, tsub_zero]
    exact Set.mem_sInter.mp hx Bᶜ ⟨hBm.compl, hBc1⟩ hxB

/-- For any measurable ultrafilter $\mathcal{U}$ with c.i.p., the measurable null sets of
`measureOfUltrafilter` cover $X$ if and only if $\mathcal{U}$ is free. -/
theorem nullSetsCover_measureOfUltrafilter_iff_isFreeSetFilter {𝒰 : Set (Set X)}
    (h𝒰 : IsSetUltrafilter (measurableSetFamily X) 𝒰)
    (hcip : HasCountableIntersectionProperty 𝒰) :
    NullSetsCover (measureOfUltrafilter h𝒰 hcip) ↔ IsFreeSetFilter 𝒰 := by
  let : IsProbabilityMeasure (measureOfUltrafilter h𝒰 hcip) :=
    isProbabilityMeasure_measureOfUltrafilter ..
  rw [← isFreeSetFilter_ultrafilterOfMeasure_iff_nullSetsCover (measureOfUltrafilter h𝒰 hcip),
    ultrafilterOfMeasure_measureOfUltrafilter h𝒰 hcip]

/-- Three-way characterization of the absence of free c.i.p. measurable ultrafilters on
$(X, \mathscr{B})$: (1) no free measurable ultrafilter with c.i.p.; (2) every $\{0, 1\}$-valued
measure whose null sets cover $X$ is identically zero; (3) every $\{0, 1\}$-valued measure whose
null sets cover $X$ satisfies $\mu(\bigcup \mathcal{C}) = \sup_{C \in \mathcal{C}} \mu(C)$ for
nonempty $\mathcal{C} \subseteq \mathscr{B}$ with $\bigcup \mathcal{C} \in \mathscr{B}$. -/
theorem hasNoFreeCIPSetUltrafilter_measurableSetFamily_tfae :
    List.TFAE
      [ HasNoFreeCIPSetUltrafilter (measurableSetFamily X),
        ∀ μ : Measure X, IsZeroOneMeasure μ → NullSetsCover μ → μ = 0,
        ∀ μ : Measure X, IsZeroOneMeasure μ → NullSetsCover μ →
          ∀ 𝒞 : Set (Set X), 𝒞.Nonempty → (∀ C ∈ 𝒞, MeasurableSet C) →
            MeasurableSet (⋃₀ 𝒞) → μ (⋃₀ 𝒞) = ⨆ C ∈ 𝒞, μ C ] := by
  tfae_have 1 → 2 := fun hno μ hzo hcov ↦ by
    rcases IsZeroOrProbabilityMeasure.measure_univ (μ := μ) with h0 | h1
    · exact Measure.measure_univ_eq_zero.mp h0
    · exfalso; let : IsProbabilityMeasure μ := ⟨h1⟩
      exact hno (ultrafilterOfMeasure μ) (isSetUltrafilter_ultrafilterOfMeasure μ)
        (hasCountableIntersectionProperty_ultrafilterOfMeasure μ)
        ((isFreeSetFilter_ultrafilterOfMeasure_iff_nullSetsCover μ).mpr hcov)
  tfae_have 2 → 3 := fun hzero μ hzo hcov _ _ _ _ ↦ by rw [hzero μ hzo hcov]; simp
  tfae_have 3 → 1 := fun hsup 𝒰 h𝒰 hcip hfree ↦ by
    let μ : Measure X := measureOfUltrafilter h𝒰 hcip
    have hzo : IsZeroOneMeasure μ := isZeroOneMeasure_measureOfUltrafilter h𝒰 hcip
    have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_measureOfUltrafilter h𝒰 hcip
    have hcov : NullSetsCover μ :=
      (nullSetsCover_measureOfUltrafilter_iff_isFreeSetFilter h𝒰 hcip).mpr hfree
    let 𝒞 : Set (Set X) := {C | ∃ F ∈ 𝒰, C = Fᶜ}
    have h𝒞ne : 𝒞.Nonempty := by obtain ⟨F, hF⟩ := h𝒰.1.1.1; exact ⟨Fᶜ, F, hF, rfl⟩
    have h𝒞m : ∀ C ∈ 𝒞, MeasurableSet C := by rintro _ ⟨F, hF, rfl⟩; exact (h𝒰.1.1.2.1 hF).compl
    have h𝒞univ : ⋃₀ 𝒞 = Set.univ := Set.ext fun x ↦ by
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      have hx : x ∉ ⋂₀ 𝒰 := by rw [hfree]; exact Set.notMem_empty x
      simp only [Set.mem_sInter, not_forall] at hx
      obtain ⟨F, hF, hxF⟩ := hx; exact ⟨Fᶜ, ⟨F, hF, rfl⟩, hxF⟩
    have hEq := hsup μ hzo hcov 𝒞 h𝒞ne h𝒞m (h𝒞univ ▸ MeasurableSet.univ)
    rw [h𝒞univ, measure_univ] at hEq
    have hzero : (⨆ C ∈ 𝒞, μ C) = 0 := iSup₂_eq_bot.mpr <| by
      rintro _ ⟨F, hF, rfl⟩
      exact measureOfUltrafilter_apply_of_notMem h𝒰 hcip (h𝒰.1.1.2.1 hF).compl fun hFc ↦ by
        obtain ⟨_, hxF, hxFc⟩ := h𝒰.1.1.inter_nonempty hF hFc; exact hxFc hxF
    rw [hzero] at hEq; exact one_ne_zero hEq
  tfae_finish

end UltrafilterMeasureBijection

section EquivBijection

/-- Canonical bijection between measurable ultrafilters with the countable intersection property
and $\{0, 1\}$-valued probability measures on $(X, \mathscr{B})$. -/
noncomputable def measurableCIPUltrafilterEquivZeroOneProb (X : Type*) [MeasurableSpace X] :
    {𝒰 : Set (Set X) // IsSetUltrafilter (measurableSetFamily X) 𝒰 ∧
        HasCountableIntersectionProperty 𝒰} ≃
      {μ : Measure X // IsZeroOneMeasure μ ∧ IsProbabilityMeasure μ} where
  toFun u := ⟨measureOfUltrafilter u.property.1 u.property.2,
    isZeroOneMeasure_measureOfUltrafilter u.property.1 u.property.2,
    isProbabilityMeasure_measureOfUltrafilter u.property.1 u.property.2⟩
  invFun m :=
    let : IsZeroOneMeasure m.val := m.property.1; let : IsProbabilityMeasure m.val := m.property.2
    ⟨ultrafilterOfMeasure m.val, isSetUltrafilter_ultrafilterOfMeasure m.val,
      hasCountableIntersectionProperty_ultrafilterOfMeasure m.val⟩
  left_inv u := Subtype.ext (ultrafilterOfMeasure_measureOfUltrafilter u.property.1 u.property.2)
  right_inv m :=
    let : IsZeroOneMeasure m.val := m.property.1; let : IsProbabilityMeasure m.val := m.property.2
    Subtype.ext (measureOfUltrafilter_ultrafilterOfMeasure m.val)

@[simp, grind =]
theorem measurableCIPUltrafilterEquivZeroOneProb_apply {X : Type*} [MeasurableSpace X]
    (u : {𝒰 : Set (Set X) // IsSetUltrafilter (measurableSetFamily X) 𝒰 ∧
        HasCountableIntersectionProperty 𝒰}) :
    (measurableCIPUltrafilterEquivZeroOneProb X u).val =
        measureOfUltrafilter u.property.1 u.property.2 := rfl

@[simp, grind =]
theorem measurableCIPUltrafilterEquivZeroOneProb_symm_apply {X : Type*} [MeasurableSpace X]
    (m : {μ : Measure X // IsZeroOneMeasure μ ∧ IsProbabilityMeasure μ}) :
    ((measurableCIPUltrafilterEquivZeroOneProb X).symm m).val = ultrafilterOfMeasure m.val := rfl

end EquivBijection

end MeasureTheory

/-! ### 3. Ulam's measurable cardinal equivalence and witnesses -/

namespace Cardinal

universe u

/-- A cardinal $\kappa$ is *two-valued measurable* (measurable in the sense of Ulam) if the
discrete measurable space $(\kappa, \mathcal{P}(\kappa))$ carries a $\{0, 1\}$-valued probability
measure vanishing on all singletons. -/
def IsTwoValuedMeasurable (κ : Cardinal.{u}) : Prop :=
  ∃ μ : @MeasureTheory.Measure κ.ord.ToType ⊤, @MeasureTheory.IsZeroOneMeasure _ ⊤ μ ∧
    @MeasureTheory.IsProbabilityMeasure _ ⊤ μ ∧ @MeasureTheory.NullSingletonClass _ ⊤ μ

theorem isTwoValuedMeasurable_def (κ : Cardinal.{u}) :
    κ.IsTwoValuedMeasurable = (∃ μ : @MeasureTheory.Measure κ.ord.ToType ⊤,
      @MeasureTheory.IsZeroOneMeasure _ ⊤ μ ∧ @MeasureTheory.IsProbabilityMeasure _ ⊤ μ ∧
      @MeasureTheory.NullSingletonClass _ ⊤ μ) := rfl

@[simp, grind =]
theorem isTwoValuedMeasurable_iff {κ : Cardinal.{u}} :
    κ.IsTwoValuedMeasurable ↔ ∃ μ : @MeasureTheory.Measure κ.ord.ToType ⊤,
      @MeasureTheory.IsZeroOneMeasure _ ⊤ μ ∧ @MeasureTheory.IsProbabilityMeasure _ ⊤ μ ∧
      @MeasureTheory.NullSingletonClass _ ⊤ μ := Iff.rfl

private theorem isSetUltrafilter_top_of_ultrafilter {α : Type u} (U : Ultrafilter α) :
    @Set.IsSetUltrafilter α (@MeasureTheory.measurableSetFamily α ⊤) (U : Filter α).sets := by
  let : MeasurableSpace α := ⊤
  have hbase : Set.IsSetFilterBase (MeasureTheory.measurableSetFamily α) (U : Filter α).sets :=
    ⟨⟨Set.univ, Filter.univ_mem⟩, fun _ _ ↦ trivial, fun A hA B hB ↦
      ⟨A ∩ B, Filter.inter_mem hA hB, Filter.nonempty_of_mem (Filter.inter_mem hA hB),
        Set.Subset.rfl⟩⟩
  rw [MeasureTheory.isSetUltrafilter_measurableSetFamily_iff hbase]
  exact fun B _ hmeet ↦ (U.mem_or_compl_mem B).resolve_right fun hBc ↦ by
    obtain ⟨_, hxB, hxBc⟩ := hmeet Bᶜ hBc; exact hxBc hxB

private noncomputable def ultrafilterOfTopSetUltrafilter {α : Type u} {𝒰 : Set (Set α)}
    (h𝒰 : @Set.IsSetUltrafilter α (@MeasureTheory.measurableSetFamily α ⊤) 𝒰) :
    Ultrafilter α := by
  let : MeasurableSpace α := ⊤
  let F : Filter α :=
    { sets := 𝒰
      univ_sets := h𝒰.1.univ_mem trivial
      sets_of_superset := fun hA hAB ↦ h𝒰.1.2 _ hA _ trivial hAB
      inter_sets := fun hA hB ↦ h𝒰.1.inter_mem (fun _ _ _ _ ↦ trivial) hA hB }
  refine Ultrafilter.ofComplNotMemIff F fun s ↦ ?_
  change sᶜ ∉ 𝒰 ↔ s ∈ 𝒰
  have h := MeasureTheory.IsSetUltrafilter.compl_mem_iff_notMem h𝒰 (B := s) trivial
  tauto

/-- **Ulam's equivalence theorem**: a cardinal $\kappa$ carries a two-valued probability measure on
$\mathcal{P}(\kappa)$ vanishing on singletons if and only if some $\lambda \le \kappa$ is a
measurable cardinal (`Cardinal.IsMeasurable`). -/
theorem isTwoValuedMeasurable_iff_exists_le_isMeasurable (κ : Cardinal.{u}) :
    κ.IsTwoValuedMeasurable ↔ ∃ μ ≤ κ, μ.IsMeasurable := by
  constructor
  · rintro ⟨μ, hzo, hprob, hnull⟩
    let : MeasurableSpace κ.ord.ToType := ⊤
    let : MeasurableSingletonClass κ.ord.ToType := ⟨fun _ ↦ trivial⟩
    let 𝒰 : Set (Set κ.ord.ToType) := MeasureTheory.ultrafilterOfMeasure μ
    have h𝒰 : Set.IsSetUltrafilter (MeasureTheory.measurableSetFamily κ.ord.ToType) 𝒰 :=
      MeasureTheory.isSetUltrafilter_ultrafilterOfMeasure μ
    have hσ : Set.IsSigmaCompleteSetFilter 𝒰 :=
      MeasureTheory.isSigmaCompleteSetFilter_ultrafilterOfMeasure μ
    let U : Ultrafilter κ.ord.ToType := ultrafilterOfTopSetUltrafilter h𝒰
    have hUnp : (U : Filter κ.ord.ToType).IsNonprincipal := fun x ↦ ⟨trivial, by
      rw [MeasureTheory.prob_compl_eq_one_sub (μ := μ) trivial,
        MeasureTheory.measure_singleton x, tsub_zero]⟩
    let S : Set Cardinal.{u} :=
      {c | ∃ f : c.ord.ToType → Set κ.ord.ToType,
        (∀ i, f i ∈ (U : Filter κ.ord.ToType)) ∧ (⋂ i, f i) ∉ (U : Filter κ.ord.ToType)}
    have hκS : κ ∈ S := ⟨fun x ↦ ({x} : Set κ.ord.ToType)ᶜ, hUnp, by
      rw [show (⋂ x : κ.ord.ToType, ({x} : Set κ.ord.ToType)ᶜ) = ∅ by ext y; simp]
      exact U.empty_notMem⟩
    let ν₀ : Cardinal.{u} := sInf S
    have hν₀_mem : ν₀ ∈ S := csInf_mem ⟨κ, hκS⟩
    have hν₀_le : ν₀ ≤ κ := csInf_le (OrderBot.bddBelow S) hκS
    have hU_comp : (U : Filter κ.ord.ToType).IsKappaComplete ν₀ := fun {ι} hι f hf ↦ by
      by_contra hnot
      obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #ι)
      have hEq : (⋂ i, f (e i)) = ⋂ j, f j := Set.ext fun x ↦ by
        simp only [Set.mem_iInter]
        exact ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ h (e i)⟩
      exact (csInf_le (OrderBot.bddBelow S) (show #ι ∈ S from
        ⟨fun i ↦ f (e i), fun i ↦ hf (e i), hEq.symm ▸ hnot⟩)).not_gt hι
    have hω_lt : ℵ₀ < ν₀ := by
      by_contra hle; push Not at hle; obtain ⟨f, hf, hnot⟩ := hν₀_mem
      have hct : Countable ν₀.ord.ToType := by rw [← mk_le_aleph0_iff, mk_ord_toType]; exact hle
      rcases isEmpty_or_nonempty ν₀.ord.ToType with _ | _
      · exact hnot (Set.iInter_of_empty f ▸ Filter.univ_mem)
      · obtain ⟨g, hg⟩ := exists_surjective_nat ν₀.ord.ToType
        have hEq : (⋂ n : ℕ, f (g n)) = ⋂ i, f i := Set.ext fun x ↦ by
          simp only [Set.mem_iInter]
          exact ⟨fun h i ↦ by obtain ⟨n, rfl⟩ := hg i; exact h n, fun h n ↦ h (g n)⟩
        exact hnot (hEq ▸ hσ (fun n ↦ f (g n)) fun n ↦ hf (g n))
    obtain ⟨f, hf, hnot⟩ := hν₀_mem
    have hcompl_in : (⋂ i, f i)ᶜ ∈ (U : Filter κ.ord.ToType) :=
      Ultrafilter.mem_coe.mpr (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    let g : ν₀.ord.ToType → Set κ.ord.ToType := fun i ↦ (f i)ᶜ \ ⋃ j < i, (f j)ᶜ
    have hdisj : Pairwise (Function.onFun Disjoint g) := fun i j hij ↦ by
      wlog hlt : i < j generalizing i j
      · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      exact Set.disjoint_left.mpr fun _ hxi hxj ↦ hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    have hcov : (⋃ i, g i) = (⋂ i, f i)ᶜ := Set.ext fun x ↦ by
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_iInter, not_forall]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.1⟩, fun ⟨i, hi⟩ ↦
        ⟨WellFounded.min wellFounded_lt {j | x ∉ f j} ⟨i, hi⟩,
          WellFounded.min_mem wellFounded_lt {j | x ∉ f j} ⟨i, hi⟩, ?_⟩⟩
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact fun _ hk hxk ↦ WellFounded.not_lt_min wellFounded_lt {j | x ∉ f j} hxk hk
    have hgn : ∀ i, g i ∉ (U : Filter κ.ord.ToType) := fun i hgi ↦
      U.empty_notMem ((show g i ∩ f i = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.1.1 hx.2) ▸ Filter.inter_mem hgi (hf i))
    have hne_ν : Nonempty ν₀.ord.ToType := by
      rw [← mk_ne_zero_iff, mk_ord_toType]; exact (aleph0_pos.trans hω_lt).ne'
    classical
    let φ : κ.ord.ToType → ν₀.ord.ToType := fun x ↦
      if hx : ∃ i, x ∈ g i then Classical.choose hx else Classical.arbitrary ν₀.ord.ToType
    have hφ_mem : ∀ {i : ν₀.ord.ToType} {x : κ.ord.ToType}, x ∈ g i → φ x = i := fun {i x} hxi ↦ by
      have hex : ∃ j, x ∈ g j := ⟨i, hxi⟩
      dsimp only [φ]; rw [dite_eq_left hex]
      exact by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) hxi
    refine ⟨ν₀, hν₀_le, hω_lt, U.map φ, fun hι h hh ↦ ?_, fun i ↦ ?_⟩
    · rw [Ultrafilter.coe_map, Filter.mem_map, Set.preimage_iInter]
      exact hU_comp hι (fun i ↦ φ ⁻¹' h i) hh
    · rw [Ultrafilter.coe_map, Filter.mem_map]
      have hsub : (⋂ j, f j)ᶜ \ g i ⊆ φ ⁻¹' ({i} : Set ν₀.ord.ToType)ᶜ := fun x ⟨hxU, hxgi⟩ hφi ↦ by
        rw [← hcov] at hxU; obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU
        exact hxgi (((hφ_mem hxj).symm.trans hφi) ▸ hxj)
      exact Filter.mem_of_superset (Filter.inter_mem hcompl_in
        (Ultrafilter.mem_coe.mpr (Ultrafilter.compl_mem_iff_notMem.mpr (hgn i)))) hsub
  · rintro ⟨μ, hμκ, hω, U, hcomp, hnp⟩
    obtain ⟨emb⟩ := (le_def μ.ord.ToType κ.ord.ToType).mp (by simpa [mk_ord_toType] using hμκ)
    let V : Ultrafilter κ.ord.ToType := U.map emb
    have hVnp : (V : Filter κ.ord.ToType).IsNonprincipal :=
      Ultrafilter.coe_map emb U ▸ hnp.map_of_injective emb.injective
    have hVcomp : (V : Filter κ.ord.ToType).IsKappaComplete μ := fun hι f hf ↦ by
      rw [Ultrafilter.coe_map, Filter.mem_map, Set.preimage_iInter]
      exact hcomp hι (fun i ↦ emb ⁻¹' f i) hf
    let : MeasurableSpace κ.ord.ToType := ⊤
    have hVU := isSetUltrafilter_top_of_ultrafilter V
    have hVcip : Set.HasCountableIntersectionProperty (V : Filter κ.ord.ToType).sets := by
      intro F hF
      obtain ⟨x, hx⟩ := Filter.nonempty_of_mem
        (hVcomp (by simpa using hω) (fun n : ULift.{u} ℕ ↦ F n.down) fun n ↦ hF n.down)
      exact ⟨x, Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hx ⟨n⟩⟩
    have hVfree : Set.IsFreeSetFilter (V : Filter κ.ord.ToType).sets :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.mem_sInter.mp hx ({x} : Set κ.ord.ToType)ᶜ (hVnp x) rfl
    exact ⟨MeasureTheory.measureOfUltrafilter hVU hVcip,
      MeasureTheory.isZeroOneMeasure_measureOfUltrafilter hVU hVcip,
      MeasureTheory.isProbabilityMeasure_measureOfUltrafilter hVU hVcip,
      ((MeasureTheory.nullSetsCover_measureOfUltrafilter_iff_isFreeSetFilter hVU hVcip).mpr
        hVfree).nullSingletonClass⟩

end Cardinal

namespace MeasureTheory

open Set

section DiscreteTopBridge

universe u

private theorem map_equiv_top_zeroOne_prob_null {α β : Type u} (e : α ≃ β)
    (μ : @Measure α ⊤) [@IsZeroOneMeasure α ⊤ μ] [@IsProbabilityMeasure α ⊤ μ]
    [@NullSingletonClass α ⊤ μ] :
    @IsZeroOneMeasure β ⊤ (@Measure.map α β ⊤ ⊤ e μ) ∧
    @IsProbabilityMeasure β ⊤ (@Measure.map α β ⊤ ⊤ e μ) ∧
    @NullSingletonClass β ⊤ (@Measure.map α β ⊤ ⊤ e μ) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have he : Measurable e := fun _ _ ↦ trivial
  refine ⟨⟨fun s _ ↦ by rw [Measure.map_apply he trivial]; exact μ.zero_one (e ⁻¹' s)⟩,
    ⟨by rw [Measure.map_apply he trivial, Set.preimage_univ, measure_univ]⟩,
    ⟨fun x ↦ by
      rw [Measure.map_apply he trivial,
        show e ⁻¹' {x} = {e.symm x} by ext y; simp [e.eq_symm_apply], measure_singleton]⟩⟩

/-- On a discrete measurable space `(X, ⊤)`, there is no free measurable ultrafilter with c.i.p.
if and only if `#X` is not two-valued measurable (`Cardinal.IsTwoValuedMeasurable`). -/
theorem hasNoFreeCIPSetUltrafilter_top_iff_not_isTwoValuedMeasurable (X : Type u) :
    @HasNoFreeCIPSetUltrafilter X (@measurableSetFamily X ⊤) ↔
      ¬ (#X).IsTwoValuedMeasurable := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType #X)
  have htfae := (hasNoFreeCIPSetUltrafilter_measurableSetFamily_tfae (X := X)).out 1 2
  rw [htfae, Cardinal.isTwoValuedMeasurable_iff]
  constructor
  · rintro hno ⟨μ, hzo, hprob, hnull⟩
    let ν : Measure X := @Measure.map (#X).ord.ToType X ⊤ ⊤ e μ
    have ⟨hzo', hprob', hnull'⟩ :
        IsZeroOneMeasure ν ∧ IsProbabilityMeasure ν ∧ NullSingletonClass ν :=
      map_equiv_top_zeroOne_prob_null e μ
    have h0 : ν = 0 := hno ν hzo' (NullSetsCover.of_nullSingletonClass ν)
    have h1 : ν Set.univ = 1 := measure_univ; rw [h0] at h1; exact zero_ne_one h1
  · intro hnot μ hzo hcov
    rcases IsZeroOrProbabilityMeasure.measure_univ (μ := μ) with h0 | h1
    · exact Measure.measure_univ_eq_zero.mp h0
    · exfalso
      let : IsProbabilityMeasure μ := ⟨h1⟩
      let : NullSingletonClass μ := hcov.nullSingletonClass
      exact hnot ⟨@Measure.map X (#X).ord.ToType ⊤ ⊤ e.symm μ,
        map_equiv_top_zeroOne_prob_null e.symm μ⟩

/-- On a discrete measurable space `(X, ⊤)`, there is no free measurable ultrafilter with c.i.p.
if and only if no cardinal $\kappa \le |X|$ is measurable (`Cardinal.IsMeasurable`). -/
theorem hasNoFreeCIPSetUltrafilter_top_iff_forall_le_not_isMeasurable (X : Type u) :
    @HasNoFreeCIPSetUltrafilter X (@measurableSetFamily X ⊤) ↔
      ∀ κ ≤ #X, ¬ κ.IsMeasurable := by
  rw [hasNoFreeCIPSetUltrafilter_top_iff_not_isTwoValuedMeasurable,
    Cardinal.isTwoValuedMeasurable_iff_exists_le_isMeasurable]
  push Not; rfl

end DiscreteTopBridge

section Witnesses

/-- Every measurable space on a countable carrier admits no free measurable ultrafilter with the
countable intersection property. -/
theorem hasNoFreeCIPSetUltrafilter_of_countable (X : Type*) [MeasurableSpace X] [Countable X] :
    HasNoFreeCIPSetUltrafilter (measurableSetFamily X) := fun 𝒰 h𝒰 hcip hfree ↦ by
  rcases isEmpty_or_nonempty X with hemp | _
  · obtain ⟨A, hA⟩ := h𝒰.1.1.1; obtain ⟨x, _⟩ := h𝒰.1.1.nonempty_of_mem hA; exact hemp.false x
  · obtain ⟨g, hg⟩ := exists_surjective_nat X
    have hchoose : ∀ n : ℕ, ∃ F ∈ 𝒰, g n ∉ F := fun n ↦ by
      have hx : g n ∉ ⋂₀ 𝒰 := by rw [hfree]; exact Set.notMem_empty (g n)
      simp only [Set.mem_sInter, not_forall, exists_prop] at hx; exact hx
    obtain ⟨x, hx⟩ := hcip (fun n ↦ Classical.choose (hchoose n)) fun n ↦
      (Classical.choose_spec (hchoose n)).1
    obtain ⟨n, rfl⟩ := hg x
    exact (Classical.choose_spec (hchoose n)).2 (Set.mem_iInter.mp hx n)

/-- Positive `[Nontrivial]` witness: `ℕ` (with any measurable structure) has no free measurable
ultrafilter with c.i.p. -/
theorem hasNoFreeCIPSetUltrafilter_nat :
    HasNoFreeCIPSetUltrafilter (measurableSetFamily ℕ) :=
  hasNoFreeCIPSetUltrafilter_of_countable ℕ

/-- Negative `[Nontrivial]` witness: on $\mathbb{R}$ equipped with the countable-cocountable
$\sigma$-algebra, `MeasureTheory.ultrafilterOfMeasure (cocountableMeasure ℝ)` is a free measurable
ultrafilter with c.i.p., so `HasNoFreeCIPSetUltrafilter` fails. -/
theorem not_hasNoFreeCIPSetUltrafilter_countableCocountable_real :
    ¬ @HasNoFreeCIPSetUltrafilter ℝ
        (@measurableSetFamily ℝ (MeasurableSpace.countableCocountable ℝ)) := fun hno ↦ by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  have : MeasurableSingletonClass ℝ :=
    MeasurableSpace.measurableSingletonClass_countableCocountable ℝ
  let μ := cocountableMeasure ℝ
  exact hno (ultrafilterOfMeasure μ) (isSetUltrafilter_ultrafilterOfMeasure μ)
    (hasCountableIntersectionProperty_ultrafilterOfMeasure μ)
    ((isFreeSetFilter_ultrafilterOfMeasure_iff_nullSetsCover μ).mpr
      (NullSetsCover.of_nullSingletonClass μ))

end Witnesses

end MeasureTheory
