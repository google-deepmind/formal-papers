module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Kuroiwa–Eichfelder Set-Optimization Preorders and Cone Characterizations

This module develops Kuroiwa–Eichfelder upper-type and lower-type set relations over ordered
criterion spaces, extended-real weighted scalar-minimum set relations over `Set (ι → ℝ)`, unified
set-order dispatch (`SetOrderSpec`) and scenario-wise set-valued map dominance (`SetMapLe`),
preorder structure, strict-to-weak hierarchy, and Minkowski cone-sum characterizations:

- **Set relations and unified order dispatch**: `SetUpperLe`, `SetUpperLt`, `SetLowerLe`,
  `SetLowerLt`, `setScalarMinVal` (valued in `EReal` so empty sets evaluate to `⊤`),
  `SetScalarMinLe`, `SetScalarMinLt`, compact attainment `exists_isMinOn_setScalarMinVal`,
  `SetOrderSpec`, and scenario-wise map dominance `SetMapLe`.
- **Preorder structure, strict-to-weak hierarchy, and cone characterizations**: `IsPreorder`
  instances on `Set (ι → α)` / `Set (ι → ℝ)` and `α → Set (ι → ℝ)`, unconditional strict-to-weak
  implications (`SetOrderSpec.le_of_lt`), subset/empty monotonicity, Minkowski cone-sum
  equivalences (`A ⊆ B - K` for upper relations, `B ⊆ A + K` for lower relations), and
  non-antisymmetry witnesses (`exists_setUpperLe_symm_ne`, `exists_setLowerLe_symm_ne`).

## Main declarations

- `Multiobjective.SetUpperLe`, `Multiobjective.SetUpperLt`, `Multiobjective.SetLowerLe`,
  `Multiobjective.SetLowerLt`.
- `Multiobjective.setScalarMinVal`, `Multiobjective.exists_isMinOn_setScalarMinVal`,
  `Multiobjective.SetScalarMinLe`, `Multiobjective.SetScalarMinLt`.
- `Multiobjective.SetOrderSpec`, `Multiobjective.SetOrderSpec.le`,
  `Multiobjective.SetOrderSpec.lt`, `Multiobjective.SetMapLe`.
- `Multiobjective.instIsPreorderSetOrderSpecLe`, `Multiobjective.SetOrderSpec.le_of_lt`,
  `Multiobjective.setUpperLe_iff_subset_sub`, `Multiobjective.setUpperLt_iff_subset_sub`,
  `Multiobjective.setLowerLe_iff_subset_add`, `Multiobjective.setLowerLt_iff_subset_add`,
  `Multiobjective.SetUpperLt.irrefl_of_isCompact`, `Multiobjective.SetLowerLt.irrefl_of_isCompact`,
  `Multiobjective.exists_isMinOn_setScalarMin_iff_of_isCompact`,
  `Multiobjective.exists_setUpperLe_symm_ne`, `Multiobjective.exists_setLowerLe_symm_ne`.
-/

@[expose] public section

open scoped Pointwise

namespace Multiobjective

/-! ### Kuroiwa–Eichfelder upper, lower, and scalar-minimum set relations -/

section SetRelations

/-- Kuroiwa–Eichfelder upper-type set relation `A ≼^u B` on `Set (ι → α)`: every `a ∈ A` is
bounded above by some `b ∈ B`. -/
def SetUpperLe {ι α : Type*} [LE α] (A B : Set (ι → α)) : Prop := ∀ a ∈ A, ∃ b ∈ B, a ≤ b

/-- Definitional equality for `Multiobjective.SetUpperLe`. -/
theorem setUpperLe_def {ι α : Type*} [LE α] (A B : Set (ι → α)) :
    SetUpperLe A B = (∀ a ∈ A, ∃ b ∈ B, a ≤ b) := rfl

/-- Quantifier characterization of `SetUpperLe`. -/
@[grind =] theorem setUpperLe_iff {ι α : Type*} [LE α] {A B : Set (ι → α)} :
    SetUpperLe A B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := Iff.rfl

/-- Image-set characterization of `SetUpperLe`. -/
theorem setUpperLe_image_iff {U V ι α : Type*} [LE α] {S : Set U} {T : Set V}
    {J₁ : U → ι → α} {J₂ : V → ι → α} :
    SetUpperLe (J₁ '' S) (J₂ '' T) ↔ ∀ u ∈ S, ∃ v ∈ T, J₁ u ≤ J₂ v := by
  simp only [setUpperLe_iff, Set.forall_mem_image, Set.exists_mem_image]

/-- Strict Kuroiwa–Eichfelder upper-type set relation `A ≺^u B` on `Set (ι → α)`: every `a ∈ A` is
strongly dominated (`StronglyDominates a b`) by some `b ∈ B`. -/
def SetUpperLt {ι α : Type*} [LT α] (A B : Set (ι → α)) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, StronglyDominates a b

/-- Definitional equality for `Multiobjective.SetUpperLt`. -/
theorem setUpperLt_def {ι α : Type*} [LT α] (A B : Set (ι → α)) :
    SetUpperLt A B = (∀ a ∈ A, ∃ b ∈ B, StronglyDominates a b) := rfl

/-- Quantifier characterization of `SetUpperLt`. -/
@[grind =] theorem setUpperLt_iff {ι α : Type*} [LT α] {A B : Set (ι → α)} :
    SetUpperLt A B ↔ ∀ a ∈ A, ∃ b ∈ B, StronglyDominates a b := Iff.rfl

/-- Image-set characterization of `SetUpperLt`. -/
theorem setUpperLt_image_iff {U V ι α : Type*} [LT α] {S : Set U} {T : Set V}
    {J₁ : U → ι → α} {J₂ : V → ι → α} :
    SetUpperLt (J₁ '' S) (J₂ '' T) ↔ ∀ u ∈ S, ∃ v ∈ T, StronglyDominates (J₁ u) (J₂ v) := by
  simp only [setUpperLt_iff, Set.forall_mem_image, Set.exists_mem_image]

/-- Kuroiwa–Eichfelder lower-type set relation `A ≼^l B` on `Set (ι → α)`: every `b ∈ B` admits
some `a ∈ A` with `a ≤ b`. -/
def SetLowerLe {ι α : Type*} [LE α] (A B : Set (ι → α)) : Prop := ∀ b ∈ B, ∃ a ∈ A, a ≤ b

/-- Definitional equality for `Multiobjective.SetLowerLe`. -/
theorem setLowerLe_def {ι α : Type*} [LE α] (A B : Set (ι → α)) :
    SetLowerLe A B = (∀ b ∈ B, ∃ a ∈ A, a ≤ b) := rfl

/-- Quantifier characterization of `SetLowerLe`. -/
@[grind =] theorem setLowerLe_iff {ι α : Type*} [LE α] {A B : Set (ι → α)} :
    SetLowerLe A B ↔ ∀ b ∈ B, ∃ a ∈ A, a ≤ b := Iff.rfl

/-- Image-set characterization of `SetLowerLe`. -/
theorem setLowerLe_image_iff {U V ι α : Type*} [LE α] {S : Set U} {T : Set V}
    {J₁ : U → ι → α} {J₂ : V → ι → α} :
    SetLowerLe (J₁ '' S) (J₂ '' T) ↔ ∀ v ∈ T, ∃ u ∈ S, J₁ u ≤ J₂ v := by
  simp only [setLowerLe_iff, Set.forall_mem_image, Set.exists_mem_image]

/-- Strict Kuroiwa–Eichfelder lower-type set relation `A ≺^l B` on `Set (ι → α)`: every `b ∈ B`
admits some `a ∈ A` with `StronglyDominates a b`. -/
def SetLowerLt {ι α : Type*} [LT α] (A B : Set (ι → α)) : Prop :=
  ∀ b ∈ B, ∃ a ∈ A, StronglyDominates a b

/-- Definitional equality for `Multiobjective.SetLowerLt`. -/
theorem setLowerLt_def {ι α : Type*} [LT α] (A B : Set (ι → α)) :
    SetLowerLt A B = (∀ b ∈ B, ∃ a ∈ A, StronglyDominates a b) := rfl

/-- Quantifier characterization of `SetLowerLt`. -/
@[grind =] theorem setLowerLt_iff {ι α : Type*} [LT α] {A B : Set (ι → α)} :
    SetLowerLt A B ↔ ∀ b ∈ B, ∃ a ∈ A, StronglyDominates a b := Iff.rfl

/-- Image-set characterization of `SetLowerLt`. -/
theorem setLowerLt_image_iff {U V ι α : Type*} [LT α] {S : Set U} {T : Set V}
    {J₁ : U → ι → α} {J₂ : V → ι → α} :
    SetLowerLt (J₁ '' S) (J₂ '' T) ↔ ∀ v ∈ T, ∃ u ∈ S, StronglyDominates (J₁ u) (J₂ v) := by
  simp only [setLowerLt_iff, Set.forall_mem_image, Set.exists_mem_image]

end SetRelations

section ScalarMin

variable {ι : Type*} [Fintype ι]

/-- Extended-real weighted scalar-minimum value `⨅ a ∈ A, (weightedObj w id a : EReal)` of a set
`A : Set (ι → ℝ)`, evaluating to `⊤` (`+∞`) when `A = ∅`. -/
noncomputable def setScalarMinVal (w : ι → ℝ) (A : Set (ι → ℝ)) : EReal :=
  ⨅ a ∈ A, (weightedObj w id a : EReal)

/-- Definitional equality for `Multiobjective.setScalarMinVal`. -/
theorem setScalarMinVal_def (w : ι → ℝ) (A : Set (ι → ℝ)) :
    setScalarMinVal w A = ⨅ a ∈ A, (weightedObj w id a : EReal) := rfl

/-- Infimum representation of `setScalarMinVal`. -/
@[grind =] theorem setScalarMinVal_apply (w : ι → ℝ) (A : Set (ι → ℝ)) :
    setScalarMinVal w A = ⨅ a ∈ A, (weightedObj w id a : EReal) := rfl

/-- Over the empty set, `setScalarMinVal w ∅` equals `⊤` (`+∞`). -/
@[simp, grind =] theorem setScalarMinVal_empty (w : ι → ℝ) :
    setScalarMinVal w (∅ : Set (ι → ℝ)) = ⊤ := by
  simp only [setScalarMinVal_def, Set.mem_empty_iff_false, iInf_false, iInf_top]

/-- Over a singleton `{a}`, `setScalarMinVal w {a}` equals `(weightedObj w id a : EReal)`. -/
@[simp, grind =] theorem setScalarMinVal_singleton (w : ι → ℝ) (a : ι → ℝ) :
    setScalarMinVal w {a} = (weightedObj w id a : EReal) := by
  simp only [setScalarMinVal_def, iInf_singleton]

/-- Over an image set `J '' S`, `setScalarMinVal w (J '' S)` equals the infimum of `weightedObj w J`
over `S`. -/
theorem setScalarMinVal_image {U : Type*} (w : ι → ℝ) (J : U → ι → ℝ) (S : Set U) :
    setScalarMinVal w (J '' S) = ⨅ u ∈ S, (weightedObj w J u : EReal) := by
  simp only [setScalarMinVal_def, iInf_image, weightedObj_apply, id_eq]

/-- Pointwise upper bound `setScalarMinVal w A ≤ (weightedObj w id a : EReal)` for `a ∈ A`. -/
theorem setScalarMinVal_le_of_mem {w : ι → ℝ} {A : Set (ι → ℝ)} {a : ι → ℝ} (ha : a ∈ A) :
    setScalarMinVal w A ≤ (weightedObj w id a : EReal) :=
  biInf_le (fun x ↦ (weightedObj w id x : EReal)) ha

/-- Universal lower-bound characterization `c ≤ setScalarMinVal w A`. -/
theorem le_setScalarMinVal_iff {w : ι → ℝ} {A : Set (ι → ℝ)} {c : EReal} :
    c ≤ setScalarMinVal w A ↔ ∀ a ∈ A, c ≤ (weightedObj w id a : EReal) := le_iInf₂_iff

/-- Existential strict upper-bound characterization `setScalarMinVal w A < c`. -/
theorem setScalarMinVal_lt_iff {w : ι → ℝ} {A : Set (ι → ℝ)} {c : EReal} :
    setScalarMinVal w A < c ↔ ∃ a ∈ A, (weightedObj w id a : EReal) < c := by
  simp only [setScalarMinVal_def, iInf_lt_iff, exists_prop]

/-- If `a ∈ A` minimizes `weightedObj w id` on `A`, then `setScalarMinVal w A` equals its coerced
scalar value. -/
theorem setScalarMinVal_eq_of_isMinOn {w : ι → ℝ} {A : Set (ι → ℝ)} {a : ι → ℝ} (ha : a ∈ A)
    (hmin : IsMinOn (weightedObj w id) A a) :
    setScalarMinVal w A = (weightedObj w id a : EReal) :=
  le_antisymm (setScalarMinVal_le_of_mem ha)
    (le_setScalarMinVal_iff.mpr fun _ hb ↦ EReal.coe_le_coe_iff.mpr (hmin hb))

private lemma continuous_weightedObj_id (w : ι → ℝ) :
    Continuous (weightedObj w (id : (ι → ℝ) → ι → ℝ)) := by
  have hfun : weightedObj w (id : (ι → ℝ) → ι → ℝ) = fun a ↦ ∑ i, w i * a i :=
    funext fun a ↦ weightedObj_apply w id a
  rw [hfun]
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- On any nonempty compact set `A : Set (ι → ℝ)`, `weightedObj w id` attains its minimum on `A`
and `setScalarMinVal w A` equals that attained minimum value. -/
theorem exists_isMinOn_setScalarMinVal (w : ι → ℝ) {A : Set (ι → ℝ)} (hA : IsCompact A)
    (hne : A.Nonempty) :
    ∃ a ∈ A, IsMinOn (weightedObj w id) A a ∧
      setScalarMinVal w A = (weightedObj w id a : EReal) := by
  obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn hne (continuous_weightedObj_id w).continuousOn
  exact ⟨a, ha, hmin, setScalarMinVal_eq_of_isMinOn ha hmin⟩

/-- Weighted scalar-minimum set preorder `A ≼^{w,min} B` on `Set (ι → ℝ)`, defined by
`setScalarMinVal w A ≤ setScalarMinVal w B` in `EReal`. -/
def SetScalarMinLe (w : ι → ℝ) (A B : Set (ι → ℝ)) : Prop :=
  setScalarMinVal w A ≤ setScalarMinVal w B

/-- Definitional equality for `Multiobjective.SetScalarMinLe`. -/
theorem setScalarMinLe_def (w : ι → ℝ) (A B : Set (ι → ℝ)) :
    SetScalarMinLe w A B = (setScalarMinVal w A ≤ setScalarMinVal w B) := rfl

/-- Characterization of `SetScalarMinLe` via `setScalarMinVal`. -/
@[simp, grind =] theorem setScalarMinLe_iff {w : ι → ℝ} {A B : Set (ι → ℝ)} :
    SetScalarMinLe w A B ↔ setScalarMinVal w A ≤ setScalarMinVal w B := Iff.rfl

/-- Strict weighted scalar-minimum set relation `A ≺^{w,min} B` on `Set (ι → ℝ)`, defined by
`setScalarMinVal w A < setScalarMinVal w B` in `EReal`. -/
def SetScalarMinLt (w : ι → ℝ) (A B : Set (ι → ℝ)) : Prop :=
  setScalarMinVal w A < setScalarMinVal w B

/-- Definitional equality for `Multiobjective.SetScalarMinLt`. -/
theorem setScalarMinLt_def (w : ι → ℝ) (A B : Set (ι → ℝ)) :
    SetScalarMinLt w A B = (setScalarMinVal w A < setScalarMinVal w B) := rfl

/-- Characterization of `SetScalarMinLt` via `setScalarMinVal`. -/
@[simp, grind =] theorem setScalarMinLt_iff {w : ι → ℝ} {A B : Set (ι → ℝ)} :
    SetScalarMinLt w A B ↔ setScalarMinVal w A < setScalarMinVal w B := Iff.rfl

end ScalarMin

/-! ### Unified set-order specifier and scenario-wise dominance of set-valued maps -/

/-- Unified set-order specifier indexing the Kuroiwa–Eichfelder upper, lower, and weighted
scalar-minimum set relations on `Set (ι → ℝ)`. -/
inductive SetOrderSpec (ι : Type*) : Type _
  /-- Upper-type set comparison (`SetUpperLe`, `SetUpperLt`). -/
  | upper : SetOrderSpec ι
  /-- Lower-type set comparison (`SetLowerLe`, `SetLowerLt`). -/
  | lower : SetOrderSpec ι
  /-- Weighted scalar-minimum set comparison (`SetScalarMinLe w`, `SetScalarMinLt w`). -/
  | scalarMin (w : ι → ℝ) : SetOrderSpec ι

section SetOrderSpecDispatch

variable {ι : Type*} [Fintype ι]

/-- Non-strict set comparison `A ≼^s B` dispatched by `s : SetOrderSpec ι`. -/
def SetOrderSpec.le (s : SetOrderSpec ι) (A B : Set (ι → ℝ)) : Prop :=
  match s with
  | .upper => SetUpperLe A B
  | .lower => SetLowerLe A B
  | .scalarMin w => SetScalarMinLe w A B

/-- Definitional equality for `Multiobjective.SetOrderSpec.le`. -/
theorem SetOrderSpec.le_def (s : SetOrderSpec ι) (A B : Set (ι → ℝ)) :
    s.le A B =
      match s with
      | .upper => SetUpperLe A B
      | .lower => SetLowerLe A B
      | .scalarMin w => SetScalarMinLe w A B := rfl

/-- Evaluation of `SetOrderSpec.le` at `.upper`. -/
@[simp, grind =] theorem SetOrderSpec.le_upper (A B : Set (ι → ℝ)) :
    (SetOrderSpec.upper : SetOrderSpec ι).le A B ↔ SetUpperLe A B := Iff.rfl

/-- Evaluation of `SetOrderSpec.le` at `.lower`. -/
@[simp, grind =] theorem SetOrderSpec.le_lower (A B : Set (ι → ℝ)) :
    (SetOrderSpec.lower : SetOrderSpec ι).le A B ↔ SetLowerLe A B := Iff.rfl

/-- Evaluation of `SetOrderSpec.le` at `.scalarMin w`. -/
@[simp, grind =] theorem SetOrderSpec.le_scalarMin (w : ι → ℝ) (A B : Set (ι → ℝ)) :
    (SetOrderSpec.scalarMin w).le A B ↔ SetScalarMinLe w A B := Iff.rfl

/-- Strict set comparison `A ≺^s B` dispatched by `s : SetOrderSpec ι`. -/
def SetOrderSpec.lt (s : SetOrderSpec ι) (A B : Set (ι → ℝ)) : Prop :=
  match s with
  | .upper => SetUpperLt A B
  | .lower => SetLowerLt A B
  | .scalarMin w => SetScalarMinLt w A B

/-- Definitional equality for `Multiobjective.SetOrderSpec.lt`. -/
theorem SetOrderSpec.lt_def (s : SetOrderSpec ι) (A B : Set (ι → ℝ)) :
    s.lt A B =
      match s with
      | .upper => SetUpperLt A B
      | .lower => SetLowerLt A B
      | .scalarMin w => SetScalarMinLt w A B := rfl

/-- Evaluation of `SetOrderSpec.lt` at `.upper`. -/
@[simp, grind =] theorem SetOrderSpec.lt_upper (A B : Set (ι → ℝ)) :
    (SetOrderSpec.upper : SetOrderSpec ι).lt A B ↔ SetUpperLt A B := Iff.rfl

/-- Evaluation of `SetOrderSpec.lt` at `.lower`. -/
@[simp, grind =] theorem SetOrderSpec.lt_lower (A B : Set (ι → ℝ)) :
    (SetOrderSpec.lower : SetOrderSpec ι).lt A B ↔ SetLowerLt A B := Iff.rfl

/-- Evaluation of `SetOrderSpec.lt` at `.scalarMin w`. -/
@[simp, grind =] theorem SetOrderSpec.lt_scalarMin (w : ι → ℝ) (A B : Set (ι → ℝ)) :
    (SetOrderSpec.scalarMin w).lt A B ↔ SetScalarMinLt w A B := Iff.rfl

/-- Pointwise dominance `F ≼^s G` of set-valued maps `F G : α → Set (ι → ℝ)` over a domain
`U : Set α`. -/
def SetMapLe {α : Type*} (s : SetOrderSpec ι) (U : Set α) (F G : α → Set (ι → ℝ)) : Prop :=
  ∀ u ∈ U, s.le (F u) (G u)

/-- Definitional equality for `Multiobjective.SetMapLe`. -/
theorem setMapLe_def {α : Type*} (s : SetOrderSpec ι) (U : Set α) (F G : α → Set (ι → ℝ)) :
    SetMapLe s U F G = (∀ u ∈ U, s.le (F u) (G u)) := rfl

/-- Pointwise characterization of `SetMapLe`. -/
@[simp, grind =] theorem setMapLe_iff {α : Type*} {s : SetOrderSpec ι} {U : Set α}
    {F G : α → Set (ι → ℝ)} : SetMapLe s U F G ↔ ∀ u ∈ U, s.le (F u) (G u) := Iff.rfl

end SetOrderSpecDispatch

/-! ### Preorder axioms, strict-to-weak hierarchy, and Minkowski cone characterizations -/

section PreorderAndHierarchy

section PreorderAlpha

variable {ι α : Type*} [Preorder α]

private lemma stronglyDominates_of_le_of_stronglyDominates {x y z : ι → α} (hxy : x ≤ y)
    (hyz : StronglyDominates y z) : StronglyDominates x z :=
  stronglyDominates_iff.mpr fun i ↦ lt_of_le_of_lt (hxy i) (stronglyDominates_iff.mp hyz i)

private lemma stronglyDominates_of_stronglyDominates_of_le {x y z : ι → α}
    (hxy : StronglyDominates x y) (hyz : y ≤ z) : StronglyDominates x z :=
  stronglyDominates_iff.mpr fun i ↦ lt_of_lt_of_le (stronglyDominates_iff.mp hxy i) (hyz i)

/-- Reflexivity of `SetUpperLe`. -/
theorem setUpperLe_refl (A : Set (ι → α)) : SetUpperLe A A := fun a ha ↦ ⟨a, ha, le_rfl⟩

/-- Transitivity of `SetUpperLe`. -/
theorem SetUpperLe.trans {A B C : Set (ι → α)} (hAB : SetUpperLe A B) (hBC : SetUpperLe B C) :
    SetUpperLe A C := fun a ha ↦ by
  obtain ⟨b, hb, hab⟩ := hAB a ha
  obtain ⟨c, hc, hbc⟩ := hBC b hb
  exact ⟨c, hc, hab.trans hbc⟩

/-- `SetUpperLe` is a preorder on `Set (ι → α)`. -/
instance instIsPreorderSetUpperLe : IsPreorder (Set (ι → α)) SetUpperLe where
  refl := setUpperLe_refl
  trans _ _ _ := SetUpperLe.trans

/-- Transitivity of `SetUpperLt`. -/
theorem SetUpperLt.trans {A B C : Set (ι → α)} (hAB : SetUpperLt A B) (hBC : SetUpperLt B C) :
    SetUpperLt A C := fun a ha ↦ by
  obtain ⟨b, hb, hab⟩ := hAB a ha
  obtain ⟨c, hc, hbc⟩ := hBC b hb
  exact ⟨c, hc, hab.trans hbc⟩

/-- Mixed transitivity `SetUpperLt A B → SetUpperLe B C → SetUpperLt A C`. -/
theorem SetUpperLt.trans_le {A B C : Set (ι → α)} (hAB : SetUpperLt A B) (hBC : SetUpperLe B C) :
    SetUpperLt A C := fun a ha ↦ by
  obtain ⟨b, hb, hab⟩ := hAB a ha
  obtain ⟨c, hc, hbc⟩ := hBC b hb
  exact ⟨c, hc, stronglyDominates_of_stronglyDominates_of_le hab hbc⟩

/-- Mixed transitivity `SetUpperLe A B → SetUpperLt B C → SetUpperLt A C`. -/
theorem SetUpperLe.trans_lt {A B C : Set (ι → α)} (hAB : SetUpperLe A B) (hBC : SetUpperLt B C) :
    SetUpperLt A C := fun a ha ↦ by
  obtain ⟨b, hb, hab⟩ := hAB a ha
  obtain ⟨c, hc, hbc⟩ := hBC b hb
  exact ⟨c, hc, stronglyDominates_of_le_of_stronglyDominates hab hbc⟩

/-- Reflexivity of `SetLowerLe`. -/
theorem setLowerLe_refl (A : Set (ι → α)) : SetLowerLe A A := fun a ha ↦ ⟨a, ha, le_rfl⟩

/-- Transitivity of `SetLowerLe`. -/
theorem SetLowerLe.trans {A B C : Set (ι → α)} (hAB : SetLowerLe A B) (hBC : SetLowerLe B C) :
    SetLowerLe A C := fun c hc ↦ by
  obtain ⟨b, hb, hbc⟩ := hBC c hc
  obtain ⟨a, ha, hab⟩ := hAB b hb
  exact ⟨a, ha, hab.trans hbc⟩

/-- `SetLowerLe` is a preorder on `Set (ι → α)`. -/
instance instIsPreorderSetLowerLe : IsPreorder (Set (ι → α)) SetLowerLe where
  refl := setLowerLe_refl
  trans _ _ _ := SetLowerLe.trans

/-- Transitivity of `SetLowerLt`. -/
theorem SetLowerLt.trans {A B C : Set (ι → α)} (hAB : SetLowerLt A B) (hBC : SetLowerLt B C) :
    SetLowerLt A C := fun c hc ↦ by
  obtain ⟨b, hb, hbc⟩ := hBC c hc
  obtain ⟨a, ha, hab⟩ := hAB b hb
  exact ⟨a, ha, hab.trans hbc⟩

/-- Mixed transitivity `SetLowerLt A B → SetLowerLe B C → SetLowerLt A C`. -/
theorem SetLowerLt.trans_le {A B C : Set (ι → α)} (hAB : SetLowerLt A B) (hBC : SetLowerLe B C) :
    SetLowerLt A C := fun c hc ↦ by
  obtain ⟨b, hb, hbc⟩ := hBC c hc
  obtain ⟨a, ha, hab⟩ := hAB b hb
  exact ⟨a, ha, stronglyDominates_of_stronglyDominates_of_le hab hbc⟩

/-- Mixed transitivity `SetLowerLe A B → SetLowerLt B C → SetLowerLt A C`. -/
theorem SetLowerLe.trans_lt {A B C : Set (ι → α)} (hAB : SetLowerLe A B) (hBC : SetLowerLt B C) :
    SetLowerLt A C := fun c hc ↦ by
  obtain ⟨b, hb, hbc⟩ := hBC c hc
  obtain ⟨a, ha, hab⟩ := hAB b hb
  exact ⟨a, ha, stronglyDominates_of_le_of_stronglyDominates hab hbc⟩

/-- Strict upper-type dominance `SetUpperLt A B` implies `SetUpperLe A B`. -/
theorem SetUpperLt.setUpperLe {A B : Set (ι → α)} (h : SetUpperLt A B) : SetUpperLe A B :=
  fun a ha ↦ let ⟨b, hb, hdom⟩ := h a ha; ⟨b, hb, hdom.le⟩

/-- Strict lower-type dominance `SetLowerLt A B` implies `SetLowerLe A B`. -/
theorem SetLowerLt.setLowerLe {A B : Set (ι → α)} (h : SetLowerLt A B) : SetLowerLe A B :=
  fun b hb ↦ let ⟨a, ha, hdom⟩ := h b hb; ⟨a, ha, hdom.le⟩

/-- Subset inclusion `A ⊆ B` implies `SetUpperLe A B`. -/
theorem setUpperLe_of_subset {A B : Set (ι → α)} (h : A ⊆ B) : SetUpperLe A B :=
  fun a ha ↦ ⟨a, h ha, le_rfl⟩

/-- Reverse subset inclusion `B ⊆ A` implies `SetLowerLe A B`. -/
theorem setLowerLe_of_subset {A B : Set (ι → α)} (h : B ⊆ A) : SetLowerLe A B :=
  fun b hb ↦ ⟨b, h hb, le_rfl⟩

end PreorderAlpha

section Boundary

/-- The empty set satisfies `SetUpperLe ∅ B` for every `B`. -/
@[simp] theorem setUpperLe_empty_left {ι α : Type*} [LE α] (B : Set (ι → α)) : SetUpperLe ∅ B :=
  fun _ ha ↦ False.elim ha

/-- The empty set satisfies `SetUpperLt ∅ B` for every `B`. -/
@[simp] theorem setUpperLt_empty_left {ι α : Type*} [LT α] (B : Set (ι → α)) : SetUpperLt ∅ B :=
  fun _ ha ↦ False.elim ha

/-- `SetUpperLe A ∅` holds if and only if `A = ∅`. -/
@[simp, grind =] theorem setUpperLe_empty_right_iff {ι α : Type*} [LE α] {A : Set (ι → α)} :
    SetUpperLe A ∅ ↔ A = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_, ?_⟩
  · obtain ⟨_, hb, _⟩ := h a ha; exact hb
  · rintro rfl; exact setUpperLe_empty_left ∅

/-- `SetUpperLt A ∅` holds if and only if `A = ∅`. -/
@[simp, grind =] theorem setUpperLt_empty_right_iff {ι α : Type*} [LT α] {A : Set (ι → α)} :
    SetUpperLt A ∅ ↔ A = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_, ?_⟩
  · obtain ⟨_, hb, _⟩ := h a ha; exact hb
  · rintro rfl; exact setUpperLt_empty_left ∅

/-- Every set `A` satisfies `SetLowerLe A ∅`. -/
@[simp] theorem setLowerLe_empty_right {ι α : Type*} [LE α] (A : Set (ι → α)) : SetLowerLe A ∅ :=
  fun _ hb ↦ False.elim hb

/-- Every set `A` satisfies `SetLowerLt A ∅`. -/
@[simp] theorem setLowerLt_empty_right {ι α : Type*} [LT α] (A : Set (ι → α)) : SetLowerLt A ∅ :=
  fun _ hb ↦ False.elim hb

/-- `SetLowerLe ∅ B` holds if and only if `B = ∅`. -/
@[simp, grind =] theorem setLowerLe_empty_left_iff {ι α : Type*} [LE α] {B : Set (ι → α)} :
    SetLowerLe ∅ B ↔ B = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_, ?_⟩
  · obtain ⟨_, ha, _⟩ := h b hb; exact ha
  · rintro rfl; exact setLowerLe_empty_right ∅

/-- `SetLowerLt ∅ B` holds if and only if `B = ∅`. -/
@[simp, grind =] theorem setLowerLt_empty_left_iff {ι α : Type*} [LT α] {B : Set (ι → α)} :
    SetLowerLt ∅ B ↔ B = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_, ?_⟩
  · obtain ⟨_, ha, _⟩ := h b hb; exact ha
  · rintro rfl; exact setLowerLt_empty_right ∅

end Boundary

section CompactIrreflexivity

/-- Irreflexivity of `SetUpperLt` on any nonempty compact subset `A : Set (ι → ℝ)` when `ι` is
nonempty. -/
theorem SetUpperLt.irrefl_of_isCompact {ι : Type*} [Nonempty ι] {A : Set (ι → ℝ)}
    (hA : IsCompact A) (hne : A.Nonempty) : ¬ SetUpperLt A A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨aMax, haMax, hmax⟩ := hA.exists_isMaxOn hne (continuous_apply i₀).continuousOn
  intro hlt
  obtain ⟨b, hb, hdom⟩ := hlt aMax haMax
  exact not_lt_of_ge (hmax hb) (stronglyDominates_iff.mp hdom i₀)

/-- Irreflexivity of `SetLowerLt` on any nonempty compact subset `A : Set (ι → ℝ)` when `ι` is
nonempty. -/
theorem SetLowerLt.irrefl_of_isCompact {ι : Type*} [Nonempty ι] {A : Set (ι → ℝ)}
    (hA : IsCompact A) (hne : A.Nonempty) : ¬ SetLowerLt A A := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨aMin, haMin, hmin⟩ := hA.exists_isMinOn hne (continuous_apply i₀).continuousOn
  intro hlt
  obtain ⟨a, ha, hdom⟩ := hlt aMin haMin
  exact not_lt_of_ge (hmin ha) (stronglyDominates_iff.mp hdom i₀)

end CompactIrreflexivity

section ScalarMinAndUnifiedPreorder

variable {ι : Type*} [Fintype ι]

/-- Reflexivity of `SetScalarMinLe w`. -/
theorem setScalarMinLe_refl (w : ι → ℝ) (A : Set (ι → ℝ)) : SetScalarMinLe w A A := le_rfl

/-- Transitivity of `SetScalarMinLe w`. -/
theorem SetScalarMinLe.trans {w : ι → ℝ} {A B C : Set (ι → ℝ)} (hAB : SetScalarMinLe w A B)
    (hBC : SetScalarMinLe w B C) : SetScalarMinLe w A C := le_trans hAB hBC

/-- `SetScalarMinLe w` is a preorder on `Set (ι → ℝ)`. -/
instance instIsPreorderSetScalarMinLe (w : ι → ℝ) :
    IsPreorder (Set (ι → ℝ)) (SetScalarMinLe w) where
  refl := setScalarMinLe_refl w
  trans _ _ _ := SetScalarMinLe.trans

/-- Transitivity of `SetScalarMinLt w`. -/
theorem SetScalarMinLt.trans {w : ι → ℝ} {A B C : Set (ι → ℝ)} (hAB : SetScalarMinLt w A B)
    (hBC : SetScalarMinLt w B C) : SetScalarMinLt w A C := lt_trans hAB hBC

/-- Mixed transitivity `SetScalarMinLt w A B → SetScalarMinLe w B C → SetScalarMinLt w A C`. -/
theorem SetScalarMinLt.trans_le {w : ι → ℝ} {A B C : Set (ι → ℝ)} (hAB : SetScalarMinLt w A B)
    (hBC : SetScalarMinLe w B C) : SetScalarMinLt w A C := lt_of_lt_of_le hAB hBC

/-- Mixed transitivity `SetScalarMinLe w A B → SetScalarMinLt w B C → SetScalarMinLt w A C`. -/
theorem SetScalarMinLe.trans_lt {w : ι → ℝ} {A B C : Set (ι → ℝ)} (hAB : SetScalarMinLe w A B)
    (hBC : SetScalarMinLt w B C) : SetScalarMinLt w A C := lt_of_le_of_lt hAB hBC

/-- Irreflexivity of `SetScalarMinLt w`. -/
theorem SetScalarMinLt.irrefl (w : ι → ℝ) (A : Set (ι → ℝ)) : ¬ SetScalarMinLt w A A :=
  lt_irrefl (setScalarMinVal w A)

/-- Strict scalar-minimum dominance `SetScalarMinLt w A B` implies `SetScalarMinLe w A B`. -/
theorem SetScalarMinLt.setScalarMinLe {w : ι → ℝ} {A B : Set (ι → ℝ)}
    (h : SetScalarMinLt w A B) : SetScalarMinLe w A B := h.le

/-- Antitonicity of `setScalarMinVal w`: enlarging `A ⊆ B` decreases (or preserves) the minimum. -/
theorem setScalarMinVal_anti (w : ι → ℝ) {A B : Set (ι → ℝ)} (hAB : A ⊆ B) :
    setScalarMinVal w B ≤ setScalarMinVal w A := biInf_mono hAB

/-- Reverse subset inclusion `B ⊆ A` implies `SetScalarMinLe w A B`. -/
theorem setScalarMinLe_of_subset (w : ι → ℝ) {A B : Set (ι → ℝ)} (hBA : B ⊆ A) :
    SetScalarMinLe w A B := setScalarMinVal_anti w hBA

/-- Two-set minimizer characterization of `SetScalarMinLe`: if `a ∈ A` and `b ∈ B` minimize
`weightedObj w id` on `A` and `B`, then `SetScalarMinLe w A B` holds iff
`weightedObj w id a ≤ weightedObj w id b`. -/
theorem setScalarMinLe_iff_weightedObj_of_isMinOn {w : ι → ℝ} {A B : Set (ι → ℝ)} {a b : ι → ℝ}
    (ha : a ∈ A) (haMin : IsMinOn (weightedObj w id) A a)
    (hb : b ∈ B) (hbMin : IsMinOn (weightedObj w id) B b) :
    SetScalarMinLe w A B ↔ weightedObj w id a ≤ weightedObj w id b := by
  simp only [setScalarMinLe_iff, setScalarMinVal_eq_of_isMinOn ha haMin,
    setScalarMinVal_eq_of_isMinOn hb hbMin, EReal.coe_le_coe_iff]

/-- Two-set minimizer characterization of `SetScalarMinLt`: if `a ∈ A` and `b ∈ B` minimize
`weightedObj w id` on `A` and `B`, then `SetScalarMinLt w A B` holds iff
`weightedObj w id a < weightedObj w id b`. -/
theorem setScalarMinLt_iff_weightedObj_of_isMinOn {w : ι → ℝ} {A B : Set (ι → ℝ)} {a b : ι → ℝ}
    (ha : a ∈ A) (haMin : IsMinOn (weightedObj w id) A a)
    (hb : b ∈ B) (hbMin : IsMinOn (weightedObj w id) B b) :
    SetScalarMinLt w A B ↔ weightedObj w id a < weightedObj w id b := by
  simp only [setScalarMinLt_iff, setScalarMinVal_eq_of_isMinOn ha haMin,
    setScalarMinVal_eq_of_isMinOn hb hbMin, EReal.coe_lt_coe_iff]

/-- Two-set compact attainment characterization for `SetScalarMinLe` and `SetScalarMinLt`: when
`A` and `B` are nonempty and compact in `ι → ℝ`, there exist minimizers `a ∈ A` and `b ∈ B` of
`weightedObj w id` such that `SetScalarMinLe w A B` and `SetScalarMinLt w A B` hold iff
`weightedObj w id a ≤ weightedObj w id b` and `weightedObj w id a < weightedObj w id b`,
respectively. -/
theorem exists_isMinOn_setScalarMin_iff_of_isCompact (w : ι → ℝ) {A B : Set (ι → ℝ)}
    (hA : IsCompact A) (hneA : A.Nonempty) (hB : IsCompact B) (hneB : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B, IsMinOn (weightedObj w id) A a ∧ IsMinOn (weightedObj w id) B b ∧
      (SetScalarMinLe w A B ↔ weightedObj w id a ≤ weightedObj w id b) ∧
      (SetScalarMinLt w A B ↔ weightedObj w id a < weightedObj w id b) := by
  obtain ⟨a, ha, haMin, -⟩ := exists_isMinOn_setScalarMinVal w hA hneA
  obtain ⟨b, hb, hbMin, -⟩ := exists_isMinOn_setScalarMinVal w hB hneB
  exact ⟨a, ha, b, hb, haMin, hbMin,
    setScalarMinLe_iff_weightedObj_of_isMinOn ha haMin hb hbMin,
    setScalarMinLt_iff_weightedObj_of_isMinOn ha haMin hb hbMin⟩

/-- Reflexivity of `s.le` for every `s : SetOrderSpec ι`. -/
theorem SetOrderSpec.le_refl (s : SetOrderSpec ι) (A : Set (ι → ℝ)) : s.le A A := by
  cases s with
  | upper => exact setUpperLe_refl A
  | lower => exact setLowerLe_refl A
  | scalarMin w => exact setScalarMinLe_refl w A

/-- Transitivity of `s.le` for every `s : SetOrderSpec ι`. -/
theorem SetOrderSpec.le_trans {s : SetOrderSpec ι} {A B C : Set (ι → ℝ)} (hAB : s.le A B)
    (hBC : s.le B C) : s.le A C := by
  cases s with
  | upper => exact hAB.trans hBC
  | lower => exact hAB.trans hBC
  | scalarMin w => exact hAB.trans hBC

/-- Transitivity of `s.lt` for every `s : SetOrderSpec ι`. -/
theorem SetOrderSpec.lt_trans {s : SetOrderSpec ι} {A B C : Set (ι → ℝ)} (hAB : s.lt A B)
    (hBC : s.lt B C) : s.lt A C := by
  cases s with
  | upper => exact hAB.trans hBC
  | lower => exact hAB.trans hBC
  | scalarMin w => exact hAB.trans hBC

/-- Mixed transitivity `s.lt A B → s.le B C → s.lt A C` for every `s : SetOrderSpec ι`. -/
theorem SetOrderSpec.lt_of_lt_of_le {s : SetOrderSpec ι} {A B C : Set (ι → ℝ)} (hAB : s.lt A B)
    (hBC : s.le B C) : s.lt A C := by
  cases s with
  | upper => exact hAB.trans_le hBC
  | lower => exact hAB.trans_le hBC
  | scalarMin w => exact hAB.trans_le hBC

/-- Mixed transitivity `s.le A B → s.lt B C → s.lt A C` for every `s : SetOrderSpec ι`. -/
theorem SetOrderSpec.lt_of_le_of_lt {s : SetOrderSpec ι} {A B C : Set (ι → ℝ)} (hAB : s.le A B)
    (hBC : s.lt B C) : s.lt A C := by
  cases s with
  | upper => exact hAB.trans_lt hBC
  | lower => exact hAB.trans_lt hBC
  | scalarMin w => exact hAB.trans_lt hBC

/-- Every set relation `s.le` (`s : SetOrderSpec ι`) is a preorder on `Set (ι → ℝ)`. -/
instance instIsPreorderSetOrderSpecLe (s : SetOrderSpec ι) :
    IsPreorder (Set (ι → ℝ)) s.le where
  refl := s.le_refl
  trans _ _ _ := s.le_trans

/-- Unconditional strict-to-weak implication `s.lt A B → s.le A B` for `s : SetOrderSpec ι`. -/
theorem SetOrderSpec.le_of_lt {s : SetOrderSpec ι} {A B : Set (ι → ℝ)} (h : s.lt A B) :
    s.le A B := by
  cases s with
  | upper => exact h.setUpperLe
  | lower => exact h.setLowerLe
  | scalarMin w => exact h.setScalarMinLe

/-- Reflexivity of scenario-wise dominance `SetMapLe s U`. -/
theorem setMapLe_refl {α : Type*} (s : SetOrderSpec ι) (U : Set α) (F : α → Set (ι → ℝ)) :
    SetMapLe s U F F := fun u _ ↦ s.le_refl (F u)

/-- Transitivity of scenario-wise dominance `SetMapLe s U`. -/
theorem SetMapLe.trans {α : Type*} {s : SetOrderSpec ι} {U : Set α}
    {F G H : α → Set (ι → ℝ)} (hFG : SetMapLe s U F G) (hGH : SetMapLe s U G H) :
    SetMapLe s U F H := fun u hu ↦ SetOrderSpec.le_trans (hFG u hu) (hGH u hu)

/-- Restriction of `SetMapLe s U₂ F G` to a subdomain `U₁ ⊆ U₂`. -/
theorem SetMapLe.mono_set {α : Type*} {s : SetOrderSpec ι} {U₁ U₂ : Set α}
    {F G : α → Set (ι → ℝ)} (hU : U₁ ⊆ U₂) (hFG : SetMapLe s U₂ F G) : SetMapLe s U₁ F G :=
  fun u hu ↦ hFG u (hU hu)

/-- `SetMapLe s U` is a preorder on `α → Set (ι → ℝ)`. -/
instance instIsPreorderSetMapLe {α : Type*} (s : SetOrderSpec ι) (U : Set α) :
    IsPreorder (α → Set (ι → ℝ)) (SetMapLe s U) where
  refl := setMapLe_refl s U
  trans _ _ _ := SetMapLe.trans

end ScalarMinAndUnifiedPreorder

section MinkowskiCone

/-- Minkowski cone-difference characterization of `SetUpperLe`: `SetUpperLe A B` holds if and only
if `A ⊆ B - {v | 0 ≤ v}`. -/
theorem setUpperLe_iff_subset_sub {ι α : Type*} [AddCommGroup α] [LE α] [AddRightMono α]
    {A B : Set (ι → α)} : SetUpperLe A B ↔ A ⊆ B - {v | 0 ≤ v} := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := h a ha
    exact ⟨b, hb, b - a, fun i ↦ sub_nonneg.mpr (hab i), sub_sub_cancel b a⟩
  · obtain ⟨b, hb, v, hv, rfl⟩ := h ha
    refine ⟨b, hb, fun i ↦ sub_nonneg.mp ?_⟩
    simpa only [Pi.sub_apply, sub_sub_self, Pi.zero_apply] using hv i

/-- Minkowski cone-difference characterization of `SetUpperLt`: `SetUpperLt A B` holds if and only
if `A ⊆ B - {v | StronglyDominates 0 v}`. -/
theorem setUpperLt_iff_subset_sub {ι α : Type*} [AddCommGroup α] [LT α] [AddRightStrictMono α]
    {A B : Set (ι → α)} : SetUpperLt A B ↔ A ⊆ B - {v | StronglyDominates 0 v} := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := h a ha
    refine ⟨b, hb, b - a, stronglyDominates_iff.mpr fun i ↦ ?_, sub_sub_cancel b a⟩
    exact sub_pos.mpr (stronglyDominates_iff.mp hab i)
  · obtain ⟨b, hb, v, hv, rfl⟩ := h ha
    refine ⟨b, hb, stronglyDominates_iff.mpr fun i ↦ sub_pos.mp ?_⟩
    simpa only [Pi.sub_apply, sub_sub_self, Pi.zero_apply] using stronglyDominates_iff.mp hv i

/-- Minkowski cone-sum characterization of `SetLowerLe`: `SetLowerLe A B` holds if and only if
`B ⊆ A + {v | 0 ≤ v}`. -/
theorem setLowerLe_iff_subset_add {ι α : Type*} [AddCommGroup α] [LE α] [AddRightMono α]
    {A B : Set (ι → α)} : SetLowerLe A B ↔ B ⊆ A + {v | 0 ≤ v} := by
  refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨a, ha, hab⟩ := h b hb
    exact ⟨a, ha, b - a, fun i ↦ sub_nonneg.mpr (hab i), add_sub_cancel a b⟩
  · obtain ⟨a, ha, v, hv, rfl⟩ := h hb
    refine ⟨a, ha, fun i ↦ sub_nonneg.mp ?_⟩
    simpa only [Pi.add_apply, add_sub_cancel_left, Pi.zero_apply] using hv i

/-- Minkowski cone-sum characterization of `SetLowerLt`: `SetLowerLt A B` holds if and only if
`B ⊆ A + {v | StronglyDominates 0 v}`. -/
theorem setLowerLt_iff_subset_add {ι α : Type*} [AddCommGroup α] [LT α] [AddRightStrictMono α]
    {A B : Set (ι → α)} : SetLowerLt A B ↔ B ⊆ A + {v | StronglyDominates 0 v} := by
  refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨a, ha, hab⟩ := h b hb
    refine ⟨a, ha, b - a, stronglyDominates_iff.mpr fun i ↦ ?_, add_sub_cancel a b⟩
    exact sub_pos.mpr (stronglyDominates_iff.mp hab i)
  · obtain ⟨a, ha, v, hv, rfl⟩ := h hb
    refine ⟨a, ha, stronglyDominates_iff.mpr fun i ↦ sub_pos.mp ?_⟩
    simpa only [Pi.add_apply, add_sub_cancel_left, Pi.zero_apply] using
      stronglyDominates_iff.mp hv i

/-- Distinct compact sets `A, B : Set (Fin 2 → ℝ)` satisfying `SetUpperLe A B ∧ SetUpperLe B A`,
showing `SetUpperLe` is a genuine preorder rather than a partial order. -/
theorem exists_setUpperLe_symm_ne :
    ∃ A B : Set (Fin 2 → ℝ), A ≠ B ∧ SetUpperLe A B ∧ SetUpperLe B A := by
  refine ⟨{![0, 0], ![1, 1]}, {![1, 1]}, fun h ↦ ?_, ?_, setUpperLe_of_subset (by simp)⟩
  · have hmem : (![0, 0] : Fin 2 → ℝ) ∈ ({![1, 1]} : Set (Fin 2 → ℝ)) := h ▸ by simp
    have h0 := congr_fun (Set.mem_singleton_iff.mp hmem) 0; norm_num at h0
  · rintro a (rfl | rfl)
    · exact ⟨![1, 1], rfl, fun i ↦ by fin_cases i <;> norm_num⟩
    · exact ⟨![1, 1], rfl, le_rfl⟩

/-- Distinct compact sets `A, B : Set (Fin 2 → ℝ)` satisfying `SetLowerLe A B ∧ SetLowerLe B A`,
showing `SetLowerLe` is a genuine preorder rather than a partial order. -/
theorem exists_setLowerLe_symm_ne :
    ∃ A B : Set (Fin 2 → ℝ), A ≠ B ∧ SetLowerLe A B ∧ SetLowerLe B A := by
  refine ⟨{![0, 0]}, {![0, 0], ![1, 1]}, fun h ↦ ?_, ?_, setLowerLe_of_subset (by simp)⟩
  · have hmem : (![1, 1] : Fin 2 → ℝ) ∈ ({![0, 0]} : Set (Fin 2 → ℝ)) := h.symm ▸ by simp
    have h0 := congr_fun (Set.mem_singleton_iff.mp hmem) 0; norm_num at h0
  · rintro b (rfl | rfl)
    · exact ⟨![0, 0], rfl, le_rfl⟩
    · exact ⟨![0, 0], rfl, fun i ↦ by fin_cases i <;> norm_num⟩

end MinkowskiCone

end PreorderAndHierarchy

end Multiobjective
