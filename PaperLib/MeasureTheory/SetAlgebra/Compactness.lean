module

public import PaperLib.MeasureTheory.SetAlgebra.Alternating
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IsLUB

/-!
# Tychonoff Compactness for Decompositions of Set Functions

This module formalizes isomorphism-invariant, finitary, and product-closed properties of set
functions on set algebras `(α, ℬ)` and proves the Tychonoff compactness transfer principles from
finite measurable partition quotients to arbitrary (possibly infinite) set algebras:

- **Invariant, finitary, and closed set-function properties**:
  `MeasureTheory.IsSetFnProperty`, `MeasureTheory.IsFinitarySetFnProperty`, and
  `MeasureTheory.IsClosedSetFnProperty` (with respect to the product topology on `Set α → ℝ`),
  refinement transfer (`exists_finpartition_areSetFnIso_partitionQuotient_of_le`,
  `IsFinitarySetFnProperty.partitionQuotient_of_le`), and closure combinators (`.congr_algebra`,
  `.and`, `.neg`).
- **Compactness transfer for property decompositions**: `MeasureTheory.IsPropDecomposableOn`, the
  two-sided pointwise-bounded compactness theorem
  (`exists_propDecomp_abs_le_iff_forall_partitionQuotient`), the one-sided envelope compactness
  theorem (`isPropDecomposableOn_iff_forall_partitionQuotient`), and uniform `supNormOn` /
  `c`-bounded compactness corollaries.
- **Closedness of standard set-function classes and concrete corollaries**:
  `IsClosedSetFnProperty` for vanishing at `∅`, `MonotoneOn`, `AntitoneOn`, `IsSubmodularOn`,
  `IsSupermodularOn`, `IsModularOn`, nonnegativity/nonpositivity, `IsChargeOn`, `IsNonnegChargeOn`,
  nonpositive charges, increasing/decreasing submodular functions vanishing at `∅`,
  `IsKAlternatingOn`, `IsInfAlternatingOn`, `IsWeaklyKAlternatingOn`, and
  `IsWeaklyInfAlternatingOn`; specialization to `IsSumDecompOn`, `IsDiffDecompOn`, and
  `IsInfAlternatingOn` minus `IsNonnegChargeOn` decompositions, plus a non-degenerate infinite
  witness on `(ℕ, Set.univ)`.

## Main declarations

- `MeasureTheory.IsSetFnProperty`, `MeasureTheory.IsFinitarySetFnProperty`,
  `MeasureTheory.IsClosedSetFnProperty`, `MeasureTheory.IsPropDecomposableOn`.
- `MeasureTheory.exists_finpartition_areSetFnIso_partitionQuotient_of_le`,
  `MeasureTheory.IsFinitarySetFnProperty.partitionQuotient_of_le`.
- `MeasureTheory.exists_propDecomp_abs_le_iff_forall_partitionQuotient`,
  `MeasureTheory.isPropDecomposableOn_iff_forall_partitionQuotient`,
  `MeasureTheory.exists_propDecomp_supNormOn_le_iff_forall_partitionQuotient`,
  `MeasureTheory.exists_propDecomp_supNormOn_le_of_forall_partitionQuotient`.
- `MeasureTheory.isClosedSetFnProperty_empty_eq_zero`,
  `MeasureTheory.isClosedSetFnProperty_monotoneOn`,
  `MeasureTheory.isClosedSetFnProperty_antitoneOn`,
  `MeasureTheory.isClosedSetFnProperty_isSubmodularOn`,
  `MeasureTheory.isClosedSetFnProperty_isSupermodularOn`,
  `MeasureTheory.isClosedSetFnProperty_isModularOn`,
  `MeasureTheory.isClosedSetFnProperty_isChargeOn`,
  `MeasureTheory.isClosedSetFnProperty_isNonnegChargeOn`,
  `MeasureTheory.isClosedSetFnProperty_isNonposChargeOn`,
  `MeasureTheory.isClosedSetFnProperty_monotone_submodular_zero`,
  `MeasureTheory.isClosedSetFnProperty_antitone_submodular_zero`,
  `MeasureTheory.isClosedSetFnProperty_isKAlternatingOn`,
  `MeasureTheory.isClosedSetFnProperty_isInfAlternatingOn`,
  `MeasureTheory.isClosedSetFnProperty_isWeaklyKAlternatingOn`,
  `MeasureTheory.isClosedSetFnProperty_isWeaklyInfAlternatingOn`.
- `MeasureTheory.exists_isCBoundedSumDecompOn_of_forall_partitionQuotient`,
  `MeasureTheory.exists_isCBoundedDiffDecompOn_of_forall_partitionQuotient`,
  `MeasureTheory.exists_isInfAlternatingOn_sub_isNonnegChargeOn_iff`,
  `MeasureTheory.exists_isInfAlternatingOn_sub_isNonnegChargeOn_iff_univ_le`,
  `MeasureTheory.natAltMinusChargeWitness`, `MeasureTheory.natAltMinusChargeWitness_spec`.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open Set Finset Function

namespace MeasureTheory

universe u

/-! ### 1. Invariant, Finitary, and Product-Closed Set-Function Properties -/

/-- A universe-polymorphic predicate `P` on pairs `(ℬ, φ)` is an *isomorphism-invariant set-function
property* if `AreSetFnIso` preserves `P` across set algebras in `Type u`. -/
def IsSetFnProperty (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) : Prop :=
  ∀ ⦃β₁ β₂ : Type u⦄ ⦃ℬ₁ : Set (Set β₁)⦄ ⦃φ₁ : Set β₁ → ℝ⦄
    ⦃ℬ₂ : Set (Set β₂)⦄ ⦃φ₂ : Set β₂ → ℝ⦄,
    IsSetAlgebra ℬ₁ → AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂ → (P ℬ₁ φ₁ ↔ P ℬ₂ φ₂)

/-- Definitional unfolding of `MeasureTheory.IsSetFnProperty`. -/
theorem isSetFnProperty_def (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) :
    IsSetFnProperty P = (∀ ⦃β₁ β₂ : Type u⦄ ⦃ℬ₁ : Set (Set β₁)⦄ ⦃φ₁ : Set β₁ → ℝ⦄
      ⦃ℬ₂ : Set (Set β₂)⦄ ⦃φ₂ : Set β₂ → ℝ⦄,
      IsSetAlgebra ℬ₁ → AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂ → (P ℬ₁ φ₁ ↔ P ℬ₂ φ₂)) := by rfl

/-- Logical characterization of `MeasureTheory.IsSetFnProperty`. -/
theorem isSetFnProperty_iff (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) :
    IsSetFnProperty P ↔ ∀ ⦃β₁ β₂ : Type u⦄ ⦃ℬ₁ : Set (Set β₁)⦄ ⦃φ₁ : Set β₁ → ℝ⦄
      ⦃ℬ₂ : Set (Set β₂)⦄ ⦃φ₂ : Set β₂ → ℝ⦄,
      IsSetAlgebra ℬ₁ → AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂ → (P ℬ₁ φ₁ ↔ P ℬ₂ φ₂) := by
  rw [isSetFnProperty_def]

/-- Every `IsSetFnProperty` depends only on the values of `φ` on the set algebra `ℬ`. -/
theorem IsSetFnProperty.congr {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    (hP : IsSetFnProperty P) {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ)
    {φ₁ φ₂ : Set α → ℝ} (heq : ∀ X ∈ ℬ, φ₁ X = φ₂ X) :
    P ℬ φ₁ ↔ P ℬ φ₂ :=
  hP hℬ ⟨Equiv.refl α, fun _ ↦ by simp, fun X hX ↦ by simp [heq X hX]⟩

/-- A set-function property `P` is *finitary* if it is isomorphism-invariant and holds on a set
algebra `(α, ℬ)` iff it holds on `(Q.parts, Set.univ)` for every measurable finite partition `Q` of
`Set.univ`. -/
def IsFinitarySetFnProperty (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) : Prop :=
  IsSetFnProperty P ∧ ∀ ⦃α : Type u⦄ ⦃ℬ : Set (Set α)⦄, IsSetAlgebra ℬ → ∀ φ : Set α → ℝ,
    P ℬ φ ↔ ∀ Q : Finpartition (Set.univ : Set α),
      IsAlgebraPartition ℬ Q → P Set.univ (partitionQuotient Q φ)

/-- Definitional unfolding of `MeasureTheory.IsFinitarySetFnProperty`. -/
theorem isFinitarySetFnProperty_def (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) :
    IsFinitarySetFnProperty P = (IsSetFnProperty P ∧
      ∀ ⦃α : Type u⦄ ⦃ℬ : Set (Set α)⦄, IsSetAlgebra ℬ → ∀ φ : Set α → ℝ,
        P ℬ φ ↔ ∀ Q : Finpartition (Set.univ : Set α),
          IsAlgebraPartition ℬ Q → P Set.univ (partitionQuotient Q φ)) := by rfl

/-- Logical characterization of `MeasureTheory.IsFinitarySetFnProperty`. -/
theorem isFinitarySetFnProperty_iff (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) :
    IsFinitarySetFnProperty P ↔ IsSetFnProperty P ∧
      ∀ ⦃α : Type u⦄ ⦃ℬ : Set (Set α)⦄, IsSetAlgebra ℬ → ∀ φ : Set α → ℝ,
        P ℬ φ ↔ ∀ Q : Finpartition (Set.univ : Set α),
          IsAlgebraPartition ℬ Q → P Set.univ (partitionQuotient Q φ) := by
  rw [isFinitarySetFnProperty_def]

/-- Underlying `IsSetFnProperty` of an `IsFinitarySetFnProperty`. -/
theorem IsFinitarySetFnProperty.isSetFnProperty
    {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP : IsFinitarySetFnProperty P) :
    IsSetFnProperty P := hP.1

/-- Finitary equivalence of `P ℬ φ` across measurable partitions of `Set.univ`. -/
theorem IsFinitarySetFnProperty.forall_partitionQuotient_iff
    {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP : IsFinitarySetFnProperty P)
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (φ : Set α → ℝ) :
    P ℬ φ ↔ ∀ Q : Finpartition (Set.univ : Set α),
      IsAlgebraPartition ℬ Q → P Set.univ (partitionQuotient Q φ) := hP.2 hℬ φ

/-- Forward transfer of a finitary property to any measurable finite partition quotient. -/
theorem IsFinitarySetFnProperty.partitionQuotient
    {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP : IsFinitarySetFnProperty P)
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {φ : Set α → ℝ} (hφ : P ℬ φ)
    {Q : Finpartition (Set.univ : Set α)} (hQ : IsAlgebraPartition ℬ Q) :
    P Set.univ (partitionQuotient Q φ) :=
  (hP.2 hℬ φ).mp hφ Q hQ

/-- Given a refinement `R ≤ Q` of finite partitions of `S`, `partitionQuotient Q φ` is isomorphic
to a partition quotient of `partitionQuotient R φ` on `Set R.parts`. -/
theorem exists_finpartition_areSetFnIso_partitionQuotient_of_le {α : Type*} {S : Set α}
    {R Q : Finpartition S} (hRQ : R ≤ Q) (φ : Set α → ℝ) :
    ∃ Q' : Finpartition (Set.univ : Set R.parts),
      AreSetFnIso Set.univ (partitionQuotient Q φ)
        Set.univ (partitionQuotient Q' (partitionQuotient R φ)) := by
  classical
  let F : Q.parts → Set R.parts := fun p ↦ partitionRefineMap hRQ ⁻¹' {p}
  have hF_ne : ∀ p : Q.parts, F p ≠ ∅ := fun p ↦ by
    obtain ⟨r, hr⟩ := partitionRefineMap_surjective hRQ p
    exact Set.ne_empty_iff_nonempty.mpr ⟨r, hr⟩
  have hF_inj : Function.Injective F := fun p₁ p₂ heq ↦ by
    obtain ⟨r, hr⟩ := partitionRefineMap_surjective hRQ p₁
    have hr₂ : r ∈ F p₂ := heq ▸ hr
    exact hr.symm.trans hr₂
  have hdisj : ((Finset.univ : Finset Q.parts) : Set Q.parts).PairwiseDisjoint F :=
    fun p₁ _ p₂ _ hp12 ↦ Set.disjoint_left.mpr fun r hr1 hr2 ↦ hp12 (hr1.symm.trans hr2)
  have hcov : (⋃ p ∈ (Finset.univ : Finset Q.parts), F p) = Set.univ :=
    Set.eq_univ_of_forall fun r ↦ Set.mem_biUnion (Finset.mem_univ (partitionRefineMap hRQ r)) rfl
  let Q' : Finpartition (Set.univ : Set R.parts) :=
    Finpartition.ofIndexed Finset.univ F hdisj hcov
  have hmem : ∀ p : Q.parts, F p ∈ Q'.parts := fun p ↦
    (Finpartition.mem_ofIndexed_parts Finset.univ F hdisj hcov).mpr
      ⟨hF_ne p, p, Finset.mem_univ p, rfl⟩
  let toQ' : Q.parts → Q'.parts := fun p ↦ ⟨F p, hmem p⟩
  have hbij : Function.Bijective toQ' := ⟨fun p₁ p₂ h ↦ hF_inj (congrArg Subtype.val h), fun q' ↦ by
    obtain ⟨_, p, _, hp⟩ :=
      (Finpartition.mem_ofIndexed_parts Finset.univ F hdisj hcov).mp q'.property
    exact ⟨p, Subtype.ext hp⟩⟩
  let e : Q.parts ≃ Q'.parts := Equiv.ofBijective toQ' hbij
  refine ⟨Q', e, fun _ ↦ Iff.rfl, fun A _ ↦ ?_⟩
  have hlift : partitionLift Q' (e '' A) = partitionRefineMap hRQ ⁻¹' A := by
    ext r
    simp only [partitionLift_def, Set.mem_iUnion, Set.mem_image, exists_prop,
      exists_exists_and_eq_and, Set.mem_preimage]
    exact ⟨fun ⟨p, hpA, hrp⟩ ↦ by change partitionRefineMap hRQ r = p at hrp; exact hrp ▸ hpA,
      fun hrA ↦ ⟨partitionRefineMap hRQ r, hrA, rfl⟩⟩
  rw [partitionQuotient_apply, hlift, ← partitionQuotient_eq_of_le hRQ φ A]

/-- If `R ≤ Q` refines `Q` on `Set.univ`, any finitary property `P` holding on
`partitionQuotient R φ` also holds on `partitionQuotient Q φ`. -/
theorem IsFinitarySetFnProperty.partitionQuotient_of_le
    {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP : IsFinitarySetFnProperty P)
    {α : Type u} {R Q : Finpartition (Set.univ : Set α)} (hRQ : R ≤ Q) {φ : Set α → ℝ}
    (hR : P Set.univ (MeasureTheory.partitionQuotient R φ)) :
    P Set.univ (MeasureTheory.partitionQuotient Q φ) := by
  obtain ⟨Q', hiso⟩ := exists_finpartition_areSetFnIso_partitionQuotient_of_le hRQ φ
  have hQ' : P Set.univ (MeasureTheory.partitionQuotient Q'
      (MeasureTheory.partitionQuotient R φ)) :=
    hP.partitionQuotient isSetAlgebra_univ hR (fun _ _ ↦ Set.mem_univ _)
  exact (hP.isSetFnProperty isSetAlgebra_univ hiso).mpr hQ'

/-- A set-function property `P` is *product-closed* (`IsClosedSetFnProperty`) if it is finitary and,
for every set algebra `(α, ℬ)` and measurable partition `Q`, the cylinder
`{f : Set α → ℝ | P Set.univ (partitionQuotient Q f)}` is closed in the product topology. -/
def IsClosedSetFnProperty (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) : Prop :=
  IsFinitarySetFnProperty P ∧
    ∀ ⦃α : Type u⦄ ⦃ℬ : Set (Set α)⦄, IsSetAlgebra ℬ →
      ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
        IsClosed {f : Set α → ℝ | P Set.univ (partitionQuotient Q f)}

/-- Definitional unfolding of `MeasureTheory.IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_def (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) :
    IsClosedSetFnProperty P = (IsFinitarySetFnProperty P ∧
      ∀ ⦃α : Type u⦄ ⦃ℬ : Set (Set α)⦄, IsSetAlgebra ℬ →
        ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
          IsClosed {f : Set α → ℝ | P Set.univ (partitionQuotient Q f)}) := by rfl

/-- Logical characterization of `MeasureTheory.IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_iff (P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop) :
    IsClosedSetFnProperty P ↔ IsFinitarySetFnProperty P ∧
      ∀ ⦃α : Type u⦄ ⦃ℬ : Set (Set α)⦄, IsSetAlgebra ℬ →
        ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
          IsClosed {f : Set α → ℝ | P Set.univ (partitionQuotient Q f)} := by
  rw [isClosedSetFnProperty_def]

/-- Underlying `IsFinitarySetFnProperty` of an `IsClosedSetFnProperty`. -/
theorem IsClosedSetFnProperty.isFinitarySetFnProperty
    {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP : IsClosedSetFnProperty P) :
    IsFinitarySetFnProperty P := hP.1

/-- Underlying `IsSetFnProperty` of an `IsClosedSetFnProperty`. -/
theorem IsClosedSetFnProperty.isSetFnProperty
    {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP : IsClosedSetFnProperty P) :
    IsSetFnProperty P := hP.1.1

/-- Closedness of `{f : Set α → ℝ | P Set.univ (partitionQuotient Q f)}` in the product topology. -/
theorem IsClosedSetFnProperty.isClosed
    {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP : IsClosedSetFnProperty P)
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (Q : Finpartition (Set.univ : Set α))
    (hQ : IsAlgebraPartition ℬ Q) :
    IsClosed {f : Set α → ℝ | P Set.univ (partitionQuotient Q f)} := hP.2 hℬ Q hQ

/-- Equivalence on all set algebras transfers `IsClosedSetFnProperty`. -/
theorem IsClosedSetFnProperty.congr_algebra
    {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP₁ : IsClosedSetFnProperty P₁)
    (heq : ∀ ⦃β : Type u⦄ ⦃ℬ : Set (Set β)⦄, IsSetAlgebra ℬ → ∀ φ : Set β → ℝ, P₁ ℬ φ ↔ P₂ ℬ φ) :
    IsClosedSetFnProperty P₂ := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ ?_, fun _ _ hℬ φ ↦ ?_⟩, fun _ _ hℬ Q hQ ↦ ?_⟩
  · dsimp only
    have hℬ₂ := hiso.isSetAlgebra_iff.mp hℬ₁
    rw [← heq hℬ₁, ← heq hℬ₂]; exact hP₁.isSetFnProperty hℬ₁ hiso
  · dsimp only
    rw [← heq hℬ]
    exact (hP₁.1.2 hℬ φ).trans
      (forall_congr' fun Q ↦ imp_congr_right fun _ ↦ heq isSetAlgebra_univ _)
  · have hset : {f : Set _ → ℝ | P₂ Set.univ (partitionQuotient Q f)} =
        {f | P₁ Set.univ (partitionQuotient Q f)} := by
      ext f; exact (heq isSetAlgebra_univ _).symm
    change IsClosed {f : Set _ → ℝ | P₂ Set.univ (partitionQuotient Q f)}
    rw [hset]; exact hP₁.isClosed hℬ Q hQ

/-- Conjunction preserves `IsClosedSetFnProperty`. -/
theorem IsClosedSetFnProperty.and
    {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    (h₁ : IsClosedSetFnProperty P₁) (h₂ : IsClosedSetFnProperty P₂) :
    IsClosedSetFnProperty (fun ℬ φ ↦ P₁ ℬ φ ∧ P₂ ℬ φ) := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ and_congr (h₁.isSetFnProperty hℬ₁ hiso)
    (h₂.isSetFnProperty hℬ₁ hiso), fun _ _ hℬ φ ↦ ?_⟩, fun _ _ hℬ Q hQ ↦
      (h₁.isClosed hℬ Q hQ).inter (h₂.isClosed hℬ Q hQ)⟩
  have e₁ := h₁.1.2 hℬ φ; have e₂ := h₂.1.2 hℬ φ
  dsimp only at e₁ e₂ ⊢
  rw [e₁, e₂]
  exact ⟨fun ⟨ha, hb⟩ Q hQ ↦ ⟨ha Q hQ, hb Q hQ⟩,
    fun h ↦ ⟨fun Q hQ ↦ (h Q hQ).1, fun Q hQ ↦ (h Q hQ).2⟩⟩

/-- Precomposition with pointwise negation `φ ↦ -φ` preserves `IsClosedSetFnProperty`. -/
theorem IsClosedSetFnProperty.neg
    {P : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop} (hP : IsClosedSetFnProperty P) :
    IsClosedSetFnProperty (fun ℬ φ ↦ P ℬ (-φ)) := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ ?_, fun _ _ hℬ φ ↦ ?_⟩, fun α _ hℬ Q hQ ↦ ?_⟩
  · obtain ⟨e, hℬ, hφ⟩ := (areSetFnIso_iff _ _ _ _).mp hiso
    exact hP.isSetFnProperty hℬ₁ ⟨e, hℬ, fun X hX ↦ by simp [hφ X hX]⟩
  · have e := hP.1.2 hℬ (-φ)
    dsimp only at e ⊢
    simpa only [partitionQuotient_neg] using e
  · have hcont : Continuous (fun f : Set α → ℝ ↦ -f) :=
      continuous_pi fun X ↦ (continuous_apply X).neg
    exact (hP.isClosed hℬ Q hQ).preimage hcont

/-! ### 2. Tychonoff Compactness for Property Decompositions -/

/-- `ψ` is *(P₁, P₂)-decomposable on `ℬ`* if `ψ = ψ₁ + ψ₂` on `ℬ` with `P₁ ℬ ψ₁` and `P₂ ℬ ψ₂`. -/
def IsPropDecomposableOn (P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop)
    {α : Type u} (ℬ : Set (Set α)) (ψ : Set α → ℝ) : Prop :=
  ∃ ψ₁ ψ₂ : Set α → ℝ, P₁ ℬ ψ₁ ∧ P₂ ℬ ψ₂ ∧ ∀ X ∈ ℬ, ψ X = ψ₁ X + ψ₂ X

/-- Definitional unfolding of `MeasureTheory.IsPropDecomposableOn`. -/
theorem isPropDecomposableOn_def (P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop)
    {α : Type u} (ℬ : Set (Set α)) (ψ : Set α → ℝ) :
    IsPropDecomposableOn P₁ P₂ ℬ ψ =
      (∃ ψ₁ ψ₂ : Set α → ℝ, P₁ ℬ ψ₁ ∧ P₂ ℬ ψ₂ ∧ ∀ X ∈ ℬ, ψ X = ψ₁ X + ψ₂ X) := by rfl

/-- Logical characterization of `MeasureTheory.IsPropDecomposableOn`. -/
theorem isPropDecomposableOn_iff (P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop)
    {α : Type u} (ℬ : Set (Set α)) (ψ : Set α → ℝ) :
    IsPropDecomposableOn P₁ P₂ ℬ ψ ↔
      ∃ ψ₁ ψ₂ : Set α → ℝ, P₁ ℬ ψ₁ ∧ P₂ ℬ ψ₂ ∧ ∀ X ∈ ℬ, ψ X = ψ₁ X + ψ₂ X := by
  rw [isPropDecomposableOn_def]

/-- Congruence of `IsPropDecomposableOn` under agreement on `ℬ`. -/
theorem IsPropDecomposableOn.congr {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    {α : Type u} {ℬ : Set (Set α)} {ψ φ : Set α → ℝ} (h : IsPropDecomposableOn P₁ P₂ ℬ ψ)
    (heq : ∀ X ∈ ℬ, ψ X = φ X) : IsPropDecomposableOn P₁ P₂ ℬ φ :=
  let ⟨ψ₁, ψ₂, h₁, h₂, hsum⟩ := h
  ⟨ψ₁, ψ₂, h₁, h₂, fun X hX ↦ (heq X hX).symm.trans (hsum X hX)⟩

/-- Isomorphism invariance of `IsPropDecomposableOn` for `IsSetFnProperty` predicates `P₁, P₂`. -/
theorem AreSetFnIso.isPropDecomposableOn_iff
    {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    (hP₁ : IsSetFnProperty P₁) (hP₂ : IsSetFnProperty P₂)
    {α β : Type u} {ℬ₁ : Set (Set α)} {φ₁ : Set α → ℝ} {ℬ₂ : Set (Set β)} {φ₂ : Set β → ℝ}
    (hℬ₁ : IsSetAlgebra ℬ₁) (h : AreSetFnIso ℬ₁ φ₁ ℬ₂ φ₂) :
    IsPropDecomposableOn P₁ P₂ ℬ₁ φ₁ ↔ IsPropDecomposableOn P₁ P₂ ℬ₂ φ₂ := by
  have trans_fwd : ∀ {γ δ : Type u} {𝒜₁ : Set (Set γ)} {g₁ : Set γ → ℝ}
      {𝒜₂ : Set (Set δ)} {g₂ : Set δ → ℝ}, IsSetAlgebra 𝒜₁ → AreSetFnIso 𝒜₁ g₁ 𝒜₂ g₂ →
      IsPropDecomposableOn P₁ P₂ 𝒜₁ g₁ → IsPropDecomposableOn P₁ P₂ 𝒜₂ g₂ := by
    rintro γ δ 𝒜₁ g₁ 𝒜₂ g₂ h𝒜₁ hiso ⟨ψ₁, ψ₂, h₁, h₂, hsum⟩
    obtain ⟨e, h𝒜, hg⟩ := (areSetFnIso_iff _ _ _ _).mp hiso
    have hiso₁ : AreSetFnIso 𝒜₁ ψ₁ 𝒜₂ (fun Y ↦ ψ₁ (e.symm '' Y)) :=
      ⟨e, h𝒜, fun X _ ↦ by dsimp only; rw [Equiv.symm_image_image]⟩
    have hiso₂ : AreSetFnIso 𝒜₁ ψ₂ 𝒜₂ (fun Y ↦ ψ₂ (e.symm '' Y)) :=
      ⟨e, h𝒜, fun X _ ↦ by dsimp only; rw [Equiv.symm_image_image]⟩
    refine ⟨fun Y ↦ ψ₁ (e.symm '' Y), fun Y ↦ ψ₂ (e.symm '' Y),
      (hP₁ h𝒜₁ hiso₁).mp h₁, (hP₂ h𝒜₁ hiso₂).mp h₂, fun Y hY ↦ ?_⟩
    have hmem : e.symm '' Y ∈ 𝒜₁ := (h𝒜 _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY)
    have himg : e '' (e.symm '' Y) = Y := by ext y; simp
    rw [← himg, hg _ hmem, himg]; exact hsum _ hmem
  exact ⟨trans_fwd hℬ₁ h, trans_fwd (h.isSetAlgebra_iff.mp hℬ₁) h.symm⟩

/-- **Two-Sided Bounded Compactness Theorem**: for product-closed set-function properties `P₁, P₂`
on a set algebra `(α, ℬ)` and pointwise envelopes `r₁, r₂ : Set α → ℝ`, `ψ` admits a `(P₁, P₂)`
decomposition on `ℬ` with `|ψ₁ X| ≤ r₁ X` and `|ψ₂ X| ≤ r₂ X` iff every measurable finite partition
quotient `partitionQuotient Q ψ` admits such a decomposition bounded by `r₁ ∘ partitionLift Q` and
`r₂ ∘ partitionLift Q`. -/
theorem exists_propDecomp_abs_le_iff_forall_partitionQuotient
    {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    (hP₁ : IsClosedSetFnProperty P₁) (hP₂ : IsClosedSetFnProperty P₂)
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (ψ r₁ r₂ : Set α → ℝ) :
    (∃ ψ₁ ψ₂ : Set α → ℝ, P₁ ℬ ψ₁ ∧ P₂ ℬ ψ₂ ∧ (∀ X ∈ ℬ, ψ X = ψ₁ X + ψ₂ X) ∧
        (∀ X ∈ ℬ, |ψ₁ X| ≤ r₁ X) ∧ ∀ X ∈ ℬ, |ψ₂ X| ≤ r₂ X) ↔
      ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
        ∃ ψ₁ ψ₂ : Set Q.parts → ℝ, P₁ Set.univ ψ₁ ∧ P₂ Set.univ ψ₂ ∧
          (∀ A : Set Q.parts, partitionQuotient Q ψ A = ψ₁ A + ψ₂ A) ∧
          (∀ A : Set Q.parts, |ψ₁ A| ≤ r₁ (partitionLift Q A)) ∧
          ∀ A : Set Q.parts, |ψ₂ A| ≤ r₂ (partitionLift Q A) := by
  classical
  constructor
  · rintro ⟨ψ₁, ψ₂, h₁, h₂, hsum, hb₁, hb₂⟩ Q hQ
    refine ⟨partitionQuotient Q ψ₁, partitionQuotient Q ψ₂,
      hP₁.1.partitionQuotient hℬ h₁ hQ, hP₂.1.partitionQuotient hℬ h₂ hQ,
      fun A ↦ hsum _ (partitionLift_mem hℬ hQ A),
      fun A ↦ hb₁ _ (partitionLift_mem hℬ hQ A),
      fun A ↦ hb₂ _ (partitionLift_mem hℬ hQ A)⟩
  · intro hquot
    have hr₁_nn : ∀ X ∈ ℬ, 0 ≤ r₁ X := fun X hX ↦ by
      obtain ⟨Q, hQ, ⟨A, rfl⟩, _⟩ := exists_isAlgebraPartition_pair hℬ hX hX
      obtain ⟨ψ₁, _, _, _, _, hb₁, _⟩ := hquot Q hQ
      exact (abs_nonneg (ψ₁ A)).trans (hb₁ A)
    let b : Set α → ℝ := fun X ↦ if X ∈ ℬ then r₁ X else 0
    have hb_nn : ∀ X : Set α, 0 ≤ b X := fun X ↦ by
      dsimp [b]; split_ifs with hX <;> [exact hr₁_nn X hX; exact le_rfl]
    let K : Set (Set α → ℝ) := Set.pi Set.univ fun X ↦ Set.Icc (-b X) (b X)
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_closed : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_Icc
    let ι := {Q : Finpartition (Set.univ : Set α) // IsAlgebraPartition ℬ Q}
    have : Nonempty ι := ⟨⟨⊤, isAlgebraPartition_top_univ hℬ⟩⟩
    let C : ι → Set (Set α → ℝ) := fun q ↦
      {f : Set α → ℝ | P₁ Set.univ (partitionQuotient q.val f) ∧
        P₂ Set.univ (partitionQuotient q.val (ψ - f)) ∧
        ∀ A : Set q.val.parts, |ψ (partitionLift q.val A) - f (partitionLift q.val A)| ≤
          r₂ (partitionLift q.val A)}
    let F : ι → Set (Set α → ℝ) := fun q ↦ K ∩ C q
    have hC_closed : ∀ q : ι, IsClosed (C q) := fun q ↦ by
      have hc₁ := hP₁.isClosed hℬ q.val q.property
      have hsub_cont : Continuous (fun f : Set α → ℝ ↦ ψ - f) :=
        continuous_pi fun X ↦ continuous_const.sub (continuous_apply X)
      have hc₂ : IsClosed {f : Set α → ℝ | P₂ Set.univ (partitionQuotient q.val (ψ - f))} :=
        (hP₂.isClosed hℬ q.val q.property).preimage hsub_cont
      have hc₃ : IsClosed {f : Set α → ℝ | ∀ A : Set q.val.parts,
          |ψ (partitionLift q.val A) - f (partitionLift q.val A)| ≤
            r₂ (partitionLift q.val A)} := by
        have heq : {f : Set α → ℝ | ∀ A : Set q.val.parts,
            |ψ (partitionLift q.val A) - f (partitionLift q.val A)| ≤
              r₂ (partitionLift q.val A)} =
            ⋂ A : Set q.val.parts, {f | |ψ (partitionLift q.val A) - f (partitionLift q.val A)| ≤
              r₂ (partitionLift q.val A)} := by ext f; simp
        rw [heq]
        exact isClosed_iInter fun A ↦
          isClosed_le (continuous_const.sub (continuous_apply _)).abs continuous_const
      exact hc₁.inter (hc₂.inter hc₃)
    have hF_closed : ∀ q : ι, IsClosed (F q) := fun q ↦ hK_closed.inter (hC_closed q)
    have hF_comp : ∀ q : ι, IsCompact (F q) := fun q ↦ hK_comp.inter_right (hC_closed q)
    have hF_ne : ∀ q : ι, (F q).Nonempty := fun q ↦ by
      obtain ⟨g₁, g₂, h₁q, h₂q, hsumq, hb₁q, hb₂q⟩ := hquot q.val q.property
      let f : Set α → ℝ := fun X ↦
        if hX : ∃ A : Set q.val.parts, partitionLift q.val A = X then g₁ hX.choose else 0
      have hf_lift : ∀ A : Set q.val.parts, f (partitionLift q.val A) = g₁ A := fun A ↦ by
        have hex : ∃ B : Set q.val.parts, partitionLift q.val B = partitionLift q.val A := ⟨A, rfl⟩
        simp only [f, hex, ↓reduceDIte]
        exact congrArg g₁ (partitionLift_injective q.val hex.choose_spec)
      have hq₁ : partitionQuotient q.val f = g₁ := funext hf_lift
      have hq₂ : partitionQuotient q.val (ψ - f) = g₂ := funext fun A ↦ by
        have hsumA : ψ (partitionLift q.val A) = g₁ A + g₂ A := hsumq A
        simp only [partitionQuotient_apply, Pi.sub_apply, hf_lift]
        linarith
      refine ⟨f, fun X _ ↦ ?_, ?_⟩
      · simp only [f]; split_ifs with hX
        · have hmem : X ∈ ℬ := hX.choose_spec ▸ partitionLift_mem hℬ q.property hX.choose
          have hb_eq : b X = r₁ (partitionLift q.val hX.choose) :=
            (by simp [b, hmem] : b X = r₁ X).trans (congrArg r₁ hX.choose_spec.symm)
          rw [hb_eq]; exact abs_le.mp (hb₁q hX.choose)
        · exact ⟨neg_nonpos.mpr (hb_nn X), hb_nn X⟩
      · refine ⟨hq₁ ▸ h₁q, hq₂ ▸ h₂q, fun A ↦ ?_⟩
        have hsumA : ψ (partitionLift q.val A) = g₁ A + g₂ A := hsumq A
        have hdiff : ψ (partitionLift q.val A) - f (partitionLift q.val A) = g₂ A := by
          rw [hf_lift]; linarith
        rw [hdiff]; exact hb₂q A
    have hF_mono : ∀ {r q : ι}, r.val ≤ q.val → F r ⊆ F q := fun {r q} hRQ f ⟨hfK, h₁, h₂, hb⟩ ↦
      ⟨hfK, hP₁.1.partitionQuotient_of_le hRQ h₁, hP₂.1.partitionQuotient_of_le hRQ h₂, fun A ↦ by
        simpa only [partitionLift_preimage_partitionRefineMap hRQ A] using
          hb (partitionRefineMap hRQ ⁻¹' A)⟩
    have hF_dir : Directed (· ⊇ ·) F := fun q₁ q₂ ↦
      ⟨⟨q₁.val ⊓ q₂.val, q₁.property.inf hℬ q₂.property⟩,
        hF_mono inf_le_left, hF_mono inf_le_right⟩
    obtain ⟨ψ₁, hψ₁_mem⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hF_dir hF_ne hF_comp
        hF_closed
    rw [Set.mem_iInter] at hψ₁_mem
    refine ⟨ψ₁, ψ - ψ₁, (hP₁.1.2 hℬ ψ₁).mpr fun Q hQ ↦ (hψ₁_mem ⟨Q, hQ⟩).2.1,
      (hP₂.1.2 hℬ (ψ - ψ₁)).mpr fun Q hQ ↦ (hψ₁_mem ⟨Q, hQ⟩).2.2.1,
      fun X _ ↦ by simp, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
    · have hK := (hψ₁_mem ⟨⊤, isAlgebraPartition_top_univ hℬ⟩).1 X (Set.mem_univ X)
      simpa [b, hX, abs_le] using hK
    · obtain ⟨Q, hQ, ⟨A, rfl⟩, _⟩ := exists_isAlgebraPartition_pair hℬ hX hX
      exact (hψ₁_mem ⟨Q, hQ⟩).2.2.2 A

/-- **Main Compactness Theorem (`isPropDecomposableOn_iff_forall_partitionQuotient`)**: for
product-closed set-function properties `P₁, P₂` on a set algebra `(α, ℬ)`, `ψ` is `(P₁, P₂)`
decomposable on `ℬ` iff there exists a pointwise envelope `r : Set α → ℝ` such that every
measurable finite partition quotient `partitionQuotient Q ψ` decomposes as `ψ₁ + ψ₂` with
`P₁ Set.univ ψ₁`, `P₂ Set.univ ψ₂`, and `|ψ₁ A| ≤ r (partitionLift Q A)`. -/
theorem isPropDecomposableOn_iff_forall_partitionQuotient
    {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    (hP₁ : IsClosedSetFnProperty P₁) (hP₂ : IsClosedSetFnProperty P₂)
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (ψ : Set α → ℝ) :
    IsPropDecomposableOn P₁ P₂ ℬ ψ ↔
      ∃ r : Set α → ℝ, ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
        ∃ ψ₁ ψ₂ : Set Q.parts → ℝ, P₁ Set.univ ψ₁ ∧ P₂ Set.univ ψ₂ ∧
          (∀ A : Set Q.parts, partitionQuotient Q ψ A = ψ₁ A + ψ₂ A) ∧
          ∀ A : Set Q.parts, |ψ₁ A| ≤ r (partitionLift Q A) := by
  constructor
  · rintro ⟨ψ₁, ψ₂, h₁, h₂, hsum⟩
    refine ⟨fun X ↦ |ψ₁ X|, fun Q hQ ↦ ⟨partitionQuotient Q ψ₁, partitionQuotient Q ψ₂,
      hP₁.1.partitionQuotient hℬ h₁ hQ, hP₂.1.partitionQuotient hℬ h₂ hQ,
      fun A ↦ hsum _ (partitionLift_mem hℬ hQ A), fun _ ↦ le_rfl⟩⟩
  · rintro ⟨r, hr⟩
    let r₂ : Set α → ℝ := fun X ↦ |ψ X| + r X
    have h2 := (exists_propDecomp_abs_le_iff_forall_partitionQuotient hP₁ hP₂ hℬ ψ r r₂).mpr
      fun Q hQ ↦ by
        obtain ⟨ψ₁, ψ₂, h₁, h₂, hsum, hb₁⟩ := hr Q hQ
        refine ⟨ψ₁, ψ₂, h₁, h₂, hsum, hb₁, fun A ↦ ?_⟩
        have hsumA : ψ (partitionLift Q A) = ψ₁ A + ψ₂ A := hsum A
        have heq : ψ₂ A = ψ (partitionLift Q A) - ψ₁ A := by linarith
        rw [heq]
        exact (abs_sub (ψ (partitionLift Q A)) (ψ₁ A)).trans (add_le_add le_rfl (hb₁ A))
    obtain ⟨ψ₁, ψ₂, h₁, h₂, hsum, _, _⟩ := h2
    exact ⟨ψ₁, ψ₂, h₁, h₂, hsum⟩

/-- Uniform `supNormOn` compactness equivalence for `(P₁, P₂)` decompositions on a set algebra. -/
theorem exists_propDecomp_supNormOn_le_iff_forall_partitionQuotient
    {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    (hP₁ : IsClosedSetFnProperty P₁) (hP₂ : IsClosedSetFnProperty P₂)
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (ψ : Set α → ℝ) {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    (∃ ψ₁ ψ₂ : Set α → ℝ, P₁ ℬ ψ₁ ∧ P₂ ℬ ψ₂ ∧ (∀ X ∈ ℬ, ψ X = ψ₁ X + ψ₂ X) ∧
        IsBoundedOn ℬ ψ₁ ∧ IsBoundedOn ℬ ψ₂ ∧
        supNormOn ℬ ψ₁ ≤ M₁ ∧ supNormOn ℬ ψ₂ ≤ M₂) ↔
      ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
        ∃ ψ₁ ψ₂ : Set Q.parts → ℝ, P₁ Set.univ ψ₁ ∧ P₂ Set.univ ψ₂ ∧
          (∀ A : Set Q.parts, partitionQuotient Q ψ A = ψ₁ A + ψ₂ A) ∧
          supNormOn Set.univ ψ₁ ≤ M₁ ∧ supNormOn Set.univ ψ₂ ≤ M₂ := by
  constructor
  · rintro ⟨ψ₁, ψ₂, h₁, h₂, hsum, hb₁, hb₂, hn₁, hn₂⟩ Q hQ
    exact ⟨partitionQuotient Q ψ₁, partitionQuotient Q ψ₂,
      hP₁.1.partitionQuotient hℬ h₁ hQ, hP₂.1.partitionQuotient hℬ h₂ hQ,
      fun A ↦ hsum _ (partitionLift_mem hℬ hQ A),
      (supNormOn_partitionQuotient_le hℬ hQ hb₁).trans hn₁,
      (supNormOn_partitionQuotient_le hℬ hQ hb₂).trans hn₂⟩
  · intro hquot
    have habs := (exists_propDecomp_abs_le_iff_forall_partitionQuotient hP₁ hP₂ hℬ ψ
      (fun _ ↦ M₁) (fun _ ↦ M₂)).mpr fun Q hQ ↦ by
        obtain ⟨ψ₁, ψ₂, h₁, h₂, hsum, hn₁, hn₂⟩ := hquot Q hQ
        exact ⟨ψ₁, ψ₂, h₁, h₂, hsum,
          fun A ↦ (abs_le_supNormOn (isBoundedOn_univ_of_finite ψ₁) (Set.mem_univ A)).trans hn₁,
          fun A ↦ (abs_le_supNormOn (isBoundedOn_univ_of_finite ψ₂) (Set.mem_univ A)).trans hn₂⟩
    obtain ⟨ψ₁, ψ₂, h₁, h₂, hsum, hb₁, hb₂⟩ := habs
    exact ⟨ψ₁, ψ₂, h₁, h₂, hsum, ⟨M₁, hb₁⟩, ⟨M₂, hb₂⟩,
      supNormOn_le_of_nonneg hM₁ hb₁, supNormOn_le_of_nonneg hM₂ hb₂⟩

/-- If `ψ` is bounded on `ℬ`, `0 ≤ c`, and every measurable quotient `partitionQuotient Q ψ`
admits a `c`-bounded `(P₁, P₂)` decomposition, then `ψ` admits a `c`-bounded `(P₁, P₂)`
decomposition on `ℬ`. -/
theorem exists_propDecomp_supNormOn_le_of_forall_partitionQuotient
    {P₁ P₂ : ∀ {β : Type u}, Set (Set β) → (Set β → ℝ) → Prop}
    (hP₁ : IsClosedSetFnProperty P₁) (hP₂ : IsClosedSetFnProperty P₂)
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {ψ : Set α → ℝ}
    (hbdd : IsBoundedOn ℬ ψ) {c : ℝ} (hc : 0 ≤ c)
    (hquot : ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
      ∃ ψ₁ ψ₂ : Set Q.parts → ℝ, P₁ Set.univ ψ₁ ∧ P₂ Set.univ ψ₂ ∧
        (∀ A : Set Q.parts, partitionQuotient Q ψ A = ψ₁ A + ψ₂ A) ∧
        supNormOn Set.univ ψ₁ ≤ c * supNormOn Set.univ (partitionQuotient Q ψ) ∧
        supNormOn Set.univ ψ₂ ≤ c * supNormOn Set.univ (partitionQuotient Q ψ)) :
    ∃ ψ₁ ψ₂ : Set α → ℝ, P₁ ℬ ψ₁ ∧ P₂ ℬ ψ₂ ∧ (∀ X ∈ ℬ, ψ X = ψ₁ X + ψ₂ X) ∧
      IsBoundedOn ℬ ψ₁ ∧ IsBoundedOn ℬ ψ₂ ∧
      supNormOn ℬ ψ₁ ≤ c * supNormOn ℬ ψ ∧ supNormOn ℬ ψ₂ ≤ c * supNormOn ℬ ψ := by
  have hM : 0 ≤ c * supNormOn ℬ ψ := mul_nonneg hc (supNormOn_nonneg ℬ ψ)
  refine (exists_propDecomp_supNormOn_le_iff_forall_partitionQuotient hP₁ hP₂ hℬ ψ hM hM).mpr
    fun Q hQ ↦ ?_
  obtain ⟨ψ₁, ψ₂, h₁, h₂, hsum, hn₁, hn₂⟩ := hquot Q hQ
  have hq_le : c * supNormOn Set.univ (partitionQuotient Q ψ) ≤ c * supNormOn ℬ ψ :=
    mul_le_mul_of_nonneg_left (supNormOn_partitionQuotient_le hℬ hQ hbdd) hc
  exact ⟨ψ₁, ψ₂, h₁, h₂, hsum, hn₁.trans hq_le, hn₂.trans hq_le⟩

/-! ### 3. Product-Closedness of Standard Set-Function Classes -/

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      ext x; simp [Finset.sum_insert has]
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Vanishing at `∅` (`fun ℬ φ ↦ φ ∅ = 0`) satisfies `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_empty_eq_zero :
    IsClosedSetFnProperty (fun {_ : Type u} _ φ ↦ φ ∅ = 0) := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ ?_, fun _ _ hℬ φ ↦ ?_⟩, fun _ _ _ Q _ ↦ ?_⟩
  · dsimp only
    obtain ⟨e, _, hφ⟩ := (areSetFnIso_iff _ _ _ _).mp hiso
    have he := hφ ∅ hℬ₁.empty_mem; simp only [Set.image_empty] at he; rw [he]
  · dsimp only
    refine ⟨fun h0 Q _ ↦ by simp [h0], fun h ↦ ?_⟩
    simpa using h ⊤ (isAlgebraPartition_top_univ hℬ)
  · simpa only [partitionQuotient_apply, partitionLift_empty] using
      isClosed_eq (continuous_apply (∅ : Set _)) continuous_const

/-- Monotonicity (`fun ℬ φ ↦ MonotoneOn φ ℬ`) satisfies `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_monotoneOn :
    IsClosedSetFnProperty (fun {_ : Type u} ℬ φ ↦ MonotoneOn φ ℬ) := by
  refine ⟨⟨fun _ _ _ _ _ _ _ hiso ↦ hiso.monotoneOn_iff, fun _ _ hℬ φ ↦ ?_⟩, fun _ _ _ Q _ ↦ ?_⟩
  · dsimp only
    refine ⟨fun hm Q hQ ↦ MonotoneOn.partitionQuotient hℬ hQ hm, fun h X hX Y hY hXY ↦ ?_⟩
    obtain ⟨Q, hQ, hXQ, hYQ⟩ := exists_isAlgebraPartition_pair hℬ hX hY
    exact (monotoneOn_partitionQuotient_iff Q φ).mp (h Q hQ) hXQ hYQ hXY
  · have heq : {f : Set _ → ℝ | MonotoneOn (partitionQuotient Q f) Set.univ} =
        ⋂ (A : Set Q.parts) (B : Set Q.parts) (_ : A ⊆ B),
          {f | f (partitionLift Q A) ≤ f (partitionLift Q B)} := by
      ext f; simp [MonotoneOn]
    rw [heq]
    exact isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply _) (continuous_apply _)

/-- Antitonicity (`fun ℬ φ ↦ AntitoneOn φ ℬ`) satisfies `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_antitoneOn :
    IsClosedSetFnProperty (fun {_ : Type u} ℬ φ ↦ AntitoneOn φ ℬ) :=
  isClosedSetFnProperty_monotoneOn.neg.congr_algebra fun _ ℬ _ φ ↦ monotoneOn_neg_iff φ ℬ

/-- Submodularity (`IsSubmodularOn`) satisfies `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isSubmodularOn :
    IsClosedSetFnProperty (@IsSubmodularOn.{u}) := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ hiso.isSubmodularOn_iff hℬ₁,
    fun _ _ hℬ φ ↦ isSubmodularOn_iff_forall_partitionQuotient hℬ φ⟩, fun _ _ _ Q _ ↦ ?_⟩
  have heq : {f : Set _ → ℝ | IsSubmodularOn Set.univ (partitionQuotient Q f)} =
      ⋂ (A : Set Q.parts) (B : Set Q.parts),
        {f | f (partitionLift Q (A ∪ B)) + f (partitionLift Q (A ∩ B)) ≤
          f (partitionLift Q A) + f (partitionLift Q B)} := by
    ext f; simp [isSubmodularOn_iff]
  rw [heq]
  exact isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_le
    (show Continuous fun f : Set _ → ℝ ↦
        f (partitionLift Q (A ∪ B)) + f (partitionLift Q (A ∩ B)) from
      (continuous_apply _).add (continuous_apply _))
    (show Continuous fun f : Set _ → ℝ ↦
        f (partitionLift Q A) + f (partitionLift Q B) from
      (continuous_apply _).add (continuous_apply _))

/-- Supermodularity (`IsSupermodularOn`) satisfies `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isSupermodularOn :
    IsClosedSetFnProperty (@IsSupermodularOn.{u}) :=
  isClosedSetFnProperty_isSubmodularOn.neg.congr_algebra fun _ ℬ _ φ ↦ isSubmodularOn_neg_iff ℬ φ

/-- Modularity (`IsModularOn`) satisfies `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isModularOn :
    IsClosedSetFnProperty (@IsModularOn.{u}) :=
  (isClosedSetFnProperty_isSubmodularOn.and isClosedSetFnProperty_isSupermodularOn).congr_algebra
    fun _ ℬ _ φ ↦ (isModularOn_iff_isSubmodularOn_and_isSupermodularOn ℬ φ).symm

/-- Nonnegativity on `ℬ` (`fun ℬ φ ↦ ∀ X ∈ ℬ, 0 ≤ φ X`) satisfies `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_nonneg :
    IsClosedSetFnProperty (fun {_ : Type u} ℬ φ ↦ ∀ X ∈ ℬ, 0 ≤ φ X) := by
  refine ⟨⟨fun _ _ _ _ _ _ _ hiso ↦ ?_, fun _ _ hℬ φ ↦ ?_⟩, fun _ _ _ Q _ ↦ ?_⟩
  · dsimp only
    obtain ⟨e, hℬ, hφ⟩ := (areSetFnIso_iff _ _ _ _).mp hiso
    refine ⟨fun h₁ Y hY ↦ ?_, fun h₂ X hX ↦ by rw [← hφ X hX]; exact h₂ _ ((hℬ X).mp hX)⟩
    have hmem : e.symm '' Y ∈ _ := (hℬ _).mpr (by simpa [Equiv.image_symm_eq_preimage] using hY)
    have himg : e '' (e.symm '' Y) = Y := by ext y; simp
    rw [← himg, hφ _ hmem]; exact h₁ _ hmem
  · dsimp only
    refine ⟨fun h Q hQ A _ ↦ h _ (partitionLift_mem hℬ hQ A), fun h X hX ↦ ?_⟩
    obtain ⟨Q, hQ, ⟨A, rfl⟩, _⟩ := exists_isAlgebraPartition_pair hℬ hX hX
    exact h Q hQ A (Set.mem_univ A)
  · have heq : {f : Set _ → ℝ | ∀ A ∈ (Set.univ : Set (Set Q.parts)), 0 ≤ partitionQuotient Q f A} =
        ⋂ A : Set Q.parts, {f | 0 ≤ f (partitionLift Q A)} := by ext f; simp
    rw [heq]; exact isClosed_iInter fun A ↦ isClosed_le continuous_const (continuous_apply _)

/-- Nonpositivity on `ℬ` (`fun ℬ φ ↦ ∀ X ∈ ℬ, φ X ≤ 0`) satisfies `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_nonpos :
    IsClosedSetFnProperty (fun {_ : Type u} ℬ φ ↦ ∀ X ∈ ℬ, φ X ≤ 0) :=
  isClosedSetFnProperty_nonneg.neg.congr_algebra fun _ _ _ _ ↦ by simp

/-- Finitely additive charges (`IsChargeOn`) satisfy `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isChargeOn :
    IsClosedSetFnProperty (@IsChargeOn.{u}) :=
  (isClosedSetFnProperty_isModularOn.and isClosedSetFnProperty_empty_eq_zero).congr_algebra
    fun _ _ hℬ μ ↦ (isChargeOn_iff_isModularOn hℬ μ).symm

/-- Nonnegative charges (`IsNonnegChargeOn`) satisfy `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isNonnegChargeOn :
    IsClosedSetFnProperty (@IsNonnegChargeOn.{u}) :=
  (isClosedSetFnProperty_isChargeOn.and isClosedSetFnProperty_nonneg).congr_algebra
    fun _ _ _ _ ↦ Iff.rfl

/-- Nonpositive charges (`fun ℬ μ ↦ IsChargeOn ℬ μ ∧ ∀ X ∈ ℬ, μ X ≤ 0`) satisfy
`IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isNonposChargeOn :
    IsClosedSetFnProperty (fun {_ : Type u} ℬ μ ↦ IsChargeOn ℬ μ ∧ ∀ X ∈ ℬ, μ X ≤ 0) :=
  isClosedSetFnProperty_isChargeOn.and isClosedSetFnProperty_nonpos

/-- Increasing submodular set functions vanishing at `∅` satisfy `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_monotone_submodular_zero :
    IsClosedSetFnProperty
      (fun {_ : Type u} ℬ φ ↦ IsSubmodularOn ℬ φ ∧ MonotoneOn φ ℬ ∧ φ ∅ = 0) :=
  isClosedSetFnProperty_isSubmodularOn.and
    (isClosedSetFnProperty_monotoneOn.and isClosedSetFnProperty_empty_eq_zero)

/-- Decreasing submodular set functions vanishing at `∅` satisfy `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_antitone_submodular_zero :
    IsClosedSetFnProperty
      (fun {_ : Type u} ℬ φ ↦ IsSubmodularOn ℬ φ ∧ AntitoneOn φ ℬ ∧ φ ∅ = 0) :=
  isClosedSetFnProperty_isSubmodularOn.and
    (isClosedSetFnProperty_antitoneOn.and isClosedSetFnProperty_empty_eq_zero)

/-- $k$-alternating set functions (`fun ℬ φ ↦ IsKAlternatingOn ℬ k φ`) satisfy
`IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isKAlternatingOn (k : ℕ) :
    IsClosedSetFnProperty (fun {_ : Type u} ℬ φ ↦ IsKAlternatingOn ℬ k φ) := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ hiso.isKAlternatingOn_iff hℬ₁,
    fun _ _ hℬ φ ↦ isKAlternatingOn_iff_forall_partitionQuotient hℬ k φ⟩, fun _ _ _ Q _ ↦ ?_⟩
  have heq : {f : Set _ → ℝ | IsKAlternatingOn Set.univ k (partitionQuotient Q f)} =
      {f | f ∅ = 0} ∩ ⋂ (A₀ : Set Q.parts) (A : Fin k → Set Q.parts),
        {f | alternatingSum (partitionQuotient Q f) A₀ A ≤ 0} := by
    ext f; simp [isKAlternatingOn_iff]
  rw [heq]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun A₀ ↦ isClosed_iInter fun A ↦ isClosed_le ?_ continuous_const)
  have hsum : (fun f : Set _ → ℝ ↦ alternatingSum (partitionQuotient Q f) A₀ A) =
      fun f ↦ ∑ K : Finset (Fin k),
        (-1 : ℝ) ^ K.card * f (partitionLift Q (A₀ ∪ ⋃ i ∈ K, A i)) := by
    ext f; simp [alternatingSum_def]
  rw [hsum]
  exact continuous_finset_sum_real _ _ fun K _ ↦ continuous_const.mul (continuous_apply _)

/-- $\infty$-alternating set functions (`IsInfAlternatingOn`) satisfy `IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isInfAlternatingOn :
    IsClosedSetFnProperty (@IsInfAlternatingOn.{u}) := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ hiso.isInfAlternatingOn_iff hℬ₁,
    fun _ _ hℬ φ ↦ isInfAlternatingOn_iff_forall_partitionQuotient hℬ φ⟩, fun _ _ hℬ Q hQ ↦ ?_⟩
  have heq : {f : Set _ → ℝ | IsInfAlternatingOn Set.univ (partitionQuotient Q f)} =
      {f | f ∅ = 0} ∩ ⋂ (k : ℕ) (_ : 1 ≤ k),
        {f | IsKAlternatingOn Set.univ k (partitionQuotient Q f)} := by
    ext f; simp [isInfAlternatingOn_iff]
  rw [heq]
  exact (isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      (isClosedSetFnProperty_isKAlternatingOn k).isClosed hℬ Q hQ)

/-- Weakly $k$-alternating set functions (`fun ℬ φ ↦ IsWeaklyKAlternatingOn ℬ k φ`) satisfy
`IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isWeaklyKAlternatingOn (k : ℕ) :
    IsClosedSetFnProperty (fun {_ : Type u} ℬ φ ↦ IsWeaklyKAlternatingOn ℬ k φ) := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ hiso.isWeaklyKAlternatingOn_iff hℬ₁,
    fun _ _ hℬ φ ↦ isWeaklyKAlternatingOn_iff_forall_partitionQuotient hℬ k φ⟩,
    fun _ _ _ Q _ ↦ ?_⟩
  dsimp only
  have heq : {f : Set _ → ℝ | IsWeaklyKAlternatingOn Set.univ k (partitionQuotient Q f)} =
      {f | f ∅ = 0} ∩ ⋂ (A₀ : Set Q.parts) (A : Fin k → Set Q.parts)
        (_ : Pairwise (Disjoint on Fin.cons A₀ A)),
        {f | alternatingSum (partitionQuotient Q f) A₀ A ≤ 0} := by
    ext f; simp [isWeaklyKAlternatingOn_iff]
  rw [heq]
  refine (isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun A₀ ↦ isClosed_iInter fun A ↦ isClosed_iInter fun _ ↦
      isClosed_le ?_ continuous_const)
  have hsum : (fun f : Set _ → ℝ ↦ alternatingSum (partitionQuotient Q f) A₀ A) =
      fun f ↦ ∑ K : Finset (Fin k),
        (-1 : ℝ) ^ K.card * f (partitionLift Q (A₀ ∪ ⋃ i ∈ K, A i)) := by
    ext f; simp [alternatingSum_def]
  rw [hsum]
  exact continuous_finset_sum_real _ _ fun K _ ↦ continuous_const.mul (continuous_apply _)

/-- Weakly $\infty$-alternating set functions (`IsWeaklyInfAlternatingOn`) satisfy
`IsClosedSetFnProperty`. -/
theorem isClosedSetFnProperty_isWeaklyInfAlternatingOn :
    IsClosedSetFnProperty (@IsWeaklyInfAlternatingOn.{u}) := by
  refine ⟨⟨fun _ _ _ _ _ _ hℬ₁ hiso ↦ hiso.isWeaklyInfAlternatingOn_iff hℬ₁,
    fun _ _ hℬ φ ↦ isWeaklyInfAlternatingOn_iff_forall_partitionQuotient hℬ φ⟩,
    fun _ _ hℬ Q hQ ↦ ?_⟩
  have heq : {f : Set _ → ℝ | IsWeaklyInfAlternatingOn Set.univ (partitionQuotient Q f)} =
      {f | f ∅ = 0} ∩ ⋂ (k : ℕ) (_ : 2 ≤ k),
        {f | IsWeaklyKAlternatingOn Set.univ k (partitionQuotient Q f)} := by
    ext f; simp [isWeaklyInfAlternatingOn_iff]
  rw [heq]
  exact (isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      (isClosedSetFnProperty_isWeaklyKAlternatingOn k).isClosed hℬ Q hQ)

/-! ### 4. Concrete Decomposition Compactness Corollaries and Infinite Witness -/

/-- Pointwise-bounded compactness equivalence for monotonic sum-decompositions (`IsSumDecompOn`) on
a set algebra `(α, ℬ)`. -/
theorem exists_isSumDecompOn_abs_le_iff_forall_partitionQuotient
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (ψ r₁ r₂ : Set α → ℝ) :
    (∃ ψ₁ ψ₂ : Set α → ℝ, IsSumDecompOn ℬ ψ ψ₁ ψ₂ ∧
        (∀ X ∈ ℬ, |ψ₁ X| ≤ r₁ X) ∧ ∀ X ∈ ℬ, |ψ₂ X| ≤ r₂ X) ↔
      ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
        ∃ ψ₁ ψ₂ : Set Q.parts → ℝ, IsSumDecompOn Set.univ (partitionQuotient Q ψ) ψ₁ ψ₂ ∧
          (∀ A : Set Q.parts, |ψ₁ A| ≤ r₁ (partitionLift Q A)) ∧
          ∀ A : Set Q.parts, |ψ₂ A| ≤ r₂ (partitionLift Q A) := by
  have hmain := exists_propDecomp_abs_le_iff_forall_partitionQuotient
    isClosedSetFnProperty_monotone_submodular_zero isClosedSetFnProperty_antitone_submodular_zero
    hℬ ψ r₁ r₂
  refine hmain.trans (forall_congr' fun Q ↦ imp_congr_right fun _ ↦ exists₂_congr fun ψ₁ ψ₂ ↦ ?_)
    |>.symm.trans ?_ |>.symm
  · simp only [isSumDecompOn_iff, Set.mem_univ, forall_true_left]; tauto
  · refine exists₂_congr fun ψ₁ ψ₂ ↦ ?_
    simp only [isSumDecompOn_iff]; tauto

/-- `c`-bounded monotonic sum-decompositions (`IsCBoundedSumDecompOn`) transfer from finite
measurable partition quotients to any bounded set function on `(α, ℬ)`. -/
theorem exists_isCBoundedSumDecompOn_of_forall_partitionQuotient
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {ψ : Set α → ℝ}
    (hbdd : IsBoundedOn ℬ ψ) {c : ℝ} (hc : 0 ≤ c)
    (hquot : ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
      ∃ ψ₁ ψ₂ : Set Q.parts → ℝ,
        IsCBoundedSumDecompOn Set.univ c (partitionQuotient Q ψ) ψ₁ ψ₂) :
    ∃ ψ₁ ψ₂ : Set α → ℝ, IsCBoundedSumDecompOn ℬ c ψ ψ₁ ψ₂ := by
  obtain ⟨ψ₁, ψ₂, ⟨hs₁, hm₁, h0₁⟩, ⟨hs₂, ha₂, h0₂⟩, hsum, hb₁, hb₂, hn₁, hn₂⟩ :=
    exists_propDecomp_supNormOn_le_of_forall_partitionQuotient
      isClosedSetFnProperty_monotone_submodular_zero
      isClosedSetFnProperty_antitone_submodular_zero hℬ hbdd hc fun Q hQ ↦ by
        obtain ⟨g₁, g₂, hg⟩ := hquot Q hQ
        obtain ⟨hdec, _, _, hn₁, hn₂⟩ := (isCBoundedSumDecompOn_iff ..).mp hg
        exact ⟨g₁, g₂, ⟨hdec.isSubmodularOn_fst, hdec.monotoneOn_fst, hdec.fst_empty⟩,
          ⟨hdec.isSubmodularOn_snd, hdec.antitoneOn_snd, hdec.snd_empty⟩,
          fun A ↦ hdec.apply (Set.mem_univ A), hn₁, hn₂⟩
  exact ⟨ψ₁, ψ₂, ⟨hs₁, hs₂, hm₁, ha₂, h0₁, h0₂, hsum⟩, hb₁, hb₂, hn₁, hn₂⟩

/-- Pointwise-bounded compactness equivalence for monotonic difference-decompositions
(`IsDiffDecompOn`) on a set algebra `(α, ℬ)`. -/
theorem exists_isDiffDecompOn_abs_le_iff_forall_partitionQuotient
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (ψ r₁ r₂ : Set α → ℝ) :
    (∃ ψ₁ ψ₂ : Set α → ℝ, IsDiffDecompOn ℬ ψ ψ₁ ψ₂ ∧
        (∀ X ∈ ℬ, |ψ₁ X| ≤ r₁ X) ∧ ∀ X ∈ ℬ, |ψ₂ X| ≤ r₂ X) ↔
      ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
        ∃ ψ₁ ψ₂ : Set Q.parts → ℝ, IsDiffDecompOn Set.univ (partitionQuotient Q ψ) ψ₁ ψ₂ ∧
          (∀ A : Set Q.parts, |ψ₁ A| ≤ r₁ (partitionLift Q A)) ∧
          ∀ A : Set Q.parts, |ψ₂ A| ≤ r₂ (partitionLift Q A) := by
  constructor
  · rintro ⟨ψ₁, ψ₂, hdec, hb₁, hb₂⟩ Q hQ
    exact ⟨partitionQuotient Q ψ₁, partitionQuotient Q ψ₂, hdec.partitionQuotient hℬ hQ,
      fun A ↦ hb₁ _ (partitionLift_mem hℬ hQ A), fun A ↦ hb₂ _ (partitionLift_mem hℬ hQ A)⟩
  · intro hquot
    have hmain := (exists_propDecomp_abs_le_iff_forall_partitionQuotient
      isClosedSetFnProperty_monotone_submodular_zero
      isClosedSetFnProperty_monotone_submodular_zero.neg hℬ ψ r₁ r₂).mpr fun Q hQ ↦ by
        obtain ⟨g₁, g₂, hdec, hb₁, hb₂⟩ := hquot Q hQ
        refine ⟨g₁, -g₂, ⟨hdec.isSubmodularOn_fst, hdec.monotoneOn_fst, hdec.fst_empty⟩,
          ⟨by simpa only [neg_neg] using hdec.isSubmodularOn_snd,
            by simpa only [neg_neg] using hdec.monotoneOn_snd, by simp [hdec.snd_empty]⟩,
          fun A ↦ by simpa only [Pi.neg_apply, ← sub_eq_add_neg] using hdec.apply (Set.mem_univ A),
          hb₁, fun A ↦ by simpa only [Pi.neg_apply, abs_neg] using hb₂ A⟩
    obtain ⟨ψ₁, g₂, ⟨hs₁, hm₁, h0₁⟩, ⟨hs₂, hm₂, h0₂⟩, hsum, hb₁, hb₂⟩ := hmain
    refine ⟨ψ₁, -g₂, ⟨hs₁, hs₂, hm₁, hm₂, h0₁, h0₂, fun X hX ↦ ?_⟩, hb₁, fun X hX ↦ ?_⟩
    · simp only [Pi.neg_apply, sub_neg_eq_add, hsum X hX]
    · simpa only [Pi.neg_apply, abs_neg] using hb₂ X hX

/-- `c`-bounded monotonic difference-decompositions (`IsCBoundedDiffDecompOn`) transfer from finite
measurable partition quotients to any bounded set function on `(α, ℬ)`. -/
theorem exists_isCBoundedDiffDecompOn_of_forall_partitionQuotient
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) {ψ : Set α → ℝ}
    (hbdd : IsBoundedOn ℬ ψ) {c : ℝ} (hc : 0 ≤ c)
    (hquot : ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
      ∃ ψ₁ ψ₂ : Set Q.parts → ℝ,
        IsCBoundedDiffDecompOn Set.univ c (partitionQuotient Q ψ) ψ₁ ψ₂) :
    ∃ ψ₁ ψ₂ : Set α → ℝ, IsCBoundedDiffDecompOn ℬ c ψ ψ₁ ψ₂ := by
  obtain ⟨ψ₁, g₂, ⟨hs₁, hm₁, h0₁⟩, ⟨hs₂, hm₂, h0₂⟩, hsum, hb₁, hb₂, hn₁, hn₂⟩ :=
    exists_propDecomp_supNormOn_le_of_forall_partitionQuotient
      isClosedSetFnProperty_monotone_submodular_zero
      isClosedSetFnProperty_monotone_submodular_zero.neg hℬ hbdd hc fun Q hQ ↦ by
        obtain ⟨g₁, g₂, hg⟩ := hquot Q hQ
        obtain ⟨hdec, _, _, hn₁, hn₂⟩ := (isCBoundedDiffDecompOn_iff ..).mp hg
        refine ⟨g₁, -g₂, ⟨hdec.isSubmodularOn_fst, hdec.monotoneOn_fst, hdec.fst_empty⟩,
          ⟨by simpa only [neg_neg] using hdec.isSubmodularOn_snd,
            by simpa only [neg_neg] using hdec.monotoneOn_snd, by simp [hdec.snd_empty]⟩,
          fun A ↦ by simpa only [Pi.neg_apply, ← sub_eq_add_neg] using hdec.apply (Set.mem_univ A),
          hn₁, by rwa [supNormOn_neg]⟩
  exact ⟨ψ₁, -g₂, ⟨hs₁, hs₂, hm₁, hm₂, h0₁, h0₂, fun X hX ↦ by
    simp only [Pi.neg_apply, sub_neg_eq_add, hsum X hX]⟩, hb₁, hb₂.neg, hn₁, by rwa [supNormOn_neg]⟩

/-- Compactness characterization of decompositions `ψ = φ - μ` on a set algebra `(α, ℬ)` with
`IsInfAlternatingOn ℬ φ` and `IsNonnegChargeOn ℬ μ` via a pointwise envelope `r : Set α → ℝ`. -/
theorem exists_isInfAlternatingOn_sub_isNonnegChargeOn_iff
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (ψ : Set α → ℝ) :
    (∃ φ μ : Set α → ℝ, IsInfAlternatingOn ℬ φ ∧ IsNonnegChargeOn ℬ μ ∧
        ∀ X ∈ ℬ, ψ X = φ X - μ X) ↔
      ∃ r : Set α → ℝ, ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
        ∃ φ μ : Set Q.parts → ℝ, IsInfAlternatingOn Set.univ φ ∧ IsNonnegChargeOn Set.univ μ ∧
          (∀ A : Set Q.parts, partitionQuotient Q ψ A = φ A - μ A) ∧
          ∀ A : Set Q.parts, |φ A| ≤ r (partitionLift Q A) := by
  have hmain := isPropDecomposableOn_iff_forall_partitionQuotient
    isClosedSetFnProperty_isInfAlternatingOn isClosedSetFnProperty_isNonposChargeOn hℬ ψ
  constructor
  · rintro ⟨φ, μ, hφ, hμ, hdec⟩
    obtain ⟨r, hr⟩ := hmain.mp ⟨φ, -μ, hφ, ⟨hμ.1.neg, fun X hX ↦ neg_nonpos.mpr (hμ.nonneg hX)⟩,
      fun X hX ↦ by simp [hdec X hX, sub_eq_add_neg]⟩
    refine ⟨r, fun Q hQ ↦ ?_⟩
    obtain ⟨φq, νq, hφq, ⟨hνc, hνle⟩, hsum, hb⟩ := hr Q hQ
    exact ⟨φq, -νq, hφq, ⟨hνc.neg, fun A hA ↦ neg_nonneg.mpr (hνle A hA)⟩,
      fun A ↦ by rw [hsum A]; simp, hb⟩
  · rintro ⟨r, hr⟩
    obtain ⟨φ, ν, hφ, ⟨hνc, hνle⟩, hsum⟩ := hmain.mpr ⟨r, fun Q hQ ↦ by
      obtain ⟨φq, μq, hφq, hμq, hdec, hb⟩ := hr Q hQ
      exact ⟨φq, -μq, hφq, ⟨hμq.1.neg, fun A hA ↦ neg_nonpos.mpr (hμq.nonneg hA)⟩,
        fun A ↦ by rw [hdec A]; simp [sub_eq_add_neg], hb⟩⟩
    exact ⟨φ, -ν, hφ, ⟨hνc.neg, fun X hX ↦ neg_nonneg.mpr (hνle X hX)⟩,
      fun X hX ↦ by rw [hsum X hX]; simp⟩

/-- Scalar-bounded compactness characterization of decompositions `ψ = φ - μ` on `(α, ℬ)` with
`IsInfAlternatingOn ℬ φ` and `IsNonnegChargeOn ℬ μ`: since every $\infty$-alternating function on a
set algebra satisfies `0 ≤ φ X ≤ φ Set.univ`, a uniform upper bound `φ_Q Set.univ ≤ M` across
measurable finite partition quotients is both necessary and sufficient. -/
theorem exists_isInfAlternatingOn_sub_isNonnegChargeOn_iff_univ_le
    {α : Type u} {ℬ : Set (Set α)} (hℬ : IsSetAlgebra ℬ) (ψ : Set α → ℝ) :
    (∃ φ μ : Set α → ℝ, IsInfAlternatingOn ℬ φ ∧ IsNonnegChargeOn ℬ μ ∧
        ∀ X ∈ ℬ, ψ X = φ X - μ X) ↔
      ∃ M : ℝ, ∀ Q : Finpartition (Set.univ : Set α), IsAlgebraPartition ℬ Q →
        ∃ φ μ : Set Q.parts → ℝ, IsInfAlternatingOn Set.univ φ ∧ IsNonnegChargeOn Set.univ μ ∧
          (∀ A : Set Q.parts, partitionQuotient Q ψ A = φ A - μ A) ∧
          φ Set.univ ≤ M := by
  constructor
  · rintro ⟨φ, μ, hφ, hμ, hdec⟩
    refine ⟨φ Set.univ, fun Q hQ ↦ ⟨partitionQuotient Q φ, partitionQuotient Q μ,
      (isInfAlternatingOn_iff_forall_partitionQuotient hℬ φ).mp hφ Q hQ,
      hμ.partitionQuotient hℬ hQ, fun A ↦ hdec _ (partitionLift_mem hℬ hQ A), ?_⟩⟩
    rw [partitionQuotient_univ]
  · rintro ⟨M, hM⟩
    refine (exists_isInfAlternatingOn_sub_isNonnegChargeOn_iff hℬ ψ).mpr ⟨fun _ ↦ M, fun Q hQ ↦ ?_⟩
    obtain ⟨φ, μ, hφ, hμ, hdec, hle⟩ := hM Q hQ
    have hmono : MonotoneOn φ Set.univ := hφ.monotoneOn isSetAlgebra_univ
    refine ⟨φ, μ, hφ, hμ, hdec, fun A ↦ ?_⟩
    have h0 : 0 ≤ φ A := hφ.empty_eq_zero ▸
      hmono (Set.mem_univ ∅) (Set.mem_univ A) (Set.empty_subset A)
    have htop : φ A ≤ M :=
      (hmono (Set.mem_univ A) (Set.mem_univ Set.univ) (Set.subset_univ A)).trans hle
    rw [abs_of_nonneg h0]; exact htop

private lemma isNonnegChargeOn_hitIndicator_singleton {α : Type*} (a : α) :
    IsNonnegChargeOn (Set.univ : Set (Set α)) (hitIndicator {a}) := by
  refine ⟨⟨hitIndicator_empty_right {a}, fun A _ B _ hdj ↦ ?_⟩,
    fun X _ ↦ hitIndicator_nonneg {a} X⟩
  have heval : ∀ X : Set α, hitIndicator {a} X = (by classical exact if a ∈ X then 1 else 0) := by
    intro X; classical simp [hitIndicator_def]
  classical
  rw [heval, heval, heval]
  by_cases haA : a ∈ A
  · have haB : a ∉ B := Set.disjoint_left.mp hdj haA
    simp [haA, haB]
  · simp [haA]

/-- Non-degenerate set function on `(ℕ, Set.univ)`:
`natAltMinusChargeWitness X = hitIndicator {0, 1} X - hitIndicator {2} X`. -/
noncomputable def natAltMinusChargeWitness (X : Set ℕ) : ℝ :=
  hitIndicator ({0, 1} : Set ℕ) X - hitIndicator ({2} : Set ℕ) X

/-- `natAltMinusChargeWitness` is bounded on `(ℕ, Set.univ)`, is neither monotone, antitone, a
charge, nor $\infty$-alternating, yet decomposes on `(ℕ, Set.univ)` as an $\infty$-alternating
set function minus a nonnegative charge. -/
theorem natAltMinusChargeWitness_spec :
    IsBoundedOn (Set.univ : Set (Set ℕ)) natAltMinusChargeWitness ∧
      ¬ MonotoneOn natAltMinusChargeWitness Set.univ ∧
      ¬ AntitoneOn natAltMinusChargeWitness Set.univ ∧
      ¬ IsChargeOn Set.univ natAltMinusChargeWitness ∧
      ¬ IsInfAlternatingOn Set.univ natAltMinusChargeWitness ∧
      ∃ φ μ : Set ℕ → ℝ, IsInfAlternatingOn Set.univ φ ∧ IsNonnegChargeOn Set.univ μ ∧
        ∀ X ∈ (Set.univ : Set (Set ℕ)), natAltMinusChargeWitness X = φ X - μ X := by
  have hbdd₁ : IsBoundedOn (Set.univ : Set (Set ℕ)) (hitIndicator {0, 1}) :=
    ⟨1, fun X _ ↦ by rw [abs_of_nonneg (hitIndicator_nonneg _ X)]; exact hitIndicator_le_one _ X⟩
  have hbdd₂ : IsBoundedOn (Set.univ : Set (Set ℕ)) (hitIndicator {2}) :=
    ⟨1, fun X _ ↦ by rw [abs_of_nonneg (hitIndicator_nonneg _ X)]; exact hitIndicator_le_one _ X⟩
  have h0 : natAltMinusChargeWitness ∅ = 0 := by simp [natAltMinusChargeWitness]
  have h_two : natAltMinusChargeWitness {2} = -1 := by
    have hd : Disjoint ({2} : Set ℕ) {0, 1} := by simp
    have hn : (({2} : Set ℕ) ∩ {2}).Nonempty := ⟨2, by simp⟩
    rw [natAltMinusChargeWitness, hitIndicator_of_disjoint hd, hitIndicator_of_nonempty hn]
    norm_num
  have h_zero : natAltMinusChargeWitness {0} = 1 := by
    have hn : (({0} : Set ℕ) ∩ {0, 1}).Nonempty := ⟨0, by simp⟩
    have hd : Disjoint ({0} : Set ℕ) {2} := by simp
    rw [natAltMinusChargeWitness, hitIndicator_of_nonempty hn, hitIndicator_of_disjoint hd]
    norm_num
  have h_one : natAltMinusChargeWitness {1} = 1 := by
    have hn : (({1} : Set ℕ) ∩ {0, 1}).Nonempty := ⟨1, by simp⟩
    have hd : Disjoint ({1} : Set ℕ) {2} := by simp
    rw [natAltMinusChargeWitness, hitIndicator_of_nonempty hn, hitIndicator_of_disjoint hd]
    norm_num
  have h_pair : natAltMinusChargeWitness ({0} ∪ {1}) = 1 := by
    have hn : ((({0} : Set ℕ) ∪ {1}) ∩ {0, 1}).Nonempty := ⟨0, by simp⟩
    have hd : Disjoint (({0} : Set ℕ) ∪ {1}) {2} := by simp
    rw [natAltMinusChargeWitness, hitIndicator_of_nonempty hn, hitIndicator_of_disjoint hd]
    norm_num
  have hnot_mono : ¬ MonotoneOn natAltMinusChargeWitness Set.univ := fun hm ↦ by
    have hle := hm (Set.mem_univ ∅) (Set.mem_univ {2}) (Set.empty_subset {2})
    linarith
  refine ⟨hbdd₁.sub hbdd₂, hnot_mono, fun ha ↦ ?_, fun hc ↦ ?_,
    fun halt ↦ hnot_mono (halt.monotoneOn isSetAlgebra_univ),
    ⟨hitIndicator {0, 1}, hitIndicator {2}, isInfAlternatingOn_hitIndicator Set.univ {0, 1},
      isNonnegChargeOn_hitIndicator_singleton 2, fun _ _ ↦ rfl⟩⟩
  · have hle := ha (Set.mem_univ ∅) (Set.mem_univ {0}) (Set.empty_subset {0})
    linarith
  · have hdj : Disjoint ({0} : Set ℕ) {1} := by simp
    have heq := hc.disjoint_union (Set.mem_univ {0}) (Set.mem_univ {1}) hdj
    linarith

end MeasureTheory

end
