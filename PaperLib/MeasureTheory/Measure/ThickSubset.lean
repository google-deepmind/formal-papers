module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Compactness.CompactSystem

/-!
# Embedded Measure Subspaces, Thick Subsets, Marczewski Compactness, and Perfect Measures

This module develops four classical measure-theoretic notions on arbitrary measurable spaces
`(Y, 𝒞)`:

1. **Embedded measurable and measure subspaces** (`MeasureTheory.IsEmbeddedMeasurableSubset`,
   `MeasureTheory.IsEmbeddedMeasureSubspace`): trace families `ℬ = {C ∩ X : C ∈ 𝒞}`, the bridge
   to `Subtype.instMeasurableSpace`, and subspace measures with `μ ((↑) ⁻¹' C) = lam C`.
2. **Inner measure and thick subsets (Halmos's thick-subset subspace theorem)**
   (`MeasureTheory.innerMeasure`, `MeasureTheory.IsThickSubset`,
   `MeasureTheory.IsThickSubset.inducedMeasure`): full outer measure subsets and
   existence/uniqueness of the embedded subspace measure
   (`MeasureTheory.isThickSubset_iff_exists_isEmbeddedMeasureSubspace`).
3. **Marczewski compact classes and compact measures** (`MeasureTheory.IsMarczewskiCompactClass`,
   `MeasureTheory.IsMarczewskiCompactMeasure`): countable finite-intersection-property compact
   classes (bridged to `IsCompactSystem`) and inner approximation of measurable sets, including the
   `ε`-approximation characterization for finite measures.
4. **Perfect measure spaces** (`MeasureTheory.IsPerfectMeasure`): Gnedenko–Kolmogorov–Marczewski
   perfection, the Marczewski–Ryll-Nardzewski theorem that every finite Marczewski-compact measure
   is perfect (`MeasureTheory.IsMarczewskiCompactMeasure.isPerfectMeasure`), and concrete
   `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `MeasureTheory.IsEmbeddedMeasurableSubset`, `MeasureTheory.isEmbeddedMeasurableSubset_def`,
  `MeasureTheory.isEmbeddedMeasurableSubset_iff`,
  `MeasureTheory.isEmbeddedMeasurableSubset_image_val_subtype`,
  `MeasureTheory.isEmbeddedMeasurableSubset_iff_image_val_subtype`
- `MeasureTheory.IsEmbeddedMeasureSubspace`, `MeasureTheory.isEmbeddedMeasureSubspace_def`,
  `MeasureTheory.isEmbeddedMeasureSubspace_iff`, `MeasureTheory.IsEmbeddedMeasureSubspace.refl`,
  `MeasureTheory.IsEmbeddedMeasureSubspace.measurableSpace_eq`,
  `MeasureTheory.IsEmbeddedMeasureSubspace.measure_preimage`,
  `MeasureTheory.IsEmbeddedMeasureSubspace.measure_univ`,
  `MeasureTheory.IsEmbeddedMeasureSubspace.isFiniteMeasure`,
  `MeasureTheory.IsEmbeddedMeasureSubspace.isProbabilityMeasure`,
  `MeasureTheory.IsEmbeddedMeasureSubspace.map_val`,
  `MeasureTheory.IsEmbeddedMeasureSubspace.trans`
- `MeasureTheory.innerMeasure`, `MeasureTheory.innerMeasure_def`,
  `MeasureTheory.innerMeasure_mono`, `MeasureTheory.innerMeasure_le`,
  `MeasureTheory.innerMeasure_eq_of_measurableSet`, `MeasureTheory.innerMeasure_empty`,
  `MeasureTheory.innerMeasure_eq_zero_iff`
- `MeasureTheory.IsThickSubset`, `MeasureTheory.isThickSubset_def`,
  `MeasureTheory.isThickSubset_iff`,
  `MeasureTheory.isThickSubset_iff_innerMeasure_compl_eq_zero`,
  `MeasureTheory.IsThickSubset.measure_eq_of_inter_eq`,
  `MeasureTheory.IsThickSubset.measure_eq_of_preimage_eq`,
  `MeasureTheory.IsThickSubset.inducedMeasure`,
  `MeasureTheory.IsThickSubset.inducedMeasure_preimage`,
  `MeasureTheory.IsThickSubset.isEmbeddedMeasureSubspace_inducedMeasure`,
  `MeasureTheory.IsThickSubset.inducedMeasure_unique`,
  `MeasureTheory.isThickSubset_iff_exists_isEmbeddedMeasureSubspace`,
  `MeasureTheory.isThickSubset_iff_existsUnique_isEmbeddedMeasureSubspace`,
  `MeasureTheory.IsThickSubset.of_ae_mem`, `MeasureTheory.IsThickSubset.univ`,
  `MeasureTheory.IsThickSubset.measure_eq_univ`
- `MeasureTheory.IsMarczewskiCompactClass`, `MeasureTheory.isMarczewskiCompactClass_def`,
  `MeasureTheory.isMarczewskiCompactClass_iff`,
  `MeasureTheory.isMarczewskiCompactClass_iff_isCompactSystem`,
  `MeasureTheory.IsMarczewskiCompactMeasure`, `MeasureTheory.isMarczewskiCompactMeasure_def`,
  `MeasureTheory.isMarczewskiCompactMeasure_iff`,
  `MeasureTheory.isMarczewskiCompactMeasure_iff_forall_eps`,
  `MeasureTheory.isMarczewskiCompactMeasure_dirac`
- `MeasureTheory.IsPerfectMeasure`, `MeasureTheory.isPerfectMeasure_def`,
  `MeasureTheory.isPerfectMeasure_iff`, `MeasureTheory.isPerfectMeasure_dirac`,
  `MeasureTheory.IsMarczewskiCompactMeasure.isPerfectMeasure`
- `MeasureTheory.exists_isThickSubset_dirac_bool`,
  `MeasureTheory.exists_not_isThickSubset_dirac_bool`,
  `MeasureTheory.exists_isMarczewskiCompactClass_nat`,
  `MeasureTheory.exists_not_isMarczewskiCompactClass_nat`,
  `MeasureTheory.exists_isMarczewskiCompactMeasure_and_isPerfectMeasure_real`
-/

@[expose] public section

open Set Filter Function
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Embedded Measurable and Measure Subspaces -/

section EmbeddedSubspace

variable {Y : Type*} [MeasurableSpace Y]

/-- A subset `X ⊆ Y` with family `ℬ ⊆ 𝒫(Y)` is an *embedded measurable subset* of `Y` when
`ℬ = {C ∩ X : C ∈ 𝒞}`. -/
def IsEmbeddedMeasurableSubset (X : Set Y) (ℬ : Set (Set Y)) : Prop :=
  ℬ = (fun C : Set Y ↦ C ∩ X) '' {C : Set Y | MeasurableSet C}

theorem isEmbeddedMeasurableSubset_def (X : Set Y) (ℬ : Set (Set Y)) :
    IsEmbeddedMeasurableSubset X ℬ =
      (ℬ = (fun C : Set Y ↦ C ∩ X) '' {C : Set Y | MeasurableSet C}) := rfl

@[simp, grind =]
theorem isEmbeddedMeasurableSubset_iff {X : Set Y} {ℬ : Set (Set Y)} :
    IsEmbeddedMeasurableSubset X ℬ ↔
      ℬ = (fun C : Set Y ↦ C ∩ X) '' {C : Set Y | MeasurableSet C} := Iff.rfl

theorem IsEmbeddedMeasurableSubset.mem_iff {X : Set Y} {ℬ : Set (Set Y)}
    (hℬ : IsEmbeddedMeasurableSubset X ℬ) {A : Set Y} :
    A ∈ ℬ ↔ ∃ C : Set Y, MeasurableSet C ∧ C ∩ X = A := by rw [hℬ, mem_image]; rfl

/-- The `Subtype.val`-image of `Subtype.instMeasurableSpace` equals `{C ∩ X : C ∈ 𝒞}` and
realizes `X` as an embedded measurable subset of `Y`. -/
theorem isEmbeddedMeasurableSubset_image_val_subtype (X : Set Y) :
    IsEmbeddedMeasurableSubset X (((fun B : Set X ↦ ((↑) : X → Y) '' B) ''
      {B : Set X | MeasurableSet B})) := by
  ext A; simp only [mem_image, mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, by rw [Subtype.image_preimage_coe, inter_comm]⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨((↑) : X → Y) ⁻¹' C, ⟨C, hC, rfl⟩,
      by rw [Subtype.image_preimage_coe, inter_comm]⟩

/-- `ℬ` makes `X` an embedded measurable subset iff `ℬ` is the `Subtype.val`-image of
`Subtype.instMeasurableSpace`. -/
theorem isEmbeddedMeasurableSubset_iff_image_val_subtype {X : Set Y} {ℬ : Set (Set Y)} :
    IsEmbeddedMeasurableSubset X ℬ ↔
      ℬ = (fun B : Set X ↦ ((↑) : X → Y) '' B) '' {B : Set X | MeasurableSet B} := by
  rw [isEmbeddedMeasurableSubset_iff, ← isEmbeddedMeasurableSubset_image_val_subtype X]

/-- Every set in an embedded measurable subset family `ℬ` on `X` is contained in `X`. -/
theorem IsEmbeddedMeasurableSubset.subset_of_mem {X : Set Y} {ℬ : Set (Set Y)}
    (hℬ : IsEmbeddedMeasurableSubset X ℬ) {A : Set Y} (hA : A ∈ ℬ) : A ⊆ X := by
  rcases hℬ.mem_iff.mp hA with ⟨_, _, rfl⟩; exact inter_subset_right

/-- A subset `X ⊆ Y` with measurable space `mX` and measure `μ` is an *embedded measure subspace*
of `(Y, lam)` if `mX = Subtype.instMeasurableSpace` and `μ ((↑) ⁻¹' C) = lam C` for measurable
`C`. -/
def IsEmbeddedMeasureSubspace (X : Set Y) (lam : Measure Y)
    [mX : MeasurableSpace X] (μ : Measure X) : Prop :=
  mX = Subtype.instMeasurableSpace ∧
    ∀ C : Set Y, MeasurableSet C → μ (((↑) : X → Y) ⁻¹' C) = lam C

theorem isEmbeddedMeasureSubspace_def (X : Set Y) (lam : Measure Y)
    [mX : MeasurableSpace X] (μ : Measure X) :
    IsEmbeddedMeasureSubspace X lam μ =
      (mX = Subtype.instMeasurableSpace ∧
        ∀ C : Set Y, MeasurableSet C → μ (((↑) : X → Y) ⁻¹' C) = lam C) := rfl

@[simp, grind =]
theorem isEmbeddedMeasureSubspace_iff {X : Set Y} {lam : Measure Y}
    [mX : MeasurableSpace X] {μ : Measure X} :
    IsEmbeddedMeasureSubspace X lam μ ↔
      mX = Subtype.instMeasurableSpace ∧
        ∀ C : Set Y, MeasurableSet C → μ (((↑) : X → Y) ⁻¹' C) = lam C := Iff.rfl

/-- The measurable space of an embedded measure subspace equals `Subtype.instMeasurableSpace`. -/
theorem IsEmbeddedMeasureSubspace.measurableSpace_eq {X : Set Y} {lam : Measure Y}
    [mX : MeasurableSpace X] {μ : Measure X} (h : IsEmbeddedMeasureSubspace X lam μ) :
    mX = Subtype.instMeasurableSpace := h.1

/-- An embedded measure subspace agrees with the ambient measure on preimages of measurable sets. -/
theorem IsEmbeddedMeasureSubspace.measure_preimage {X : Set Y} {lam : Measure Y}
    [MeasurableSpace X] {μ : Measure X} (h : IsEmbeddedMeasureSubspace X lam μ)
    {C : Set Y} (hC : MeasurableSet C) : μ (((↑) : X → Y) ⁻¹' C) = lam C := h.2 C hC

/-- An embedded measure subspace has the same total mass as the ambient measure space. -/
theorem IsEmbeddedMeasureSubspace.measure_univ {X : Set Y} {lam : Measure Y}
    [MeasurableSpace X] {μ : Measure X} (h : IsEmbeddedMeasureSubspace X lam μ) :
    μ univ = lam univ := by
  simpa only [preimage_univ] using h.measure_preimage MeasurableSet.univ

/-- Any measure subspace embedded in a finite measure space is finite. -/
theorem IsEmbeddedMeasureSubspace.isFiniteMeasure {X : Set Y} {lam : Measure Y}
    [IsFiniteMeasure lam] [MeasurableSpace X] {μ : Measure X}
    (h : IsEmbeddedMeasureSubspace X lam μ) : IsFiniteMeasure μ :=
  ⟨h.measure_univ ▸ measure_lt_top lam univ⟩

/-- Any measure subspace embedded in a probability measure space is a probability measure. -/
theorem IsEmbeddedMeasureSubspace.isProbabilityMeasure {X : Set Y} {lam : Measure Y}
    [IsProbabilityMeasure lam] [MeasurableSpace X] {μ : Measure X}
    (h : IsEmbeddedMeasureSubspace X lam μ) : IsProbabilityMeasure μ :=
  ⟨h.measure_univ.trans MeasureTheory.measure_univ⟩

/-- Reflexivity: `univ : Set Y` equipped with `lam.comap (↑)` is an embedded measure subspace. -/
theorem IsEmbeddedMeasureSubspace.refl (lam : Measure Y) :
    IsEmbeddedMeasureSubspace (univ : Set Y) lam
      (lam.comap (fun x : (univ : Set Y) ↦ (x : Y))) := by
  refine ⟨rfl, fun C _ ↦ ?_⟩
  rw [comap_subtypeVal_apply MeasurableSet.univ, Subtype.image_preimage_coe, univ_inter]

/-- Pushforward of an embedded subspace measure along `Subtype.val` recovers the ambient measure. -/
theorem IsEmbeddedMeasureSubspace.map_val {X : Set Y} {lam : Measure Y}
    {μ : @Measure X Subtype.instMeasurableSpace} (h : IsEmbeddedMeasureSubspace X lam μ) :
    μ.map ((↑) : X → Y) = lam := by
  ext C hC; rw [Measure.map_apply measurable_subtypeVal hC, h.measure_preimage hC]

/-- Transitivity of embedded measure subspaces along nested inclusions `X ⊆ Z ⊆ Y`. -/
theorem IsEmbeddedMeasureSubspace.trans {X Z : Set Y} (hXZ : X ⊆ Z) {lam : Measure Y}
    {ν : @Measure Z Subtype.instMeasurableSpace} {μ : @Measure X Subtype.instMeasurableSpace}
    (hZ : IsEmbeddedMeasureSubspace Z lam ν)
    (hX : ∀ D : Set Z, MeasurableSet D → μ (inclusion hXZ ⁻¹' D) = ν D) :
    IsEmbeddedMeasureSubspace X lam μ := by
  refine ⟨rfl, fun C hC ↦ ?_⟩
  have hpre : ((↑) : X → Y) ⁻¹' C = inclusion hXZ ⁻¹' (((↑) : Z → Y) ⁻¹' C) := rfl
  rw [hpre, hX _ (measurable_subtypeVal hC), hZ.measure_preimage hC]

end EmbeddedSubspace

/-! ### 2. Inner Measure, Thick Subsets, and Halmos's Thick-Subset Subspace Theorem -/

section InnerMeasureAndThickSubset

variable {Y : Type*} [MeasurableSpace Y]

/-- The inner measure `λ_*(A)` induced by `lam`, defined as the supremum of `lam C` over all
measurable subsets `C ⊆ A`. -/
noncomputable def innerMeasure (lam : Measure Y) (A : Set Y) : ℝ≥0∞ :=
  ⨆ (C : Set Y) (_ : MeasurableSet C) (_ : C ⊆ A), lam C

theorem innerMeasure_def (lam : Measure Y) (A : Set Y) :
    innerMeasure lam A = ⨆ (C : Set Y) (_ : MeasurableSet C) (_ : C ⊆ A), lam C := rfl

/-- Monotonicity of `MeasureTheory.innerMeasure` with respect to set inclusion. -/
theorem innerMeasure_mono (lam : Measure Y) {A B : Set Y} (hAB : A ⊆ B) :
    innerMeasure lam A ≤ innerMeasure lam B :=
  iSup₂_le fun C hC ↦ iSup_le fun hCA ↦
    le_iSup_of_le C <| le_iSup_of_le hC <| le_iSup_of_le (hCA.trans hAB) le_rfl

/-- The inner measure of any set is bounded above by its outer measure `lam A`. -/
theorem innerMeasure_le (lam : Measure Y) (A : Set Y) : innerMeasure lam A ≤ lam A :=
  iSup₂_le fun _ _ ↦ iSup_le fun hCA ↦ measure_mono hCA

/-- On any measurable set `C`, the inner measure agrees with `lam C`. -/
@[simp, grind =]
theorem innerMeasure_eq_of_measurableSet (lam : Measure Y) {C : Set Y} (hC : MeasurableSet C) :
    innerMeasure lam C = lam C :=
  le_antisymm (innerMeasure_le lam C) <|
    le_iSup_of_le C <| le_iSup_of_le hC <| le_iSup_of_le Subset.rfl le_rfl

/-- The inner measure of the empty set is `0`. -/
@[grind =]
theorem innerMeasure_empty (lam : Measure Y) : innerMeasure lam ∅ = 0 := by
  rw [innerMeasure_eq_of_measurableSet lam MeasurableSet.empty, measure_empty]

/-- The inner measure of `A` vanishes if and only if every measurable subset of `A` is null. -/
@[simp, grind =]
theorem innerMeasure_eq_zero_iff (lam : Measure Y) (A : Set Y) :
    innerMeasure lam A = 0 ↔ ∀ C : Set Y, MeasurableSet C → C ⊆ A → lam C = 0 := by
  simp only [innerMeasure_def, ENNReal.iSup_eq_zero]

/-- A subset `X ⊆ Y` is *thick* (of full outer measure) for `lam` if every measurable subset of
`Xᶜ` has `lam`-measure `0`. -/
def IsThickSubset (lam : Measure Y) (X : Set Y) : Prop :=
  ∀ C : Set Y, MeasurableSet C → C ⊆ Xᶜ → lam C = 0

theorem isThickSubset_def (lam : Measure Y) (X : Set Y) :
    IsThickSubset lam X = ∀ C : Set Y, MeasurableSet C → C ⊆ Xᶜ → lam C = 0 := rfl

@[simp, grind =]
theorem isThickSubset_iff {lam : Measure Y} {X : Set Y} :
    IsThickSubset lam X ↔ ∀ C : Set Y, MeasurableSet C → C ⊆ Xᶜ → lam C = 0 := Iff.rfl

/-- A subset `X` is thick for `lam` if and only if its complement has inner measure `0`. -/
theorem isThickSubset_iff_innerMeasure_compl_eq_zero {lam : Measure Y} {X : Set Y} :
    IsThickSubset lam X ↔ innerMeasure lam Xᶜ = 0 := (innerMeasure_eq_zero_iff lam Xᶜ).symm

/-- Monotonicity of thickness: every superset of a thick subset is thick. -/
theorem IsThickSubset.mono {lam : Measure Y} {X Z : Set Y}
    (hX : IsThickSubset lam X) (hXZ : X ⊆ Z) : IsThickSubset lam Z :=
  fun C hC hCZ ↦ hX C hC (hCZ.trans (compl_subset_compl.mpr hXZ))

/-- The whole space `univ` is thick for every measure. -/
theorem IsThickSubset.univ (lam : Measure Y) : IsThickSubset lam Set.univ := fun C _ hC ↦ by
  rw [compl_univ, subset_empty_iff] at hC; rw [hC, measure_empty]

/-- Every almost-everywhere full subset is thick. -/
theorem IsThickSubset.of_ae_mem {lam : Measure Y} {X : Set Y} (hX : ∀ᵐ y ∂lam, y ∈ X) :
    IsThickSubset lam X := fun _ _ hC ↦ measure_mono_null hC (mem_ae_iff.mp hX)

/-- Any thick subset has outer measure equal to `lam univ`. -/
theorem IsThickSubset.measure_eq_univ {lam : Measure Y} {X : Set Y} (hX : IsThickSubset lam X) :
    lam X = lam Set.univ := by
  refine le_antisymm (measure_mono (subset_univ X)) ?_
  obtain ⟨T, hXT, hTm, hTlam⟩ := exists_measurable_superset lam X
  have hTc : lam Tᶜ = 0 := hX Tᶜ hTm.compl (compl_subset_compl.mpr hXT)
  calc
    lam Set.univ ≤ lam T + lam Tᶜ := by
      simpa only [union_compl_self] using measure_union_le (μ := lam) T Tᶜ
    _ = lam X := by rw [hTlam, hTc, add_zero]

/-- If `X` is thick for `lam`, measurable sets with the same trace on `X` have equal measure. -/
theorem IsThickSubset.measure_eq_of_inter_eq {lam : Measure Y} {X : Set Y}
    (hX : IsThickSubset lam X) {C₁ C₂ : Set Y}
    (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂) (heq : C₁ ∩ X = C₂ ∩ X) :
    lam C₁ = lam C₂ := by
  have hle : ∀ {A B : Set Y},
      MeasurableSet A → MeasurableSet B → A ∩ X = B ∩ X → lam A ≤ lam B :=
    fun {A B} hA hB hAB ↦ by
      have hdiff : lam (A \ B) = 0 := hX (A \ B) (hA.diff hB) fun y ⟨hyA, hyB⟩ hyX ↦
        hyB (hAB ▸ ⟨hyA, hyX⟩ : y ∈ B ∩ X).1
      calc
        lam A ≤ lam (B ∪ (A \ B)) := measure_mono fun y hy ↦ by
          by_cases hyB : y ∈ B
          · exact Or.inl hyB
          · exact Or.inr ⟨hy, hyB⟩
        _ ≤ lam B + lam (A \ B) := measure_union_le B (A \ B)
        _ = lam B := by rw [hdiff, add_zero]
  exact le_antisymm (hle hC₁ hC₂ heq) (hle hC₂ hC₁ heq.symm)

/-- Preimage version of `IsThickSubset.measure_eq_of_inter_eq`: measurable sets with equal
preimage under `Subtype.val : X → Y` have equal `lam`-measure. -/
theorem IsThickSubset.measure_eq_of_preimage_eq {lam : Measure Y} {X : Set Y}
    (hX : IsThickSubset lam X) {C₁ C₂ : Set Y}
    (hC₁ : MeasurableSet C₁) (hC₂ : MeasurableSet C₂)
    (heq : ((↑) : X → Y) ⁻¹' C₁ = ((↑) : X → Y) ⁻¹' C₂) :
    lam C₁ = lam C₂ := by
  refine hX.measure_eq_of_inter_eq hC₁ hC₂ ?_
  have himg := congrArg (fun S : Set X ↦ ((↑) : X → Y) '' S) heq
  simpa only [Subtype.image_preimage_coe, inter_comm] using himg

/-- For a thick subset `X` of `(Y, lam)`, `hX.inducedMeasure` is the canonical measure on
`(X, Subtype.instMeasurableSpace)` assigning `lam C` to `Subtype.val ⁻¹' C`. -/
noncomputable def IsThickSubset.inducedMeasure {lam : Measure Y} {X : Set Y}
    (hX : IsThickSubset lam X) : @Measure X Subtype.instMeasurableSpace :=
  Measure.ofMeasurable
    (fun _ hs ↦ lam (Classical.choose (MeasurableSpace.measurableSet_comap.mp hs)))
    (by
      have hspec := Classical.choose_spec
        (MeasurableSpace.measurableSet_comap.mp (MeasurableSet.empty (α := X)))
      rw [hX.measure_eq_of_preimage_eq hspec.1 MeasurableSet.empty hspec.2, measure_empty])
    (by
      intro f hf hd
      let C : ℕ → Set Y := fun n ↦
        Classical.choose (MeasurableSpace.measurableSet_comap.mp (hf n))
      have hCm : ∀ n, MeasurableSet (C n) :=
        fun n ↦ (Classical.choose_spec (MeasurableSpace.measurableSet_comap.mp (hf n))).1
      have hCeq : ∀ n, ((↑) : X → Y) ⁻¹' (C n) = f n :=
        fun n ↦ (Classical.choose_spec (MeasurableSpace.measurableSet_comap.mp (hf n))).2
      let D : ℕ → Set Y := disjointed C
      have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hCm
      have hDeq : ∀ n, ((↑) : X → Y) ⁻¹' (D n) = f n := fun n ↦ by
        ext x
        simp only [D, disjointed_eq_inter_compl, mem_preimage, mem_inter_iff, mem_iInter,
          mem_compl_iff]
        refine ⟨fun ⟨hxC, _⟩ ↦ ?_, fun hxf ↦ ⟨?_, fun k hkn hxk ↦ ?_⟩⟩
        · change x ∈ ((↑) : X → Y) ⁻¹' (C n) at hxC; rwa [hCeq n] at hxC
        · change x ∈ ((↑) : X → Y) ⁻¹' (C n); rwa [hCeq n]
        · change x ∈ ((↑) : X → Y) ⁻¹' (C k) at hxk; rw [hCeq k] at hxk
          exact Set.disjoint_left.mp (hd (ne_of_lt hkn)) hxk hxf
      have hspecU := Classical.choose_spec
        (MeasurableSpace.measurableSet_comap.mp (MeasurableSet.iUnion hf))
      have hUeq : ((↑) : X → Y) ⁻¹' (⋃ n, D n) = ⋃ n, f n := by
        rw [preimage_iUnion]; exact iUnion_congr hDeq
      calc
        lam (Classical.choose (MeasurableSpace.measurableSet_comap.mp (MeasurableSet.iUnion hf)))
            = lam (⋃ n, D n) :=
          hX.measure_eq_of_preimage_eq hspecU.1 (MeasurableSet.iUnion hDm)
            (hspecU.2.trans hUeq.symm)
        _ = ∑' n, lam (D n) := measure_iUnion (disjoint_disjointed C) hDm
        _ = ∑' n, lam (C n) := tsum_congr fun n ↦
          hX.measure_eq_of_preimage_eq (hDm n) (hCm n) ((hDeq n).trans (hCeq n).symm))

/-- On the preimage of any measurable set `C ⊆ Y`, `hX.inducedMeasure` agrees with `lam C`. -/
@[simp, grind =]
theorem IsThickSubset.inducedMeasure_preimage {lam : Measure Y} {X : Set Y}
    (hX : IsThickSubset lam X) {C : Set Y} (hC : MeasurableSet C) :
    hX.inducedMeasure (((↑) : X → Y) ⁻¹' C) = lam C := by
  have hs : MeasurableSet (((↑) : X → Y) ⁻¹' C) := measurable_subtypeVal hC
  rw [IsThickSubset.inducedMeasure, Measure.ofMeasurable_apply _ hs]
  have hspec := Classical.choose_spec (MeasurableSpace.measurableSet_comap.mp hs)
  exact hX.measure_eq_of_preimage_eq hspec.1 hC hspec.2

/-- The induced measure `hX.inducedMeasure` makes `X` an embedded measure subspace of `(Y, lam)`. -/
theorem IsThickSubset.isEmbeddedMeasureSubspace_inducedMeasure {lam : Measure Y} {X : Set Y}
    (hX : IsThickSubset lam X) : IsEmbeddedMeasureSubspace X lam hX.inducedMeasure :=
  ⟨rfl, fun _ hC ↦ hX.inducedMeasure_preimage hC⟩

/-- Uniqueness of the embedded subspace measure on a thick subset `X`. -/
theorem IsThickSubset.inducedMeasure_unique {lam : Measure Y} {X : Set Y}
    (hX : IsThickSubset lam X) {μ : @Measure X Subtype.instMeasurableSpace}
    (hμ : IsEmbeddedMeasureSubspace X lam μ) : μ = hX.inducedMeasure := by
  ext B hB; rcases MeasurableSpace.measurableSet_comap.mp hB with ⟨C, hC, rfl⟩
  rw [hμ.measure_preimage hC, hX.inducedMeasure_preimage hC]

/-- Every embedded measure subspace is thick in the ambient measure space. -/
theorem isThickSubset_of_isEmbeddedMeasureSubspace {lam : Measure Y} {X : Set Y}
    [MeasurableSpace X] {μ : Measure X} (h : IsEmbeddedMeasureSubspace X lam μ) :
    IsThickSubset lam X := fun C hC hCX ↦ by
  have hpre : ((↑) : X → Y) ⁻¹' C = ∅ := by
    ext ⟨y, hyX⟩; simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact fun hyC ↦ hCX hyC hyX
  rw [← h.measure_preimage hC, hpre, measure_empty]

/-- **Halmos's thick-subset subspace theorem**: `X ⊆ Y` is thick for `lam` iff there exists a
measure `μ` on `(X, Subtype.instMeasurableSpace)` making `(X, μ)` an embedded measure subspace of
`(Y, lam)`. -/
theorem isThickSubset_iff_exists_isEmbeddedMeasureSubspace {lam : Measure Y} {X : Set Y} :
    IsThickSubset lam X ↔
      ∃ μ : @Measure X Subtype.instMeasurableSpace, IsEmbeddedMeasureSubspace X lam μ :=
  ⟨fun hX ↦ ⟨hX.inducedMeasure, hX.isEmbeddedMeasureSubspace_inducedMeasure⟩,
    fun ⟨_, hμ⟩ ↦ isThickSubset_of_isEmbeddedMeasureSubspace hμ⟩

/-- Uniqueness-packaged **Halmos's thick-subset subspace theorem**: `X ⊆ Y` is thick for `lam` iff
there exists a unique measure `μ` on `(X, Subtype.instMeasurableSpace)` realizing `X` as an
embedded measure subspace of `(Y, lam)`. -/
theorem isThickSubset_iff_existsUnique_isEmbeddedMeasureSubspace {lam : Measure Y} {X : Set Y} :
    IsThickSubset lam X ↔
      ∃! μ : @Measure X Subtype.instMeasurableSpace, IsEmbeddedMeasureSubspace X lam μ :=
  ⟨fun hX ↦ ⟨hX.inducedMeasure, hX.isEmbeddedMeasureSubspace_inducedMeasure,
      fun _ hμ ↦ hX.inducedMeasure_unique hμ⟩,
    fun ⟨_, hμ, _⟩ ↦ isThickSubset_of_isEmbeddedMeasureSubspace hμ⟩

end InnerMeasureAndThickSubset

/-! ### 3. Marczewski Compact Classes, Compact Measures, and Perfect Measures -/

section MarczewskiCompactClass

variable {Y : Type*}

/-- A family `𝒦 : Set (Set Y)` is a *Marczewski compact class* if every countable sequence
in `𝒦` with the finite intersection property has nonempty intersection. -/
def IsMarczewskiCompactClass (𝒦 : Set (Set Y)) : Prop :=
  ∀ K : ℕ → Set Y, (∀ n, K n ∈ 𝒦) →
    (∀ s : Finset ℕ, (⋂ i ∈ s, K i).Nonempty) → (⋂ n, K n).Nonempty

theorem isMarczewskiCompactClass_def (𝒦 : Set (Set Y)) :
    IsMarczewskiCompactClass 𝒦 =
      (∀ K : ℕ → Set Y, (∀ n, K n ∈ 𝒦) →
        (∀ s : Finset ℕ, (⋂ i ∈ s, K i).Nonempty) → (⋂ n, K n).Nonempty) := rfl

@[simp, grind =]
theorem isMarczewskiCompactClass_iff {𝒦 : Set (Set Y)} :
    IsMarczewskiCompactClass 𝒦 ↔
      ∀ K : ℕ → Set Y, (∀ n, K n ∈ 𝒦) →
        (∀ s : Finset ℕ, (⋂ i ∈ s, K i).Nonempty) → (⋂ n, K n).Nonempty := Iff.rfl

/-- Equivalence between `MeasureTheory.IsMarczewskiCompactClass` and Mathlib's `IsCompactSystem`. -/
theorem isMarczewskiCompactClass_iff_isCompactSystem {𝒦 : Set (Set Y)} :
    IsMarczewskiCompactClass 𝒦 ↔ IsCompactSystem 𝒦 := by
  rw [isMarczewskiCompactClass_iff, IsCompactSystem.iff_nonempty_iInter]
  refine ⟨fun h K hK hne ↦ h K hK fun s ↦ ?_, fun h K hK hne ↦ h K hK fun n ↦ ?_⟩
  · by_cases hs : s.Nonempty
    · exact (hne (s.max' hs)).mono fun y hy ↦
        mem_iInter₂.mpr fun i hi ↦ (mem_dissipate.mp hy) i (Finset.le_max' s i hi)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; exact (hne 0).mono (by simp)
  · exact (hne (Finset.range (n + 1))).mono fun y hy ↦ mem_dissipate.mpr fun i hi ↦
      mem_iInter₂.mp hy i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Any subfamily of a Marczewski compact class is a Marczewski compact class. -/
theorem IsMarczewskiCompactClass.mono {𝒦 ℒ : Set (Set Y)}
    (hℒ : IsMarczewskiCompactClass ℒ) (hsub : 𝒦 ⊆ ℒ) : IsMarczewskiCompactClass 𝒦 :=
  fun K hK hne ↦ hℒ K (fun n ↦ hsub (hK n)) hne

/-- The collection of finite subsets of `Y` forms a Marczewski compact class. -/
theorem isMarczewskiCompactClass_finite (Y : Type*) :
    IsMarczewskiCompactClass {K : Set Y | K.Finite} := by
  intro K hK hne; by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
  have hex : ∀ y ∈ K 0, ∃ n, y ∉ K n := fun y _ ↦ by
    by_contra hall; push Not at hall
    have hmem : y ∈ ⋂ n, K n := mem_iInter.mpr hall; rw [hempty] at hmem; exact hmem
  classical
  let s : Finset ℕ := insert 0 ((hK 0).toFinset.image fun y ↦
    if hy : y ∈ K 0 then Classical.choose (hex y hy) else 0)
  obtain ⟨y, hy⟩ := hne s
  have hy0 : y ∈ K 0 := mem_iInter₂.mp hy 0 (Finset.mem_insert_self 0 _)
  let n₀ := Classical.choose (hex y hy0)
  have hn₀_mem : n₀ ∈ s := Finset.mem_insert_of_mem <|
    Finset.mem_image.mpr ⟨y, (hK 0).mem_toFinset.mpr hy0, by simp [n₀, hy0]⟩
  exact Classical.choose_spec (hex y hy0) (mem_iInter₂.mp hy n₀ hn₀_mem)

/-- In any Hausdorff space, the collection of compact subsets forms a Marczewski compact class. -/
theorem isMarczewskiCompactClass_isCompact (Y : Type*) [TopologicalSpace Y] [T2Space Y] :
    IsMarczewskiCompactClass {K : Set Y | IsCompact K} :=
  isMarczewskiCompactClass_iff_isCompactSystem.mpr (isCompactSystem_isCompact Y)

private lemma biUnion_finset_mem_supClosure {𝒦 : Set (Set Y)} {s : Finset ℤ}
    {K : ℤ → Set Y} (hK : ∀ m ∈ s, K m ∈ insert ∅ 𝒦) :
    (⋃ m ∈ s, K m) ∈ supClosure (insert ∅ 𝒦) := by
  classical
  by_cases hs : s.Nonempty
  · refine ⟨s.image K, hs.image K, ?_, ?_⟩
    · intro S hS; rcases Finset.mem_image.mp hS with ⟨m, hm, rfl⟩; exact hK m hm
    · rw [Finset.sup'_eq_sup, Finset.sup_id_set_eq_sUnion, Finset.coe_image, sUnion_image]; rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨{∅}, Finset.singleton_nonempty ∅, by simp, by simp⟩

end MarczewskiCompactClass

section MarczewskiAndPerfect

variable {Y : Type*} [MeasurableSpace Y]

/-- A measure `lam` on `(Y, 𝒞)` is *Marczewski-compact* if there exists a Marczewski compact
class `𝒦 ⊆ 𝒫(Y)` approximating every measurable set `C` from within via
`lam C = ⨆ (K ∈ 𝒦) (B : Set Y) (_ : MeasurableSet B) (_ : B ⊆ K) (_ : K ⊆ C), lam B`. -/
def IsMarczewskiCompactMeasure (lam : Measure Y) : Prop :=
  ∃ 𝒦 : Set (Set Y), IsMarczewskiCompactClass 𝒦 ∧
    ∀ C : Set Y, MeasurableSet C →
      lam C =
        ⨆ (K ∈ 𝒦) (B : Set Y) (_ : MeasurableSet B) (_ : B ⊆ K) (_ : K ⊆ C), lam B

theorem isMarczewskiCompactMeasure_def (lam : Measure Y) :
    IsMarczewskiCompactMeasure lam =
      (∃ 𝒦 : Set (Set Y), IsMarczewskiCompactClass 𝒦 ∧
        ∀ C : Set Y, MeasurableSet C →
          lam C =
            ⨆ (K ∈ 𝒦) (B : Set Y) (_ : MeasurableSet B) (_ : B ⊆ K) (_ : K ⊆ C),
              lam B) := rfl

@[simp, grind =]
theorem isMarczewskiCompactMeasure_iff {lam : Measure Y} :
    IsMarczewskiCompactMeasure lam ↔
      ∃ 𝒦 : Set (Set Y), IsMarczewskiCompactClass 𝒦 ∧
        ∀ C : Set Y, MeasurableSet C →
          lam C =
            ⨆ (K ∈ 𝒦) (B : Set Y) (_ : MeasurableSet B) (_ : B ⊆ K) (_ : K ⊆ C), lam B :=
  Iff.rfl

private lemma ennreal_sub_lt_of_sub_lt {a b c : ℝ≥0∞}
    (ha : a ≠ ∞) (hba : b ≤ a) (hlt : a - c < b) : a - b < c := by
  by_cases hc : c = ∞
  · exact hc ▸ lt_of_le_of_lt tsub_le_self ha.lt_top
  · refine ENNReal.sub_lt_of_lt_add hba ?_
    have h1 : a < b + c := by
      by_contra hnot; push Not at hnot
      exact not_lt_of_ge ((ENNReal.le_sub_iff_add_le_right hc (le_add_self.trans hnot)).mpr hnot)
        hlt
    rwa [add_comm] at h1

/-- For a finite measure `lam`, Marczewski compactness is equivalent to the `ε`-approximation form:
there exists a Marczewski compact class `𝒦` such that for every measurable `C` and `ε > 0`,
there exist `K ∈ 𝒦` and measurable `B` with `B ⊆ K ⊆ C` and `lam (C \ B) < ε`. -/
theorem isMarczewskiCompactMeasure_iff_forall_eps (lam : Measure Y) [IsFiniteMeasure lam] :
    IsMarczewskiCompactMeasure lam ↔
      ∃ 𝒦 : Set (Set Y), IsMarczewskiCompactClass 𝒦 ∧
        ∀ C : Set Y, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ K ∈ 𝒦, ∃ B : Set Y,
            MeasurableSet B ∧ B ⊆ K ∧ K ⊆ C ∧ lam (C \ B) < ε := by
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒦, h𝒦, happrox⟩
    refine ⟨insert ∅ 𝒦,
      isMarczewskiCompactClass_iff_isCompactSystem.mpr
        (isMarczewskiCompactClass_iff_isCompactSystem.mp h𝒦).insert_empty,
      fun C hC ε hε ↦ ?_⟩
    by_cases hC0 : lam C = 0
    · exact ⟨∅, mem_insert ∅ 𝒦, ∅, MeasurableSet.empty, Subset.rfl, empty_subset C,
        by rwa [sdiff_empty, hC0]⟩
    · have hlt : lam C - ε <
          ⨆ (K ∈ 𝒦) (B : Set Y) (_ : MeasurableSet B) (_ : B ⊆ K) (_ : K ⊆ C),
            lam B := by
        simpa only [← happrox C hC] using ENNReal.sub_lt_self (measure_ne_top lam C) hC0 hε.ne'
      simp only [lt_iSup_iff] at hlt
      rcases hlt with ⟨K, hK, B, hB, hBK, hKC, hltB⟩
      have hBC : B ⊆ C := hBK.trans hKC
      refine ⟨K, mem_insert_of_mem ∅ hK, B, hB, hBK, hKC, ?_⟩
      rw [measure_sdiff hBC hB.nullMeasurableSet (measure_ne_top lam B)]
      exact ennreal_sub_lt_of_sub_lt (measure_ne_top lam C) (measure_mono hBC) hltB
  · rintro ⟨𝒦, h𝒦, happrox⟩
    refine ⟨𝒦, h𝒦, fun C hC ↦ le_antisymm ?_
      (iSup₂_le fun _ _ ↦ iSup₂_le fun _ _ ↦ iSup₂_le fun hBK hKC ↦
        measure_mono (hBK.trans hKC))⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨K, hK, B, hB, hBK, hKC, hdiff⟩ := happrox C hC ε (ENNReal.coe_pos.mpr hε)
    have hle_sup : lam B ≤
        ⨆ (K ∈ 𝒦) (B : Set Y) (_ : MeasurableSet B) (_ : B ⊆ K) (_ : K ⊆ C), lam B :=
      le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le B <|
        le_iSup_of_le hB <| le_iSup_of_le hBK <| le_iSup_of_le hKC le_rfl
    have hsplit : lam C = lam B + lam (C \ B) := by
      have hs := measure_sdiff_add_inter C hB (μ := lam)
      rw [inter_eq_right.mpr (hBK.trans hKC), add_comm] at hs; exact hs.symm
    calc
      lam C = lam B + lam (C \ B) := hsplit
      _ ≤ lam B + ε := add_le_add_right hdiff.le _
      _ ≤ (⨆ (K ∈ 𝒦) (B : Set Y) (_ : MeasurableSet B) (_ : B ⊆ K) (_ : K ⊆ C),
            lam B) + ε := add_le_add_left hle_sup _

/-- Every Dirac measure `Measure.dirac a` is Marczewski-compact. -/
theorem isMarczewskiCompactMeasure_dirac (a : Y) :
    IsMarczewskiCompactMeasure (Measure.dirac a) := by
  refine ⟨{K : Set Y | a ∈ K}, fun K hK _ ↦ ⟨a, mem_iInter.mpr hK⟩,
    fun C hC ↦ le_antisymm ?_
      (iSup₂_le fun _ _ ↦ iSup₂_le fun _ _ ↦ iSup₂_le fun hBK hKC ↦
        measure_mono (hBK.trans hKC))⟩
  by_cases ha : a ∈ C
  · exact le_iSup_of_le C <| le_iSup_of_le ha <| le_iSup_of_le C <|
      le_iSup_of_le hC <| le_iSup_of_le Subset.rfl <| le_iSup_of_le Subset.rfl le_rfl
  · rw [Measure.dirac_apply' a hC, indicator_of_notMem ha]; exact zero_le

/-- A measure `lam` on `(Y, 𝒞)` is *perfect* if for every measurable `f : Y → ℝ` and every
`E ⊆ ℝ` with `MeasurableSet (f ⁻¹' E)`, there exists a Borel set `B ⊆ E` with
`lam (f ⁻¹' (E \ B)) = 0`. -/
def IsPerfectMeasure (lam : Measure Y) : Prop :=
  ∀ (f : Y → ℝ), Measurable f → ∀ E : Set ℝ, MeasurableSet (f ⁻¹' E) →
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ E ∧ lam (f ⁻¹' (E \ B)) = 0

theorem isPerfectMeasure_def (lam : Measure Y) :
    IsPerfectMeasure lam =
      (∀ (f : Y → ℝ), Measurable f → ∀ E : Set ℝ, MeasurableSet (f ⁻¹' E) →
        ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ E ∧ lam (f ⁻¹' (E \ B)) = 0) := rfl

@[simp, grind =]
theorem isPerfectMeasure_iff {lam : Measure Y} :
    IsPerfectMeasure lam ↔
      ∀ (f : Y → ℝ), Measurable f → ∀ E : Set ℝ, MeasurableSet (f ⁻¹' E) →
        ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ E ∧ lam (f ⁻¹' (E \ B)) = 0 := Iff.rfl

/-- Every Dirac measure `Measure.dirac a` is perfect. -/
theorem isPerfectMeasure_dirac (a : Y) : IsPerfectMeasure (Measure.dirac a) := by
  intro f hf E hE
  by_cases ha : f a ∈ E
  · refine ⟨{f a}, measurableSet_singleton (f a), singleton_subset_iff.mpr ha, ?_⟩
    rw [preimage_sdiff, Measure.dirac_apply' a (hE.diff (hf (measurableSet_singleton (f a))))]; simp
  · refine ⟨∅, MeasurableSet.empty, empty_subset E, ?_⟩
    rw [sdiff_empty, Measure.dirac_apply' a hE,
      indicator_of_notMem (by simpa [mem_preimage] using ha)]

private lemma exists_finset_dyadic_approx {lam : Measure Y} [IsFiniteMeasure lam]
    {𝒦 : Set (Set Y)}
    (happrox : ∀ C : Set Y, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K ∈ 𝒦, ∃ B : Set Y, MeasurableSet B ∧ B ⊆ K ∧ K ⊆ C ∧ lam (C \ B) < ε)
    {f : Y → ℝ} (hf : Measurable f) {E : Set ℝ} (hE : MeasurableSet (f ⁻¹' E))
    (n : ℕ) {δ : ℝ≥0∞} (hδ_pos : 0 < δ) (hδ_ne_top : δ ≠ ∞) :
    ∃ (s : Finset ℤ) (B K : ℤ → Set Y),
      (∀ m ∈ s, MeasurableSet (B m) ∧ K m ∈ insert ∅ 𝒦 ∧ B m ⊆ K m ∧
        K m ⊆ f ⁻¹' (E ∩ Icc ((m : ℝ) / (2 : ℝ) ^ n)
          (((m : ℝ) + 1) / (2 : ℝ) ^ n))) ∧
      lam ((f ⁻¹' E) \ (⋃ m ∈ s, B m)) < δ := by
  let I : ℤ → Set ℝ := fun m ↦
    Icc ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n)
  let e : ℕ → ℤ := Equiv.intEquivNat.symm
  have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ_pos.ne'
  have hI_univ : (⋃ m : ℤ, I m) = univ := by
    ext x; simp only [I, mem_iUnion, mem_univ, iff_true, mem_Icc]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact ⟨⌊x * (2 : ℝ) ^ n⌋, (div_le_iff₀ hpos).mpr (Int.floor_le _),
      (le_div_iff₀ hpos).mpr (le_of_lt (Int.lt_floor_add_one _))⟩
  have hmono : Monotone fun N : ℕ ↦ ⋃ k < N, f ⁻¹' (E ∩ I (e k)) := fun _ _ h _ hy ↦
    let ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy; mem_iUnion₂.mpr ⟨k, lt_of_lt_of_le hk h, hyk⟩
  have hiUnion_acc : (⋃ N : ℕ, ⋃ k < N, f ⁻¹' (E ∩ I (e k))) = f ⁻¹' E := by
    have h1 : (⋃ m : ℤ, f ⁻¹' (E ∩ I m)) = f ⁻¹' E := by
      rw [← preimage_iUnion, ← inter_iUnion, hI_univ, inter_univ]
    rw [← h1]; ext y; simp only [mem_iUnion]
    refine ⟨fun ⟨_, k, _, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := Equiv.intEquivNat.symm.surjective m
    exact ⟨k + 1, k, Nat.lt_succ_self k, by simpa [e, hk] using hm⟩
  obtain ⟨N, hN⟩ :
      ∃ N : ℕ, lam ((f ⁻¹' E) \ (⋃ k < N, f ⁻¹' (E ∩ I (e k)))) < δ / 2 := by
    by_cases h0 : lam (f ⁻¹' E) = 0
    · exact ⟨0, (measure_mono sdiff_subset).trans_lt (h0.symm ▸ hhalf)⟩
    · have hsup : lam (f ⁻¹' E) = ⨆ N : ℕ, lam (⋃ k < N, f ⁻¹' (E ∩ I (e k))) := by
        rw [← hiUnion_acc, hmono.measure_iUnion]
      obtain ⟨N, hN⟩ := lt_iSup_iff.mp <| show
          lam (f ⁻¹' E) - δ / 2 < ⨆ N : ℕ, lam (⋃ k < N, f ⁻¹' (E ∩ I (e k))) by
        simpa only [← hsup] using ENNReal.sub_lt_self (measure_ne_top lam _) h0 hhalf.ne'
      have hsub : (⋃ k < N, f ⁻¹' (E ∩ I (e k))) ⊆ f ⁻¹' E :=
        iUnion₂_subset fun _ _ _ hy ↦ hy.1
      have hmeasU : MeasurableSet (⋃ k < N, f ⁻¹' (E ∩ I (e k))) :=
        MeasurableSet.biUnion (to_countable _) fun _ _ ↦ hE.inter (hf measurableSet_Icc)
      refine ⟨N, ?_⟩
      rw [measure_sdiff hsub hmeasU.nullMeasurableSet (measure_ne_top lam _)]
      exact ennreal_sub_lt_of_sub_lt (measure_ne_top lam _) (measure_mono hsub) hN
  let s : Finset ℤ := (Finset.range N).image e
  have htail : lam ((f ⁻¹' E) \ (⋃ m ∈ s, f ⁻¹' (E ∩ I m))) < δ / 2 :=
    (measure_mono (sdiff_subset_sdiff_right fun _ hy ↦
      let ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
      mem_iUnion₂.mpr
        ⟨e k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, hyk⟩)).trans_lt hN
  let η : ℝ≥0∞ := (δ / 2) / (s.card + 1 : ℕ)
  have hex_m : ∀ m : ℤ, ∃ K ∈ insert ∅ 𝒦, ∃ B : Set Y,
      MeasurableSet B ∧ B ⊆ K ∧ K ⊆ f ⁻¹' (E ∩ I m) ∧
        lam ((f ⁻¹' (E ∩ I m)) \ B) < η := fun m ↦ by
    obtain ⟨K, hK, B, hB, hBK, hKC, hdiff⟩ := happrox (f ⁻¹' (E ∩ I m))
      (hE.inter (hf measurableSet_Icc)) η (ENNReal.div_pos hhalf.ne' (ENNReal.natCast_ne_top _))
    exact ⟨K, mem_insert_of_mem ∅ hK, B, hB, hBK, hKC, hdiff⟩
  choose K hK B hB hBK hKC hdiff using hex_m
  refine ⟨s, B, K, fun m _ ↦ ⟨hB m, hK m, hBK m, hKC m⟩, ?_⟩
  have hdiff_sub : (f ⁻¹' E) \ (⋃ m ∈ s, B m) ⊆
      ((f ⁻¹' E) \ (⋃ m ∈ s, f ⁻¹' (E ∩ I m))) ∪
        ⋃ m ∈ s, (f ⁻¹' (E ∩ I m)) \ B m := by
    intro y ⟨hyE, hynB⟩
    by_cases hyU : y ∈ ⋃ m ∈ s, f ⁻¹' (E ∩ I m)
    · rcases mem_iUnion₂.mp hyU with ⟨m, hm, hym⟩
      exact Or.inr <| mem_iUnion₂.mpr
        ⟨m, hm, hym, fun hyBm ↦ hynB (mem_iUnion₂.mpr ⟨m, hm, hyBm⟩)⟩
    · exact Or.inl ⟨hyE, hyU⟩
  have hsum_le : lam (⋃ m ∈ s, (f ⁻¹' (E ∩ I m)) \ B m) ≤ δ / 2 := calc
    lam (⋃ m ∈ s, (f ⁻¹' (E ∩ I m)) \ B m)
        ≤ ∑ m ∈ s, lam ((f ⁻¹' (E ∩ I m)) \ B m) := measure_biUnion_finset_le s _
    _ ≤ ∑ _m ∈ s, η := Finset.sum_le_sum fun m _ ↦ (hdiff m).le
    _ = (s.card : ℝ≥0∞) * η := by simp
    _ ≤ ((s.card + 1 : ℕ) : ℝ≥0∞) * η := by gcongr; exact_mod_cast Nat.le_succ s.card
    _ = δ / 2 := ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top _)
  have hhalf_lt_top : δ / 2 ≠ ∞ := (ENNReal.div_lt_top hδ_ne_top (by norm_num)).ne
  calc
    lam ((f ⁻¹' E) \ (⋃ m ∈ s, B m))
        ≤ lam ((f ⁻¹' E) \ (⋃ m ∈ s, f ⁻¹' (E ∩ I m))) +
            lam (⋃ m ∈ s, (f ⁻¹' (E ∩ I m)) \ B m) :=
      (measure_mono hdiff_sub).trans (measure_union_le _ _)
    _ < δ / 2 + δ / 2 :=
      ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hhalf_lt_top hsum_le) htail hsum_le
    _ = δ := ENNReal.add_halves δ

private lemma exists_closed_subset_image_of_compactClass {lam : Measure Y} [IsFiniteMeasure lam]
    {𝒦 : Set (Set Y)} (h𝒦 : IsMarczewskiCompactClass 𝒦)
    (happrox : ∀ C : Set Y, MeasurableSet C → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K ∈ 𝒦, ∃ B : Set Y, MeasurableSet B ∧ B ⊆ K ∧ K ⊆ C ∧ lam (C \ B) < ε)
    {f : Y → ℝ} (hf : Measurable f) {E : Set ℝ} (hE : MeasurableSet (f ⁻¹' E))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Set ℝ, IsClosed F ∧ F ⊆ E ∧ lam (f ⁻¹' (E \ F)) < ε := by
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  let I : ℕ → ℤ → Set ℝ := fun n m ↦
    Icc ((m : ℝ) / (2 : ℝ) ^ n) (((m : ℝ) + 1) / (2 : ℝ) ^ n)
  have hstep : ∀ n : ℕ, ∃ (s : Finset ℤ) (B K : ℤ → Set Y),
      (∀ m ∈ s, MeasurableSet (B m) ∧ K m ∈ insert ∅ 𝒦 ∧ B m ⊆ K m ∧
        K m ⊆ f ⁻¹' (E ∩ I n m)) ∧
      lam ((f ⁻¹' E) \ (⋃ m ∈ s, B m)) < δ n := fun n ↦
    exists_finset_dyadic_approx happrox hf hE n (hδ_pos n)
      (ne_top_of_le_ne_top (hδ_sum.trans_le le_top).ne (le_tsum δ n))
  choose s B K hBK_spec hB_err using hstep
  let Kinf : Set Y := ⋂ n, ⋃ m ∈ s n, K n m
  let Binf : Set Y := ⋂ n, ⋃ m ∈ s n, B n m
  let F : Set ℝ := closure (f '' Kinf)
  have hF_sub : F ⊆ E := by
    intro r hr; classical
    let t : ℕ → Finset ℤ := fun n ↦
      (s n).filter fun m ↦ (I n m ∩ Metric.closedBall r (1 / (2 : ℝ) ^ n)).Nonempty
    let L : ℕ → Set Y := fun n ↦ ⋃ m ∈ t n, K n m
    have hL_mem : ∀ n, L n ∈ supClosure (insert ∅ 𝒦) := fun n ↦
      biUnion_finset_mem_supClosure fun m hm ↦ (hBK_spec n m (Finset.mem_filter.mp hm).1).2.1
    have hL_dissipate : ∀ N : ℕ, (dissipate L N).Nonempty := fun N ↦ by
      obtain ⟨_, ⟨y, hyKinf, rfl⟩, hxr⟩ :=
        Metric.mem_closure_iff.mp hr (1 / (2 : ℝ) ^ N) (by positivity)
      refine ⟨y, mem_dissipate.mpr fun n hn ↦ ?_⟩
      rcases mem_iUnion₂.mp (mem_iInter.mp hyKinf n) with ⟨m, hm, hym⟩
      have hle : 1 / (2 : ℝ) ^ N ≤ 1 / (2 : ℝ) ^ n :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have hmem_ball : f y ∈ Metric.closedBall r (1 / (2 : ℝ) ^ n) := by
        rw [Metric.mem_closedBall, dist_comm]; exact hxr.le.trans hle
      exact mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr
        ⟨hm, ⟨f y, ((hBK_spec n m hm).2.2.2 hym).2, hmem_ball⟩⟩, hym⟩
    have hsys := (isMarczewskiCompactClass_iff_isCompactSystem.mp h𝒦).insert_empty.supClosure
    obtain ⟨y₀, hy₀⟩ := hsys.nonempty_iInter hL_mem hL_dissipate
    have hy₀E : f y₀ ∈ E := by
      rcases mem_iUnion₂.mp (mem_iInter.mp hy₀ 0) with ⟨m, hm, hym⟩
      exact ((hBK_spec 0 m (Finset.mem_filter.mp hm).1).2.2.2 hym).1
    have hfy₀_eq : f y₀ = r := eq_of_forall_dist_le fun η hη ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / η)
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : 2 / (2 : ℝ) ^ n < η := (div_lt_iff₀ h2n_pos).mpr
        ((div_lt_iff₀ hη).mp (hn.trans (by exact_mod_cast Nat.lt_two_pow_self)) |>.trans_eq
          (mul_comm _ _))
      rcases mem_iUnion₂.mp (mem_iInter.mp hy₀ n) with ⟨m, hm, hym⟩
      obtain ⟨hm_s, z, hzI, hzB⟩ := Finset.mem_filter.mp hm
      have hfy₀I : f y₀ ∈ I n m := ((hBK_spec n m hm_s).2.2.2 hym).2
      have hdist1 : dist (f y₀) z ≤ 1 / (2 : ℝ) ^ n := by
        rw [Real.dist_eq, abs_le]
        have hlen :
            ((m : ℝ) + 1) / (2 : ℝ) ^ n - (m : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
          ring
        constructor <;> linarith [hfy₀I.1, hfy₀I.2, hzI.1, hzI.2, hlen]
      calc
        dist (f y₀) r ≤ dist (f y₀) z + dist z r := dist_triangle _ _ _
        _ ≤ 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n :=
          add_le_add hdist1 (Metric.mem_closedBall.mp hzB)
        _ = 2 / (2 : ℝ) ^ n := by ring
        _ ≤ η := hlt.le
    exact hfy₀_eq ▸ hy₀E
  refine ⟨F, isClosed_closure, hF_sub, ?_⟩
  have hBinf_sub_F : Binf ⊆ f ⁻¹' F :=
    (iInter_mono fun n ↦ iUnion₂_mono fun m hm ↦ (hBK_spec n m hm).2.2.1).trans
      fun y hy ↦ subset_closure ⟨y, hy, rfl⟩
  have hdiff_sub : f ⁻¹' (E \ F) ⊆ ⋃ n, (f ⁻¹' E) \ (⋃ m ∈ s n, B n m) := by
    intro y ⟨hyE, hynF⟩
    have hynBinf : y ∉ Binf := fun hyB ↦ hynF (hBinf_sub_F hyB)
    rw [mem_iInter, not_forall] at hynBinf
    rcases hynBinf with ⟨n, hn⟩; exact mem_iUnion.mpr ⟨n, hyE, hn⟩
  calc
    lam (f ⁻¹' (E \ F))
        ≤ lam (⋃ n, (f ⁻¹' E) \ (⋃ m ∈ s n, B n m)) := measure_mono hdiff_sub
    _ ≤ ∑' n, lam ((f ⁻¹' E) \ (⋃ m ∈ s n, B n m)) := measure_iUnion_le _
    _ ≤ ∑' n, δ n := tsum_le_tsum fun n ↦ (hB_err n).le
    _ < ε := hδ_sum

/-- **Marczewski–Ryll-Nardzewski theorem**: every finite Marczewski-compact measure is perfect. -/
theorem IsMarczewskiCompactMeasure.isPerfectMeasure {lam : Measure Y} [IsFiniteMeasure lam]
    (hlam : IsMarczewskiCompactMeasure lam) : IsPerfectMeasure lam := by
  obtain ⟨𝒦, h𝒦, happrox⟩ := (isMarczewskiCompactMeasure_iff_forall_eps lam).mp hlam
  intro f hf E hE
  have hex : ∀ n : ℕ, ∃ F : Set ℝ, IsClosed F ∧ F ⊆ E ∧
      lam (f ⁻¹' (E \ F)) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦
    exists_closed_subset_image_of_compactClass h𝒦 happrox hf hE
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
  choose F hF_closed hF_sub hF_err using hex
  refine ⟨⋃ n, F n, MeasurableSet.iUnion fun n ↦ (hF_closed n).measurableSet,
    iUnion_subset hF_sub, le_antisymm ?_ zero_le⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  have hinv_le : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ ε := by
    have h1 : (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ) < (ε : ℝ) := by simpa [one_div] using hn
    have h2 : ((n + 1 : ℕ) : ℝ≥0)⁻¹ ≤ ε := le_of_lt (by exact_mod_cast h1)
    have h3 : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) := by
      rw [ENNReal.coe_inv (by positivity), ENNReal.coe_natCast]
    exact h3 ▸ ENNReal.coe_le_coe.mpr h2
  exact (measure_mono (preimage_mono (sdiff_subset_sdiff_right (subset_iUnion F n)))).trans
    ((hF_err n).le.trans hinv_le)

end MarczewskiAndPerfect

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive witness on `Bool`: `{true}` is a thick subset for `Measure.dirac true`. -/
theorem exists_isThickSubset_dirac_bool :
    ∃ X : Set Bool, X ≠ univ ∧ IsThickSubset (Measure.dirac true) X := by
  refine ⟨{true}, fun h ↦ by
    have hf : false ∈ ({true} : Set Bool) := h.symm ▸ mem_univ false
    simp at hf, fun C hC hCsub ↦ ?_⟩
  rw [Measure.dirac_apply' true hC, indicator_of_notMem]
  exact fun ht ↦ hCsub ht (mem_singleton true)

/-- Negative witness on `Bool`: `{false}` is not thick for `Measure.dirac true`. -/
theorem exists_not_isThickSubset_dirac_bool :
    ∃ X : Set Bool, X.Nonempty ∧ ¬ IsThickSubset (Measure.dirac true) X := by
  refine ⟨{false}, ⟨false, mem_singleton false⟩, fun hthick ↦ ?_⟩
  have h0 := hthick {true} (measurableSet_singleton true) (by simp); simp at h0

/-- Positive witness on `ℕ`: the finite subsets of `ℕ` form a Marczewski compact class. -/
theorem exists_isMarczewskiCompactClass_nat :
    ∃ 𝒦 : Set (Set ℕ), 𝒦.Nonempty ∧ IsMarczewskiCompactClass 𝒦 :=
  ⟨{K : Set ℕ | K.Finite}, ⟨{0}, finite_singleton 0⟩, isMarczewskiCompactClass_finite ℕ⟩

/-- Negative witness on `ℕ`: the tails `{Ici n | n : ℕ}` are not a Marczewski compact class. -/
theorem exists_not_isMarczewskiCompactClass_nat :
    ∃ 𝒦 : Set (Set ℕ), 𝒦.Nonempty ∧ ¬ IsMarczewskiCompactClass 𝒦 := by
  refine ⟨range (Ici : ℕ → Set ℕ), ⟨Ici 0, 0, rfl⟩, fun hcomp ↦ ?_⟩
  obtain ⟨m, hm⟩ := hcomp Ici (fun n ↦ ⟨n, rfl⟩) fun s ↦
    ⟨s.sup id, mem_iInter₂.mpr fun i hi ↦ Finset.le_sup (f := id) hi⟩
  exact Nat.not_succ_le_self m (mem_iInter.mp hm (m + 1))

/-- Positive witness on `ℝ`: `Measure.dirac (0 : ℝ)` is both Marczewski-compact and perfect. -/
theorem exists_isMarczewskiCompactMeasure_and_isPerfectMeasure_real :
    ∃ lam : Measure ℝ,
      lam ≠ 0 ∧ IsMarczewskiCompactMeasure lam ∧ IsPerfectMeasure lam := by
  refine ⟨Measure.dirac 0, ?_, isMarczewskiCompactMeasure_dirac 0, isPerfectMeasure_dirac 0⟩
  intro h0
  have h1 : (Measure.dirac (0 : ℝ)) univ = 0 := by simp [h0]
  simp at h1

end Witnesses

end MeasureTheory
