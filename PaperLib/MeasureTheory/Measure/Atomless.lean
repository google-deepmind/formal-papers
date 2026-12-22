module

public import PaperLib.MeasureTheory.Measure.Semifinite
public import PaperLib.SetTheory.Ordinal.CocountableMeasure

import Mathlib.Analysis.Real.Cardinality

/-!
# Intrinsic Atomless Measures, Sierpiński's Theorem, and Johnson's Decomposition

This module develops intrinsic atomless and purely atomic measures on arbitrary measurable spaces,
proves Sierpiński's continuum-range theorem without topological or $\sigma$-finiteness hypotheses,
and establishes Johnson's unique atomic–atomless decomposition for $\sigma$-finite measures.
For the exact bridge relating `MeasureTheory.IsAtomless μ` to order-theoretic atomlessness
`BooleanAlgebra.IsAtomless (MeasureTheory.MeasureAlgebra μ)`, see
`MeasureTheory.isAtomless_iff_isSemifinite_and_measureAlgebra` in
`PaperLib.MeasureTheory.Measure.MeasureAlgebra`.

## Main declarations

- `MeasureTheory.IsAtomless`, `MeasureTheory.IsPurelyAtomic`,
  `MeasureTheory.eq_zero_of_isAtomless_of_isPurelyAtomic`: intrinsic atomlessness, pure atomicity,
  and mutual exclusion on nonzero measures.
- `MeasureTheory.instIsSemifiniteOfIsAtomless`,
  `MeasureTheory.isAtomless_iff_isSemifinite_and_exists_disjoint_pos`,
  `MeasureTheory.isAtom_Icc_and_exists_disjoint_pos_top_smul_volume`,
  `MeasureTheory.isAtomless_iff_nullSingletonClass`,
  `MeasureTheory.isAtom_univ_cocountableMeasure`: semifiniteness, sharp disjoint splitting, standard
  Borel singleton equivalence, and the cocountable $\{0, 1\}$ counterexample on $\mathbb{R}$.
- `MeasureTheory.IsAtomless.exists_subset_measure_pos_le`,
  `MeasureTheory.IsAtomless.exists_subset_measure_eq`,
  `MeasureTheory.IsAtomless.image_measure_subset_eq_Icc`,
  `MeasureTheory.IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq`,
  `MeasureTheory.IsAtomless.of_absolutelyContinuous`: Sierpiński's continuum-range theorem, finite
  prescribed-mass partitions, and absolute continuity stability.
- `MeasureTheory.Measure.purelyAtomicSupport`, `MeasureTheory.Measure.purelyAtomicPart`,
  `MeasureTheory.Measure.atomlessPart`, `MeasureTheory.Measure.purelyAtomicPart_add_atomlessPart`,
  `MeasureTheory.Measure.eq_purelyAtomicPart_and_atomlessPart`,
  `MeasureTheory.Measure.existsUnique_isPurelyAtomic_add_isAtomless`: Johnson's intrinsic
  atomic–atomless decomposition and uniqueness for $\sigma$-finite measures.
-/

public section

open Set Filter Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Definitions
variable {X : Type*} [MeasurableSpace X]

/-- A measure $\mu$ is atomless if every measurable set of positive measure contains a measurable
subset of strictly smaller positive measure. -/
class IsAtomless (μ : Measure X) : Prop where
  /-- Every measurable set of positive measure contains a strictly smaller positive subset. -/
  exists_lt_lt : ∀ ⦃A : Set X⦄, MeasurableSet A → 0 < μ A →
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < μ A

/-- Defining characterization of `MeasureTheory.IsAtomless`. -/
@[simp, grind =]
theorem isAtomless_iff {μ : Measure X} : IsAtomless μ ↔ ∀ ⦃A : Set X⦄, MeasurableSet A →
    0 < μ A → ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < μ A :=
  ⟨fun h ↦ h.exists_lt_lt, fun h ↦ ⟨h⟩⟩

/-- A measure $\mu$ is atomless if and only if it possesses no $\mu$-atoms (`Measure.IsAtom`). -/
theorem isAtomless_iff_forall_not_isAtom {μ : Measure X} : IsAtomless μ ↔ ∀ A, ¬ μ.IsAtom A := by
  refine ⟨fun h A hA ↦ ?_, fun h ↦ ⟨fun A hA hpos ↦ ?_⟩⟩
  · rcases hA with ⟨hAm, hApos, hAsub⟩
    obtain ⟨B, hBm, hBA, hBpos, hBlt⟩ := h.exists_lt_lt hAm hApos
    exact (hAsub B hBA hBm).elim hBpos.ne' hBlt.ne
  · by_contra hno; refine h A ⟨hA, hpos, fun B hBA hB ↦ ?_⟩
    exact (eq_zero_or_pos (μ B)).imp id fun hBpos ↦ le_antisymm (measure_mono hBA)
      (by_contra fun hlt ↦ hno ⟨B, hB, hBA, hBpos, lt_of_not_ge hlt⟩)

/-- An atomless measure admits no $\mu$-atoms. -/
theorem IsAtomless.not_isAtom {μ : Measure X} [IsAtomless μ] {A : Set X} : ¬ μ.IsAtom A :=
  isAtomless_iff_forall_not_isAtom.mp ‹_› A

/-- A measure $\mu$ is purely atomic if every measurable set of positive measure contains a
$\mu$-atom. -/
class IsPurelyAtomic (μ : Measure X) : Prop where
  /-- Every measurable set of positive measure contains a $\mu$-atom. -/
  exists_isAtom_subset : ∀ ⦃A : Set X⦄, MeasurableSet A → 0 < μ A → ∃ B, B ⊆ A ∧ μ.IsAtom B

/-- Defining characterization of `MeasureTheory.IsPurelyAtomic`. -/
@[simp, grind =]
theorem isPurelyAtomic_iff {μ : Measure X} :
    IsPurelyAtomic μ ↔ ∀ ⦃A : Set X⦄, MeasurableSet A → 0 < μ A → ∃ B, B ⊆ A ∧ μ.IsAtom B :=
  ⟨fun h ↦ h.exists_isAtom_subset, fun h ↦ ⟨h⟩⟩

/-- The only measure that is simultaneously atomless and purely atomic is the zero measure. -/
theorem eq_zero_of_isAtomless_of_isPurelyAtomic {μ : Measure X}
    [IsAtomless μ] [IsPurelyAtomic μ] : μ = 0 := Measure.ext fun A hA ↦ by
  rw [FunLike.coe_zero, Pi.zero_apply]; by_contra hne
  obtain ⟨_, _, hBatom⟩ := IsPurelyAtomic.exists_isAtom_subset hA (pos_iff_ne_zero.mpr hne)
  exact IsAtomless.not_isAtom hBatom

/-- The zero measure is atomless. -/
instance instIsAtomlessZero : IsAtomless (0 : Measure X) := ⟨fun _ _ hpos ↦ (lt_irrefl 0 hpos).elim⟩

/-- The zero measure is purely atomic. -/
instance instIsPurelyAtomicZero : IsPurelyAtomic (0 : Measure X) :=
  ⟨fun _ _ hpos ↦ (lt_irrefl 0 hpos).elim⟩

/-- Every Dirac point mass `Measure.dirac x` is purely atomic on an arbitrary measurable space. -/
instance instIsPurelyAtomicDirac (x : X) : IsPurelyAtomic (Measure.dirac x) where
  exists_isAtom_subset A hA hpos := by
    refine ⟨A, Subset.rfl, ⟨hA, hpos, fun B _ hB ↦ ?_⟩⟩
    have hxA : x ∈ A := by_contra fun hx ↦ by simp [Measure.dirac_apply' x hA, hx] at hpos
    by_cases hxB : x ∈ B <;>
      simp [Measure.dirac_apply' x hB, Measure.dirac_apply' x hA, hxB, hxA]

private lemma isAtom_restrict_of_subset {μ : Measure X} {S B : Set X} (hBS : B ⊆ S)
    (hBm : MeasurableSet B) (hBpos : 0 < μ B)
    (hBsub : ∀ C ⊆ B, MeasurableSet C → μ C = 0 ∨ μ C = μ B) :
    (μ.restrict S).IsAtom B :=
  ⟨hBm, by rwa [Measure.restrict_apply hBm, inter_eq_left.mpr hBS],
    fun C hCB hC ↦ by
      rw [Measure.restrict_apply hC, inter_eq_left.mpr (hCB.trans hBS),
        Measure.restrict_apply hBm, inter_eq_left.mpr hBS]; exact hBsub C hCB hC⟩

private lemma isAtom_inter_of_pos {μ : Measure X} {A E : Set X}
    (hAatom : μ.IsAtom A) (hEm : MeasurableSet E) (hpos : 0 < μ (A ∩ E)) : μ.IsAtom (A ∩ E) := by
  rcases hAatom with ⟨hAm, _, hAsub⟩
  have hAE_eq : μ (A ∩ E) = μ A :=
    (hAsub (A ∩ E) inter_subset_left (hAm.inter hEm)).resolve_left hpos.ne'
  exact ⟨hAm.inter hEm, hpos, fun B hBsub hB ↦
    (hAsub B (hBsub.trans inter_subset_left) hB).imp id fun h ↦ h.trans hAE_eq.symm⟩

/-- Restricting a purely atomic measure to a measurable set preserves pure atomicity. -/
theorem IsPurelyAtomic.restrict {μ : Measure X} [IsPurelyAtomic μ] {S : Set X}
    (hS : MeasurableSet S) : IsPurelyAtomic (μ.restrict S) where
  exists_isAtom_subset A hA hpos := by
    rw [Measure.restrict_apply hA] at hpos
    obtain ⟨B, hBAS, hBatom⟩ := IsPurelyAtomic.exists_isAtom_subset (hA.inter hS) hpos
    rcases hBatom with ⟨hBm, hBpos, hBsub⟩
    exact ⟨B, hBAS.trans inter_subset_left,
      isAtom_restrict_of_subset (hBAS.trans inter_subset_right) hBm hBpos hBsub⟩

end Definitions

section SplittingAndPermanence
variable {X : Type*} [MeasurableSpace X]

/-- Every atomless measure is semifinite (`MeasureTheory.IsSemifinite`). -/
instance instIsSemifiniteOfIsAtomless {μ : Measure X} [IsAtomless μ] : IsSemifinite μ where
  exists_pos_lt_top A hA hpos := by
    obtain ⟨B, hB, hBA, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt hA hpos
    exact ⟨B, hB, hBA, hBpos, hBlt.trans_le le_top⟩

private lemma measure_sdiff_pos_of_lt {ν : Measure X} {A B : Set X}
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hBlt : ν B < ν A) :
    0 < ν (A \ B) := by
  rw [measure_sdiff hBA hB.nullMeasurableSet (hBlt.trans_le le_top).ne]; exact tsub_pos_of_lt hBlt

private lemma exists_disjoint_split_of_pos {μ : Measure X} [IsAtomless μ]
    {A : Set X} (hA : MeasurableSet A) (hpos : 0 < μ A) :
    ∃ B₁ B₂, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A ∧
      0 < μ B₁ ∧ 0 < μ B₂ := by
  obtain ⟨B, hB, hBA, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt hA hpos
  exact ⟨B, A \ B, hB, hA.diff hB, disjoint_sdiff_self_right, union_sdiff_cancel hBA, hBpos,
    measure_sdiff_pos_of_lt hB hBA hBlt⟩

/-- An arbitrary measure $\mu$ is atomless iff $\mu$ is semifinite and every measurable set of
positive finite measure splits into two disjoint measurable subsets of positive measure. -/
theorem isAtomless_iff_isSemifinite_and_exists_disjoint_pos {μ : Measure X} :
    IsAtomless μ ↔ IsSemifinite μ ∧ ∀ ⦃A : Set X⦄, MeasurableSet A → 0 < μ A → μ A < ∞ →
      ∃ B₁ B₂, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A ∧
        0 < μ B₁ ∧ 0 < μ B₂ := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ hA hpos _ ↦ exists_disjoint_split_of_pos hA hpos⟩, ?_⟩
  rintro ⟨hsf, hsplit⟩
  refine ⟨fun A hA hpos ↦ (lt_or_eq_of_le (le_top : μ A ≤ ∞)).elim (fun hfin ↦ ?_) fun htop ↦ ?_⟩
  · obtain ⟨B₁, B₂, hB₁, hB₂, hd, hunion, hpos₁, hpos₂⟩ := hsplit hA hpos hfin
    refine ⟨B₁, hB₁, hunion ▸ subset_union_left, hpos₁, ?_⟩
    rw [← hunion, measure_union hd hB₂]
    exact ENNReal.lt_add_right ((measure_mono (hunion ▸ subset_union_left)).trans_lt hfin).ne
      hpos₂.ne'
  · obtain ⟨B, hB, hBA, hBpos, hBfin⟩ := hsf.exists_pos_lt_top hA hpos
    exact ⟨B, hB, hBA, hBpos, htop ▸ hBfin⟩

/-- For semifinite $\mu$, atomlessness is equivalent to requiring every measurable set of positive
measure to split into two disjoint measurable subsets of positive measure. -/
theorem isAtomless_iff_exists_disjoint_pos_of_isSemifinite {μ : Measure X} [IsSemifinite μ] :
    IsAtomless μ ↔ ∀ ⦃A : Set X⦄, MeasurableSet A → 0 < μ A →
      ∃ B₁ B₂, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A ∧
        0 < μ B₁ ∧ 0 < μ B₂ :=
  ⟨fun _ _ hA hpos ↦ exists_disjoint_split_of_pos hA hpos, fun h ↦
    isAtomless_iff_isSemifinite_and_exists_disjoint_pos.mpr ⟨‹_›, fun _ hA hpos _ ↦ h hA hpos⟩⟩

/-- Restricting an atomless measure to a measurable set preserves atomlessness. -/
theorem IsAtomless.restrict {μ : Measure X} [IsAtomless μ] {S : Set X}
    (hS : MeasurableSet S) : IsAtomless (μ.restrict S) where
  exists_lt_lt A hA hpos := by
    rw [Measure.restrict_apply hA] at hpos
    obtain ⟨B, hB, hBAS, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt (hA.inter hS) hpos
    have hBeq : (μ.restrict S) B = μ B := by
      rw [Measure.restrict_apply hB, inter_eq_left.mpr (hBAS.trans inter_subset_right)]
    exact ⟨B, hB, hBAS.trans inter_subset_left, hBeq.symm ▸ hBpos,
      hBeq.symm ▸ (Measure.restrict_apply hA).symm ▸ hBlt⟩

/-- Scaling an atomless measure by any finite scalar $c \in [0, \infty)$ preserves atomlessness. -/
theorem IsAtomless.smul {μ : Measure X} [IsAtomless μ] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsAtomless (c • μ) where
  exists_lt_lt A hA hpos := by
    rw [smul_apply, smul_eq_mul, ENNReal.mul_pos_iff] at hpos
    obtain ⟨B, hB, hBA, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt hA hpos.2
    exact ⟨B, hB, hBA, by simpa using ENNReal.mul_pos hpos.1.ne' hBpos.ne',
      by simpa using ENNReal.mul_lt_mul_right hpos.1.ne' hc hBlt⟩

/-- Scaling an atomless measure by $c \in \mathbb{R}_{\ge 0}$ preserves atomlessness. -/
instance instIsAtomlessNNRealSMul {μ : Measure X} [IsAtomless μ] (c : ℝ≥0) :
    IsAtomless (c • μ) := IsAtomless.smul (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top

/-- Under an atomless measure, every measurable singleton has measure zero. -/
theorem IsAtomless.measure_singleton_eq_zero {μ : Measure X} [IsAtomless μ] {x : X}
    (hx : MeasurableSet ({x} : Set X)) : μ {x} = 0 := by
  by_contra hne
  obtain ⟨B, _, hBx, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt hx (pos_iff_ne_zero.mpr hne)
  exact (subset_singleton_iff_eq.mp hBx).elim (fun h ↦ by simp [h] at hBpos)
    fun h ↦ hBlt.ne (congrArg μ h)

/-- On a measurable space with measurable singletons, every atomless measure vanishes on singletons
(`NullSingletonClass`). -/
instance instNullSingletonClassOfIsAtomless {μ : Measure X} [IsAtomless μ]
    [MeasurableSingletonClass X] : NullSingletonClass μ :=
  ⟨fun x ↦ IsAtomless.measure_singleton_eq_zero (measurableSet_singleton x)⟩

/-- On a standard Borel space, a $\sigma$-finite measure is atomless iff every singleton has
measure zero (`NullSingletonClass`). -/
theorem isAtomless_iff_nullSingletonClass [StandardBorelSpace X] {μ : Measure X}
    [SigmaFinite μ] : IsAtomless μ ↔ NullSingletonClass μ := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ isAtomless_iff_forall_not_isAtom.mpr fun A hAatom ↦ ?_⟩
  have ⟨hA, hApos, hAsub⟩ := hAatom
  obtain ⟨E, hE, hEA, hEpos, hEfin⟩ := Measure.exists_subset_measure_lt_top hA hApos
  have hAfin : μ A ≠ ∞ := (((hAsub E hEA hE).resolve_left hEpos.ne') ▸ hEfin).ne
  obtain ⟨y, hy⟩ := aemeasurable_id.exists_map_restrict_eq_smul_dirac_of_atom hAfin hAatom
  rw [Measure.map_id] at hy
  have hy_pos : 0 < (μ.restrict A) {y} := by
    rw [hy, smul_apply, Measure.dirac_apply_of_mem (mem_singleton y), smul_eq_mul, mul_one]
    exact hApos
  exact hy_pos.ne' (le_antisymm ((Measure.restrict_apply_le A {y}).trans_eq (measure_singleton y))
    zero_le)

end SplittingAndPermanence

/-- Lebesgue measure on $\mathbb{R}$ is atomless. -/
instance instIsAtomlessVolumeReal : IsAtomless (volume : Measure ℝ) :=
  isAtomless_iff_nullSingletonClass.mpr inferInstance

section CocountableCounterexample

variable {α : Type*} [Uncountable α]

/-- Every singleton in an uncountable type $\alpha$ has measure $0$ under `cocountableMeasure α`. -/
theorem cocountableMeasure_singleton (x : α) : cocountableMeasure α {x} = 0 :=
  cocountableMeasure_apply_of_countable (countable_singleton x)

private lemma isAtom_cocountableMeasure_of_compl_countable {A : Set α} (hAc : Aᶜ.Countable) :
    @Measure.IsAtom α (MeasurableSpace.countableCocountable α) (cocountableMeasure α) A := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  have hAm := MeasurableSpace.measurableSet_countableCocountable_of_countable_compl hAc
  refine ⟨hAm, by simp [cocountableMeasure_apply_of_compl_countable hAc],
    fun _ _ hB ↦ (MeasurableSpace.measurableSet_countableCocountable_iff.mp hB).imp
      cocountableMeasure_apply_of_countable fun hBcc ↦
        (cocountableMeasure_apply_of_compl_countable hBcc).trans
          (cocountableMeasure_apply_of_compl_countable hAc).symm⟩

variable (α) in
/-- On an uncountable type $\alpha$ equipped with `MeasurableSpace.countableCocountable α`,
`Set.univ` is a `Measure.IsAtom` of Dieudonné's `cocountableMeasure α`. -/
theorem isAtom_univ_cocountableMeasure :
    @Measure.IsAtom α (MeasurableSpace.countableCocountable α) (cocountableMeasure α) univ :=
  isAtom_cocountableMeasure_of_compl_countable (by simp)

/-- Dieudonné's `cocountableMeasure α` on $(\alpha, \Sigma_{\mathrm{cc}})$ is purely atomic. -/
instance instIsPurelyAtomicCocountableMeasure :
    @IsPurelyAtomic α (MeasurableSpace.countableCocountable α) (cocountableMeasure α) := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  refine ⟨fun A hA hpos ↦ ⟨A, Subset.rfl, isAtom_cocountableMeasure_of_compl_countable ?_⟩⟩
  exact (MeasurableSpace.measurableSet_countableCocountable_iff.mp hA).resolve_left
    fun hcnt ↦ by simp [cocountableMeasure_apply_of_countable hcnt] at hpos

variable (α) in
/-- Dieudonné's `cocountableMeasure α` on $(\alpha, \Sigma_{\mathrm{cc}})$ (in particular on
$\mathbb{R}$) vanishes on singletons yet fails `MeasureTheory.IsAtomless`. -/
theorem not_isAtomless_cocountableMeasure :
    ¬ @IsAtomless α (MeasurableSpace.countableCocountable α) (cocountableMeasure α) := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  exact fun _ ↦ IsAtomless.not_isAtom (isAtom_univ_cocountableMeasure α)

end CocountableCounterexample

section Sierpinski
variable {X : Type*} [MeasurableSpace X]

private lemma exists_subset_measure_pos_le_half {μ : Measure X} [IsAtomless μ]
    {E : Set X} (hE : MeasurableSet E) (hpos : 0 < μ E) :
    ∃ B, MeasurableSet B ∧ B ⊆ E ∧ 0 < μ B ∧ 2 * μ B ≤ μ E := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hd, hunion, hpos₁, hpos₂⟩ := exists_disjoint_split_of_pos hE hpos
  have hsum : μ B₁ + μ B₂ = μ E := by rw [← measure_union hd hB₂, hunion]
  rcases le_total (μ B₁) (μ B₂) with h12 | h21
  · exact ⟨B₁, hB₁, hunion ▸ subset_union_left, hpos₁, by rw [two_mul, ← hsum]; gcongr⟩
  · exact ⟨B₂, hB₂, hunion ▸ subset_union_right, hpos₂, by rw [two_mul, ← hsum]; gcongr⟩

private lemma tendsto_inv_two_pow_mul_zero {c : ℝ≥0∞} (hc : c < ∞) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ n * c) atTop (𝓝 0) := by
  have h0 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
  simpa [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr hc.ne)

/-- **Small-subset halving lemma**: if $\mu$ is atomless, $E$ is measurable with
$0 < \mu(E) < \infty$, and $\varepsilon > 0$, then $E$ contains a measurable subset $B$ with
$0 < \mu(B) \le \varepsilon$. -/
theorem IsAtomless.exists_subset_measure_pos_le {μ : Measure X} [IsAtomless μ]
    {E : Set X} (hE : MeasurableSet E) (hpos : 0 < μ E) (hfin : μ E < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B, MeasurableSet B ∧ B ⊆ E ∧ 0 < μ B ∧ μ B ≤ ε := by
  have hiter : ∀ n : ℕ, ∃ B, MeasurableSet B ∧ B ⊆ E ∧ 0 < μ B ∧ (2 : ℝ≥0∞) ^ n * μ B ≤ μ E :=
    Nat.rec ⟨E, hE, Subset.rfl, hpos, by simp⟩ fun n ⟨B, hB, hBE, hBpos, hBle⟩ ↦ by
      obtain ⟨C, hC, hCB, hCpos, hChalf⟩ := exists_subset_measure_pos_le_half hB hBpos
      exact ⟨C, hC, hCB.trans hBE, hCpos, by
        rw [pow_succ, mul_assoc]; exact (mul_le_mul_right hChalf _).trans hBle⟩
  obtain ⟨n, hn⟩ := ((tendsto_inv_two_pow_mul_zero hfin).eventually (gt_mem_nhds hε)).exists
  obtain ⟨B, hB, hBE, hBpos, hBle⟩ := hiter n
  refine ⟨B, hB, hBE, hBpos, ?_⟩
  rw [show μ B = ((2 : ℝ≥0∞)⁻¹) ^ n * ((2 : ℝ≥0∞) ^ n * μ B) by
    rw [← ENNReal.inv_pow, ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero n two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]]
  exact (mul_le_mul_right hBle _).trans hn.le

private lemma exists_set_le_two_mul_measure {μ : Measure X} {P : Set X → Prop}
    (hs : (⨆ (D : Set X) (_ : P D), μ D) < ∞) :
    ∃ D, (D = ∅ ∨ P D) ∧ (⨆ (A : Set X) (_ : P A), μ A) ≤ 2 * μ D := by
  let s := ⨆ (A : Set X) (_ : P A), μ A
  rcases eq_zero_or_pos s with hs0 | hspos
  · exact ⟨∅, Or.inl rfl, by simp [s, hs0]⟩
  · obtain ⟨D, hPD, hgt⟩ := by
      simpa only [s, lt_iSup_iff, exists_prop] using ENNReal.half_lt_self hspos.ne' hs.ne
    refine ⟨D, Or.inr hPD, ?_⟩
    change s ≤ 2 * μ D
    rw [show s = 2 * (s / 2) by
      rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]]
    exact mul_le_mul_right hgt.le 2

private lemma exists_sierpinski_step (μ : Measure X) (E : Set X) {C : Set X} {t : ℝ≥0∞}
    (hC : μ C ≤ t) (ht : t < ∞) :
    ∃ D, MeasurableSet D ∧ D ⊆ E \ C ∧ μ C + μ D ≤ t ∧
      (⨆ (A : Set X) (_ : MeasurableSet A ∧ A ⊆ E \ C ∧ μ C + μ A ≤ t), μ A) ≤ 2 * μ D := by
  have hs_lt : (⨆ (A : Set X) (_ : MeasurableSet A ∧ A ⊆ E \ C ∧ μ C + μ A ≤ t), μ A) < ∞ :=
    lt_of_le_of_lt (iSup_le fun _ ↦ iSup_le fun h ↦ le_add_self.trans h.2.2) ht
  obtain ⟨D, hD, hle⟩ := exists_set_le_two_mul_measure hs_lt
  exact hD.elim (fun h0 ↦ ⟨∅, MeasurableSet.empty, empty_subset _, by simpa using hC, h0 ▸ hle⟩)
    fun ⟨hm, hsub, hsum⟩ ↦ ⟨D, hm, hsub, hsum, hle⟩

private noncomputable def sierpinskiChain (μ : Measure X) (E : Set X) (t : ℝ≥0∞) (ht : t < ∞) :
    ℕ → {C : Set X // MeasurableSet C ∧ C ⊆ E ∧ μ C ≤ t}
  | 0 => ⟨∅, MeasurableSet.empty, empty_subset E, by simp⟩
  | n + 1 =>
    let C := sierpinskiChain μ E t ht n
    let h := Classical.choose_spec (exists_sierpinski_step μ E C.property.2.2 ht)
    ⟨C.val ∪ Classical.choose
        (exists_sierpinski_step μ E C.property.2.2 ht), C.property.1.union h.1,
      union_subset C.property.2.1 (h.2.1.trans sdiff_subset), by
        rw [measure_union (disjoint_sdiff_right.mono_right h.2.1) h.1]; exact h.2.2.1⟩

private lemma tendsto_two_mul_step_zero {μ : Measure X} {C D : ℕ → Set X}
    (hC_mono : Monotone C) (hU_fin : μ (⋃ n, C n) < ∞)
    (hD_meas : ∀ n, MeasurableSet (D n)) (hD_disj : ∀ n, Disjoint (C n) (D n))
    (hC_succ : ∀ n, C (n + 1) = C n ∪ D n) : Tendsto (fun n ↦ 2 * μ (D n)) atTop (𝓝 0) := by
  have htend := tendsto_measure_iUnion_atTop (μ := μ) hC_mono
  have hD_eq : ∀ n, μ (D n) = μ (C (n + 1)) - μ (C n) := fun n ↦ by
    rw [hC_succ n, measure_union (hD_disj n) (hD_meas n),
      ENNReal.add_sub_cancel_left ((measure_mono (subset_iUnion C n)).trans_lt hU_fin).ne]
  have htend_D : Tendsto (fun n ↦ μ (D n)) atTop (𝓝 0) := by
    simpa [hD_eq, tsub_self] using
      ENNReal.Tendsto.sub (htend.comp (tendsto_add_atTop_nat 1)) htend (Or.inl hU_fin.ne)
  simpa using ENNReal.Tendsto.const_mul htend_D (Or.inr ENNReal.ofNat_ne_top)

private theorem exists_subset_measure_eq_of_lt_top {μ : Measure X} [IsAtomless μ]
    {E : Set X} (hE : MeasurableSet E) (hfin : μ E < ∞) {t : ℝ≥0∞} (ht : t ≤ μ E) :
    ∃ B, MeasurableSet B ∧ B ⊆ E ∧ μ B = t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact ⟨E, hE, Subset.rfl, rfl⟩
  have ht_fin : t < ∞ := hlt.trans_le hfin.le
  let chain := sierpinskiChain μ E t ht_fin
  let C : ℕ → Set X := fun n ↦ (chain n).val
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  let B : Set X := ⋃ n, C n
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun n ↦ (chain n).property.1
  have hB_sub : B ⊆ E := iUnion_subset fun n ↦ (chain n).property.2.1
  refine ⟨B, hB_meas, hB_sub, le_antisymm
    (le_of_tendsto' (tendsto_measure_iUnion_atTop hC_mono) fun n ↦ (chain n).property.2.2) ?_⟩
  by_contra hnot; have hB_lt : μ B < t := lt_of_not_ge hnot
  obtain ⟨F, hF_meas, hF_sub, hF_pos, hF_le⟩ := IsAtomless.exists_subset_measure_pos_le
    (hE.diff hB_meas) (measure_sdiff_pos_of_lt hB_meas hB_sub (hB_lt.trans hlt))
    ((measure_mono sdiff_subset).trans_lt hfin) (tsub_pos_of_lt hB_lt)
  have hD := fun n ↦ Classical.choose_spec (exists_sierpinski_step μ E
      (chain n).property.2.2 ht_fin)
  have hF_le_D : ∀ n, μ F ≤ 2 * μ (Classical.choose
      (exists_sierpinski_step μ E (chain n).property.2.2 ht_fin)) := fun n ↦ by
    have hF_adm : MeasurableSet F ∧ F ⊆ E \ C n ∧ μ (C n) + μ F ≤ t :=
      ⟨hF_meas, hF_sub.trans (sdiff_subset_sdiff_right (subset_iUnion C n)),
        (add_le_add (measure_mono (subset_iUnion C n)) hF_le).trans_eq
          (add_tsub_cancel_of_le hB_lt.le)⟩
    exact (le_iSup₂_of_le F hF_adm le_rfl).trans (hD n).2.2.2
  exact hF_pos.not_ge (ge_of_tendsto' (tendsto_two_mul_step_zero hC_mono (hB_lt.trans ht_fin)
    (fun n ↦ (hD n).1) (fun n ↦ disjoint_sdiff_right.mono_right (hD n).2.1) (fun _ ↦ rfl)) hF_le_D)

/-- **Sierpiński's continuum-range theorem**: if $\mu$ is atomless on an arbitrary measurable space
$X$, then for every measurable set $E$ and every $t \in [0, \mu(E)] \subseteq [0, \infty]$, there
exists a measurable subset $B \subseteq E$ with $\mu(B) = t$. -/
theorem IsAtomless.exists_subset_measure_eq {μ : Measure X} [IsAtomless μ]
    {E : Set X} (hE : MeasurableSet E) {t : ℝ≥0∞} (ht : t ≤ μ E) :
    ∃ B, MeasurableSet B ∧ B ⊆ E ∧ μ B = t := by
  rcases lt_or_eq_of_le (le_top : μ E ≤ ∞) with hfin | hEtop
  · exact exists_subset_measure_eq_of_lt_top hE hfin ht
  · rcases lt_or_eq_of_le (le_top : t ≤ ∞) with ht_fin | rfl
    · obtain ⟨E₀, hE₀, hE₀E, htE₀, hE₀fin⟩ := IsSemifinite.exists_lt_measure_lt_top hE hEtop ht_fin
      have : IsAtomless (μ.restrict E₀) := IsAtomless.restrict hE₀
      obtain ⟨B, hB, hBE₀, hBeq⟩ := exists_subset_measure_eq_of_lt_top (μ := μ.restrict E₀)
        hE₀ (by simpa [Measure.restrict_apply hE₀] using hE₀fin)
        (by simpa [Measure.restrict_apply hE₀] using htE₀.le)
      rw [Measure.restrict_apply hB, inter_eq_left.mpr hBE₀] at hBeq
      exact ⟨B, hB, hBE₀.trans hE₀E, hBeq⟩
    · exact ⟨E, hE, Subset.rfl, hEtop⟩

/-- Range formulation of Sierpiński's theorem: for an atomless measure $\mu$ and any measurable set
$E$, the image $\{\mu(B) \mid B \in \Sigma,\, B \subseteq E\}$ equals $[0, \mu(E)]$. -/
theorem IsAtomless.image_measure_subset_eq_Icc {μ : Measure X} [IsAtomless μ]
    {E : Set X} (hE : MeasurableSet E) :
    (fun B ↦ μ B) '' {B | MeasurableSet B ∧ B ⊆ E} = Set.Icc 0 (μ E) := by
  ext t; simp only [mem_image, mem_ofPred_eq, mem_Icc, zero_le, true_and]
  exact ⟨fun ⟨B, ⟨_, hBE⟩, hBt⟩ ↦ hBt ▸ measure_mono hBE, fun ht ↦ by
    obtain ⟨B, hB, hBE, hBt⟩ := IsAtomless.exists_subset_measure_eq hE ht
    exact ⟨B, ⟨hB, hBE⟩, hBt⟩⟩

/-- **Finite-partition corollary of Sierpiński's theorem**: if $\mu$ is atomless, $E$ is measurable
with $\mu(E) < \infty$, and a nonempty finite family $(t_i)_{i \in s}$ sums to $\mu(E)$, then $E$
partitions into pairwise disjoint measurable sets $(B_i)_{i \in s}$ with $\mu(B_i) = t_i$. -/
theorem IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq {μ : Measure X} [IsAtomless μ]
    {E : Set X} (hE : MeasurableSet E) (hfin : μ E < ∞)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {t : ι → ℝ≥0∞} (hsum : ∑ i ∈ s, t i = μ E) :
    ∃ B : ι → Set X, (∀ i ∈ s, MeasurableSet (B i)) ∧ (s : Set ι).PairwiseDisjoint B ∧
      (⋃ i ∈ s, B i) = E ∧ ∀ i ∈ s, μ (B i) = t i := by
  classical
  induction s using Finset.cons_induction generalizing E with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s has ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · refine ⟨fun i ↦ if i = a then E else ∅, by simp [hE], by simp, by simp, fun i hi ↦ ?_⟩
        obtain rfl : i = a := by simpa using hi
        simpa using hsum.symm
      · rw [Finset.sum_cons] at hsum
        obtain ⟨Ba, hBa_meas, hBa_sub, hBa_eq⟩ :=
          IsAtomless.exists_subset_measure_eq hE (hsum ▸ le_self_add : t a ≤ μ E)
        have hBa_ne : μ Ba ≠ ∞ := ((measure_mono hBa_sub).trans_lt hfin).ne
        have hrem : ∑ i ∈ s, t i = μ (E \ Ba) := by
          rw [measure_sdiff hBa_sub hBa_meas.nullMeasurableSet hBa_ne, ← hsum, hBa_eq,
            ENNReal.add_sub_cancel_left (hBa_eq ▸ hBa_ne)]
        obtain ⟨B, hB_meas, hB_disj, hB_union, hB_eq⟩ :=
          ih (hE.diff hBa_meas) ((measure_mono sdiff_subset).trans_lt hfin) hs_ne hrem
        refine ⟨Function.update B a Ba, ?_, ?_, ?_, ?_⟩
        · exact fun i hi ↦ (Finset.mem_cons.mp hi).elim (fun h ↦ by simpa [h] using hBa_meas)
            fun his ↦ by simpa [ne_of_mem_of_not_mem his has] using hB_meas i his
        · rw [Finset.coe_cons, pairwiseDisjoint_insert]
          refine ⟨fun i hi j hj hij ↦ ?_, fun i hi hne ↦ ?_⟩
          · change Disjoint (Function.update B a Ba i) (Function.update B a Ba j)
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hi has),
              Function.update_of_ne (ne_of_mem_of_not_mem hj has)]; exact hB_disj hi hj hij
          · rw [Function.update_self, Function.update_of_ne hne.symm]
            exact disjoint_sdiff_right.mono_right ((subset_biUnion_of_mem hi).trans_eq hB_union)
        · rw [Finset.cons_eq_insert, Finset.set_biUnion_insert, Function.update_self,
            iUnion₂_congr fun i hi ↦ Function.update_of_ne (ne_of_mem_of_not_mem hi has) Ba B,
            hB_union, union_sdiff_cancel hBa_sub]
        · exact fun i hi ↦ (Finset.mem_cons.mp hi).elim (fun h ↦ by simpa [h] using hBa_eq)
            fun his ↦ by simpa [ne_of_mem_of_not_mem his has] using hB_eq i his

private lemma exists_atom_bisect_step {μ ν : Measure X} [IsAtomless μ] {D : Set X}
    (hDatom : ν.IsAtom D) (hμD : μ D < ∞) :
    ∃ D', D' ⊆ D ∧ ν.IsAtom D' ∧ ν D' = ν D ∧ 2 * μ D' = μ D := by
  rcases hDatom with ⟨hDm, hνDpos, hDsub⟩
  obtain ⟨D₁, hD₁m, hD₁sub, hμD₁⟩ :=
    IsAtomless.exists_subset_measure_eq hDm (ENNReal.half_le_self : μ D / 2 ≤ μ D)
  rcases hDsub D₁ hD₁sub hD₁m with hνD₁0 | hνD₁eq
  · have hνD₂ : ν (D \ D₁) = ν D := by
      rw [measure_sdiff hD₁sub hD₁m.nullMeasurableSet (by simp [hνD₁0]), hνD₁0, tsub_zero]
    have hμD₂ : 2 * μ (D \ D₁) = μ D := by
      have hdiff : μ (D \ D₁) = μ D / 2 := by
        rw [measure_sdiff hD₁sub hD₁m.nullMeasurableSet ((measure_mono hD₁sub).trans_lt hμD).ne,
          hμD₁]
        conv_lhs => enter [1]; rw [← ENNReal.add_halves (μ D)]
        exact ENNReal.add_sub_cancel_right (ENNReal.div_ne_top hμD.ne two_ne_zero)
      rw [hdiff, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact ⟨D \ D₁, sdiff_subset, ⟨hDm.diff hD₁m, hνD₂ ▸ hνDpos,
      fun B hBs hB ↦ (hDsub B (hBs.trans sdiff_subset) hB).imp id fun h ↦ h.trans hνD₂.symm⟩,
      hνD₂, hμD₂⟩
  · exact ⟨D₁, hD₁sub, ⟨hD₁m, hνD₁eq ▸ hνDpos, fun B hBs hB ↦
      (hDsub B (hBs.trans hD₁sub) hB).imp id fun h ↦ h.trans hνD₁eq.symm⟩, hνD₁eq,
      by rw [hμD₁, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private lemma exists_pos_inter_of_iUnion_eq_univ {ν : Measure X} {A : Set X} {F : ℕ → Set X}
    (hF : (⋃ n, F n) = univ) (hpos : 0 < ν A) : ∃ n, 0 < ν (A ∩ F n) := by
  have hcov : A = ⋃ n, A ∩ F n := by rw [← inter_iUnion, hF, inter_univ]
  by_contra hno; push Not at hno
  exact hpos.ne' (hcov ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hno n))

/-- **Absolute continuity stability of atomlessness**: if $\mu$ is $\sigma$-finite and atomless,
$\nu$ is semifinite, and $\nu \ll \mu$, then $\nu$ is atomless. -/
theorem IsAtomless.of_absolutelyContinuous {μ ν : Measure X}
    [SigmaFinite μ] [IsAtomless μ] [IsSemifinite ν] (hνμ : ν ≪ μ) : IsAtomless ν where
  exists_lt_lt A hA hpos := by
    obtain ⟨A₀, hA₀, hA₀A, hA₀pos, hA₀fin⟩ := IsSemifinite.exists_pos_lt_top hA hpos
    obtain ⟨n, hn_pos⟩ := exists_pos_inter_of_iUnion_eq_univ (iUnion_spanningSets μ) hA₀pos
    let E := A₀ ∩ spanningSets μ n
    have hE_meas : MeasurableSet E := hA₀.inter (measurableSet_spanningSets μ n)
    have hE_sub : E ⊆ A := inter_subset_left.trans hA₀A
    have hνE_fin : ν E < ∞ := (measure_mono inter_subset_left).trans_lt hA₀fin
    have hμE_fin : μ E < ∞ :=
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
    by_cases hE_atom : ν.IsAtom E
    · exfalso
      let chain : ∀ m : ℕ, {D : Set X // D ⊆ E ∧ ν.IsAtom D ∧ ν D = ν E ∧
          (2 : ℝ≥0∞) ^ m * μ D = μ E} :=
        Nat.rec ⟨E, Subset.rfl, hE_atom, rfl, by simp⟩ fun m ih ↦
          let hstep := exists_atom_bisect_step (μ := μ) ih.property.2.1
            ((measure_mono ih.property.1).trans_lt hμE_fin)
          let hD' := Classical.choose_spec hstep
          ⟨Classical.choose hstep, hD'.1.trans ih.property.1, hD'.2.1, hD'.2.2.1.trans
              ih.property.2.2.1, by
            rw [pow_succ, mul_assoc, hD'.2.2.2, ih.property.2.2.2]⟩
      let D : ℕ → Set X := fun m ↦ (chain m).val
      have hD_anti : Antitone D := antitone_nat_of_succ_le fun m ↦
        (Classical.choose_spec (exists_atom_bisect_step (μ := μ) (chain m).property.2.1
          ((measure_mono (chain m).property.1).trans_lt hμE_fin))).1
      have hD_nm : ∀ (ρ : Measure X) (m : ℕ), NullMeasurableSet (D m) ρ :=
        fun _ m ↦ (chain m).property.2.1.measurableSet.nullMeasurableSet
      have hD_eq : ∀ m, μ (D m) = ((2 : ℝ≥0∞)⁻¹) ^ m * μ E := fun m ↦ by
        rw [← (chain m).property.2.2.2, ← ENNReal.inv_pow, ← mul_assoc, ENNReal.inv_mul_cancel
          (pow_ne_zero m two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
      have hμ_inter : μ (⋂ m, D m) = 0 := tendsto_nhds_unique
        (tendsto_measure_iInter_atTop (hD_nm μ) hD_anti ⟨0, hμE_fin.ne⟩)
        ((tendsto_inv_two_pow_mul_zero hμE_fin).congr fun m ↦ (hD_eq m).symm)
      have hν_inter : ν (⋂ m, D m) = ν E := tendsto_nhds_unique
        (tendsto_measure_iInter_atTop (hD_nm ν) hD_anti ⟨0, hνE_fin.ne⟩)
        (tendsto_const_nhds.congr fun m ↦ ((chain m).property.2.2.1).symm)
      exact hn_pos.ne' (hν_inter.symm.trans (hνμ hμ_inter))
    · rw [Measure.isAtom_iff] at hE_atom; push Not at hE_atom
      obtain ⟨B, hBE, hB, hBne0, hBneE⟩ := hE_atom hE_meas hn_pos
      exact ⟨B, hB, hBE.trans hE_sub, pos_iff_ne_zero.mpr hBne0,
        (lt_of_le_of_ne (measure_mono hBE) hBneE).trans_le (measure_mono hE_sub)⟩

end Sierpinski

section SemifiniteSharpnessWitness

/-- Semifiniteness cannot be dropped from the splitting characterization of atomlessness: for
$\mu = \infty \cdot \lambda|_{[0, 1]}$ on $\mathbb{R}$, $[0, 1]$ is a $\mu$-atom (so $\mu$ is
neither semifinite nor atomless), yet every Borel set $A$ of positive $\mu$-measure splits into two
disjoint Borel sets of positive ($\infty$) $\mu$-measure. -/
theorem isAtom_Icc_and_exists_disjoint_pos_top_smul_volume :
    let μ : Measure ℝ := (∞ : ℝ≥0∞) • (volume.restrict (Icc (0 : ℝ) 1))
    μ.IsAtom (Icc (0 : ℝ) 1) ∧ ¬ IsAtomless μ ∧ ¬ IsSemifinite μ ∧
      ∀ ⦃A : Set ℝ⦄, MeasurableSet A → 0 < μ A →
        ∃ B₁ B₂, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A ∧
          0 < μ B₁ ∧ 0 < μ B₂ := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μ : Measure ℝ := (∞ : ℝ≥0∞) • ν
  have : IsAtomless ν := IsAtomless.restrict measurableSet_Icc
  have hν_Icc : ν (Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]; norm_num
  have hμ_Icc : μ (Icc (0 : ℝ) 1) = ∞ := by change ∞ * ν (Icc (0 : ℝ) 1) = ∞; simp [hν_Icc]
  have hatom : μ.IsAtom (Icc (0 : ℝ) 1) := ⟨measurableSet_Icc,
    by simp [hμ_Icc], fun B _ _ ↦ (eq_zero_or_pos (ν B)).imp
      (fun h0 ↦ by change ∞ * ν B = 0; simp [h0]) fun hpos ↦ hμ_Icc ▸ ENNReal.top_mul hpos.ne'⟩
  have hnot_sf : ¬ IsSemifinite μ := fun _ ↦ isSemifinite_iff_not_exists_isPurelyInfiniteSet.mp ‹_›
    ⟨Icc (0 : ℝ) 1, Measure.isPurelyInfiniteSet_iff_isAtom_and_eq_top.mpr ⟨hatom, hμ_Icc⟩⟩
  refine ⟨hatom, fun _ ↦ IsAtomless.not_isAtom hatom, hnot_sf, fun A hA hpos ↦ ?_⟩
  have hνA_pos : 0 < ν A := by_contra fun h0 ↦ by
    change 0 < ∞ * ν A at hpos; simp [nonpos_iff_eq_zero.mp (not_lt.mp h0)] at hpos
  have hνA_fin : ν A < ∞ := (Measure.restrict_apply hA).symm ▸
    (measure_mono inter_subset_right).trans_lt (by rw [Real.volume_Icc]; norm_num)
  obtain ⟨B₁, hB₁, hB₁A, hB₁eq⟩ :=
    IsAtomless.exists_subset_measure_eq (μ := ν) hA (ENNReal.half_le_self : ν A / 2 ≤ ν A)
  have hB₁_pos : 0 < ν B₁ := hB₁eq ▸ ENNReal.div_pos hνA_pos.ne' ENNReal.ofNat_ne_top
  have hB₂_pos : 0 < ν (A \ B₁) := measure_sdiff_pos_of_lt hB₁ hB₁A
    (hB₁eq ▸ ENNReal.half_lt_self hνA_pos.ne' hνA_fin.ne)
  exact ⟨B₁, A \ B₁, hB₁, hA.diff hB₁, disjoint_sdiff_self_right, union_sdiff_cancel hB₁A,
    by change 0 < ∞ * ν B₁; simp [ENNReal.top_mul hB₁_pos.ne'],
    by change 0 < ∞ * ν (A \ B₁); simp [ENNReal.top_mul hB₂_pos.ne']⟩

end SemifiniteSharpnessWitness

namespace Measure
section Johnson
variable {X : Type*} [MeasurableSpace X]

private lemma exists_atomExhaust_step (μ : Measure X) (S C : Set X) (hS : μ S < ∞) :
    ∃ D, D ⊆ S \ C ∧ (D = ∅ ∨ μ.IsAtom D) ∧
      (⨆ (A : Set X) (_ : A ⊆ S \ C ∧ μ.IsAtom A), μ A) ≤ 2 * μ D := by
  have hs_lt : (⨆ (A : Set X) (_ : A ⊆ S \ C ∧ μ.IsAtom A), μ A) < ∞ := lt_of_le_of_lt
    (iSup_le fun _ ↦ iSup_le fun h ↦ measure_mono (h.1.trans sdiff_subset)) hS
  obtain ⟨D, hD, hle⟩ := exists_set_le_two_mul_measure hs_lt
  exact hD.elim (fun h0 ↦ ⟨∅, empty_subset _, Or.inl rfl, h0 ▸ hle⟩)
    fun ⟨hsub, hatom⟩ ↦ ⟨D, hsub, Or.inr hatom, hle⟩

private lemma measurableSet_of_eq_empty_or_isAtom {μ : Measure X} {D : Set X}
    (hD : D = ∅ ∨ μ.IsAtom D) : MeasurableSet D :=
  hD.elim (fun h ↦ h ▸ MeasurableSet.empty) fun h ↦ h.measurableSet

private noncomputable def atomExhaustChain (μ : Measure X) (S : Set X) (hS : μ S < ∞) :
    ℕ → {C : Set X // MeasurableSet C ∧ C ⊆ S}
  | 0 => ⟨∅, MeasurableSet.empty, empty_subset S⟩
  | k + 1 =>
    let C := atomExhaustChain μ S hS k
    let h := Classical.choose_spec (exists_atomExhaust_step μ S C.val hS)
    ⟨C.val ∪ Classical.choose (exists_atomExhaust_step μ S C.val hS),
      C.property.1.union (measurableSet_of_eq_empty_or_isAtom h.2.1),
      union_subset C.property.2 (h.1.trans sdiff_subset)⟩

private noncomputable def atomExhaustStep (μ : Measure X) (S : Set X) (hS : μ S < ∞) (k : ℕ) :
    Set X := Classical.choose (exists_atomExhaust_step μ S (atomExhaustChain μ S hS k).val hS)

private lemma atomExhaustStep_spec (μ : Measure X) (S : Set X) (hS : μ S < ∞) (k : ℕ) :
    atomExhaustStep μ S hS k ⊆ S \ (atomExhaustChain μ S hS k).val ∧
      (atomExhaustStep μ S hS k = ∅ ∨ μ.IsAtom (atomExhaustStep μ S hS k)) ∧
      (⨆ (A : Set X) (_ : A ⊆ S \ (atomExhaustChain μ S hS k).val ∧ μ.IsAtom A), μ A) ≤
        2 * μ (atomExhaustStep μ S hS k) :=
  Classical.choose_spec (exists_atomExhaust_step μ S (atomExhaustChain μ S hS k).val hS)

private lemma pairwise_disjoint_atomExhaustStep (μ : Measure X) (S : Set X) (hS : μ S < ∞) :
    Pairwise (Disjoint on atomExhaustStep μ S hS) :=
  Pairwise.of_lt fun _ k hjk ↦ disjoint_sdiff_right.mono
    (subset_union_right.trans ((monotone_nat_of_le_succ
      (f := fun m ↦ (atomExhaustChain μ S hS m).val) fun _ ↦ subset_union_left) hjk))
    (atomExhaustStep_spec μ S hS k).1

private lemma not_isAtom_of_subset_sdiff_atomExhaust (μ : Measure X) (S : Set X) (hS : μ S < ∞)
    {A : Set X} (hAsub : A ⊆ S \ ⋃ k, atomExhaustStep μ S hS k) : ¬ μ.IsAtom A := fun hAatom ↦ by
  let C : ℕ → Set X := fun k ↦ (atomExhaustChain μ S hS k).val
  let D : ℕ → Set X := atomExhaustStep μ S hS
  have hU_eq : (⋃ k, D k) = ⋃ k, C k := Subset.antisymm
    (iUnion_subset fun k ↦ subset_union_right.trans (subset_iUnion C (k + 1)))
    (iUnion_subset fun k ↦ Nat.rec (empty_subset _)
      (fun m ih ↦ union_subset ih (subset_iUnion D m)) k)
  have htend_two_D := tendsto_two_mul_step_zero (monotone_nat_of_le_succ fun _ ↦ subset_union_left)
    ((measure_mono (iUnion_subset fun k ↦ (atomExhaustChain μ S hS k).property.2)).trans_lt hS)
    (fun k ↦ measurableSet_of_eq_empty_or_isAtom (atomExhaustStep_spec μ S hS k).2.1)
    (fun k ↦ disjoint_sdiff_right.mono_right (atomExhaustStep_spec μ S hS k).1) (fun _ ↦ rfl)
  exact hAatom.pos.not_ge <| ge_of_tendsto' htend_two_D fun k ↦ by
    have hk : A ⊆ S \ C k ∧ μ.IsAtom A :=
      ⟨hAsub.trans (hU_eq ▸ sdiff_subset_sdiff_right (subset_iUnion C k)), hAatom⟩
    exact (le_iSup₂_of_le A hk le_rfl).trans (atomExhaustStep_spec μ S hS k).2.2

private noncomputable def sigmaFiniteAtomPiece (μ : Measure X) [SigmaFinite μ] (n k : ℕ) : Set X :=
  atomExhaustStep μ (disjointed (spanningSets μ) n)
    ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μ n)) k

private noncomputable def sigmaFiniteAtomSeq (μ : Measure X) [SigmaFinite μ] (m : ℕ) : Set X :=
  sigmaFiniteAtomPiece μ (Nat.unpair m).1 (Nat.unpair m).2

/-- The purely atomic support $U \in \Sigma$ of a $\sigma$-finite measure $\mu$: a countable
disjoint union of finite-measure $\mu$-atoms whose complement contains no $\mu$-atoms. -/
noncomputable def purelyAtomicSupport (μ : Measure X) [SigmaFinite μ] : Set X :=
  ⋃ m, sigmaFiniteAtomSeq μ m

private lemma purelyAtomicSupport_eq (μ : Measure X) [SigmaFinite μ] :
    μ.purelyAtomicSupport = ⋃ m, sigmaFiniteAtomSeq μ m := rfl

private lemma sigmaFiniteAtomSeq_spec (μ : Measure X) [SigmaFinite μ] (m : ℕ) :
    sigmaFiniteAtomSeq μ m ⊆ disjointed (spanningSets μ) (Nat.unpair m).1 ∧
      (sigmaFiniteAtomSeq μ m = ∅ ∨
        (μ.IsAtom (sigmaFiniteAtomSeq μ m) ∧ μ (sigmaFiniteAtomSeq μ m) < ∞)) := by
  let n := (Nat.unpair m).1
  have hfin : μ (disjointed (spanningSets μ) n) < ∞ :=
    (measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μ n)
  have hspec := atomExhaustStep_spec μ (disjointed (spanningSets μ) n) hfin (Nat.unpair m).2
  have hsub : sigmaFiniteAtomSeq μ m ⊆ disjointed (spanningSets μ) n := hspec.1.trans sdiff_subset
  exact ⟨hsub, hspec.2.1.imp id fun hatom ↦ ⟨hatom, (measure_mono hsub).trans_lt hfin⟩⟩

private lemma pairwise_disjoint_sigmaFiniteAtomSeq (μ : Measure X) [SigmaFinite μ] :
    Pairwise (Disjoint on sigmaFiniteAtomSeq μ) := fun m₁ m₂ hne ↦ by
  rcases eq_or_ne (Nat.unpair m₁).1 (Nat.unpair m₂).1 with hn | hn
  · have hk : (Nat.unpair m₁).2 ≠ (Nat.unpair m₂).2 := fun hk ↦
      hne (by rw [← Nat.pair_unpair m₁, ← Nat.pair_unpair m₂, hn, hk])
    change Disjoint (sigmaFiniteAtomPiece μ (Nat.unpair m₁).1 (Nat.unpair m₁).2)
      (sigmaFiniteAtomPiece μ (Nat.unpair m₂).1 (Nat.unpair m₂).2)
    exact hn ▸ pairwise_disjoint_atomExhaustStep μ _ _ hk
  · exact (disjoint_disjointed (spanningSets μ) hn).mono
      (sigmaFiniteAtomSeq_spec μ m₁).1 (sigmaFiniteAtomSeq_spec μ m₂).1

/-- The purely atomic support `μ.purelyAtomicSupport` of a $\sigma$-finite measure is measurable. -/
theorem measurableSet_purelyAtomicSupport (μ : Measure X) [SigmaFinite μ] :
    MeasurableSet μ.purelyAtomicSupport := by
  rw [purelyAtomicSupport_eq]
  exact MeasurableSet.iUnion fun m ↦ measurableSet_of_eq_empty_or_isAtom
    ((sigmaFiniteAtomSeq_spec μ m).2.imp id And.left)

/-- `μ.purelyAtomicSupport` is a countable pairwise disjoint union of sets, each either empty or a
finite-measure $\mu$-atom. -/
theorem exists_seq_atoms_purelyAtomicSupport (μ : Measure X) [SigmaFinite μ] :
    ∃ A : ℕ → Set X, Pairwise (Disjoint on A) ∧
      (∀ n, A n = ∅ ∨ (μ.IsAtom (A n) ∧ μ (A n) < ∞)) ∧ μ.purelyAtomicSupport = ⋃ n, A n :=
  ⟨sigmaFiniteAtomSeq μ, pairwise_disjoint_sigmaFiniteAtomSeq μ,
    fun m ↦ (sigmaFiniteAtomSeq_spec μ m).2, purelyAtomicSupport_eq μ⟩

/-- The purely atomic part $\mu_{\mathrm{pa}} := \mu|_U$ of a $\sigma$-finite measure $\mu$. -/
@[expose] noncomputable def purelyAtomicPart (μ : Measure X) [SigmaFinite μ] : Measure X :=
  μ.restrict μ.purelyAtomicSupport

/-- Restriction unfolding of `Measure.purelyAtomicPart`. -/
theorem purelyAtomicPart_def (μ : Measure X) [SigmaFinite μ] :
    μ.purelyAtomicPart = μ.restrict μ.purelyAtomicSupport := rfl

/-- Evaluation of `Measure.purelyAtomicPart` on measurable sets. -/
@[simp, grind =]
theorem purelyAtomicPart_apply {μ : Measure X} [SigmaFinite μ] {A : Set X} (hA : MeasurableSet A) :
    μ.purelyAtomicPart A = μ (A ∩ μ.purelyAtomicSupport) := restrict_apply hA

/-- The atomless part $\mu_{\mathrm{na}} := \mu|_{X \setminus U}$ of a $\sigma$-finite measure. -/
@[expose] noncomputable def atomlessPart (μ : Measure X) [SigmaFinite μ] : Measure X :=
  μ.restrict μ.purelyAtomicSupportᶜ

/-- Restriction unfolding of `Measure.atomlessPart`. -/
theorem atomlessPart_def (μ : Measure X) [SigmaFinite μ] :
    μ.atomlessPart = μ.restrict μ.purelyAtomicSupportᶜ := rfl

/-- Evaluation of `Measure.atomlessPart` on measurable sets. -/
@[simp, grind =]
theorem atomlessPart_apply {μ : Measure X} [SigmaFinite μ] {A : Set X} (hA : MeasurableSet A) :
    μ.atomlessPart A = μ (A ∩ μ.purelyAtomicSupportᶜ) := restrict_apply hA

/-- The purely atomic part `μ.purelyAtomicPart` of any $\sigma$-finite measure is purely atomic. -/
instance instIsPurelyAtomicPurelyAtomicPart (μ : Measure X) [SigmaFinite μ] :
    IsPurelyAtomic μ.purelyAtomicPart where
  exists_isAtom_subset E hE hpos := by
    rw [purelyAtomicPart_apply hE, purelyAtomicSupport_eq] at hpos
    have hex : ∃ m, 0 < μ (E ∩ sigmaFiniteAtomSeq μ m) := by_contra fun hno ↦ hpos.ne' <| by
      push Not at hno; rw [inter_iUnion]
      exact measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hno m)
    obtain ⟨m, hm_pos⟩ := hex
    have hatom : μ.IsAtom (sigmaFiniteAtomSeq μ m) :=
      ((sigmaFiniteAtomSeq_spec μ m).2.resolve_left fun h0 ↦ by simp [h0] at hm_pos).1
    have hBatom := isAtom_inter_of_pos hatom hE (inter_comm E _ ▸ hm_pos)
    rcases hBatom with ⟨hBm, hBpos, hBsub⟩
    exact ⟨sigmaFiniteAtomSeq μ m ∩ E, inter_subset_right, isAtom_restrict_of_subset
      (purelyAtomicSupport_eq μ ▸ inter_subset_left.trans (subset_iUnion (sigmaFiniteAtomSeq μ) m))
      hBm hBpos hBsub⟩

/-- The atomless part `μ.atomlessPart` of any $\sigma$-finite measure is atomless. -/
instance instIsAtomlessAtomlessPart (μ : Measure X) [SigmaFinite μ] :
    IsAtomless μ.atomlessPart := by
  rw [isAtomless_iff_forall_not_isAtom]; intro C hCatom
  rcases hCatom with ⟨hCm, hCpos, hCsub⟩
  rw [atomlessPart_apply hCm] at hCpos
  let D := C ∩ μ.purelyAtomicSupportᶜ
  have hDatom : μ.IsAtom D :=
    ⟨hCm.inter (measurableSet_purelyAtomicSupport μ).compl, hCpos, fun B hBD hB ↦ by
      have h := hCsub B (hBD.trans inter_subset_left) hB
      rwa [atomlessPart_apply hB, inter_eq_left.mpr (hBD.trans inter_subset_right),
        atomlessPart_apply hCm] at h⟩
  obtain ⟨n, hn_pos⟩ := exists_pos_inter_of_iUnion_eq_univ
    (iUnion_disjointed.trans (iUnion_spanningSets μ)) hCpos
  have hD₀sub : D ∩ disjointed (spanningSets μ) n ⊆
      disjointed (spanningSets μ) n \ ⋃ k, sigmaFiniteAtomPiece μ n k := by
    refine subset_sdiff.mpr ⟨inter_subset_right, disjoint_left.mpr fun x hx hmem ↦ ?_⟩
    rcases mem_iUnion.mp hmem with ⟨k, hk⟩
    exact hx.1.2 (purelyAtomicSupport_eq μ ▸
      mem_iUnion.mpr ⟨Nat.pair n k, by simpa [sigmaFiniteAtomSeq, Nat.unpair_pair] using hk⟩)
  exact not_isAtom_of_subset_sdiff_atomExhaust μ (disjointed (spanningSets μ) n)
    ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μ n)) hD₀sub
    (isAtom_inter_of_pos hDatom (MeasurableSet.disjointed (measurableSet_spanningSets μ) n) hn_pos)

/-- The purely atomic and atomless parts of a $\sigma$-finite measure are mutually singular. -/
theorem mutuallySingular_purelyAtomicPart_atomlessPart (μ : Measure X) [SigmaFinite μ] :
    μ.purelyAtomicPart ⟂ₘ μ.atomlessPart :=
  ⟨μ.purelyAtomicSupportᶜ, (measurableSet_purelyAtomicSupport μ).compl,
    by simp [purelyAtomicPart_apply (measurableSet_purelyAtomicSupport μ).compl],
    by simp [atomlessPart_apply (measurableSet_purelyAtomicSupport μ)]⟩

/-- **Johnson's atomic–atomless decomposition**: every $\sigma$-finite measure on an arbitrary
measurable space is the sum of its purely atomic part and its atomless part. -/
theorem purelyAtomicPart_add_atomlessPart (μ : Measure X) [SigmaFinite μ] :
    μ.purelyAtomicPart + μ.atomlessPart = μ :=
  restrict_add_restrict_compl (measurableSet_purelyAtomicSupport μ)

/-- **Uniqueness of Johnson's atomic–atomless decomposition**: if $\nu_1$ is purely atomic, $\nu_2$
is atomless, and $\nu_1 + \nu_2 = \mu$ for a $\sigma$-finite measure $\mu$, then
$\nu_1 = \mu_{\mathrm{pa}}$ and $\nu_2 = \mu_{\mathrm{na}}$. -/
theorem eq_purelyAtomicPart_and_atomlessPart {μ ν₁ ν₂ : Measure X}
    [SigmaFinite μ] [IsPurelyAtomic ν₁] [IsAtomless ν₂] (hadd : ν₁ + ν₂ = μ) :
    ν₁ = μ.purelyAtomicPart ∧ ν₂ = μ.atomlessPart := by
  have hν₁_le : ν₁ ≤ μ := le_iff'.mpr fun s ↦ by rw [← hadd, add_apply]; exact le_self_add
  have hν₂_le : ν₂ ≤ μ := le_iff'.mpr fun s ↦ by rw [← hadd, add_apply]; exact le_add_self
  let U := μ.purelyAtomicSupport
  have hUm : MeasurableSet U := measurableSet_purelyAtomicSupport μ
  have hν₂_U : ν₂ U = 0 := by
    obtain ⟨A, _, hA_spec, hU_eq⟩ := exists_seq_atoms_purelyAtomicSupport μ
    change ν₂ μ.purelyAtomicSupport = 0; rw [hU_eq]
    refine measure_iUnion_null fun n ↦ (hA_spec n).elim (fun h0 ↦ by simp [h0]) ?_
    rintro ⟨hAn_atom, hAn_fin⟩; by_contra hne0
    rcases hAn_atom with ⟨hAnm, _, hAn_sub⟩
    obtain ⟨B, hBm, hBAn, hBpos, hBlt⟩ :=
      IsAtomless.exists_lt_lt (μ := ν₂) hAnm (pos_iff_ne_zero.mpr hne0)
    have hdiff_pos : 0 < μ (A n \ B) :=
      (measure_sdiff_pos_of_lt hBm hBAn hBlt).trans_le (hν₂_le (A n \ B))
    have hμB_eq : μ B = μ (A n) :=
      (hAn_sub B hBAn hBm).resolve_left (hBpos.trans_le (hν₂_le B)).ne'
    rw [measure_sdiff hBAn hBm.nullMeasurableSet (hμB_eq ▸ hAn_fin.ne), hμB_eq,
      tsub_self] at hdiff_pos
    exact lt_irrefl 0 hdiff_pos
  have hν₁_Uc : ν₁ Uᶜ = 0 := by
    by_contra hne0
    obtain ⟨D, hDUc, hDatom⟩ :=
      IsPurelyAtomic.exists_isAtom_subset hUm.compl (pos_iff_ne_zero.mpr hne0)
    rcases hDatom with ⟨hDm, hDpos, _⟩
    obtain ⟨n, hn_pos⟩ := exists_pos_inter_of_iUnion_eq_univ (iUnion_spanningSets μ) hDpos
    let E := D ∩ spanningSets μ n
    have hEm : MeasurableSet E := hDm.inter (measurableSet_spanningSets μ n)
    have hEUc : E ⊆ Uᶜ := inter_subset_left.trans hDUc
    have hμE_fin : μ E < ∞ :=
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
    have hμ_rest_eq : μ.restrict E = μ.atomlessPart.restrict E := ext fun B hB ↦ by
      rw [restrict_apply hB, restrict_apply hB, atomlessPart_apply (hB.inter hEm),
        inter_assoc, inter_eq_left.mpr hEUc]
    have : IsFiniteMeasure (μ.restrict E) := isFiniteMeasure_restrict.mpr hμE_fin.ne
    have : IsAtomless (μ.restrict E) := hμ_rest_eq ▸ IsAtomless.restrict hEm
    have : IsFiniteMeasure (ν₁.restrict E) :=
      isFiniteMeasure_restrict.mpr ((hν₁_le E).trans_lt hμE_fin).ne
    have : IsAtomless (ν₁.restrict E) :=
      IsAtomless.of_absolutelyContinuous (restrict_mono Subset.rfl hν₁_le).absolutelyContinuous
    have : IsPurelyAtomic (ν₁.restrict E) := IsPurelyAtomic.restrict hEm
    have hE0 : (ν₁.restrict E) E = 0 := by
      simp [eq_zero_of_isAtomless_of_isPurelyAtomic (μ := ν₁.restrict E)]
    rw [restrict_apply hEm, inter_self] at hE0; exact hn_pos.ne' hE0
  refine ⟨?_, ?_⟩
  · rw [purelyAtomicPart_def, ← congrArg (·.restrict U) hadd, restrict_add,
      restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν₁_Uc), restrict_eq_zero.mpr hν₂_U, add_zero]
  · rw [atomlessPart_def, ← congrArg (·.restrict Uᶜ) hadd, restrict_add,
      restrict_eq_zero.mpr hν₁_Uc,
      restrict_eq_self_of_ae_mem (s := Uᶜ) (compl_mem_ae_iff.mpr hν₂_U), zero_add]

/-- Existence and uniqueness (`∃!`) packaging of Johnson's intrinsic atomic–atomless decomposition
for $\sigma$-finite measures on an arbitrary measurable space. -/
theorem existsUnique_isPurelyAtomic_add_isAtomless (μ : Measure X) [SigmaFinite μ] :
    ∃! p : Measure X × Measure X, IsPurelyAtomic p.1 ∧ IsAtomless p.2 ∧ p.1 + p.2 = μ :=
  ⟨(μ.purelyAtomicPart, μ.atomlessPart),
    ⟨inferInstance, inferInstance, μ.purelyAtomicPart_add_atomlessPart⟩,
    fun ⟨_, _⟩ ⟨_, _, hadd⟩ ↦ Prod.ext (eq_purelyAtomicPart_and_atomlessPart hadd).1
      (eq_purelyAtomicPart_and_atomlessPart hadd).2⟩

end Johnson
end Measure

section RealWitnesses

/-- Non-vacuity witness on $\mathbb{R}$: Lebesgue measure is a nonzero atomless measure. -/
theorem exists_isAtomless_and_ne_zero_real : ∃ μ : Measure ℝ, IsAtomless μ ∧ μ ≠ 0 := by
  refine ⟨volume, inferInstance, fun h0 ↦ ?_⟩
  have h1 : (volume : Measure ℝ) (Icc 0 1) = 0 := by simp [h0]
  rw [Real.volume_Icc] at h1; norm_num at h1

/-- Every Dirac measure `Measure.dirac x` on $\mathbb{R}$ fails to be atomless. -/
theorem not_isAtomless_dirac_real (x : ℝ) : ¬ IsAtomless (Measure.dirac x) := fun _ ↦
  one_ne_zero <| (Measure.dirac_apply_of_mem (mem_singleton x)).symm.trans <|
    IsAtomless.measure_singleton_eq_zero (measurableSet_singleton x)

/-- Non-tautology witness on $\mathbb{R}$: `Measure.dirac 0` is not atomless. -/
theorem exists_not_isAtomless_real : ∃ μ : Measure ℝ, ¬ IsAtomless μ :=
  ⟨Measure.dirac 0, not_isAtomless_dirac_real 0⟩

/-- Non-vacuity witness on $\mathbb{R}$: `Measure.dirac 0` is a nonzero purely atomic measure. -/
theorem exists_isPurelyAtomic_and_ne_zero_real : ∃ μ : Measure ℝ, IsPurelyAtomic μ ∧ μ ≠ 0 := by
  refine ⟨Measure.dirac 0, inferInstance, fun h0 ↦ ?_⟩
  have h1 : (Measure.dirac (0 : ℝ)) univ = 0 := by simp [h0]
  simp at h1

/-- Lebesgue measure on $\mathbb{R}$ is not purely atomic. -/
theorem not_isPurelyAtomic_volume_real : ¬ IsPurelyAtomic (volume : Measure ℝ) := fun _ ↦ by
  obtain ⟨_, _, hBatom⟩ := IsPurelyAtomic.exists_isAtom_subset (μ := (volume : Measure ℝ))
    (A := Icc (0 : ℝ) 1) measurableSet_Icc (by simp [Real.volume_Icc])
  exact IsAtomless.not_isAtom hBatom

/-- Non-tautology witness on $\mathbb{R}$: Lebesgue measure is not purely atomic. -/
theorem exists_not_isPurelyAtomic_real : ∃ μ : Measure ℝ, ¬ IsPurelyAtomic μ :=
  ⟨volume, not_isPurelyAtomic_volume_real⟩

end RealWitnesses

end MeasureTheory
