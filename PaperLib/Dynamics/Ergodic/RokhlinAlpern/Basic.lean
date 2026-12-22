module

public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Probability.Independence.Basic

/-!
# Aperiodicity, Halmos's Anti-Collision Lemma, Rokhlin's Lemma, and Alpern Multitowers

Foundational ergodic-theoretic infrastructure for Rokhlin's lemma and Alpern's multitower theorem
on countably separated measure spaces: aperiodic systems (`IsAperiodic`), intrinsic atomlessness,
measurable mod-`0` partitions (`IsMeasurableModZeroPartition`) and set-partition independence
(`IsIndepOfPartition`), Halmos's anti-collision lemma with Dieudonné's cocountable sharpness
counterexample, bidirectional orbit saturation (`orbitSaturation`), exhaustive sets
(`IsExhaustiveSet`), forward Kakutani towers (`returnTimeSlice`), Zorn exhaustion, Rokhlin's lemma
(`exists_rokhlin_tower`), and Alpern `(N, N + 1)` multitowers (`IsAlpernMultitower`).

## Main declarations

- `MeasureTheory.IsAperiodic`, `MeasureTheory.isAperiodic_iff_measure_periodicPts_eq_zero`,
  `MeasureTheory.IsAperiodic.restrict`, `MeasureTheory.IsAperiodic.smul_measure`,
  `MeasureTheory.IsAperiodic.cond`, `MeasureTheory.IsAperiodic.nullSingletonClass`,
  `MeasureTheory.IsAperiodic.isAtomless`.
- `MeasureTheory.IsMeasurableModZeroPartition`, `MeasureTheory.IsIndepOfPartition`,
  `MeasureTheory.IsMeasurableModZeroPartition.sum_measure_inter_eq`,
  `MeasureTheory.isIndepOfPartition_iff_forall_indepSet`.
- `MeasureTheory.exists_measurable_subset_pos_disjoint_iterate_preimage`,
  `MeasureTheory.exists_measurable_subset_pos_le_firstReturnTime`,
  `MeasureTheory.exists_measurable_subset_pos_disjoint_iterate_image`,
  `MeasureTheory.not_exists_rokhlin_tower_two_cocountable_add_one`.
- `MeasureTheory.orbitSaturation`, `MeasureTheory.IsExhaustiveSet`, `MeasureTheory.returnTimeSlice`,
  `MeasureTheory.pairwise_disjoint_kakutaniTower`,
  `MeasureTheory.MeasurePreserving.isMeasurableModZeroPartition_kakutaniTower`,
  `MeasureTheory.MeasurePreserving.exists_countable_disjoint_orbitSaturation_exhaustive`,
  `MeasureTheory.exists_rokhlin_tower`, `MeasureTheory.alpernTowerPiece`,
  `MeasureTheory.IsAlpernMultitower`, `MeasureTheory.IsAlpernMultitower.measure_eq`.

## References

* Nishant Chandgotia, Zemer Kosloff, Shrey Sanadhya, *Alpern Lemma Independent of a Partition
  for Aperiodic Systems*, arXiv:2610.17516 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Aperiodic Systems and Atomlessness -/

section Aperiodic

variable {X : Type*} [MeasurableSpace X]

/-- A map `T : X → X` is aperiodic with respect to `μ` if its periodic points have measure zero. -/
class IsAperiodic (T : X → X) (μ : Measure X) : Prop where
  /-- The set `{x : X | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x = x}` has `μ`-measure zero. -/
  measure_periodicPts_eq_zero : μ {x : X | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x = x} = 0

lemma isAperiodic_def (T : X → X) (μ : Measure X) :
    IsAperiodic T μ ↔ μ {x : X | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x = x} = 0 :=
  ⟨fun h ↦ h.measure_periodicPts_eq_zero, fun h ↦ ⟨h⟩⟩

@[simp, grind =] lemma isAperiodic_iff {T : X → X} {μ : Measure X} :
    IsAperiodic T μ ↔ μ {x : X | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x = x} = 0 := isAperiodic_def T μ

/-- Aperiodicity is equivalent to `Function.periodicPts T` having `μ`-measure zero. -/
theorem isAperiodic_iff_measure_periodicPts_eq_zero {T : X → X} {μ : Measure X} :
    IsAperiodic T μ ↔ μ (Function.periodicPts T) = 0 := by
  rw [isAperiodic_iff, show {x : X | ∃ n : ℕ, 1 ≤ n ∧ T^[n] x = x} = Function.periodicPts T by
    ext x; simp [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
      Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]]

lemma IsAperiodic.measure_periodicPts {T : X → X} {μ : Measure X} [h : IsAperiodic T μ] :
    μ (Function.periodicPts T) = 0 := isAperiodic_iff_measure_periodicPts_eq_zero.mp h

lemma IsAperiodic.ae_not_mem_periodicPts {T : X → X} {μ : Measure X} [IsAperiodic T μ] :
    ∀ᵐ x ∂μ, x ∉ Function.periodicPts T :=
  measure_eq_zero_iff_ae_notMem.mp (IsAperiodic.measure_periodicPts (T := T) (μ := μ))

lemma IsAperiodic.of_periodicPts_eq_empty {T : X → X} {μ : Measure X}
    (h : Function.periodicPts T = ∅) : IsAperiodic T μ :=
  isAperiodic_iff_measure_periodicPts_eq_zero.mpr (by simp [h])

/-- Every map is aperiodic with respect to the zero measure. -/
instance instIsAperiodicZero (T : X → X) : IsAperiodic T (0 : Measure X) := ⟨by simp⟩

/-- Aperiodicity transfers along absolute continuity `ν ≪ μ`. -/
theorem IsAperiodic.of_absolutelyContinuous {T : X → X} {μ ν : Measure X} [h : IsAperiodic T μ]
    (hνμ : ν ≪ μ) : IsAperiodic T ν := ⟨hνμ h.measure_periodicPts_eq_zero⟩

/-- Restricting a measure preserves aperiodicity. -/
theorem IsAperiodic.restrict {T : X → X} {μ : Measure X} [IsAperiodic T μ] (A : Set X) :
    IsAperiodic T (μ.restrict A) :=
  IsAperiodic.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Scaling a measure by any finite scalar `c ≠ ∞` preserves aperiodicity. -/
theorem IsAperiodic.smul_measure {T : X → X} {μ : Measure X} [h : IsAperiodic T μ]
    {c : ℝ≥0∞} (hc : c ≠ ∞) : IsAperiodic T (c • μ) := by
  refine ⟨?_⟩; rw [smul_apply, smul_eq_mul, h.measure_periodicPts_eq_zero]
  lift c to NNReal using hc; exact_mod_cast mul_zero c

/-- Conditioning a measure on any subset `A` preserves aperiodicity (`μ[|A]`). -/
theorem IsAperiodic.cond {T : X → X} {μ : Measure X} [IsAperiodic T μ] (A : Set X) :
    IsAperiodic T μ[|A] :=
  have hrest : IsAperiodic T (μ.restrict A) := IsAperiodic.restrict A
  ⟨by change ((μ A)⁻¹ • μ.restrict A) _ = 0; simp [hrest.measure_periodicPts_eq_zero]⟩

/-- Every aperiodic finite-measure-preserving map on `[MeasurableSingletonClass X]` forces
`NullSingletonClass μ`. -/
theorem IsAperiodic.nullSingletonClass [MeasurableSingletonClass X] {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ] :
    NullSingletonClass μ where
  measure_singleton x := by_contra fun hx0 ↦ by
    have h0 := ae_iff.mp <| (hT.ae_firstReturnTime_ne_top
      (measurableSet_singleton x).nullMeasurableSet).and
      (IsAperiodic.ae_not_mem_periodicPts (T := T) (μ := μ))
    refine hx0 (measure_mono_null ?_ h0); rintro y rfl ⟨hret, hnotper⟩
    obtain ⟨n, hn1, hnx⟩ := firstReturnTime_ne_top_iff.mp (hret rfl)
    exact hnotper ⟨n, hn1, hnx⟩

/-- Every aperiodic finite-measure-preserving map on `[CountablySeparated X]` forces `IsAtomless μ`.
-/
theorem IsAperiodic.isAtomless [MeasurableSpace.CountablySeparated X] {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ] : IsAtomless μ := by
  have : MeasurableSingletonClass X :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have : NullSingletonClass μ := IsAperiodic.nullSingletonClass hT
  exact isAtomless_iff_forall_not_isAtom.mpr fun A ↦ Measure.not_isAtom_of_nullSingletonClass A

end Aperiodic

/-! ### 2. Mod-`0` Measurable Partitions and Set-Partition Independence -/

section Partitions

variable {X ι : Type*} [MeasurableSpace X]

/-- A family `P : ι → Set X` is a measurable mod-`0` partition of `(X, μ)` if each `P i` is
measurable, distinct pieces are `AEDisjoint μ`, and `⋃ i, P i` covers `Set.univ` mod `μ`. -/
def IsMeasurableModZeroPartition (μ : Measure X) (P : ι → Set X) : Prop :=
  (∀ i, MeasurableSet (P i)) ∧ Pairwise (AEDisjoint μ on P) ∧ μ (Set.univ \ ⋃ i, P i) = 0

lemma isMeasurableModZeroPartition_def (μ : Measure X) (P : ι → Set X) :
    IsMeasurableModZeroPartition μ P ↔
      (∀ i, MeasurableSet (P i)) ∧ Pairwise (AEDisjoint μ on P) ∧ μ (Set.univ \ ⋃ i, P i) = 0 :=
  Iff.rfl

@[simp, grind =] lemma isMeasurableModZeroPartition_iff {μ : Measure X} {P : ι → Set X} :
    IsMeasurableModZeroPartition μ P ↔
      (∀ i, MeasurableSet (P i)) ∧ Pairwise (AEDisjoint μ on P) ∧ μ (Set.univ \ ⋃ i, P i) = 0 :=
  Iff.rfl

/-- `IsMeasurableModZeroPartition` transfers along absolute continuity `ν ≪ μ`. -/
theorem IsMeasurableModZeroPartition.of_absolutelyContinuous {μ ν : Measure X} {P : ι → Set X}
    (hP : IsMeasurableModZeroPartition μ P) (hνμ : ν ≪ μ) : IsMeasurableModZeroPartition ν P :=
  ⟨hP.1, fun _ _ hij ↦ (hP.2.1 hij).of_absolutelyContinuous hνμ, hνμ hP.2.2⟩

/-- Restricting a measure preserves `IsMeasurableModZeroPartition`. -/
theorem IsMeasurableModZeroPartition.restrict {μ : Measure X} {P : ι → Set X}
    (hP : IsMeasurableModZeroPartition μ P) (A : Set X) :
    IsMeasurableModZeroPartition (μ.restrict A) P :=
  hP.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Conditioning a measure on `A` preserves `IsMeasurableModZeroPartition`. -/
theorem IsMeasurableModZeroPartition.cond {μ : Measure X} {P : ι → Set X}
    (hP : IsMeasurableModZeroPartition μ P) (A : Set X) : IsMeasurableModZeroPartition μ[|A] P :=
  have hrest := hP.restrict A
  ⟨hrest.1, fun i j hij ↦ by
      change ((μ A)⁻¹ • μ.restrict A) (P i ∩ P j) = 0; simp [(hrest.2.1 hij).eq],
    by change ((μ A)⁻¹ • μ.restrict A) (Set.univ \ ⋃ i, P i) = 0; simp [hrest.2.2]⟩

/-- Intersecting a measurable mod-`0` partition with measurable `A` yields one for `μ.restrict A`.
-/
theorem IsMeasurableModZeroPartition.inter_restrict {μ : Measure X} {P : ι → Set X}
    (hP : IsMeasurableModZeroPartition μ P) {A : Set X} (hA : MeasurableSet A) :
    IsMeasurableModZeroPartition (μ.restrict A) (fun i ↦ A ∩ P i) := by
  refine ⟨fun i ↦ hA.inter (hP.1 i),
    fun _ _ hij ↦ ((hP.restrict A).2.1 hij).mono inter_subset_right inter_subset_right, ?_⟩
  rw [Measure.restrict_apply' hA]; refine measure_mono_null ?_ hP.2.2
  rintro x ⟨⟨_, hxU⟩, hxA⟩; refine ⟨trivial, fun hxP ↦ hxU ?_⟩
  rcases mem_iUnion.mp hxP with ⟨i, hi⟩; exact mem_iUnion.mpr ⟨i, hxA, hi⟩

/-- Intersecting a measurable mod-`0` partition with measurable `A` yields one for `μ[|A]`. -/
theorem IsMeasurableModZeroPartition.inter_cond {μ : Measure X} {P : ι → Set X}
    (hP : IsMeasurableModZeroPartition μ P) {A : Set X} (hA : MeasurableSet A) :
    IsMeasurableModZeroPartition μ[|A] (fun i ↦ A ∩ P i) :=
  have hrest := hP.inter_restrict hA
  ⟨hrest.1, fun i j hij ↦ by
      change ((μ A)⁻¹ • μ.restrict A) ((A ∩ P i) ∩ (A ∩ P j)) = 0; simp [(hrest.2.1 hij).eq],
    by change ((μ A)⁻¹ • μ.restrict A) (Set.univ \ ⋃ i, (A ∩ P i)) = 0; simp [hrest.2.2]⟩

/-- Dropping `μ`-null pieces from a countable mod-`0` partition preserves the property. -/
theorem IsMeasurableModZeroPartition.subtype_of_measure_eq_zero [Countable ι]
    {μ : Measure X} {P : ι → Set X} (hP : IsMeasurableModZeroPartition μ P)
    {s : Set ι} (hs : ∀ i ∉ s, μ (P i) = 0) :
    IsMeasurableModZeroPartition μ (fun i : s ↦ P i.val) := by
  refine ⟨fun i ↦ hP.1 i.val, fun i j hij ↦ hP.2.1 (Subtype.coe_ne_coe.mpr hij), ?_⟩
  refine measure_mono_null ?_
    (measure_union_null hP.2.2 (measure_iUnion_null fun i ↦ measure_iUnion_null (hs i)))
  rintro x ⟨_, hx⟩
  refine by_cases (fun hU : x ∈ ⋃ i : ι, P i ↦ ?_) fun hU ↦ Or.inl ⟨trivial, hU⟩
  rcases mem_iUnion.mp hU with ⟨i, hi⟩
  exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr
    ⟨fun his ↦ hx (mem_iUnion.mpr ⟨⟨i, his⟩, hi⟩), hi⟩⟩)

/-- For a finite measurable mod-`0` partition `P` and measurable `B`, `∑ i, μ (B ∩ P i) = μ B`. -/
theorem IsMeasurableModZeroPartition.sum_measure_inter_eq [Fintype ι]
    {μ : Measure X} {P : ι → Set X} (hP : IsMeasurableModZeroPartition μ P)
    {B : Set X} (hB : MeasurableSet B) : ∑ i : ι, μ (B ∩ P i) = μ B := by
  have hdisj : Pairwise (AEDisjoint μ on fun i ↦ B ∩ P i) :=
    fun _ _ hij ↦ (hP.2.1 hij).mono inter_subset_right inter_subset_right
  have hsum : μ (⋃ i, (B ∩ P i)) = ∑ i : ι, μ (B ∩ P i) := by
    rw [measure_iUnion₀ hdisj (fun i ↦ (hB.inter (hP.1 i)).nullMeasurableSet), tsum_fintype]
  have hdiff : μ (B \ ⋃ i, (B ∩ P i)) = 0 := by
    refine measure_mono_null ?_ hP.2.2; rintro x ⟨hxB, hxU⟩
    exact ⟨trivial, fun hxP ↦ hxU <| by
      rcases mem_iUnion.mp hxP with ⟨i, hi⟩; exact mem_iUnion.mpr ⟨i, hxB, hi⟩⟩
  refine hsum.symm.trans (le_antisymm (measure_mono (iUnion_subset fun _ ↦ inter_subset_left)) ?_)
  calc
    μ B ≤ μ ((⋃ i, (B ∩ P i)) ∪ (B \ ⋃ i, (B ∩ P i))) :=
      measure_mono fun x hxB ↦ by_cases Or.inl (fun hxU ↦ Or.inr ⟨hxB, hxU⟩)
    _ ≤ μ (⋃ i, (B ∩ P i)) + μ (B \ ⋃ i, (B ∩ P i)) := measure_union_le _ _
    _ = μ (⋃ i, (B ∩ P i)) := by rw [hdiff, add_zero]

/-- For a finite measurable mod-`0` partition `P`, `∑ i, μ (P i) = μ Set.univ`. -/
theorem IsMeasurableModZeroPartition.sum_measure_eq_univ [Fintype ι]
    {μ : Measure X} {P : ι → Set X} (hP : IsMeasurableModZeroPartition μ P) :
    ∑ i : ι, μ (P i) = μ Set.univ := by
  simpa only [univ_inter] using hP.sum_measure_inter_eq MeasurableSet.univ

/-- A subset `B ⊆ X` is independent of `P : ι → Set X` under `μ` if
`∀ i, μ (B ∩ P i) = μ B * μ (P i)`. -/
def IsIndepOfPartition (μ : Measure X) (B : Set X) (P : ι → Set X) : Prop :=
  ∀ i : ι, μ (B ∩ P i) = μ B * μ (P i)

lemma isIndepOfPartition_def (μ : Measure X) (B : Set X) (P : ι → Set X) :
    IsIndepOfPartition μ B P ↔ ∀ i : ι, μ (B ∩ P i) = μ B * μ (P i) := Iff.rfl

@[simp, grind =] lemma isIndepOfPartition_iff {μ : Measure X} {B : Set X} {P : ι → Set X} :
    IsIndepOfPartition μ B P ↔ ∀ i : ι, μ (B ∩ P i) = μ B * μ (P i) := Iff.rfl

/-- On a probability space, `IsIndepOfPartition μ B P` for measurable `B` and `P i` is equivalent
to `∀ i, ProbabilityTheory.IndepSet B (P i) μ`. -/
theorem isIndepOfPartition_iff_forall_indepSet {μ : Measure X} [IsProbabilityMeasure μ]
    {B : Set X} {P : ι → Set X} (hB : MeasurableSet B) (hP : ∀ i, MeasurableSet (P i)) :
    IsIndepOfPartition μ B P ↔ ∀ i : ι, ProbabilityTheory.IndepSet B (P i) μ :=
  forall_congr' fun i ↦ (ProbabilityTheory.indepSet_iff_measure_inter_eq_mul hB (hP i) μ).symm

lemma isIndepOfPartition_empty (μ : Measure X) (P : ι → Set X) :
    IsIndepOfPartition μ ∅ P := fun _ ↦ by simp

lemma isIndepOfPartition_univ (μ : Measure X) [IsProbabilityMeasure μ] (P : ι → Set X) :
    IsIndepOfPartition μ Set.univ P := fun _ ↦ by simp

lemma IsIndepOfPartition.of_measure_eq_zero {μ : Measure X} {B : Set X} {P : ι → Set X}
    (hB : μ B = 0) : IsIndepOfPartition μ B P := fun i ↦ by
  rw [measure_mono_null inter_subset_left hB, hB, zero_mul]

/-- The union of two `AEDisjoint` sets independent of `P` is independent of `P`. -/
theorem IsIndepOfPartition.union {μ : Measure X} {B₁ B₂ : Set X} {P : ι → Set X}
    (hd : AEDisjoint μ B₁ B₂) (hB₂ : MeasurableSet B₂) (hP : ∀ i, MeasurableSet (P i))
    (h₁ : IsIndepOfPartition μ B₁ P) (h₂ : IsIndepOfPartition μ B₂ P) :
    IsIndepOfPartition μ (B₁ ∪ B₂) P := fun i ↦ by
  rw [union_inter_distrib_right, measure_union₀ (hB₂.inter (hP i)).nullMeasurableSet
    (hd.mono inter_subset_left inter_subset_left), measure_union₀ hB₂.nullMeasurableSet hd,
    h₁ i, h₂ i, add_mul]

/-- A countable union of pairwise `AEDisjoint` measurable sets independent of `P` is independent
of `P`. -/
theorem IsIndepOfPartition.iUnion {κ : Type*} [Countable κ] {μ : Measure X}
    {B : κ → Set X} {P : ι → Set X} (hd : Pairwise (AEDisjoint μ on B))
    (hB : ∀ k, MeasurableSet (B k)) (hP : ∀ i, MeasurableSet (P i))
    (h : ∀ k, IsIndepOfPartition μ (B k) P) : IsIndepOfPartition μ (⋃ k, B k) P := fun i ↦ by
  rw [iUnion_inter, measure_iUnion₀ (fun _ _ hne ↦ (hd hne).mono inter_subset_left
    inter_subset_left) (fun k ↦ ((hB k).inter (hP i)).nullMeasurableSet),
    measure_iUnion₀ hd (fun k ↦ (hB k).nullMeasurableSet)]
  simp_rw [h _ i]; exact ENNReal.tsum_mul_right

end Partitions

/-! ### 3. Halmos's Anti-Collision Lemma and Countable-Separation Sharpness -/

section HalmosAntiCollision

/-- `(K : ℕ∞) ≤ firstReturnTime T S x` iff `T^[j] x ∉ S` for all `1 ≤ j < K`. -/
lemma natCast_le_firstReturnTime_iff {X : Type*} {T : X → X} {S : Set X} {x : X} {K : ℕ} :
    (K : ℕ∞) ≤ firstReturnTime T S x ↔ ∀ j : ℕ, 1 ≤ j → j < K → T^[j] x ∉ S := by
  cases K with
  | zero => simp
  | succ k =>
    have hlt : ((k + 1 : ℕ) : ℕ∞) ≤ firstReturnTime T S x ↔ (k : ℕ∞) < firstReturnTime T S x := by
      cases firstReturnTime T S x using ENat.recTopCoe with
      | top => simp
      | coe a => exact_mod_cast Nat.add_one_le_iff
    rw [hlt, natCast_lt_firstReturnTime_iff]
    exact ⟨fun h j hj1 hjk ↦ h j hj1 (Nat.lt_succ_iff.mp hjk),
      fun h j hj1 hjk ↦ h j hj1 (Nat.lt_succ_of_le hjk)⟩

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]

/-- **Halmos's Anti-Collision Lemma** (preimage form): on `[CountablySeparated X]`, for measurable
`T : X → X` with `IsAperiodic T μ`, `K : ℕ`, and measurable `A` with `0 < μ A`, there exists
measurable `S ⊆ A` with `0 < μ S` and `Disjoint S (T^[j] ⁻¹' S)` for all `1 ≤ j < K`. -/
theorem exists_measurable_subset_pos_disjoint_iterate_preimage
    {T : X → X} {μ : Measure X} (hT : Measurable T) [IsAperiodic T μ]
    (K : ℕ) {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ A) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ A ∧ 0 < μ S ∧
      ∀ j : ℕ, 1 ≤ j → j < K → Disjoint S (T^[j] ⁻¹' S) := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let piece : (Σ m : ℕ, Fin m → Bool) → Set X := fun ⟨m, w⟩ ↦
    A ∩ (⋂ i : Fin m, {x : X | f x i.val = w i}) ∩
      ⋂ j : Fin K, ⋂ (_ : 1 ≤ j.val), ⋃ i : Fin m, {x : X | f (T^[j.val] x) i.val ≠ w i}
  have hpiece_meas : ∀ p : Σ m : ℕ, Fin m → Bool, MeasurableSet (piece p) := fun ⟨m, w⟩ ↦
    (hA.inter (MeasurableSet.iInter fun i : Fin m ↦
      ((measurable_pi_apply i.val).comp hf_meas) (measurableSet_singleton (w i)))).inter
      (MeasurableSet.iInter fun j : Fin K ↦ MeasurableSet.iInter fun _ : 1 ≤ j.val ↦
        MeasurableSet.iUnion fun i : Fin m ↦
          (((measurable_pi_apply i.val).comp (hf_meas.comp (hT.iterate j.val)))
            (measurableSet_singleton (w i))).compl)
  have hcov : A \ Function.periodicPts T ⊆ ⋃ p : Σ m : ℕ, Fin m → Bool, piece p := by
    rintro x ⟨hxA, hx_nper⟩
    have hdiff : ∀ j ∈ Finset.Ico 1 K, ∃ n : ℕ, f (T^[j] x) n ≠ f x n := fun j hj ↦ by
      have hfne : f (T^[j] x) ≠ f x := fun h ↦ hx_nper ⟨j, (Finset.mem_Ico.mp hj).1, hf_inj h⟩
      by_contra h; push Not at h; exact hfne (funext h)
    classical
    let nOf : ℕ → ℕ := fun j ↦ if hj : j ∈ Finset.Ico 1 K then Classical.choose (hdiff j hj) else 0
    let m : ℕ := (Finset.Ico 1 K).sup (fun j ↦ nOf j + 1)
    refine mem_iUnion.mpr ⟨⟨m, fun i ↦ f x i.val⟩, ⟨hxA, mem_iInter.mpr fun _ ↦ rfl⟩,
      mem_iInter.mpr fun ⟨j, hjK⟩ ↦ mem_iInter.mpr fun hj1 ↦ ?_⟩
    have hj : j ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨hj1, hjK⟩
    refine mem_iUnion.mpr ⟨⟨nOf j, Nat.lt_of_succ_le (Finset.le_sup (f := fun j ↦ nOf j + 1) hj)⟩,
      ?_⟩
    change f (T^[j] x) (nOf j) ≠ f x (nOf j)
    rw [show nOf j = Classical.choose (hdiff j hj) from dite_eq_left_of_eq_true (eq_true hj)]
    exact Classical.choose_spec (hdiff j hj)
  have hpos_union : 0 < μ (⋃ p : Σ m : ℕ, Fin m → Bool, piece p) := by_contra fun h0 ↦
    hμA.ne' (measure_mono_null (fun x hxA ↦ by_cases Or.inl (fun hp ↦ Or.inr (hcov ⟨hxA, hp⟩)))
      (measure_union_null (IsAperiodic.measure_periodicPts (T := T) (μ := μ))
        (nonpos_iff_eq_zero.mp (not_lt.mp h0))))
  obtain ⟨⟨m, w⟩, hp_pos⟩ : ∃ p : Σ m : ℕ, Fin m → Bool, 0 < μ (piece p) := by
    by_contra hall; push Not at hall
    exact hpos_union.ne' (measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp (hall p))
  refine ⟨piece ⟨m, w⟩, hpiece_meas ⟨m, w⟩, inter_subset_left.trans inter_subset_left, hp_pos,
    fun j hj1 hjK ↦ Set.disjoint_left.mpr fun x hx hTx ↦ ?_⟩
  rcases mem_iUnion.mp (mem_iInter.mp (mem_iInter.mp hx.2 ⟨j, hjK⟩) hj1) with ⟨i, hi⟩
  exact hi (mem_iInter.mp hTx.1.2 i)

/-- **Halmos's Anti-Collision Lemma** (first-return-time form). -/
theorem exists_measurable_subset_pos_le_firstReturnTime
    {T : X → X} {μ : Measure X} (hT : Measurable T) [IsAperiodic T μ]
    (K : ℕ) {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ A) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ A ∧ 0 < μ S ∧
      ∀ x ∈ S, (K : ℕ∞) ≤ firstReturnTime T S x := by
  obtain ⟨S, hSm, hSA, hSpos, hSdisj⟩ :=
    exists_measurable_subset_pos_disjoint_iterate_preimage hT K hA hμA
  exact ⟨S, hSm, hSA, hSpos, fun _ hx ↦ natCast_le_firstReturnTime_iff.mpr fun j hj1 hjK ↦
    Set.disjoint_left.mp (hSdisj j hj1 hjK) hx⟩

/-- **Halmos's Anti-Collision Lemma** (forward-image form for `T : X ≃ᵐ X`). -/
theorem exists_measurable_subset_pos_disjoint_iterate_image
    {T : X ≃ᵐ X} {μ : Measure X} [IsAperiodic T μ]
    (K : ℕ) {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ A) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ A ∧ 0 < μ S ∧
      ∀ j : ℕ, 1 ≤ j → j < K → Disjoint S ((T : X → X)^[j] '' S) := by
  obtain ⟨S, hSm, hSA, hSpos, hSdisj⟩ :=
    exists_measurable_subset_pos_disjoint_iterate_preimage T.measurable K hA hμA
  refine ⟨S, hSm, hSA, hSpos, fun j hj1 hjK ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ hy ⟨x, hx, rfl⟩; exact Set.disjoint_left.mp (hSdisj j hj1 hjK) hx hy

/-- **Halmos's Anti-Collision Lemma** (pairwise-disjoint tower form for `T : X ≃ᵐ X`). -/
theorem exists_measurable_subset_pos_pairwise_disjoint_iterate_image
    {T : X ≃ᵐ X} {μ : Measure X} [IsAperiodic T μ]
    (K : ℕ) {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ A) :
    ∃ S : Set X, MeasurableSet S ∧ S ⊆ A ∧ 0 < μ S ∧
      Pairwise (Disjoint on fun j : Fin K ↦ (T : X → X)^[j.val] '' S) := by
  obtain ⟨S, hSm, hSA, hSpos, hSdisj⟩ :=
    exists_measurable_subset_pos_disjoint_iterate_preimage T.measurable K hA hμA
  refine ⟨S, hSm, hSA, hSpos, ?_⟩
  suffices ∀ {i j : Fin K}, i.val < j.val → Disjoint ((T : X → X)^[i.val] '' S) ((T : X →
      X)^[j.val] '' S)
    from fun i j hij ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim this fun hgt ↦ (this hgt).symm
  intro i j hlt; refine Set.disjoint_left.mpr ?_; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
  rw [(Nat.add_sub_of_le hlt.le).symm, iterate_add_apply] at hEq
  have hx : (T : X → X)^[j.val - i.val] x₂ = x₁ := (T.injective.iterate i.val) hEq
  exact Set.disjoint_left.mp (hSdisj (j.val - i.val) (by omega) (by omega)) hx₂
    (by simpa [Set.mem_preimage, hx] using hx₁)

end HalmosAntiCollision

section CocountableSharpness

private lemma periodicPts_add_one_real : Function.periodicPts (fun x : ℝ ↦ x + 1) = ∅ := by
  ext x; simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
    mem_empty_iff_false, iff_false, not_exists, not_and]
  intro n hn hEq
  have hiter : ∀ k : ℕ, (fun y : ℝ ↦ y + 1)^[k] x = x + (k : ℝ) := fun k ↦
    Nat.rec (by simp) (fun k ih ↦ by rw [iterate_succ_apply', ih, Nat.cast_succ]; ring) k
  rw [hiter n] at hEq; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; linarith

/-- Translation `x ↦ x + 1` as a measurable equivalence of `(ℝ, countableCocountable ℝ)`. -/
def cocountableAddOneEquiv :
    @MeasurableEquiv ℝ ℝ (MeasurableSpace.countableCocountable ℝ)
      (MeasurableSpace.countableCocountable ℝ) :=
  MeasurableSpace.countableCocountableMeasurableEquiv (Equiv.addRight (1 : ℝ))

lemma cocountableAddOneEquiv_def :
    cocountableAddOneEquiv =
      MeasurableSpace.countableCocountableMeasurableEquiv (Equiv.addRight (1 : ℝ)) := rfl

@[simp, grind =] lemma cocountableAddOneEquiv_toEquiv :
    @MeasurableEquiv.toEquiv ℝ ℝ (MeasurableSpace.countableCocountable ℝ)
      (MeasurableSpace.countableCocountable ℝ) cocountableAddOneEquiv = Equiv.addRight (1 : ℝ) :=
  rfl

/-- Translation `x ↦ x + 1` preserves Dieudonné's `cocountableMeasure ℝ`. -/
theorem measurePreserving_cocountable_add_one :
    @MeasurePreserving ℝ ℝ (MeasurableSpace.countableCocountable ℝ)
      (MeasurableSpace.countableCocountable ℝ) (fun x : ℝ ↦ x + 1)
      (cocountableMeasure ℝ) (cocountableMeasure ℝ) := by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  have hmeas : Measurable (fun x : ℝ ↦ x + 1) := cocountableAddOneEquiv.measurable
  have hinj : Injective (fun x : ℝ ↦ x + 1) := cocountableAddOneEquiv.injective
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩; rw [Measure.map_apply hmeas hs]
  rcases MeasurableSpace.measurableSet_countableCocountable_iff.mp hs with hsc | hscc
  · rw [cocountableMeasure_apply_of_countable (hsc.preimage hinj),
      cocountableMeasure_apply_of_countable hsc]
  · rw [cocountableMeasure_apply_of_compl_countable
        (by rw [← Set.preimage_compl]; exact hscc.preimage hinj),
      cocountableMeasure_apply_of_compl_countable hscc]

/-- Translation `x ↦ x + 1` on `(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)` is aperiodic. -/
theorem isAperiodic_cocountable_add_one :
    @IsAperiodic ℝ (MeasurableSpace.countableCocountable ℝ)
      (fun x : ℝ ↦ x + 1) (cocountableMeasure ℝ) := by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  exact IsAperiodic.of_periodicPts_eq_empty periodicPts_add_one_real

/-- Sharpness of `[CountablySeparated X]` (preimage form): on
`(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)` with `x ↦ x + 1`, no positive-measure
measurable set `S` is `AEDisjoint` from `(· + 1) ⁻¹' S`. -/
theorem not_aedisjoint_preimage_cocountable_add_one :
    ∀ S : Set ℝ, MeasurableSet[MeasurableSpace.countableCocountable ℝ] S →
      0 < cocountableMeasure ℝ S →
      ¬ @AEDisjoint ℝ (MeasurableSpace.countableCocountable ℝ) (cocountableMeasure ℝ) S
        ((fun x : ℝ ↦ x + 1) ⁻¹' S) := by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  intro S hS hSpos hd
  have hScc : Sᶜ.Countable :=
    (MeasurableSpace.measurableSet_countableCocountable_iff.mp hS).resolve_left fun hcnt ↦
      hSpos.ne' (cocountableMeasure_apply_of_countable hcnt)
  have hIcc : (S ∩ (fun x : ℝ ↦ x + 1) ⁻¹' S)ᶜ.Countable := by
    rw [Set.compl_inter, ← Set.preimage_compl]
    exact hScc.union (hScc.preimage cocountableAddOneEquiv.injective)
  exact one_ne_zero ((cocountableMeasure_apply_of_compl_countable hIcc).symm.trans hd.eq)

/-- No positive-measure measurable set in `(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)` is
disjoint from its preimage under `x ↦ x + 1`. -/
theorem not_disjoint_preimage_cocountable_add_one :
    ∀ S : Set ℝ, MeasurableSet[MeasurableSpace.countableCocountable ℝ] S →
      0 < cocountableMeasure ℝ S → ¬ Disjoint S ((fun x : ℝ ↦ x + 1) ⁻¹' S) := by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  exact fun S hS hSpos hd ↦ not_aedisjoint_preimage_cocountable_add_one S hS hSpos hd.aedisjoint

/-- No positive-measure measurable set in `(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)` is
`AEDisjoint` from its forward image under `x ↦ x + 1`. -/
theorem not_aedisjoint_image_cocountable_add_one :
    ∀ S : Set ℝ, MeasurableSet[MeasurableSpace.countableCocountable ℝ] S →
      0 < cocountableMeasure ℝ S →
      ¬ @AEDisjoint ℝ (MeasurableSpace.countableCocountable ℝ) (cocountableMeasure ℝ) S
        ((fun x : ℝ ↦ x + 1) '' S) := by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  intro S hS hSpos hd
  have hScc : Sᶜ.Countable :=
    (MeasurableSpace.measurableSet_countableCocountable_iff.mp hS).resolve_left fun hcnt ↦
      hSpos.ne' (cocountableMeasure_apply_of_countable hcnt)
  have hbij : Bijective (fun x : ℝ ↦ x + 1) := cocountableAddOneEquiv.bijective
  have hIcc : (S ∩ (fun x : ℝ ↦ x + 1) '' S)ᶜ.Countable := by
    rw [Set.compl_inter, ← Set.image_compl_eq hbij]; exact hScc.union (hScc.image _)
  exact one_ne_zero ((cocountableMeasure_apply_of_compl_countable hIcc).symm.trans hd.eq)

/-- Sharpness of `[CountablySeparated X]` for Rokhlin's lemma at `N = 2`: on
`(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)` with `x ↦ x + 1`, no measurable Rokhlin tower
of height `2` exists with error `< 1`. -/
theorem not_exists_rokhlin_tower_two_cocountable_add_one :
    ¬ ∃ B : Set ℝ, MeasurableSet[MeasurableSpace.countableCocountable ℝ] B ∧
      Pairwise (Disjoint on fun j : Fin 2 ↦ (fun x : ℝ ↦ x + 1)^[j.val] '' B) ∧
      cocountableMeasure ℝ (Set.univ \ ⋃ j : Fin 2, (fun x : ℝ ↦ x + 1)^[j.val] '' B) < 1 := by
  let : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  rintro ⟨B, hBm, hdisj, herr⟩
  have hB0 : cocountableMeasure ℝ B = 0 := by_contra fun hne ↦ by
    have hd01 := hdisj (show (0 : Fin 2) ≠ 1 by decide)
    change Disjoint ((fun x : ℝ ↦ x + 1)^[0] '' B) ((fun x : ℝ ↦ x + 1)^[1] '' B) at hd01
    rw [iterate_zero, Set.image_id, iterate_one] at hd01
    exact not_aedisjoint_image_cocountable_add_one B hBm (pos_iff_ne_zero.mpr hne) hd01.aedisjoint
  have hTB0 : cocountableMeasure ℝ ((fun x : ℝ ↦ x + 1) '' B) = 0 := by
    have hpre : cocountableAddOneEquiv.symm ⁻¹' B = (fun x : ℝ ↦ x + 1) '' B := by
      ext x; refine ⟨fun hx ↦ ⟨cocountableAddOneEquiv.symm x, hx,
        cocountableAddOneEquiv.apply_symm_apply x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩; change cocountableAddOneEquiv.symm (cocountableAddOneEquiv y) ∈ B
      rwa [cocountableAddOneEquiv.symm_apply_apply]
    have hmp : MeasurePreserving cocountableAddOneEquiv (cocountableMeasure ℝ)
        (cocountableMeasure ℝ) := measurePreserving_cocountable_add_one
    rw [← hpre, (hmp.symm cocountableAddOneEquiv).measure_preimage hBm.nullMeasurableSet, hB0]
  have hU0 : cocountableMeasure ℝ (⋃ j : Fin 2, (fun x : ℝ ↦ x + 1)^[j.val] '' B) = 0 :=
    measure_iUnion_null fun j ↦ by fin_cases j; exacts [by simpa using hB0, by simpa using hTB0]
  have hfull : cocountableMeasure ℝ (Set.univ \ ⋃ j : Fin 2, (fun x : ℝ ↦ x + 1)^[j.val] '' B) =
      1 :=
    by rw [measure_sdiff_null hU0, measure_univ]
  exact lt_irrefl (1 : ℝ≥0∞) (hfull ▸ herr)

end CocountableSharpness

/-! ### 4. Orbit Saturation, Exhaustive Sets, Kakutani Towers, and Rokhlin's Lemma -/

section OrbitSaturationAndKakutani

private lemma measurableEmbedding_iterate {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] :=
  Nat.rec MeasurableEmbedding.id (fun _ ih ↦ by simpa only [iterate_succ] using ih.comp hf) n

private lemma measurableEquiv_iterate_symm_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T : X → X)^[n] ((T.symm : X → X)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm x), T.apply_symm_apply]

private lemma measurableEquiv_symm_iterate_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T.symm : X → X)^[n] ((T : X → X)^[n] x) = x :=
  measurableEquiv_iterate_symm_apply T.symm n x

private lemma measurableEquiv_iterate_image_eq_preimage {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (n : ℕ) (B : Set X) :
    (T : X → X)^[n] '' B = (T.symm : X → X)^[n] ⁻¹' B := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(T.symm : X → X)^[n] x, hx, measurableEquiv_iterate_symm_apply T n x⟩⟩
  rintro ⟨y, hy, rfl⟩; simpa only [mem_preimage, measurableEquiv_symm_iterate_apply] using hy

private lemma measurePreserving_image_iterate {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    μ ((T : X → X)^[n] '' B) = μ B := by
  rw [measurableEquiv_iterate_image_eq_preimage,
    ((hT.symm T).iterate n).measure_preimage hB.nullMeasurableSet]

variable {X : Type*} [MeasurableSpace X]

/-- Bidirectional `T`-orbit saturation `(⋃ n : ℕ, T^[n] '' B) ∪ (⋃ n : ℕ, T.symm^[n] '' B)`. -/
def orbitSaturation (T : X ≃ᵐ X) (B : Set X) : Set X :=
  (⋃ n : ℕ, (T : X → X)^[n] '' B) ∪ (⋃ n : ℕ, (T.symm : X → X)^[n] '' B)

lemma orbitSaturation_def (T : X ≃ᵐ X) (B : Set X) :
    orbitSaturation T B =
      (⋃ n : ℕ, (T : X → X)^[n] '' B) ∪ (⋃ n : ℕ, (T.symm : X → X)^[n] '' B) := rfl

@[simp, grind =] lemma mem_orbitSaturation_iff {T : X ≃ᵐ X} {B : Set X} {x : X} :
    x ∈ orbitSaturation T B ↔
      (∃ n : ℕ, (T : X → X)^[n] x ∈ B) ∨ (∃ n : ℕ, (T.symm : X → X)^[n] x ∈ B) := by
  rw [orbitSaturation_def, mem_union, mem_iUnion, mem_iUnion, or_comm]
  simp only [measurableEquiv_iterate_image_eq_preimage, mem_preimage, MeasurableEquiv.symm_symm]

/-- Equivalence of `orbitSaturation T B` with `⋃ n : ℤ, ((T.toEquiv ^ n : Perm X) : X → X) '' B`.
-/
theorem orbitSaturation_eq_iUnion_zpow (T : X ≃ᵐ X) (B : Set X) :
    orbitSaturation T B = ⋃ n : ℤ, ((T.toEquiv ^ n : Equiv.Perm X) : X → X) '' B := by
  ext x; rw [orbitSaturation_def, mem_union, mem_iUnion, mem_iUnion, mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro (⟨n, y, hy, rfl⟩ | ⟨n, y, hy, rfl⟩)
    · exact ⟨(n : ℤ), y, hy, congrFun (Equiv.Perm.coe_pow T.toEquiv n) y⟩
    · refine ⟨-(n : ℤ), y, hy, ?_⟩; rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact congrFun (Equiv.Perm.coe_pow T.toEquiv.symm n) y
  · rintro ⟨n, y, hy, rfl⟩; cases n with
    | ofNat k => exact Or.inl ⟨k, y, hy, (congrFun (Equiv.Perm.coe_pow T.toEquiv k) y).symm⟩
    | negSucc k =>
      refine Or.inr ⟨k + 1, y, hy, ?_⟩; rw [zpow_negSucc, ← inv_pow]
      exact (congrFun (Equiv.Perm.coe_pow T.toEquiv.symm (k + 1)) y).symm

lemma subset_orbitSaturation (T : X ≃ᵐ X) (B : Set X) : B ⊆ orbitSaturation T B :=
  fun _ hx ↦ mem_orbitSaturation_iff.mpr (Or.inl ⟨0, hx⟩)

lemma orbitSweep_subset_orbitSaturation (T : X ≃ᵐ X) (B : Set X) :
    orbitSweep T B ⊆ orbitSaturation T B :=
  fun _ hx ↦ mem_orbitSaturation_iff.mpr (Or.inl (mem_orbitSweep_iff.mp hx))

/-- `orbitSaturation T B` is measurable whenever `B` is measurable. -/
lemma measurableSet_orbitSaturation (T : X ≃ᵐ X) {B : Set X} (hB : MeasurableSet B) :
    MeasurableSet (orbitSaturation T B) :=
  (MeasurableSet.iUnion fun n ↦
      (measurableEmbedding_iterate T.measurableEmbedding n).measurableSet_image.mpr hB).union
    (MeasurableSet.iUnion fun n ↦
      (measurableEmbedding_iterate T.symm.measurableEmbedding n).measurableSet_image.mpr hB)

/-- `orbitSaturation T B` is strictly `T`-invariant. -/
@[simp] lemma preimage_orbitSaturation (T : X ≃ᵐ X) (B : Set X) :
    T ⁻¹' orbitSaturation T B = orbitSaturation T B := by
  ext x; simp only [mem_preimage, mem_orbitSaturation_iff]; refine ⟨?_, ?_⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact Or.inl ⟨n + 1, by simpa only [iterate_succ_apply] using hn⟩
    · cases n with
      | zero => exact Or.inl ⟨1, by simpa using hn⟩
      | succ k => exact Or.inr ⟨k, by simpa only [iterate_succ_apply, T.symm_apply_apply] using hn⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · cases n with
      | zero => exact Or.inr ⟨1, by simpa [T.symm_apply_apply] using hn⟩
      | succ k => exact Or.inl ⟨k, by simpa only [iterate_succ_apply] using hn⟩
    · exact Or.inr ⟨n + 1, by simpa only [iterate_succ_apply, T.symm_apply_apply] using hn⟩

/-- `orbitSaturation T B` is strictly forward-invariant under `T`. -/
@[simp] lemma image_orbitSaturation (T : X ≃ᵐ X) (B : Set X) :
    T '' orbitSaturation T B = orbitSaturation T B := by
  ext x; refine ⟨?_, fun hx ↦ ⟨T.symm x, ?_, T.apply_symm_apply x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ T ⁻¹' orbitSaturation T B := by rwa [preimage_orbitSaturation]
    exact hy'
  · have hpre : T (T.symm x) ∈ orbitSaturation T B := by simpa [T.apply_symm_apply] using hx
    exact (preimage_orbitSaturation T B) ▸ hpre

/-- `orbitSaturation T` is idempotent. -/
@[simp] lemma orbitSaturation_orbitSaturation (T : X ≃ᵐ X) (B : Set X) :
    orbitSaturation T (orbitSaturation T B) = orbitSaturation T B := by
  have hsymm : T.symm ⁻¹' orbitSaturation T B = orbitSaturation T B := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have himg : T (T.symm x) ∈ T '' orbitSaturation T B := ⟨T.symm x, hx, rfl⟩
      rwa [T.apply_symm_apply, image_orbitSaturation] at himg
    · rw [← image_orbitSaturation T B] at hx; rcases hx with ⟨y, hy, rfl⟩
      simpa [T.symm_apply_apply] using hy
  have hiter : ∀ n : ℕ, ∀ x, (T : X → X)^[n] x ∈ orbitSaturation T B → x ∈ orbitSaturation T B :=
    fun n ↦ Nat.rec (fun _ h ↦ h) (fun _ ih x h ↦
      preimage_orbitSaturation T B ▸ ih (T x) (by simpa only [iterate_succ_apply] using h)) n
  have hsiter : ∀ n : ℕ, ∀ x,
      (T.symm : X → X)^[n] x ∈ orbitSaturation T B → x ∈ orbitSaturation T B :=
    fun n ↦ Nat.rec (fun _ h ↦ h) (fun _ ih x h ↦
      hsymm ▸ ih (T.symm x) (by simpa only [iterate_succ_apply] using h)) n
  exact Subset.antisymm (fun x hx ↦ (mem_orbitSaturation_iff.mp hx).elim
    (fun ⟨n, hn⟩ ↦ hiter n x hn) (fun ⟨n, hn⟩ ↦ hsiter n x hn)) (subset_orbitSaturation T _)

@[simp] lemma orbitSaturation_empty (T : X ≃ᵐ X) : orbitSaturation T ∅ = ∅ := by ext x; simp

lemma orbitSaturation_union (T : X ≃ᵐ X) (A B : Set X) :
    orbitSaturation T (A ∪ B) = orbitSaturation T A ∪ orbitSaturation T B := by
  ext x; simp [exists_or]; tauto

lemma orbitSaturation_iUnion {ι : Type*} (T : X ≃ᵐ X) (B : ι → Set X) :
    orbitSaturation T (⋃ i, B i) = ⋃ i, orbitSaturation T (B i) := by
  ext x; simp only [mem_orbitSaturation_iff, mem_iUnion]
  exact ⟨fun h ↦ h.elim (fun ⟨n, i, hi⟩ ↦ ⟨i, Or.inl ⟨n, hi⟩⟩)
      (fun ⟨n, i, hi⟩ ↦ ⟨i, Or.inr ⟨n, hi⟩⟩),
    fun ⟨i, h⟩ ↦ h.elim (fun ⟨n, hi⟩ ↦ Or.inl ⟨n, i, hi⟩) (fun ⟨n, hi⟩ ↦ Or.inr ⟨n, i, hi⟩)⟩

lemma orbitSaturation_mono (T : X ≃ᵐ X) {A B : Set X} (h : A ⊆ B) :
    orbitSaturation T A ⊆ orbitSaturation T B := fun _ hx ↦
  (mem_orbitSaturation_iff.mp hx).elim
    (fun ⟨n, hn⟩ ↦ mem_orbitSaturation_iff.mpr (Or.inl ⟨n, h hn⟩))
    (fun ⟨n, hn⟩ ↦ mem_orbitSaturation_iff.mpr (Or.inr ⟨n, h hn⟩))

/-- Two orbit saturations are disjoint iff the first is disjoint from the second's base set. -/
lemma disjoint_orbitSaturation_iff_right (T : X ≃ᵐ X) (A B : Set X) :
    Disjoint (orbitSaturation T A) (orbitSaturation T B) ↔ Disjoint (orbitSaturation T A) B := by
  refine ⟨fun h ↦ h.mono_right (subset_orbitSaturation T B),
    fun h ↦ Set.disjoint_left.mpr fun x hxA hxB ↦ ?_⟩
  have hiter : ∀ n : ℕ, (T : X → X)^[n] x ∈ orbitSaturation T A := fun n ↦ by
    have hmem : (T : X → X)^[n] x ∈ orbitSaturation T (orbitSaturation T A) :=
      mem_orbitSaturation_iff.mpr
        (Or.inr ⟨n, by simpa [measurableEquiv_symm_iterate_apply] using hxA⟩)
    rwa [orbitSaturation_orbitSaturation] at hmem
  have hsiter : ∀ n : ℕ, (T.symm : X → X)^[n] x ∈ orbitSaturation T A := fun n ↦ by
    have hmem : (T.symm : X → X)^[n] x ∈ orbitSaturation T (orbitSaturation T A) :=
      mem_orbitSaturation_iff.mpr
        (Or.inl ⟨n, by simpa [measurableEquiv_iterate_symm_apply] using hxA⟩)
    rwa [orbitSaturation_orbitSaturation] at hmem
  exact (mem_orbitSaturation_iff.mp hxB).elim (fun ⟨n, hn⟩ ↦ Set.disjoint_left.mp h (hiter n) hn)
    (fun ⟨n, hn⟩ ↦ Set.disjoint_left.mp h (hsiter n) hn)

lemma disjoint_orbitSaturation_iff_left (T : X ≃ᵐ X) (A B : Set X) :
    Disjoint (orbitSaturation T A) (orbitSaturation T B) ↔ Disjoint A (orbitSaturation T B) := by
  rw [disjoint_comm, disjoint_orbitSaturation_iff_right, disjoint_comm]

/-- A measurable subset `S ⊆ X` is exhaustive for `(T, μ)` if `⋃ n : ℕ, T^[n + 1] ⁻¹' S` has full
`μ`-measure. -/
def IsExhaustiveSet (T : X → X) (μ : Measure X) (S : Set X) : Prop :=
  MeasurableSet S ∧ μ (Set.univ \ ⋃ n : ℕ, T^[n + 1] ⁻¹' S) = 0

lemma isExhaustiveSet_def (T : X → X) (μ : Measure X) (S : Set X) :
    IsExhaustiveSet T μ S ↔ MeasurableSet S ∧ μ (Set.univ \ ⋃ n : ℕ, T^[n + 1] ⁻¹' S) = 0 :=
  Iff.rfl

@[simp, grind =] lemma isExhaustiveSet_iff {T : X → X} {μ : Measure X} {S : Set X} :
    IsExhaustiveSet T μ S ↔ MeasurableSet S ∧ μ (Set.univ \ ⋃ n : ℕ, T^[n + 1] ⁻¹' S) = 0 :=
  Iff.rfl

/-- The `l`-th return-time slice `S_l := {x ∈ S | firstReturnTime T S x = (l : ℕ∞)}`. -/
def returnTimeSlice {Y : Type*} (T : Y → Y) (S : Set Y) (l : ℕ) : Set Y :=
  {x ∈ S | firstReturnTime T S x = (l : ℕ∞)}

lemma returnTimeSlice_def {Y : Type*} (T : Y → Y) (S : Set Y) (l : ℕ) :
    returnTimeSlice T S l = {x ∈ S | firstReturnTime T S x = (l : ℕ∞)} := rfl

@[simp, grind =] lemma mem_returnTimeSlice_iff {Y : Type*} {T : Y → Y} {S : Set Y} {l : ℕ} {x : Y} :
    x ∈ returnTimeSlice T S l ↔ x ∈ S ∧ firstReturnTime T S x = (l : ℕ∞) := Iff.rfl

@[simp] lemma returnTimeSlice_zero {Y : Type*} (T : Y → Y) (S : Set Y) :
    returnTimeSlice T S 0 = ∅ := by
  ext x; simp only [mem_returnTimeSlice_iff, Nat.cast_zero, mem_empty_iff_false, iff_false, not_and]
  exact fun _ h0 ↦ not_lt_of_ge (h0 ▸ one_le_firstReturnTime T S x) zero_lt_one

lemma returnTimeSlice_subset {Y : Type*} (T : Y → Y) (S : Set Y) (l : ℕ) :
    returnTimeSlice T S l ⊆ S := fun _ hx ↦ hx.1

lemma measurableSet_returnTimeSlice {T : X → X} {S : Set X} (hT : Measurable T)
    (hS : MeasurableSet S) (l : ℕ) : MeasurableSet (returnTimeSlice T S l) :=
  hS.inter ((measurable_firstReturnTime hT hS) (measurableSet_singleton (l : ℕ∞)))

lemma pairwise_disjoint_returnTimeSlice {Y : Type*} (T : Y → Y) (S : Set Y) :
    Pairwise (Disjoint on returnTimeSlice T S) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne (Nat.cast_injective (hx₁.2.symm.trans hx₂.2))

/-- If `(S i)_{i : ι}` have pairwise disjoint `T`-orbit saturations, then on `S i`,
`firstReturnTime T (⋃ j, S j) x = firstReturnTime T (S i) x`. -/
theorem firstReturnTime_iUnion_eq {ι : Type*} {T : X ≃ᵐ X} {S : ι → Set X}
    (hd : Pairwise (Disjoint on fun i ↦ orbitSaturation T (S i))) {i : ι} {x : X} (hx : x ∈ S i) :
    firstReturnTime T (⋃ j, S j) x = firstReturnTime T (S i) x := by
  rw [firstReturnTime_def, firstReturnTime_def]; congr 2; ext n
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ mem_iUnion.mpr ⟨i, h⟩⟩
  rcases mem_iUnion.mp h with ⟨j, hj⟩
  by_cases hij : i = j
  · exact hij ▸ hj
  · have hxi : (T : X → X)^[n] x ∈ orbitSaturation T (S i) :=
      mem_orbitSaturation_iff.mpr
        (Or.inr ⟨n, by simpa [measurableEquiv_symm_iterate_apply] using hx⟩)
    exact (Set.disjoint_left.mp (hd hij) hxi (subset_orbitSaturation T (S j) hj)).elim

/-- If `S₁` and `S₂` have disjoint `T`-orbit saturations, then on `S₁`,
`firstReturnTime T (S₁ ∪ S₂) x = firstReturnTime T S₁ x`. -/
theorem firstReturnTime_union_eq_left {T : X ≃ᵐ X} {S₁ S₂ : Set X}
    (hd : Disjoint (orbitSaturation T S₁) (orbitSaturation T S₂)) {x : X} (hx : x ∈ S₁) :
    firstReturnTime T (S₁ ∪ S₂) x = firstReturnTime T S₁ x := by
  rw [firstReturnTime_def, firstReturnTime_def]; congr 2; ext n
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.resolve_right fun h2 ↦ ?_, Or.inl⟩
  have hx1 : (T : X → X)^[n] x ∈ orbitSaturation T S₁ :=
    mem_orbitSaturation_iff.mpr (Or.inr ⟨n, by simpa [measurableEquiv_symm_iterate_apply] using hx⟩)
  exact Set.disjoint_left.mp hd hx1 (subset_orbitSaturation T S₂ h2)

/-- On a finite measure space with `MeasurePreserving T μ μ`, `S` is exhaustive iff `S` is
measurable and `orbitSweep T S` has full measure. -/
theorem isExhaustiveSet_iff_measure_compl_orbitSweep_eq_zero {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {S : Set X} :
    IsExhaustiveSet T μ S ↔ MeasurableSet S ∧ μ (Set.univ \ orbitSweep T S) = 0 := by
  refine and_congr_right fun hS ↦ ?_
  rw [measure_sdiff (subset_univ _)
      (MeasurableSet.iUnion fun n ↦ hT.measurable.iterate (n + 1) hS).nullMeasurableSet
      (measure_ne_top μ _),
    measure_sdiff (subset_univ _) (measurableSet_orbitSweep hT.measurable hS).nullMeasurableSet
      (measure_ne_top μ _), hT.measure_iUnion_succ_preimage_eq_orbitSweep hS]

/-- On a finite measure space with `T : X ≃ᵐ X` and `MeasurePreserving T μ μ`, `S` is exhaustive
iff `S` is measurable and `orbitSaturation T S` has full measure. -/
theorem isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {S : Set X} :
    IsExhaustiveSet T μ S ↔ MeasurableSet S ∧ μ (Set.univ \ orbitSaturation T S) = 0 := by
  rw [isExhaustiveSet_iff_measure_compl_orbitSweep_eq_zero hT]
  refine and_congr_right fun hS ↦ ⟨fun h ↦
    measure_mono_null (sdiff_subset_sdiff_right (orbitSweep_subset_orbitSaturation T S)) h,
    fun h ↦ ?_⟩
  have hstep : T.symm ⁻¹' orbitSweep T S =ᵐ[μ] orbitSweep T S := by
    have h1 := (hT.symm T).quasiMeasurePreserving.preimage_ae_eq (hT.preimage_orbitSweep_ae_eq hS)
    exact ((show T.symm ⁻¹' (T ⁻¹' orbitSweep T S) = orbitSweep T S by ext x; simp) ▸ h1).symm
  have hiter : ∀ n : ℕ, (T.symm : X → X)^[n] ⁻¹' orbitSweep T S =ᵐ[μ] orbitSweep T S := fun n ↦ by
    induction n with
    | zero => exact EventuallyEqSet.rfl
    | succ m ih =>
      rw [iterate_succ', Set.preimage_comp]
      exact (((hT.symm T).iterate m).quasiMeasurePreserving.preimage_ae_eq hstep).trans ih
  have hdiff_null : μ (orbitSaturation T S \ orbitSweep T S) = 0 := by
    refine measure_mono_null
      (t := ⋃ n : ℕ, ((T.symm : X → X)^[n] ⁻¹' orbitSweep T S \ orbitSweep T S))
      (fun x hx ↦ (mem_orbitSaturation_iff.mp hx.1).elim
        (fun ⟨n, hn⟩ ↦ (hx.2 (mem_orbitSweep_iff.mpr ⟨n, hn⟩)).elim)
        (fun ⟨n, hn⟩ ↦ mem_iUnion.mpr ⟨n, subset_orbitSweep T S hn, hx.2⟩))
      (measure_iUnion_null fun n ↦ ?_)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hiter n] with x hx hmem using hmem.2 (hx.mp hmem.1)
  exact measure_mono_null (fun x hx ↦
    by_cases (fun hSat : x ∈ orbitSaturation T S ↦ Or.inr ⟨hSat, hx.2⟩)
      (fun hSat ↦ Or.inl ⟨trivial, hSat⟩)) (measure_union_null h hdiff_null)

/-- Under an ergodic map on a finite measure space, every positive-measure measurable set is
exhaustive. -/
theorem _root_.Ergodic.isExhaustiveSet_of_pos {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : Ergodic T μ) {S : Set X} (hS : MeasurableSet S) (hμS : μ S ≠ 0) :
    IsExhaustiveSet T μ S := by
  rw [isExhaustiveSet_iff_measure_compl_orbitSweep_eq_zero hT.toMeasurePreserving]
  refine ⟨hS, ?_⟩
  rw [measure_sdiff (subset_univ _) (measurableSet_orbitSweep hT.measurable hS).nullMeasurableSet
    (measure_ne_top μ _), hT.measure_orbitSweep_eq_univ hS hμS, tsub_self]

/-- **Forward Kakutani Tower Disjointness**: for injective `T`, the cells
`T^[j] '' returnTimeSlice T S l` (`0 ≤ j < l`) are pairwise disjoint across `(l, j) : Σ l, Fin l`.
-/
theorem pairwise_disjoint_kakutaniTower {Y : Type*} {T : Y → Y} (hInj : Injective T) (S : Set Y) :
    Pairwise (Disjoint on fun p : Σ l : ℕ, Fin l ↦ T^[p.2.val] '' returnTimeSlice T S p.1) := by
  suffices ∀ {p₁ p₂ : Σ l : ℕ, Fin l}, p₁ ≠ p₂ → p₁.2.val ≤ p₂.2.val →
      Disjoint (T^[p₁.2.val] '' returnTimeSlice T S p₁.1)
        (T^[p₂.2.val] '' returnTimeSlice T S p₂.1) by
    intro p₁ p₂ hne
    exact (le_total p₁.2.val p₂.2.val).elim (this hne) fun hle ↦ (this hne.symm hle).symm
  rintro ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ hne (hle : j₁.val ≤ j₂.val)
  refine Set.disjoint_left.mpr ?_; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
  change T^[j₂.val] x₂ = T^[j₁.val] x₁ at hEq
  rcases eq_or_lt_of_le hle with hjeq | hjlt
  · have hx_eq : x₁ = x₂ := (hInj.iterate j₁.val) (hjeq ▸ hEq.symm)
    have hl_eq : l₁ = l₂ := Nat.cast_injective (hx₁.2.symm.trans (hx_eq ▸ hx₂.2))
    apply hne; subst hl_eq; congr; exact Fin.ext hjeq
  · have hdiff_lt : j₂.val - j₁.val < l₂ := lt_of_le_of_lt (Nat.sub_le _ _) j₂.isLt
    have hdiff_pos : 1 ≤ j₂.val - j₁.val := Nat.le_sub_of_add_le' (Nat.succ_le_of_lt hjlt)
    rw [(Nat.add_sub_of_le hjlt.le).symm, iterate_add_apply] at hEq
    have hx_eq : x₁ = T^[j₂.val - j₁.val] x₂ := (hInj.iterate j₁.val) hEq.symm
    exact (firstReturnTime_eq_nat_iff.mp hx₂.2).2.2 (j₂.val -
        j₁.val) hdiff_pos hdiff_lt (hx_eq ▸ hx₁.1)

lemma measurableSet_kakutaniTower_cell (T : X ≃ᵐ X) {S : Set X} (hS : MeasurableSet S)
    (p : Σ l : ℕ, Fin l) : MeasurableSet ((T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) :=
  (measurableEmbedding_iterate T.measurableEmbedding p.2.val).measurableSet_image.mpr
    (measurableSet_returnTimeSlice T.measurable hS p.1)

private lemma measure_iUnion_kakutaniTower_eq_tsum {T : X ≃ᵐ X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {S : Set X} (hS : MeasurableSet S) :
    μ (⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) =
      ∑' l : ℕ, (l : ℝ≥0∞) * μ (returnTimeSlice T S l) := by
  rw [measure_iUnion (pairwise_disjoint_kakutaniTower T.injective S)
    (measurableSet_kakutaniTower_cell T hS), tsum_sigma']
  refine tsum_congr fun l ↦ ?_
  have hstep : ∀ j : Fin l,
      μ ((T : X → X)^[j.val] '' returnTimeSlice T S l) = μ (returnTimeSlice T S l) := fun j ↦
    measurePreserving_image_iterate hT (measurableSet_returnTimeSlice T.measurable hS l) j.val
  simp [hstep, tsum_fintype]

/-- The total measure of the forward Kakutani tower over `S` equals `μ (orbitSweep T S)`. -/
theorem MeasurePreserving.measure_iUnion_kakutaniTower_eq_orbitSweep {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {S : Set X} (hS : MeasurableSet S) :
    μ (⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) =
      μ (orbitSweep T S) := by
  have hS_ae : S =ᵐ[μ] ⋃ l : ℕ, returnTimeSlice T S l := by
    filter_upwards [hT.ae_firstReturnTime_ne_top hS.nullMeasurableSet] with x hx
    simp only [mem_iUnion, mem_returnTimeSlice_iff]
    refine ⟨fun hxS ↦ ?_, fun ⟨_, hxS, _⟩ ↦ hxS⟩
    cases hret : firstReturnTime T S x using ENat.recTopCoe with
    | top => exact (hx hxS hret).elim
    | coe l => exact ⟨l, hxS, rfl⟩
  have hKac : ∫⁻ x in S, (firstReturnTime T S x : ℝ≥0∞) ∂μ =
      ∑' l : ℕ, (l : ℝ≥0∞) * μ (returnTimeSlice T S l) := by
    rw [Measure.restrict_congr_set hS_ae,
      lintegral_iUnion (measurableSet_returnTimeSlice T.measurable hS)
        (pairwise_disjoint_returnTimeSlice T S)]
    refine tsum_congr fun l ↦ ?_
    rw [setLIntegral_congr_fun (measurableSet_returnTimeSlice T.measurable hS l)
      (fun _ hx ↦ by simp [hx.2] : EqOn _ (fun _ ↦ (l : ℝ≥0∞)) _), setLIntegral_const]
  rw [measure_iUnion_kakutaniTower_eq_tsum hT hS, ← hKac,
    hT.setLIntegral_firstReturnTime_eq_measure_orbitSweep hS]

/-- For an exhaustive set `S`, the forward Kakutani tower covers `X` mod `μ`. -/
theorem MeasurePreserving.measure_compl_iUnion_kakutaniTower_eq_zero {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {S : Set X} (hS : IsExhaustiveSet T μ S) :
    μ (Set.univ \ ⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) = 0 := by
  have hsp := measure_sdiff (subset_univ (orbitSweep T S))
    (measurableSet_orbitSweep hT.measurable hS.1).nullMeasurableSet (measure_ne_top μ _)
  rw [((isExhaustiveSet_iff_measure_compl_orbitSweep_eq_zero hT).mp hS).2] at hsp
  have hSw : μ (orbitSweep T S) = μ Set.univ :=
    le_antisymm (measure_mono (subset_univ _)) (tsub_eq_zero_iff_le.mp hsp.symm)
  rw [measure_sdiff (subset_univ _)
      (MeasurableSet.iUnion (measurableSet_kakutaniTower_cell T hS.1)).nullMeasurableSet
      (measure_ne_top μ _),
    hT.measure_iUnion_kakutaniTower_eq_orbitSweep hS.1, hSw, tsub_self]

/-- The forward Kakutani tower over an exhaustive set `S` is a measurable mod-`0` partition of
`(X, μ)`. -/
theorem MeasurePreserving.isMeasurableModZeroPartition_kakutaniTower {T : X ≃ᵐ X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {S : Set X} (hS : IsExhaustiveSet T μ S) :
    IsMeasurableModZeroPartition μ
      (fun p : Σ l : ℕ, Fin l ↦ (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) :=
  ⟨measurableSet_kakutaniTower_cell T hS.1,
    fun _ _ hij ↦ (pairwise_disjoint_kakutaniTower T.injective S hij).aedisjoint,
    hT.measure_compl_iUnion_kakutaniTower_eq_zero hS⟩

/-- **Zorn Exhaustion by Pairwise Orbit-Disjoint Sets**: if every positive-measure `T`-invariant
measurable set `A` contains a positive-measure measurable subset `C ⊆ A` satisfying `Q C`, then
there exists a countable family `ℱ` of positive-measure measurable sets satisfying `Q` with
pairwise disjoint `orbitSaturation`s whose union `⋃₀ ℱ` is exhaustive for `(T, μ)`. -/
theorem MeasurePreserving.exists_countable_disjoint_orbitSaturation_exhaustive
    {T : X ≃ᵐ X} {μ : Measure X} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {Q : Set X → Prop}
    (hstep : ∀ A : Set X, MeasurableSet A → T ⁻¹' A = A → 0 < μ A →
      ∃ C : Set X, MeasurableSet C ∧ C ⊆ A ∧ 0 < μ C ∧ Q C) :
    ∃ ℱ : Set (Set X), ℱ.Countable ∧
      (∀ C ∈ ℱ, MeasurableSet C ∧ 0 < μ C ∧ Q C) ∧
      ℱ.Pairwise (Disjoint on orbitSaturation T) ∧ IsExhaustiveSet T μ (⋃₀ ℱ) := by
  let Adm : Set (Set (Set X)) :=
    {ℱ | (∀ C ∈ ℱ, MeasurableSet C ∧ 0 < μ C ∧ Q C) ∧ ℱ.Pairwise (Disjoint on orbitSaturation T)}
  obtain ⟨ℱ, hℱ_max⟩ := zorn_subset Adm fun c hc hchain ↦
    ⟨⋃₀ c, ⟨fun C ⟨ℱ, hℱc, hCℱ⟩ ↦ (hc hℱc).1 C hCℱ,
      fun C₁ ⟨ℱ₁, hℱ₁c, hC₁⟩ C₂ ⟨ℱ₂, hℱ₂c, hC₂⟩ hne ↦
        (hchain.total hℱ₁c hℱ₂c).elim (fun h12 ↦ (hc hℱ₂c).2 (h12 hC₁) hC₂ hne)
          (fun h21 ↦ (hc hℱ₁c).2 hC₁ (h21 hC₂) hne)⟩, fun _ hℱ ↦ subset_sUnion_of_mem hℱ⟩
  obtain ⟨hℱ_prop, hℱ_disj⟩ := hℱ_max.prop
  have hℱ_cnt : ℱ.Countable := by
    have hcnt : ({C : ℱ | 0 < μ (orbitSaturation T C.val)} : Set ℱ).Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion
        (fun C ↦ measurableSet_orbitSaturation T (hℱ_prop C.val C.property).1)
        (fun C₁ C₂ hne ↦ hℱ_disj C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne))
    have huniv : ({C : ℱ | 0 < μ (orbitSaturation T C.val)} : Set ℱ) = Set.univ :=
      eq_univ_of_forall fun C ↦ (hℱ_prop C.val C.property).2.1.trans_le
        (measure_mono (subset_orbitSaturation T C.val))
    rw [huniv] at hcnt; exact Set.countable_coe_iff.mp (countable_univ_iff.mp hcnt)
  have hS_meas : MeasurableSet (⋃₀ ℱ) := MeasurableSet.sUnion hℱ_cnt fun C hC ↦ (hℱ_prop C hC).1
  refine ⟨ℱ, hℱ_cnt, hℱ_prop, hℱ_disj,
    (isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero hT).mpr ⟨hS_meas, ?_⟩⟩
  by_contra hrem
  let A : Set X := Set.univ \ orbitSaturation T (⋃₀ ℱ)
  have hA_inv : T ⁻¹' A = A := by
    ext x; simp only [A, mem_preimage, Set.mem_sdiff, mem_univ, true_and]
    rw [← mem_preimage, preimage_orbitSaturation]
  obtain ⟨C, hCm, hCA, hCpos, hCQ⟩ :=
    hstep A (MeasurableSet.univ.diff (measurableSet_orbitSaturation T hS_meas))
      hA_inv (pos_iff_ne_zero.mpr hrem)
  have hC_disj : Disjoint (orbitSaturation T (⋃₀ ℱ)) (orbitSaturation T C) :=
    (disjoint_orbitSaturation_iff_right T (⋃₀ ℱ) C).mpr
      (Set.disjoint_left.mpr fun _ hxSat hxC ↦ (hCA hxC).2 hxSat)
  have hC_nmem : C ∉ ℱ := fun hCℱ ↦ hCpos.ne' <| by
    rw [eq_empty_of_subset_empty fun x hxC ↦
      (hCA hxC).2 (subset_orbitSaturation T (⋃₀ ℱ) (subset_sUnion_of_mem hCℱ hxC)), measure_empty]
  have hins : insert C ℱ ∈ Adm := ⟨fun D hD ↦ hD.elim (fun h ↦ h ▸ ⟨hCm, hCpos, hCQ⟩) (hℱ_prop D),
    Set.pairwise_insert.mpr ⟨hℱ_disj, fun D hD _ ↦
      let hDsub := orbitSaturation_mono T (subset_sUnion_of_mem hD)
      ⟨(hC_disj.mono_left hDsub).symm, hC_disj.mono_left hDsub⟩⟩⟩
  exact hC_nmem (hℱ_max.eq_of_subset hins (subset_insert C ℱ) ▸ mem_insert C ℱ)

/-- Every aperiodic finite-measure-preserving `T : X ≃ᵐ X` on `[CountablySeparated X]` admits an
exhaustive set `S` with `K ≤ firstReturnTime T S x` everywhere on `S`. -/
theorem MeasurePreserving.exists_isExhaustiveSet_le_firstReturnTime
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) [IsAperiodic T μ] (K : ℕ) :
    ∃ S : Set X, IsExhaustiveSet T μ S ∧ ∀ x ∈ S, (K : ℕ∞) ≤ firstReturnTime T S x := by
  obtain ⟨ℱ, _, hℱ_prop, hℱ_disj, hExh⟩ :=
    hT.exists_countable_disjoint_orbitSaturation_exhaustive
      (Q := fun C ↦ ∀ x ∈ C, (K : ℕ∞) ≤ firstReturnTime T C x)
      fun A hAm _ hApos ↦ exists_measurable_subset_pos_le_firstReturnTime T.measurable K hAm hApos
  refine ⟨⋃₀ ℱ, hExh, fun x ⟨C, hCℱ, hxC⟩ ↦ ?_⟩
  rw [show ⋃₀ ℱ = ⋃ D : ℱ, D.val by ext; simp,
    firstReturnTime_iUnion_eq (S := fun D : ℱ ↦ D.val)
      (fun D₁ D₂ hne ↦ hℱ_disj D₁.property D₂.property (Subtype.coe_ne_coe.mpr hne))
      (i := (⟨C, hCℱ⟩ : ℱ)) hxC]
  exact (hℱ_prop C hCℱ).2.2 x hxC

/-- **Rokhlin's Lemma**: for an aperiodic measure-preserving `T : X ≃ᵐ X` on a countably separated
probability space `(X, μ)`, every `1 ≤ N`, and every `0 < ε`, there exists a measurable base `B`
whose `N` translates `B, T B, ..., T^{N - 1} B` are pairwise disjoint and cover `X` up to `< ε`. -/
theorem exists_rokhlin_tower [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ]
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧
      Pairwise (Disjoint on fun j : Fin N ↦ (T : X → X)^[j.val] '' B) ∧
      μ (Set.univ \ ⋃ j : Fin N, (T : X → X)^[j.val] '' B) < ε := by
  obtain ⟨K, _, hNKε⟩ : ∃ K : ℕ, 1 ≤ K ∧ (N : ℝ≥0∞) < (K : ℝ≥0∞) * ε :=
    (eq_or_lt_of_le (le_top : ε ≤ ∞)).elim
      (fun htop ↦ ⟨1, le_rfl, by simp [htop, ENNReal.natCast_lt_top]⟩) fun hε_lt ↦ by
        obtain ⟨K, hK⟩ :=
          ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.natCast_ne_top N) hε.ne')
        exact ⟨max K 1, le_max_right K 1, (ENNReal.div_lt_iff (Or.inl hε.ne')
          (Or.inl hε_lt.ne)).mp (hK.trans_le (Nat.cast_le.mpr (le_max_left K 1)))⟩
  obtain ⟨S, hS_exh, hS_ret⟩ := hT.exists_isExhaustiveSet_le_firstReturnTime K
  let cell : ℕ → ℕ → Set X := fun l m ↦ (T : X → X)^[m] '' returnTimeSlice T S l
  let B : Set X := ⋃ l : ℕ, ⋃ q : Fin (l / N), cell l (q.val * N)
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun q ↦
    (measurableEmbedding_iterate T.measurableEmbedding (q.val * N)).measurableSet_image.mpr
      (measurableSet_returnTimeSlice T.measurable hS_exh.1 l)
  have himg_B : ∀ j : Fin N,
      (T : X → X)^[j.val] '' B = ⋃ l : ℕ, ⋃ q : Fin (l / N), cell l (q.val * N + j.val) :=
          fun j ↦ by
    simp only [B, cell, Set.image_iUnion, ← Set.image_comp, ← Function.iterate_add, add_comm j.val]
  have hdisj_B : Pairwise (Disjoint on fun j : Fin N ↦ (T : X → X)^[j.val] '' B) :=
      fun j₁ j₂ hne ↦ by
    change Disjoint ((T : X → X)^[j₁.val] '' B) ((T : X →
        X)^[j₂.val] '' B); rw [himg_B j₁, himg_B j₂]
    refine Set.disjoint_iUnion_left.mpr fun l₁ ↦ Set.disjoint_iUnion_left.mpr fun q₁ ↦
      Set.disjoint_iUnion_right.mpr fun l₂ ↦ Set.disjoint_iUnion_right.mpr fun q₂ ↦ ?_
    have hlt : ∀ {l : ℕ} (q : Fin (l / N)) (j : Fin N), q.val * N + j.val < l := fun {l} q j ↦
      lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (by simpa only [Nat.succ_mul] using
        (Nat.mul_le_mul_right N (Nat.succ_le_of_lt q.isLt)).trans (Nat.div_mul_le_self l N))
    have hp_ne : (⟨l₁, ⟨q₁.val * N + j₁.val, hlt q₁ j₁⟩⟩ : Σ l : ℕ, Fin l) ≠
        ⟨l₂, ⟨q₂.val * N + j₂.val, hlt q₂ j₂⟩⟩ := fun heq ↦ hne <| Fin.ext <| by
      have hval : ((⟨l₁, ⟨q₁.val * N + j₁.val, hlt q₁ j₁⟩⟩ : Σ l : ℕ, Fin l).2 : ℕ) =
          ((⟨l₂, ⟨q₂.val * N + j₂.val, hlt q₂ j₂⟩⟩ : Σ l : ℕ, Fin l).2 : ℕ) := by rw [heq]
      dsimp only at hval
      rw [← Nat.mul_add_mod_of_lt j₁.isLt (a := q₁.val), hval, Nat.mul_add_mod_of_lt j₂.isLt]
    exact pairwise_disjoint_kakutaniTower T.injective S hp_ne
  let R : Set X := ⋃ l : ℕ, ⋃ r : Fin (l % N), cell l ((l / N) * N + r.val)
  have hcov_sub : (⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) ⊆
      (⋃ j : Fin N, (T : X → X)^[j.val] '' B) ∪ R := fun x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨⟨l, m⟩, hxm⟩; have hm_lt : m.val < l := m.isLt
    by_cases hlt : m.val < (l / N) * N
    · left
      have hq : m.val / N < l / N := (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr hlt
      have hj : m.val % N < N := Nat.mod_lt m.val (by omega)
      refine mem_iUnion.mpr ⟨⟨m.val % N, hj⟩, ?_⟩; rw [himg_B ⟨m.val % N, hj⟩]
      refine mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨⟨m.val / N, hq⟩, ?_⟩⟩
      have hdiv : (m.val / N) * N + m.val % N = m.val := by rw [mul_comm, Nat.div_add_mod]
      simpa only [cell, hdiv] using hxm
    · right
      have hdm : (l / N) * N + l % N = l := by rw [mul_comm, Nat.div_add_mod]
      refine mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨⟨m.val - (l / N) * N, by omega⟩, ?_⟩⟩
      have heq : (l / N) * N + (m.val - (l / N) * N) = m.val := by omega
      simpa only [cell, heq] using hxm
  have hμR_le : μ R ≤ (N : ℝ≥0∞) * ∑' l : ℕ, μ (returnTimeSlice T S l) := calc
    μ R ≤ ∑' l : ℕ, ∑' r : Fin (l % N), μ (cell l ((l / N) * N + r.val)) :=
      (measure_iUnion_le _).trans (tsum_le_tsum fun _ ↦ measure_iUnion_le _)
    _ = ∑' l : ℕ, ((l % N : ℕ) : ℝ≥0∞) * μ (returnTimeSlice T S l) := tsum_congr fun l ↦ by
      have hstep : ∀ r : Fin (l % N),
          μ (cell l ((l / N) * N + r.val)) = μ (returnTimeSlice T S l) := fun _ ↦
        measurePreserving_image_iterate hT (measurableSet_returnTimeSlice T.measurable hS_exh.1 l) _
      simp [hstep, tsum_fintype]
    _ ≤ ∑' l : ℕ, (N : ℝ≥0∞) * μ (returnTimeSlice T S l) := tsum_le_tsum fun l ↦
      mul_le_mul_left (Nat.cast_le.mpr (Nat.mod_lt l (Nat.pos_of_ne_zero (by omega))).le) _
    _ = (N : ℝ≥0∞) * ∑' l : ℕ, μ (returnTimeSlice T S l) := ENNReal.tsum_mul_left
  have hKsum_le : (K : ℝ≥0∞) * ∑' l : ℕ, μ (returnTimeSlice T S l) ≤ 1 := by
    have hKterm : ∀ l : ℕ, (K : ℝ≥0∞) * μ (returnTimeSlice T S l) ≤
        (l : ℝ≥0∞) * μ (returnTimeSlice T S l) := fun l ↦ by
      by_cases hKl : K ≤ l
      · exact mul_le_mul_left (Nat.cast_le.mpr hKl) _
      · have hempty : returnTimeSlice T S l = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hret⟩ ↦
            hKl (Nat.cast_le.mp (hret ▸ hS_ret x hxS))
        rw [hempty]; simp
    calc
      (K : ℝ≥0∞) * ∑' l : ℕ, μ (returnTimeSlice T S l)
        = ∑' l : ℕ, (K : ℝ≥0∞) * μ (returnTimeSlice T S l) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' l : ℕ, (l : ℝ≥0∞) * μ (returnTimeSlice T S l) := tsum_le_tsum hKterm
      _ = μ (⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) :=
        (measure_iUnion_kakutaniTower_eq_tsum hT hS_exh.1).symm
      _ ≤ μ Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hμR_lt : μ R < ε := by
    have hmul : (K : ℝ≥0∞) * μ R < (K : ℝ≥0∞) * ε := calc
      (K : ℝ≥0∞) * μ R ≤ (K : ℝ≥0∞) * ((N : ℝ≥0∞) * ∑' l : ℕ, μ (returnTimeSlice T S l)) :=
        mul_le_mul_right hμR_le _
      _ = (N : ℝ≥0∞) * ((K : ℝ≥0∞) * ∑' l : ℕ, μ (returnTimeSlice T S l)) := by ring
      _ ≤ (N : ℝ≥0∞) * 1 := mul_le_mul_right hKsum_le _
      _ = (N : ℝ≥0∞) := mul_one _
      _ < (K : ℝ≥0∞) * ε := hNKε
    exact lt_of_not_ge fun hge ↦ hmul.not_ge (mul_le_mul_right hge _)
  have hcompl_sub : Set.univ \ (⋃ j : Fin N, (T : X → X)^[j.val] '' B) ⊆
      (Set.univ \ ⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) ∪ R :=
    fun x hx ↦ by_cases
      (fun hT_mem : x ∈ ⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1 ↦
        Or.inr ((hcov_sub hT_mem).resolve_left hx.2))
      (fun hT_mem ↦ Or.inl ⟨trivial, hT_mem⟩)
  refine ⟨B, hBm, hdisj_B, ?_⟩
  calc
    μ (Set.univ \ ⋃ j : Fin N, (T : X → X)^[j.val] '' B)
      ≤ μ (Set.univ \ ⋃ p : Σ l : ℕ, Fin l, (T : X → X)^[p.2.val] '' returnTimeSlice T S p.1) +
          μ R := (measure_mono hcompl_sub).trans (measure_union_le _ _)
    _ = μ R := by rw [hT.measure_compl_iUnion_kakutaniTower_eq_zero hS_exh, zero_add]
    _ < ε := hμR_lt

end OrbitSaturationAndKakutani

/-! ### 5. Alpern Multitowers, Boundary Behavior, and Nontrivial Witnesses -/

section AlpernMultitower

variable {X : Type*}

/-- The `2N + 1` levels of an Alpern `(N, N + 1)` multitower: `Sum.inl j ↦ T^[j] '' B_N` and
`Sum.inr j ↦ T^[j] '' B_succ`. -/
def alpernTowerPiece (T : X → X) (N : ℕ) (B_N B_succ : Set X) : Fin N ⊕ Fin (N + 1) → Set X :=
  Sum.elim (fun j : Fin N ↦ T^[j.val] '' B_N) (fun j : Fin (N + 1) ↦ T^[j.val] '' B_succ)

lemma alpernTowerPiece_def (T : X → X) (N : ℕ) (B_N B_succ : Set X) :
    alpernTowerPiece T N B_N B_succ =
      Sum.elim (fun j : Fin N ↦ T^[j.val] '' B_N) (fun j : Fin (N + 1) ↦ T^[j.val] '' B_succ) := rfl

@[simp, grind =] lemma alpernTowerPiece_inl (T : X → X) (N : ℕ) (B_N B_succ : Set X) (j : Fin N) :
    alpernTowerPiece T N B_N B_succ (Sum.inl j) = T^[j.val] '' B_N := rfl

@[simp, grind =]
lemma alpernTowerPiece_inr (T : X → X) (N : ℕ) (B_N B_succ : Set X) (j : Fin (N + 1)) :
    alpernTowerPiece T N B_N B_succ (Sum.inr j) = T^[j.val] '' B_succ := rfl

variable [MeasurableSpace X]

/-- Two measurable sets `B_N, B_succ ⊆ X` form an Alpern `(N, N + 1)` multitower for `(T, μ)` if
`alpernTowerPiece T N B_N B_succ` is a measurable mod-`0` partition of `(X, μ)`. -/
def IsAlpernMultitower (T : X → X) (μ : Measure X) (N : ℕ) (B_N B_succ : Set X) : Prop :=
  MeasurableSet B_N ∧ MeasurableSet B_succ ∧
    IsMeasurableModZeroPartition μ (alpernTowerPiece T N B_N B_succ)

lemma isAlpernMultitower_def (T : X → X) (μ : Measure X) (N : ℕ) (B_N B_succ : Set X) :
    IsAlpernMultitower T μ N B_N B_succ ↔
      MeasurableSet B_N ∧ MeasurableSet B_succ ∧
        IsMeasurableModZeroPartition μ (alpernTowerPiece T N B_N B_succ) := Iff.rfl

@[simp, grind =] lemma isAlpernMultitower_iff {T : X → X} {μ : Measure X} {N : ℕ}
    {B_N B_succ : Set X} : IsAlpernMultitower T μ N B_N B_succ ↔
      MeasurableSet B_N ∧ MeasurableSet B_succ ∧
        IsMeasurableModZeroPartition μ (alpernTowerPiece T N B_N B_succ) := Iff.rfl

/-- An Alpern multitower for `μ` remains an Alpern multitower for any `ν ≪ μ`. -/
theorem IsAlpernMultitower.of_absolutelyContinuous {T : X → X} {μ ν : Measure X} {N : ℕ}
    {B_N B_succ : Set X} (h : IsAlpernMultitower T μ N B_N B_succ) (hνμ : ν ≪ μ) :
    IsAlpernMultitower T ν N B_N B_succ :=
  ⟨h.1, h.2.1, h.2.2.of_absolutelyContinuous hνμ⟩

/-- The `N`-tower union of an Alpern multitower has measure `N * μ B_N`. -/
theorem IsAlpernMultitower.measure_iUnion_left {T : X ≃ᵐ X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {N : ℕ} {B_N B_succ : Set X}
    (h : IsAlpernMultitower T μ N B_N B_succ) :
    μ (⋃ j : Fin N, (T : X → X)^[j.val] '' B_N) = (N : ℝ≥0∞) * μ B_N := by
  have hd : Pairwise (AEDisjoint μ on fun j : Fin N ↦ (T : X → X)^[j.val] '' B_N) :=
    fun i j hij ↦ h.2.2.2.1 (i := Sum.inl i) (j := Sum.inl j) (Sum.inl_injective.ne hij)
  have hm : ∀ j : Fin N, NullMeasurableSet ((T : X → X)^[j.val] '' B_N) μ :=
    fun j ↦ (h.2.2.1 (Sum.inl j)).nullMeasurableSet
  rw [measure_iUnion₀ hd hm, tsum_fintype]
  simp [measurePreserving_image_iterate hT h.1]

/-- The `(N + 1)`-tower union of an Alpern multitower has measure `(N + 1) * μ B_succ`. -/
theorem IsAlpernMultitower.measure_iUnion_right {T : X ≃ᵐ X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {N : ℕ} {B_N B_succ : Set X}
    (h : IsAlpernMultitower T μ N B_N B_succ) :
    μ (⋃ j : Fin (N + 1), (T : X → X)^[j.val] '' B_succ) = ((N + 1 : ℕ) : ℝ≥0∞) * μ B_succ := by
  have hd : Pairwise (AEDisjoint μ on fun j : Fin (N + 1) ↦ (T : X → X)^[j.val] '' B_succ) :=
    fun i j hij ↦ h.2.2.2.1 (i := Sum.inr i) (j := Sum.inr j) (Sum.inr_injective.ne hij)
  have hm : ∀ j : Fin (N + 1), NullMeasurableSet ((T : X → X)^[j.val] '' B_succ) μ :=
    fun j ↦ (h.2.2.1 (Sum.inr j)).nullMeasurableSet
  rw [measure_iUnion₀ hd hm, tsum_fintype]
  simp [measurePreserving_image_iterate hT h.2.1]

/-- **Alpern Multitower Measure Identity**: `N * μ B_N + (N + 1) * μ B_succ = μ Set.univ`. -/
theorem IsAlpernMultitower.measure_eq {T : X ≃ᵐ X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {N : ℕ} {B_N B_succ : Set X}
    (h : IsAlpernMultitower T μ N B_N B_succ) :
    (N : ℝ≥0∞) * μ B_N + ((N + 1 : ℕ) : ℝ≥0∞) * μ B_succ = μ Set.univ := by
  have hsum := h.2.2.sum_measure_eq_univ; rw [Fintype.sum_sum_type] at hsum
  simpa only [alpernTowerPiece_inl, alpernTowerPiece_inr,
    measurePreserving_image_iterate hT h.1, measurePreserving_image_iterate hT h.2.1,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

/-- Degenerate `N = 0` boundary case: `(∅, Set.univ)` is an Alpern `(0, 1)` multitower. -/
theorem isAlpernMultitower_zero_empty_univ (T : X → X) (μ : Measure X) :
    IsAlpernMultitower T μ 0 ∅ Set.univ := by
  refine ⟨MeasurableSet.empty, MeasurableSet.univ, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rcases i with j | j; exacts [j.elim0, by fin_cases j; simp]
  · rcases i with i | i <;> rcases j with j | j
    exacts [i.elim0, i.elim0, j.elim0, by fin_cases i; fin_cases j; exact (hij rfl).elim]
  · have huniv : (⋃ i : Fin 0 ⊕ Fin 1, alpernTowerPiece T 0 ∅ Set.univ i) = Set.univ :=
      eq_univ_of_forall fun _ ↦ mem_iUnion.mpr ⟨Sum.inr 0, by simp⟩
    rw [huniv, Set.sdiff_self, measure_empty]

/-- If the `N`-tower union `⋃ j : Fin N, T^[j] '' B_N` has positive measure, then `1 ≤ N`. -/
theorem one_le_of_measure_left_pos {T : X → X} {μ : Measure X} {N : ℕ} {B_N : Set X}
    (hpos : 0 < μ (⋃ j : Fin N, T^[j.val] '' B_N)) : 1 ≤ N := by
  cases N with
  | zero => simp at hpos
  | succ k => exact Nat.succ_pos k

/-- At `N = 0`, the `N`-tower union is empty and never has measure `1 / 2`. -/
theorem not_measure_iUnion_left_eq_half_zero (T : X → X) (μ : Measure X) (B_0 : Set X) :
    μ (⋃ j : Fin 0, T^[j.val] '' B_0) ≠ (2 : ℝ≥0∞)⁻¹ := by
  rw [iUnion_of_empty, measure_empty]
  exact (ENNReal.inv_ne_zero.mpr (by simp : (2 : ℝ≥0∞) ≠ ∞)).symm

end AlpernMultitower

/-! ### 6. Domain-Authentic Nontrivial Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsAperiodic`: `x ↦ x + 1` on `(ℝ, volume)`. -/
theorem isAperiodic_add_one_volume_real :
    IsAperiodic (fun x : ℝ ↦ x + 1) (volume : Measure ℝ) :=
  IsAperiodic.of_periodicPts_eq_empty periodicPts_add_one_real

/-- Negative `[Nontrivial]` witness for `IsAperiodic`: `id` on `(Bool, Measure.count)`. -/
theorem not_isAperiodic_id_count_bool :
    ¬ IsAperiodic (id : Bool → Bool) (Measure.count : Measure Bool) := by
  rw [isAperiodic_iff_measure_periodicPts_eq_zero,
    show Function.periodicPts (id : Bool → Bool) = Set.univ from
      eq_univ_of_forall fun _ ↦ ⟨1, Nat.one_pos, rfl⟩]
  exact ne_of_gt (lt_of_lt_of_le (by simp) (measure_mono (subset_univ ({true} : Set Bool))))

/-- Positive `[Nontrivial]` witness for `IsMeasurableModZeroPartition`: singletons on `Bool`. -/
theorem isMeasurableModZeroPartition_bool_count :
    IsMeasurableModZeroPartition (Measure.count : Measure Bool) (fun b : Bool ↦ ({b} : Set Bool)) :=
  ⟨fun _ ↦ measurableSet_singleton _, fun _ _ hne ↦ (Set.disjoint_singleton.mpr hne).aedisjoint, by
    have huniv : (⋃ b : Bool, ({b} : Set Bool)) = Set.univ :=
      eq_univ_of_forall fun b ↦ mem_iUnion.mpr ⟨b, rfl⟩
    rw [huniv, Set.sdiff_self, measure_empty]⟩

/-- Negative `[Nontrivial]` witness for `IsMeasurableModZeroPartition`: constant `{true}` on `Bool`.
-/
theorem not_isMeasurableModZeroPartition_const_bool_count :
    ¬ IsMeasurableModZeroPartition (Measure.count : Measure Bool)
      (fun _ : Bool ↦ ({true} : Set Bool)) := by
  rintro ⟨_, hdisj, _⟩; have h0 := (hdisj (show true ≠ false by decide)).eq; simp at h0

private lemma count_pair_bool_prod {p q : Bool × Bool} (hpq : p ≠ q) :
    (Measure.count : Measure (Bool × Bool)) {p, q} = 2 := by
  rw [← Set.union_singleton, measure_union (by simp [hpq.symm]) (measurableSet_singleton _)]
  simp; norm_num

private lemma quarter_mul_two_eq_half : (4 : ℝ≥0∞)⁻¹ * 2 = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- Positive `[Nontrivial]` witness for `IsIndepOfPartition` on `Bool × Bool`. -/
theorem isIndepOfPartition_fst_snd_bool_prod :
    IsIndepOfPartition ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool)))
      {p : Bool × Bool | p.1 = true} (fun b : Bool ↦ {p : Bool × Bool | p.2 = b}) := fun b ↦ by
  change ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool)))
      ({p : Bool × Bool | p.1 = true} ∩ {p : Bool × Bool | p.2 = b}) =
    ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool))) {p : Bool × Bool | p.1 = true} *
      ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool))) {p : Bool × Bool | p.2 = b}
  rw [show ({p : Bool × Bool | p.1 = true} ∩ {p : Bool × Bool | p.2 = b}) = {(true, b)} by
      ext ⟨x, y⟩; simp,
    show ({p : Bool × Bool | p.1 = true} : Set (Bool × Bool)) = {(true, true), (true, false)} by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp,
    show ({p : Bool × Bool | p.2 = b} : Set (Bool × Bool)) = {(true, b), (false, b)} by
      ext ⟨x, y⟩; cases x <;> simp]
  simp only [smul_apply, smul_eq_mul, Measure.count_singleton]
  rw [count_pair_bool_prod (by decide),
    count_pair_bool_prod (fun h ↦ Bool.noConfusion (Prod.mk.inj h).1), mul_one,
    quarter_mul_two_eq_half, ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-- Negative `[Nontrivial]` witness for `IsIndepOfPartition` on `Bool × Bool`. -/
theorem not_isIndepOfPartition_snd_snd_bool_prod :
    ¬ IsIndepOfPartition ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool)))
      {p : Bool × Bool | p.2 = true} (fun b : Bool ↦ {p : Bool × Bool | p.2 = b}) := fun h ↦ by
  have htrue : ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool)))
      ({p : Bool × Bool | p.2 = true} ∩ {p : Bool × Bool | p.2 = true}) =
    ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool))) {p : Bool × Bool | p.2 = true} *
      ((4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool))) {p : Bool × Bool | p.2 = true} :=
    h true
  rw [inter_self, show ({p : Bool × Bool | p.2 = true} : Set (Bool × Bool)) =
      {(true, true), (false, true)} by ext ⟨x, y⟩; cases x <;> cases y <;> simp] at htrue
  simp only [smul_apply, smul_eq_mul] at htrue
  rw [count_pair_bool_prod (by decide), quarter_mul_two_eq_half,
    ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at htrue
  have hmul4 : (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞) * (2 * 2)⁻¹ :=
    congrArg ((4 : ℝ≥0∞) * ·) htrue
  rw [show (2 * 2 : ℝ≥0∞) = 4 by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one] at hmul4
  exact (by norm_num : (2 : ℝ≥0∞) ≠ 1) hmul4

/-- Positive `[Nontrivial]` witness for `IsExhaustiveSet`: `{0}` under `+ 1` on `Fin 5`. -/
theorem isExhaustiveSet_add_one_fin5_zero :
    IsExhaustiveSet (fun x : Fin 5 ↦ x + 1)
      ((5 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 5))) ({(0 : Fin 5)} : Set (Fin 5)) := by
  refine ⟨measurableSet_singleton 0, ?_⟩
  have huniv : (⋃ n : ℕ, (fun x : Fin 5 ↦ x + 1)^[n + 1] ⁻¹' {(0 : Fin 5)}) = Set.univ :=
    eq_univ_of_forall fun x ↦ by
      fin_cases x; exacts [mem_iUnion.mpr ⟨4, rfl⟩, mem_iUnion.mpr ⟨3, rfl⟩,
        mem_iUnion.mpr ⟨2, rfl⟩, mem_iUnion.mpr ⟨1, rfl⟩, mem_iUnion.mpr ⟨0, rfl⟩]
  rw [huniv, Set.sdiff_self, measure_empty]

/-- Negative `[Nontrivial]` witness for `IsExhaustiveSet`: `{true}` under `id` on `Bool`. -/
theorem not_isExhaustiveSet_id_bool_true :
    ¬ IsExhaustiveSet (id : Bool → Bool) (Measure.count : Measure Bool) ({true} : Set Bool) := by
  rintro ⟨_, h0⟩
  have hm : false ∈ Set.univ \ ⋃ n : ℕ, (id : Bool → Bool)^[n + 1] ⁻¹' ({true} : Set Bool) := by
    simp
  exact (lt_of_lt_of_le (by simp) (measure_mono (singleton_subset_iff.mpr hm))).ne' h0

/-- Positive `[Nontrivial]` witness for `IsAlpernMultitower`: `+ 1` on `Fin 5` with `(2, 3)`. -/
theorem isAlpernMultitower_add_one_fin5 :
    IsAlpernMultitower (fun x : Fin 5 ↦ x + 1)
      ((5 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 5))) 2 {(0 : Fin 5)} {(2 : Fin 5)} := by
  let pt : Fin 2 ⊕ Fin 3 → Fin 5 :=
    Sum.elim (fun j : Fin 2 ↦ ⟨j.val, by omega⟩) (fun j : Fin 3 ↦ ⟨j.val + 2, by omega⟩)
  have heval : ∀ i : Fin 2 ⊕ Fin 3,
      alpernTowerPiece (fun x : Fin 5 ↦ x + 1) 2 {(0 : Fin 5)} {(2 : Fin 5)} i = {pt i} := by
    rintro (j | j) <;> fin_cases j <;>
      · ext x; fin_cases x <;> simp [pt, alpernTowerPiece_inl, alpernTowerPiece_inr]
  refine ⟨measurableSet_singleton 0, measurableSet_singleton 2,
    fun i ↦ by rw [heval i]; exact measurableSet_singleton _, fun i j hij ↦ ?_, ?_⟩
  · change AEDisjoint _ (alpernTowerPiece _ 2 _ _ i) (alpernTowerPiece _ 2 _ _ j)
    rw [heval i, heval j]
    refine (Set.disjoint_singleton.mpr fun hpt ↦ hij ?_).aedisjoint
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp_all [pt]
  · have huniv : (⋃ i : Fin 2 ⊕ Fin 3,
        alpernTowerPiece (fun x : Fin 5 ↦ x + 1) 2 {(0 : Fin 5)} {(2 : Fin 5)} i) = Set.univ :=
      eq_univ_of_forall fun x ↦ by
        fin_cases x; exacts [mem_iUnion.mpr ⟨Sum.inl 0, by rw [heval]; rfl⟩,
          mem_iUnion.mpr ⟨Sum.inl 1, by rw [heval]; rfl⟩,
          mem_iUnion.mpr ⟨Sum.inr 0, by rw [heval]; rfl⟩,
          mem_iUnion.mpr ⟨Sum.inr 1, by rw [heval]; rfl⟩,
          mem_iUnion.mpr ⟨Sum.inr 2, by rw [heval]; rfl⟩]
    rw [huniv, Set.sdiff_self, measure_empty]

/-- Negative `[Nontrivial]` witness for `IsAlpernMultitower`: `id` on `Bool` has no `(2, 3)` tower.
-/
theorem not_isAlpernMultitower_id_bool :
    ∀ B₂ B₃ : Set Bool,
      ¬ IsAlpernMultitower (id : Bool → Bool)
        ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) 2 B₂ B₃ := by
  intro B₂ B₃ h; let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have h01 : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1 := by decide
  have h12 : (Sum.inr (0 : Fin 3) : Fin 2 ⊕ Fin 3) ≠ Sum.inr 1 := by decide
  have hB₂ : μ B₂ = 0 := by simpa [μ] using (h.2.2.2.1 h01).eq
  have hB₃ : μ B₃ = 0 := by simpa [μ] using (h.2.2.2.1 h12).eq
  have hsum := h.measure_eq (T := MeasurableEquiv.refl Bool) (MeasurePreserving.id μ)
  rw [hB₂, hB₃] at hsum
  simp only [mul_zero, add_zero, μ, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat] at hsum
  rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hsum
  exact zero_ne_one hsum

end Witnesses

end MeasureTheory
