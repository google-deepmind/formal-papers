module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Hopf's Conservative–Dissipative Decomposition and Wandering Sets

This module develops wandering sets, dissipative non-singular systems, Hopf's
conservative–dissipative decomposition on $\sigma$-finite measure spaces, the measure-preserving
ergodic dichotomy between conservativity and dissipativity, and separation witnesses on
$(\mathbb{Z}, \mu_{\mathrm{cnt}})$ and `(Bool, uniformBoolMeasure)`.

## Main declarations

- `MeasureTheory.IsWanderingSet`, `MeasureTheory.IsExhaustedByWanderingSets`,
  `MeasureTheory.IsDissipative`: wandering sets, countable wandering exhaustions, and dissipative
  non-singular transformations.
- `MeasureTheory.isWanderingSet_iff_disjoint_preimage_iterate`,
  `MeasureTheory.MeasurePreserving.measure_eq_zero_of_isWanderingSet`,
  `MeasureTheory.QuasiMeasurePreserving.conservative_iff_forall_isWanderingSet_null`,
  `MeasureTheory.isDissipative_iff_of_null_iff`,
  `MeasureTheory.Conservative.eq_zero_of_isDissipative`: structural properties of wandering sets,
  conservativity, and dissipativity.
- `MeasureTheory.hopfDissipativePart`, `MeasureTheory.hopfConservativePart`,
  `MeasureTheory.QuasiMeasurePreserving.exists_hopf_decomposition`,
  `MeasureTheory.QuasiMeasurePreserving.hopf_decomposition_unique`: Hopf's conservative–dissipative
  decomposition and its uniqueness up to measure zero.
- `MeasureTheory.MeasurePreserving.measure_symmDiff_preimage_hopfConservativePart`,
  `MeasureTheory.MeasurePreserving.restrict_hopfConservativePart`,
  `MeasureTheory.MeasurePreserving.restrict_hopfDissipativePart`,
  `Ergodic.conservative_or_isDissipative`, `Ergodic.conservative_xor_isDissipative`:
  almost-everywhere invariance of Hopf parts and ergodic dichotomy.
- `MeasureTheory.isDissipative_add_one_count`, `MeasureTheory.not_conservative_add_one_count`,
  `MeasureTheory.conservative_not_uniformBoolMeasure`,
  `MeasureTheory.not_isDissipative_not_uniformBoolMeasure`: translation on $\mathbb{Z}$ versus
  finite-measure flip on `Bool`.

## References

* Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero
  integrals*, arXiv:2411.13486 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

section WanderingSets

variable {X : Type*}

/-- A subset `W` of `X` is a *wandering set* for a self-map `T : X → X` if its preimages
`{T^[n] ⁻¹' W}_{n ∈ ℕ}` are pairwise disjoint. -/
@[expose]
def IsWanderingSet (T : X → X) (W : Set X) : Prop :=
  PairwiseDisjoint univ (fun n : ℕ ↦ T^[n] ⁻¹' W)

/-- Definitional equality unfolding `MeasureTheory.IsWanderingSet`. -/
lemma isWanderingSet_def (T : X → X) (W : Set X) :
    IsWanderingSet T W = PairwiseDisjoint univ (fun n : ℕ ↦ T^[n] ⁻¹' W) := rfl

/-- Logical characterization of `MeasureTheory.IsWanderingSet`. -/
@[simp, grind =]
lemma isWanderingSet_iff {T : X → X} {W : Set X} :
    IsWanderingSet T W ↔ PairwiseDisjoint univ (fun n : ℕ ↦ T^[n] ⁻¹' W) := Iff.rfl

/-- A subset `W` is wandering for `T` if and only if `W` is disjoint from `T^[n] ⁻¹' W` for all
`n ≥ 1`. -/
theorem isWanderingSet_iff_disjoint_preimage_iterate {T : X → X} {W : Set X} :
    IsWanderingSet T W ↔ ∀ n : ℕ, 1 ≤ n → Disjoint W (T^[n] ⁻¹' W) := by
  rw [isWanderingSet_iff, PairwiseDisjoint, pairwise_univ]
  constructor
  · intro h n hn
    simpa [Function.onFun] using h (by omega : (0 : ℕ) ≠ n)
  · intro h i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
    refine disjoint_left.mpr fun x hxi hxj ↦ disjoint_left.mp (h (j - i) (by omega)) hxi ?_
    change T^[j - i] (T^[i] x) ∈ W
    rwa [← iterate_add_apply, Nat.sub_add_cancel hlt.le]

/-- A subset `W` is wandering for `T` if and only if no point of `W` returns to `W` under any
positive iterate `T^[n]` (`n ≥ 1`). -/
theorem isWanderingSet_iff_forall_iterate_notMem {T : X → X} {W : Set X} :
    IsWanderingSet T W ↔ ∀ x ∈ W, ∀ n : ℕ, 1 ≤ n → T^[n] x ∉ W := by
  rw [isWanderingSet_iff_disjoint_preimage_iterate]
  exact ⟨fun h x hx n hn hmem ↦ disjoint_left.mp (h n hn) hx hmem,
    fun h n hn ↦ disjoint_left.mpr fun x hx hmem ↦ h x hx n hn hmem⟩

/-- Every subset of a wandering set is a wandering set. -/
theorem IsWanderingSet.mono {T : X → X} {V W : Set X} (hW : IsWanderingSet T W) (hVW : V ⊆ W) :
    IsWanderingSet T V :=
  fun _ hi _ hj hij ↦ (hW hi hj hij).mono (preimage_mono hVW) (preimage_mono hVW)

/-- For every `k : ℕ`, the `k`-step preimage `T^[k] ⁻¹' W` of a wandering set `W` is again a
wandering set. -/
theorem IsWanderingSet.preimage_iterate {T : X → X} {W : Set X} (hW : IsWanderingSet T W)
    (k : ℕ) : IsWanderingSet T (T^[k] ⁻¹' W) := fun i _ j _ hij ↦ by
  have hd : Disjoint (T^[k + i] ⁻¹' W) (T^[k + j] ⁻¹' W) :=
    hW (mem_univ (k + i)) (mem_univ (k + j)) (by omega)
  simpa only [Function.onFun, ← preimage_comp, ← iterate_add] using hd

/-- The empty set is a wandering set for every self-map `T`. -/
theorem isWanderingSet_empty (T : X → X) : IsWanderingSet T (∅ : Set X) :=
  isWanderingSet_iff_forall_iterate_notMem.mpr (by simp)

end WanderingSets

section DissipativeAndBasic

variable {X : Type*} [MeasurableSpace X]

/-- A subset `E` of a measurable space `X` is *exhausted by measurable wandering sets* for
`T : X → X` if `E` is the union of a countable family `{W_k}_{k ∈ ℕ}` of measurable wandering sets
for `T`. -/
@[expose]
def IsExhaustedByWanderingSets (T : X → X) (E : Set X) : Prop :=
  ∃ W : ℕ → Set X, (∀ k, MeasurableSet (W k)) ∧ (∀ k, IsWanderingSet T (W k)) ∧ E = ⋃ k, W k

/-- Definitional equality unfolding `MeasureTheory.IsExhaustedByWanderingSets`. -/
lemma isExhaustedByWanderingSets_def (T : X → X) (E : Set X) :
    IsExhaustedByWanderingSets T E =
      (∃ W : ℕ → Set X, (∀ k, MeasurableSet (W k)) ∧ (∀ k, IsWanderingSet T (W k)) ∧
        E = ⋃ k, W k) := rfl

/-- Logical characterization of `MeasureTheory.IsExhaustedByWanderingSets`. -/
@[simp, grind =]
lemma isExhaustedByWanderingSets_iff {T : X → X} {E : Set X} :
    IsExhaustedByWanderingSets T E ↔
      ∃ W : ℕ → Set X, (∀ k, MeasurableSet (W k)) ∧ (∀ k, IsWanderingSet T (W k)) ∧
        E = ⋃ k, W k := Iff.rfl

/-- Every set exhausted by measurable wandering sets is measurable. -/
theorem IsExhaustedByWanderingSets.measurableSet {T : X → X} {E : Set X}
    (hE : IsExhaustedByWanderingSets T E) : MeasurableSet E := by
  rcases hE with ⟨W, hWm, _, rfl⟩
  exact MeasurableSet.iUnion hWm

/-- The empty set is exhausted by measurable wandering sets for every self-map `T`. -/
theorem isExhaustedByWanderingSets_empty (T : X → X) :
    IsExhaustedByWanderingSets T (∅ : Set X) :=
  ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ ↦ isWanderingSet_empty T, by simp⟩

/-- Any single measurable wandering set is exhausted by measurable wandering sets. -/
theorem IsWanderingSet.isExhaustedByWanderingSets {T : X → X} {W : Set X}
    (hWm : MeasurableSet W) (hW : IsWanderingSet T W) :
    IsExhaustedByWanderingSets T W :=
  ⟨fun _ ↦ W, fun _ ↦ hWm, fun _ ↦ hW, (iUnion_const W).symm⟩

/-- Countable unions of sets exhausted by measurable wandering sets remain exhausted by measurable
wandering sets. -/
theorem IsExhaustedByWanderingSets.iUnion {ι : Type*} [Countable ι] {T : X → X} {E : ι → Set X}
    (hE : ∀ i, IsExhaustedByWanderingSets T (E i)) :
    IsExhaustedByWanderingSets T (⋃ i, E i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact iUnion_of_empty E ▸ isExhaustedByWanderingSets_empty T
  · choose W hWm hWw hEW using hE
    obtain ⟨f, hf⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun n ↦ W (f n).1 (f n).2, fun n ↦ hWm _ _, fun n ↦ hWw _ _, Set.ext fun x ↦ ?_⟩
    simp only [mem_iUnion]
    refine ⟨fun ⟨i, hx⟩ ↦ ?_,
      fun ⟨n, hxn⟩ ↦ ⟨(f n).1, (hEW (f n).1).symm ▸ mem_iUnion.mpr ⟨_, hxn⟩⟩⟩
    rcases mem_iUnion.mp (hEW i ▸ hx) with ⟨k, hxk⟩
    obtain ⟨n, hn⟩ := hf (i, k)
    exact ⟨n, hn ▸ hxk⟩

/-- The union of two sets exhausted by measurable wandering sets is exhausted by measurable
wandering sets. -/
theorem IsExhaustedByWanderingSets.union {T : X → X} {E₁ E₂ : Set X}
    (h₁ : IsExhaustedByWanderingSets T E₁) (h₂ : IsExhaustedByWanderingSets T E₂) :
    IsExhaustedByWanderingSets T (E₁ ∪ E₂) := by
  rw [union_eq_iUnion]
  exact .iUnion fun b ↦ by cases b <;> assumption

/-- For a measurable self-map `T`, the `n`-step preimage of a set exhausted by measurable wandering
sets is again exhausted by measurable wandering sets. -/
theorem IsExhaustedByWanderingSets.preimage_iterate {T : X → X} (hTm : Measurable T) {E : Set X}
    (hE : IsExhaustedByWanderingSets T E) (n : ℕ) :
    IsExhaustedByWanderingSets T (T^[n] ⁻¹' E) := by
  rcases hE with ⟨W, hWm, hWw, rfl⟩
  exact ⟨fun k ↦ T^[n] ⁻¹' W k, fun k ↦ hTm.iterate n (hWm k),
    fun k ↦ (hWw k).preimage_iterate n, preimage_iUnion⟩

/-- A non-singular self-map `T : X → X` is *dissipative* with respect to `μ` if `X` is covered up
to a `μ`-null set by a countable union of measurable wandering sets for `T`. -/
@[expose]
def IsDissipative (T : X → X) (μ : Measure X := by volume_tac) : Prop :=
  QuasiMeasurePreserving T μ μ ∧
    ∃ W : ℕ → Set X, (∀ k, MeasurableSet (W k)) ∧ (∀ k, IsWanderingSet T (W k)) ∧
      μ (univ \ ⋃ k, W k) = 0

/-- Definitional equality unfolding `MeasureTheory.IsDissipative`. -/
lemma isDissipative_def (T : X → X) (μ : Measure X) :
    IsDissipative T μ =
      (QuasiMeasurePreserving T μ μ ∧
        ∃ W : ℕ → Set X, (∀ k, MeasurableSet (W k)) ∧ (∀ k, IsWanderingSet T (W k)) ∧
          μ (univ \ ⋃ k, W k) = 0) := rfl

/-- Logical characterization of `MeasureTheory.IsDissipative`. -/
@[simp, grind =]
lemma isDissipative_iff {T : X → X} {μ : Measure X} :
    IsDissipative T μ ↔
      QuasiMeasurePreserving T μ μ ∧
        ∃ W : ℕ → Set X, (∀ k, MeasurableSet (W k)) ∧ (∀ k, IsWanderingSet T (W k)) ∧
          μ (univ \ ⋃ k, W k) = 0 := Iff.rfl

/-- A dissipative map is quasi-measure-preserving (non-singular). -/
theorem IsDissipative.quasiMeasurePreserving {T : X → X} {μ : Measure X}
    (h : IsDissipative T μ) : QuasiMeasurePreserving T μ μ := h.1

/-- Extraction of the countable measurable wandering cover from `IsDissipative`. -/
theorem IsDissipative.exists_wandering_cover {T : X → X} {μ : Measure X} (h : IsDissipative T μ) :
    ∃ W : ℕ → Set X, (∀ k, MeasurableSet (W k)) ∧ (∀ k, IsWanderingSet T (W k)) ∧
      μ (univ \ ⋃ k, W k) = 0 := h.2

/-- If `T` preserves `μ` and `W` is a measurable wandering set of positive measure, then the union
of its backward iterates `⋃ n : ℕ, T^[n] ⁻¹' W` has infinite measure. -/
theorem MeasurePreserving.measure_iUnion_preimage_iterate_of_isWanderingSet {T : X → X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) {W : Set X} (hWm : MeasurableSet W)
    (hW : IsWanderingSet T W) (hμW : μ W ≠ 0) :
    μ (⋃ n : ℕ, T^[n] ⁻¹' W) = ⊤ := by
  rw [measure_iUnion (pairwise_univ.mp hW) (fun n ↦ hT.measurable.iterate n hWm)]
  have hconst : (fun n : ℕ ↦ μ (T^[n] ⁻¹' W)) = fun _ : ℕ ↦ μ W :=
    funext fun n ↦ (hT.iterate n).measure_preimage hWm.nullMeasurableSet
  rw [hconst, ENNReal.tsum_const_eq_top_of_ne_zero hμW]

/-- On a finite measure space, every measurable wandering set for a measure-preserving map has
measure zero. -/
theorem MeasurePreserving.measure_eq_zero_of_isWanderingSet {T : X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) {W : Set X} (hWm : MeasurableSet W)
    (hW : IsWanderingSet T W) : μ W = 0 := by
  by_contra hμW
  exact (measure_lt_top μ _).ne (hT.measure_iUnion_preimage_iterate_of_isWanderingSet hWm hW hμW)

/-- Every measurable wandering set of a conservative system has measure zero. -/
theorem Conservative.measure_eq_zero_of_isWanderingSet {T : X → X} {μ : Measure X}
    (hT : Conservative T μ) {W : Set X} (hWm : MeasurableSet W) (hW : IsWanderingSet T W) :
    μ W = 0 := by
  by_contra hμW
  obtain ⟨x, hxW, m, hm0, hTmW⟩ := hT.exists_mem_iterate_mem hWm.nullMeasurableSet hμW
  exact (isWanderingSet_iff_forall_iterate_notMem.mp hW) x hxW m (Nat.one_le_iff_ne_zero.mpr hm0)
    hTmW

/-- If `T` is non-singular with respect to `μ` and every measurable wandering set has `μ`-measure
zero, then `T` is conservative with respect to `μ`. -/
theorem QuasiMeasurePreserving.conservative_of_forall_isWanderingSet_null
    {T : X → X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ)
    (hzero : ∀ W : Set X, MeasurableSet W → IsWanderingSet T W → μ W = 0) :
    Conservative T μ := by
  refine ⟨hT, fun A hAm hμA ↦ ?_⟩
  let R : Set X := ⋃ n : ℕ, T^[n + 1] ⁻¹' A
  have hRn : NullMeasurableSet R μ :=
    .iUnion fun n ↦ hAm.nullMeasurableSet.preimage (hT.iterate (n + 1))
  have hWw : IsWanderingSet T (A \ R) :=
    isWanderingSet_iff_forall_iterate_notMem.mpr fun x hx n hn hxmem ↦
      hx.2 (mem_iUnion.mpr ⟨n - 1, by
        simpa only [mem_preimage, Nat.sub_add_cancel hn] using hxmem.1⟩)
  obtain ⟨W, hWsub, hWm, hWae⟩ := (hAm.nullMeasurableSet.diff hRn).exists_measurable_subset_ae_eq
  have hμW : μ (A \ R) = 0 := by
    rw [← measure_congr hWae]
    exact hzero W hWm (hWw.mono hWsub)
  have hμ_inter : μ (A ∩ R) ≠ 0 := fun hinter ↦ hμA <|
    measure_mono_null (fun x hxA ↦ by
      by_cases hxR : x ∈ R
      · exact Or.inr ⟨hxA, hxR⟩
      · exact Or.inl ⟨hxA, hxR⟩) (measure_union_null hμW hinter)
  obtain ⟨x, hxA, hxR⟩ := nonempty_of_measure_ne_zero hμ_inter
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hxR
  exact ⟨x, hxA, n + 1, Nat.succ_ne_zero n, hxn⟩

/-- A non-singular self-map `T` is conservative with respect to `μ` if and only if every measurable
wandering set for `T` has `μ`-measure zero. -/
theorem QuasiMeasurePreserving.conservative_iff_forall_isWanderingSet_null
    {T : X → X} {μ : Measure X} (hT : QuasiMeasurePreserving T μ μ) :
    Conservative T μ ↔ ∀ W : Set X, MeasurableSet W → IsWanderingSet T W → μ W = 0 :=
  ⟨fun hC _ hWm hWw ↦ hC.measure_eq_zero_of_isWanderingSet hWm hWw,
   hT.conservative_of_forall_isWanderingSet_null⟩

/-- Dissipativity depends only on the measurable null sets of the measure: if `μ` and `ν` share the
same measurable null sets, then `T` is dissipative for `μ` if and only if it is dissipative for
`ν`. -/
theorem isDissipative_iff_of_null_iff {T : X → X} {μ ν : Measure X}
    (hnull : ∀ A : Set X, MeasurableSet A → (μ A = 0 ↔ ν A = 0)) :
    IsDissipative T μ ↔ IsDissipative T ν := by
  have hac_μν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun A hAm hνA ↦ (hnull A hAm).mpr hνA
  have hac_νμ : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun A hAm hμA ↦ (hnull A hAm).mp hμA
  have hcov (W : ℕ → Set X) (hWm : ∀ k, MeasurableSet (W k)) :=
    hnull (univ \ ⋃ k, W k) (MeasurableSet.univ.diff (MeasurableSet.iUnion hWm))
  exact ⟨fun ⟨hqmp, W, hWm, hWw, hW0⟩ ↦ ⟨hqmp.mono hac_νμ hac_μν, W, hWm, hWw, (hcov W hWm).mp hW0⟩,
    fun ⟨hqmp, W, hWm, hWw, hW0⟩ ↦ ⟨hqmp.mono hac_μν hac_νμ, W, hWm, hWw, (hcov W hWm).mpr hW0⟩⟩

/-- Dissipativity is invariant under equality of the almost-everywhere filters `ae μ = ae ν`. -/
theorem isDissipative_congr {T : X → X} {μ ν : Measure X} (h : ae μ = ae ν) :
    IsDissipative T μ ↔ IsDissipative T ν :=
  isDissipative_iff_of_null_iff fun A _ ↦ by
    simpa only [← compl_mem_ae_iff] using Filter.ext_iff.mp h Aᶜ

/-- If a map `T` is both conservative and dissipative with respect to `μ`, then `μ = 0`. -/
theorem Conservative.eq_zero_of_isDissipative {T : X → X} {μ : Measure X}
    (hC : Conservative T μ) (hD : IsDissipative T μ) : μ = 0 := by
  obtain ⟨W, hWm, hWw, hcov⟩ := hD.exists_wandering_cover
  have hunion0 : μ (⋃ k, W k) = 0 :=
    measure_iUnion_null fun k ↦ hC.measure_eq_zero_of_isWanderingSet (hWm k) (hWw k)
  refine Measure.measure_univ_eq_zero.mp (measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null hcov hunion0))
  by_cases hmem : x ∈ ⋃ k, W k
  · exact Or.inr hmem
  · exact Or.inl ⟨hx, hmem⟩

end DissipativeAndBasic

section HopfDecomposition

variable {X : Type*} [MeasurableSpace X]

private lemma exists_exhaustedByWanderingSets_measure_ge (T : X → X) (ν : Measure X)
    [IsFiniteMeasure ν] (m : ℕ) :
    ∃ E : Set X, IsExhaustedByWanderingSets T E ∧
      (⨆ (F : Set X) (_ : IsExhaustedByWanderingSets T F), ν F) - 1 / (m : ℝ≥0∞) ≤ ν E := by
  by_cases! hlt : 1 / (m : ℝ≥0∞) < ⨆ (F : Set X) (_ : IsExhaustedByWanderingSets T F), ν F
  · have h_lt_top : (⨆ (F : Set X) (_ : IsExhaustedByWanderingSets T F), ν F) < ∞ :=
      (iSup₂_le fun F _ ↦ measure_mono (subset_univ F)).trans_lt (measure_lt_top ν univ)
    obtain ⟨E, hE⟩ := exists_lt_of_lt_ciSup
      (ENNReal.sub_lt_self h_lt_top.ne hlt.ne_bot (by simp) :
        (⨆ (F : Set X) (_ : IsExhaustedByWanderingSets T F), ν F) - 1 / (m : ℝ≥0∞) <
          ⨆ (F : Set X) (_ : IsExhaustedByWanderingSets T F), ν F)
    have hE_ex : IsExhaustedByWanderingSets T E := by
      by_contra hnot; rw [iSup_neg hnot] at hE; exact not_lt_bot hE
    refine ⟨E, hE_ex, ?_⟩
    rw [iSup_pos hE_ex] at hE
    exact hE.le
  · exact ⟨∅, isExhaustedByWanderingSets_empty T, (tsub_eq_zero_of_le hlt).trans_le zero_le⟩

private lemma exists_hopfDissipativeAux (T : X → X) (μ : Measure X) [SigmaFinite μ] :
    ∃ D : Set X, IsExhaustedByWanderingSets T D ∧
      (∀ W : Set X, MeasurableSet W → IsWanderingSet T W → μ (W ∩ Dᶜ) = 0) ∧
      (Measurable T → T ⁻¹' D ⊆ D) := by
  classical
  obtain ⟨ν, hν_fin, hμν, _⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  let E : ℕ → Set X := fun m ↦ (exists_exhaustedByWanderingSets_measure_ge T ν m).choose
  have hE_ex (m : ℕ) := (exists_exhaustedByWanderingSets_measure_ge T ν m).choose_spec.1
  have hE_ge (m : ℕ) := (exists_exhaustedByWanderingSets_measure_ge T ν m).choose_spec.2
  let D₀ : Set X := ⋃ m : ℕ, E m
  have hD₀_ex : IsExhaustedByWanderingSets T D₀ := .iUnion hE_ex
  let D : Set X := if Measurable T then ⋃ n : ℕ, T^[n] ⁻¹' D₀ else D₀
  have hD₀_sub : D₀ ⊆ D := by
    by_cases hTm : Measurable T
    · simp only [D, ite_eq_left hTm]
      exact fun x hx ↦ mem_iUnion.mpr ⟨0, hx⟩
    · simp [D, hTm]
  have hD_ex : IsExhaustedByWanderingSets T D := by
    by_cases hTm : Measurable T
    · simp only [D, ite_eq_left hTm]
      exact .iUnion fun n ↦ hD₀_ex.preimage_iterate hTm n
    · simpa only [D, ite_eq_right hTm] using hD₀_ex
  have hD_sup : ν D = ⨆ (F : Set X) (_ : IsExhaustedByWanderingSets T F), ν F := by
    set α := ⨆ (F : Set X) (_ : IsExhaustedByWanderingSets T F), ν F
    refine le_antisymm (le_iSup₂_of_le D hD_ex le_rfl) ?_
    have htend : Tendsto (fun m : ℕ ↦ α - 1 / (m : ℝ≥0∞)) atTop (𝓝 α) := by
      nth_rewrite 2 [← tsub_zero α]
      refine ENNReal.Tendsto.sub tendsto_const_nhds ?_ (Or.inr ENNReal.zero_ne_top)
      simpa only [one_div] using ENNReal.tendsto_inv_nat_nhds_zero
    exact le_of_tendsto' htend fun m ↦ (hE_ge m).trans <|
      measure_mono ((subset_iUnion E m).trans hD₀_sub)
  refine ⟨D, hD_ex, fun W hWm hWw ↦ hμν ?_, fun hTm x hx ↦ ?_⟩
  · let V : Set X := W ∩ Dᶜ
    have hVm : MeasurableSet V := hWm.inter hD_ex.measurableSet.compl
    have hDV_ex : IsExhaustedByWanderingSets T (D ∪ V) :=
      hD_ex.union ((hWw.mono inter_subset_left).isExhaustedByWanderingSets hVm)
    have hdisj : Disjoint D V := disjoint_compl_right.mono_right inter_subset_right
    by_contra hνV
    have hlt : ν D < ν (D ∪ V) :=
      (measure_union hdisj hVm).symm ▸ ENNReal.lt_add_right (measure_ne_top ν D) hνV
    exact hlt.not_ge (hD_sup.symm ▸ le_iSup₂_of_le (D ∪ V) hDV_ex le_rfl)
  · simp only [D, ite_eq_left hTm, mem_preimage, mem_iUnion] at hx ⊢
    rcases hx with ⟨n, hn⟩
    exact ⟨n + 1, by rwa [iterate_succ_apply]⟩

/-- **Hopf dissipative part** of a self-map `T : X → X` with respect to a `σ`-finite measure `μ`.
It is exhausted by a countable union of measurable wandering sets for `T`; when `T` is measurable,
it is strictly backward-invariant under `T`, and when `T` is non-singular with respect to `μ`, its
complement `hopfConservativePart T μ` carries the conservative restriction of `μ`. -/
noncomputable def hopfDissipativePart (T : X → X) (μ : Measure X := by volume_tac)
    [SigmaFinite μ] : Set X :=
  (exists_hopfDissipativeAux T μ).choose

/-- **Hopf conservative part** of a self-map `T : X → X` with respect to a `σ`-finite measure `μ`,
defined as the complement `(hopfDissipativePart T μ)ᶜ`. -/
@[expose]
noncomputable def hopfConservativePart (T : X → X) (μ : Measure X := by volume_tac)
    [SigmaFinite μ] : Set X :=
  (hopfDissipativePart T μ)ᶜ

/-- Definitional equality unfolding `MeasureTheory.hopfConservativePart`. -/
lemma hopfConservativePart_def (T : X → X) (μ : Measure X) [SigmaFinite μ] :
    hopfConservativePart T μ = (hopfDissipativePart T μ)ᶜ := rfl

/-- The complement of the Hopf dissipative part is the Hopf conservative part. -/
@[simp, grind =]
lemma compl_hopfDissipativePart (T : X → X) (μ : Measure X) [SigmaFinite μ] :
    (hopfDissipativePart T μ)ᶜ = hopfConservativePart T μ := rfl

/-- The complement of the Hopf conservative part is the Hopf dissipative part. -/
@[simp, grind =]
lemma compl_hopfConservativePart (T : X → X) (μ : Measure X) [SigmaFinite μ] :
    (hopfConservativePart T μ)ᶜ = hopfDissipativePart T μ :=
  compl_compl (hopfDissipativePart T μ)

/-- The Hopf dissipative part is exhausted by measurable wandering sets for `T`. -/
theorem isExhaustedByWanderingSets_hopfDissipativePart (T : X → X) (μ : Measure X)
    [SigmaFinite μ] : IsExhaustedByWanderingSets T (hopfDissipativePart T μ) :=
  (exists_hopfDissipativeAux T μ).choose_spec.1

/-- The Hopf dissipative part `hopfDissipativePart T μ` is measurable. -/
@[measurability]
theorem measurableSet_hopfDissipativePart (T : X → X) (μ : Measure X) [SigmaFinite μ] :
    MeasurableSet (hopfDissipativePart T μ) :=
  (isExhaustedByWanderingSets_hopfDissipativePart T μ).measurableSet

/-- The Hopf conservative part `hopfConservativePart T μ` is measurable. -/
@[measurability]
theorem measurableSet_hopfConservativePart (T : X → X) (μ : Measure X) [SigmaFinite μ] :
    MeasurableSet (hopfConservativePart T μ) :=
  (measurableSet_hopfDissipativePart T μ).compl

/-- The Hopf conservative and dissipative parts are disjoint. -/
theorem disjoint_hopfConservativePart_hopfDissipativePart (T : X → X) (μ : Measure X)
    [SigmaFinite μ] : Disjoint (hopfConservativePart T μ) (hopfDissipativePart T μ) :=
  disjoint_compl_left

/-- The Hopf conservative and dissipative parts cover `Set.univ`. -/
@[simp, grind =]
lemma hopfConservativePart_union_hopfDissipativePart (T : X → X) (μ : Measure X)
    [SigmaFinite μ] : hopfConservativePart T μ ∪ hopfDissipativePart T μ = univ :=
  compl_union_self (hopfDissipativePart T μ)

/-- When `T` is measurable, the Hopf dissipative part is strictly backward-invariant:
`T ⁻¹' D ⊆ D`. -/
theorem preimage_hopfDissipativePart_subset {T : X → X} (hTm : Measurable T) (μ : Measure X)
    [SigmaFinite μ] : T ⁻¹' hopfDissipativePart T μ ⊆ hopfDissipativePart T μ :=
  (exists_hopfDissipativeAux T μ).choose_spec.2.2 hTm

/-- When `T` is measurable, the Hopf conservative part is strictly forward-invariant:
`MapsTo T C C` (`T(C) ⊆ C`). -/
theorem mapsTo_hopfConservativePart {T : X → X} (hTm : Measurable T) (μ : Measure X)
    [SigmaFinite μ] : MapsTo T (hopfConservativePart T μ) (hopfConservativePart T μ) :=
  fun _ hx hxD ↦ hx (preimage_hopfDissipativePart_subset hTm μ hxD)

private lemma measure_inter_hopfConservativePart_null (T : X → X) (μ : Measure X) [SigmaFinite μ]
    {W : Set X} (hWm : MeasurableSet W) (hWw : IsWanderingSet T W) :
    μ (W ∩ hopfConservativePart T μ) = 0 :=
  (exists_hopfDissipativeAux T μ).choose_spec.2.1 W hWm hWw

/-- Every measurable wandering set has measure zero on `hopfConservativePart T μ` when `T` is
measurable. -/
theorem measure_inter_hopfConservativePart_eq_zero_of_isWanderingSet {T : X → X}
    (_hTm : Measurable T) (μ : Measure X) [SigmaFinite μ] {W : Set X} (hWm : MeasurableSet W)
    (hWw : IsWanderingSet T W) : μ (W ∩ hopfConservativePart T μ) = 0 :=
  measure_inter_hopfConservativePart_null T μ hWm hWw

private lemma measure_hopfConservativePart_diff_preimage_eq_zero {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : QuasiMeasurePreserving T μ μ) :
    μ (hopfConservativePart T μ \ T ⁻¹' hopfConservativePart T μ) = 0 := by
  obtain ⟨W, hWm, hWw, hDW⟩ := isExhaustedByWanderingSets_hopfDissipativePart T μ
  have heq : hopfConservativePart T μ \ T ⁻¹' hopfConservativePart T μ =
      ⋃ k, T ⁻¹' W k ∩ hopfConservativePart T μ := by
    ext x
    simp only [Set.mem_sdiff, mem_preimage, ← compl_hopfDissipativePart, mem_compl_iff, not_not,
      hDW, mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨hxC, k, hxk⟩ ↦ ⟨k, hxk, hxC⟩, fun ⟨k, hxk, hxC⟩ ↦ ⟨hxC, k, hxk⟩⟩
  rw [heq]
  refine measure_iUnion_null fun k ↦ ?_
  have hn : NullMeasurableSet (T ⁻¹' W k ∩ hopfConservativePart T μ) μ :=
    ((hWm k).nullMeasurableSet.preimage hT).inter
      (measurableSet_hopfConservativePart T μ).nullMeasurableSet
  obtain ⟨U, hUsub, hUm, hUae⟩ := hn.exists_measurable_subset_ae_eq
  rw [← measure_congr hUae, ← inter_eq_left.mpr (hUsub.trans inter_subset_right)]
  exact measure_inter_hopfConservativePart_null T μ hUm
    (((hWw k).preimage_iterate 1).mono (by simpa using hUsub.trans inter_subset_left))

/-- For any `σ`-finite non-singular system `(X, μ, T)`, `T` is conservative with respect to the
restricted measure `μ.restrict (hopfConservativePart T μ)`. -/
theorem QuasiMeasurePreserving.conservative_restrict_hopfConservativePart {T : X → X}
    {μ : Measure X} [SigmaFinite μ] (hT : QuasiMeasurePreserving T μ μ) :
    Conservative T (μ.restrict (hopfConservativePart T μ)) := by
  set C := hopfConservativePart T μ
  have hfr : AEMeasurable T (μ.restrict C) := hT.aemeasurable.restrict
  have hqmp : QuasiMeasurePreserving T (μ.restrict C) (μ.restrict C) :=
    ⟨hfr, Measure.AbsolutelyContinuous.mk fun u hum hu ↦ by
      rw [Measure.restrict_apply hum] at hu
      rw [Measure.map_apply_of_aemeasurable hfr hum,
        Measure.restrict_apply₀ (hfr.nullMeasurableSet_preimage hum)]
      have hsub : T ⁻¹' u ∩ C ⊆ T ⁻¹' (u ∩ C) ∪ (C \ T ⁻¹' C) := fun x ⟨hxu, hxC⟩ ↦ by
        by_cases hxTC : x ∈ T ⁻¹' C
        · exact Or.inl ⟨hxu, hxTC⟩
        · exact Or.inr ⟨hxC, hxTC⟩
      exact measure_mono_null hsub (measure_union_null (hT.preimage_null hu)
        (measure_hopfConservativePart_diff_preimage_eq_zero hT))⟩
  refine hqmp.conservative_of_forall_isWanderingSet_null fun W hWm hWw ↦ ?_
  rw [Measure.restrict_apply hWm]
  exact measure_inter_hopfConservativePart_null T μ hWm hWw

/-- **Hopf's Conservative–Dissipative Decomposition (Existence).** For any `σ`-finite measure `μ`
and measurable non-singular map `T : X → X`, there exists a measurable partition `X = C ⊔ D` into a
strictly forward-invariant part `C` on which `μ|_C` is conservative and a strictly
backward-invariant part `D` exhausted by measurable wandering sets for `T`. -/
theorem QuasiMeasurePreserving.exists_hopf_decomposition {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : QuasiMeasurePreserving T μ μ) (hTm : Measurable T) :
    ∃ C D : Set X, MeasurableSet C ∧ MeasurableSet D ∧ Disjoint C D ∧ C ∪ D = univ ∧
      T ⁻¹' D ⊆ D ∧ MapsTo T C C ∧ Conservative T (μ.restrict C) ∧
      IsExhaustedByWanderingSets T D :=
  ⟨hopfConservativePart T μ, hopfDissipativePart T μ,
    measurableSet_hopfConservativePart T μ, measurableSet_hopfDissipativePart T μ,
    disjoint_hopfConservativePart_hopfDissipativePart T μ,
    hopfConservativePart_union_hopfDissipativePart T μ,
    preimage_hopfDissipativePart_subset hTm μ,
    mapsTo_hopfConservativePart hTm μ,
    hT.conservative_restrict_hopfConservativePart,
    isExhaustedByWanderingSets_hopfDissipativePart T μ⟩

/-- **Hopf's Conservative–Dissipative Decomposition (Uniqueness up to `μ`-null sets).** If
`X = C' ⊔ D'` is any partition of `X` (`Disjoint C' D'` and `C' ∪ D' = univ`) such that `T` is
conservative with respect to `μ|_{C'}` and `D'` is covered up to a `μ`-null set by a countable
union of measurable wandering sets for `T`, then `μ (hopfConservativePart T μ ∆ C') = 0` and
`μ (hopfDissipativePart T μ ∆ D') = 0`. -/
theorem QuasiMeasurePreserving.hopf_decomposition_unique {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (_hT : QuasiMeasurePreserving T μ μ) {C' D' : Set X}
    (hdisj' : Disjoint C' D') (hunion' : C' ∪ D' = univ)
    (hC'_cons : Conservative T (μ.restrict C'))
    (hD'_wand : ∃ W' : ℕ → Set X, (∀ j, MeasurableSet (W' j)) ∧ (∀ j, IsWanderingSet T (W' j)) ∧
      μ (D' \ ⋃ j, W' j) = 0) :
    μ (hopfConservativePart T μ ∆ C') = 0 ∧ μ (hopfDissipativePart T μ ∆ D') = 0 := by
  obtain ⟨W, hWm, hWw, hDW⟩ := isExhaustedByWanderingSets_hopfDissipativePart T μ
  obtain ⟨W', hW'm, hW'w, hD'0⟩ := hD'_wand
  have hDC' : μ (hopfDissipativePart T μ ∩ C') = 0 := by
    rw [hDW, iUnion_inter]
    refine measure_iUnion_null fun k ↦ ?_
    rw [← Measure.restrict_apply (hWm k)]
    exact hC'_cons.measure_eq_zero_of_isWanderingSet (hWm k) (hWw k)
  have hCD' : μ (hopfConservativePart T μ ∩ D') = 0 := by
    have hsub : hopfConservativePart T μ ∩ D' ⊆
        (D' \ ⋃ j, W' j) ∪ ⋃ j, W' j ∩ hopfConservativePart T μ := fun x ⟨hxC, hxD'⟩ ↦ by
      by_cases hmem : x ∈ ⋃ j, W' j
      · rcases mem_iUnion.mp hmem with ⟨j, hxj⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, hxj, hxC⟩)
      · exact Or.inl ⟨hxD', hmem⟩
    have hW'C : μ (⋃ j, W' j ∩ hopfConservativePart T μ) = 0 :=
      measure_iUnion_null fun j ↦
        measure_inter_hopfConservativePart_null T μ (hW'm j) (hW'w j)
    exact measure_mono_null hsub (measure_union_null hD'0 hW'C)
  have hC'_compl : C'ᶜ = D' := compl_unique hdisj'.eq_bot hunion'
  have hD'_compl : D'ᶜ = C' := compl_unique hdisj'.symm.eq_bot (union_comm C' D' ▸ hunion')
  have hCC'_eq : hopfConservativePart T μ ∆ C' =
      (hopfConservativePart T μ ∩ D') ∪ (hopfDissipativePart T μ ∩ C') := by
    rw [symmDiff_def, Set.sdiff_eq_compl_inter, Set.sdiff_eq_compl_inter, hC'_compl,
      compl_hopfConservativePart, inter_comm D', inter_comm (hopfDissipativePart T μ)]
  have hDD'_eq : hopfDissipativePart T μ ∆ D' =
      (hopfConservativePart T μ ∩ D') ∪ (hopfDissipativePart T μ ∩ C') := by
    rw [symmDiff_def, Set.sdiff_eq_compl_inter, Set.sdiff_eq_compl_inter, hD'_compl,
      compl_hopfDissipativePart, inter_comm C', inter_comm (hopfConservativePart T μ), union_comm]
  have h0 : μ ((hopfConservativePart T μ ∩ D') ∪ (hopfDissipativePart T μ ∩ C')) = 0 :=
    measure_union_null hCD' hDC'
  exact ⟨hCC'_eq ▸ h0, hDD'_eq ▸ h0⟩

/-- Almost-everywhere uniqueness of the Hopf conservative part. -/
theorem QuasiMeasurePreserving.hopfConservativePart_ae_eq_of_partition {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : QuasiMeasurePreserving T μ μ) {C' D' : Set X}
    (hdisj' : Disjoint C' D') (hunion' : C' ∪ D' = univ)
    (hC'_cons : Conservative T (μ.restrict C'))
    (hD'_wand : ∃ W' : ℕ → Set X, (∀ j, MeasurableSet (W' j)) ∧ (∀ j, IsWanderingSet T (W' j)) ∧
      μ (D' \ ⋃ j, W' j) = 0) : hopfConservativePart T μ =ᵐ[μ] C' :=
  measure_symmDiff_eq_zero_iff.mp
    (hT.hopf_decomposition_unique hdisj' hunion' hC'_cons hD'_wand).1

/-- Almost-everywhere uniqueness of the Hopf dissipative part. -/
theorem QuasiMeasurePreserving.hopfDissipativePart_ae_eq_of_partition {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : QuasiMeasurePreserving T μ μ) {C' D' : Set X}
    (hdisj' : Disjoint C' D') (hunion' : C' ∪ D' = univ)
    (hC'_cons : Conservative T (μ.restrict C'))
    (hD'_wand : ∃ W' : ℕ → Set X, (∀ j, MeasurableSet (W' j)) ∧ (∀ j, IsWanderingSet T (W' j)) ∧
      μ (D' \ ⋃ j, W' j) = 0) : hopfDissipativePart T μ =ᵐ[μ] D' :=
  measure_symmDiff_eq_zero_iff.mp
    (hT.hopf_decomposition_unique hdisj' hunion' hC'_cons hD'_wand).2

private lemma measure_preimage_diff_inter_preimage_eq_zero {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {C E : Set X} (hCm : MeasurableSet C)
    (hC_maps : MapsTo T C C) (hC_cons : Conservative T (μ.restrict C))
    (hEm : MeasurableSet E) (hEC : E ⊆ C) (hE_fin : μ E ≠ ⊤) :
    μ ((T ⁻¹' C \ C) ∩ T ⁻¹' E) = 0 := by
  have hC_sub : C ⊆ T ⁻¹' C := hC_maps.subset_preimage
  let F : ℕ → Set X := fun N ↦ C ∩ ⋃ k ∈ Finset.range (N + 1), T^[k] ⁻¹' E
  have hFm (N : ℕ) : MeasurableSet (F N) :=
    hCm.inter ((Finset.range (N + 1)).measurableSet_biUnion fun k _ ↦ hT.measurable.iterate k hEm)
  have hF_mono (N : ℕ) : F N ⊆ F (N + 1) := fun x hx ↦ by
    rcases mem_iUnion₂.mp hx.2 with ⟨k, hk, hxk⟩
    exact ⟨hx.1, mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hxk⟩⟩
  have hF_fin (N : ℕ) : μ (F N) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le (Finset.range (N + 1)) _)
    have hsum : ∑ k ∈ Finset.range (N + 1), μ (T^[k] ⁻¹' E) =
        ∑ _k ∈ Finset.range (N + 1), μ E :=
      Finset.sum_congr rfl fun k _ ↦ (hT.iterate k).measure_preimage hEm.nullMeasurableSet
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top (N + 1)) hE_fin
  let R : ℕ → Set X := fun N ↦ E \ ⋃ k ∈ Finset.range (N + 1), T^[k + 1] ⁻¹' E
  have hRm (N : ℕ) : MeasurableSet (R N) :=
    hEm.diff ((Finset.range (N + 1)).measurableSet_biUnion fun k _ ↦
      hT.measurable.iterate (k + 1) hEm)
  have hbound (N : ℕ) : μ ((T ⁻¹' C \ C) ∩ T ⁻¹' E) ≤ μ (R N) := by
    have hE_sub_FN : E ⊆ F N := fun x hxE ↦
      ⟨hEC hxE, mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N), hxE⟩⟩
    have hpreF_eq : T ⁻¹' F N = (C ∩ T ⁻¹' F N) ∪ ((T ⁻¹' C \ C) ∩ T ⁻¹' F N) := by
      ext x; simp only [F, mem_preimage, mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
    have hdisj1 : Disjoint (C ∩ T ⁻¹' F N) ((T ⁻¹' C \ C) ∩ T ⁻¹' F N) :=
      disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.1.2 hx₁.1
    have hCF_eq : C ∩ T ⁻¹' F N = C ∩ ⋃ k ∈ Finset.range (N + 1), T^[k + 1] ⁻¹' E := by
      ext x
      simp only [F, mem_inter_iff, mem_preimage, mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨hxC, _, k, hk, hxk⟩ ↦ ⟨hxC, k, hk, by rwa [iterate_succ_apply]⟩,
        fun ⟨hxC, k, hk, hxk⟩ ↦ ⟨hxC, hC_sub hxC, k, hk, by rwa [← iterate_succ_apply]⟩⟩
    have hFN1_eq : F (N + 1) = (C ∩ T ⁻¹' F N) ∪ R N := by
      ext x
      rw [hCF_eq]
      simp only [F, R, mem_inter_iff, mem_union, Set.mem_sdiff, mem_iUnion, Finset.mem_range,
        exists_prop]
      refine ⟨fun ⟨hxC, k, hk, hxk⟩ ↦ ?_, ?_⟩
      · rcases k with _ | k
        · change x ∈ E at hxk
          by_cases hmem : ∃ m, m < N + 1 ∧ x ∈ T^[m + 1] ⁻¹' E
          · exact Or.inl ⟨hxC, hmem⟩
          · exact Or.inr ⟨hxk, hmem⟩
        · exact Or.inl ⟨hxC, k, Nat.lt_of_succ_lt_succ hk, hxk⟩
      · rintro (⟨hxC, k, hk, hxk⟩ | ⟨hxE, _⟩)
        · exact ⟨hxC, k + 1, Nat.succ_lt_succ hk, hxk⟩
        · exact ⟨hEC hxE, 0, Nat.zero_lt_succ (N + 1), hxE⟩
    have hdisj2 : Disjoint (C ∩ T ⁻¹' F N) (R N) :=
      hCF_eq.symm ▸ disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
    have hineq :
        μ (C ∩ T ⁻¹' F N) + μ ((T ⁻¹' C \ C) ∩ T ⁻¹' E) ≤ μ (C ∩ T ⁻¹' F N) + μ (R N) :=
      calc
        μ (C ∩ T ⁻¹' F N) + μ ((T ⁻¹' C \ C) ∩ T ⁻¹' E)
            ≤ μ (C ∩ T ⁻¹' F N) + μ ((T ⁻¹' C \ C) ∩ T ⁻¹' F N) := by gcongr
        _ = μ (T ⁻¹' F N) := by
              rw [← measure_union hdisj1 (((hT.measurable hCm).diff hCm).inter
                (hT.measurable (hFm N))), ← hpreF_eq]
        _ = μ (F N) := hT.measure_preimage (hFm N).nullMeasurableSet
        _ ≤ μ (F (N + 1)) := measure_mono (hF_mono N)
        _ = μ (C ∩ T ⁻¹' F N) + μ (R N) := by rw [hFN1_eq, measure_union hdisj2 (hRm N)]
    have hCF_fin : μ (C ∩ T ⁻¹' F N) ≠ ⊤ :=
      ne_top_of_le_ne_top ((hT.measure_preimage (hFm N).nullMeasurableSet).symm ▸ hF_fin N)
        (measure_mono inter_subset_right)
    exact (ENNReal.add_le_add_iff_left hCF_fin).mp hineq
  have hR_anti : Antitone R := fun m n hmn x hx ↦
    ⟨hx.1, fun hmem ↦ hx.2 <| by
      rcases mem_iUnion₂.mp hmem with ⟨k, hk, hxk⟩
      exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmn)), hxk⟩⟩
  have hR_inter : (⋂ N : ℕ, R N) = {x ∈ E | ∀ m ≥ 1, T^[m] x ∉ E} := by
    ext x
    simp only [R, mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range, exists_prop,
      mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨(hx 0).1, fun m hm hmem ↦
        (hx (m - 1)).2 ⟨m - 1, Nat.lt_succ_self (m - 1), by rwa [Nat.sub_add_cancel hm]⟩⟩,
      fun ⟨hxE, hno⟩ _ ↦ ⟨hxE, fun ⟨k, _, hxk⟩ ↦ hno (k + 1) (Nat.succ_pos k) hxk⟩⟩
  have hR_lim_zero : μ (⋂ N : ℕ, R N) = 0 := by
    rw [hR_inter]
    have hrec := hC_cons.measure_mem_forall_ge_image_notMem_eq_zero hEm.nullMeasurableSet 1
    have hsub : {x ∈ E | ∀ m ≥ 1, T^[m] x ∉ E} ⊆ C := fun _ hx ↦ hEC hx.1
    rwa [Measure.restrict_eq_self μ hsub] at hrec
  have htend : Tendsto (μ ∘ R) atTop (𝓝 0) :=
    hR_lim_zero ▸ tendsto_measure_iInter_atTop (fun N ↦ (hRm N).nullMeasurableSet) hR_anti
      ⟨0, ne_top_of_le_ne_top hE_fin (measure_mono sdiff_le)⟩
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hbound)

/-- When `T` preserves a `σ`-finite measure `μ`, the Hopf conservative part is `μ`-almost
everywhere `T`-invariant: `μ ((T ⁻¹' C) ∆ C) = 0`. -/
theorem MeasurePreserving.measure_symmDiff_preimage_hopfConservativePart {T : X → X}
    {μ : Measure X} [SigmaFinite μ] (hT : MeasurePreserving T μ μ) :
    μ ((T ⁻¹' hopfConservativePart T μ) ∆ hopfConservativePart T μ) = 0 := by
  set C := hopfConservativePart T μ
  have hCm : MeasurableSet C := measurableSet_hopfConservativePart T μ
  have hC_maps : MapsTo T C C := mapsTo_hopfConservativePart hT.measurable μ
  have hC_cons : Conservative T (μ.restrict C) :=
    hT.quasiMeasurePreserving.conservative_restrict_hopfConservativePart
  let E : ℕ → Set X := fun r ↦ C ∩ spanningSets μ r
  have hEm (r : ℕ) : MeasurableSet (E r) := hCm.inter (measurableSet_spanningSets μ r)
  have hE_fin (r : ℕ) : μ (E r) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_spanningSets_lt_top μ r).ne (measure_mono inter_subset_right)
  have hC_union : C = ⋃ r : ℕ, E r := by rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hdiff0 : μ (T ⁻¹' C \ C) = 0 := by
    have hcov : T ⁻¹' C \ C = ⋃ r : ℕ, (T ⁻¹' C \ C) ∩ T ⁻¹' E r := by
      conv_lhs => rw [← inter_self (T ⁻¹' C \ C)]
      have hpre_eq : (T ⁻¹' C \ C) ∩ (T ⁻¹' C \ C) = (T ⁻¹' C \ C) ∩ T ⁻¹' C := by
        ext x; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
      rw [hpre_eq]
      conv_rhs => rw [← inter_iUnion, ← preimage_iUnion, ← hC_union]
    rw [hcov]
    exact measure_iUnion_null fun r ↦
      measure_preimage_diff_inter_preimage_eq_zero hT hCm hC_maps hC_cons (hEm r)
        inter_subset_left (hE_fin r)
  have hsub0 : μ (C \ T ⁻¹' C) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hC_maps.subset_preimage, measure_empty]
  rw [symmDiff_def]
  exact measure_union_null hdiff0 hsub0

/-- When `T` preserves a `σ`-finite measure `μ`, `T ⁻¹' hopfConservativePart T μ =ᵐ[μ]
hopfConservativePart T μ`. -/
theorem MeasurePreserving.preimage_hopfConservativePart_ae_eq {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : MeasurePreserving T μ μ) :
    T ⁻¹' hopfConservativePart T μ =ᵐ[μ] hopfConservativePart T μ :=
  measure_symmDiff_eq_zero_iff.mp hT.measure_symmDiff_preimage_hopfConservativePart

/-- When `T` preserves a `σ`-finite measure `μ`, the Hopf dissipative part is `μ`-almost
everywhere `T`-invariant: `μ ((T ⁻¹' D) ∆ D) = 0`. -/
theorem MeasurePreserving.measure_symmDiff_preimage_hopfDissipativePart {T : X → X}
    {μ : Measure X} [SigmaFinite μ] (hT : MeasurePreserving T μ μ) :
    μ ((T ⁻¹' hopfDissipativePart T μ) ∆ hopfDissipativePart T μ) = 0 := by
  rw [← compl_hopfConservativePart, preimage_compl, compl_symmDiff_compl]
  exact hT.measure_symmDiff_preimage_hopfConservativePart

/-- When `T` preserves a `σ`-finite measure `μ`, `T ⁻¹' hopfDissipativePart T μ =ᵐ[μ]
hopfDissipativePart T μ`. -/
theorem MeasurePreserving.preimage_hopfDissipativePart_ae_eq {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : MeasurePreserving T μ μ) :
    T ⁻¹' hopfDissipativePart T μ =ᵐ[μ] hopfDissipativePart T μ :=
  measure_symmDiff_eq_zero_iff.mp hT.measure_symmDiff_preimage_hopfDissipativePart

private lemma measurePreserving_restrict_of_preimage_ae_eq {T : X → X} {μ : Measure X}
    (hT : MeasurePreserving T μ μ) {S : Set X} (hSm : MeasurableSet S)
    (hS_inv : T ⁻¹' S =ᵐ[μ] S) :
    MeasurePreserving T (μ.restrict S) (μ.restrict S) := by
  have hr : μ.restrict (T ⁻¹' S) = μ.restrict S := Measure.restrict_congr_set hS_inv
  simpa only [hr] using hT.restrict_preimage hSm

/-- When `T` preserves a `σ`-finite measure `μ`, `T` preserves the restriction of `μ` to the Hopf
conservative part. -/
theorem MeasurePreserving.restrict_hopfConservativePart {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : MeasurePreserving T μ μ) :
    MeasurePreserving T (μ.restrict (hopfConservativePart T μ))
      (μ.restrict (hopfConservativePart T μ)) :=
  measurePreserving_restrict_of_preimage_ae_eq hT (measurableSet_hopfConservativePart T μ)
    hT.preimage_hopfConservativePart_ae_eq

/-- When `T` preserves a `σ`-finite measure `μ`, `T` preserves the restriction of `μ` to the Hopf
dissipative part. -/
theorem MeasurePreserving.restrict_hopfDissipativePart {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : MeasurePreserving T μ μ) :
    MeasurePreserving T (μ.restrict (hopfDissipativePart T μ))
      (μ.restrict (hopfDissipativePart T μ)) :=
  measurePreserving_restrict_of_preimage_ae_eq hT (measurableSet_hopfDissipativePart T μ)
    hT.preimage_hopfDissipativePart_ae_eq

/-- When `T` preserves a `σ`-finite measure `μ`, `T` is dissipative with respect to the restricted
measure `μ.restrict (hopfDissipativePart T μ)`. -/
theorem MeasurePreserving.isDissipative_restrict_hopfDissipativePart {T : X → X} {μ : Measure X}
    [SigmaFinite μ] (hT : MeasurePreserving T μ μ) :
    IsDissipative T (μ.restrict (hopfDissipativePart T μ)) := by
  obtain ⟨W, hWm, hWw, hDW⟩ := isExhaustedByWanderingSets_hopfDissipativePart T μ
  refine ⟨hT.restrict_hopfDissipativePart.quasiMeasurePreserving, W, hWm, hWw, ?_⟩
  rw [Measure.restrict_apply (MeasurableSet.univ.diff (MeasurableSet.iUnion hWm)), ← hDW,
    Set.sdiff_inter_self, measure_empty]

/-- **Ergodic Dichotomy on `σ`-Finite Measure Spaces.** Any ergodic transformation `T` of a
`σ`-finite measure space `(X, μ)` is either conservative with respect to `μ` or dissipative with
respect to `μ`. -/
theorem _root_.Ergodic.conservative_or_isDissipative {T : X → X} {μ : Measure X} [SigmaFinite μ]
    (hT : Ergodic T μ) : Conservative T μ ∨ IsDissipative T μ := by
  rcases hT.measure_self_or_compl_eq_zero
      (measurableSet_hopfConservativePart T μ).nullMeasurableSet
      hT.toMeasurePreserving.preimage_hopfConservativePart_ae_eq with hC0 | hCc0
  · right
    obtain ⟨W, hWm, hWw, hDW⟩ := isExhaustedByWanderingSets_hopfDissipativePart T μ
    refine ⟨hT.quasiErgodic.toQuasiMeasurePreserving, W, hWm, hWw, ?_⟩
    rwa [← hDW, ← Set.compl_eq_univ_sdiff, compl_hopfDissipativePart]
  · left
    have hrest : μ.restrict (hopfConservativePart T μ) = μ :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hCc0)
    simpa only [hrest] using
      hT.quasiErgodic.toQuasiMeasurePreserving.conservative_restrict_hopfConservativePart

/-- **Exclusive Ergodic Dichotomy on Nonzero `σ`-Finite Measure Spaces.** When `μ ≠ 0` is
`σ`-finite and `T` is ergodic with respect to `μ`, `T` is exclusively either conservative or
dissipative with respect to `μ`. -/
theorem _root_.Ergodic.conservative_xor_isDissipative {T : X → X} {μ : Measure X} [SigmaFinite μ]
    (hT : Ergodic T μ) (hμ : μ ≠ 0) : Xor (Conservative T μ) (IsDissipative T μ) :=
  hT.conservative_or_isDissipative.elim
    (fun hC ↦ Or.inl ⟨hC, fun hD ↦ hμ (hC.eq_zero_of_isDissipative hD)⟩)
    (fun hD ↦ Or.inr ⟨hD, fun hC ↦ hμ (hC.eq_zero_of_isDissipative hD)⟩)

end HopfDecomposition

section HopfWitnesses

private lemma iterate_add_one_int (n : ℕ) (x : ℤ) :
    ((· + 1 : ℤ → ℤ)^[n]) x = x + (n : ℤ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih]; omega

/-- The unit shift `x ↦ x + 1` on `ℤ` preserves the counting measure `Measure.count`. -/
theorem measurePreserving_add_one_count :
    MeasurePreserving (· + 1 : ℤ → ℤ) (Measure.count : Measure ℤ) Measure.count :=
  measurePreserving_add_right Measure.count 1

/-- Every singleton `{k} ⊆ ℤ` is a wandering set for the unit shift `x ↦ x + 1`. -/
theorem isWanderingSet_singleton_add_one_int (k : ℤ) :
    IsWanderingSet (· + 1 : ℤ → ℤ) ({k} : Set ℤ) :=
  isWanderingSet_iff_forall_iterate_notMem.mpr fun x hx n hn hmem ↦ by
    rw [mem_singleton_iff] at hx hmem
    rw [hx, iterate_add_one_int] at hmem
    omega

/-- The unit shift `x ↦ x + 1` on `ℤ` is dissipative with respect to the counting measure
`Measure.count`. -/
theorem isDissipative_add_one_count :
    IsDissipative (· + 1 : ℤ → ℤ) (Measure.count : Measure ℤ) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℤ) (β := ℕ)
  refine ⟨measurePreserving_add_one_count.quasiMeasurePreserving, fun n ↦ {e.symm n},
    fun n ↦ MeasurableSet.singleton (e.symm n),
    fun n ↦ isWanderingSet_singleton_add_one_int (e.symm n), ?_⟩
  have hunion : (⋃ n : ℕ, ({e.symm n} : Set ℤ)) = univ :=
    eq_univ_of_forall fun z ↦ mem_iUnion.mpr ⟨e z, (e.symm_apply_apply z).symm⟩
  rw [hunion, Set.sdiff_self, measure_empty]

/-- The unit shift `x ↦ x + 1` on `ℤ` is *not* conservative with respect to the counting measure
`Measure.count`. -/
theorem not_conservative_add_one_count :
    ¬ Conservative (· + 1 : ℤ → ℤ) (Measure.count : Measure ℤ) := fun hC ↦ by
  have h1 := congrArg (fun m : Measure ℤ ↦ m {0})
    (hC.eq_zero_of_isDissipative isDissipative_add_one_count)
  simp at h1

/-- Boolean negation `Bool.not : Bool → Bool` is conservative with respect to the uniform
probability measure `uniformBoolMeasure`. -/
theorem conservative_not_uniformBoolMeasure :
    Conservative Bool.not uniformBoolMeasure :=
  measurePreserving_not_uniformBoolMeasure.conservative

/-- Boolean negation `Bool.not : Bool → Bool` is *not* dissipative with respect to the uniform
probability measure `uniformBoolMeasure`. -/
theorem not_isDissipative_not_uniformBoolMeasure :
    ¬ IsDissipative Bool.not uniformBoolMeasure := fun hD ↦ by
  have h1 := congrArg (fun m : Measure Bool ↦ m {true})
    (conservative_not_uniformBoolMeasure.eq_zero_of_isDissipative hD)
  rw [uniformBoolMeasure_singleton] at h1
  exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h1

/-- Domain-authentic non-vacuity witness: there exists a nontrivial type carrying a nonempty
wandering set of positive measure under a measure-preserving map. -/
theorem exists_nontrivial_isWanderingSet :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X) (W : Set X),
      Nontrivial X ∧ MeasurePreserving T μ μ ∧ MeasurableSet W ∧ W.Nonempty ∧ μ W ≠ 0 ∧
        IsWanderingSet T W :=
  ⟨ℤ, inferInstance, Measure.count, (· + 1), {0}, inferInstance,
    measurePreserving_add_one_count, MeasurableSet.singleton 0, singleton_nonempty 0,
    by simp, isWanderingSet_singleton_add_one_int 0⟩

/-- Domain-authentic non-tautology witness: on a nontrivial probability space, there exists a
nonempty measurable set that is *not* wandering for an ergodic map. -/
theorem exists_nontrivial_not_isWanderingSet :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X) (W : Set X),
      Nontrivial X ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧ MeasurableSet W ∧ W.Nonempty ∧
        ¬ IsWanderingSet T W :=
  ⟨Bool, inferInstance, uniformBoolMeasure, Bool.not, {true}, inferInstance, inferInstance,
    ergodic_not_uniformBoolMeasure, MeasurableSet.singleton true, singleton_nonempty true,
    fun hW ↦ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) <|
      uniformBoolMeasure_singleton true ▸
        measurePreserving_not_uniformBoolMeasure.measure_eq_zero_of_isWanderingSet
          (MeasurableSet.singleton true) hW⟩

/-- Domain-authentic non-vacuity witness: on a nontrivial measurable space, there exists a
nonempty measurable set exhausted by measurable wandering sets for a measure-preserving map. -/
theorem exists_nontrivial_isExhaustedByWanderingSets :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X) (E : Set X),
      Nontrivial X ∧ MeasurePreserving T μ μ ∧ MeasurableSet E ∧ E.Nonempty ∧
        IsExhaustedByWanderingSets T E := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℤ) (β := ℕ)
  exact ⟨ℤ, inferInstance, Measure.count, (· + 1), univ, inferInstance,
    measurePreserving_add_one_count, MeasurableSet.univ, univ_nonempty,
    fun n ↦ {e.symm n}, fun n ↦ MeasurableSet.singleton (e.symm n),
    fun n ↦ isWanderingSet_singleton_add_one_int (e.symm n),
    (eq_univ_of_forall fun z ↦ mem_iUnion.mpr ⟨e z, (e.symm_apply_apply z).symm⟩).symm⟩

/-- Domain-authentic non-tautology witness: on a nontrivial probability space, there exists a
nonempty measurable set that is *not* exhausted by measurable wandering sets for an ergodic map. -/
theorem exists_nontrivial_not_isExhaustedByWanderingSets :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X) (E : Set X),
      Nontrivial X ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧ MeasurableSet E ∧ E.Nonempty ∧
        ¬ IsExhaustedByWanderingSets T E := by
  refine ⟨Bool, inferInstance, uniformBoolMeasure, Bool.not, univ, inferInstance,
    inferInstance, ergodic_not_uniformBoolMeasure, MeasurableSet.univ, univ_nonempty, ?_⟩
  rintro ⟨W, hWm, hWw, hEq⟩
  have h0 : uniformBoolMeasure univ = 0 :=
    hEq ▸ measure_iUnion_null fun k ↦
      conservative_not_uniformBoolMeasure.measure_eq_zero_of_isWanderingSet (hWm k) (hWw k)
  exact one_ne_zero (measure_univ (μ := uniformBoolMeasure) ▸ h0)

/-- Domain-authentic non-vacuity witness: there exists a nontrivial `σ`-finite measure space with
nonzero measure and a measure-preserving dissipative transformation. -/
theorem exists_nontrivial_isDissipative :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X),
      Nontrivial X ∧ SigmaFinite μ ∧ μ ≠ 0 ∧ MeasurePreserving T μ μ ∧ IsDissipative T μ :=
  ⟨ℤ, inferInstance, Measure.count, (· + 1), inferInstance, inferInstance,
    fun h0 ↦ by have h1 := congrArg (fun m : Measure ℤ ↦ m {0}) h0; simp at h1,
    measurePreserving_add_one_count, isDissipative_add_one_count⟩

/-- Domain-authentic non-tautology witness: on a nontrivial probability space, there exists an
ergodic conservative transformation that is *not* dissipative. -/
theorem exists_nontrivial_not_isDissipative :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (T : X → X),
      Nontrivial X ∧ IsProbabilityMeasure μ ∧ Ergodic T μ ∧ Conservative T μ ∧
        ¬ IsDissipative T μ :=
  ⟨Bool, inferInstance, uniformBoolMeasure, Bool.not, inferInstance, inferInstance,
    ergodic_not_uniformBoolMeasure, conservative_not_uniformBoolMeasure,
    not_isDissipative_not_uniformBoolMeasure⟩

end HopfWitnesses

end MeasureTheory
