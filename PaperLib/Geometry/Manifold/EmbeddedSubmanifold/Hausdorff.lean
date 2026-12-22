module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Geometry.Manifold.Measure

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Chartwise Hausdorff Measure Zero and Hausdorff Dimension on Manifolds

On a charted real manifold `M` modeled on a real normed space `E` via `I : ModelWithCorners ℝ E H`,
one can measure the size of an arbitrary subset `S ⊆ M` in Hausdorff scales without installing a
metric or a measurable structure on `M` itself, by pushing `S` forward into the model space `E`
through every extended chart `extChartAt I x`:

- `Manifold.IsChartHausdorffMeasureZero I s S` asserts that for every `x : M`, the chart image
  `extChartAt I x '' (S ∩ (extChartAt I x).source)` has `s`-dimensional Hausdorff measure zero in
  `E`.
- `Manifold.manifoldDimH I S` is the supremum over all `x : M` of the Hausdorff dimensions
  `dimH (extChartAt I x '' (S ∩ (extChartAt I x).source))` in `E`.

At `s = 0`, chartwise `0`-dimensional Hausdorff measure zero is equivalent to `S = ∅` (via
`TauCeti.hausdorffMeasure_zero_eq_count`). At `s = finrank ℝ E` for a finite-dimensional model `E`,
chartwise `n`-dimensional Hausdorff measure zero is equivalent to `TauCeti.IsNullSet I S`, and on
`EuclideanSpace ℝ (Fin k)` it coincides with Lebesgue volume zero via
`EuclideanSpace.volume_eq_smul_hausdorffMeasure`. Above `finrank ℝ E`, every subset is chartwise
`s`-null. Finally, `C¹` maps between real normed spaces (and, under Lindelöf and boundaryless
hypotheses, `C¹` maps between manifolds) preserve `IsChartHausdorffMeasureZero` and do not increase
`manifoldDimH`.

## Main declarations

- `Manifold.IsChartHausdorffMeasureZero`, `Manifold.isChartHausdorffMeasureZero_def`,
  `Manifold.isChartHausdorffMeasureZero_iff`, `Manifold.IsChartHausdorffMeasureZero.chartwise`,
  `Manifold.isChartHausdorffMeasureZero_empty`, `Manifold.IsChartHausdorffMeasureZero.mono`,
  `Manifold.IsChartHausdorffMeasureZero.union`, `Manifold.IsChartHausdorffMeasureZero.iUnion`,
  `Manifold.IsChartHausdorffMeasureZero.biUnion`, `Manifold.IsChartHausdorffMeasureZero.of_le`.
- `Manifold.isChartHausdorffMeasureZero_of_finrank_lt`,
  `Manifold.isChartHausdorffMeasureZero_zero_iff`,
  `Manifold.isChartHausdorffMeasureZero_finrank_iff_isNullSet`,
  `Manifold.isChartHausdorffMeasureZero_modelSpace_iff`,
  `Manifold.isChartHausdorffMeasureZero_euclideanSpace_iff_volume`.
- `Manifold.manifoldDimH`, `Manifold.manifoldDimH_def`, `Manifold.manifoldDimH_empty`,
  `Manifold.manifoldDimH_mono`, `Manifold.manifoldDimH_union`, `Manifold.manifoldDimH_iUnion`,
  `Manifold.manifoldDimH_biUnion`, `Manifold.manifoldDimH_modelSpace`,
  `Manifold.manifoldDimH_le_finrank`,
  `Manifold.manifoldDimH_le_of_isChartHausdorffMeasureZero`,
  `Manifold.isChartHausdorffMeasureZero_of_manifoldDimH_lt`.
- `Manifold.hausdorffMeasure_image_eq_zero_of_contDiffOn`,
  `Manifold.isChartHausdorffMeasureZero_image_of_forall_extChartAt`,
  `Manifold.IsChartHausdorffMeasureZero.image_of_contMDiff`,
  `Manifold.manifoldDimH_image_le_of_contMDiff`.
- `Manifold.isChartHausdorffMeasureZero_singleton_real`,
  `Manifold.not_isChartHausdorffMeasureZero_Icc_real`,
  `Manifold.not_isChartHausdorffMeasureZero_zero_singleton_real`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Manifold MeasureTheory NNReal

namespace Manifold

/-! ### Chartwise Hausdorff measure zero -/

section Defs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- A subset `S` of a charted real manifold `M` has chartwise `s`-dimensional Hausdorff measure
zero if its image under every extended chart `extChartAt I x` has `μH[s]`-measure zero in the
model space `E`. -/
def IsChartHausdorffMeasureZero (I : ModelWithCorners ℝ E H) [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (S : Set M) : Prop :=
  ∀ x : M, μH[s] (extChartAt I x '' (S ∩ (extChartAt I x).source)) = 0

/-- Defining formula for `Manifold.IsChartHausdorffMeasureZero`. -/
theorem isChartHausdorffMeasureZero_def (I : ModelWithCorners ℝ E H) [MeasurableSpace E]
    [BorelSpace E] (s : ℝ) (S : Set M) :
    IsChartHausdorffMeasureZero I s S ↔
      ∀ x : M, μH[s] (extChartAt I x '' (S ∩ (extChartAt I x).source)) = 0 :=
  Iff.rfl

/-- Chartwise characterization of `Manifold.IsChartHausdorffMeasureZero`. -/
theorem isChartHausdorffMeasureZero_iff (I : ModelWithCorners ℝ E H) [MeasurableSpace E]
    [BorelSpace E] (s : ℝ) (S : Set M) :
    IsChartHausdorffMeasureZero I s S ↔
      ∀ x : M, μH[s] (extChartAt I x '' (S ∩ (extChartAt I x).source)) = 0 :=
  Iff.rfl

/-- The intrinsic chartwise Hausdorff dimension of a subset `S` of a charted real manifold `M`,
defined as the supremum over all points `x : M` of the Hausdorff dimension of the chart image of
`S` in the model space `E`. -/
noncomputable def manifoldDimH (I : ModelWithCorners ℝ E H) (S : Set M) : ℝ≥0∞ :=
  ⨆ x : M, dimH (extChartAt I x '' (S ∩ (extChartAt I x).source))

/-- Defining formula for `Manifold.manifoldDimH`. -/
theorem manifoldDimH_def (I : ModelWithCorners ℝ E H) (S : Set M) :
    manifoldDimH I S = ⨆ x : M, dimH (extChartAt I x '' (S ∩ (extChartAt I x).source)) := by
  rfl

end Defs

section Basic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

section MeasureZero

variable [MeasurableSpace E] [BorelSpace E]

/-- Evaluate `Manifold.IsChartHausdorffMeasureZero` at a specific chart center `x`. -/
theorem IsChartHausdorffMeasureZero.chartwise {s : ℝ} {S : Set M}
    (hS : IsChartHausdorffMeasureZero I s S) (x : M) :
    μH[s] (extChartAt I x '' (S ∩ (extChartAt I x).source)) = 0 :=
  hS x

/-- The empty set has chartwise `s`-dimensional Hausdorff measure zero for every `s : ℝ`. -/
@[simp]
theorem isChartHausdorffMeasureZero_empty (I : ModelWithCorners ℝ E H) (s : ℝ) :
    IsChartHausdorffMeasureZero I s (∅ : Set M) := by
  intro x
  simp

/-- Monotonicity of `Manifold.IsChartHausdorffMeasureZero` with respect to set inclusion. -/
theorem IsChartHausdorffMeasureZero.mono {s : ℝ} {S T : Set M}
    (hT : IsChartHausdorffMeasureZero I s T) (hST : S ⊆ T) :
    IsChartHausdorffMeasureZero I s S := fun x ↦
  measure_mono_null (image_mono (inter_subset_inter_left _ hST)) (hT.chartwise x)

/-- The union of two chartwise `s`-null sets is chartwise `s`-null. -/
theorem IsChartHausdorffMeasureZero.union {s : ℝ} {S T : Set M}
    (hS : IsChartHausdorffMeasureZero I s S) (hT : IsChartHausdorffMeasureZero I s T) :
    IsChartHausdorffMeasureZero I s (S ∪ T) := by
  intro x
  rw [union_inter_distrib_right, image_union]
  exact measure_union_null (hS.chartwise x) (hT.chartwise x)

/-- A countable union of chartwise `s`-null sets is chartwise `s`-null. -/
theorem IsChartHausdorffMeasureZero.iUnion {ι : Sort*} [Countable ι] {s : ℝ} {S : ι → Set M}
    (hS : ∀ i, IsChartHausdorffMeasureZero I s (S i)) :
    IsChartHausdorffMeasureZero I s (⋃ i, S i) := by
  intro x
  rw [iUnion_inter, image_iUnion]
  exact measure_iUnion_null fun i ↦ (hS i).chartwise x

/-- A union of chartwise `s`-null sets indexed by a countable set is chartwise `s`-null. -/
theorem IsChartHausdorffMeasureZero.biUnion {ι : Type*} {t : Set ι} (ht : t.Countable) {s : ℝ}
    {S : ι → Set M} (hS : ∀ i ∈ t, IsChartHausdorffMeasureZero I s (S i)) :
    IsChartHausdorffMeasureZero I s (⋃ i ∈ t, S i) := by
  have := ht.to_subtype
  rw [biUnion_eq_iUnion]
  exact IsChartHausdorffMeasureZero.iUnion fun i ↦ hS i i.property

/-- Increasing the Hausdorff exponent preserves chartwise Hausdorff measure zero. -/
theorem IsChartHausdorffMeasureZero.of_le {s t : ℝ} (hst : s ≤ t) {S : Set M}
    (hS : IsChartHausdorffMeasureZero I s S) :
    IsChartHausdorffMeasureZero I t S := fun x ↦
  nonpos_iff_eq_zero.1 ((Measure.hausdorffMeasure_mono hst _).trans_eq (hS.chartwise x))

/-- Every subset of a manifold modeled on a finite-dimensional real space `E` has chartwise
`s`-dimensional Hausdorff measure zero whenever `finrank ℝ E < s`. -/
theorem isChartHausdorffMeasureZero_of_finrank_lt [FiniteDimensional ℝ E] {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < s) (S : Set M) :
    IsChartHausdorffMeasureZero I s S := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
  let d : ℝ≥0 := ⟨s, hs0⟩
  have hdim : dimH (Set.univ : Set E) < (d : ℝ≥0∞) := by
    rw [Real.dimH_of_nonempty_interior (by simp)]
    have : ((Module.finrank ℝ E : ℝ≥0) : ℝ≥0∞) < (d : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 hs)
    simpa only [ENNReal.coe_natCast] using this
  have huniv : μH[s] (Set.univ : Set E) = 0 := by
    have hd : (d : ℝ) = s := rfl
    rw [← hd]
    exact hausdorffMeasure_of_dimH_lt hdim
  exact fun x ↦ measure_mono_null (subset_univ _) huniv

/-- Chartwise `0`-dimensional Hausdorff measure zero holds if and only if the set is empty. -/
theorem isChartHausdorffMeasureZero_zero_iff (I : ModelWithCorners ℝ E H) (S : Set M) :
    IsChartHausdorffMeasureZero I 0 S ↔ S = ∅ := by
  constructor
  · intro hS
    refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    have h0 := hS.chartwise x
    rw [TauCeti.hausdorffMeasure_zero_eq_count] at h0
    have hmem : extChartAt I x x ∈ extChartAt I x '' (S ∩ (extChartAt I x).source) :=
      mem_image_of_mem _ ⟨hx, mem_extChartAt_source x⟩
    have hle : (1 : ℝ≥0∞) ≤
        Measure.count (extChartAt I x '' (S ∩ (extChartAt I x).source)) := by
      simpa only [Measure.count_singleton] using
        measure_mono (μ := Measure.count) (singleton_subset_iff.2 hmem)
    rw [h0] at hle
    exact not_le_of_gt zero_lt_one hle
  · rintro rfl
    exact isChartHausdorffMeasureZero_empty I 0

/-- For a manifold modeled on a finite-dimensional real space `E`, chartwise `(finrank ℝ E)`-
dimensional Hausdorff measure zero is equivalent to `TauCeti.IsNullSet`. -/
theorem isChartHausdorffMeasureZero_finrank_iff_isNullSet [FiniteDimensional ℝ E]
    (I : ModelWithCorners ℝ E H) (S : Set M) :
    IsChartHausdorffMeasureZero I (Module.finrank ℝ E) S ↔ TauCeti.IsNullSet I S := by
  constructor
  · intro hS
    rw [TauCeti.isNullSet_iff]
    intro x μ _
    exact Measure.absolutelyContinuous_isAddHaarMeasure μ
      (μH[(Module.finrank ℝ E : ℝ)] : Measure E) (hS.chartwise x)
  · intro hS x
    exact hS.chartwise x (μH[(Module.finrank ℝ E : ℝ)] : Measure E)

/-- On a normed space modeled on itself, `Manifold.IsChartHausdorffMeasureZero` reduces to
ordinary Hausdorff measure zero. -/
theorem isChartHausdorffMeasureZero_modelSpace_iff (s : ℝ) (S : Set E) :
    IsChartHausdorffMeasureZero 𝓘(ℝ, E) s S ↔ μH[s] S = 0 := by
  simp only [isChartHausdorffMeasureZero_iff, extChartAt_model_space_eq_id,
    PartialEquiv.refl_source, inter_univ, PartialEquiv.refl_coe, image_id]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- On `EuclideanSpace ℝ (Fin k)`, chartwise `k`-dimensional Hausdorff measure zero is equivalent
to Lebesgue volume zero. -/
theorem isChartHausdorffMeasureZero_euclideanSpace_iff_volume {k : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin k))) :
    IsChartHausdorffMeasureZero 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) k S ↔ volume S = 0 := by
  rw [isChartHausdorffMeasureZero_modelSpace_iff, EuclideanSpace.volume_eq_smul_hausdorffMeasure k,
    smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (EuclideanSpace.volume_ball_div_two_pow_ne_zero k)]

end MeasureZero

/-! ### Chartwise Hausdorff dimension -/

section DimH

/-- The chartwise Hausdorff dimension of the empty set is zero. -/
@[simp]
theorem manifoldDimH_empty (I : ModelWithCorners ℝ E H) :
    manifoldDimH I (∅ : Set M) = 0 := by
  simp [manifoldDimH_def]

/-- Monotonicity of `Manifold.manifoldDimH` with respect to set inclusion. -/
theorem manifoldDimH_mono {S T : Set M} (hST : S ⊆ T) :
    manifoldDimH I S ≤ manifoldDimH I T :=
  iSup_mono fun _ ↦ dimH_mono (image_mono (inter_subset_inter_left _ hST))

/-- The chartwise Hausdorff dimension of a binary union is the maximum of the dimensions. -/
theorem manifoldDimH_union (I : ModelWithCorners ℝ E H) (S T : Set M) :
    manifoldDimH I (S ∪ T) = manifoldDimH I S ⊔ manifoldDimH I T := by
  simp only [manifoldDimH_def, union_inter_distrib_right, image_union, dimH_union, iSup_sup_eq]

/-- The chartwise Hausdorff dimension of a countable union is the supremum of the dimensions. -/
theorem manifoldDimH_iUnion {ι : Sort*} [Countable ι] (I : ModelWithCorners ℝ E H)
    (S : ι → Set M) :
    manifoldDimH I (⋃ i, S i) = ⨆ i, manifoldDimH I (S i) := by
  simp only [manifoldDimH_def, iUnion_inter, image_iUnion, dimH_iUnion]
  exact iSup_comm

/-- The chartwise Hausdorff dimension of a union indexed by a countable set is the supremum of
the dimensions. -/
theorem manifoldDimH_biUnion {ι : Type*} {t : Set ι} (ht : t.Countable)
    (I : ModelWithCorners ℝ E H) (S : ι → Set M) :
    manifoldDimH I (⋃ i ∈ t, S i) = ⨆ i ∈ t, manifoldDimH I (S i) := by
  have := ht.to_subtype
  rw [biUnion_eq_iUnion, manifoldDimH_iUnion, iSup_subtype']

/-- On a normed space modeled on itself, `Manifold.manifoldDimH` equals the ordinary Hausdorff
dimension `dimH`. -/
@[simp]
theorem manifoldDimH_modelSpace (S : Set E) :
    manifoldDimH 𝓘(ℝ, E) S = dimH S := by
  simp [manifoldDimH_def]

/-- On a manifold modeled on a finite-dimensional real space `E`, every subset has chartwise
Hausdorff dimension at most `finrank ℝ E`. -/
theorem manifoldDimH_le_finrank [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) (S : Set M) :
    manifoldDimH I S ≤ Module.finrank ℝ E := by
  refine iSup_le fun x ↦ (dimH_mono (subset_univ _)).trans_eq ?_
  exact Real.dimH_of_nonempty_interior (by simp)

/-- If `S` has chartwise `s`-dimensional Hausdorff measure zero (for `s : ℝ≥0`), then its
chartwise Hausdorff dimension is at most `s`. -/
theorem manifoldDimH_le_of_isChartHausdorffMeasureZero [MeasurableSpace E] [BorelSpace E]
    {s : ℝ≥0} {S : Set M} (hS : IsChartHausdorffMeasureZero I s S) :
    manifoldDimH I S ≤ s := by
  refine iSup_le fun x ↦ dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [hS.chartwise x]
  exact ENNReal.zero_ne_top

/-- Real-exponent form of `Manifold.manifoldDimH_le_of_isChartHausdorffMeasureZero`. -/
theorem manifoldDimH_le_ofReal_of_isChartHausdorffMeasureZero [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 ≤ s) {S : Set M} (hS : IsChartHausdorffMeasureZero I s S) :
    manifoldDimH I S ≤ ENNReal.ofReal s := by
  rw [ENNReal.ofReal_eq_coe_nnreal hs]
  exact manifoldDimH_le_of_isChartHausdorffMeasureZero (s := ⟨s, hs⟩) hS

/-- If the chartwise Hausdorff dimension of `S` is strictly less than `s : ℝ≥0`, then `S` has
chartwise `s`-dimensional Hausdorff measure zero. -/
theorem isChartHausdorffMeasureZero_of_manifoldDimH_lt [MeasurableSpace E] [BorelSpace E]
    {s : ℝ≥0} {S : Set M} (hS : manifoldDimH I S < s) :
    IsChartHausdorffMeasureZero I s S := by
  rw [manifoldDimH_def] at hS
  intro x
  exact hausdorffMeasure_of_dimH_lt ((le_iSup (fun y : M ↦
    dimH (extChartAt I y '' (S ∩ (extChartAt I y).source))) x).trans_lt hS)

/-- Real-exponent form of `Manifold.isChartHausdorffMeasureZero_of_manifoldDimH_lt`. -/
theorem isChartHausdorffMeasureZero_of_manifoldDimH_lt_ofReal [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {S : Set M} (hS : manifoldDimH I S < ENNReal.ofReal s) :
    IsChartHausdorffMeasureZero I s S := by
  have hs0 : 0 < s := by
    by_contra h
    push Not at h
    rw [ENNReal.ofReal_of_nonpos h] at hS
    exact not_lt_zero hS
  rw [ENNReal.ofReal_eq_coe_nnreal hs0.le] at hS
  exact isChartHausdorffMeasureZero_of_manifoldDimH_lt (s := ⟨s, hs0.le⟩) hS

end DimH

end Basic

/-! ### Preservation under `C¹` maps -/

section C1Image

/-- A `C¹` map on an open subset `U` of a second-countable real normed space `E` into a real
normed space `F` sends every `μH[s]`-null subset of `U` to a `μH[s]`-null set in `F`. -/
theorem hausdorffMeasure_image_eq_zero_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {U A : Set E} {f : E → F} {s : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hAU : A ⊆ U) (hA : μH[s] A = 0) :
    μH[s] (f '' A) = 0 := by
  rcases le_or_gt 0 s with hs | hs
  · have hloc : ∀ x : U, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x.val, LipschitzOnWith K f t :=
      fun x ↦ (hf.contDiffAt (hU.mem_nhds x.property)).exists_lipschitzOnWith
    choose K t ht hlip using hloc
    obtain ⟨c, hcc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : U ↦ interior (t x)) fun _ ↦ isOpen_interior
    have hUsub : U ⊆ ⋃ x ∈ c, interior (t x) := by
      rw [hcov]
      intro y hy
      exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (ht ⟨y, hy⟩)⟩
    have hAeq : A = ⋃ x ∈ c, A ∩ interior (t x) := by
      rw [← inter_iUnion₂, eq_comm, inter_eq_left]
      exact hAU.trans hUsub
    rw [hAeq, image_iUnion₂, biUnion_eq_iUnion]
    have := hcc.to_subtype
    refine measure_iUnion_null fun x ↦ ?_
    have hsub : LipschitzOnWith (K x.val) f (A ∩ interior (t x.val)) :=
      (hlip x.val).mono (inter_subset_right.trans interior_subset)
    have hle := hsub.hausdorffMeasure_image_le hs
    have hA0 : μH[s] (A ∩ interior (t x.val)) = 0 := measure_mono_null inter_subset_left hA
    rw [hA0, mul_zero] at hle
    exact nonpos_iff_eq_zero.1 hle
  · have hA0 : μH[0] A = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.hausdorffMeasure_mono hs.le A).trans_eq hA)
    rw [TauCeti.hausdorffMeasure_zero_eq_count] at hA0
    have hAempty : A = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      have hle : (1 : ℝ≥0∞) ≤ Measure.count A := by
        simpa only [Measure.count_singleton] using
          measure_mono (μ := Measure.count) (singleton_subset_iff.2 hx)
      rw [hA0] at hle
      exact not_le_of_gt zero_lt_one hle
    rw [hAempty, image_empty, measure_empty]

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Chartwise Hausdorff measure zero of an image `f '' S` under a map from a Lindelöf manifold can
be checked in every pair of extended charts. -/
theorem isChartHausdorffMeasureZero_image_of_forall_extChartAt [LindelofSpace M]
    {f : M → N} {s : ℝ} {S : Set M}
    (h : ∀ (x₀ : M) (y₀ : N),
      μH[s] ((extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) ''
        (extChartAt I x₀ '' (S ∩ (chartAt H x₀).source ∩ f ⁻¹' (chartAt H' y₀).source))) = 0) :
    IsChartHausdorffMeasureZero J s (f '' S) := by
  obtain ⟨t, htc, -, hcover⟩ := isLindelof_univ.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x _ ↦ chart_source_mem_nhds H x
  have hSt : S = ⋃ x ∈ t, S ∩ (chartAt H x).source := by
    rw [← inter_iUnion₂, eq_comm, inter_eq_left]
    exact (subset_univ S).trans hcover
  rw [hSt, image_iUnion₂]
  refine IsChartHausdorffMeasureZero.biUnion htc fun x₀ _ y₀ ↦ ?_
  convert h x₀ y₀ using 2
  rw [extChartAt_source, ← image_inter_preimage, image_image, image_image]
  refine image_congr fun x hx ↦ ?_
  have hx' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx.1.2
  simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx']

/-- A `C¹` map from a Lindelöf boundaryless manifold modeled on a second-countable real normed
space preserves chartwise `s`-dimensional Hausdorff measure zero. -/
theorem IsChartHausdorffMeasureZero.image_of_contMDiff
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [LindelofSpace M] [I.Boundaryless] [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {s : ℝ} {S : Set M}
    (hf : ContMDiff I J 1 f) (hS : IsChartHausdorffMeasureZero I s S) :
    IsChartHausdorffMeasureZero J s (f '' S) := by
  refine isChartHausdorffMeasureZero_image_of_forall_extChartAt (I := I) fun x₀ y₀ ↦ ?_
  let U : Set E :=
    (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (chartAt H' y₀).source)
  have hU_open : IsOpen U := by
    have ht : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
    have hcont : ContinuousOn (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
      hf.continuous.comp_continuousOn (continuousOn_extChartAt_symm x₀)
    simpa only [U, Set.preimage_comp] using
      hcont.isOpen_inter_preimage ht (chartAt H' y₀).open_source
  have hcd : ContDiffOn ℝ 1 (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) U := by
    have h1 := hf.contMDiffOn (s := (chartAt H x₀).source ∩ f ⁻¹' (chartAt H' y₀).source)
    have h2 : ContMDiffOn I 𝓘(ℝ, E') 1 (extChartAt J y₀ ∘ f)
        ((chartAt H x₀).source ∩ f ⁻¹' (chartAt H' y₀).source) :=
      (contMDiffOn_extChartAt (I := J) (x := y₀)).comp h1 (fun _ hz ↦ hz.2)
    have h3 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) U := by
      refine h2.comp ((contMDiffOn_extChartAt_symm (I := I) (x := x₀)).mono inter_subset_left) ?_
      intro z hz
      exact ⟨by
        have := (extChartAt I x₀).map_target hz.1
        rwa [extChartAt_source] at this, hz.2⟩
    exact h3.contDiffOn
  have hAU : extChartAt I x₀ '' (S ∩ (chartAt H x₀).source ∩ f ⁻¹' (chartAt H' y₀).source) ⊆ U := by
    rintro _ ⟨z, ⟨⟨-, hz1⟩, hz2⟩, rfl⟩
    have hz1' : z ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    refine ⟨(extChartAt I x₀).map_source hz1', ?_⟩
    simpa only [mem_preimage, (extChartAt I x₀).left_inv hz1'] using hz2
  have hA0 : μH[s] (extChartAt I x₀ ''
      (S ∩ (chartAt H x₀).source ∩ f ⁻¹' (chartAt H' y₀).source)) = 0 := by
    refine measure_mono_null (image_mono ?_) (hS.chartwise x₀)
    rintro z ⟨⟨hzS, hz1⟩, -⟩
    exact ⟨hzS, by rwa [extChartAt_source]⟩
  exact hausdorffMeasure_image_eq_zero_of_contDiffOn hU_open hcd hAU hA0

/-- A `C¹` map from a Lindelöf boundaryless manifold modeled on a second-countable real normed
space does not increase `Manifold.manifoldDimH`. -/
theorem manifoldDimH_image_le_of_contMDiff
    [SecondCountableTopology E] [LindelofSpace M] [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold J 1 N] {f : M → N} (hf : ContMDiff I J 1 f) (S : Set M) :
    manifoldDimH J (f '' S) ≤ manifoldDimH I S := by
  borelize E
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨d, hSd, hdb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
  have h0 : IsChartHausdorffMeasureZero I d S :=
    isChartHausdorffMeasureZero_of_manifoldDimH_lt hSd
  have hf0 : IsChartHausdorffMeasureZero J d (f '' S) := h0.image_of_contMDiff hf
  exact (manifoldDimH_le_of_isChartHausdorffMeasureZero hf0).trans_lt hdb

end C1Image

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness: `{0} ⊆ ℝ` has chartwise `1`-dimensional Hausdorff measure zero. -/
theorem isChartHausdorffMeasureZero_singleton_real :
    IsChartHausdorffMeasureZero 𝓘(ℝ) 1 ({0} : Set ℝ) := by
  rw [isChartHausdorffMeasureZero_modelSpace_iff, MeasureTheory.hausdorffMeasure_real]
  simp

/-- Negative witness: `[0, 1] ⊆ ℝ` does not have chartwise `1`-dimensional Hausdorff measure
zero. -/
theorem not_isChartHausdorffMeasureZero_Icc_real :
    ¬ IsChartHausdorffMeasureZero 𝓘(ℝ) 1 (Set.Icc (0 : ℝ) 1) := by
  rw [isChartHausdorffMeasureZero_modelSpace_iff, MeasureTheory.hausdorffMeasure_real]
  simp

/-- Negative witness at scale `0`: `{0} ⊆ ℝ` does not have chartwise `0`-dimensional Hausdorff
measure zero. -/
theorem not_isChartHausdorffMeasureZero_zero_singleton_real :
    ¬ IsChartHausdorffMeasureZero 𝓘(ℝ) 0 ({0} : Set ℝ) := by
  rw [isChartHausdorffMeasureZero_zero_iff]
  exact (Set.singleton_nonempty 0).ne_empty

/-- The chartwise Hausdorff dimension of `{0} ⊆ ℝ` is `0`. -/
theorem manifoldDimH_singleton_real :
    manifoldDimH 𝓘(ℝ) ({0} : Set ℝ) = 0 := by
  rw [manifoldDimH_modelSpace, dimH_singleton]

/-- The chartwise Hausdorff dimension of `[0, 1] ⊆ ℝ` is `1`. -/
theorem manifoldDimH_Icc_real :
    manifoldDimH 𝓘(ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [manifoldDimH_modelSpace, Real.dimH_of_nonempty_interior (by simp [interior_Icc])]
  simp

end Witnesses

end Manifold
