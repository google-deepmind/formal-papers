module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Federer's Projection Theorem for $1$-Rectifiable Sets

This module establishes Federer's projection inequality and supporting fiber-multiplicity and
Borel bi-Lipschitz patch infrastructure for countably $1$-rectifiable subsets of
finite-dimensional real inner product spaces:

1. **Orthogonal coordinate projections and fiber multiplicity integrals**:
   `MeasureTheory.basisCoordProj` defines the `j`-th orthogonal coordinate projection
   `x ↦ ⟪b j, x⟫` associated with an orthonormal basis `b : OrthonormalBasis (Fin d) ℝ V`, with
   unfolding (`MeasureTheory.basisCoordProj_def`), evaluation
   (`MeasureTheory.basisCoordProj_apply`), and `1`-Lipschitz
   (`MeasureTheory.lipschitzWith_basisCoordProj`) APIs.
   `MeasureTheory.fiberMultiplicityIntegral` defines
   `∫⁻ y, μH[0] (π ⁻¹' {y} ∩ E) ∂μH[1]`, with unfolding
   (`MeasureTheory.fiberMultiplicityIntegral_def`) and restriction to the image
   (`MeasureTheory.setLIntegral_image_fiberMultiplicity_eq`).
2. **Borel bi-Lipschitz patch decomposition and 1D area formulas**:
   `MeasureTheory.exists_borel_bilipschitz_patch_partition` decomposes any Borel countably
   `1`-rectifiable set `E` into pairwise disjoint Borel subsets `T n ⊆ E` parameterized by global
   Lipschitz maps `γ n : ℝ → V` injective on Borel domains `B n : Set ℝ` with `γ n '' B n = T n`
   and `μH[1] (E \ ⋃ n, T n) = 0`.
   `MeasureTheory.hausdorffMeasure_one_eq_tsum_of_patch_partition`,
   `MeasureTheory.fiberMultiplicityIntegral_basisCoordProj_eq_tsum_of_patch_partition`, and
   `MeasureTheory.exists_borel_patch_area_formulas` express `μH[1] E` and
   `fiberMultiplicityIntegral (basisCoordProj b j) E` as countable sums of `1`-dimensional Lebesgue
   integrals of `‖fderiv ℝ (γ n) t 1‖` and `|⟪b j, fderiv ℝ (γ n) t 1⟫|`.
3. **Federer's projection theorem and linear-projection positivity**:
   `MeasureTheory.federer_projection_inequality_fiberMultiplicity`,
   `MeasureTheory.federer_projection_inequality`,
   `MeasureTheory.toReal_federer_projection_inequality`, and
   `MeasureTheory.exists_constants_federer_projection_inequality` establish the two-sided bound
   comparing `μH[1] E` with the Euclidean $\ell^2$ and $\ell^1$ norms of the fiber-multiplicity
   integrals across an orthonormal basis.
   `MeasureTheory.countablyRectifiable_one_image_of_lipschitzOnWith` and
   `MeasureTheory.exists_continuousLinearMap_image_hausdorffMeasure_one_pos` deduce that any family
   of `d` continuous linear functionals with trivial joint kernel maps a Borel countably
   `1`-rectifiable set of positive `μH[1]` measure to at least one image of positive `μH[1]`
   measure, accompanied by the unit-segment witness
   `MeasureTheory.exists_countablyRectifiable_one_pos_lt_top_euclideanSpace_fin_two`.

## Main declarations

- `MeasureTheory.basisCoordProj`, `MeasureTheory.basisCoordProj_def`,
  `MeasureTheory.basisCoordProj_apply`, `MeasureTheory.lipschitzWith_basisCoordProj`
- `MeasureTheory.fiberMultiplicityIntegral`, `MeasureTheory.fiberMultiplicityIntegral_def`,
  `MeasureTheory.setLIntegral_image_fiberMultiplicity_eq`
- `MeasureTheory.exists_borel_bilipschitz_patch_partition`,
  `MeasureTheory.hausdorffMeasure_one_eq_tsum_of_patch_partition`,
  `MeasureTheory.fiberMultiplicityIntegral_basisCoordProj_eq_tsum_of_patch_partition`,
  `MeasureTheory.exists_borel_patch_area_formulas`
- `MeasureTheory.federer_projection_inequality_fiberMultiplicity`,
  `MeasureTheory.federer_projection_inequality`,
  `MeasureTheory.toReal_federer_projection_inequality`,
  `MeasureTheory.exists_constants_federer_projection_inequality`
- `MeasureTheory.countablyRectifiable_one_image_of_lipschitzOnWith`,
  `MeasureTheory.exists_continuousLinearMap_image_hausdorffMeasure_one_pos`,
  `MeasureTheory.exists_countablyRectifiable_one_pos_lt_top_euclideanSpace_fin_two`

## Source correspondence

- H. Federer, *Geometric Measure Theory*, Springer, 1969, §3.2.27.

## References

* Rosemarie Bongers, Paige Bright, Caleb Marshall, Krystal Taylor, *Applications of Nonlinear
  Projections to Rectifiable 1-sets*, arXiv:2608.10253 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Module Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Orthogonal Coordinate Projections and Fiber Multiplicity Integrals -/

section CoordProj

/-- The `j`-th orthogonal coordinate projection `x ↦ ⟪b j, x⟫` associated with an orthonormal
basis `b : OrthonormalBasis (Fin d) ℝ V`. -/
noncomputable def basisCoordProj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (j : Fin d) : V →L[ℝ] ℝ :=
  innerSL ℝ (b j)

/-- Unfolding lemma for `MeasureTheory.basisCoordProj`. -/
theorem basisCoordProj_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ V) (j : Fin d) :
    basisCoordProj b j = innerSL ℝ (b j) :=
  rfl

/-- Evaluation of `MeasureTheory.basisCoordProj` as an inner product. -/
@[simp]
theorem basisCoordProj_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ V) (j : Fin d) (x : V) :
    basisCoordProj b j x = ⟪b j, x⟫ :=
  rfl

/-- Every coordinate projection associated with an orthonormal basis is `1`-Lipschitz. -/
theorem lipschitzWith_basisCoordProj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (j : Fin d) :
    LipschitzWith 1 (basisCoordProj b j) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [NNReal.coe_one, one_mul, basisCoordProj_apply, basisCoordProj_apply, ← inner_sub_right,
    Real.norm_eq_abs]
  calc
    |⟪b j, x - y⟫| ≤ ‖b j‖ * ‖x - y‖ := abs_real_inner_le_norm (b j) (x - y)
    _ = ‖x - y‖ := by rw [b.orthonormal.norm_eq_one, one_mul]

end CoordProj

section FiberMultiplicity

/-- The fiber multiplicity integral `∫⁻ y, μH[0] (π ⁻¹' {y} ∩ E) ∂μH[1]` of a map `π : V → ℝ`
over a set `E : Set V`. -/
noncomputable def fiberMultiplicityIntegral {V : Type*} [EMetricSpace V] [MeasurableSpace V]
    [BorelSpace V] (π : V → ℝ) (E : Set V) : ℝ≥0∞ :=
  ∫⁻ y, μH[0] (π ⁻¹' {y} ∩ E) ∂μH[1]

/-- Unfolding lemma for `MeasureTheory.fiberMultiplicityIntegral`. -/
theorem fiberMultiplicityIntegral_def {V : Type*} [EMetricSpace V] [MeasurableSpace V]
    [BorelSpace V] (π : V → ℝ) (E : Set V) :
    fiberMultiplicityIntegral π E = ∫⁻ y, μH[0] (π ⁻¹' {y} ∩ E) ∂μH[1] :=
  rfl

/-- Restricting the fiber multiplicity integral of `π : V → ℝ` over `E` to `π '' E` leaves the
integral unchanged, since fibers outside `π '' E` are empty. -/
theorem setLIntegral_image_fiberMultiplicity_eq {V : Type*} [EMetricSpace V] [MeasurableSpace V]
    [BorelSpace V] (π : V → ℝ) (E : Set V) :
    ∫⁻ y in π '' E, μH[0] (π ⁻¹' {y} ∩ E) ∂μH[1] = fiberMultiplicityIntegral π E := by
  rw [fiberMultiplicityIntegral_def]
  refine setLIntegral_eq_of_support_subset fun y hy ↦ ?_
  by_contra hy_mem
  have hempty : π ⁻¹' {y} ∩ E = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ hy_mem ⟨x, hx.2, hx.1⟩
  exact hy (by simp [hempty])

end FiberMultiplicity

/-! ### Borel Bi-Lipschitz Patch Decomposition and 1D Area Formulas -/

section PatchDecomposition

/-- Any Borel countably `1`-rectifiable subset `E` of a finite-dimensional real inner product space
admits a decomposition into pairwise disjoint Borel subsets `T n ⊆ E` parameterized by global
Lipschitz maps `γ n : ℝ → V` injective on Borel domains `B n : Set ℝ` with `γ n '' B n = T n`,
leaving a `μH[1]`-null remainder `E \ ⋃ n, T n`. -/
theorem exists_borel_bilipschitz_patch_partition {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {E : Set V} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) :
    ∃ (T : ℕ → Set V) (γ : ℕ → ℝ → V) (B : ℕ → Set ℝ) (K : ℕ → ℝ≥0),
      (∀ n, MeasurableSet (T n)) ∧
      Pairwise (Disjoint on T) ∧
      (∀ n, T n ⊆ E) ∧
      (∀ n, LipschitzWith (K n) (γ n)) ∧
      (∀ n, MeasurableSet (B n)) ∧
      (∀ n, InjOn (γ n) (B n)) ∧
      (∀ n, γ n '' B n = T n) ∧
      μH[1] (E \ ⋃ n, T n) = 0 := by
  classical
  obtain ⟨A, f, hAm, hf, hnull⟩ := hEr.exists_bilipschitz_cover
  choose K L hLip hAnti using hf
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let γ : ℕ → ℝ → V := fun n ↦ f n ∘ e.symm
  have hγLip : ∀ n, LipschitzWith (K n) (γ n) := fun n ↦ by
    simpa only [mul_one] using (hLip n).comp e.symm.lipschitzWith
  let A' : ℕ → Set ℝ := fun n ↦ e.symm ⁻¹' A n ∩ γ n ⁻¹' E
  have hA'm : ∀ n, MeasurableSet (A' n) := fun n ↦
    (e.symm.continuous.measurable (hAm n)).inter ((hγLip n).continuous.measurable hEm)
  have hA'inj : ∀ n, InjOn (γ n) (A' n) := by
    intro n t₁ ht₁ t₂ ht₂ hEq
    have hSub : (⟨e.symm t₁, ht₁.1⟩ : A n) = ⟨e.symm t₂, ht₂.1⟩ :=
      (hAnti n).injective hEq
    exact e.symm.injective (congrArg Subtype.val hSub)
  let S : ℕ → Set V := fun n ↦ γ n '' A' n
  have hSm : ∀ n, MeasurableSet (S n) := fun n ↦
    (hA'm n).image_of_continuousOn_injOn (hγLip n).continuous.continuousOn (hA'inj n)
  have hSE : ∀ n, S n ⊆ E := by
    rintro n _ ⟨t, ht, rfl⟩
    exact ht.2
  have hSiUnion : ⋃ n, S n = E ∩ ⋃ n, f n '' A n := by
    ext x
    simp only [S, A', γ, mem_iUnion, mem_image, mem_inter_iff, mem_preimage, Function.comp_apply]
    constructor
    · rintro ⟨n, t, ⟨htA, hxE⟩, rfl⟩
      exact ⟨hxE, n, e.symm t, htA, rfl⟩
    · rintro ⟨hxE, n, u, huA, rfl⟩
      refine ⟨n, e u, ⟨?_, ?_⟩, ?_⟩
      · simpa only [LinearIsometryEquiv.symm_apply_apply] using huA
      · simpa only [LinearIsometryEquiv.symm_apply_apply] using hxE
      · simp only [LinearIsometryEquiv.symm_apply_apply]
  let T : ℕ → Set V := disjointed S
  have hTm : ∀ n, MeasurableSet (T n) := MeasurableSet.disjointed hSm
  have hTdisj : Pairwise (Disjoint on T) := disjoint_disjointed S
  have hTS : ∀ n, T n ⊆ S n := disjointed_subset S
  have hTE : ∀ n, T n ⊆ E := fun n ↦ (hTS n).trans (hSE n)
  let B : ℕ → Set ℝ := fun n ↦ A' n ∩ γ n ⁻¹' T n
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦
    (hA'm n).inter ((hγLip n).continuous.measurable (hTm n))
  have hBinj : ∀ n, InjOn (γ n) (B n) := fun n ↦ (hA'inj n).mono inter_subset_left
  have hBim : ∀ n, γ n '' B n = T n := fun n ↦ by
    rw [image_inter_preimage, inter_eq_right.2 (hTS n)]
  have hTnull : μH[1] (E \ ⋃ n, T n) = 0 := by
    rw [← Measure.euclideanHausdorffMeasure_one]
    have hSub : E \ ⋃ n, T n ⊆ E \ ⋃ n, f n '' A n := by
      rw [iUnion_disjointed, hSiUnion]
      intro x hx
      exact ⟨hx.1, fun hU ↦ hx.2 ⟨hx.1, hU⟩⟩
    exact measure_mono_null hSub hnull
  exact ⟨T, γ, B, K, hTm, hTdisj, hTE, hγLip, hBm, hBinj, hBim, hTnull⟩

/-- Given a Borel bi-Lipschitz patch decomposition of `E`, the `1`-dimensional Hausdorff measure
of `E` equals the sum over patches of the Lebesgue integrals of `‖fderiv ℝ (γ n) t 1‖`. -/
theorem hausdorffMeasure_one_eq_tsum_of_patch_partition {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {E : Set V} (hEm : MeasurableSet E) {T : ℕ → Set V} {γ : ℕ → ℝ → V} {B : ℕ → Set ℝ}
    {K : ℕ → ℝ≥0} (hTm : ∀ n, MeasurableSet (T n)) (hTdisj : Pairwise (Disjoint on T))
    (hTE : ∀ n, T n ⊆ E) (hγLip : ∀ n, LipschitzWith (K n) (γ n))
    (hBm : ∀ n, MeasurableSet (B n)) (hBinj : ∀ n, InjOn (γ n) (B n))
    (hBim : ∀ n, γ n '' B n = T n) (hTnull : μH[1] (E \ ⋃ n, T n) = 0) :
    μH[1] E = ∑' n, ∫⁻ t in B n, ENNReal.ofReal ‖fderiv ℝ (γ n) t 1‖ := by
  have hUnion : E = (⋃ n, T n) ∪ (E \ ⋃ n, T n) :=
    (union_sdiff_cancel (iUnion_subset hTE)).symm
  have hEeq : μH[1] E = ∑' n, μH[1] (T n) := by
    rw [hUnion, measure_union disjoint_sdiff_self_right (hEm.diff (MeasurableSet.iUnion hTm)),
      hTnull, add_zero, measure_iUnion hTdisj hTm]
  rw [hEeq]
  refine tsum_congr fun n ↦ ?_
  rw [← hBim n, ← Measure.euclideanHausdorffMeasure_one]
  have hArea := (hγLip n).lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (hBm n) (hBinj n)
  rw [Module.finrank_self] at hArea
  rw [← hArea]
  refine setLIntegral_congr_fun (hBm n) fun t _ ↦ ?_
  rw [LinearMap.normDet_eq_norm_apply_one]
  rfl

/-- Given a Borel bi-Lipschitz patch decomposition of `E` and an orthonormal basis `b`, the fiber
multiplicity integral of `basisCoordProj b j` over `E` equals the sum over patches of the Lebesgue
integrals of `|⟪b j, fderiv ℝ (γ n) t 1⟫|`. -/
theorem fiberMultiplicityIntegral_basisCoordProj_eq_tsum_of_patch_partition {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (j : Fin d)
    {E : Set V} (hEm : MeasurableSet E) {T : ℕ → Set V} {γ : ℕ → ℝ → V} {B : ℕ → Set ℝ}
    {K : ℕ → ℝ≥0} (hTm : ∀ n, MeasurableSet (T n)) (hTdisj : Pairwise (Disjoint on T))
    (hTE : ∀ n, T n ⊆ E) (hγLip : ∀ n, LipschitzWith (K n) (γ n))
    (hBm : ∀ n, MeasurableSet (B n)) (hBinj : ∀ n, InjOn (γ n) (B n))
    (hBim : ∀ n, γ n '' B n = T n) (hTnull : μH[1] (E \ ⋃ n, T n) = 0) :
    fiberMultiplicityIntegral (basisCoordProj b j) E =
      ∑' n, ∫⁻ t in B n, ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫| := by
  let π := basisCoordProj b j
  let R := E \ ⋃ n, T n
  have hRm : MeasurableSet R := hEm.diff (MeasurableSet.iUnion hTm)
  have hUnion : E = (⋃ n, T n) ∪ R := (union_sdiff_cancel (iUnion_subset hTE)).symm
  have hFiberSplit (y : ℝ) :
      μH[0] (π ⁻¹' {y} ∩ E) = (∑' n, μH[0] (π ⁻¹' {y} ∩ T n)) + μH[0] (π ⁻¹' {y} ∩ R) := by
    have hPreMeas : MeasurableSet (π ⁻¹' {y}) :=
      (measurableSet_singleton y).preimage π.continuous.measurable
    have hEq : π ⁻¹' {y} ∩ E = (⋃ n, π ⁻¹' {y} ∩ T n) ∪ (π ⁻¹' {y} ∩ R) := by
      rw [hUnion, inter_union_distrib_left, inter_iUnion]
    have hDisjT : Pairwise (Disjoint on fun n ↦ π ⁻¹' {y} ∩ T n) :=
      fun m n hmn ↦ (hTdisj hmn).mono inter_subset_right inter_subset_right
    have hDisjR : Disjoint (⋃ n, π ⁻¹' {y} ∩ T n) (π ⁻¹' {y} ∩ R) := by
      rw [← inter_iUnion]
      exact disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
    rw [hEq, measure_union hDisjR (hPreMeas.inter hRm),
      measure_iUnion hDisjT fun n ↦ hPreMeas.inter (hTm n)]
  have hRnull_ae : ∀ᵐ y ∂μH[1], μH[0] (π ⁻¹' {y} ∩ R) = 0 := by
    have hRnull1 : μHE[finrank ℝ ℝ + 0] R = 0 := by
      simpa only [finrank_self, add_zero, Measure.euclideanHausdorffMeasure_one] using hTnull
    have hae := (lipschitzWith_basisCoordProj b j).lipschitzOnWith
      |>.ae_euclideanHausdorffMeasure_inter_preimage_eq_zero (volume : Measure ℝ) hRnull1
    rw [← hausdorffMeasure_real] at hae
    filter_upwards [hae] with y hy
    rw [Measure.euclideanHausdorffMeasure_eq_zero_iff, Nat.cast_zero] at hy
    rw [inter_comm]
    exact hy
  have hFiberAE : (fun y ↦ μH[0] (π ⁻¹' {y} ∩ E)) =ᵐ[μH[1]]
      fun y ↦ ∑' n, μH[0] (π ⁻¹' {y} ∩ T n) := by
    filter_upwards [hRnull_ae] with y hy
    rw [hFiberSplit y, hy, add_zero]
  have hEncardEq (n : ℕ) (y : ℝ) :
      μH[0] (π ⁻¹' {y} ∩ T n) = ((B n ∩ (π ∘ γ n) ⁻¹' {y}).encard : ℝ≥0∞) := by
    have hMeas : MeasurableSet (π ⁻¹' {y} ∩ T n) :=
      ((measurableSet_singleton y).preimage π.continuous.measurable).inter (hTm n)
    rw [TauCeti.hausdorffMeasure_zero_eq_count, Measure.count_apply hMeas]
    congr 1
    have hIm : γ n '' (B n ∩ (π ∘ γ n) ⁻¹' {y}) = π ⁻¹' {y} ∩ T n := by
      rw [preimage_comp, image_inter_preimage, hBim n, inter_comm]
    rw [← hIm, ((hBinj n).mono inter_subset_left).encard_image]
  have hAEMeas (n : ℕ) : AEMeasurable (fun y ↦ μH[0] (π ⁻¹' {y} ∩ T n)) μH[1] := by
    have hbase := ((lipschitzWith_basisCoordProj b j).comp (hγLip n)).aemeasurable_tsum_fiber
      (hBm n).nullMeasurableSet (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) measurable_const
    rw [Module.finrank_self, Measure.euclideanHausdorffMeasure_one] at hbase
    convert hbase using 1
    ext y
    rw [hEncardEq n y, ENNReal.tsum_set_one]
  rw [fiberMultiplicityIntegral_def, lintegral_congr_ae hFiberAE, lintegral_tsum hAEMeas]
  refine tsum_congr fun n ↦ ?_
  simp_rw [hEncardEq n]
  have hMult := ((lipschitzWith_basisCoordProj b j).comp (hγLip n))
    |>.lintegral_normDet_fderiv_eq_lintegral_encard (hBm n).nullMeasurableSet
  rw [Module.finrank_self, Measure.euclideanHausdorffMeasure_one] at hMult
  rw [← hMult]
  refine setLIntegral_congr_fun_ae (hBm n) ?_
  filter_upwards [(hγLip n).ae_differentiableAt] with t ht _
  have hcomp : fderiv ℝ (π ∘ γ n) t = π.comp (fderiv ℝ (γ n) t) :=
    (π.hasFDerivAt.comp t ht.hasFDerivAt).fderiv
  rw [LinearMap.normDet_eq_norm_apply_one]
  change ENNReal.ofReal ‖fderiv ℝ (π ∘ γ n) t 1‖ =
    ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫|
  rw [hcomp, ContinuousLinearMap.comp_apply, Real.norm_eq_abs]
  rfl

/-- Simultaneous `1`-dimensional area formulas on Borel bi-Lipschitz patches for `μH[1] E` and
all coordinate projection fiber multiplicity integrals. -/
theorem exists_borel_patch_area_formulas {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {E : Set V} (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) :
    ∃ (γ : ℕ → ℝ → V) (B : ℕ → Set ℝ) (K : ℕ → ℝ≥0),
      (∀ n, LipschitzWith (K n) (γ n)) ∧
      (∀ n, MeasurableSet (B n)) ∧
      (∀ n, InjOn (γ n) (B n)) ∧
      μH[1] E = ∑' n, ∫⁻ t in B n, ENNReal.ofReal ‖fderiv ℝ (γ n) t 1‖ ∧
      ∀ {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (j : Fin d),
        fiberMultiplicityIntegral (basisCoordProj b j) E =
          ∑' n, ∫⁻ t in B n, ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫| := by
  obtain ⟨T, γ, B, K, hTm, hTdisj, hTE, hγLip, hBm, hBinj, hBim, hTnull⟩ :=
    exists_borel_bilipschitz_patch_partition hEm hEr
  refine ⟨γ, B, K, hγLip, hBm, hBinj, ?_, fun b j ↦ ?_⟩
  · exact hausdorffMeasure_one_eq_tsum_of_patch_partition hEm hTm hTdisj hTE hγLip hBm hBinj hBim
      hTnull
  · exact fiberMultiplicityIntegral_basisCoordProj_eq_tsum_of_patch_partition b j hEm hTm hTdisj
      hTE hγLip hBm hBinj hBim hTnull

end PatchDecomposition

/-! ### Federer's Projection Inequality and Linear-Projection Positivity -/

section MainTheorems

private lemma norm_le_sum_abs_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) (v : V) :
    ‖v‖ ≤ ∑ j : Fin d, |⟪b j, v⟫| := by
  calc
    ‖v‖ = ‖∑ j : Fin d, ⟪b j, v⟫ • b j‖ := by rw [b.sum_repr']
    _ ≤ ∑ j : Fin d, ‖⟪b j, v⟫ • b j‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, |⟪b j, v⟫| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one, mul_one]

private lemma sum_abs_mul_abs_inner_le_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V)
    {c : Fin d → ℝ} (hc : ∑ j : Fin d, c j ^ 2 ≤ 1) (v : V) :
    ∑ j : Fin d, |c j| * |⟪b j, v⟫| ≤ ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |c j|) (fun j ↦ |⟪b j, v⟫|)
  simp_rw [sq_abs, b.sum_sq_inner_right v] at hcs
  have hprod : (∑ j : Fin d, |c j| * |⟪b j, v⟫|) ^ 2 ≤ ‖v‖ ^ 2 :=
    hcs.trans (mul_le_of_le_one_left (sq_nonneg _) hc)
  exact le_of_sq_le_sq hprod (norm_nonneg v)

private lemma measurable_ofReal_abs_inner_fderiv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (γ : ℝ → V) (w : V) :
    Measurable fun t : ℝ ↦ ENNReal.ofReal |⟪w, fderiv ℝ γ t 1⟫| := by
  have hf1 : Measurable fun t : ℝ ↦ fderiv ℝ γ t 1 :=
    (ContinuousLinearMap.apply ℝ V (1 : ℝ)).continuous.measurable.comp (measurable_fderiv ℝ γ)
  have hinner : Measurable fun t : ℝ ↦ ⟪w, fderiv ℝ γ t 1⟫ :=
    (innerSL ℝ w).continuous.measurable.comp hf1
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hinner)

private lemma tsum_sum_ennreal {ι : Type*} [Fintype ι] (f : ℕ → ι → ℝ≥0∞) :
    (∑' n, ∑ j : ι, f n j) = ∑ j : ι, ∑' n, f n j := by
  trans ∑' n, ∑' j : ι, f n j
  · congr 1
    ext n
    exact (tsum_fintype (f n)).symm
  · exact _root_.tsum_comm.trans (tsum_fintype _)

/-- **Federer's projection inequality** (fiber-multiplicity form): for any Borel countably
`1`-rectifiable set `E` in a finite-dimensional real inner product space `V` and any orthonormal
basis `b : OrthonormalBasis (Fin d) ℝ V`, the `1`-dimensional Hausdorff measure of `E` is
comparable with explicit constant `1` to both the $\ell^2$ and $\ell^1$ sums of the fiber
multiplicity integrals `fiberMultiplicityIntegral (basisCoordProj b j) E`. -/
theorem federer_projection_inequality_fiberMultiplicity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) {E : Set V}
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) :
    (∑ j : Fin d, fiberMultiplicityIntegral (basisCoordProj b j) E ^ 2) ^ (1 / 2 : ℝ) ≤ μH[1] E ∧
      μH[1] E ≤ ∑ j : Fin d, fiberMultiplicityIntegral (basisCoordProj b j) E := by
  obtain ⟨γ, B, K, -, hBm, -, hEarea, hFiberArea⟩ :=
    exists_borel_patch_area_formulas hEm hEr
  let a : Fin d → ℝ≥0∞ := fun j ↦ fiberMultiplicityIntegral (basisCoordProj b j) E
  have hMeas (n : ℕ) (j : Fin d) :
      AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫|)
        (volume.restrict (B n)) :=
    (measurable_ofReal_abs_inner_fderiv (γ n) (b j)).aemeasurable
  have hUpper : μH[1] E ≤ ∑ j : Fin d, a j := by
    rw [hEarea]
    simp_rw [a, hFiberArea b]
    have hPatch (n : ℕ) :
        (∫⁻ t in B n, ENNReal.ofReal ‖fderiv ℝ (γ n) t 1‖) ≤
          ∑ j : Fin d, ∫⁻ t in B n, ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫| := by
      rw [← lintegral_finsetSum' Finset.univ fun j _ ↦ hMeas n j]
      refine lintegral_mono fun t ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ abs_nonneg _]
      exact ENNReal.ofReal_le_ofReal (norm_le_sum_abs_inner b _)
    exact (_root_.tsum_le_tsum hPatch).trans_eq (tsum_sum_ennreal _)
  refine ⟨?_, hUpper⟩
  rcases eq_or_ne (μH[1] E) ⊤ with hTop | hNeTop
  · rw [hTop]
    exact le_top
  have hDual (c : Fin d → ℝ) (hc : ∑ j : Fin d, c j ^ 2 ≤ 1) :
      ∑ j : Fin d, ENNReal.ofReal |c j| * a j ≤ μH[1] E := by
    rw [hEarea]
    simp_rw [a, hFiberArea b]
    have hPatch (n : ℕ) :
        (∑ j : Fin d, ENNReal.ofReal |c j| *
          ∫⁻ t in B n, ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫|) ≤
          ∫⁻ t in B n, ENNReal.ofReal ‖fderiv ℝ (γ n) t 1‖ := by
      have hTerm (j : Fin d) :
          (ENNReal.ofReal |c j| * ∫⁻ t in B n, ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫|) =
            ∫⁻ t in B n, ENNReal.ofReal |c j| * ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫| :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      simp_rw [hTerm]
      rw [← lintegral_finsetSum' Finset.univ fun j _ ↦ (hMeas n j).const_mul _]
      refine lintegral_mono fun t ↦ ?_
      simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (sum_abs_mul_abs_inner_le_norm b hc _)
    calc
      ∑ j : Fin d, ENNReal.ofReal |c j| *
          ∑' n, ∫⁻ t in B n, ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫|
        = ∑ j : Fin d, ∑' n, ENNReal.ofReal |c j| *
            ∫⁻ t in B n, ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫| := by
          refine Finset.sum_congr rfl fun j _ ↦ ENNReal.tsum_mul_left.symm
      _ = ∑' n, ∑ j : Fin d, ENNReal.ofReal |c j| *
            ∫⁻ t in B n, ENNReal.ofReal |⟪b j, fderiv ℝ (γ n) t 1⟫| :=
          (tsum_sum_ennreal _).symm
      _ ≤ ∑' n, ∫⁻ t in B n, ENNReal.ofReal ‖fderiv ℝ (γ n) t 1‖ :=
          _root_.tsum_le_tsum hPatch
  have ha_ne_top (j₀ : Fin d) : a j₀ ≠ ⊤ := by
    let c : Fin d → ℝ := Pi.single j₀ 1
    have hc : ∑ j : Fin d, c j ^ 2 ≤ 1 := by
      have hsq : (fun j : Fin d ↦ c j ^ 2) = Pi.single j₀ 1 := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [c]
        · simp [c, hj]
      simp_rw [hsq]
      rw [Fintype.sum_pi_single']
    have hle : a j₀ ≤ μH[1] E := by
      have hsingle : ENNReal.ofReal |c j₀| * a j₀ ≤ ∑ j : Fin d, ENNReal.ofReal |c j| * a j :=
        Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal |c j| * a j)
          (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
      have hc0 : ENNReal.ofReal |c j₀| * a j₀ = a j₀ := by
        simp [c]
      exact (hc0 ▸ hsingle).trans (hDual c hc)
    exact ne_top_of_le_ne_top hNeTop hle
  set S : ℝ := ∑ j : Fin d, (a j).toReal ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hSumSq : ∑ j : Fin d, a j ^ 2 = ENNReal.ofReal S := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j)]
  rw [hSumSq, ENNReal.ofReal_rpow_of_nonneg hS_nonneg (by norm_num), ← Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0, Real.sqrt_zero, ENNReal.ofReal_zero]
    exact zero_le
  let c : Fin d → ℝ := fun j ↦ (a j).toReal / Real.sqrt S
  have hc : ∑ j : Fin d, c j ^ 2 ≤ 1 := by
    have hsq : ∑ j : Fin d, c j ^ 2 = S / Real.sqrt S ^ 2 := by
      simp_rw [c, div_pow, ← Finset.sum_div, S]
    rw [hsq, Real.sq_sqrt hS_nonneg, div_self hSpos.ne']
  have hEval : ∑ j : Fin d, ENNReal.ofReal |c j| * a j = ENNReal.ofReal (Real.sqrt S) := by
    have hTerm (j : Fin d) :
        ENNReal.ofReal |c j| * a j = ENNReal.ofReal ((a j).toReal ^ 2 / Real.sqrt S) := by
      have hc_nonneg : 0 ≤ c j := div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg S)
      nth_rw 1 [← ENNReal.ofReal_toReal (ha_ne_top j)]
      rw [abs_of_nonneg hc_nonneg, ← ENNReal.ofReal_mul hc_nonneg]
      congr 1
      ring
    simp_rw [hTerm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (Real.sqrt_nonneg S),
      ← Finset.sum_div]
    change ENNReal.ofReal (S / Real.sqrt S) = ENNReal.ofReal (Real.sqrt S)
    rw [Real.div_sqrt]
  exact hEval ▸ hDual c hc

/-- **Federer's projection theorem**: for any Borel countably `1`-rectifiable subset `E` of a
finite-dimensional real inner product space `V` and any orthonormal basis
`b : OrthonormalBasis (Fin d) ℝ V`, the `1`-dimensional Hausdorff measure `μH[1] E` is bounded
below by
`(∑ j, (∫⁻ y in basisCoordProj b j '' E, μH[0] (basisCoordProj b j ⁻¹' {y} ∩ E) ∂μH[1]) ^ 2)`
to the `1 / 2` power, and above by
`∑ j, ∫⁻ y in basisCoordProj b j '' E, μH[0] (basisCoordProj b j ⁻¹' {y} ∩ E) ∂μH[1]`. -/
theorem federer_projection_inequality {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) {E : Set V}
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E) :
    (∑ j : Fin d, (∫⁻ y in (basisCoordProj b j) '' E,
      μH[0] ((basisCoordProj b j) ⁻¹' {y} ∩ E) ∂μH[1]) ^ 2) ^ (1 / 2 : ℝ) ≤ μH[1] E ∧
    μH[1] E ≤ ∑ j : Fin d, ∫⁻ y in (basisCoordProj b j) '' E,
      μH[0] ((basisCoordProj b j) ⁻¹' {y} ∩ E) ∂μH[1] := by
  simp_rw [setLIntegral_image_fiberMultiplicity_eq]
  exact federer_projection_inequality_fiberMultiplicity b hEm hEr

/-- Finite-measure real-valued version of `MeasureTheory.federer_projection_inequality` when
`μH[1] E < ⊤`. -/
theorem toReal_federer_projection_inequality {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) {E : Set V}
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hEfin : μH[1] E < ⊤) :
    Real.sqrt (∑ j : Fin d, (∫⁻ y in (basisCoordProj b j) '' E,
      μH[0] ((basisCoordProj b j) ⁻¹' {y} ∩ E) ∂μH[1]).toReal ^ 2) ≤ (μH[1] E).toReal ∧
    (μH[1] E).toReal ≤ ∑ j : Fin d, (∫⁻ y in (basisCoordProj b j) '' E,
      μH[0] ((basisCoordProj b j) ⁻¹' {y} ∩ E) ∂μH[1]).toReal := by
  obtain ⟨hlo, hhi⟩ := federer_projection_inequality b hEm hEr
  let a : Fin d → ℝ≥0∞ := fun j ↦
    ∫⁻ y in (basisCoordProj b j) '' E, μH[0] ((basisCoordProj b j) ⁻¹' {y} ∩ E) ∂μH[1]
  have ha_ne_top (j : Fin d) : a j ≠ ⊤ := by
    intro hj
    have hle : a j ^ 2 ≤ (μH[1] E) ^ 2 := by
      calc
        a j ^ 2 ≤ ∑ i : Fin d, a i ^ 2 :=
          Finset.single_le_sum (f := fun i ↦ a i ^ 2) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
        _ = ((∑ i : Fin d, a i ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
        _ ≤ (μH[1] E) ^ 2 := pow_le_pow_left hlo 2
    rw [hj, ENNReal.top_pow (by norm_num)] at hle
    exact (ENNReal.pow_ne_top hEfin.ne) (top_unique hle)
  refine ⟨?_, ?_⟩
  · have hSum : ∑ j : Fin d, a j ^ 2 = ENNReal.ofReal (∑ j : Fin d, (a j).toReal ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_ne_top j)]
    have hlo' : ENNReal.ofReal (Real.sqrt (∑ j : Fin d, (a j).toReal ^ 2)) ≤ μH[1] E := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), ← hSum]
      exact hlo
    exact (ENNReal.ofReal_le_iff_le_toReal hEfin.ne).1 hlo'
  · exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun j _ ↦ ha_ne_top j) hhi).trans_eq
      (ENNReal.toReal_sum fun j _ ↦ ha_ne_top j)

/-- Explicit-constant form of Federer's projection inequality for finite-measure Borel countably
`1`-rectifiable sets, realized with sharp constants `c = 1` and `C = 1`. -/
theorem exists_constants_federer_projection_inequality {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ V) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (E : Set V),
      MeasurableSet E → TauCeti.CountablyRectifiable 1 E → μH[1] E < ⊤ →
        c * Real.sqrt (∑ j : Fin d, (∫⁻ y in (basisCoordProj b j) '' E,
          μH[0] ((basisCoordProj b j) ⁻¹' {y} ∩ E) ∂μH[1]).toReal ^ 2) ≤
          (μH[1] E).toReal ∧
        (μH[1] E).toReal ≤ C * ∑ j : Fin d, (∫⁻ y in (basisCoordProj b j) '' E,
          μH[0] ((basisCoordProj b j) ⁻¹' {y} ∩ E) ∂μH[1]).toReal := by
  refine ⟨1, 1, one_pos, one_pos, fun E hEm hEr hEfin ↦ ?_⟩
  simpa only [one_mul] using toReal_federer_projection_inequality b hEm hEr hEfin

/-- A map that is Lipschitz on a countably `1`-rectifiable set has countably `1`-rectifiable
image. -/
theorem countablyRectifiable_one_image_of_lipschitzOnWith
    {U V : Type*} [EMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [EMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {E : Set U} (hEr : TauCeti.CountablyRectifiable 1 E) {K : ℝ≥0} {f : U → V}
    (hf : LipschitzOnWith K f E) :
    TauCeti.CountablyRectifiable 1 (f '' E) :=
  hEr.image hf

/-- If `E` is a Borel countably `1`-rectifiable subset of `V` with `0 < μH[1] E` and
`L : Fin d → V →L[ℝ] ℝ` has trivial joint kernel, then at least one coordinate image `L j '' E`
has positive `1`-dimensional Hausdorff measure. -/
theorem exists_continuousLinearMap_image_hausdorffMeasure_one_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {E : Set V}
    (hEm : MeasurableSet E) (hEr : TauCeti.CountablyRectifiable 1 E)
    (hEpos : 0 < μH[1] E) {d : ℕ} (L : Fin d → V →L[ℝ] ℝ)
    (hL : ∀ x, (∀ j, L j x = 0) → x = 0) :
    ∃ j : Fin d, 0 < μH[1] (L j '' E) := by
  let Φ : V →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi L
  have hΦ_apply (x : V) (j : Fin d) : Φ x j = L j x := rfl
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    rw [← sub_eq_zero]
    apply hL (x - y)
    intro j
    rw [← hΦ_apply, map_sub, hxy, sub_self, PiLp.zero_apply]
  obtain ⟨K, -, hK⟩ := Φ.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hΦ_inj)
  have hΦE_pos : 0 < μH[1] (Φ '' E) := by
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero] at hle
    have hE0 : μH[1] E = 0 := by
      have hle' : μH[1] E ≤ (K : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Φ '' E) :=
        hK.le_hausdorffMeasure_image zero_le_one E
      rw [hle, mul_zero, nonpos_iff_eq_zero] at hle'
      exact hle'
    exact hEpos.ne' hE0
  have hΦEm : MeasurableSet (Φ '' E) :=
    hEm.image_of_continuousOn_injOn Φ.continuous.continuousOn hΦ_inj.injOn
  have hΦEr : TauCeti.CountablyRectifiable 1 (Φ '' E) :=
    countablyRectifiable_one_image_of_lipschitzOnWith hEr Φ.lipschitzWith.lipschitzOnWith
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨_, hUpper⟩ := federer_projection_inequality b hΦEm hΦEr
  by_contra hAll
  push Not at hAll
  have hZero : ∀ j : Fin d,
      (∫⁻ y in (basisCoordProj b j) '' (Φ '' E),
        μH[0] ((basisCoordProj b j) ⁻¹' {y} ∩ (Φ '' E)) ∂μH[1]) = 0 := by
    intro j
    have him : (basisCoordProj b j) '' (Φ '' E) = L j '' E := by
      ext y
      simp only [mem_image, basisCoordProj_apply, b]
      simp_rw [EuclideanSpace.basisFun_inner]
      constructor
      · rintro ⟨_, ⟨x, hxE, rfl⟩, rfl⟩
        exact ⟨x, hxE, rfl⟩
      · rintro ⟨x, hxE, rfl⟩
        exact ⟨Φ x, ⟨x, hxE, rfl⟩, rfl⟩
    have hj0 : μH[1] (L j '' E) = 0 := nonpos_iff_eq_zero.1 (hAll j)
    rw [him, Measure.restrict_eq_zero.2 hj0, lintegral_zero_measure]
  rw [Finset.sum_eq_zero fun j _ ↦ hZero j, nonpos_iff_eq_zero] at hUpper
  exact hΦE_pos.ne' hUpper

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the unit horizontal segment is
Borel, countably `1`-rectifiable, and has `μH[1] E = 1`. -/
theorem exists_countablyRectifiable_one_pos_lt_top_euclideanSpace_fin_two :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧ TauCeti.CountablyRectifiable 1 E ∧ μH[1] E = 1 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • v₀
  have hφ_iso : Isometry φ := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one, mul_one]
  refine ⟨φ '' Icc (0 : ℝ) 1, ?_, ?_, ?_⟩
  · exact measurableSet_Icc.image_of_continuousOn_injOn
      hφ_iso.continuous.continuousOn hφ_iso.injective.injOn
  · let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
      (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
    have him : φ '' Icc (0 : ℝ) 1 = (φ ∘ e) '' (e ⁻¹' Icc (0 : ℝ) 1) := by
      rw [image_comp, Set.image_preimage_eq _ e.surjective]
    rw [him]
    exact TauCeti.CountablyRectifiable.of_lipschitzOnWith
      (hφ_iso.lipschitzWith.comp e.lipschitzWith).lipschitzOnWith
  · rw [hφ_iso.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

end MainTheorems

end MeasureTheory
