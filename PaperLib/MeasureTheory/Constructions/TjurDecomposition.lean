module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.Adjoint

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.MeasureTheory.Function.Coarea.Linear
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Tjur Conditional Probabilities and Continuous Measure Decompositions

This module develops Tjur's theory of pointwise conditional probability distributions defined via
net limits of conditioning averages over shrinking neighborhoods and continuous fiberwise measure
decompositions on open subsets of the target space:

1. **Tjur conditional probabilities**: `MeasureTheory.IsTjurCondProb μ t y μy` characterizes a
   probability measure `μy` on `X` as a conditional distribution of `μ` given `t x = y` via
   shrinking open neighborhoods of `y` and positive-pushforward Borel conditioning sets. On a
   second-countable locally compact Hausdorff Borel space `X`, Tjur conditional probabilities at
   points in `(μ.map t).support` are unique and concentrate on the fiber `t ⁻¹' {y}`.
2. **Continuous Tjur decompositions**: `MeasureTheory.IsTjurDecomposition μ t U fam ν` packages a
   weak-$*$ continuous family of fiber-concentrated probability measures integrating against `ν` to
   `μ` over `t ⁻¹' U`, together with extension from compactly supported integrals over `t ⁻¹' U`
   to arbitrary Borel subsets `B ⊆ U`.
3. **Borel set disintegration**: extension of compactly supported integrals from open preimages
   `t ⁻¹' U` to arbitrary Borel subsets `B ⊆ U`
   (`MeasureTheory.IsTjurDecomposition.setIntegral_fiber_eq`).

## Main declarations

- `MeasureTheory.IsTjurCondProb`, `MeasureTheory.IsTjurCondProb.unique`,
  `MeasureTheory.IsTjurCondProb.measure_compl_fiber_eq_zero`,
  `MeasureTheory.IsTjurCondProb.support_subset_fiber`: Tjur conditional probabilities, uniqueness
  at support points, and concentration on fibers.
- `MeasureTheory.IsTjurDecomposition`, `MeasureTheory.IsTjurDecomposition.measure_eq_preimage`,
  `MeasureTheory.IsTjurDecomposition.setIntegral_fiber_eq`: Tjur measure decompositions on open
  sets and Borel base-set disintegration identities.

## References

* Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, Erica Uehara, *Random graph embeddings
  with general edge potentials*, arXiv:2205.09049 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal CompactlySupported BoundedContinuousFunction Topology

namespace MeasureTheory

/-! ### 1. Tjur conditional probabilities -/

section TjurCondProbDefs

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- A Borel probability measure `μy` on `X` is a **Tjur conditional probability** of `μ` given
`t x = y` if for every compactly supported continuous test function `f : C_c(X, ℝ)` and every
`ε > 0`, there is an open neighborhood `V` of `y` such that every measurable subset `B ⊆ V` with
positive pushforward measure `(μ.map t) B > 0` has conditioning average within `ε` of
`∫ x, f x ∂μy`. -/
def IsTjurCondProb (μ : Measure X) (t : X → Y) (y : Y) (μy : Measure X) : Prop :=
  IsProbabilityMeasure μy ∧
    ∀ f : C_c(X, ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
        ∀ B : Set Y, MeasurableSet B → B ⊆ V → 0 < (μ.map t) B →
          |∫ x, f x ∂μy - ((μ.map t).real B)⁻¹ * ∫ x in t ⁻¹' B, f x ∂μ| < ε

/-- Definitional expansion of `IsTjurCondProb`. -/
theorem isTjurCondProb_def (μ : Measure X) (t : X → Y) (y : Y) (μy : Measure X) :
    IsTjurCondProb μ t y μy =
      (IsProbabilityMeasure μy ∧
        ∀ f : C_c(X, ℝ), ∀ ε : ℝ, 0 < ε →
          ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
            ∀ B : Set Y, MeasurableSet B → B ⊆ V → 0 < (μ.map t) B →
              |∫ x, f x ∂μy - ((μ.map t).real B)⁻¹ * ∫ x in t ⁻¹' B, f x ∂μ| < ε) := by
  rfl

@[simp]
theorem isTjurCondProb_iff {μ : Measure X} {t : X → Y} {y : Y} {μy : Measure X} :
    IsTjurCondProb μ t y μy ↔
      IsProbabilityMeasure μy ∧
        ∀ f : C_c(X, ℝ), ∀ ε : ℝ, 0 < ε →
          ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
            ∀ B : Set Y, MeasurableSet B → B ⊆ V → 0 < (μ.map t) B →
              |∫ x, f x ∂μy - ((μ.map t).real B)⁻¹ * ∫ x in t ⁻¹' B, f x ∂μ| < ε := by
  rfl

/-- Every Tjur conditional probability is a probability measure. -/
theorem IsTjurCondProb.isProbabilityMeasure {μ : Measure X} {t : X → Y} {y : Y} {μy : Measure X}
    (h : IsTjurCondProb μ t y μy) : IsProbabilityMeasure μy :=
  h.1

/-- Neighborhood approximation property for a Tjur conditional probability. -/
theorem IsTjurCondProb.exists_isOpen_abs_sub_lt {μ : Measure X} {t : X → Y} {y : Y}
    {μy : Measure X} (h : IsTjurCondProb μ t y μy) (f : C_c(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ B : Set Y, MeasurableSet B → B ⊆ V → 0 < (μ.map t) B →
        |∫ x, f x ∂μy - ((μ.map t).real B)⁻¹ * ∫ x in t ⁻¹' B, f x ∂μ| < ε :=
  h.2 f ε hε

/-- The zero measure is never a Tjur conditional probability. -/
theorem not_isTjurCondProb_zero (μ : Measure X) (t : X → Y) (y : Y) :
    ¬ IsTjurCondProb μ t y (0 : Measure X) := fun h ↦ by
  have h1 := @measure_univ _ _ (0 : Measure X) h.isProbabilityMeasure
  simp at h1

end TjurCondProbDefs

section TjurCondProbProperties

/-- At any point `y ∈ (μ.map t).support`, two Tjur conditional probabilities assign the same
integral to every compactly supported continuous function `f : C_c(X, ℝ)`. -/
theorem IsTjurCondProb.integral_eq {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {t : X → Y} {y : Y} {μ₁ μ₂ : Measure X}
    (h₁ : IsTjurCondProb μ t y μ₁) (h₂ : IsTjurCondProb μ t y μ₂)
    (hy : y ∈ (μ.map t).support) (f : C_c(X, ℝ)) :
    ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨V₁, hV₁_open, hy₁, hV₁⟩ := h₁.exists_isOpen_abs_sub_lt f hε2
  obtain ⟨V₂, hV₂_open, hy₂, hV₂⟩ := h₂.exists_isOpen_abs_sub_lt f hε2
  let B : Set Y := V₁ ∩ V₂
  have hB_open : IsOpen B := hV₁_open.inter hV₂_open
  have hyB : y ∈ B := ⟨hy₁, hy₂⟩
  have hB_pos : 0 < (μ.map t) B :=
    (Measure.mem_support_iff_forall y).mp hy B (hB_open.mem_nhds hyB)
  have hb₁ := hV₁ B hB_open.measurableSet inter_subset_left hB_pos
  have hb₂ := hV₂ B hB_open.measurableSet inter_subset_right hB_pos
  set avg : ℝ := ((μ.map t).real B)⁻¹ * ∫ x in t ⁻¹' B, f x ∂μ
  calc |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂|
    _ = |(∫ x, f x ∂μ₁ - avg) + (avg - ∫ x, f x ∂μ₂)| := by ring_nf
    _ ≤ |∫ x, f x ∂μ₁ - avg| + |avg - ∫ x, f x ∂μ₂| := abs_add_le _ _
    _ = |∫ x, f x ∂μ₁ - avg| + |∫ x, f x ∂μ₂ - avg| := by rw [abs_sub_comm avg]
    _ ≤ ε / 2 + ε / 2 := add_le_add hb₁.le hb₂.le
    _ = ε := add_halves ε

/-- Uniqueness of Tjur conditional probabilities on a second-countable locally compact Hausdorff
Borel space `X` at every point `y` in the support of `μ.map t`. -/
theorem IsTjurCondProb.unique {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {t : X → Y} {y : Y} {μ₁ μ₂ : Measure X}
    (h₁ : IsTjurCondProb μ t y μ₁) (h₂ : IsTjurCondProb μ t y μ₂)
    (hy : y ∈ (μ.map t).support) :
    μ₁ = μ₂ := by
  have : IsProbabilityMeasure μ₁ := h₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := h₂.isProbabilityMeasure
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ h₁.integral_eq h₂ hy f

private lemma exists_cc_zero_one_of_isCompact_subset_isOpen {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] {K W : Set X} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) :
    ∃ f : C_c(X, ℝ), (∀ x : X, 0 ≤ f x) ∧ (∀ x : X, f x ≤ 1) ∧
      (∀ x ∈ K, f x = 1) ∧ tsupport f ⊆ W := by
  obtain ⟨L, hL_comp, hKL, hLW⟩ := exists_compact_between hK hW hKW
  obtain ⟨g, hg0, hg1, hg_mem⟩ := exists_continuous_zero_one_of_isCompact'
    hK isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKL)
  have hsupp : tsupport g ⊆ L := by
    refine closure_minimal ?_ hL_comp.isClosed
    intro x hx
    by_contra hxL
    have hx_int : x ∉ interior L := fun h ↦ hxL (interior_subset h)
    exact hx (hg0 hx_int)
  refine ⟨⟨g, HasCompactSupport.of_support_subset_isCompact hL_comp
    (subset_tsupport g |>.trans hsupp)⟩,
    fun x ↦ (hg_mem x).1, fun x ↦ (hg_mem x).2, fun x hx ↦ hg1 hx, hsupp.trans hLW⟩

/-- On a second-countable locally compact Hausdorff Borel space `X` with Hausdorff target `Y`,
any Tjur conditional probability at `y ∈ (μ.map t).support` along a continuous map `t` is
concentrated on the fiber `t ⁻¹' {y}`. -/
theorem IsTjurCondProb.measure_compl_fiber_eq_zero {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {t : X → Y} {y : Y} {μy : Measure X}
    (h : IsTjurCondProb μ t y μy) (ht : Continuous t) (hy : y ∈ (μ.map t).support) :
    μy (t ⁻¹' {y})ᶜ = 0 := by
  have : IsProbabilityMeasure μy := h.isProbabilityMeasure
  have hF_open : IsOpen (t ⁻¹' {y})ᶜ := (isClosed_singleton.preimage ht).isOpen_compl
  rw [hF_open.measure_eq_iSup_isCompact μy, ENNReal.iSup_eq_zero]
  intro K
  rw [ENNReal.iSup_eq_zero]
  intro hKF
  rw [ENNReal.iSup_eq_zero]
  intro hK_comp
  obtain ⟨f, hf_nonneg, -, hf_one, hf_supp⟩ :=
    exists_cc_zero_one_of_isCompact_subset_isOpen hK_comp hF_open hKF
  have h_int_zero : ∫ x, f x ∂μy = 0 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq, sub_zero]
    obtain ⟨V, hV_open, hyV, hV⟩ := h.exists_isOpen_abs_sub_lt f hε
    let W : Set Y := (t '' tsupport f)ᶜ
    have hW_open : IsOpen W := (f.hasCompactSupport.image ht).isClosed.isOpen_compl
    have hyW : y ∈ W := by
      rintro ⟨x, hx_supp, rfl⟩
      exact hf_supp hx_supp rfl
    let B : Set Y := V ∩ W
    have hB_open : IsOpen B := hV_open.inter hW_open
    have hB_pos : 0 < (μ.map t) B :=
      (Measure.mem_support_iff_forall y).mp hy B (hB_open.mem_nhds ⟨hyV, hyW⟩)
    have h_pre_zero : ∫ x in t ⁻¹' B, f x ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      by_contra hfx
      have hx_supp : x ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hfx)
      exact hx.2 ⟨x, hx_supp, rfl⟩
    have hb := hV B hB_open.measurableSet inter_subset_left hB_pos
    rw [h_pre_zero, mul_zero, sub_zero] at hb
    exact hb.le
  have hf_int : Integrable f μy := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have h_ind_le : ∀ x : X, K.indicator (1 : X → ℝ) x ≤ f x := fun x ↦ by
    by_cases hx : x ∈ K
    · simp [hx, hf_one x hx]
    · simp [hx, hf_nonneg x]
  have h_real_le : μy.real K ≤ ∫ x, f x ∂μy := by
    calc μy.real K
      _ = ∫ x, K.indicator (1 : X → ℝ) x ∂μy := by
          rw [integral_indicator hK_meas]; simp
      _ ≤ ∫ x, f x ∂μy := integral_mono ((integrableOn_const).integrable_indicator hK_meas)
          hf_int h_ind_le
  rw [h_int_zero] at h_real_le
  have h_real_zero : μy.real K = 0 := le_antisymm h_real_le measureReal_nonneg
  exact (measureReal_eq_zero_iff (h := measure_ne_top μy K)).mp h_real_zero

/-- The topological support of a Tjur conditional probability at `y ∈ (μ.map t).support` is
contained in the fiber `t ⁻¹' {y}`. -/
theorem IsTjurCondProb.support_subset_fiber {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {t : X → Y} {y : Y} {μy : Measure X}
    (h : IsTjurCondProb μ t y μy) (ht : Continuous t) (hy : y ∈ (μ.map t).support) :
    μy.support ⊆ t ⁻¹' {y} := by
  intro x hx
  by_contra hx_not
  have hF_open : IsOpen (t ⁻¹' {y})ᶜ := (isClosed_singleton.preimage ht).isOpen_compl
  have hpos : 0 < μy (t ⁻¹' {y})ᶜ :=
    (Measure.mem_support_iff_forall x).mp hx (t ⁻¹' {y})ᶜ (hF_open.mem_nhds hx_not)
  exact hpos.ne' (h.measure_compl_fiber_eq_zero ht hy)

end TjurCondProbProperties

/-! ### 2. Continuous Tjur decompositions on open sets -/

section TjurDecompositionDefs

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- A family `fam : Y → Measure X` is a **Tjur measure decomposition** of `μ` along `t : X → Y`
over a set `U ⊆ Y` with respect to a base measure `ν` on `Y` if:
1. `fam y` is a probability measure for every `y ∈ U`;
2. `y ↦ ∫ x, f x ∂fam y` is continuous on `U` for every `f : C_c(X, ℝ)`;
3. `fam y` vanishes outside the fiber `t ⁻¹' {y}` for every `y ∈ U`; and
4. `∫ x in t ⁻¹' U, f x ∂μ = ∫ y in U, (∫ x, f x ∂fam y) ∂ν` for every `f : C_c(X, ℝ)`. -/
def IsTjurDecomposition (μ : Measure X) (t : X → Y) (U : Set Y) (fam : Y → Measure X)
    (ν : Measure Y) : Prop :=
  (∀ y ∈ U, IsProbabilityMeasure (fam y)) ∧
    (∀ f : C_c(X, ℝ), ContinuousOn (fun y ↦ ∫ x, f x ∂fam y) U) ∧
    (∀ y ∈ U, fam y (t ⁻¹' {y})ᶜ = 0) ∧
    (∀ f : C_c(X, ℝ), ∫ x in t ⁻¹' U, f x ∂μ = ∫ y in U, (∫ x, f x ∂fam y) ∂ν)

/-- Definitional expansion of `IsTjurDecomposition`. -/
theorem isTjurDecomposition_def (μ : Measure X) (t : X → Y) (U : Set Y) (fam : Y → Measure X)
    (ν : Measure Y) :
    IsTjurDecomposition μ t U fam ν =
      ((∀ y ∈ U, IsProbabilityMeasure (fam y)) ∧
        (∀ f : C_c(X, ℝ), ContinuousOn (fun y ↦ ∫ x, f x ∂fam y) U) ∧
        (∀ y ∈ U, fam y (t ⁻¹' {y})ᶜ = 0) ∧
        (∀ f : C_c(X, ℝ), ∫ x in t ⁻¹' U, f x ∂μ = ∫ y in U, (∫ x, f x ∂fam y) ∂ν)) := by
  rfl

@[simp]
theorem isTjurDecomposition_iff {μ : Measure X} {t : X → Y} {U : Set Y} {fam : Y → Measure X}
    {ν : Measure Y} :
    IsTjurDecomposition μ t U fam ν ↔
      (∀ y ∈ U, IsProbabilityMeasure (fam y)) ∧
        (∀ f : C_c(X, ℝ), ContinuousOn (fun y ↦ ∫ x, f x ∂fam y) U) ∧
        (∀ y ∈ U, fam y (t ⁻¹' {y})ᶜ = 0) ∧
        (∀ f : C_c(X, ℝ), ∫ x in t ⁻¹' U, f x ∂μ = ∫ y in U, (∫ x, f x ∂fam y) ∂ν) := by
  rfl

/-- Every fiber measure `fam y` (`y ∈ U`) of a Tjur decomposition is a probability measure. -/
theorem IsTjurDecomposition.isProbabilityMeasure {μ : Measure X} {t : X → Y} {U : Set Y}
    {fam : Y → Measure X} {ν : Measure Y} (h : IsTjurDecomposition μ t U fam ν) {y : Y}
    (hy : y ∈ U) : IsProbabilityMeasure (fam y) :=
  h.1 y hy

/-- Weak-$*$ continuity of fiber integrals against compactly supported continuous functions. -/
theorem IsTjurDecomposition.continuousOn_integral {μ : Measure X} {t : X → Y} {U : Set Y}
    {fam : Y → Measure X} {ν : Measure Y} (h : IsTjurDecomposition μ t U fam ν)
    (f : C_c(X, ℝ)) : ContinuousOn (fun y ↦ ∫ x, f x ∂fam y) U :=
  h.2.1 f

/-- Fiber concentration `fam y (t ⁻¹' {y})ᶜ = 0` for `y ∈ U`. -/
theorem IsTjurDecomposition.measure_compl_fiber_eq_zero {μ : Measure X} {t : X → Y} {U : Set Y}
    {fam : Y → Measure X} {ν : Measure Y} (h : IsTjurDecomposition μ t U fam ν) {y : Y}
    (hy : y ∈ U) : fam y (t ⁻¹' {y})ᶜ = 0 :=
  h.2.2.1 y hy

/-- Disintegration identity over `t ⁻¹' U` for compactly supported continuous test functions. -/
theorem IsTjurDecomposition.setIntegral_preimage_open_eq {μ : Measure X} {t : X → Y} {U : Set Y}
    {fam : Y → Measure X} {ν : Measure Y} (h : IsTjurDecomposition μ t U fam ν)
    (f : C_c(X, ℝ)) :
    ∫ x in t ⁻¹' U, f x ∂μ = ∫ y in U, (∫ x, f x ∂fam y) ∂ν :=
  h.2.2.2 f

end TjurDecompositionDefs

section TjurDecompositionProperties

private lemma integral_fiber_eq_zero_of_notMem_image_tsupport {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {t : X → Y} {U : Set Y} {fam : Y → Measure X} {ν : Measure Y}
    (h : IsTjurDecomposition μ t U fam ν) (f : C_c(X, ℝ)) {y : Y} (hy : y ∈ U)
    (hy_not : y ∉ t '' tsupport f) :
    ∫ x, f x ∂fam y = 0 := by
  have h_ae : ∀ᵐ x ∂fam y, x ∈ t ⁻¹' {y} := by
    rw [ae_iff]
    exact h.measure_compl_fiber_eq_zero hy
  refine integral_eq_zero_of_ae (h_ae.mono fun x hx ↦ ?_)
  by_contra hfx
  exact hy_not ⟨x, subset_tsupport f (Function.mem_support.mpr hfx), hx⟩

private lemma norm_integral_fiber_le {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X}
    {t : X → Y} {U : Set Y} {fam : Y → Measure X} {ν : Measure Y}
    (h : IsTjurDecomposition μ t U fam ν) (f : C_c(X, ℝ)) {y : Y} (hy : y ∈ U) :
    ‖∫ x, f x ∂fam y‖ ≤ ‖f.toBoundedContinuousFunction‖ := by
  have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure hy
  calc ‖∫ x, f x ∂fam y‖
    _ ≤ ∫ x, ‖f x‖ ∂fam y := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ‖f.toBoundedContinuousFunction‖ ∂fam y := by
        refine integral_mono
          (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm
          (integrable_const _) fun x ↦ ?_
        exact f.toBoundedContinuousFunction.norm_coe_le_norm x
    _ = ‖f.toBoundedContinuousFunction‖ := by simp

private lemma measurable_indicator_of_continuousOn_isOpen {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {U : Set Y} (hU : IsOpen U) {g : Y → ℝ}
    (hg : ContinuousOn g U) :
    Measurable (U.indicator g) := by
  have hg_sub : Continuous (U.domRestrict g) := continuousOn_iff_continuous_domRestrict.mp hg
  have hg_meas : Measurable (U.domRestrict g) := by
    refine measurable_of_isOpen fun W hW ↦ ?_
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hW.preimage hg_sub)
    rw [← hV_eq]
    exact hV_open.measurableSet.preimage measurable_subtypeVal
  have h_emb : MeasurableEmbedding (Subtype.val : U → Y) :=
    MeasurableEmbedding.subtypeVal hU.measurableSet
  intro S hS
  by_cases h0 : (0 : ℝ) ∈ S
  · have h_eq : U.indicator g ⁻¹' S = Subtype.val '' (U.domRestrict g ⁻¹' S) ∪ Uᶜ := by
      ext y
      by_cases hy : y ∈ U
      · simp only [indicator_of_mem hy, mem_preimage, mem_union, mem_image, Subtype.exists,
          mem_compl_iff, hy, not_true_eq_false, or_false]
        exact ⟨fun hgy ↦ ⟨y, hy, hgy, rfl⟩, fun ⟨_, _, hgz, hzy⟩ ↦ hzy ▸ hgz⟩
      · simp [hy, h0]
    rw [h_eq]
    exact (h_emb.measurableSet_image.mpr (hg_meas hS)).union hU.measurableSet.compl
  · have h_eq : U.indicator g ⁻¹' S = Subtype.val '' (U.domRestrict g ⁻¹' S) := by
      ext y
      by_cases hy : y ∈ U
      · simp only [indicator_of_mem hy, mem_preimage, mem_image, Subtype.exists]
        exact ⟨fun hgy ↦ ⟨y, hy, hgy, rfl⟩, fun ⟨_, _, hgz, hzy⟩ ↦ hzy ▸ hgz⟩
      · simp [hy, h0]
    rw [h_eq]
    exact h_emb.measurableSet_image.mpr (hg_meas hS)

private lemma integrableOn_integral_fiber {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {t : X → Y} {U : Set Y} {fam : Y → Measure X}
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] (h : IsTjurDecomposition μ t U fam ν)
    (hU : IsOpen U) (ht : Continuous t) (f : C_c(X, ℝ)) {B : Set Y} (hB : MeasurableSet B)
    (hBU : B ⊆ U) :
    IntegrableOn (fun y ↦ ∫ x, f x ∂fam y) B ν := by
  let K : Set Y := t '' tsupport f
  have hK_comp : IsCompact K := f.hasCompactSupport.image ht
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have h_ind_meas : Measurable (U.indicator fun y ↦ ∫ x, f x ∂fam y) :=
    measurable_indicator_of_continuousOn_isOpen hU (h.continuousOn_integral f)
  have h_eq_ind : (B.indicator fun y ↦ ∫ x, f x ∂fam y) =
      B.indicator (U.indicator fun y ↦ ∫ x, f x ∂fam y) := by
    ext y
    by_cases hyB : y ∈ B
    · simp [hyB, hBU hyB]
    · simp [hyB]
  have h_dom : Integrable (K.indicator fun _ : Y ↦ ‖f.toBoundedContinuousFunction‖) ν :=
    (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_meas
  refine (integrable_indicator_iff hB).mp ?_
  refine h_dom.mono' (h_eq_ind ▸ (h_ind_meas.indicator hB).aestronglyMeasurable) ?_
  filter_upwards with y
  by_cases hyB : y ∈ B
  · have hyU : y ∈ U := hBU hyB
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyB, indicator_of_mem hyK]
      exact norm_integral_fiber_le h f hyU
    · rw [indicator_of_mem hyB, indicator_of_notMem hyK,
        integral_fiber_eq_zero_of_notMem_image_tsupport h f hyU hyK, norm_zero]
  · by_cases hyK : y ∈ K <;> simp [hyB, hyK]

private lemma exists_monotone_cc_exhaustion {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    ∃ χ : ℕ → C_c(X, ℝ),
      (∀ n x, 0 ≤ χ n x) ∧ (∀ n x, χ n x ≤ 1) ∧
      Monotone (fun n x ↦ χ n x) ∧ ∀ x : X, Tendsto (fun n ↦ χ n x) atTop (𝓝 1) := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hstep : ∀ n : ℕ, ∃ f : C_c(X, ℝ),
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∀ x ∈ K n, f x = 1) ∧ (∀ x, x ∉ interior (K (n + 1)) → f x = 0) := fun n ↦ by
    obtain ⟨g, hg0, hg1, hg_mem⟩ := exists_continuous_zero_one_of_isCompact'
      (K.isCompact n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
    have hsupp : Function.support g ⊆ K (n + 1) := fun x hx ↦ by
      by_contra hxK
      exact hx (hg0 fun hint ↦ hxK (interior_subset hint))
    refine ⟨⟨g, HasCompactSupport.of_support_subset_isCompact (K.isCompact (n + 1)) hsupp⟩,
      fun x ↦ (hg_mem x).1, fun x ↦ (hg_mem x).2, fun x hx ↦ hg1 hx, fun x hx ↦ hg0 hx⟩
  choose χ hχ0 hχ1 hχ_one hχ_zero using hstep
  refine ⟨χ, hχ0, hχ1, ?_, fun x ↦ ?_⟩
  · intro m n hmn x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hd : ∀ k : ℕ, χ m x ≤ χ (m + k) x := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        have h_assoc : m + (k + 1) = m + k + 1 := (Nat.add_assoc m k 1).symm
        rw [h_assoc]
        refine ih.trans ?_
        by_cases hx : x ∈ K (m + k + 1)
        · rw [hχ_one (m + k + 1) x hx]
          exact hχ1 (m + k) x
        · have hx_int : x ∉ interior (K (m + k + 1)) := fun h ↦ hx (interior_subset h)
          rw [hχ_zero (m + k) x hx_int]
          exact hχ0 (m + k + 1) x
    exact hd d
  · obtain ⟨N, hxN⟩ : ∃ N, x ∈ K N := mem_iUnion.mp (by rw [K.iUnion_eq]; trivial)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    exact hχ_one n x (K.subset hn hxN)

/-- For a Tjur decomposition of a finite Borel measure `μ` on a second-countable locally compact
Hausdorff space `X` over an open set `U ⊆ Y` with respect to a compactly finite Borel measure `ν`
on a Hausdorff space `Y`, the base measure satisfies `ν U = μ (t ⁻¹' U)` (in particular
`ν U < ⊤`). -/
theorem IsTjurDecomposition.measure_eq_preimage {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} {U : Set Y} {fam : Y → Measure X}
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    (h : IsTjurDecomposition μ t U fam ν) (hU : IsOpen U) (ht : Continuous t) :
    ν U = μ (t ⁻¹' U) := by
  obtain ⟨χ, hχ0, hχ1, hχ_mono, hχ_tendsto⟩ := exists_monotone_cc_exhaustion (X := X)
  let Φ : ℕ → Y → ℝ := fun n y ↦ ∫ x, χ n x ∂fam y
  have hΦ_nonneg : ∀ n, ∀ y ∈ U, 0 ≤ Φ n y := fun n y _ ↦
    integral_nonneg (show (0 : X → ℝ) ≤ fun x ↦ χ n x from hχ0 n)
  have hΦ_mono : ∀ ⦃m n⦄, m ≤ n → ∀ y ∈ U, Φ m y ≤ Φ n y := fun m n hmn y hy ↦ by
    have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure hy
    exact integral_mono
      ((χ m).continuous.integrable_of_hasCompactSupport (χ m).hasCompactSupport)
      ((χ n).continuous.integrable_of_hasCompactSupport (χ n).hasCompactSupport)
      (hχ_mono hmn)
  have hΦ_tendsto : ∀ y ∈ U, Tendsto (fun n ↦ Φ n y) atTop (𝓝 1) := fun y hy ↦ by
    have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure hy
    have hlim := tendsto_integral_of_dominated_convergence (μ := fam y) (fun _ : X ↦ (1 : ℝ))
      (fun n ↦ (χ n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        change ‖χ n x‖ ≤ 1
        rw [Real.norm_of_nonneg (hχ0 n x)]
        exact hχ1 n x)
      (Filter.Eventually.of_forall hχ_tendsto)
    simpa using hlim
  have h_step : ∀ n : ℕ,
      ∫⁻ y in U, ENNReal.ofReal (Φ n y) ∂ν =
        ∫⁻ x in t ⁻¹' U, ENNReal.ofReal (χ n x) ∂μ := fun n ↦ by
    have h_int_Y : IntegrableOn (Φ n) U ν :=
      integrableOn_integral_fiber h hU ht (χ n) hU.measurableSet Subset.rfl
    have h_int_X : IntegrableOn (χ n) (t ⁻¹' U) μ :=
      ((χ n).continuous.integrable_of_hasCompactSupport (χ n).hasCompactSupport).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_Y
        ((ae_restrict_mem hU.measurableSet).mono (hΦ_nonneg n)),
      ← ofReal_integral_eq_lintegral_ofReal h_int_X
        (Filter.Eventually.of_forall (hχ0 n)),
      h.setIntegral_preimage_open_eq (χ n)]
  have h_lhs : (⨆ n, ∫⁻ y in U, ENNReal.ofReal (Φ n y) ∂ν) = ν U := by
    have h_eq_ind : ∀ n, ∫⁻ y in U, ENNReal.ofReal (Φ n y) ∂ν =
        ∫⁻ y in U, ENNReal.ofReal (U.indicator (Φ n) y) ∂ν := fun n ↦
      setLIntegral_congr_fun hU.measurableSet fun y hy ↦ by simp [hy]
    simp_rw [h_eq_ind]
    rw [← lintegral_iSup'
      (fun n ↦ (measurable_indicator_of_continuousOn_isOpen hU
        (h.continuousOn_integral (χ n))).ennreal_ofReal.aemeasurable)
      (Filter.Eventually.of_forall fun y m n hmn ↦ by
        dsimp only
        by_cases hy : y ∈ U
        · rw [indicator_of_mem hy, indicator_of_mem hy]
          exact ENNReal.ofReal_le_ofReal (hΦ_mono hmn y hy)
        · simp [hy])]
    have h_sup_one : ∀ y ∈ U, (⨆ n, ENNReal.ofReal (U.indicator (Φ n) y)) = 1 := fun y hy ↦ by
      simp only [indicator_of_mem hy]
      have h_lim_ofReal : Tendsto (fun n ↦ ENNReal.ofReal (Φ n y)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto 1).comp (hΦ_tendsto y hy)
      exact tendsto_nhds_unique
        (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal (hΦ_mono hmn y hy))
        h_lim_ofReal
    calc ∫⁻ y in U, (⨆ n, ENNReal.ofReal (U.indicator (Φ n) y)) ∂ν
      _ = ∫⁻ _ in U, (1 : ℝ≥0∞) ∂ν := setLIntegral_congr_fun hU.measurableSet h_sup_one
      _ = ν U := by simp
  have h_rhs : (⨆ n, ∫⁻ x in t ⁻¹' U, ENNReal.ofReal (χ n x) ∂μ) = μ (t ⁻¹' U) := by
    have h_meas_χ : ∀ n : ℕ, Measurable fun x : X ↦ ENNReal.ofReal (χ n x) := fun n ↦
      (χ n).continuous.measurable.ennreal_ofReal
    rw [← lintegral_iSup h_meas_χ (fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (hχ_mono hmn x))]
    have h_sup_one : ∀ x : X, (⨆ n, ENNReal.ofReal (χ n x)) = 1 := fun x ↦ by
      have h_lim_ofReal : Tendsto (fun n ↦ ENNReal.ofReal (χ n x)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto 1).comp (hχ_tendsto x)
      exact tendsto_nhds_unique
        (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal (hχ_mono hmn x))
        h_lim_ofReal
    simp [h_sup_one]
  rw [← h_lhs, ← h_rhs]
  exact iSup_congr h_step

private lemma setLIntegral_fiber_eq_of_nonneg {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} {U : Set Y} {fam : Y → Measure X}
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    (h : IsTjurDecomposition μ t U fam ν) (hU : IsOpen U) (ht : Continuous t)
    (f : C_c(X, ℝ)) (hf_nonneg : ∀ x, 0 ≤ f x) {B : Set Y} (hB : MeasurableSet B)
    (hBU : B ⊆ U) :
    ∫⁻ x in t ⁻¹' B, ENNReal.ofReal (f x) ∂μ =
      ∫⁻ y in B, ENNReal.ofReal (∫ x, f x ∂fam y) ∂ν := by
  let K : Set X := tsupport f
  let Z : Set Y := t '' K
  have hZ_comp : IsCompact Z := f.hasCompactSupport.image ht
  have hZ_meas : MeasurableSet Z := hZ_comp.isClosed.measurableSet
  have hZU_meas : MeasurableSet (Z ∩ U) := hZ_meas.inter hU.measurableSet
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_comp
  let UZ : Set Z := Subtype.val ⁻¹' U
  have hUZ_open : IsOpen UZ := hU.preimage continuous_subtypeVal
  have : LocallyCompactSpace UZ := hUZ_open.locallyCompactSpace
  let ι : UZ → Y := fun w ↦ (w.val : Y)
  have hι_cont : Continuous ι := continuous_subtypeVal.comp continuous_subtypeVal
  have hι_emb : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtypeVal hZ_meas).comp
      (MeasurableEmbedding.subtypeVal hUZ_open.measurableSet)
  have hι_range : range ι = Z ∩ U := by
    ext y
    exact ⟨fun ⟨⟨⟨_, hyZ⟩, hyU⟩, h_eq⟩ ↦ h_eq ▸ ⟨hyZ, hyU⟩,
      fun ⟨hyZ, hyU⟩ ↦ ⟨⟨⟨y, hyZ⟩, hyU⟩, rfl⟩⟩
  let μ₁' : Measure Y :=
    ((μ.restrict (t ⁻¹' U)).withDensity fun x ↦ ENNReal.ofReal (f x)).map t
  let Φ : Y → ℝ := U.indicator fun y ↦ ∫ x, f x ∂fam y
  have hΦ_meas : Measurable Φ :=
    measurable_indicator_of_continuousOn_isOpen hU (h.continuousOn_integral f)
  have hf0 : (0 : X → ℝ) ≤ fun x ↦ f x := hf_nonneg
  have hΦ_nonneg : ∀ y, 0 ≤ Φ y := fun y ↦ by
    by_cases hy : y ∈ U
    · simp [Φ, hy, integral_nonneg hf0]
    · simp [Φ, hy]
  let μ₂' : Measure Y := (ν.restrict U).withDensity fun y ↦ ENNReal.ofReal (Φ y)
  have hμ₁'_compl : μ₁' (range ι)ᶜ = 0 := by
    rw [hι_range, Measure.map_apply ht.measurable hZU_meas.compl,
      withDensity_apply _ (hZU_meas.compl.preimage ht.measurable),
      Measure.restrict_restrict (hZU_meas.compl.preimage ht.measurable)]
    have h_zero : ∀ x ∈ t ⁻¹' (Z ∩ U)ᶜ ∩ t ⁻¹' U, ENNReal.ofReal (f x) = 0 := fun x hx ↦ by
      have hx_notZ : t x ∉ Z := fun hz ↦ hx.1 ⟨hz, hx.2⟩
      have hfx : f x = 0 := by
        by_contra hne
        exact hx_notZ ⟨x, subset_tsupport f (Function.mem_support.mpr hne), rfl⟩
      simp [hfx]
    rw [setLIntegral_congr_fun
      ((hZU_meas.compl.preimage ht.measurable).inter (hU.measurableSet.preimage ht.measurable))
      h_zero]
    simp
  have hμ₂'_compl : μ₂' (range ι)ᶜ = 0 := by
    rw [hι_range, withDensity_apply _ hZU_meas.compl, Measure.restrict_restrict hZU_meas.compl]
    have h_zero : ∀ y ∈ (Z ∩ U)ᶜ ∩ U, ENNReal.ofReal (Φ y) = 0 := fun y hy ↦ by
      have hy_notZ : y ∉ Z := fun hz ↦ hy.1 ⟨hz, hy.2⟩
      simp [Φ, hy.2, integral_fiber_eq_zero_of_notMem_image_tsupport h f hy.2 hy_notZ]
    rw [setLIntegral_congr_fun (hZU_meas.compl.inter hU.measurableSet) h_zero]
    simp
  have h_map_comap₁ : Measure.map ι (Measure.comap ι μ₁') = μ₁' := by
    rw [hι_emb.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ₁'_compl)
  have h_map_comap₂ : Measure.map ι (Measure.comap ι μ₂') = μ₂' := by
    rw [hι_emb.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ₂'_compl)
  have hμ₁'_fin : IsFiniteMeasure μ₁' := by
    refine ⟨?_⟩
    rw [Measure.map_apply ht.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ x in t ⁻¹' U, ENNReal.ofReal (f x) ∂μ
      _ ≤ ∫⁻ _ in t ⁻¹' U, ENNReal.ofReal ‖f.toBoundedContinuousFunction‖ ∂μ :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
            ((le_abs_self (f x)).trans (f.toBoundedContinuousFunction.norm_coe_le_norm x))
      _ = ENNReal.ofReal ‖f.toBoundedContinuousFunction‖ * μ (t ⁻¹' U) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have hμ₂'_fin : IsFiniteMeasure μ₂' := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h_int : IntegrableOn (fun y ↦ ∫ x, f x ∂fam y) U ν :=
      integrableOn_integral_fiber h hU ht f hU.measurableSet Subset.rfl
    have h_eq : ∫⁻ y in U, ENNReal.ofReal (Φ y) ∂ν =
        ∫⁻ y in U, ENNReal.ofReal (∫ x, f x ∂fam y) ∂ν :=
      setLIntegral_congr_fun hU.measurableSet fun y hy ↦ by simp [Φ, hy]
    rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal h_int
      ((ae_restrict_mem hU.measurableSet).mono fun y _ ↦ integral_nonneg hf0)]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (Measure.comap ι μ₁') :=
    ⟨by rw [hι_emb.comap_apply]; exact measure_lt_top μ₁' _⟩
  have : IsFiniteMeasure (Measure.comap ι μ₂') :=
    ⟨by rw [hι_emb.comap_apply]; exact measure_lt_top μ₂' _⟩
  have h_comap_eq : Measure.comap ι μ₁' = Measure.comap ι μ₂' := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun ψ ↦ ?_
    let ψY : Y → ℝ := Function.extend ι ψ 0
    have hψY_apply : ∀ w : UZ, ψY (ι w) = ψ w := hι_emb.injective.extend_apply ψ 0
    have hψY_notMem : ∀ {y : Y}, y ∉ range ι → ψY y = 0 := fun {y} hy ↦ by
      simpa [ψY] using Function.extend_apply' (⇑ψ) (0 : Y → ℝ) y (fun ⟨w, hw⟩ ↦ hy ⟨w, hw⟩)
    have hψY_bound : ∀ y : Y, |ψY y| ≤ ‖ψ.toBoundedContinuousFunction‖ := fun y ↦ by
      by_cases hy : y ∈ range ι
      · obtain ⟨w, rfl⟩ := hy
        rw [hψY_apply w, ← Real.norm_eq_abs]
        exact ψ.toBoundedContinuousFunction.norm_coe_le_norm w
      · rw [hψY_notMem hy, abs_zero]
        exact norm_nonneg _
    have hψY_meas : Measurable ψY := by
      intro S hS
      by_cases h0 : (0 : ℝ) ∈ S
      · have h_pre : ψY ⁻¹' S = ι '' (ψ ⁻¹' S) ∪ (range ι)ᶜ := by
          ext y
          by_cases hy : y ∈ range ι
          · obtain ⟨w, rfl⟩ := hy
            simp only [mem_preimage, hψY_apply, mem_union,
              hι_emb.injective.mem_set_image, mem_compl_iff, mem_range_self,
              not_true_eq_false, or_false]
          · simp [hψY_notMem hy, hy, h0]
        rw [h_pre, hι_range]
        exact (hι_emb.measurableSet_image.mpr (ψ.continuous.measurable hS)).union hZU_meas.compl
      · have h_pre : ψY ⁻¹' S = ι '' (ψ ⁻¹' S) := by
          ext y
          by_cases hy : y ∈ range ι
          · obtain ⟨w, rfl⟩ := hy
            simp [mem_preimage, hψY_apply, hι_emb.injective.mem_set_image]
          · constructor
            · intro hyS
              rw [mem_preimage, hψY_notMem hy] at hyS
              exact False.elim (h0 hyS)
            · rintro ⟨w, -, rfl⟩
              exact False.elim (hy (mem_range_self w))
        rw [h_pre]
        exact hι_emb.measurableSet_image.mpr (ψ.continuous.measurable hS)
    have hψY_contZ : ContinuousOn ψY Z := by
      classical
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
      intro z
      let C : Set Y := ι '' tsupport ψ
      have hC_closed : IsClosed C := (ψ.hasCompactSupport.image hι_cont).isClosed
      by_cases hzU : z ∈ UZ
      · have h_eq_nhds : Z.domRestrict ψY =ᶠ[𝓝 z]
            fun z' : Z ↦ if h' : z' ∈ UZ then ψ ⟨z', h'⟩ else 0 :=
          Filter.Eventually.of_forall fun z' ↦ by
            change ψY z' = if h' : z' ∈ UZ then ψ ⟨z', h'⟩ else 0
            split_ifs with h'
            · exact hψY_apply ⟨z', h'⟩
            · refine hψY_notMem ?_
              rw [hι_range]
              exact fun ⟨_, hyU⟩ ↦ h' hyU
        have h_cont_sub : ContinuousAt (fun z' : Z ↦ if h' : z' ∈ UZ then ψ ⟨z', h'⟩ else 0) z := by
          refine ContinuousOn.continuousAt ?_ (hUZ_open.mem_nhds hzU)
          rw [continuousOn_iff_continuous_domRestrict]
          have h_fun :
              UZ.domRestrict (fun z' : Z ↦ if h' : z' ∈ UZ then ψ ⟨z', h'⟩ else 0) = ψ := by
            ext w
            simp [w.property]
          rw [h_fun]
          exact ψ.continuous
        exact h_cont_sub.congr h_eq_nhds.symm
      · have hz_notC : (z : Y) ∉ C := by
          rintro ⟨w, -, hw_eq⟩
          exact hzU (by
            have hwU : (ι w : Y) ∈ U := w.property
            rw [hw_eq] at hwU
            exact hwU)
        have hW_open : IsOpen (Subtype.val ⁻¹' Cᶜ : Set Z) :=
          hC_closed.isOpen_compl.preimage continuous_subtypeVal
        have h_zero_nhds : ∀ z' ∈ (Subtype.val ⁻¹' Cᶜ : Set Z), Z.domRestrict ψY z' = 0 := by
          intro z' hz'
          simp only [Set.domRestrict_apply]
          by_cases h' : z' ∈ UZ
          · change ψY (ι ⟨z', h'⟩) = 0
            rw [hψY_apply ⟨z', h'⟩]
            by_contra hne
            exact hz' ⟨⟨z', h'⟩, subset_tsupport ψ (Function.mem_support.mpr hne), rfl⟩
          · refine hψY_notMem ?_
            rw [hι_range]
            exact fun ⟨_, hyU⟩ ↦ h' hyU
        exact (continuousOn_const.congr fun z' hz' ↦ h_zero_nhds z' hz').continuousAt
          (hW_open.mem_nhds hz_notC)
    have h_prod_cont : Continuous fun x : X ↦ ψY (t x) * f x := by
      rw [continuous_iff_continuousAt]
      intro x₀
      by_cases hfx₀ : f x₀ = 0
      · rw [ContinuousAt, hfx₀, mul_zero]
        have hlim :
            Tendsto (fun x : X ↦ ‖ψ.toBoundedContinuousFunction‖ * ‖f x‖) (𝓝 x₀) (𝓝 0) := by
          simpa [hfx₀] using ((f.continuous.continuousAt (x := x₀)).norm.const_mul
            ‖ψ.toBoundedContinuousFunction‖).tendsto
        refine squeeze_zero_norm (fun x ↦ ?_) hlim
        calc ‖ψY (t x) * f x‖
          _ = |ψY (t x)| * |f x| := by rw [Real.norm_eq_abs, abs_mul]
          _ ≤ ‖ψ.toBoundedContinuousFunction‖ * ‖f x‖ := by
              rw [Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hψY_bound (t x)) (abs_nonneg _)
      · have h_open_supp : IsOpen {x : X | f x ≠ 0} :=
          isOpen_ne_fun f.continuous continuous_const
        have h_maps : MapsTo t {x : X | f x ≠ 0} Z := fun x hx ↦
          ⟨x, subset_tsupport f (Function.mem_support.mpr hx), rfl⟩
        have h_cont_on : ContinuousOn (fun x : X ↦ ψY (t x)) {x : X | f x ≠ 0} :=
          hψY_contZ.comp ht.continuousOn h_maps
        exact (h_cont_on.continuousAt (h_open_supp.mem_nhds hfx₀)).mul f.continuous.continuousAt
    let hfψ : C_c(X, ℝ) :=
      ⟨⟨fun x ↦ ψY (t x) * f x, h_prod_cont⟩,
        f.hasCompactSupport.mono fun x hx ↦ right_ne_zero_of_mul hx⟩
    have h_lhs_int : ∫ w : UZ, ψ w ∂(Measure.comap ι μ₁') =
        ∫ x in t ⁻¹' U, hfψ x ∂μ := by
      have h1 : ∫ y : Y, ψY y ∂μ₁' = ∫ w : UZ, ψ w ∂(Measure.comap ι μ₁') := by
        conv_lhs => rw [← h_map_comap₁]
        rw [hι_emb.integral_map]
        exact integral_congr_ae (Filter.Eventually.of_forall hψY_apply)
      rw [← h1, integral_map ht.aemeasurable hψY_meas.aestronglyMeasurable,
        TauCeti.MeasureTheory.integral_withDensity_ofReal (ρ := fun x : X ↦ f x)
          f.continuous.measurable.aemeasurable (Filter.Eventually.of_forall hf_nonneg)]
      refine setIntegral_congr_fun (hU.measurableSet.preimage ht.measurable) fun x _ ↦ ?_
      change f x • ψY (t x) = ψY (t x) * f x
      ring
    have h_rhs_int : ∫ w : UZ, ψ w ∂(Measure.comap ι μ₂') =
        ∫ y in U, (∫ x, hfψ x ∂fam y) ∂ν := by
      have h2 : ∫ y : Y, ψY y ∂μ₂' = ∫ w : UZ, ψ w ∂(Measure.comap ι μ₂') := by
        conv_lhs => rw [← h_map_comap₂]
        rw [hι_emb.integral_map]
        exact integral_congr_ae (Filter.Eventually.of_forall hψY_apply)
      rw [← h2, TauCeti.MeasureTheory.integral_withDensity_ofReal
        hΦ_meas.aemeasurable (Filter.Eventually.of_forall hΦ_nonneg)]
      refine setIntegral_congr_fun hU.measurableSet fun y hy ↦ ?_
      have h_ae : ∀ᵐ x ∂fam y, t x = y := by
        rw [ae_iff]
        exact h.measure_compl_fiber_eq_zero hy
      have h_fib : ∫ x, hfψ x ∂fam y = ψY y * ∫ x, f x ∂fam y := by
        calc ∫ x, hfψ x ∂fam y
          _ = ∫ x, (ψY y * f x) ∂fam y :=
              integral_congr_ae (h_ae.mono fun x hx ↦ by change ψY (t x) * f x = _; rw [hx])
          _ = ψY y * ∫ x, f x ∂fam y := integral_const_mul _ _
      simp only [Φ, indicator_of_mem hy, smul_eq_mul, h_fib]
      ring
    rw [h_lhs_int, h_rhs_int]
    exact h.setIntegral_preimage_open_eq hfψ
  have h_meas_eq : μ₁' = μ₂' := by
    rw [← h_map_comap₁, ← h_map_comap₂, h_comap_eq]
  have hB_eval := congr_arg (fun m : Measure Y ↦ m B) h_meas_eq
  dsimp only [μ₁', μ₂'] at hB_eval
  rw [Measure.map_apply ht.measurable hB, withDensity_apply _ (hB.preimage ht.measurable),
    Measure.restrict_restrict (hB.preimage ht.measurable),
    inter_eq_self_of_subset_left (preimage_mono hBU),
    withDensity_apply _ hB, Measure.restrict_restrict hB, inter_eq_self_of_subset_left hBU]
    at hB_eval
  rw [hB_eval]
  exact setLIntegral_congr_fun hB fun y hy ↦ by simp [Φ, hBU hy]

/-- **Fiberwise set-integral disintegration on Borel subsets**: for a Tjur decomposition on an
open set `U ⊆ Y` (with second-countable locally compact Hausdorff Borel source `X`,
second-countable Hausdorff Borel target `Y`, finite `μ`, and compactly finite `ν`), the
disintegration identity holds over `t ⁻¹' B` and `B` for every Borel subset `B ⊆ U` and every
`f : C_c(X, ℝ)`. -/
theorem IsTjurDecomposition.setIntegral_fiber_eq {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} {U : Set Y} {fam : Y → Measure X}
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    (h : IsTjurDecomposition μ t U fam ν) (hU : IsOpen U) (ht : Continuous t)
    (f : C_c(X, ℝ)) {B : Set Y} (hB : MeasurableSet B) (hBU : B ⊆ U) :
    ∫ x in t ⁻¹' B, f x ∂μ = ∫ y in B, (∫ x, f x ∂fam y) ∂ν := by
  have h_nonneg : ∀ g : C_c(X, ℝ), (∀ x, 0 ≤ g x) →
      ∫ x in t ⁻¹' B, g x ∂μ = ∫ y in B, (∫ x, g x ∂fam y) ∂ν := fun g hg0 ↦ by
    have hg0' : (0 : X → ℝ) ≤ fun x ↦ g x := hg0
    have hg_int_X : IntegrableOn g (t ⁻¹' B) μ :=
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).integrableOn
    have hg_int_Y : IntegrableOn (fun y ↦ ∫ x, g x ∂fam y) B ν :=
      integrableOn_integral_fiber h hU ht g hB hBU
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
        hg_int_X.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_mem hB).mono fun y _ ↦ integral_nonneg hg0')
        hg_int_Y.aestronglyMeasurable,
      setLIntegral_fiber_eq_of_nonneg h hU ht g hg0 hB hBU]
  let fPos : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ max (f x) 0, f.continuous.max continuous_const⟩,
      f.hasCompactSupport.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro hfx
        simp [hfx] at hx⟩
  let fNeg : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ max (-f x) 0, f.continuous.neg.max continuous_const⟩,
      f.hasCompactSupport.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro hfx
        simp [hfx] at hx⟩
  have hf_decomp : ∀ x : X, f x = fPos x - fNeg x := fun x ↦ by
    change f x = max (f x) 0 - max (-f x) 0
    rcases le_total 0 (f x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
  have hPos_int_X : IntegrableOn fPos (t ⁻¹' B) μ :=
    (fPos.continuous.integrable_of_hasCompactSupport fPos.hasCompactSupport).integrableOn
  have hNeg_int_X : IntegrableOn fNeg (t ⁻¹' B) μ :=
    (fNeg.continuous.integrable_of_hasCompactSupport fNeg.hasCompactSupport).integrableOn
  have hPos_int_Y : IntegrableOn (fun y ↦ ∫ x, fPos x ∂fam y) B ν :=
    integrableOn_integral_fiber h hU ht fPos hB hBU
  have hNeg_int_Y : IntegrableOn (fun y ↦ ∫ x, fNeg x ∂fam y) B ν :=
    integrableOn_integral_fiber h hU ht fNeg hB hBU
  have h_lhs : ∫ x in t ⁻¹' B, f x ∂μ =
      ∫ x in t ⁻¹' B, fPos x ∂μ - ∫ x in t ⁻¹' B, fNeg x ∂μ := by
    calc ∫ x in t ⁻¹' B, f x ∂μ
      _ = ∫ x in t ⁻¹' B, (fPos x - fNeg x) ∂μ :=
          setIntegral_congr_fun (hB.preimage ht.measurable) fun x _ ↦ hf_decomp x
      _ = ∫ x in t ⁻¹' B, fPos x ∂μ - ∫ x in t ⁻¹' B, fNeg x ∂μ :=
          integral_sub hPos_int_X hNeg_int_X
  have h_rhs : ∫ y in B, (∫ x, f x ∂fam y) ∂ν =
      ∫ y in B, (∫ x, fPos x ∂fam y) ∂ν - ∫ y in B, (∫ x, fNeg x ∂fam y) ∂ν := by
    have h_fib_sub : ∀ y ∈ B,
        ∫ x, f x ∂fam y = ∫ x, fPos x ∂fam y - ∫ x, fNeg x ∂fam y := fun y hy ↦ by
      have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure (hBU hy)
      calc ∫ x, f x ∂fam y
        _ = ∫ x, (fPos x - fNeg x) ∂fam y :=
            integral_congr_ae (Filter.Eventually.of_forall hf_decomp)
        _ = ∫ x, fPos x ∂fam y - ∫ x, fNeg x ∂fam y :=
            integral_sub
              (fPos.continuous.integrable_of_hasCompactSupport fPos.hasCompactSupport)
              (fNeg.continuous.integrable_of_hasCompactSupport fNeg.hasCompactSupport)
    rw [setIntegral_congr_fun hB h_fib_sub, integral_sub hPos_int_Y hNeg_int_Y]
  rw [h_lhs, h_rhs, h_nonneg fPos (fun x ↦ le_max_right _ _),
    h_nonneg fNeg (fun x ↦ le_max_right _ _)]

end TjurDecompositionProperties

end MeasureTheory
