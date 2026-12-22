module

public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Determinantal Point Processes, Linear-Statistic Variance, and Fourier Projection Kernels

This module develops the foundational theory of determinantal point processes on locally finite
point configurations:

- `ProbabilityTheory.IsHermitianKernel`, `ProbabilityTheory.IsReproducingKernel`: Hermitian
  symmetry `K x y = starRingEnd ℂ (K y x)` and `L²(μ)` reproducing idempotence
  `∫ z, K x z * K z y ∂μ = K x y` with diagonal norm-square identity
  `∫ z, ‖K x z‖ ^ 2 ∂μ = (K x x).re`.
- `ProbabilityTheory.complexFactorialIntegral`, `ProbabilityTheory.IsDeterminantalPointProcess`:
  complex-valued `n`-th factorial moment functional on measures and determinantal point processes
  whose `n`-point correlation functions are given by determinants
  `(Matrix.of fun i j ↦ K (x i) (x j)).det`.
- `ProbabilityTheory.pointConfigLinearStat`,
  `ProbabilityTheory.IsDeterminantalPointProcess.integral_pointConfigLinearStat`,
  `ProbabilityTheory.IsDeterminantalPointProcess.variance_pointConfigLinearStat`: linear statistics
  `∑_{x ∈ ω} f(x)` of bounded compactly supported measurable observables `f : E → ℝ`, their first
  moment `∫ x, f x * (K x x).re ∂μ`, and the reproducing Hermitian variance identity
  `variance (pointConfigLinearStat f) P =
    (1 / 2) * ∫ p, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)`.
- `ProbabilityTheory.fourierIndicatorKernel`: translation-invariant Fourier projection kernel
  `𝓕 (A.indicator (fun _ ↦ (1 : ℂ))) (x - y)` on `ℝ` for finite-measure Borel sets `A`, proved
  jointly continuous, bounded by `volume.real A`, Hermitian, and reproducing via Plancherel's
  theorem.
- Domain-authentic positive and negative witnesses (`isDeterminantalPointProcess_dirac_empty_zero`,
  `not_isReproducingKernel_two_smul_fourierIndicatorKernel_Icc`).

## Main declarations

- `ProbabilityTheory.IsHermitianKernel`, `ProbabilityTheory.isHermitianKernel_def`,
  `ProbabilityTheory.isHermitianKernel_iff`, `ProbabilityTheory.IsHermitianKernel.norm_symm`.
- `ProbabilityTheory.IsReproducingKernel`, `ProbabilityTheory.isReproducingKernel_def`,
  `ProbabilityTheory.isReproducingKernel_iff`,
  `ProbabilityTheory.IsReproducingKernel.integral_normSq_eq`.
- `ProbabilityTheory.complexFactorialIntegral`, `ProbabilityTheory.complexFactorialIntegral_def`,
  `ProbabilityTheory.complexFactorialIntegral_ofReal`,
  `ProbabilityTheory.IsDeterminantalPointProcess`,
  `ProbabilityTheory.isDeterminantalPointProcess_def`,
  `ProbabilityTheory.isDeterminantalPointProcess_iff`.
- `ProbabilityTheory.pointConfigLinearStat`, `ProbabilityTheory.pointConfigLinearStat_def`,
  `ProbabilityTheory.pointConfigLinearStat_zero`,
  `ProbabilityTheory.IsDeterminantalPointProcess.integral_pointConfigLinearStat`,
  `ProbabilityTheory.IsDeterminantalPointProcess.variance_pointConfigLinearStat`.
- `ProbabilityTheory.fourierIndicatorKernel`, `ProbabilityTheory.fourierIndicatorKernel_def`,
  `ProbabilityTheory.fourierIndicatorKernel_empty`,
  `ProbabilityTheory.continuous_fourierIndicatorKernel`,
  `ProbabilityTheory.norm_fourierIndicatorKernel_le`,
  `ProbabilityTheory.isHermitianKernel_fourierIndicatorKernel`,
  `ProbabilityTheory.isReproducingKernel_fourierIndicatorKernel`.
- `ProbabilityTheory.isDeterminantalPointProcess_dirac_empty_zero`,
  `ProbabilityTheory.not_isReproducingKernel_two_smul_fourierIndicatorKernel_Icc`.

## References

* Zhaofeng Lin, Yanqi Qiu, Kai Wang, *Number rigid determinantal point processes induced by
  generalized Cantor sets*, arXiv:2407.14168 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal FourierTransform NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Hermitian and reproducing kernels -/

section KernelPredicates

/-- A complex-valued kernel `K : E → E → ℂ` is Hermitian if `K x y = starRingEnd ℂ (K y x)` for
all `x, y : E`. -/
def IsHermitianKernel {E : Type*} (K : E → E → ℂ) : Prop :=
  ∀ x y, K x y = starRingEnd ℂ (K y x)

/-- Defining equation for `IsHermitianKernel`. -/
theorem isHermitianKernel_def {E : Type*} (K : E → E → ℂ) :
    IsHermitianKernel K = ∀ x y, K x y = starRingEnd ℂ (K y x) :=
  rfl

/-- Characterization of `IsHermitianKernel` by conjugate symmetry. -/
@[grind =]
theorem isHermitianKernel_iff {E : Type*} {K : E → E → ℂ} :
    IsHermitianKernel K ↔ ∀ x y, K x y = starRingEnd ℂ (K y x) :=
  Iff.rfl

/-- The modulus of a Hermitian kernel is symmetric: `‖K x y‖ = ‖K y x‖`. -/
theorem IsHermitianKernel.norm_symm {E : Type*} {K : E → E → ℂ} (hK : IsHermitianKernel K)
    (x y : E) : ‖K x y‖ = ‖K y x‖ := by
  rw [hK x y, Complex.norm_conj]

private lemma IsHermitianKernel.ofReal_re_diag {E : Type*} {K : E → E → ℂ}
    (hK : IsHermitianKernel K) (x : E) : ((K x x).re : ℂ) = K x x := by
  have hconj : starRingEnd ℂ (K x x) = K x x := (hK x x).symm
  have him : (K x x).im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl him.symm

/-- A complex-valued kernel `K : E → E → ℂ` is reproducing with respect to a measure `μ` if
`∫ z, K x z * K z y ∂μ = K x y` for all `x, y : E`. -/
def IsReproducingKernel {E : Type*} [MeasurableSpace E] (μ : Measure E) (K : E → E → ℂ) : Prop :=
  ∀ x y, ∫ z, K x z * K z y ∂μ = K x y

/-- Defining equation for `IsReproducingKernel`. -/
theorem isReproducingKernel_def {E : Type*} [MeasurableSpace E] (μ : Measure E) (K : E → E → ℂ) :
    IsReproducingKernel μ K = ∀ x y, ∫ z, K x z * K z y ∂μ = K x y :=
  rfl

/-- Characterization of `IsReproducingKernel` by the convolution idempotence identity. -/
@[grind =]
theorem isReproducingKernel_iff {E : Type*} [MeasurableSpace E] {μ : Measure E} {K : E → E → ℂ} :
    IsReproducingKernel μ K ↔ ∀ x y, ∫ z, K x z * K z y ∂μ = K x y :=
  Iff.rfl

/-- For a Hermitian reproducing kernel `K`, the `L²(μ)` norm squared of `z ↦ K x z` equals the
real diagonal `(K x x).re`. -/
theorem IsReproducingKernel.integral_normSq_eq {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {K : E → E → ℂ} (hHerm : IsHermitianKernel K)
    (hRepr : IsReproducingKernel μ K) (x : E) :
    ∫ z, ‖K x z‖ ^ 2 ∂μ = (K x x).re := by
  have h1 : ∫ z, K x z * K z x ∂μ = K x x := hRepr x x
  have h2 : (fun z ↦ K x z * K z x) = fun z ↦ ((‖K x z‖ ^ 2 : ℝ) : ℂ) := by
    ext z
    rw [hHerm z x, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h2, integral_complex_ofReal] at h1
  exact congrArg Complex.re h1

end KernelPredicates

/-! ### Determinantal point processes -/

section DeterminantalPointProcess

/-- Complex-valued `n`-th factorial moment functional of `φ : (Fin n → X) → ℂ` against a measure
`ξ : Measure X`, defined via real and imaginary parts of `MeasureTheory.factorialIntegral`. -/
def complexFactorialIntegral {X : Type*} [MeasurableSpace X] (n : ℕ) (ξ : Measure X)
    (φ : (Fin n → X) → ℂ) : ℂ :=
  (MeasureTheory.factorialIntegral n ξ (fun x ↦ (φ x).re) : ℂ) +
    Complex.I * (MeasureTheory.factorialIntegral n ξ (fun x ↦ (φ x).im) : ℂ)

/-- Defining equation for `complexFactorialIntegral`. -/
theorem complexFactorialIntegral_def {X : Type*} [MeasurableSpace X] (n : ℕ) (ξ : Measure X)
    (φ : (Fin n → X) → ℂ) :
    complexFactorialIntegral n ξ φ =
      (MeasureTheory.factorialIntegral n ξ (fun x ↦ (φ x).re) : ℂ) +
        Complex.I * (MeasureTheory.factorialIntegral n ξ (fun x ↦ (φ x).im) : ℂ) :=
  rfl

/-- On real-valued test functions `x ↦ (f x : ℂ)`, `complexFactorialIntegral` reduces to the
real `MeasureTheory.factorialIntegral`. -/
theorem complexFactorialIntegral_ofReal {X : Type*} [MeasurableSpace X] (n : ℕ) (ξ : Measure X)
    (f : (Fin n → X) → ℝ) :
    complexFactorialIntegral n ξ (fun x ↦ (f x : ℂ)) =
      (MeasureTheory.factorialIntegral n ξ f : ℂ) := by
  have h0 : MeasureTheory.factorialIntegral n ξ (fun _ : Fin n → X ↦ (0 : ℝ)) = 0 := by
    rw [MeasureTheory.factorialIntegral_def]
    simp only [ENNReal.ofReal_zero, neg_zero, sub_self]
  simp [complexFactorialIntegral_def, h0]

/-- A probability measure `P` on `PointConfig E` is a determinantal point process with reference
measure `μ` and correlation kernel `K` if for every `n ≥ 1` and every bounded compactly supported
measurable `φ : (Fin n → E) → ℂ`, `ω ↦ complexFactorialIntegral n ω.toMeasure φ` is `P`-integrable
and has expectation `∫ x, φ x * (Matrix.of fun i j ↦ K (x i) (x j)).det ∂(Measure.pi fun _ ↦ μ)`. -/
def IsDeterminantalPointProcess {E : Type*} [TopologicalSpace E] [Bornology E]
    [MeasurableSpace E] (P : Measure (PointConfig E))
    (μ : Measure E) (K : E → E → ℂ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (φ : (Fin n → E) → ℂ),
    Measurable φ → HasCompactSupport φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
    Integrable (fun ω : PointConfig E ↦ complexFactorialIntegral n ω.toMeasure φ) P ∧
      ∫ ω : PointConfig E, complexFactorialIntegral n ω.toMeasure φ ∂P =
        ∫ x : Fin n → E, φ x * (Matrix.of fun i j ↦ K (x i) (x j)).det
          ∂(Measure.pi fun _ : Fin n ↦ μ)

/-- Defining equation for `IsDeterminantalPointProcess`. -/
theorem isDeterminantalPointProcess_def {E : Type*} [TopologicalSpace E] [Bornology E]
    [MeasurableSpace E] (P : Measure (PointConfig E))
    (μ : Measure E) (K : E → E → ℂ) :
    IsDeterminantalPointProcess P μ K =
      ∀ (n : ℕ), 0 < n → ∀ (φ : (Fin n → E) → ℂ),
        Measurable φ → HasCompactSupport φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
        Integrable (fun ω : PointConfig E ↦ complexFactorialIntegral n ω.toMeasure φ) P ∧
          ∫ ω : PointConfig E, complexFactorialIntegral n ω.toMeasure φ ∂P =
            ∫ x : Fin n → E, φ x * (Matrix.of fun i j ↦ K (x i) (x j)).det
              ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  rfl

/-- Characterization of `IsDeterminantalPointProcess` via its `n`-point determinantal correlation
identities. -/
@[grind =]
theorem isDeterminantalPointProcess_iff {E : Type*} [TopologicalSpace E] [Bornology E]
    [MeasurableSpace E] {P : Measure (PointConfig E)}
    {μ : Measure E} {K : E → E → ℂ} :
    IsDeterminantalPointProcess P μ K ↔
      ∀ (n : ℕ), 0 < n → ∀ (φ : (Fin n → E) → ℂ),
        Measurable φ → HasCompactSupport φ → (∃ C, ∀ x, ‖φ x‖ ≤ C) →
        Integrable (fun ω : PointConfig E ↦ complexFactorialIntegral n ω.toMeasure φ) P ∧
          ∫ ω : PointConfig E, complexFactorialIntegral n ω.toMeasure φ ∂P =
            ∫ x : Fin n → E, φ x * (Matrix.of fun i j ↦ K (x i) (x j)).det
              ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  Iff.rfl

end DeterminantalPointProcess

/-! ### Linear statistics and variance formula -/

section LinearStatistics

/-- Linear statistic `∑_{x ∈ ω} f(x)` of a real observable `f : E → ℝ` evaluated on a point
configuration `ω : PointConfig E`. -/
def pointConfigLinearStat {E : Type*} [Bornology E] [MeasurableSpace E]
    (f : E → ℝ) (ω : PointConfig E) : ℝ :=
  ∫ x, f x ∂ω.toMeasure

/-- Defining equation for `pointConfigLinearStat`. -/
theorem pointConfigLinearStat_def {E : Type*} [Bornology E] [MeasurableSpace E]
    (f : E → ℝ) (ω : PointConfig E) :
    pointConfigLinearStat f ω = ∫ x, f x ∂ω.toMeasure :=
  rfl

/-- The linear statistic of the zero observable vanishes on every point configuration. -/
@[simp]
theorem pointConfigLinearStat_zero {E : Type*} [Bornology E] [MeasurableSpace E]
    (ω : PointConfig E) :
    pointConfigLinearStat (0 : E → ℝ) ω = 0 := by
  simp [pointConfigLinearStat_def]

private lemma integrable_of_hasCompactSupport_pointConfig {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) (ω : PointConfig E) :
    Integrable f ω.toMeasure := by
  let S := tsupport f
  have hS_comp : IsCompact S := hf_supp
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have hS_fin : ω.toMeasure S < ∞ := by
    rw [ω.toMeasure_apply hS_meas]
    exact ENat.toENNReal_lt_top.mpr
      (encard_lt_top_iff.mpr (ω.finite_inter hS_comp.isBounded))
  refine Integrable.mono' ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas)
    hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]; exact hf_bdd x
  · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [indicator_of_notMem hx, hfx, norm_zero]

private lemma pointConfigLinearStat_eq_factorialIntegral_one {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) (ω : PointConfig E) :
    pointConfigLinearStat f ω =
      MeasureTheory.factorialIntegral 1 ω.toMeasure (fun z : Fin 1 → E ↦ f (z 0)) := by
  rw [pointConfigLinearStat_def,
    MeasureTheory.factorialIntegral_one ω.toMeasure
      (integrable_of_hasCompactSupport_pointConfig hf_meas hf_supp hf_bdd ω)]

private lemma hasCompactSupport_finOne_comp {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : E → ℝ} (hf_supp : HasCompactSupport f) :
    HasCompactSupport (fun z : Fin 1 → E ↦ (f (z 0) : ℂ)) := by
  let e : E → (Fin 1 → E) := fun x _ ↦ x
  have he_cont : Continuous e := continuous_pi fun _ ↦ continuous_id
  have hsub : tsupport (fun z : Fin 1 → E ↦ (f (z 0) : ℂ)) ⊆ e '' tsupport f := by
    refine closure_minimal ?_ (hf_supp.image he_cont).isClosed
    rintro z hz
    rw [mem_support] at hz
    have hfz : z 0 ∈ support f := fun h0 ↦ hz (by simp [h0])
    refine ⟨z 0, subset_tsupport f hfz, ?_⟩
    ext i; fin_cases i; rfl
  exact (hf_supp.image he_cont).of_isClosed_subset (isClosed_tsupport _) hsub

private lemma hasCompactSupport_finTwo_mul {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : E → ℝ} (hf_supp : HasCompactSupport f) :
    HasCompactSupport (fun z : Fin 2 → E ↦ ((f (z 0) * f (z 1) : ℝ) : ℂ)) := by
  let e : E × E → (Fin 2 → E) := fun p ↦ ![p.1, p.2]
  have he_cont : Continuous e :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have hprod_comp : IsCompact (tsupport f ×ˢ tsupport f) := hf_supp.prod hf_supp
  have hsub : tsupport (fun z : Fin 2 → E ↦ ((f (z 0) * f (z 1) : ℝ) : ℂ)) ⊆
      e '' (tsupport f ×ˢ tsupport f) := by
    refine closure_minimal ?_ (hprod_comp.image he_cont).isClosed
    rintro z hz
    rw [mem_support] at hz
    have hz0 : z 0 ∈ support f := fun h0 ↦ hz (by simp [h0])
    have hz1 : z 1 ∈ support f := fun h1 ↦ hz (by simp [h1])
    refine ⟨(z 0, z 1), ⟨subset_tsupport f hz0, subset_tsupport f hz1⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  exact (hprod_comp.image he_cont).of_isClosed_subset (isClosed_tsupport _) hsub

private lemma pointConfigLinearStat_sq_eq {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf_supp : HasCompactSupport f)
    (ω : PointConfig E) :
    (pointConfigLinearStat f ω) ^ 2 =
      pointConfigLinearStat (fun x ↦ f x ^ 2) ω +
        MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) := by
  classical
  let S := tsupport f
  have hS_fin : (ω.pts ∩ S).Finite := ω.finite_inter hf_supp.isBounded
  let t : Finset E := hS_fin.toFinset
  have ht_mem (x : E) : x ∈ t ↔ x ∈ ω.pts ∩ S := hS_fin.mem_toFinset
  have hrest : ω.toMeasure.restrict S = ∑ x ∈ t, Measure.dirac x := by
    ext A hA
    have hsum_dirac : (∑ x ∈ t, Measure.dirac x) A = ∑ x ∈ t, Measure.dirac x A := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [Measure.restrict_apply hA, ω.toMeasure_apply (hA.inter hf_supp.measurableSet), hsum_dirac]
    simp_rw [Measure.dirac_apply' _ hA]
    have hset : ω.pts ∩ (A ∩ S) = (t.filter (· ∈ A) : Set E) := by
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, ht_mem, mem_inter_iff]
      tauto
    rw [hset, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have h1 : pointConfigLinearStat f ω = ∑ x ∈ t, f x := by
    have hind : S.indicator f = f := indicator_eq_self.mpr fun x hx ↦ subset_tsupport f hx
    rw [pointConfigLinearStat_def, ← hind, integral_indicator hf_supp.measurableSet,
      hrest, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [integral_dirac f x, indicator_of_mem ((ht_mem x).mp hx).2]
  have h2 : pointConfigLinearStat (fun x ↦ f x ^ 2) ω = ∑ x ∈ t, f x ^ 2 := by
    have hind : S.indicator (fun x ↦ f x ^ 2) = fun x ↦ f x ^ 2 :=
      indicator_eq_self.mpr fun x hx ↦ by
        have hx0 : f x ≠ 0 := by simpa [Function.mem_support] using hx
        exact subset_tsupport f (Function.mem_support.mpr hx0)
    rw [pointConfigLinearStat_def, ← hind, integral_indicator hf_supp.measurableSet,
      hrest, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [integral_dirac (fun y ↦ f y ^ 2) x, indicator_of_mem ((ht_mem x).mp hx).2]
  have hfact :
      MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) =
        ∑ e : Fin 2 ↪ t, f (e 0).val * f (e 1).val := by
    have hrest_fact :
        MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) =
          MeasureTheory.factorialIntegral 2 (ω.toMeasure.restrict S)
            (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) := by
      simp only [MeasureTheory.factorialIntegral_def, MeasureTheory.factorialLIntegral_two]
      congr 2 <;>
      · rw [← lintegral_indicator hf_supp.measurableSet]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx, Measure.restrict_restrict (measurableSet_singleton x).compl,
            Set.inter_comm {x}ᶜ S,
            ← setLIntegral_indicator hf_supp.measurableSet]
          refine setLIntegral_congr_fun (measurableSet_singleton x).compl fun y _ ↦ ?_
          by_cases hy : y ∈ S <;> simp [S, hy, image_eq_zero_of_notMem_tsupport]
        · rw [indicator_of_notMem hx]
          exact setLIntegral_eq_zero (measurableSet_singleton x).compl fun y _ ↦ by
            simp [S, hx, image_eq_zero_of_notMem_tsupport]
    rw [hrest_fact, hrest]
    exact MeasureTheory.factorialIntegral_finsetSum_dirac 2 (fun _ _ _ _ h ↦ h)
      (fun z ↦ f (z 0) * f (z 1))
  rw [h1, h2, hfact, sq, Finset.sum_mul_sum]
  have hsplit : (∑ x ∈ t, ∑ y ∈ t, f x * f y) =
      (∑ x ∈ t, f x ^ 2) + ∑ p ∈ t.offDiag, f p.1 * f p.2 := by
    rw [← Finset.sum_product']
    have hpart : t ×ˢ t = (t.image fun x ↦ (x, x)) ∪ t.offDiag := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_image,
        Finset.mem_offDiag, Prod.mk.injEq]
      grind
    have hdisj : Disjoint (t.image fun x ↦ (x, x)) t.offDiag := by
      rw [Finset.disjoint_left]; simp
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h ↦ (Prod.mk.inj h).1)]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ (sq (f x)).symm
  rw [hsplit]
  congr 1
  symm
  refine Finset.sum_bij
    (fun (e : Fin 2 ↪ t) _ ↦ ((e 0).val, (e 1).val))
    (fun e _ ↦ Finset.mem_offDiag.mpr ⟨(e 0).property, (e 1).property, fun h ↦ by
      have h01 : (0 : Fin 2) = 1 := e.injective (Subtype.ext h)
      exact absurd h01 (by decide)⟩)
    (fun e₁ _ e₂ _ heq ↦ by
      apply Function.Embedding.ext; intro i
      fin_cases i
      · exact Subtype.ext (congrArg Prod.fst heq)
      · exact Subtype.ext (congrArg Prod.snd heq))
    (fun p hp ↦ by
      rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
      let e : Fin 2 ↪ t := ⟨![⟨p.1, hp1⟩, ⟨p.2, hp2⟩], fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all⟩
      exact ⟨e, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **First moment of linear statistics for a determinantal point process.** For any real-valued
measurable bounded compactly supported function `f : E → ℝ` whose diagonal `K x x` is integrable on
`tsupport f`, `pointConfigLinearStat f` is `P`-integrable with expectation
`∫ x, f x * (K x x).re ∂μ`. -/
theorem IsDeterminantalPointProcess.integral_pointConfigLinearStat {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure (PointConfig E)}
    {μ : Measure E} {K : E → E → ℂ}
    (hDPP : IsDeterminantalPointProcess P μ K) {f : E → ℝ} (hf_meas : Measurable f)
    (hf_supp : HasCompactSupport f) (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C)
    (hK_diag : IntegrableOn (fun x ↦ K x x) (tsupport f) μ) :
    Integrable (pointConfigLinearStat f) P ∧
      ∫ ω, pointConfigLinearStat f ω ∂P = ∫ x, f x * (K x x).re ∂μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  let φ₁ : (Fin 1 → E) → ℂ := fun z ↦ (f (z 0) : ℂ)
  have hφ₁_meas : Measurable φ₁ :=
    Complex.measurable_ofReal.comp (hf_meas.comp (measurable_pi_apply 0))
  have hφ₁_supp : HasCompactSupport φ₁ := hasCompactSupport_finOne_comp hf_supp
  have hφ₁_bdd : ∃ C', ∀ z, ‖φ₁ z‖ ≤ C' := ⟨C, fun z ↦ by simpa [φ₁] using hC (z 0)⟩
  obtain ⟨hint_c, heq_c⟩ := hDPP 1 Nat.zero_lt_one φ₁ hφ₁_meas hφ₁_supp hφ₁_bdd
  have hval (ω : PointConfig E) :
      complexFactorialIntegral 1 ω.toMeasure φ₁ = (pointConfigLinearStat f ω : ℂ) := by
    rw [complexFactorialIntegral_ofReal,
      pointConfigLinearStat_eq_factorialIntegral_one hf_meas hf_supp hC ω]
  simp_rw [hval] at hint_c heq_c
  have hint : Integrable (pointConfigLinearStat f) P := by
    have hre := Complex.reCLM.integrable_comp hint_c
    simpa using hre
  refine ⟨hint, ?_⟩
  rw [integral_complex_ofReal] at heq_c
  have heq_re := congrArg Complex.re heq_c
  dsimp only [Complex.ofReal_re] at heq_re
  rw [heq_re]
  have hpi : (∫ z : Fin 1 → E, φ₁ z * (Matrix.of fun i j : Fin 1 ↦ K (z i) (z j)).det
      ∂(Measure.pi fun _ : Fin 1 ↦ μ)) = ∫ x : E, (f x : ℂ) * K x x ∂μ := by
    have hdet (z : Fin 1 → E) :
        (Matrix.of fun i j : Fin 1 ↦ K (z i) (z j)).det = K (z 0) (z 0) :=
      Matrix.det_fin_one _
    simp_rw [φ₁, hdet]
    exact (measurePreserving_funUnique μ (Fin 1)).integral_comp
      (MeasurableEquiv.funUnique (Fin 1) E).measurableEmbedding (fun x : E ↦ (f x : ℂ) * K x x)
  rw [hpi]
  have hdiag_int : Integrable (fun x : E ↦ (f x : ℂ) * K x x) μ := by
    have hmul_S : IntegrableOn (fun x : E ↦ (f x : ℂ) * K x x) (tsupport f) μ :=
      hK_diag.bdd_mul (Complex.measurable_ofReal.comp hf_meas).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa using hC x)
    have hind : (tsupport f).indicator (fun x : E ↦ (f x : ℂ) * K x x) =
        fun x : E ↦ (f x : ℂ) * K x x := by
      ext x; by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    exact hind ▸ hmul_S.integrable_indicator hf_supp.measurableSet
  have hre_fn : (fun x : E ↦ ((f x : ℂ) * K x x).re) = fun x : E ↦ f x * (K x x).re := by
    ext x; simp
  rw [← hre_fn]
  exact (Complex.reCLM.integral_comp_comm hdiag_int).symm

/-- **Variance formula for linear statistics of a reproducing Hermitian determinantal process.**
When `K` is Hermitian, reproducing wrt `μ`, jointly measurable, locally integrable on the diagonal,
and square-integrable along slices `y ↦ ‖K x y‖ ^ 2`, every real-valued measurable bounded
compactly supported function `f : E → ℝ` satisfies
`variance (pointConfigLinearStat f) P =
  (1 / 2) * ∫ p, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)`. -/
theorem IsDeterminantalPointProcess.variance_pointConfigLinearStat {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure (PointConfig E)}
    [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ] {K : E → E → ℂ}
    (hDPP : IsDeterminantalPointProcess P μ K) (hHerm : IsHermitianKernel K)
    (hRepr : IsReproducingKernel μ K) (hK_meas : Measurable (Function.uncurry K))
    (hK_diag : ∀ B : Set E, IsCompact B → IntegrableOn (fun x ↦ K x x) B μ)
    (hK_slice : ∀ x : E, Integrable (fun y ↦ ‖K x y‖ ^ 2) μ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    variance (pointConfigLinearStat f) P =
      (1 / 2 : ℝ) * ∫ p : E × E, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
  obtain ⟨C₀, hC₀⟩ := hf_bdd
  let C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC (x : E) : ‖f x‖ ≤ C := (hC₀ x).trans (le_max_left C₀ 0)
  obtain ⟨hX_int, hX_mean⟩ := hDPP.integral_pointConfigLinearStat hf_meas hf_supp ⟨C, hC⟩
    (hK_diag (tsupport f) hf_supp)
  have hf2_meas : Measurable (fun x ↦ f x ^ 2) := hf_meas.pow_const 2
  have hf2_supp : HasCompactSupport (fun x ↦ f x ^ 2) := by
    convert hf_supp.mul_left (f := f) using 1
    ext x; simp [sq]
  have hf2_bdd : ∃ C', ∀ x, ‖f x ^ 2‖ ≤ C' := ⟨C ^ 2, fun x ↦ by
    rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
  obtain ⟨hX2_int, hX2_mean⟩ := hDPP.integral_pointConfigLinearStat hf2_meas hf2_supp hf2_bdd
    (hK_diag (tsupport (fun x ↦ f x ^ 2)) hf2_supp)
  let φ₂ : (Fin 2 → E) → ℂ := fun z ↦ ((f (z 0) * f (z 1) : ℝ) : ℂ)
  have hφ₂_meas : Measurable φ₂ := Complex.measurable_ofReal.comp
    ((hf_meas.comp (measurable_pi_apply 0)).mul (hf_meas.comp (measurable_pi_apply 1)))
  have hφ₂_supp : HasCompactSupport φ₂ := hasCompactSupport_finTwo_mul hf_supp
  have hφ₂_bdd : ∃ C', ∀ z, ‖φ₂ z‖ ≤ C' := ⟨C ^ 2, fun z ↦ by
    simp only [φ₂, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rw [sq]
    exact mul_le_mul (by simpa using hC (z 0)) (by simpa using hC (z 1))
      (abs_nonneg _) hC0⟩
  obtain ⟨hF2_c_int, hF2_c_mean⟩ := hDPP 2 (by decide) φ₂ hφ₂_meas hφ₂_supp hφ₂_bdd
  have hF2_val (ω : PointConfig E) :
      complexFactorialIntegral 2 ω.toMeasure φ₂ =
        (MeasureTheory.factorialIntegral 2 ω.toMeasure
          (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) : ℂ) :=
    complexFactorialIntegral_ofReal 2 ω.toMeasure (fun z ↦ f (z 0) * f (z 1))
  simp_rw [hF2_val] at hF2_c_int hF2_c_mean
  have hF2_int : Integrable
      (fun ω : PointConfig E ↦
        MeasureTheory.factorialIntegral 2 ω.toMeasure
          (fun z : Fin 2 → E ↦ f (z 0) * f (z 1))) P := by
    simpa using Complex.reCLM.integrable_comp hF2_c_int
  have hXsq_int : Integrable (fun ω ↦ pointConfigLinearStat f ω ^ 2) P := by
    have heq : (fun ω ↦ pointConfigLinearStat f ω ^ 2) =
        fun ω ↦ pointConfigLinearStat (fun x ↦ f x ^ 2) ω +
          MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) :=
      funext (pointConfigLinearStat_sq_eq hf_supp)
    rw [heq]; exact hX2_int.add hF2_int
  have hX_memLp2 : MemLp (pointConfigLinearStat f) 2 P :=
    (memLp_two_iff_integrable_sq hX_int.aestronglyMeasurable).mpr hXsq_int
  rw [variance_eq_sub hX_memLp2]
  simp only [Pi.pow_apply]
  have hXsq_mean : ∫ ω, pointConfigLinearStat f ω ^ 2 ∂P =
      (∫ x, f x ^ 2 * (K x x).re ∂μ) +
        ∫ ω, MeasureTheory.factorialIntegral 2 ω.toMeasure
          (fun z : Fin 2 → E ↦ f (z 0) * f (z 1)) ∂P := by
    simp_rw [pointConfigLinearStat_sq_eq hf_supp]
    rw [integral_add hX2_int hF2_int, hX2_mean]
  rw [integral_complex_ofReal] at hF2_c_mean
  have hF2_re := congrArg Complex.re hF2_c_mean
  dsimp only [Complex.ofReal_re] at hF2_re
  have hdet2 (p : E × E) :
      ((f p.1 * f p.2 : ℝ) : ℂ) *
          (Matrix.of fun i j : Fin 2 ↦ K (![p.1, p.2] i) (![p.1, p.2] j)).det =
        ((f p.1 * f p.2 * ((K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2) : ℝ) : ℂ) := by
    conv_lhs =>
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hHerm p.2 p.1, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← hHerm.ofReal_re_diag p.1, ← hHerm.ofReal_re_diag p.2]
    push_cast; ring
  have hF2_prod : (∫ z : Fin 2 → E, φ₂ z * (Matrix.of fun i j : Fin 2 ↦ K (z i) (z j)).det
      ∂(Measure.pi fun _ : Fin 2 ↦ μ)) =
      ∫ p : E × E, ((f p.1 * f p.2 * ((K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2) : ℝ) : ℂ)
        ∂(μ.prod μ) := by
    have hmp := measurePreserving_finTwoArrow μ
    rw [← hmp.integral_comp (MeasurableEquiv.finTwoArrow (α := E)).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hz : ![z 0, z 1] = z := by ext i; fin_cases i <;> rfl
    simpa [φ₂, hz] using hdet2 (z 0, z 1)
  rw [hF2_prod, integral_complex_ofReal] at hF2_re
  dsimp only [Complex.ofReal_re] at hF2_re
  let g1 : E → ℝ := fun x ↦ f x * (K x x).re
  have hg1_int : Integrable g1 μ := by
    have hdiag_S := hK_diag (tsupport f) hf_supp
    have hg1_S : IntegrableOn g1 (tsupport f) μ := by
      have hre_S : IntegrableOn (fun x ↦ (K x x).re) (tsupport f) μ :=
        Complex.reCLM.integrable_comp hdiag_S
      exact hre_S.bdd_mul hf_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa using hC x)
    have hge : (tsupport f).indicator g1 = g1 := by
      ext x; by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, g1, image_eq_zero_of_notMem_tsupport hx]
    exact hge ▸ hg1_S.integrable_indicator hf_supp.measurableSet
  have hdiag_fn : Integrable (fun x ↦ f x ^ 2 * (K x x).re) μ := by
    have heq : (fun x ↦ f x ^ 2 * (K x x).re) = fun x ↦ f x * g1 x := by
      ext x; simp [g1, sq, mul_assoc]
    rw [heq]
    exact hg1_int.bdd_mul hf_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hC x)
  have hK_norm_meas : Measurable (fun p : E × E ↦ ‖K p.1 p.2‖ ^ 2) :=
    (hK_meas.norm).pow_const 2
  have hf2K_int : Integrable (fun p : E × E ↦ f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    refine ⟨((hf2_meas.comp measurable_fst).mul hK_norm_meas).aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hnn : (fun p : E × E ↦ ‖f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2‖ₑ) =
        fun p : E × E ↦ ENNReal.ofReal (f p.1 ^ 2) * ENNReal.ofReal (‖K p.1 p.2‖ ^ 2) := by
      ext p
      have hnonneg : 0 ≤ f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 := by positivity
      rw [Real.eNorm_of_nonneg hnonneg, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [hnn, lintegral_prod]
    swap
    · exact ((hf2_meas.comp measurable_fst).ennreal_ofReal.mul
        (hK_norm_meas.ennreal_ofReal)).aemeasurable
    have hinner (x : E) :
        (∫⁻ y : E, ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (‖K x y‖ ^ 2) ∂μ) =
          ENNReal.ofReal (f x ^ 2 * (K x x).re) := by
      have hk_meas : Measurable (fun y : E ↦ ENNReal.ofReal (‖K x y‖ ^ 2)) :=
        (hK_norm_meas.comp measurable_prodMk_left).ennreal_ofReal
      calc
        (∫⁻ y : E, ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (‖K x y‖ ^ 2) ∂μ)
            = ENNReal.ofReal (f x ^ 2) * ∫⁻ y : E, ENNReal.ofReal (‖K x y‖ ^ 2) ∂μ :=
              lintegral_const_mul _ hk_meas
        _ = ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (∫ y : E, ‖K x y‖ ^ 2 ∂μ) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hK_slice x)
                (ae_of_all _ fun _ ↦ sq_nonneg _)]
        _ = ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (K x x).re := by
              rw [hRepr.integral_normSq_eq hHerm x]
        _ = ENNReal.ofReal (f x ^ 2 * (K x x).re) :=
              (ENNReal.ofReal_mul (sq_nonneg _)).symm
    simp_rw [hinner]
    have hnn_diag : 0 ≤ᵐ[μ] fun x : E ↦ f x ^ 2 * (K x x).re :=
      ae_of_all _ fun x ↦ by
        dsimp only
        rw [← hRepr.integral_normSq_eq hHerm x]
        exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hdiag_fn hnn_diag]
    exact ENNReal.ofReal_lt_top
  have hKf2_int : Integrable (fun p : E × E ↦ f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable
      hf2K_int
    refine hswap.congr (ae_of_all _ fun p ↦ ?_)
    simp [hHerm.norm_symm p.1 p.2]
  have hffK_int : Integrable (fun p : E × E ↦ f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2) (μ.prod μ) := by
    refine Integrable.mono' ((hf2K_int.add hKf2_int).const_mul (1 / 2 : ℝ))
      (((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)).mul
        hK_norm_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖K p.1 p.2‖)]
    have hab : |f p.1| * |f p.2| ≤ (1 / 2 : ℝ) * (f p.1 ^ 2 + f p.2 ^ 2) := by
      nlinarith [sq_nonneg (|f p.1| - |f p.2|), sq_abs (f p.1), sq_abs (f p.2)]
    calc |f p.1| * |f p.2| * ‖K p.1 p.2‖ ^ 2
        ≤ (1 / 2 : ℝ) * (f p.1 ^ 2 + f p.2 ^ 2) * ‖K p.1 p.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hab (sq_nonneg _)
      _ = (1 / 2 : ℝ) * (f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 + f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) := by ring
  have hg1g1_int : Integrable (fun p : E × E ↦ g1 p.1 * g1 p.2) (μ.prod μ) :=
    hg1_int.mul_prod hg1_int
  have hF2_split : (∫ p : E × E,
      f p.1 * f p.2 * ((K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2) ∂(μ.prod μ)) =
      (∫ x, f x * (K x x).re ∂μ) ^ 2 -
        ∫ p : E × E, f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
    have heq_fn : (fun p : E × E ↦
        f p.1 * f p.2 * ((K p.1 p.1).re * (K p.2 p.2).re - ‖K p.1 p.2‖ ^ 2)) =
        fun p : E × E ↦ g1 p.1 * g1 p.2 - f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2 := by
      ext p; simp only [g1]; ring
    rw [heq_fn, integral_sub hg1g1_int hffK_int, integral_prod_mul, sq]
  have hdiag_prod : (∫ x, f x ^ 2 * (K x x).re ∂μ) =
      ∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
    rw [integral_prod _ hf2K_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul, hRepr.integral_normSq_eq hHerm x]
  have hsymm_prod : (∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) =
      ∫ p : E × E, f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
    have hsw := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (fun p : E × E ↦ f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2)
    rw [← hsw]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp [hHerm.norm_symm p.1 p.2]
  rw [hXsq_mean, hF2_re, hF2_split, hX_mean, hdiag_prod]
  have hcomb : (∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) +
      ((∫ x, f x * (K x x).re ∂μ) ^ 2 -
        ∫ p : E × E, f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) -
      (∫ x, f x * (K x x).re ∂μ) ^ 2 =
      (1 / 2 : ℝ) * ((∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) +
        (∫ p : E × E, f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) -
        2 * ∫ p : E × E, f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) := by
    linarith [hsymm_prod]
  rw [hcomb]
  congr 1
  calc
    (∫ p : E × E, f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) +
        (∫ p : E × E, f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)) -
        2 * ∫ p : E × E, f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ)
      = (∫ p : E × E, (f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 + f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) ∂(μ.prod μ)) -
          ∫ p : E × E, 2 * (f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2) ∂(μ.prod μ) := by
          rw [← integral_add hf2K_int hKf2_int, ← integral_const_mul]
    _ = ∫ p : E × E,
          ((f p.1 ^ 2 * ‖K p.1 p.2‖ ^ 2 + f p.2 ^ 2 * ‖K p.1 p.2‖ ^ 2) -
            2 * (f p.1 * f p.2 * ‖K p.1 p.2‖ ^ 2)) ∂(μ.prod μ) :=
          (integral_sub (hf2K_int.add hKf2_int) (hffK_int.const_mul 2)).symm
    _ = ∫ p : E × E, (f p.1 - f p.2) ^ 2 * ‖K p.1 p.2‖ ^ 2 ∂(μ.prod μ) := by
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          ring

end LinearStatistics

/-! ### Fourier projection kernel on `ℝ` -/

section FourierProjectionKernel

/-- Translation-invariant Fourier projection kernel `K_A(x, y) = 𝓕 (1_A)(x - y)` on `ℝ`
associated to a subset `A ⊆ ℝ`. -/
def fourierIndicatorKernel (A : Set ℝ) (x y : ℝ) : ℂ :=
  𝓕 (A.indicator (fun _ : ℝ ↦ (1 : ℂ))) (x - y)

/-- Defining equation for `fourierIndicatorKernel`. -/
theorem fourierIndicatorKernel_def (A : Set ℝ) (x y : ℝ) :
    fourierIndicatorKernel A x y = 𝓕 (A.indicator (fun _ : ℝ ↦ (1 : ℂ))) (x - y) :=
  rfl

/-- The Fourier projection kernel associated to the empty set vanishes identically. -/
@[simp]
theorem fourierIndicatorKernel_empty (x y : ℝ) :
    fourierIndicatorKernel ∅ x y = 0 := by
  simp [fourierIndicatorKernel_def, Real.fourier_real_eq]

private lemma integrable_indicator_one_complex {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) :
    Integrable (A.indicator (fun _ : ℝ ↦ (1 : ℂ))) volume :=
  (integrableOn_const hA_fin.ne).integrable_indicator hA

/-- For any finite-measure Borel set `A ⊆ ℝ`, `fourierIndicatorKernel A` is jointly continuous on
`ℝ × ℝ`. -/
theorem continuous_fourierIndicatorKernel {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) :
    Continuous (Function.uncurry (fourierIndicatorKernel A)) := by
  have hcont : Continuous (𝓕 (A.indicator (fun _ : ℝ ↦ (1 : ℂ)))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_indicator_one_complex hA hA_fin)
  exact hcont.comp (continuous_fst.sub continuous_snd)

/-- For any finite-measure Borel set `A ⊆ ℝ`, `‖fourierIndicatorKernel A x y‖ ≤ volume.real A`. -/
theorem norm_fourierIndicatorKernel_le {A : Set ℝ} (hA : MeasurableSet A)
    (_hA_fin : volume A < ∞) (x y : ℝ) :
    ‖fourierIndicatorKernel A x y‖ ≤ volume.real A := by
  rw [fourierIndicatorKernel_def]
  refine (Real.norm_fourier_le_integral_norm _ (x - y)).trans_eq ?_
  have hnorm : (fun v : ℝ ↦ ‖A.indicator (fun _ : ℝ ↦ (1 : ℂ)) v‖) = A.indicator (1 : ℝ → ℝ) := by
    ext v; by_cases hv : v ∈ A <;> simp [hv]
  rw [hnorm, integral_indicator_one hA]

/-- For any finite-measure Borel set `A ⊆ ℝ`, `fourierIndicatorKernel A` is Hermitian. -/
theorem isHermitianKernel_fourierIndicatorKernel {A : Set ℝ} (_hA : MeasurableSet A)
    (_hA_fin : volume A < ∞) :
    IsHermitianKernel (fourierIndicatorKernel A) := by
  intro x y
  simp only [fourierIndicatorKernel_def, Real.fourier_real_eq]
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [Circle.smul_def, map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
    neg_neg, smul_eq_mul]
  have hconj_ind : starRingEnd ℂ (A.indicator (fun _ : ℝ ↦ (1 : ℂ)) v) =
      A.indicator (fun _ : ℝ ↦ (1 : ℂ)) v := by
    by_cases hv : v ∈ A <;> simp [hv]
  rw [hconj_ind]
  refine congrArg (fun t : ℝ ↦ (Real.fourierChar t : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) v) ?_
  ring

private lemma fourier_char_mul_indicator_eq {A : Set ℝ} (w z : ℝ) :
    𝓕 (fun u : ℝ ↦ (Real.fourierChar (u * w) : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u) z =
      fourierIndicatorKernel A z w := by
  simp only [fourierIndicatorKernel_def, Real.fourier_real_eq, Circle.smul_def, smul_eq_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hch : (Real.fourierChar (-(u * z)) : ℂ) * (Real.fourierChar (u * w) : ℂ) =
      (Real.fourierChar (-(u * (z - w))) : ℂ) := by
    rw [← Circle.coe_mul (Real.fourierChar _) (Real.fourierChar _), ← AddChar.map_add_eq_mul]
    congr 2; ring
  rw [← mul_assoc, hch]

private lemma memLp_two_char_mul_indicator {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) (w : ℝ) :
    MemLp (fun u : ℝ ↦ (Real.fourierChar (u * w) : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u)
      2 volume := by
  have hχ := integrable_indicator_one_complex hA hA_fin
  have hc : Continuous fun u : ℝ ↦ (Real.fourierChar (u * w) : ℂ) := by fun_prop
  have hm : AEStronglyMeasurable
      (fun u : ℝ ↦ (Real.fourierChar (u * w) : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u)
      volume :=
    hc.aestronglyMeasurable.mul hχ.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine Integrable.mono' hχ.norm (hm.norm.pow 2) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, sq_abs, norm_mul, Circle.norm_coe, one_mul, sq]
  have hle : ‖A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u‖ ≤ 1 := by
    by_cases hu : u ∈ A <;> simp [hu]
  exact (mul_le_mul_of_nonneg_right hle
    (norm_nonneg (A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u))).trans_eq (one_mul _)

private lemma integrable_char_mul_indicator {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) (w : ℝ) :
    Integrable
      (fun u : ℝ ↦ (Real.fourierChar (u * w) : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u)
      volume := by
  have hχ := integrable_indicator_one_complex hA hA_fin
  have hc : Continuous fun u : ℝ ↦ (Real.fourierChar (u * w) : ℂ) := by fun_prop
  refine Integrable.mono' hχ.norm (hc.aestronglyMeasurable.mul hχ.aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- For any finite-measure Borel set `A ⊆ ℝ`, `fourierIndicatorKernel A` is a reproducing kernel
with respect to Lebesgue measure `volume` on `ℝ` (by Plancherel's theorem on `L¹ ∩ L²`). -/
theorem isReproducingKernel_fourierIndicatorKernel {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) :
    IsReproducingKernel volume (fourierIndicatorKernel A) := by
  intro x y
  let f : ℝ → ℂ := fun u ↦ (Real.fourierChar (u * y) : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u
  let g : ℝ → ℂ := fun u ↦ (Real.fourierChar (u * x) : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u
  have hf1 : Integrable f volume := integrable_char_mul_indicator hA hA_fin y
  have hg1 : Integrable g volume := integrable_char_mul_indicator hA hA_fin x
  have hf2 : MemLp f 2 volume := memLp_two_char_mul_indicator hA hA_fin y
  have hg2 : MemLp g 2 volume := memLp_two_char_mul_indicator hA hA_fin x
  have hplanch := MeasureTheory.Lp.inner_fourier_eq (hg2.toLp g) (hf2.toLp f)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hplanch
  have hlhs : (∫ z : ℝ, inner ℂ ((𝓕 (hg2.toLp g) : Lp ℂ 2 volume) z)
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) z)) =
      ∫ z : ℝ, fourierIndicatorKernel A x z * fourierIndicatorKernel A z y := by
    refine integral_congr_ae ?_
    filter_upwards [hg1.coeFn_fourier_toLp hg2, hf1.coeFn_fourier_toLp hf2] with z hgz hfz
    rw [hgz, hfz, RCLike.inner_apply, fourier_char_mul_indicator_eq x z,
      fourier_char_mul_indicator_eq y z,
      ← isHermitianKernel_fourierIndicatorKernel hA hA_fin x z, mul_comm]
  have hrhs : (∫ u : ℝ, inner ℂ ((hg2.toLp g) u) ((hf2.toLp f) u)) =
      fourierIndicatorKernel A x y := by
    rw [fourierIndicatorKernel_def, Real.fourier_real_eq]
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp, hf2.coeFn_toLp] with u hgu hfu
    rw [hgu, hfu, RCLike.inner_apply, Circle.smul_def, smul_eq_mul]
    simp only [f, g, map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
    by_cases hu : u ∈ A
    · simp only [indicator_of_mem hu, map_one, mul_one]
      have hch : (Real.fourierChar (u * y) : ℂ) * (Real.fourierChar (-(u * x)) : ℂ) =
          (Real.fourierChar (-(u * (x - y))) : ℂ) := by
        rw [← Circle.coe_mul (Real.fourierChar _) (Real.fourierChar _), ← AddChar.map_add_eq_mul]
        congr 2; ring
      exact hch
    · simp [indicator_of_notMem hu]
  rw [← hlhs, hplanch, hrhs]

end FourierProjectionKernel

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Domain-authentic positive witness: the Dirac law at the empty configuration `PointConfig.empty`
is a determinantal point process on `ℝ` with respect to `volume` and the zero kernel. -/
theorem isDeterminantalPointProcess_dirac_empty_zero :
    IsDeterminantalPointProcess (Measure.dirac (PointConfig.empty : PointConfig ℝ))
      (volume : Measure ℝ) (0 : ℝ → ℝ → ℂ) := by
  intro n hn φ _ _ _
  have h1 : 1 ≤ n := hn
  have hemp : complexFactorialIntegral n (PointConfig.empty : PointConfig ℝ).toMeasure φ = 0 := by
    simp [complexFactorialIntegral_def, h1]
  have hempty_meas : MeasurableSet ({PointConfig.empty} : Set (PointConfig ℝ)) := by
    convert measurableSet_pts_inter_eq_empty (S := ℝ) MeasurableSet.univ using 1
    ext ω
    simp [PointConfig.ext_iff]
  have hae : (fun ω : PointConfig ℝ ↦ complexFactorialIntegral n ω.toMeasure φ) =ᵐ[
      Measure.dirac (PointConfig.empty : PointConfig ℝ)] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ({PointConfig.empty} : Set (PointConfig ℝ))ᶜ)
      (fun ω (hω : ¬ complexFactorialIntegral n ω.toMeasure φ = 0) ↦ ?_) ?_
    · intro h_eq
      rw [h_eq] at hω
      exact hω hemp
    · rw [Measure.dirac_apply' _ hempty_meas.compl]
      simp
  refine ⟨(integrable_zero _ _ _).congr hae.symm, ?_⟩
  rw [integral_eq_zero_of_ae hae]
  have hmat : ∀ x : Fin n → ℝ,
      (Matrix.of fun i j : Fin n ↦ (0 : ℝ → ℝ → ℂ) (x i) (x j)).det = 0 := by
    intro x
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h0 : (Matrix.of fun i j : Fin n ↦ (0 : ℝ → ℝ → ℂ) (x i) (x j)) = 0 := by
      ext i j; rfl
    rw [h0, Matrix.det_zero]
  simp only [hmat, mul_zero, integral_zero]

/-- Domain-authentic negative witness: `fourierIndicatorKernel (Set.Icc 0 1)` is a reproducing
kernel with respect to `volume`, whereas `2 • fourierIndicatorKernel (Set.Icc 0 1)` fails
reproducing idempotence. -/
theorem not_isReproducingKernel_two_smul_fourierIndicatorKernel_Icc :
    IsReproducingKernel volume (fourierIndicatorKernel (Set.Icc (0 : ℝ) 1)) ∧
      ¬ IsReproducingKernel volume ((2 : ℂ) • fourierIndicatorKernel (Set.Icc (0 : ℝ) 1)) := by
  have hA : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hA_fin : volume (Set.Icc (0 : ℝ) 1) < ∞ := by simp
  have hRepr := isReproducingKernel_fourierIndicatorKernel hA hA_fin
  refine ⟨hRepr, fun h2 ↦ ?_⟩
  have h00 := h2 0 0
  simp only [Pi.smul_apply, smul_eq_mul] at h00
  have hmul : (fun z : ℝ ↦
      ((2 : ℂ) * fourierIndicatorKernel (Set.Icc (0 : ℝ) 1) 0 z) *
        ((2 : ℂ) * fourierIndicatorKernel (Set.Icc (0 : ℝ) 1) z 0)) =
      fun z : ℝ ↦ (4 : ℂ) *
        (fourierIndicatorKernel (Set.Icc (0 : ℝ) 1) 0 z *
          fourierIndicatorKernel (Set.Icc (0 : ℝ) 1) z 0) := by
    ext z; ring
  rw [hmul, integral_const_mul, hRepr 0 0] at h00
  have hk0 : fourierIndicatorKernel (Set.Icc (0 : ℝ) 1) 0 0 = 1 := by
    rw [fourierIndicatorKernel_def, sub_self, Real.fourier_real_eq]
    have hfun : (fun v : ℝ ↦ Real.fourierChar (-(v * 0)) •
        (Set.Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℂ)) v) =
        fun v : ℝ ↦ (((Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) v : ℝ) : ℂ) := by
      ext v; by_cases hv : v ∈ Set.Icc (0 : ℝ) 1 <;> simp [hv]
    rw [hfun, integral_complex_ofReal, integral_indicator_one hA,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, Complex.ofReal_one]
  rw [hk0] at h00
  norm_num at h00

end Witnesses

end ProbabilityTheory
