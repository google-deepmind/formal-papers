module

public import PaperLib.MeasureTheory.Measure.RadonDecomposition
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.BoundedVariation.PolarDecomposition
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Signed Radon Pairings and the Flat Norm on Bounded Open Intervals

Develops signed Radon measure pairings on a bounded open interval `(a, b) ⊂ ℝ`, zero-extension of
`C₀((a, b), ℝ)` functions, the flat test function class `IsFlatTestFunIoo`, the flat norm
`flatNormIoo` (dual to the unit ball of `W^{1,∞}_0(a, b)`), definiteness via smooth compactly
supported mollification, and elementary `L¹` and `BV`-derivative flat-norm bounds.

## Main declarations

- **Signed integrals on `(a, b)`**: `MeasureTheory.signedIntegralIoo`,
  `MeasureTheory.extendZeroIoo`, `MeasureTheory.c0OfContinuousMapIcc`,
  `MeasureTheory.integrable_of_continuousOn_bounded`, `MeasureTheory.integrable_extendZeroIoo`,
  `MeasureTheory.signedIntegralIoo_add`, `MeasureTheory.signedIntegralIoo_sub`,
  `MeasureTheory.signedIntegralIoo_smul`, `MeasureTheory.signedIntegralIoo_measure_add`,
  `MeasureTheory.signedIntegralIoo_measure_sub`, `MeasureTheory.signedIntegralIoo_measure_smul`,
  `MeasureTheory.abs_signedIntegralIoo_le_radonNorm_mul`, `MeasureTheory.signedIntegralIoo_dirac`,
  `MeasureTheory.signedIntegralIoo_withDensityᵥ`,
  `MeasureTheory.signedIntegralIoo_withDensityᵥ_volume`.
- **Flat test functions & flat norm**: `MeasureTheory.IsFlatTestFunIoo`,
  `MeasureTheory.flatNormIoo`, `MeasureTheory.flatNormIoo_bddAbove`,
  `MeasureTheory.flatNormIoo_nonneg`, `MeasureTheory.flatNormIoo_le_radonNorm`,
  `MeasureTheory.abs_signedIntegralIoo_le_flatNormIoo`, `MeasureTheory.flatNormIoo_zero`,
  `MeasureTheory.flatNormIoo_neg`, `MeasureTheory.flatNormIoo_smul`,
  `MeasureTheory.flatNormIoo_add_le`, `MeasureTheory.flatNormIoo_sub_le`,
  `MeasureTheory.exists_cc_approx_c0`, `MeasureTheory.exists_flatTestFunIoo_approx_c0`,
  `MeasureTheory.flatNormIoo_eq_zero_iff`, `MeasureTheory.flatNormIoo_withDensityᵥ_le_integral_abs`,
  `MeasureTheory.signedIntegralIoo_bvDeriv_testFunction`,
  `MeasureTheory.flatNormIoo_bvDeriv_le_integral_abs`.

## References

* Veronika Auer-Volkmann, Lisa Beck, Bernd Schmidt, *Eigendamage: an Eigendeformation model for
  the variational approximation of cohesive fracture -- a one-dimensional case study*,
  arXiv:2106.06470 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported Convolution Distributions ENNReal
open scoped NNReal Topology ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Signed integrals on `(a, b)` -/

section SignedIntegral
variable {a b : ℝ}

/-- Integral of `φ : ℝ → ℝ` against `μ : SignedMeasure (Set.Ioo a b)` via `μ = μ⁺ - μ⁻`. -/
def signedIntegralIoo (μ : SignedMeasure (Set.Ioo a b)) (φ : ℝ → ℝ) : ℝ :=
  ∫ x : Set.Ioo a b, φ x.val ∂μ.toJordanDecomposition.posPart -
    ∫ x : Set.Ioo a b, φ x.val ∂μ.toJordanDecomposition.negPart

/-- Unfolding identity for `MeasureTheory.signedIntegralIoo`. -/
theorem signedIntegralIoo_def (μ : SignedMeasure (Set.Ioo a b)) (φ : ℝ → ℝ) :
    signedIntegralIoo μ φ = ∫ x : Set.Ioo a b, φ x.val ∂μ.toJordanDecomposition.posPart -
      ∫ x : Set.Ioo a b, φ x.val ∂μ.toJordanDecomposition.negPart := rfl

/-- Zero-extension of `φ ∈ C₀((a, b), ℝ)` to `ℝ`. -/
def extendZeroIoo (a b : ℝ) (φ : C₀(Set.Ioo a b, ℝ)) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ioo a b then φ ⟨x, hx⟩ else 0

/-- Evaluation of `extendZeroIoo a b φ` at a point `x ∈ (a, b)`. -/
theorem extendZeroIoo_apply_of_mem (φ : C₀(Set.Ioo a b, ℝ)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    extendZeroIoo a b φ x = φ ⟨x, hx⟩ := dite_eq_left hx

/-- Evaluation of `extendZeroIoo a b φ` outside `(a, b)`. -/
theorem extendZeroIoo_apply_of_notMem (φ : C₀(Set.Ioo a b, ℝ)) {x : ℝ} (hx : x ∉ Set.Ioo a b) :
    extendZeroIoo a b φ x = 0 := dite_eq_right hx

/-- A continuous function on `[a, b]` vanishing at `a` and `b` restricts to `C₀((a, b), ℝ)`. -/
def c0OfContinuousMapIcc (hab : a < b) (f : C(Set.Icc a b, ℝ))
    (ha : f ⟨a, left_mem_Icc.2 hab.le⟩ = 0) (hb : f ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    C₀(Set.Ioo a b, ℝ) where
  toFun x := f ⟨x.val, Ioo_subset_Icc_self x.property⟩
  continuous_toFun :=
    f.continuous.comp (continuous_subtypeVal.subtype_mk fun x ↦ Ioo_subset_Icc_self x.property)
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, hfa⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt ε hε
    obtain ⟨δ₂, hδ₂, hfb⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt ε hε
    set δ := min (min δ₁ δ₂) ((b - a) / 3)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
    have hK_comp : IsCompact (Subtype.val ⁻¹' Set.Icc (a + δ) (b - δ) : Set (Set.Ioo a b)) := by
      refine isOpen_Ioo.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' isCompact_Icc ?_
      rw [Subtype.range_coe]; exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine Filter.mem_of_superset hK_comp.compl_mem_cocompact fun x hx ↦ ?_
    have hnot : x.val ∉ Set.Icc (a + δ) (b - δ) := hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hxa | hxb
    · have hd : dist (⟨x.val, Ioo_subset_Icc_self x.property⟩ : Set.Icc a b) ⟨a, left_mem_Icc.2
        hab.le⟩ <
          δ₁ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr x.property.1)]
        linarith [(min_le_left (min δ₁ δ₂) ((b - a) / 3)).trans (min_le_left δ₁ δ₂)]
      simpa [ha] using hfa hd
    · have hd : dist (⟨x.val, Ioo_subset_Icc_self x.property⟩ : Set.Icc a b) ⟨b, right_mem_Icc.2
        hab.le⟩ <
          δ₂ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr x.property.2)]
        linarith [(min_le_left (min δ₁ δ₂) ((b - a) / 3)).trans (min_le_right δ₁ δ₂)]
      simpa [hb] using hfb hd

@[simp] theorem c0OfContinuousMapIcc_apply (hab : a < b) (f : C(Set.Icc a b, ℝ))
    (ha : f ⟨a, left_mem_Icc.2 hab.le⟩ = 0) (hb : f ⟨b, right_mem_Icc.2 hab.le⟩ = 0)
    (x : Set.Ioo a b) : c0OfContinuousMapIcc hab f ha hb x =
        f ⟨x.val, Ioo_subset_Icc_self x.property⟩ := rfl

@[simp] theorem signedIntegralIoo_zero_fun (μ : SignedMeasure (Set.Ioo a b)) :
    signedIntegralIoo μ 0 = 0 := by simp [signedIntegralIoo_def]

@[simp] theorem signedIntegralIoo_const_zero (μ : SignedMeasure (Set.Ioo a b)) :
    signedIntegralIoo μ (fun _ ↦ 0) = 0 := by simp [signedIntegralIoo_def]

@[simp] theorem signedIntegralIoo_zero_measure (φ : ℝ → ℝ) :
    signedIntegralIoo (0 : SignedMeasure (Set.Ioo a b)) φ = 0 := by
  have hjd : (0 : SignedMeasure (Set.Ioo a b)).toJordanDecomposition =
      ⟨0, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [signedIntegralIoo_def, hjd]

/-- `signedIntegralIoo μ φ` depends only on the values of `φ` on `(a, b)`. -/
theorem signedIntegralIoo_congr (μ : SignedMeasure (Set.Ioo a b)) {φ ψ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, φ x = ψ x) : signedIntegralIoo μ φ = signedIntegralIoo μ ψ := by
  simp only [signedIntegralIoo_def]
  congr 1 <;> exact integral_congr_ae (ae_of_all _ fun x ↦ h x.val x.property)

/-- Pairing `μ.toC0DualCLM φ` equals `signedIntegralIoo μ (extendZeroIoo a b φ)`. -/
theorem toC0DualCLM_eq_signedIntegralIoo_extendZeroIoo (μ : SignedMeasure (Set.Ioo a b))
    (φ : C₀(Set.Ioo a b, ℝ)) : μ.toC0DualCLM φ = signedIntegralIoo μ (extendZeroIoo a b φ) := by
  simp only [SignedMeasure.toC0DualCLM_apply, signedIntegralIoo_def]
  congr 1 <;> exact integral_congr_ae (ae_of_all _ fun x ↦
      (extendZeroIoo_apply_of_mem φ x.property).symm)

private lemma integrable_posPart_of_totalVariation {μ : SignedMeasure (Set.Ioo a b)} {φ : ℝ → ℝ}
    (hφ : Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation) :
    Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.toJordanDecomposition.posPart :=
  hφ.mono_measure (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl)

private lemma integrable_negPart_of_totalVariation {μ : SignedMeasure (Set.Ioo a b)} {φ : ℝ → ℝ}
    (hφ : Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation) :
    Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.toJordanDecomposition.negPart :=
  hφ.mono_measure (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl)

/-- Every bounded continuous function on `(a, b)` is integrable against any finite measure. -/
theorem integrable_of_continuousOn_bounded {ρ : Measure (Set.Ioo a b)} [IsFiniteMeasure ρ]
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioo a b)) {M : ℝ}
    (hM : ∀ x ∈ Set.Ioo a b, |φ x| ≤ M) : Integrable (fun x : Set.Ioo a b ↦ φ x.val) ρ :=
  Integrable.of_bound
    (hcont.comp_continuous continuous_subtypeVal Subtype.prop).aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM x.val x.property)

/-- For any `f ∈ C₀((a, b), ℝ)`, `extendZeroIoo a b f` is integrable against any finite measure on
`(a, b)`. -/
theorem integrable_extendZeroIoo {ρ : Measure (Set.Ioo a b)} [IsFiniteMeasure ρ]
    (f : C₀(Set.Ioo a b, ℝ)) : Integrable (fun x : Set.Ioo a b ↦ extendZeroIoo a b f x.val) ρ :=
  integrable_of_continuousOn_bounded (M := ‖f‖)
    (continuousOn_iff_continuous_domRestrict.mpr <|
      f.continuous.congr fun y ↦ (extendZeroIoo_apply_of_mem f y.property).symm)
    fun x hx ↦ by
      rw [extendZeroIoo_apply_of_mem f hx]
      simpa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.toBCF_apply] using
        f.toBCF.norm_coe_le_norm ⟨x, hx⟩

/-- Expresses `signedIntegralIoo μ φ` as a scalar vector-measure integral when `φ` is
`|μ|`-integrable. -/
theorem signedIntegralIoo_eq_integral_mul {μ : SignedMeasure (Set.Ioo a b)} {φ : ℝ → ℝ}
    (hφ : Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation) :
    signedIntegralIoo μ φ = ∫ᵛ x : Set.Ioo a b, φ x.val ∂[ContinuousLinearMap.mul ℝ ℝ; μ] := by
  rw [signedIntegralIoo_def, ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart]
  rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]

/-- Additivity of `signedIntegralIoo` in the integrand. -/
theorem signedIntegralIoo_add (μ : SignedMeasure (Set.Ioo a b)) {φ ψ : ℝ → ℝ}
    (hφ : Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation)
    (hψ : Integrable (fun x : Set.Ioo a b ↦ ψ x.val) μ.totalVariation) :
    signedIntegralIoo μ (φ + ψ) = signedIntegralIoo μ φ + signedIntegralIoo μ ψ := by
  simp only [signedIntegralIoo_def, Pi.add_apply]
  rw [integral_add (integrable_posPart_of_totalVariation hφ)
      (integrable_posPart_of_totalVariation hψ),
    integral_add (integrable_negPart_of_totalVariation hφ)
      (integrable_negPart_of_totalVariation hψ)]; ring

@[simp] theorem signedIntegralIoo_neg (μ : SignedMeasure (Set.Ioo a b)) (φ : ℝ → ℝ) :
    signedIntegralIoo μ (-φ) = -signedIntegralIoo μ φ := by
  simp only [signedIntegralIoo_def, Pi.neg_apply, integral_neg]; ring

/-- Subtractivity of `signedIntegralIoo` in the integrand. -/
theorem signedIntegralIoo_sub (μ : SignedMeasure (Set.Ioo a b)) {φ ψ : ℝ → ℝ}
    (hφ : Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation)
    (hψ : Integrable (fun x : Set.Ioo a b ↦ ψ x.val) μ.totalVariation) :
    signedIntegralIoo μ (φ - ψ) = signedIntegralIoo μ φ - signedIntegralIoo μ ψ := by
  rw [sub_eq_add_neg, signedIntegralIoo_add μ hφ hψ.neg, signedIntegralIoo_neg, sub_eq_add_neg]

@[simp] theorem signedIntegralIoo_smul (μ : SignedMeasure (Set.Ioo a b)) (c : ℝ) (φ : ℝ → ℝ) :
    signedIntegralIoo μ (c • φ) = c * signedIntegralIoo μ φ := by
  simp only [signedIntegralIoo_def, Pi.smul_apply, smul_eq_mul, integral_const_mul]; ring

/-- Additivity of `signedIntegralIoo` in the signed measure. -/
theorem signedIntegralIoo_measure_add {μ ν : SignedMeasure (Set.Ioo a b)} {φ : ℝ → ℝ}
    (hφμ : Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation)
    (hφν : Integrable (fun x : Set.Ioo a b ↦ φ x.val) ν.totalVariation) :
    signedIntegralIoo (μ + ν) φ = signedIntegralIoo μ φ + signedIntegralIoo ν φ := by
  have hle : (μ + ν).totalVariation ≤ μ.totalVariation + ν.totalVariation := fun s ↦ by
    rw [SignedMeasure.totalVariation_eq_variation, add_apply,
      SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_add_le s
  rw [signedIntegralIoo_eq_integral_mul ((hφμ.add_measure hφν).mono_measure hle),
    signedIntegralIoo_eq_integral_mul hφμ, signedIntegralIoo_eq_integral_mul hφν]
  exact VectorMeasure.integral_add_vectorMeasure
    (by rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation])
    (by rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation])

@[simp] theorem signedIntegralIoo_measure_neg (μ : SignedMeasure (Set.Ioo a b)) (φ : ℝ → ℝ) :
    signedIntegralIoo (-μ) φ = -signedIntegralIoo μ φ := by
  simp only [signedIntegralIoo_def, SignedMeasure.toJordanDecomposition_neg]
  change ∫ x : Set.Ioo a b, φ x.val ∂μ.toJordanDecomposition.negPart -
      ∫ x : Set.Ioo a b, φ x.val ∂μ.toJordanDecomposition.posPart = _; ring

/-- Subtractivity of `signedIntegralIoo` in the signed measure. -/
theorem signedIntegralIoo_measure_sub {μ ν : SignedMeasure (Set.Ioo a b)} {φ : ℝ → ℝ}
    (hφμ : Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation)
    (hφν : Integrable (fun x : Set.Ioo a b ↦ φ x.val) ν.totalVariation) :
    signedIntegralIoo (μ - ν) φ = signedIntegralIoo μ φ - signedIntegralIoo ν φ := by
  rw [sub_eq_add_neg,
    signedIntegralIoo_measure_add hφμ (by simpa [SignedMeasure.totalVariation_neg] using hφν),
    signedIntegralIoo_measure_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `signedIntegralIoo` in the signed measure. -/
theorem signedIntegralIoo_measure_smul (c : ℝ) {μ : SignedMeasure (Set.Ioo a b)} {φ : ℝ → ℝ}
    (hφ : Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation) :
    signedIntegralIoo (c • μ) φ = c * signedIntegralIoo μ φ := by
  have hφc : Integrable (fun x : Set.Ioo a b ↦ φ x.val) (c • μ).totalVariation := by
    rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul,
      ← SignedMeasure.totalVariation_eq_variation]
    exact hφ.smul_measure ENNReal.coe_ne_top
  rw [signedIntegralIoo_eq_integral_mul hφc, signedIntegralIoo_eq_integral_mul hφ,
    VectorMeasure.integral_smul_vectorMeasure_mul]

/-- Total-variation bound `|signedIntegralIoo μ φ| ≤ μ.radonNorm * M`. -/
theorem abs_signedIntegralIoo_le_radonNorm_mul (μ : SignedMeasure (Set.Ioo a b)) {φ : ℝ → ℝ}
    {M : ℝ} (hM : ∀ x ∈ Set.Ioo a b, |φ x| ≤ M) : |signedIntegralIoo μ φ| ≤ μ.radonNorm * M := by
  have hbd (ρ : Measure (Set.Ioo a b)) [IsFiniteMeasure ρ] :
      ‖∫ x : Set.Ioo a b, φ x.val ∂ρ‖ ≤ M * ρ.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hM x.val x.property)
  have hsum : μ.toJordanDecomposition.posPart.real univ +
      μ.toJordanDecomposition.negPart.real univ = μ.radonNorm := by
    rw [← measureReal_add_apply, ← SignedMeasure.totalVariation, SignedMeasure.radonNorm_def]
  rw [← Real.norm_eq_abs, signedIntegralIoo_def]
  exact ((norm_sub_le _ _).trans (add_le_add (hbd _) (hbd _))).trans_eq
    (by rw [← mul_add, hsum, mul_comm])

/-- Signed integral against a Dirac point mass `(Measure.dirac x).toSignedMeasure` evaluates at `x`.
-/
@[simp] theorem signedIntegralIoo_dirac (x : Set.Ioo a b) (φ : ℝ → ℝ) :
    signedIntegralIoo (Measure.dirac x).toSignedMeasure φ = φ x.val := by
  have hjd : (Measure.dirac x).toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac x, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [signedIntegralIoo_def, hjd]

/-- Signed integral against `ρ.withDensityᵥ g`:
`signedIntegralIoo (ρ.withDensityᵥ g) φ = ∫ x, φ x.1 * g x ∂ρ`. -/
theorem signedIntegralIoo_withDensityᵥ {ρ : Measure (Set.Ioo a b)} {g : Set.Ioo a b → ℝ}
    (hg : Integrable g ρ) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable (fun x : Set.Ioo a b ↦ φ x.val) ρ) {M : ℝ}
    (hM : ∀ x ∈ Set.Ioo a b, |φ x| ≤ M) :
    signedIntegralIoo (ρ.withDensityᵥ g) φ = ∫ x : Set.Ioo a b, φ x.val * g x ∂ρ := by
  let σ : SignedMeasure (Set.Ioo a b) := ρ.withDensityᵥ g
  have hφ_int : Integrable (fun x : Set.Ioo a b ↦ φ x.val) σ.totalVariation := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hg,
      integrable_withDensity_iff_integrable_smul₀' hg.aestronglyMeasurable.eNorm
        (ae_of_all _ fun _ ↦ eNorm_lt_top)]
    simp only [toReal_eNorm]
    refine (hg.norm.const_mul (max M 0)).mono' (hg.norm.aestronglyMeasurable.smul hφm)
      (ae_of_all _ fun x ↦ ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM x.val x.property).trans (le_max_left M 0)) (norm_nonneg _)
  exact (signedIntegralIoo_eq_integral_mul hφ_int).trans
    (VectorMeasure.integral_mul_withDensityᵥ hg)

/-- Signed integral against an `L¹(a, b)` density `w` with respect to Lebesgue measure. -/
theorem signedIntegralIoo_withDensityᵥ_volume {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioo a b) volume) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable (fun x : Set.Ioo a b ↦ φ x.val)
      (volume.comap (Subtype.val : Set.Ioo a b → ℝ)))
    {M : ℝ} (hM : ∀ x ∈ Set.Ioo a b, |φ x| ≤ M) :
    signedIntegralIoo
        ((volume.comap (Subtype.val : Set.Ioo a b → ℝ)).withDensityᵥ (fun x ↦ w x.val)) φ =
      ∫ x in Set.Ioo a b, φ x * w x := by
  have hw_sub : Integrable (fun x : Set.Ioo a b ↦ w x.val)
      (volume.comap (Subtype.val : Set.Ioo a b → ℝ)) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp hw
  rw [signedIntegralIoo_withDensityᵥ hw_sub hφm hM]
  exact integral_subtype_comap measurableSet_Ioo (fun x ↦ φ x * w x)

end SignedIntegral

/-! ### 2. Flat test functions and the flat norm -/

section FlatNorm
variable {a b : ℝ}

/-- A **flat test function** on `(a, b)` is `1`-Lipschitz, bounded by `1`, and zero off `(a, b)`. -/
def IsFlatTestFunIoo (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  LipschitzWith 1 φ ∧ (∀ x, |φ x| ≤ 1) ∧ ∀ x ∉ Set.Ioo a b, φ x = 0

theorem isFlatTestFunIoo_iff (a b : ℝ) (φ : ℝ → ℝ) : IsFlatTestFunIoo a b φ ↔
    LipschitzWith 1 φ ∧ (∀ x, |φ x| ≤ 1) ∧ ∀ x ∉ Set.Ioo a b, φ x = 0 := Iff.rfl

/-- The zero function is a flat test function on `(a, b)`. -/
theorem isFlatTestFunIoo_zero (a b : ℝ) : IsFlatTestFunIoo a b 0 :=
  ⟨(LipschitzWith.const 0).weaken zero_le_one, fun _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- Negation preserves flat test functions on `(a, b)`. -/
theorem IsFlatTestFunIoo.neg {φ : ℝ → ℝ} (hφ : IsFlatTestFunIoo a b φ) :
    IsFlatTestFunIoo a b (-φ) :=
  ⟨hφ.1.neg, fun x ↦ by simpa using hφ.2.1 x, fun x hx ↦ by simp [hφ.2.2 x hx]⟩

/-- Every flat test function on `(a, b)` is globally continuous on `ℝ`. -/
theorem IsFlatTestFunIoo.continuous {φ : ℝ → ℝ} (hφ : IsFlatTestFunIoo a b φ) : Continuous φ :=
  hφ.1.continuous

/-- The **flat norm** on `SignedMeasure (Set.Ioo a b)`, dual to the unit ball of `W^{1,∞}_0(a, b)`.
-/
def flatNormIoo (a b : ℝ) (μ : SignedMeasure (Set.Ioo a b)) : ℝ :=
  sSup {r : ℝ | ∃ φ : ℝ → ℝ, IsFlatTestFunIoo a b φ ∧ r = |signedIntegralIoo μ φ|}

/-- Unfolding identity for `MeasureTheory.flatNormIoo`. -/
theorem flatNormIoo_def (a b : ℝ) (μ : SignedMeasure (Set.Ioo a b)) : flatNormIoo a b μ =
    sSup {r : ℝ | ∃ φ : ℝ → ℝ, IsFlatTestFunIoo a b φ ∧ r = |signedIntegralIoo μ φ|} := rfl

private lemma flatNormIoo_nonempty (μ : SignedMeasure (Set.Ioo a b)) :
    {r : ℝ | ∃ φ : ℝ → ℝ, IsFlatTestFunIoo a b φ ∧ r = |signedIntegralIoo μ φ|}.Nonempty :=
  ⟨0, 0, isFlatTestFunIoo_zero a b, by simp⟩

/-- The defining set of `flatNormIoo a b μ` is bounded above by `μ.radonNorm`. -/
theorem flatNormIoo_bddAbove (μ : SignedMeasure (Set.Ioo a b)) :
    BddAbove {r : ℝ | ∃ φ : ℝ → ℝ, IsFlatTestFunIoo a b φ ∧ r = |signedIntegralIoo μ φ|} := by
  refine ⟨μ.radonNorm, ?_⟩; rintro _ ⟨φ, hφ, rfl⟩
  simpa using abs_signedIntegralIoo_le_radonNorm_mul μ (fun x _ ↦ hφ.2.1 x)

/-- Nonnegativity of `flatNormIoo`. -/
theorem flatNormIoo_nonneg (μ : SignedMeasure (Set.Ioo a b)) : 0 ≤ flatNormIoo a b μ :=
  le_csSup (flatNormIoo_bddAbove μ) ⟨0, isFlatTestFunIoo_zero a b, by simp⟩

/-- The flat norm is bounded above by the total-variation norm `radonNorm`. -/
theorem flatNormIoo_le_radonNorm (μ : SignedMeasure (Set.Ioo a b)) :
    flatNormIoo a b μ ≤ μ.radonNorm :=
  csSup_le (flatNormIoo_nonempty μ) <| by
    rintro _ ⟨φ, hφ, rfl⟩
    simpa using abs_signedIntegralIoo_le_radonNorm_mul μ (fun x _ ↦ hφ.2.1 x)

/-- Every flat test function pairing is bounded in absolute value by `flatNormIoo`. -/
theorem abs_signedIntegralIoo_le_flatNormIoo (μ : SignedMeasure (Set.Ioo a b)) {φ : ℝ → ℝ}
    (hφ : IsFlatTestFunIoo a b φ) : |signedIntegralIoo μ φ| ≤ flatNormIoo a b μ :=
  le_csSup (flatNormIoo_bddAbove μ) ⟨φ, hφ, rfl⟩

/-- Upper-bound characterization of `flatNormIoo`. -/
theorem flatNormIoo_le_iff {μ : SignedMeasure (Set.Ioo a b)} {M : ℝ} :
    flatNormIoo a b μ ≤ M ↔ ∀ φ, IsFlatTestFunIoo a b φ → |signedIntegralIoo μ φ| ≤ M :=
  ⟨fun h φ hφ ↦ (abs_signedIntegralIoo_le_flatNormIoo μ hφ).trans h,
    fun h ↦ csSup_le (flatNormIoo_nonempty μ) <| by rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ⟩

@[simp] theorem flatNormIoo_zero : flatNormIoo a b 0 = 0 :=
  le_antisymm (flatNormIoo_le_iff.mpr fun _ _ ↦ by simp) (flatNormIoo_nonneg 0)

@[simp] theorem flatNormIoo_neg (μ : SignedMeasure (Set.Ioo a b)) :
    flatNormIoo a b (-μ) = flatNormIoo a b μ := by
  simp only [flatNormIoo_def, signedIntegralIoo_measure_neg, abs_neg]

/-- Positive homogeneity of `flatNormIoo`. -/
@[simp] theorem flatNormIoo_smul (c : ℝ) (μ : SignedMeasure (Set.Ioo a b)) :
    flatNormIoo a b (c • μ) = |c| * flatNormIoo a b μ := by
  have hint (φ : ℝ → ℝ) (hφ : IsFlatTestFunIoo a b φ) :
      Integrable (fun x : Set.Ioo a b ↦ φ x.val) μ.totalVariation :=
    integrable_of_continuousOn_bounded hφ.continuous.continuousOn (fun x _ ↦ hφ.2.1 x)
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm (flatNormIoo_le_iff.mpr fun φ hφ ↦ ?_) ?_
  · rw [signedIntegralIoo_measure_smul c (hint φ hφ), abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_signedIntegralIoo_le_flatNormIoo μ hφ) (abs_nonneg c)
  · rw [← le_div_iff₀' (abs_pos.mpr hc)]
    refine flatNormIoo_le_iff.mpr fun φ hφ ↦ ?_
    rw [le_div_iff₀' (abs_pos.mpr hc), ← abs_mul, ← signedIntegralIoo_measure_smul c (hint φ hφ)]
    exact abs_signedIntegralIoo_le_flatNormIoo (c • μ) hφ

/-- Triangle inequality for `flatNormIoo`. -/
theorem flatNormIoo_add_le (μ ν : SignedMeasure (Set.Ioo a b)) :
    flatNormIoo a b (μ + ν) ≤ flatNormIoo a b μ + flatNormIoo a b ν :=
  flatNormIoo_le_iff.mpr fun φ hφ ↦ by
    rw [signedIntegralIoo_measure_add
      (integrable_of_continuousOn_bounded hφ.continuous.continuousOn fun x _ ↦ hφ.2.1 x)
      (integrable_of_continuousOn_bounded hφ.continuous.continuousOn fun x _ ↦ hφ.2.1 x)]
    exact (abs_add_le _ _).trans (add_le_add (abs_signedIntegralIoo_le_flatNormIoo μ hφ)
      (abs_signedIntegralIoo_le_flatNormIoo ν hφ))

/-- Subtractive triangle inequality for `flatNormIoo`. -/
theorem flatNormIoo_sub_le (μ ν : SignedMeasure (Set.Ioo a b)) :
    flatNormIoo a b (μ - ν) ≤ flatNormIoo a b μ + flatNormIoo a b ν := by
  rw [sub_eq_add_neg]; simpa using flatNormIoo_add_le μ (-ν)

/-- Uniform approximation of `f ∈ C₀((a, b), ℝ)` by `g ∈ C_c((a, b), ℝ)`. -/
theorem exists_cc_approx_c0 (f : C₀(Set.Ioo a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(Set.Ioo a b, ℝ), ∀ x : Set.Ioo a b, |f x - g x| ≤ ε := by
  have : LocallyCompactSpace (Set.Ioo a b) := isOpen_Ioo.locallyCompactSpace
  have hmem : {x : Set.Ioo a b | |f x| < ε} ∈ cocompact (Set.Ioo a b) :=
    Filter.mem_of_superset (f.zero_at_infty' (Metric.ball_mem_nhds 0 hε)) fun x hx ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hx
  obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hmem
  obtain ⟨χ, hχ1, hχc, _, hχ01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  refine ⟨⟨χ * f.toContinuousMap, hasCompactSupport_def.mpr
    (hχc.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono (Function.support_mul_subset_left (⇑χ) (⇑f))))⟩, fun x ↦ ?_⟩
  change |f x - χ x * f x| ≤ ε
  rw [show f x - χ x * f x = (1 - χ x) * f x by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (hχ01 x).2)]
  by_cases hxK : x ∈ K
  · rw [hχ1 hxK, Pi.one_apply, sub_self, zero_mul]; exact hε.le
  · exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hχ01 x).1])).trans (hKsub hxK).le

/-- Uniform approximation of `f ∈ C₀((a, b), ℝ)` by a positive multiple of a flat test function. -/
theorem exists_flatTestFunIoo_approx_c0 (f : C₀(Set.Ioo a b, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (φ : ℝ → ℝ), 0 < c ∧ IsFlatTestFunIoo a b φ ∧
      ∀ x : Set.Ioo a b, |f x - c * φ x.val| ≤ ε := by
  obtain ⟨g₀, hg₀⟩ := exists_cc_approx_c0 f (half_pos hε)
  let g : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Ioo a b then g₀ ⟨x, hx⟩ else 0
  let K₁ : Set ℝ := Subtype.val '' tsupport (g₀ : Set.Ioo a b → ℝ)
  have hK₁_comp : IsCompact K₁ := g₀.hasCompactSupport.image continuous_subtypeVal
  have hK₁_sub : K₁ ⊆ Set.Ioo a b := Subtype.coe_image_subset (Set.Ioo a b) _
  have hg_supp : tsupport g ⊆ K₁ := by
    refine closure_minimal (fun x hx ↦ ?_) hK₁_comp.isClosed
    have hx_mem : x ∈ Set.Ioo a b := by by_contra hnot; exact hx (dite_eq_right hnot)
    have hne : g₀ ⟨x, hx_mem⟩ ≠ 0 := fun h0 ↦ hx (by dsimp [g]; rw [dite_eq_left hx_mem, h0])
    exact ⟨⟨x, hx_mem⟩, subset_tsupport (g₀ : Set.Ioo a b → ℝ) hne, rfl⟩
  have hg_cont : Continuous g := by
    have hcont_on : ContinuousOn g (Set.Ioo a b) :=
      continuousOn_iff_continuous_domRestrict.mpr <|
        g₀.continuous.congr fun y ↦ by dsimp [g]; rw [dite_eq_left y.property]
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioo a b
    · exact hcont_on.continuousAt (isOpen_Ioo.mem_nhds hx)
    · have hEv : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK₁_comp.isClosed.isOpen_compl.mem_nhds (fun h ↦ hx (hK₁_sub h))] with y hy
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (hg_supp h)
      exact continuousAt_const.congr hEv.symm
  obtain ⟨δ, hδ, hδsub⟩ := hK₁_comp.exists_cthickening_subset_open isOpen_Ioo hK₁_sub
  obtain ⟨ψ, _, hψdist⟩ :=
    hg_cont.exists_testFunction_dist_le (Ω := ⟨Set.Ioo a b, isOpen_Ioo⟩) hK₁_comp hg_supp hδ
      hδsub (half_pos hε)
  obtain ⟨L, hL⟩ := ψ.contDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport (by simp)
  obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn ψ.continuous.continuousOn
  have hM_all (x : ℝ) : |(ψ : ℝ → ℝ) x| ≤ max M 0 := by
    by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hMx : |(ψ : ℝ → ℝ) x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
      exact hMx.trans (le_max_left M 0)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  set c : ℝ := max (max (L : ℝ) (max M 0)) 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ : ℝ → ℝ := fun x ↦ c⁻¹ * ψ x
  have hφ_flat : IsFlatTestFunIoo a b φ := by
    refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [NNReal.coe_one, one_mul, Real.dist_eq, show φ x - φ y = c⁻¹ * (ψ x - ψ y) by ring,
        abs_mul, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_le_iff₀ hc_pos]
      have hxy := hL.dist_le_mul x y; rw [Real.dist_eq, Real.dist_eq] at hxy
      exact hxy.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (abs_nonneg _))
    · rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_le_iff₀ hc_pos, mul_one]
      exact (hM_all x).trans ((le_max_right _ _).trans (le_max_left _ _))
    · simp [φ, ψ.zero_on_compl hx]
  refine ⟨c, φ, hc_pos, hφ_flat, fun x ↦ ?_⟩
  rw [show c * φ x.val = ψ x.val from mul_inv_cancel_left₀ hc_pos.ne' (ψ x.val)]
  have hfg : |f x - g x.val| ≤ ε / 2 := by dsimp [g]; rw [dite_eq_left x.property]; exact hg₀ x
  have hgψ : |g x.val - ψ x.val| ≤ ε / 2 := by simpa [Real.dist_eq, abs_sub_comm] using hψdist x.val
  calc |f x - ψ x.val| = |(f x - g x.val) + (g x.val - ψ x.val)| := by ring_nf
    _ ≤ |f x - g x.val| + |g x.val - ψ x.val| := abs_add_le _ _
    _ ≤ ε := by linarith

/-- Definiteness of `flatNormIoo`: `flatNormIoo a b μ = 0 ↔ μ = 0`. -/
@[simp] theorem flatNormIoo_eq_zero_iff {μ : SignedMeasure (Set.Ioo a b)} :
    flatNormIoo a b μ = 0 ↔ μ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  have : LocallyCompactSpace (Set.Ioo a b) := isOpen_Ioo.locallyCompactSpace
  have : IsCompletelyMetrizableSpace (Set.Ioo a b) := isOpen_Ioo.isCompletelyMetrizableSpace
  apply SignedMeasure.toC0DualCLM_injective
  ext f; simp only [map_zero, zero_apply]
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set δ := ε / (μ.radonNorm + 1)
  have hδ : 0 < δ := div_pos hε (by linarith [μ.radonNorm_nonneg])
  obtain ⟨c, φ, hc, hφ, happrox⟩ := exists_flatTestFunIoo_approx_c0 f hδ
  have hφ0 : signedIntegralIoo μ φ = 0 :=
    abs_nonpos_iff.mp (h0 ▸ abs_signedIntegralIoo_le_flatNormIoo μ hφ)
  have hφ_int : Integrable (fun x : Set.Ioo a b ↦ (c • φ) x.val) μ.totalVariation :=
    integrable_of_continuousOn_bounded (hφ.continuous.const_smul c).continuousOn (M := c)
      fun x _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
        exact mul_le_of_le_one_right hc.le (hφ.2.1 x)
  rw [toC0DualCLM_eq_signedIntegralIoo_extendZeroIoo,
    show signedIntegralIoo μ (extendZeroIoo a b f) =
      signedIntegralIoo μ (extendZeroIoo a b f - c • φ) by
      rw [signedIntegralIoo_sub μ (integrable_extendZeroIoo f) hφ_int,
        signedIntegralIoo_smul, hφ0, mul_zero, sub_zero]]
  exact (abs_signedIntegralIoo_le_radonNorm_mul μ fun x hx ↦ by
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, extendZeroIoo_apply_of_mem f hx] using
        happrox ⟨x, hx⟩).trans <|
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq <| by
      rw [zero_add, mul_div_cancel₀ _ (by linarith [μ.radonNorm_nonneg])]

/-- Trivial `L¹` flat-norm estimate: `flatNormIoo a b (w · volume) ≤ ∫ x in (a, b), |w x|`. -/
theorem flatNormIoo_withDensityᵥ_le_integral_abs {w : ℝ → ℝ}
    (hw : IntegrableOn w (Set.Ioo a b) volume) :
    flatNormIoo a b
        ((volume.comap (Subtype.val : Set.Ioo a b → ℝ)).withDensityᵥ (fun x ↦ w x.val)) ≤
      ∫ x in Set.Ioo a b, |w x| := by
  have hw_sub : Integrable (fun x : Set.Ioo a b ↦ w x.val)
      (volume.comap (Subtype.val : Set.Ioo a b → ℝ)) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp hw
  refine (flatNormIoo_le_radonNorm _).trans_eq ?_
  rw [← measureIota_def, radonNorm_measureIota_eq_integral_abs hw_sub]
  exact integral_subtype_comap measurableSet_Ioo (fun x ↦ |w x|)

private def shrinkReal (δ t : ℝ) : ℝ := max (t - δ) 0 - max (-t - δ) 0

private lemma lipschitzWith_one_shrinkReal {δ : ℝ} (hδ : 0 ≤ δ) :
    LipschitzWith 1 (shrinkReal δ) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, shrinkReal, shrinkReal]
  rcases le_total (s - δ) 0 with hs1 | hs1 <;> rcases le_total (-s - δ) 0 with hs2 | hs2 <;>
    rcases le_total (t - δ) 0 with ht1 | ht1 <;> rcases le_total (-t - δ) 0 with ht2 | ht2 <;>
    simp only [max_eq_right, max_eq_left, hs1, hs2, ht1, ht2] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (s - t), neg_le_abs (s - t)]

private lemma abs_shrinkReal_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    |shrinkReal δ t - t| ≤ δ := by
  rw [shrinkReal]
  rcases le_total (t - δ) 0 with h1 | h1 <;> rcases le_total (-t - δ) 0 with h2 | h2 <;>
    simp only [max_eq_right, max_eq_left, h1, h2] <;>
    rw [abs_le] <;> constructor <;> linarith

private lemma shrinkReal_eq_zero_of_abs_le {δ t : ℝ} (ht : |t| ≤ δ) : shrinkReal δ t = 0 := by
  rw [abs_le] at ht
  rw [shrinkReal, max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

/-- Smooth compactly supported `1`-Lipschitz approximation of a flat test function on `(a, b)`. -/
private lemma exists_testFunction_approx_flatTestFunIoo (hab : a < b) {φ : ℝ → ℝ}
    (hφ : IsFlatTestFunIoo a b φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      (∀ x, |deriv ψ x| ≤ 1) ∧ ∀ x, |ψ x - φ x| ≤ ε := by
  set δ := min (ε / 2) ((b - a) / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hδ_ε : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) ((b - a) / 4)]
  let φδ : ℝ → ℝ := shrinkReal δ ∘ φ
  have hφδ_lip : LipschitzWith 1 φδ := by
    simpa [one_mul] using (lipschitzWith_one_shrinkReal hδ.le).comp hφ.1
  have hφδ_supp : tsupport φδ ⊆ Set.Icc (a + δ) (b - δ) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    refine hx (shrinkReal_eq_zero_of_abs_le ?_)
    rcases hnot with hxa | hxb
    · by_cases hle : x ≤ a
      · rw [hφ.2.2 x (fun h ↦ h.1.not_ge hle), abs_zero]; exact hδ.le
      · have hd := hφ.1.dist_le_mul x a
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
          hφ.2.2 a (fun h ↦ lt_irrefl a h.1), sub_zero] at hd
        exact hd.trans (by rw [abs_of_pos (by linarith)]; linarith)
    · by_cases hge : b ≤ x
      · rw [hφ.2.2 x (fun h ↦ h.2.not_ge hge), abs_zero]; exact hδ.le
      · have hd := hφ.1.dist_le_mul x b
        rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
          hφ.2.2 b (fun h ↦ lt_irrefl b h.2), sub_zero] at hd
        exact hd.trans (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
  let ρ : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  let g : ℝ → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φδ
  have hg_supp : tsupport g ⊆ Set.Icc (a + δ / 2) (b - δ / 2) := by
    refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_Icc
    rw [ρ.support_normed_eq]; rintro z ⟨u, hu, v, hv, rfl⟩
    have hv' : v ∈ Set.Icc (a + δ) (b - δ) := hφδ_supp (subset_tsupport φδ hv)
    have hu' : |u| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    rw [abs_lt] at hu'; exact ⟨by linarith [hv'.1, hu'.1], by linarith [hv'.2, hu'.2]⟩
  let ψ : 𝓓((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
    ⟨g, ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
      hφδ_lip.continuous.locallyIntegrable,
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) hg_supp,
      hg_supp.trans fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hψ_lip : LipschitzWith 1 (ψ : ℝ → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hcont_int (z : ℝ) : Integrable (fun t ↦ ρ.normed volume t * φδ (z - t)) volume :=
      (ρ.continuous_normed.mul (hφδ_lip.continuous.comp (continuous_const.sub continuous_id)))
        |>.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_right
    have hdiff : ψ x - ψ y = ∫ t, ρ.normed volume t * (φδ (x - t) - φδ (y - t)) := by
      change (∫ t, ρ.normed volume t * φδ (x - t)) - (∫ t, ρ.normed volume t * φδ (y - t)) = _
      rw [← integral_sub (hcont_int x) (hcont_int y)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    have habs_int : Integrable (fun t ↦ ρ.normed volume t * |x - y|) volume :=
      (ρ.continuous_normed.integrable_of_hasCompactSupport ρ.hasCompactSupport_normed).mul_const _
    have hsub_int : Integrable (fun t ↦ ρ.normed volume t * (φδ (x - t) - φδ (y - t))) volume :=
      ((hcont_int x).sub (hcont_int y)).congr (ae_of_all _ fun t ↦ by simp [Pi.sub_apply]; ring)
    rw [hdiff]
    calc |∫ t, ρ.normed volume t * (φδ (x - t) - φδ (y - t))|
        ≤ ∫ t, ‖ρ.normed volume t * (φδ (x - t) - φδ (y - t))‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ t, ρ.normed volume t * |x - y| := integral_mono hsub_int.norm habs_int fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.dist_eq] using hφδ_lip.dist_le_mul (x - t) (y - t))
            (ρ.nonneg_normed t)
      _ = |x - y| := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  refine ⟨ψ, fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hψ_lip
  · have h1 : dist (ψ x) (φδ x) ≤ δ / 2 :=
      ρ.dist_normed_convolution_le hφδ_lip.continuous.aestronglyMeasurable fun y hy ↦ by
        have hd := hφδ_lip.dist_le_mul y x; rw [NNReal.coe_one, one_mul] at hd
        exact hd.trans (le_of_lt hy)
    rw [Real.dist_eq] at h1
    have h2 : |φδ x - φ x| ≤ δ := abs_shrinkReal_sub_le hδ.le (φ x)
    calc |ψ x - φ x| = |(ψ x - φδ x) + (φδ x - φ x)| := by ring_nf
      _ ≤ |ψ x - φδ x| + |φδ x - φ x| := abs_add_le _ _
      _ ≤ ε := by linarith

/-- Integration-by-parts identity for `Dv = σ_v |Dv|` against `ψ ∈ 𝓓((a, b), ℝ)`. -/
theorem signedIntegralIoo_bvDeriv_testFunction {v : ℝ → ℝ}
    (hv : MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v)
    (ψ : 𝓓((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    signedIntegralIoo
        ((variationMeasure volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v).withDensityᵥ
          (polarDensity volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v)) ψ =
      -∫ x in Set.Ioo a b, deriv ψ x * v x := by
  have hloc : LocallyIntegrableOn v (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) volume :=
    hv.integrableOn.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ totalVariationOn volume U v ≠ ∞ :=
    fun _ _ hK ↦ ⟨⟨Set.Ioo a b, isOpen_Ioo⟩, hK, hv.totalVariationOn_lt_top.ne⟩
  have : IsFiniteMeasure (variationMeasure volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v) := by
    refine ⟨?_⟩; rw [variationMeasure_univ hloc hfin]; exact hv.totalVariationOn_lt_top
  have hσ_int : Integrable (polarDensity volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v)
      (variationMeasure volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v) := by
    refine Integrable.of_bound measurable_polarDensity.aestronglyMeasurable 1 ?_
    filter_upwards [ae_norm_polarDensity_eq_one hloc hfin] with x hx using hx.le
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn ψ.continuous.continuousOn
  have hMψ_all : ∀ x ∈ Set.Ioo a b, |(ψ : ℝ → ℝ) x| ≤ max Mψ 0 := fun x _ ↦ by
    by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
    · have hMx : |(ψ : ℝ → ℝ) x| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ x hx
      exact hMx.trans (le_max_left Mψ 0)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have h1 := signedIntegralIoo_withDensityᵥ hσ_int
    (ψ.continuous.comp continuous_subtypeVal).aestronglyMeasurable hMψ_all
  have h2 := integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hloc hfin ψ
  simp only [TestFunction.divergenceCLM_apply_eq_deriv, RCLike.inner_apply, conj_trivial] at h2
  have h3 : ∫ x, deriv ψ x * v x = ∫ x in Set.Ioo a b, deriv ψ x * v x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo a b)]; intro x hx
    have hEv : (ψ : ℝ → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
        (fun h ↦ hx (ψ.tsupport_subset h))] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    simp [hEv.deriv_eq]
  rw [h1, ← h3, h2, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- Trivial `BV` flat-norm estimate: `flatNormIoo a b Dv ≤ ∫ x in (a, b), |v x|`. -/
theorem flatNormIoo_bvDeriv_le_integral_abs {v : ℝ → ℝ}
    (hv : MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v) :
    flatNormIoo a b
        ((variationMeasure volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v).withDensityᵥ
          (polarDensity volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v)) ≤
      ∫ x in Set.Ioo a b, |v x| := by
  set μ : SignedMeasure (Set.Ioo a b) :=
    (variationMeasure volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v).withDensityᵥ
      (polarDensity volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v)
  refine flatNormIoo_le_iff.mpr fun φ hφ ↦ ?_
  rcases le_or_gt b a with hba | hab
  · have : IsEmpty (Set.Ioo a b) := by rw [Set.Ioo_eq_empty_of_le hba]; infer_instance
    rw [signedIntegralIoo_def, integral_of_isEmpty, integral_of_isEmpty, sub_self, abs_zero]
    exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η := ε / (μ.radonNorm + 1)
    have hη : 0 < η := div_pos hε (by linarith [μ.radonNorm_nonneg])
    obtain ⟨ψ, hψ_der, hψ_dist⟩ := exists_testFunction_approx_flatTestFunIoo hab hφ hη
    obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn ψ.continuous.continuousOn
    have hMψ_all : ∀ x ∈ Set.Ioo a b, |(ψ : ℝ → ℝ) x| ≤ max Mψ 0 := fun x _ ↦ by
      by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
      · have hMx : |(ψ : ℝ → ℝ) x| ≤ Mψ := by simpa [Real.norm_eq_abs] using hMψ x hx
        exact hMx.trans (le_max_left Mψ 0)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hdiff_le : |signedIntegralIoo μ φ - signedIntegralIoo μ ψ| ≤ μ.radonNorm * η := by
      rw [← signedIntegralIoo_sub μ
        (integrable_of_continuousOn_bounded hφ.continuous.continuousOn fun x _ ↦ hφ.2.1 x)
        (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hMψ_all)]
      exact abs_signedIntegralIoo_le_radonNorm_mul μ fun x _ ↦ by
        simpa [Pi.sub_apply, abs_sub_comm] using hψ_dist x
    have hψ_le : |signedIntegralIoo μ ψ| ≤ ∫ x in Set.Ioo a b, |v x| := by
      rw [show signedIntegralIoo μ ψ = -∫ x in Set.Ioo a b, deriv ψ x * v x from
        signedIntegralIoo_bvDeriv_testFunction hv ψ, abs_neg]
      have hint_prod : IntegrableOn (fun x ↦ deriv ψ x * v x) (Set.Ioo a b) volume :=
        hv.integrableOn.norm.mono'
          (((ψ.contDiff.of_le (by simp)).continuous_deriv le_rfl).aestronglyMeasurable.mul
            hv.integrableOn.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (abs_nonneg _) (hψ_der x))
      calc |∫ x in Set.Ioo a b, deriv ψ x * v x|
          ≤ ∫ x in Set.Ioo a b, ‖deriv ψ x * v x‖ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ x in Set.Ioo a b, |v x| :=
            setIntegral_mono_on hint_prod.norm hv.integrableOn.abs measurableSet_Ioo fun x _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) (hψ_der x)
    have hμ_η : μ.radonNorm * η ≤ ε :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
        (mul_div_cancel₀ _ (by linarith [μ.radonNorm_nonneg]))
    calc |signedIntegralIoo μ φ|
        = |signedIntegralIoo μ ψ + (signedIntegralIoo μ φ - signedIntegralIoo μ ψ)| := by ring_nf
      _ ≤ |signedIntegralIoo μ ψ| + |signedIntegralIoo μ φ - signedIntegralIoo μ ψ| :=
          abs_add_le _ _
      _ ≤ (∫ x in Set.Ioo a b, |v x|) + ε := add_le_add hψ_le (hdiff_le.trans hμ_η)

end FlatNorm

end MeasureTheory
